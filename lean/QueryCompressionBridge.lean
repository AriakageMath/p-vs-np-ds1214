import Lean

/-!
# Finite bridge for query compression

This file supplies the finite, reusable bridge between

* explicit nonempty affine spaces over `GF(2)` and `Shaped` candidates,
* bounded binary answer-transcript trees and their finite leaf tables, and
* merged candidate tables and the `formed`/`lists` hypotheses used by
  `QueryCompressionKernel.lean`.

The definitions below deliberately mirror the finite data types and predicate
names of `QueryCompressionKernel.lean` and `OracleTree.lean`.  The repository
has no Lake/olean setup, so this file is self-contained and can be checked by

    lean lean/QueryCompressionBridge.lean

without Mathlib or sibling-module imports.

No theorem in this file assumes query-compression hardness, a verifier
running-time bound, or a correspondence between this finite model and a
register-machine/oracle-tape model.  Those external steps are recorded as
boundaries at the end of the file.
-/

namespace PNP.QueryCompressionBridge

/-! ## Boolean vectors, linear functionals, and affine points -/

abbrev Word := List Bool
abbrev Schedule := List (Option Word)

/-- Pointwise addition, i.e. XOR, in `GF(2)`. -/
def add (a b : Word) : Word := List.zipWith Bool.xor a b

/-- Modulo-two dot product. -/
def dot : Word → Word → Bool
  | a :: as, b :: bs => (a && b) ^^ dot as bs
  | _, _ => false

def zeroWord (n : Nat) : Word := List.replicate n false

@[simp] theorem add_nil_left (b : Word) : add [] b = [] := rfl

@[simp] theorem add_nil_right (a : Word) : add a [] = [] := by
  cases a <;> rfl

@[simp] theorem add_cons (a b : Bool) (x y : Word) :
    add (a :: x) (b :: y) = (a ^^ b) :: add x y := rfl

@[simp] theorem length_add (x y : Word) :
    (add x y).length = min x.length y.length := List.length_zipWith

theorem add_comm (x y : Word) : add x y = add y x := by
  induction x generalizing y with
  | nil => simp
  | cons a as ih =>
      cases y with
      | nil => simp
      | cons b bs => simp [ih, Bool.xor_comm]

theorem add_assoc (x y z : Word) :
    add (add x y) z = add x (add y z) := by
  induction x generalizing y z with
  | nil => simp
  | cons a as ih =>
      cases y with
      | nil => simp
      | cons b bs =>
          cases z with
          | nil => simp
          | cons c cs =>
              simp only [add_cons, ih]
              cases a <;> cases b <;> cases c <;> rfl

theorem add_zero_right (x : Word) : add x (zeroWord x.length) = x := by
  induction x with
  | nil => rfl
  | cons a as ih =>
      change (a ^^ false) :: add as (zeroWord as.length) = a :: as
      simp [ih]

theorem add_zero_right_of_length {x : Word} (n : Nat) (hx : x.length = n) :
    add x (zeroWord n) = x := by
  subst n
  exact add_zero_right x

theorem add_zero_left (x : Word) : add (zeroWord x.length) x = x := by
  rw [add_comm]
  exact add_zero_right x

theorem add_self (x : Word) : add x x = zeroWord x.length := by
  induction x with
  | nil => rfl
  | cons a as ih =>
      change (a ^^ a) :: add as as = false :: zeroWord as.length
      simp [ih]

theorem add_cancel_left {x y : Word} (h : x.length = y.length) :
    add x (add x y) = y := by
  induction x generalizing y with
  | nil =>
      cases y with
      | nil => rfl
      | cons => simp at h
  | cons a as ih =>
      cases y with
      | nil => simp at h
      | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          simp only [add_cons]
          rw [ih h]
          cases a <;> cases b <;> rfl

theorem add_cancel_right {x y : Word} (h : x.length = y.length) :
    add (add y x) x = y := by
  calc
    add (add y x) x = add (add x y) x := by rw [add_comm y x]
    _ = add x (add x y) := by rw [add_comm (add x y) x]
    _ = y := add_cancel_left h

theorem add_assoc_swap (a b x : Word) :
    add a (add b x) = add b (add a x) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem add_left_injective {base x y : Word}
    (hx : x.length = base.length) (hy : y.length = base.length)
    (h : add base x = add base y) : x = y := by
  induction base generalizing x y with
  | nil =>
      cases x with
      | nil => cases y <;> simp_all
      | cons => simp at hx
  | cons a as ih =>
      cases x with
      | nil => simp at hx
      | cons b bs =>
          cases y with
          | nil => simp at hy
          | cons c cs =>
              simp only [add_cons, List.cons.injEq] at h
              obtain ⟨hhead, htail⟩ := h
              have hxb : bs.length = as.length := by simpa using hx
              have hyc : cs.length = as.length := by simpa using hy
              have hhead' : b = c := by
                cases a <;> cases b <;> cases c <;> simp_all
              have htail' : bs = cs := ih hxb hyc htail
              subst hhead'
              subst htail'
              rfl

@[simp] theorem dot_nil_left (z : Word) : dot [] z = false := by
  cases z <;> rfl

@[simp] theorem dot_nil_right (x : Word) : dot x [] = false := by
  cases x <;> rfl

theorem dot_add {x y : Word} (z : Word) (h : x.length = y.length) :
    dot (add x y) z = (dot x z ^^ dot y z) := by
  induction x generalizing y z with
  | nil =>
      cases y with
      | nil => simp
      | cons => simp at h
  | cons a x ih =>
      cases y with
      | nil => simp at h
      | cons b y =>
          cases z with
          | nil => simp
          | cons c z =>
              simp only [add_cons, dot, ih _ (by simpa using h)]
              cases a <;> cases b <;> cases c <;>
                cases dot x z <;> cases dot y z <;> decide

theorem dot_comm (x y : Word) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a as ih =>
      cases y with
      | nil => rfl
      | cons b bs =>
          simp [dot, ih, Bool.and_comm]

/-- Points obtained from `base` by adding any subset of the listed rows. -/
inductive AffinePoint : List Word → Word → Word → Prop where
  | base (a : Word) : AffinePoint [] a a
  | skip {r rs a x} : AffinePoint rs a x → AffinePoint (r :: rs) a x
  | take {r rs a x} : AffinePoint rs a x → AffinePoint (r :: rs) a (add r x)

def affinePoints (a : Word) : List Word → List Word
  | [] => [a]
  | r :: rs =>
      let tail := affinePoints a rs
      tail ++ tail.map (fun x => add r x)

@[simp] theorem affinePoints_cons (a r rs) :
    affinePoints a (r :: rs) =
      affinePoints a rs ++ (affinePoints a rs).map (fun x => add r x) := rfl

theorem mem_affinePoints_iff (a : Word) (rows : List Word) (x : Word) :
    x ∈ affinePoints a rows ↔ AffinePoint rows a x := by
  induction rows generalizing x with
  | nil =>
      simp only [affinePoints, List.mem_singleton]
      constructor
      · intro hx
        subst x
        exact .base a
      · intro hx
        cases hx
        rfl
  | cons r rs ih =>
      simp only [affinePoints_cons, List.mem_append, List.mem_map]
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact .skip ((ih x).mp hx)
        · exact .take ((ih y).mp hy)
      · intro h
        cases h with
        | skip hx => exact Or.inl ((ih x).mpr hx)
        | take hx => exact Or.inr ⟨_, (ih _).mpr hx, rfl⟩

theorem AffinePoint.offset (rows : List Word) (a : Word) :
    AffinePoint rows a a := by
  induction rows with
  | nil => exact .base a
  | cons _ _ ih => exact .skip ih

theorem AffinePoint.direction {r : Word} {rows : List Word}
    (a : Word) (h : r ∈ rows) : AffinePoint rows a (add r a) := by
  induction rows with
  | nil => simp at h
  | cons s rs ih =>
      rcases List.mem_cons.mp h with rfl | htail
      · exact .take (AffinePoint.offset rs a)
      · exact .skip (ih htail)

theorem AffinePoint.width {rows : List Word} {a x : Word} {n : Nat}
    (p : AffinePoint rows a x)
    (rowsWidth : ∀ r ∈ rows, r.length = n) (baseWidth : a.length = n) :
    x.length = n := by
  induction p with
  | base => exact baseWidth
  | skip _ ih =>
      exact ih (fun r hr => rowsWidth r (List.mem_cons_of_mem _ hr)) baseWidth
  | @take r rs a x _ ih =>
      have hx := ih (fun s hs => rowsWidth s (List.mem_cons_of_mem _ hs)) baseWidth
      rw [length_add, rowsWidth r List.mem_cons_self, hx]
      exact Nat.min_self n

theorem mem_affinePoints_width {rows : List Word} {a x : Word} {n : Nat}
    (hw : ∀ r ∈ rows, r.length = n) (ha : a.length = n)
    (hx : x ∈ affinePoints a rows) : x.length = n := by
  exact ((mem_affinePoints_iff a rows x).mp hx).width hw ha

theorem base_mem_affinePoints (a : Word) (rows : List Word) :
    a ∈ affinePoints a rows :=
  (mem_affinePoints_iff a rows a).mpr (AffinePoint.offset rows a)

theorem affinePoints_translate (t base : Word) (rows : List Word) :
    affinePoints (add t base) rows =
      (affinePoints base rows).map (fun x => add t x) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      simp only [affinePoints_cons, ih, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      change add r (add t x) = add t (add r x)
      rw [← add_assoc, add_comm r t, add_assoc]

theorem mem_affinePoints_translate_iff {base x : Word} {rows : List Word} {n : Nat}
    (hrows : ∀ r ∈ rows, r.length = n)
    (hb : base.length = n) (hx : x.length = n) :
    x ∈ affinePoints base rows ↔
      add base x ∈ affinePoints (zeroWord n) rows := by
  have hz : (zeroWord n).length = n := by simp [zeroWord]
  have hbasezero : add base base = zeroWord n := by
    rw [add_self, hb]
  have htrans := affinePoints_translate base base rows
  rw [hbasezero] at htrans
  constructor
  · intro hxmem
    rw [htrans]
    exact List.mem_map.mpr ⟨x, hxmem, rfl⟩
  · intro h
    rw [htrans] at h
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp h
    have hywidth := mem_affinePoints_width hrows hb hy
    have hyx : y = x :=
      add_left_injective (hx := hywidth.trans hb.symm)
        (hy := hx.trans hb.symm) hyeq
    subst hyx
    exact hy

theorem add_add_cancel_both {r a b : Word}
    (ha : a.length = r.length) (hb : b.length = r.length) :
    add (add r a) (add r b) = add a b := by
  have hlen : (add a b).length = r.length := by
    simp [length_add, ha, hb]
  calc
    add (add r a) (add r b) =
        add r (add a (add r b)) := by rw [add_assoc]
    _ = add r (add r (add a b)) := by rw [add_assoc_swap a r b]
    _ = add (add r r) (add a b) := by rw [← add_assoc]
    _ = add (zeroWord r.length) (add a b) := by rw [add_self r]
    _ = add (add a b) (zeroWord r.length) := by rw [add_comm]
    _ = add a b := add_zero_right_of_length r.length hlen

/-- The linear span of `rows`, represented inside `affinePoints` at the zero
offset.  Width hypotheses are supplied to the closure theorems below. -/
def Subspace (n : Nat) (rows : List Word) (v : Word) : Prop :=
  v ∈ affinePoints (zeroWord n) rows

theorem subspace_zero_mem (n : Nat) (rows : List Word) :
    Subspace n rows (zeroWord n) :=
  base_mem_affinePoints (zeroWord n) rows

theorem subspace_add_mem {n : Nat} {rows : List Word}
    (hrows : ∀ r ∈ rows, r.length = n)
    {a b : Word} (ha : Subspace n rows a) (hb : Subspace n rows b) :
    Subspace n rows (add a b) := by
  induction rows generalizing a b with
  | nil =>
      simp only [Subspace, affinePoints, List.mem_singleton] at ha hb
      subst a
      subst b
      simpa [zeroWord, add] using
        (base_mem_affinePoints (zeroWord n) ([] : List Word))
  | cons r rs ih =>
      have hr : r.length = n := hrows r List.mem_cons_self
      have htail : ∀ s, s ∈ rs → s.length = n :=
        fun s hs => hrows s (List.mem_cons_of_mem _ hs)
      have hzero : (zeroWord n).length = n := by simp [zeroWord]
      simp only [Subspace, affinePoints_cons, List.mem_append, List.mem_map]
        at ha hb ⊢
      rcases ha with ha | ⟨a0, ha0, rfl⟩
      · rcases hb with hb | ⟨b0, hb0, rfl⟩
        · exact Or.inl (ih htail ha hb)
        · have hrec : Subspace n rs (add a b0) := ih htail ha hb0
          refine Or.inr ⟨add a b0, hrec, ?_⟩
          exact (add_assoc_swap a r b0).symm
      · rcases hb with hb | ⟨b0, hb0, rfl⟩
        · have hrec : Subspace n rs (add a0 b) := ih htail ha0 hb
          refine Or.inr ⟨add a0 b, hrec, ?_⟩
          exact (add_assoc r a0 b).symm
        · have ha0w := mem_affinePoints_width (a := zeroWord n) (x := a0)
            (rows := rs) htail hzero ha0
          have hb0w := mem_affinePoints_width (a := zeroWord n) (x := b0)
            (rows := rs) htail hzero hb0
          have hrec : Subspace n rs (add a0 b0) := ih htail ha0 hb0
          rw [add_add_cancel_both (ha0w.trans hr.symm)
            (hb0w.trans hr.symm)]
          exact Or.inl hrec

theorem subspace_row_mem {n : Nat} {rows : List Word}
    (hrows : ∀ r ∈ rows, r.length = n) {r : Word} (hr : r ∈ rows) :
    Subspace n rows r := by
  have hpoint : AffinePoint rows (zeroWord n) (add r (zeroWord n)) :=
    AffinePoint.direction (zeroWord n) hr
  rw [add_zero_right_of_length n (hrows r hr)] at hpoint
  exact (mem_affinePoints_iff (zeroWord n) rows r).mpr hpoint

theorem subspace_of_generators {n : Nat} {source target : List Word}
    (hsource : ∀ r ∈ source, r.length = n)
    (htarget : ∀ r ∈ target, r.length = n)
    (hIn : ∀ r ∈ target, Subspace n source r) :
    ∀ v, Subspace n target v → Subspace n source v := by
  induction target with
  | nil =>
      intro v hv
      simp only [Subspace, affinePoints, List.mem_singleton] at hv
      subst v
      exact subspace_zero_mem n source
  | cons r rs ih =>
      intro v hv
      have htail : ∀ s, s ∈ rs → s.length = n :=
        fun s hs => htarget s (List.mem_cons_of_mem _ hs)
      simp only [Subspace, affinePoints_cons, List.mem_append, List.mem_map] at hv
      rcases hv with hv | ⟨y, hy, rfl⟩
      · exact ih htail (fun s hs => hIn s (List.mem_cons_of_mem _ hs)) v hv
      · have hySub := ih htail
          (fun s hs => hIn s (List.mem_cons_of_mem _ hs)) y hy
        have hrSub := hIn r List.mem_cons_self
        exact subspace_add_mem hsource hrSub hySub

theorem subspace_iff_of_generators {n : Nat} {left right : List Word}
    (hleft : ∀ r ∈ left, r.length = n)
    (hright : ∀ r ∈ right, r.length = n)
    (hleftInRight : ∀ r ∈ left, Subspace n right r)
    (hrightInLeft : ∀ r ∈ right, Subspace n left r) :
    ∀ v, Subspace n left v ↔ Subspace n right v := by
  intro v
  constructor
  · exact subspace_of_generators hright hleft hleftInRight v
  · exact subspace_of_generators hleft hright hrightInLeft v

/-! ## Triangular candidates and genuine parity hulls -/

/-- A triangular schedule of direction rows. -/
def directions : Schedule → List Word
  | [] => []
  | none :: ps => (directions ps).map (false :: ·)
  | some r :: ps => (true :: r) :: (directions ps).map (false :: ·)

inductive Shaped : Nat → Schedule → Prop where
  | nil : Shaped 0 []
  | free : Shaped k ps → Shaped (k + 1) (none :: ps)
  | pivot : r.length = k → Shaped k ps → Shaped (k + 1) (some r :: ps)

theorem Shaped.length {n ps} (h : Shaped n ps) : ps.length = n := by
  induction h <;> simp_all

theorem Shaped.basis_width {n ps} (h : Shaped n ps) :
    ∀ r, r ∈ directions ps → r.length = n := by
  induction h with
  | nil => simp [directions]
  | free h ih =>
      intro r hr
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      simp [ih s hs]
  | pivot hr h ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | htail
      · simp [directions, hr]
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htail
        simp [ih s hs]

structure Candidate where
  base : Word
  pivots : Schedule
  deriving Repr

def Candidate.basis (a : Candidate) : List Word := directions a.pivots

def Candidate.dimension (a : Candidate) : Nat := a.basis.length

def Candidate.points (a : Candidate) : List Word :=
  affinePoints a.base a.basis

def Candidate.WellFormed (n : Nat) (a : Candidate) : Prop :=
  a.base.length = n ∧ Shaped n a.pivots

theorem Candidate.points_width {n : Nat} {a : Candidate}
    (hw : a.WellFormed n) {x : Word} (hx : x ∈ a.points) :
    x.length = n := by
  exact mem_affinePoints_width hw.2.basis_width hw.1 hx

/-- The intersection of all parity hyperplanes containing `S`. -/
def ParityHull (S : Word → Prop) (x : Word) : Prop :=
  ∀ z b, (∀ y, S y → dot z y = b) → dot z x = b

/-- A candidate is a genuine hull certificate for `S` when it represents
exactly `S`: every point of `S` is listed and every listed point lies in `S`,
hence in every parity hyperplane containing `S`. -/
def Genuine (S : Word → Prop) (a : Candidate) : Prop :=
  (∀ w, S w → w ∈ a.points) ∧
    (∀ w, w ∈ a.points → ParityHull S w)

def generatedAffineSpace (base : Word) (rows : List Word) : Word → Prop :=
  fun x => x ∈ affinePoints base rows

theorem generatedAffineSpace_nonempty (base : Word) (rows : List Word) :
    ∃ x, generatedAffineSpace base rows x :=
  ⟨base, base_mem_affinePoints base rows⟩

theorem genuine_of_exact_points {S : Word → Prop} {a : Candidate}
    (hcover : ∀ w, S w ↔ w ∈ a.points) : Genuine S a := by
  constructor
  · intro w hw
    exact (hcover w).mp hw
  · intro w hw z b hconst
    exact hconst w ((hcover w).mpr hw)

theorem affinePoints_fixedHead (b : Bool) (bt : Word) (tails : List Word) :
    affinePoints (b :: bt) (tails.map (fun t => false :: t)) =
      (affinePoints bt tails).map (fun x => b :: x) := by
  induction tails with
  | nil => rfl
  | cons t ts ih =>
      simp only [List.map_cons, affinePoints_cons, ih, List.map_append,
        List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      change add (false :: t) (b :: x) = b :: add t x
      cases b <;> rfl

theorem affinePoints_pivot_eq (b : Bool) (bt pt : Word) (otails : List Word) :
    affinePoints (b :: bt) ((true :: pt) ::
        otails.map (fun t => false :: t)) =
      (affinePoints bt otails).map (fun x => b :: x) ++
        (affinePoints (add pt bt) otails).map
          (fun x => (b ^^ true) :: x) := by
  have htrans := affinePoints_translate pt bt otails
  simp only [affinePoints_cons, affinePoints_fixedHead, htrans,
    List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  change add (true :: pt) (b :: x) = (b ^^ true) :: add pt x
  cases b <;> simp

theorem mem_affinePoints_pivot_iff {b : Bool} {bt pt : Word}
    {otails : List Word} {x : Word} :
    x ∈ affinePoints (b :: bt) ((true :: pt) ::
        otails.map (fun t => false :: t)) ↔
      (∃ xt, x = b :: xt ∧ xt ∈ affinePoints bt otails) ∨
      (∃ xt, x = (b ^^ true) :: xt ∧
        xt ∈ affinePoints (add pt bt) otails) := by
  rw [affinePoints_pivot_eq]
  simp only [List.mem_append, List.mem_map]
  constructor
  · rintro (⟨xt, hxt, rfl⟩ | ⟨xt, hxt, rfl⟩)
    · exact Or.inl ⟨xt, rfl, hxt⟩
    · exact Or.inr ⟨xt, rfl, hxt⟩
  · rintro (⟨xt, rfl, hxt⟩ | ⟨xt, rfl, hxt⟩)
    · exact Or.inl ⟨xt, hxt, rfl⟩
    · exact Or.inr ⟨xt, hxt, rfl⟩

/-! ## Row-pivot preparation and triangular lift -/

def rowHead (r : Word) : Bool := r.headD false

def extractPivot : List Word → Option (Word × List Word)
  | [] => none
  | r :: rs =>
      if rowHead r then
        some (r, rs)
      else
        match extractPivot rs with
        | none => none
        | some (p, rest) => some (p, r :: rest)

theorem extractPivot_none_head_false {rows : List Word}
    (h : extractPivot rows = none) :
    ∀ r ∈ rows, rowHead r = false := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
      by_cases hr : rowHead r = true
      · simp [extractPivot, hr] at h
      · have hrf : rowHead r = false := by
          cases hv : rowHead r <;> simp_all
        simp only [extractPivot, if_neg hr] at h
        cases he : extractPivot rs with
        | none =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact hrf
            · exact ih he x hrest
        | some q => simp [he] at h

theorem extractPivot_some_spec {rows : List Word} {p : Word} {rest : List Word}
    (h : extractPivot rows = some (p, rest)) :
    rowHead p = true ∧ ∀ r, r ∈ rows ↔ r ∈ p :: rest := by
  induction rows generalizing p rest with
  | nil => simp [extractPivot] at h
  | cons r rs ih =>
      by_cases hr : rowHead r = true
      · simp only [extractPivot, if_pos hr, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨hp, hrest⟩ := h
        subst hp
        subst hrest
        refine ⟨hr, ?_⟩
        intro x
        simp
      · simp only [extractPivot, if_neg hr] at h
        cases he : extractPivot rs with
        | none => simp [he] at h
        | some pair =>
            rcases pair with ⟨p0, rest0⟩
            simp only [he, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨hp, hrest⟩ := h
            subst hp
            subst hrest
            obtain ⟨hpHead, hmem⟩ := ih he
            refine ⟨hpHead, ?_⟩
            intro x
            have hmemx : x ∈ rs ↔ x ∈ p0 :: rest0 := hmem x
            simp only [List.mem_cons] at hmemx ⊢
            constructor
            · rintro (hxr | hxs)
              · exact Or.inr (Or.inl hxr)
              · rcases hmemx.mp hxs with hxp | hxrest
                · exact Or.inl hxp
                · exact Or.inr (Or.inr hxrest)
            · rintro (hxp | hxr | hxrest)
              · exact Or.inr (hmemx.mpr (Or.inl hxp))
              · exact Or.inl hxr
              · exact Or.inr (hmemx.mpr (Or.inr hxrest))

theorem rowHead_add_of_true {r p : Word}
    (hr : rowHead r = true) (hp : rowHead p = true) :
    rowHead (add r p) = false := by
  cases r with
  | nil => simp [rowHead] at hr
  | cons rb rs =>
      cases p with
      | nil => simp [rowHead] at hp
      | cons pb ps =>
          simp only [rowHead, List.headD_cons] at hr hp
          simp [rowHead, add_cons, hr, hp]

theorem eq_false_cons_tail_of_rowHead_false {r : Word}
    (h : rowHead r = false) (hne : r ≠ []) : r = false :: r.tail := by
  cases r with
  | nil => exact (hne rfl).elim
  | cons b bs =>
      simp only [rowHead, List.headD_cons] at h
      subst b
      rfl

theorem eq_true_cons_tail_of_rowHead_true {r : Word}
    (h : rowHead r = true) : r = true :: r.tail := by
  cases r with
  | nil => simp [rowHead] at h
  | cons b bs =>
      simp only [rowHead, List.headD_cons] at h
      subst b
      rfl

def clearHead (p r : Word) : Word :=
  if rowHead r then add r p else r

def clearHeads (p : Word) (rows : List Word) : List Word :=
  rows.map (clearHead p)

theorem rowHead_clearHead_false {p r : Word}
    (hp : rowHead p = true) : rowHead (clearHead p r) = false := by
  unfold clearHead
  cases hr : rowHead r with
  | false => simp [hr]
  | true => simp [hr, rowHead_add_of_true hr hp]

theorem length_clearHead {p r : Word} {n : Nat}
    (hpw : p.length = n) (hrw : r.length = n) :
    (clearHead p r).length = n := by
  unfold clearHead
  cases rowHead r with
  | false => exact hrw
  | true => simp [length_add, hpw, hrw]

theorem clearHeads_length {p : Word} {rows : List Word} {n : Nat}
    (hpw : p.length = n) (hrows : ∀ r ∈ rows, r.length = n) :
    ∀ q ∈ clearHeads p rows, q.length = n := by
  intro q hq
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  exact length_clearHead hpw (hrows r hr)

theorem clearHeads_subspace_iff {p : Word} {rest : List Word} {n : Nat}
    (hpw : p.length = n) (hp : rowHead p = true)
    (hrest : ∀ r ∈ rest, r.length = n) :
    ∀ v, Subspace n (p :: rest) v ↔
      Subspace n (p :: clearHeads p rest) v := by
  have hleft : ∀ r ∈ p :: rest, r.length = n := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | htail
    · exact hpw
    · exact hrest r htail
  have hclear := clearHeads_length hpw hrest
  have hright : ∀ r ∈ p :: clearHeads p rest, r.length = n := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | htail
    · exact hpw
    · exact hclear r htail
  apply subspace_iff_of_generators hleft hright <;> intro r hr
  · simp only [List.mem_cons] at hr
    rcases hr with hreq | hqRest
    · rw [hreq]
      exact subspace_row_mem hright List.mem_cons_self
    · have hclearMem : clearHead p r ∈ p :: clearHeads p rest :=
        List.mem_cons_of_mem p (List.mem_map.mpr ⟨r, hqRest, rfl⟩)
      have hclearSub := subspace_row_mem hright hclearMem
      have hpSub := subspace_row_mem hright List.mem_cons_self
      cases hh : rowHead r with
      | false =>
          have heq : clearHead p r = r := by simp [clearHead, hh]
          rw [heq] at hclearSub
          exact hclearSub
      | true =>
          have heq : add (clearHead p r) p = r := by
            simp only [clearHead, hh, if_true]
            exact add_cancel_right
              (hpw.trans (hrest r hqRest).symm)
          have hsum := subspace_add_mem hright hclearSub hpSub
          rw [heq] at hsum
          exact hsum
  · simp only [List.mem_cons] at hr
    rcases hr with hreq | hrClear
    · rw [hreq]
      exact subspace_row_mem hleft List.mem_cons_self
    · obtain ⟨q, hqRest, hqr⟩ := List.mem_map.mp hrClear
      subst hqr
      have hqLeft : q ∈ p :: rest := List.mem_cons_of_mem p hqRest
      cases hh : rowHead q with
      | false =>
          simp only [clearHead, hh, Bool.false_eq_true, if_false]
          exact subspace_row_mem hleft hqLeft
      | true =>
          simp only [clearHead, hh, if_true]
          exact subspace_add_mem hleft
            (subspace_row_mem hleft hqLeft)
            (subspace_row_mem hleft List.mem_cons_self)

theorem rows_eq_map_false_tails {rows : List Word} {k : Nat}
    (hwidth : ∀ r ∈ rows, r.length = k + 1)
    (hhead : ∀ r ∈ rows, rowHead r = false) :
    rows = (rows.map List.tail).map (fun t => false :: t) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      have hrwidth : r.length = k + 1 := hwidth r List.mem_cons_self
      have hrnil : r ≠ [] := by
        intro hnil
        subst r
        simp at hrwidth
      have hrhead : rowHead r = false := hhead r List.mem_cons_self
      have hr := eq_false_cons_tail_of_rowHead_false hrhead hrnil
      have htailwidth : ∀ s ∈ rs, s.length = k + 1 :=
        fun s hs => hwidth s (List.mem_cons_of_mem _ hs)
      have htailhead : ∀ s ∈ rs, rowHead s = false :=
        fun s hs => hhead s (List.mem_cons_of_mem _ hs)
      have hrec := ih htailwidth htailhead
      calc
        r :: rs = (false :: r.tail) :: rs :=
          congrArg (fun z => z :: rs) hr
        _ = (false :: r.tail) ::
            ((rs.map List.tail).map (fun t => false :: t)) :=
          congrArg (fun z => (false :: r.tail) :: z) hrec
        _ = ((r :: rs).map List.tail).map
            (fun t => false :: t) := by simp

theorem tail_width_of_succ {rows : List Word} {k : Nat}
    (hwidth : ∀ r ∈ rows, r.length = k + 1) :
    ∀ t ∈ rows.map List.tail, t.length = k := by
  intro t ht
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
  have hlen := hwidth r hr
  cases r with
  | nil => simp at hlen
  | cons b bs => simpa using hlen

theorem mem_affinePoints_all_empty (rows : List Word)
    (hrows : ∀ r ∈ rows, r.length = 0) (x : Word) :
    x ∈ affinePoints [] rows ↔ x = [] := by
  induction rows with
  | nil => simp [affinePoints]
  | cons r rs ih =>
      have hr : r = [] := List.length_eq_zero_iff.mp (hrows r List.mem_cons_self)
      subst r
      have htail : ∀ s ∈ rs, s.length = 0 :=
        fun s hs => hrows s (List.mem_cons_of_mem _ hs)
      simp only [affinePoints_cons, List.mem_append, List.mem_map, ih htail]
      simp

theorem affinePoints_mem_congr_of_subspace {n : Nat}
    {left right : List Word}
    (hleft : ∀ r ∈ left, r.length = n)
    (hright : ∀ r ∈ right, r.length = n)
    (hspan : ∀ v, Subspace n left v ↔ Subspace n right v)
    {base x : Word} (hbase : base.length = n) (hx : x.length = n) :
    x ∈ affinePoints base left ↔ x ∈ affinePoints base right := by
  have hs := hspan (add base x)
  simp only [Subspace] at hs
  rw [mem_affinePoints_translate_iff hleft hbase hx, hs,
    ← mem_affinePoints_translate_iff hright hbase hx]

def normalizeRows : Nat → List Word → Schedule
  | 0, _ => []
  | k + 1, rows =>
      match extractPivot rows with
      | none => none :: normalizeRows k (rows.map List.tail)
      | some (p, rest) =>
          let others := clearHeads p rest
          some p.tail :: normalizeRows k (others.map List.tail)

theorem normalizeRows_shaped (k : Nat) (rows : List Word)
    (hrows : ∀ r ∈ rows, r.length = k) :
    Shaped k (normalizeRows k rows) := by
  induction k generalizing rows with
  | zero =>
      simp only [normalizeRows]
      exact .nil
  | succ k ih =>
      unfold normalizeRows
      cases he : extractPivot rows with
      | none =>
          apply Shaped.free
          apply ih
          exact tail_width_of_succ hrows
      | some pair =>
          rcases pair with ⟨p, rest⟩
          obtain ⟨hpHead, hmem⟩ := extractPivot_some_spec he
          have hpMem : p ∈ rows :=
            (hmem p).mpr (by simp)
          have hpLen : p.length = k + 1 := hrows p hpMem
          have hpTail : p.tail.length = k := by
            cases p with
            | nil => simp at hpLen
            | cons b bs => simpa using hpLen
          have hrest : ∀ r ∈ rest, r.length = k + 1 := by
            intro r hr
            exact hrows r ((hmem r).mpr (List.mem_cons_of_mem p hr))
          have hclear := clearHeads_length hpLen hrest
          apply Shaped.pivot hpTail
          apply ih
          intro t ht
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
          have hqW := hclear q hq
          cases q with
          | nil => simp at hqW
          | cons b bs => simpa using hqW

theorem normalizeRows_affinePoints_iff (k : Nat) (rows : List Word)
    (base x : Word)
    (hrows : ∀ r ∈ rows, r.length = k) (hbase : base.length = k) :
    x ∈ affinePoints base (directions (normalizeRows k rows)) ↔
      x ∈ affinePoints base rows := by
  induction k generalizing rows base x with
  | zero =>
      have hbaseNil : base = [] := List.length_eq_zero_iff.mp hbase
      subst base
      simp only [normalizeRows, directions, affinePoints, List.mem_singleton]
      rw [mem_affinePoints_all_empty rows hrows x]
  | succ k ih =>
      unfold normalizeRows
      cases he : extractPivot rows with
      | none =>
          have hhead := extractPivot_none_head_false he
          cases base with
          | nil => simp at hbase
          | cons b bt =>
              have hbt : bt.length = k := by simpa using hbase
              have htails : ∀ t ∈ rows.map List.tail, t.length = k :=
                tail_width_of_succ hrows
              let tails := rows.map List.tail
              have hshape : rows = tails.map (fun t => false :: t) :=
                rows_eq_map_false_tails hrows hhead
              have hmem : ∀ t, t ∈ affinePoints bt
                    (directions (normalizeRows k tails)) ↔
                  t ∈ affinePoints bt tails :=
                fun t => ih tails bt t htails hbt
              simp only [directions]
              have hleftAff :
                  affinePoints (b :: bt)
                    ((directions (normalizeRows k tails)).map
                      (fun t => false :: t)) =
                  (affinePoints bt (directions (normalizeRows k tails))).map
                    (fun t => b :: t) :=
                affinePoints_fixedHead b bt (directions (normalizeRows k tails))
              have hrightAff :
                  affinePoints (b :: bt) rows =
                    (affinePoints bt tails).map (fun t => b :: t) := by
                rw [hshape]
                exact affinePoints_fixedHead b bt tails
              rw [hleftAff, hrightAff]
              rw [List.mem_map, List.mem_map]
              constructor
              · rintro ⟨t, ht, rfl⟩
                exact ⟨t, (hmem t).mp ht, rfl⟩
              · rintro ⟨t, ht, rfl⟩
                exact ⟨t, (hmem t).mpr ht, rfl⟩
      | some pair =>
          rcases pair with ⟨p, rest⟩
          obtain ⟨hpHead, hmem⟩ := extractPivot_some_spec he
          have hpMem : p ∈ rows := (hmem p).mpr (by simp)
          have hpLen : p.length = k + 1 := hrows p hpMem
          have hrest : ∀ r ∈ rest, r.length = k + 1 := by
            intro r hr
            exact hrows r ((hmem r).mpr (List.mem_cons_of_mem p hr))
          have hprest : ∀ r ∈ p :: rest, r.length = k + 1 := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | htail
            · exact hpLen
            · exact hrest r htail
          have hrowsToRest : ∀ v, Subspace (k + 1) rows v ↔
              Subspace (k + 1) (p :: rest) v := by
            apply subspace_iff_of_generators hrows hprest
            · intro r hr
              exact subspace_row_mem hprest ((hmem r).mp hr)
            · intro r hr
              exact subspace_row_mem hrows ((hmem r).mpr hr)
          have hclear := clearHeads_subspace_iff hpLen hpHead hrest
          have hothersW : ∀ r ∈ clearHeads p rest, r.length = k + 1 :=
            clearHeads_length hpLen hrest
          have hrightW : ∀ r ∈ p :: clearHeads p rest, r.length = k + 1 := by
            intro r hr
            rcases List.mem_cons.mp hr with rfl | htail
            · exact hpLen
            · exact hothersW r htail
          have hpTrue : p = true :: p.tail :=
            eq_true_cons_tail_of_rowHead_true hpHead
          have hpTailLen : p.tail.length = k := by
            cases p with
            | nil => simp at hpLen
            | cons b bs => simpa using hpLen
          have hothersHead : ∀ r ∈ clearHeads p rest, rowHead r = false := by
            intro r hr
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
            exact rowHead_clearHead_false hpHead
          have hothersForm : clearHeads p rest =
              ((clearHeads p rest).map List.tail).map
                (fun t => false :: t) :=
            rows_eq_map_false_tails hothersW hothersHead
          have htails : ∀ t ∈ (clearHeads p rest).map List.tail,
              t.length = k :=
            tail_width_of_succ hothersW
          cases base with
          | nil => simp at hbase
          | cons b bt =>
              have hbaseBtLen : bt.length = k := by simpa using hbase
              let tails := (clearHeads p rest).map List.tail
              have hcandShape : Shaped (k + 1)
                  (some p.tail :: normalizeRows k tails) :=
                .pivot hpTailLen (normalizeRows_shaped k tails htails)
              have hcandW : ∀ r ∈ directions
                    (some p.tail :: normalizeRows k tails), r.length = k + 1 :=
                hcandShape.basis_width
              have notMemRows : ∀ w : Word, w.length ≠ k + 1 →
                  w ∉ affinePoints (b :: bt) rows :=
                fun w hw hm => hw (mem_affinePoints_width hrows hbase hm)
              have notMemDirs : ∀ w : Word, w.length ≠ k + 1 →
                  w ∉ affinePoints (b :: bt)
                    (directions (some p.tail :: normalizeRows k tails)) :=
                fun w hw hm => hw (mem_affinePoints_width hcandW hbase hm)
              cases x with
              | nil =>
                  exact ⟨fun h => (notMemDirs [] (by simp) h).elim,
                    fun h => (notMemRows [] (by simp) h).elim⟩
              | cons xb xt =>
                  by_cases hxt : xt.length = k
                  · have hxLen : (xb :: xt).length = k + 1 := by simp [hxt]
                    have hspanPoints := affinePoints_mem_congr_of_subspace
                      hrows hprest hrowsToRest hbase hxLen
                    have hclearPoints := affinePoints_mem_congr_of_subspace
                      hprest hrightW hclear hbase hxLen
                    have hrightToOthers :
                        (xb :: xt) ∈ affinePoints (b :: bt) rows ↔
                        (xb :: xt) ∈ affinePoints (b :: bt)
                          (p :: clearHeads p rest) :=
                      hspanPoints.trans hclearPoints
                    have hrecBt : ∀ t,
                        t ∈ affinePoints bt (directions
                          (normalizeRows k tails)) ↔
                        t ∈ affinePoints bt tails := by
                      intro t
                      exact ih tails bt t htails hbaseBtLen
                    have hrecShift : ∀ t,
                        t ∈ affinePoints (add p.tail bt) (directions
                          (normalizeRows k tails)) ↔
                        t ∈ affinePoints (add p.tail bt) tails := by
                      intro t
                      apply ih tails (add p.tail bt) t htails
                      rw [length_add, hpTailLen, hbaseBtLen]
                      exact Nat.min_self k
                    have hleftPivot :
                        (xb :: xt) ∈ affinePoints (b :: bt)
                          (directions
                            (some p.tail :: normalizeRows k tails)) ↔
                        (∃ t, xb :: xt = b :: t ∧
                            t ∈ affinePoints bt
                              (directions (normalizeRows k tails))) ∨
                        (∃ t, xb :: xt = (b ^^ true) :: t ∧
                            t ∈ affinePoints (add p.tail bt)
                              (directions (normalizeRows k tails))) :=
                      by
                        simpa only [directions] using
                          (mem_affinePoints_pivot_iff (b := b) (bt := bt)
                            (pt := p.tail)
                            (otails := directions (normalizeRows k tails))
                            (x := xb :: xt))
                    have hrhsList : p :: clearHeads p rest =
                        (true :: p.tail) ::
                          ((clearHeads p rest).map List.tail).map
                            (fun t => false :: t) := by
                      calc
                        p :: clearHeads p rest =
                            (true :: p.tail) :: clearHeads (true :: p.tail) rest :=
                          congrArg (fun q => q :: clearHeads q rest) hpTrue
                        _ = (true :: p.tail) :: clearHeads p rest := by
                          rw [show true :: p.tail = p from hpTrue.symm]
                        _ = (true :: p.tail) ::
                            ((clearHeads p rest).map List.tail).map
                              (fun t => false :: t) :=
                          congrArg (fun z => (true :: p.tail) :: z) hothersForm
                    have hrightEqList :
                        (xb :: xt) ∈ affinePoints (b :: bt)
                          (p :: clearHeads p rest) ↔
                        (xb :: xt) ∈ affinePoints (b :: bt)
                          ((true :: p.tail) ::
                            ((clearHeads p rest).map List.tail).map
                              (fun t => false :: t)) := by
                      rw [hrhsList]
                    have hrightPivot :
                        (xb :: xt) ∈ affinePoints (b :: bt)
                          ((true :: p.tail) ::
                            ((clearHeads p rest).map List.tail).map
                              (fun t => false :: t)) ↔
                        (∃ t, xb :: xt = b :: t ∧
                            t ∈ affinePoints bt
                              ((clearHeads p rest).map List.tail)) ∨
                        (∃ t, xb :: xt = (b ^^ true) :: t ∧
                            t ∈ affinePoints (add p.tail bt)
                              ((clearHeads p rest).map List.tail)) :=
                      mem_affinePoints_pivot_iff
                    calc
                      (xb :: xt) ∈ affinePoints (b :: bt)
                          (directions
                            (some p.tail :: normalizeRows k tails)) ↔
                        (∃ t, xb :: xt = b :: t ∧
                            t ∈ affinePoints bt
                              (directions (normalizeRows k tails))) ∨
                        (∃ t, xb :: xt = (b ^^ true) :: t ∧
                            t ∈ affinePoints (add p.tail bt)
                              (directions (normalizeRows k tails))) :=
                        hleftPivot
                      _ ↔
                        (∃ t, xb :: xt = b :: t ∧
                            t ∈ affinePoints bt
                              ((clearHeads p rest).map List.tail)) ∨
                        (∃ t, xb :: xt = (b ^^ true) :: t ∧
                            t ∈ affinePoints (add p.tail bt)
                              ((clearHeads p rest).map List.tail)) := by
                        constructor
                        · rintro (⟨t, heq, ht⟩ | ⟨t, heq, ht⟩)
                          · exact Or.inl ⟨t, heq, (hrecBt t).mp ht⟩
                          · exact Or.inr ⟨t, heq, (hrecShift t).mp ht⟩
                        · rintro (⟨t, heq, ht⟩ | ⟨t, heq, ht⟩)
                          · exact Or.inl ⟨t, heq, (hrecBt t).mpr ht⟩
                          · exact Or.inr ⟨t, heq, (hrecShift t).mpr ht⟩
                      _ ↔ (xb :: xt) ∈ affinePoints (b :: bt)
                          ((true :: p.tail) ::
                            ((clearHeads p rest).map List.tail).map
                              (fun t => false :: t)) :=
                        hrightPivot.symm
                      _ ↔ (xb :: xt) ∈ affinePoints (b :: bt)
                          (p :: clearHeads p rest) :=
                        hrightEqList.symm
                      _ ↔ (xb :: xt) ∈ affinePoints (b :: bt) rows :=
                        hrightToOthers.symm
                  · have hxne : (xb :: xt).length ≠ k + 1 := by
                      intro h
                      have : xt.length = k := by simpa using h
                      exact hxt this
                    exact ⟨fun h => (notMemDirs (xb :: xt) hxne h).elim,
                      fun h => (notMemRows (xb :: xt) hxne h).elim⟩

def liftCandidate (base : Word) (rows : List Word) : Candidate :=
  { base := base, pivots := normalizeRows base.length rows }

theorem liftCandidate_wellFormed (base : Word) (rows : List Word)
    (hrows : ∀ r ∈ rows, r.length = base.length) :
    (liftCandidate base rows).WellFormed base.length := by
  exact ⟨rfl, normalizeRows_shaped base.length rows hrows⟩

theorem liftCandidate_points_iff (base : Word) (rows : List Word)
    (hrows : ∀ r ∈ rows, r.length = base.length) (x : Word) :
    x ∈ (liftCandidate base rows).points ↔
      x ∈ affinePoints base rows := by
  exact normalizeRows_affinePoints_iff base.length rows base x hrows rfl

/-- An explicit nonempty finite affine space: an offset plus finitely many
direction rows in a fixed-width Boolean register. -/
structure FiniteAffineSpace where
  width : Nat
  base : Word
  rows : List Word
  base_length : base.length = width
  rows_length : ∀ r ∈ rows, r.length = width

def FiniteAffineSpace.carrier (A : FiniteAffineSpace) : Word → Prop :=
  generatedAffineSpace A.base A.rows

def FiniteAffineSpace.candidate (A : FiniteAffineSpace) : Candidate :=
  liftCandidate A.base A.rows

theorem FiniteAffineSpace.candidate_wellFormed (A : FiniteAffineSpace) :
    A.candidate.WellFormed A.width := by
  unfold FiniteAffineSpace.candidate
  rw [← A.base_length]
  exact liftCandidate_wellFormed A.base A.rows
    (fun r hr => (A.rows_length r hr).trans A.base_length.symm)

theorem FiniteAffineSpace.candidate_points_iff (A : FiniteAffineSpace)
    (x : Word) :
    x ∈ A.candidate.points ↔ A.carrier x :=
  liftCandidate_points_iff A.base A.rows
    (fun r hr => (A.rows_length r hr).trans A.base_length.symm) x

theorem FiniteAffineSpace.candidate_genuine (A : FiniteAffineSpace) :
    Genuine A.carrier A.candidate :=
  genuine_of_exact_points (fun w => (A.candidate_points_iff w).symm)

theorem FiniteAffineSpace.carrier_nonempty (A : FiniteAffineSpace) :
    ∃ x, A.carrier x :=
  generatedAffineSpace_nonempty A.base A.rows

theorem FiniteAffineSpace.candidate_spec (A : FiniteAffineSpace) :
    A.candidate.WellFormed A.width ∧
      (∀ x, A.carrier x ↔ x ∈ A.candidate.points) ∧
      Genuine A.carrier A.candidate :=
  ⟨A.candidate_wellFormed, fun x => (A.candidate_points_iff x).symm,
    A.candidate_genuine⟩

/-! ## Bounded binary answer trees and finite leaf tables -/

inductive DecisionTree (α : Type) where
  | leaf : α → DecisionTree α
  | ask : DecisionTree α → DecisionTree α → DecisionTree α

def depth {α : Type} : DecisionTree α → Nat
  | .leaf _ => 0
  | .ask left right => 1 + max (depth left) (depth right)

def leaves {α : Type} : DecisionTree α → List α
  | .leaf x => [x]
  | .ask left right => leaves left ++ leaves right

/-- Enumerate all leaf outputs of a binary answer tree. -/
def answerTable {α : Type} (tree : DecisionTree α) : List α :=
  leaves tree

def runWithAnswers {α : Type} : DecisionTree α → List Bool → Option α
  | .leaf x, _ => some x
  | .ask _ _, [] => none
  | .ask left _, false :: rest => runWithAnswers left rest
  | .ask _ right, true :: rest => runWithAnswers right rest

theorem leaves_length_le_pow_two {α : Type} (tree : DecisionTree α) :
    (leaves tree).length ≤ 2 ^ depth tree := by
  induction tree with
  | leaf x => simp [leaves, depth]
  | ask left right ihl ihr =>
      simp only [leaves, List.length_append, depth]
      have hl : depth left ≤ max (depth left) (depth right) :=
        Nat.le_max_left _ _
      have hr : depth right ≤ max (depth left) (depth right) :=
        Nat.le_max_right _ _
      have hpowl : 2 ^ depth left ≤ 2 ^ max (depth left) (depth right) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hl
      have hpows : 2 ^ depth right ≤ 2 ^ max (depth left) (depth right) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hr
      have hsum : 2 ^ depth left + 2 ^ depth right ≤
          2 * 2 ^ max (depth left) (depth right) := by
        omega
      have hpow : 2 ^ (1 + max (depth left) (depth right)) =
          2 * 2 ^ max (depth left) (depth right) := by
        rw [Nat.add_comm 1 (max (depth left) (depth right)),
          Nat.pow_succ, Nat.mul_comm]
      omega

theorem leaves_length_le_pow_two_of_depth_le {α : Type}
    (tree : DecisionTree α) {k : Nat} (h : depth tree ≤ k) :
    (leaves tree).length ≤ 2 ^ k :=
  Nat.le_trans (leaves_length_le_pow_two tree)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem runWithAnswers_mem_leaves {α : Type} (tree : DecisionTree α)
    (answers : List Bool) (x : α)
    (h : runWithAnswers tree answers = some x) :
    x ∈ leaves tree := by
  induction tree generalizing answers with
  | leaf y =>
      simp only [runWithAnswers, Option.some.injEq] at h
      subst h
      simp [leaves]
  | ask left right ihl ihr =>
      cases answers with
      | nil => simp [runWithAnswers] at h
      | cons bit rest =>
          cases bit with
          | false =>
              have hx : x ∈ leaves left := ihl rest h
              simp [leaves, hx]
          | true =>
              have hx : x ∈ leaves right := ihr rest h
              simp [leaves, hx]

theorem leaf_reachable_by_answers {α : Type} (tree : DecisionTree α)
    {x : α} (hx : x ∈ leaves tree) :
    ∃ answers, runWithAnswers tree answers = some x := by
  induction tree with
  | leaf y =>
      simp only [leaves, List.mem_singleton] at hx
      subst hx
      exact ⟨[], rfl⟩
  | ask left right ihl ihr =>
      simp only [leaves, List.mem_append] at hx
      rcases hx with hleft | hright
      · obtain ⟨answers, hanswers⟩ := ihl hleft
        exact ⟨false :: answers, hanswers⟩
      · obtain ⟨answers, hanswers⟩ := ihr hright
        exact ⟨true :: answers, hanswers⟩

theorem bounded_answerTable_spec {α : Type} (tree : DecisionTree α)
    {k : Nat} (hdepth : depth tree ≤ k) :
    (answerTable tree).length ≤ 2 ^ k ∧
      (∀ answers x, runWithAnswers tree answers = some x →
        x ∈ answerTable tree) ∧
      (∀ x ∈ answerTable tree, ∃ answers,
        runWithAnswers tree answers = some x) :=
  ⟨leaves_length_le_pow_two_of_depth_le tree hdepth,
    fun _ _ h => runWithAnswers_mem_leaves tree _ _ h,
    fun _ hx => leaf_reachable_by_answers tree hx⟩

/-! ## Merging finite tables -/

def mergeTables {α : Type} (tables : List (List α)) : List α :=
  tables.flatten

theorem mem_mergeTables_iff {α : Type} {tables : List (List α)} {a : α} :
    a ∈ mergeTables tables ↔ ∃ table ∈ tables, a ∈ table :=
  List.mem_flatten

theorem mergeTables_length (tables : List (List Nat)) :
    (mergeTables tables).length = (tables.map List.length).sum :=
  List.length_flatten

theorem sum_map_le_const {α : Type} (l : List α) (f : α → Nat)
    (c : Nat) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ c * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      have hx : f x ≤ c := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ c := by
        intro y hy
        exact h y (by simp [hy])
      have hrec := ih hxs
      calc
        f x + (xs.map f).sum ≤ c + c * xs.length :=
          Nat.add_le_add hx hrec
        _ = c * (xs.length + 1) := by
          rw [Nat.mul_succ]
          ac_rfl

theorem mergeTables_length_le {α : Type} (tables : List (List α))
    {tableBound : Nat}
    (hbound : ∀ table ∈ tables, table.length ≤ tableBound) :
    (mergeTables tables).length ≤ tableBound * tables.length := by
  have hlen : (mergeTables tables).length =
      (tables.map List.length).sum := List.length_flatten
  rw [hlen]
  exact sum_map_le_const tables List.length tableBound hbound

theorem mergeTables_contains_of_member {α : Type}
    {tables : List (List α)} {table : List α} {a : α}
    (htable : table ∈ tables) (ha : a ∈ table) :
    a ∈ mergeTables tables :=
  List.mem_flatten.mpr ⟨table, htable, ha⟩

theorem mergeTables_contains_good {α : Type}
    (tables : List (List α)) (good : α → Prop)
    (hne : tables ≠ [])
    (hall : ∀ table ∈ tables, ∃ a ∈ table, good a) :
    ∃ a ∈ mergeTables tables, good a := by
  cases tables with
  | nil => exact (hne rfl).elim
  | cons first rest =>
      obtain ⟨a, ha, hgood⟩ := hall first (by simp)
      exact ⟨a, mergeTables_contains_of_member (by simp) ha, hgood⟩

def mergedAnswerTable {α : Type} (tree : DecisionTree (List α)) : List α :=
  mergeTables (answerTable tree)

theorem mergedAnswerTable_length_le {α : Type}
    (tree : DecisionTree (List α)) {k tableBound : Nat}
    (hdepth : depth tree ≤ k)
    (hbound : ∀ table ∈ answerTable tree, table.length ≤ tableBound) :
    (mergedAnswerTable tree).length ≤ tableBound * 2 ^ k := by
  have hmerge := mergeTables_length_le (answerTable tree) hbound
  have hcount := leaves_length_le_pow_two_of_depth_le tree hdepth
  have hmul := Nat.mul_le_mul_left tableBound hcount
  exact Nat.le_trans hmerge hmul

theorem mergedAnswerTable_contains_leaf_candidate {α : Type}
    (tree : DecisionTree (List α)) (answers : List Bool) (table : List α)
    {a : α} (hpath : runWithAnswers tree answers = some table)
    (ha : a ∈ table) :
    a ∈ mergedAnswerTable tree := by
  have hmemTable : table ∈ answerTable tree :=
    runWithAnswers_mem_leaves tree answers table hpath
  exact mergeTables_contains_of_member hmemTable ha

theorem mergedAnswerTable_contains_true_path_good {α : Type}
    (tree : DecisionTree (List α)) (answers : List Bool) (table : List α)
    (good : α → Prop) (hpath : runWithAnswers tree answers = some table)
    (htable : ∃ a ∈ table, good a) :
    ∃ a ∈ mergedAnswerTable tree, good a := by
  obtain ⟨a, ha, hgood⟩ := htable
  exact ⟨a, mergedAnswerTable_contains_leaf_candidate tree answers table
    hpath ha, hgood⟩

theorem leaves_length_pos {α : Type} (tree : DecisionTree α) :
    0 < (leaves tree).length := by
  induction tree with
  | leaf x => simp [leaves]
  | ask left right ihl _ =>
      simp only [leaves, List.length_append]
      exact Nat.add_pos_left ihl _

theorem answerTable_ne_nil {α : Type} (tree : DecisionTree α) :
    answerTable tree ≠ [] := by
  intro h
  have hpos := leaves_length_pos tree
  rw [answerTable] at h
  rw [h] at hpos
  simp at hpos

theorem mergedAnswerTable_contains_if_all_leaves_good {α : Type}
    (tree : DecisionTree (List α)) (good : α → Prop)
    (hall : ∀ table ∈ answerTable tree, ∃ a ∈ table, good a) :
    ∃ a ∈ mergedAnswerTable tree, good a :=
  mergeTables_contains_good (answerTable tree) good
    (answerTable_ne_nil tree) hall

/-! ## Interface matching the query-compression kernel -/

def inflate : Word → Word → Word
  | [], x => x
  | true :: z, x => dot z x :: x
  | false :: z, b :: x => b :: inflate z x
  | false :: _, [] => []

def decode (history : List Word) (x : Word) : Word :=
  history.foldl (fun w z => inflate z w) x

@[simp] theorem decode_cons (z : Word) (zs : List Word) (x : Word) :
    decode (z :: zs) x = decode zs (inflate z x) := rfl

inductive History : Nat → Nat → List Word → Prop where
  | start (n) : History n n []
  | cut {n k zs z} : History n (k + 1) zs → z.length = k + 1 →
      true ∈ z → History n k (z :: zs)

def valid (check : Word → Bool) (k : Nat) (hs : List Word)
    (w : Word) : Bool :=
  w.length == k && check (decode hs w)

def Models (check : Word → Bool) (k : Nat) (hs : List Word)
    (w : Word) : Prop :=
  valid check k hs w = true

abbrev HullLister := Nat → List Word → List Candidate

/-- Exact `formed` premise shape required by `QueryCompressionKernel`. -/
def FormedHullLister (n : Nat) (listHulls : HullLister) : Prop :=
  ∀ k hs, History n k hs → ∀ a ∈ listHulls k hs,
    Shaped k a.pivots ∧ a.base.length = k

/-- Exact `lists` premise shape required by `QueryCompressionKernel`. -/
def ListsHullLister (check : Word → Bool) (n : Nat)
    (listHulls : HullLister) : Prop :=
  ∀ k hs, History n k hs →
    (∃ w, Models check k hs w) →
    ∃ a ∈ listHulls k hs, Genuine (Models check k hs) a

def mergedTablesLister
    (tablesFor : Nat → List Word → List (List Candidate)) : HullLister :=
  fun k hs => mergeTables (tablesFor k hs)

def mergedTreeLister
    (treesFor : Nat → List Word → DecisionTree (List Candidate)) : HullLister :=
  fun k hs => mergedAnswerTable (treesFor k hs)

theorem mergedTables_yield_kernel_hypotheses
    (check : Word → Bool) {n : Nat}
    (tablesFor : Nat → List Word → List (List Candidate))
    (hformed : ∀ k hs, History n k hs →
      ∀ table ∈ tablesFor k hs, ∀ a ∈ table,
        Shaped k a.pivots ∧ a.base.length = k)
    (hnonempty : ∀ k hs, History n k hs → tablesFor k hs ≠ [])
    (hallGood : ∀ k hs, History n k hs →
      (∃ w, Models check k hs w) →
      ∀ table ∈ tablesFor k hs,
        ∃ a ∈ table, Genuine (Models check k hs) a) :
    FormedHullLister n (mergedTablesLister tablesFor) ∧
      ListsHullLister check n (mergedTablesLister tablesFor) := by
  constructor
  · intro k hs hist a ha
    rw [mergedTablesLister] at ha
    obtain ⟨table, htable, hmem⟩ := List.mem_flatten.mp ha
    exact hformed k hs hist table htable a hmem
  · intro k hs hist sat
    rw [mergedTablesLister]
    exact mergeTables_contains_good (tablesFor k hs)
      (fun a => Genuine (Models check k hs) a)
      (hnonempty k hs hist) (hallGood k hs hist sat)

theorem mergedTree_yield_kernel_hypotheses_all_leaves
    (check : Word → Bool) {n : Nat}
    (treesFor : Nat → List Word → DecisionTree (List Candidate))
    (hformed : ∀ k hs, History n k hs →
      ∀ table ∈ answerTable (treesFor k hs), ∀ a ∈ table,
        Shaped k a.pivots ∧ a.base.length = k)
    (hallGood : ∀ k hs, History n k hs →
      (∃ w, Models check k hs w) →
      ∀ table ∈ answerTable (treesFor k hs),
        ∃ a ∈ table, Genuine (Models check k hs) a) :
    FormedHullLister n (mergedTreeLister treesFor) ∧
      ListsHullLister check n (mergedTreeLister treesFor) := by
  constructor
  · intro k hs hist a ha
    rw [mergedTreeLister] at ha
    obtain ⟨table, htable, hmem⟩ :=
      List.mem_flatten.mp ha
    have hleaf : table ∈ answerTable (treesFor k hs) := by
      simpa [mergedAnswerTable, answerTable] using htable
    exact hformed k hs hist table hleaf a hmem
  · intro k hs hist sat
    rw [mergedTreeLister]
    exact mergedAnswerTable_contains_if_all_leaves_good
      (treesFor k hs) (fun a => Genuine (Models check k hs) a)
      (hallGood k hs hist sat)

theorem mergedTree_yield_kernel_hypotheses_true_path
    (check : Word → Bool) {n : Nat}
    (treesFor : Nat → List Word → DecisionTree (List Candidate))
    (answersFor : ∀ k hs, History n k hs →
      (∃ w, Models check k hs w) → List Bool)
    (hformed : ∀ k hs, History n k hs →
      ∀ table ∈ answerTable (treesFor k hs), ∀ a ∈ table,
        Shaped k a.pivots ∧ a.base.length = k)
    (hpathGood : ∀ k hs (hist : History n k hs)
      (sat : ∃ w, Models check k hs w),
      let tree := treesFor k hs
      let answers := answersFor k hs hist sat
      ∃ table, runWithAnswers tree answers = some table ∧
        ∃ a ∈ table, Genuine (Models check k hs) a) :
    FormedHullLister n (mergedTreeLister treesFor) ∧
      ListsHullLister check n (mergedTreeLister treesFor) := by
  constructor
  · intro k hs hist a ha
    rw [mergedTreeLister] at ha
    obtain ⟨table, htable, hmem⟩ := List.mem_flatten.mp ha
    have hleaf : table ∈ answerTable (treesFor k hs) := by
      simpa [mergedAnswerTable, answerTable] using htable
    exact hformed k hs hist table hleaf a hmem
  · intro k hs hist sat
    let tree := treesFor k hs
    let answers := answersFor k hs hist sat
    obtain ⟨table, hrun, a, ha, hgood⟩ := hpathGood k hs hist sat
    rw [mergedTreeLister]
    exact mergedAnswerTable_contains_true_path_good tree answers table
      (fun a => Genuine (Models check k hs) a) hrun ⟨a, ha, hgood⟩

/-! ## Axiom audit -/

#print axioms FiniteAffineSpace.candidate_spec
#print axioms bounded_answerTable_spec
#print axioms mergedAnswerTable_length_le
#print axioms mergedTables_yield_kernel_hypotheses
#print axioms mergedTree_yield_kernel_hypotheses_all_leaves
#print axioms mergedTree_yield_kernel_hypotheses_true_path

/-!
## Assumptions and boundaries

* **Affine-space input.** `FiniteAffineSpace` is an explicit nonempty affine
  presentation: an offset `base` together with finitely many direction rows.
  The file proves that deterministic Gaussian elimination into a triangular
  `Shaped` schedule preserves the generated point set exactly, and that the
  resulting candidate is a `Genuine` parity hull certificate.  It does not
  extract such an offset/row presentation from an arbitrary CNF, rewrite
  system, circuit, or opaque affine-closure predicate.
* **Answer trees.** `DecisionTree` records only binary branch topology and leaf
  outputs.  Query identities, verifier calls, oracle encodings, and the
  production of a sufficiently long answer transcript are outside this finite
  model.  `mergedTree_yield_kernel_hypotheses_true_path` therefore assumes both
  that the true transcript reaches a leaf and that the reached leaf table
  contains a genuine candidate.  `DecisionTree` does not prove that an
  arbitrary short answer list reaches a leaf (`runWithAnswers` may return
  `none`).
* **Table locality.** The merged-table theorems assume per-history/per-leaf
  genuine-hull guarantees and width/formation guarantees as explicit
  hypotheses.  The strong all-tables theorem assumes the table family at each
  history is nonempty.  Cardinalities are combined only through the finite
  inequality `tableBound * 2 ^ k` (or `tableBound * tables.length`); this is a
  size bound, not an extraction of a polynomial-time algorithm from an
  encoding or a formal complexity-class theorem.
* **Kernel interface.** `Word`, `Schedule`, `Shaped`, `Candidate`, `Genuine`,
  `inflate`, `decode`, `History`, `valid`, `Models`, and `HullLister` mirror
  the corresponding definitions in `QueryCompressionKernel.lean` (and the
  decision-tree operations mirror `OracleTree.lean`).  Because this file is
  intentionally standalone and imports neither sibling module, the constants
  live in namespace `PNP.QueryCompressionBridge`.  A single Lean import graph
  can consume the resulting `FormedHullLister`/`ListsHullLister` pair by
  sharing these definitions or by adding a direct import adapter; this file
  itself does not invoke `QueryCompressionKernel.search_iff`.
* **RREF scope.** `normalizeRows` supplies the finite lift from arbitrary rows
  to a triangular `Shaped` (row-echelon) basis with an exact point-set
  equality proof.  It does not formalize the surrounding parallel NP-query
  protocol, decode a concrete oracle answer tape, or prove full reduced row
  echelon normal-form uniqueness.  Consequently no `P = NP`, oracle-machine
  simulation, running-time, or independence result is proved here.
-/

end PNP.QueryCompressionBridge
