import Lean

/-!
# Finite kernel for affine-hull witness search

This file formalizes the finite core of the candidate-affine-hull witness
search used in query-compression proofs, over the two-element field.

It is self-contained and uses only Lean 4.19's standard library.  The first
section reproduces the finite avoidance engine from `AvoidUnion.lean`; the
repository has no Lake/olean setup, so importing that sibling file directly
would prevent the documented single-file `lean` invocation.
-/

namespace PNP.QueryCompressionKernel

/-! ## Finite bad-list avoidance

Given a family of equal-length finite bad sets, repeatedly choose the half
with smaller count.  If the total incidence count is small enough, the final
word avoids every bad set.
-/

def isPrefix : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

def countHere (p : List Bool) (entries : List (List Bool)) : Nat :=
  (entries.filter (isPrefix p)).length

def chooseBit (p : List Bool) (entries : List (List Bool)) : Bool :=
  if countHere (p ++ [false]) entries ≤ countHere (p ++ [true]) entries then
    false
  else
    true

def descend : Nat → List Bool → List (List Bool) → List Bool
  | 0, p, _ => p
  | r + 1, p, entries =>
      let b := chooseBit p entries
      descend r (p ++ [b]) entries

theorem descend_length (r : Nat) (p : List Bool)
    (entries : List (List Bool)) :
    (descend r p entries).length = p.length + r := by
  induction r generalizing p with
  | zero => simp [descend]
  | succ r ih =>
      change (descend r (p ++ [chooseBit p entries]) entries).length =
        p.length + (r + 1)
      rw [ih (p ++ [chooseBit p entries])]
      simp
      omega

theorem isPrefix_append (p q r : List Bool) :
    isPrefix (p ++ q) (p ++ r) = isPrefix q r := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp [isPrefix, ih]

theorem isPrefix_lt_cases (p w : List Bool)
    (h : isPrefix p w = true) (hlt : p.length < w.length) :
    ∃ (b : Bool) (rest : List Bool), w = p ++ b :: rest := by
  induction p generalizing w with
  | nil =>
      cases w with
      | nil => simp at hlt
      | cons b rest => exact ⟨b, rest, rfl⟩
  | cons a as ih =>
      cases w with
      | nil => simp [isPrefix] at h
      | cons b bs =>
          simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, htail⟩
          have hlt' : as.length < bs.length := by simpa using hlt
          obtain ⟨c, rest, hw⟩ := ih bs htail hlt'
          refine ⟨c, rest, ?_⟩
          simp [hw]

theorem filter_isPrefix_split (p w : List Bool)
    (h : isPrefix p w = true) (hlt : p.length < w.length) :
    (if isPrefix (p ++ [false]) w = true then 1 else 0) +
      (if isPrefix (p ++ [true]) w = true then 1 else 0) = 1 := by
  obtain ⟨b, rest, rfl⟩ := isPrefix_lt_cases p w h hlt
  rw [isPrefix_append, isPrefix_append]
  cases b <;> simp [isPrefix]

theorem isPrefix_of_append_bit (p w : List Bool) (b : Bool)
    (h : isPrefix (p ++ [b]) w = true) :
    isPrefix p w = true := by
  induction p generalizing w with
  | nil => rfl
  | cons a as ih =>
      cases w with
      | nil => simp [isPrefix] at h
      | cons c cs =>
          simp only [List.cons_append, isPrefix, Bool.and_eq_true,
            beq_iff_eq] at h ⊢
          exact ⟨h.1, ih cs h.2⟩

theorem countHere_split (p : List Bool) (entries : List (List Bool))
    (hwords : ∀ w, w ∈ entries → p.length < w.length) :
    countHere p entries =
      countHere (p ++ [false]) entries +
        countHere (p ++ [true]) entries := by
  induction entries with
  | nil => rfl
  | cons w ws ih =>
      have hw : p.length < w.length := hwords w (by simp)
      have hws : ∀ x, x ∈ ws → p.length < x.length := by
        intro x hx
        exact hwords x (by simp [hx])
      by_cases hp : isPrefix p w = true
      · have hsplit := filter_isPrefix_split p w hp hw
        cases h0 : isPrefix (p ++ [false]) w <;>
          cases h1 : isPrefix (p ++ [true]) w
        · simp [h0, h1] at hsplit
        · have hrec : countHere p ws =
              countHere (p ++ [false]) ws + countHere (p ++ [true]) ws :=
            ih hws
          simp [countHere, List.filter_cons, hp, h0, h1] at hrec ⊢
          omega
        · have hrec : countHere p ws =
              countHere (p ++ [false]) ws + countHere (p ++ [true]) ws :=
            ih hws
          simp [countHere, List.filter_cons, hp, h0, h1] at hrec ⊢
          omega
        · simp [h0, h1] at hsplit
      · have hpfalse : isPrefix p w = false := by
          cases h : isPrefix p w
          · rfl
          · exact (hp h).elim
        have h0false : isPrefix (p ++ [false]) w = false := by
          cases h : isPrefix (p ++ [false]) w
          · rfl
          · have hpref := isPrefix_of_append_bit p w false h
            rw [hpfalse] at hpref
            cases hpref
        have h1false : isPrefix (p ++ [true]) w = false := by
          cases h : isPrefix (p ++ [true]) w
          · rfl
          · have hpref := isPrefix_of_append_bit p w true h
            rw [hpfalse] at hpref
            cases hpref
        simpa [countHere, List.filter_cons, hpfalse, h0false, h1false]
          using ih hws

theorem countHere_choose_le (p : List Bool) (entries : List (List Bool))
    (hwords : ∀ w, w ∈ entries → p.length < w.length) :
    2 * countHere (p ++ [chooseBit p entries]) entries ≤
      countHere p entries := by
  unfold chooseBit
  split
  · rename_i hle
    have hsplit := countHere_split p entries hwords
    omega
  · rename_i hgt
    have hsplit := countHere_split p entries hwords
    omega

theorem descend_count_bound (r : Nat) (p : List Bool)
    (entries : List (List Bool))
    (hwords : ∀ w, w ∈ entries → p.length + r = w.length) :
    countHere (descend r p entries) entries * 2 ^ r ≤ countHere p entries := by
  induction r generalizing p with
  | zero =>
      simp [descend]
  | succ r ih =>
      let b := chooseBit p entries
      have hprefix : ∀ w, w ∈ entries → p.length < w.length := by
        intro w hw
        have h := hwords w hw
        omega
      have hchoose := countHere_choose_le p entries hprefix
      have hrest := ih (p ++ [b]) (by
        intro w hw
        have h := hwords w hw
        simp only [List.length_append, List.length_singleton] at h ⊢
        omega)
      change countHere (descend r (p ++ [b]) entries) entries *
          2 ^ (r + 1) ≤ countHere p entries
      rw [Nat.pow_succ]
      calc
        countHere (descend r (p ++ [b]) entries) entries *
            (2 ^ r * 2) =
            (countHere (descend r (p ++ [b]) entries) entries * 2 ^ r) *
              2 := by ac_rfl
        _ ≤ countHere (p ++ [b]) entries * 2 :=
          Nat.mul_le_mul_right 2 hrest
        _ = 2 * countHere (p ++ [b]) entries := by rw [Nat.mul_comm]
        _ ≤ countHere p entries := hchoose

theorem isPrefix_eq_of_length_eq (u v : List Bool)
    (hl : u.length = v.length) (h : isPrefix u v = true) : u = v := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => rfl
      | cons _ _ => simp at hl
  | cons a as ih =>
      cases v with
      | nil => simp at hl
      | cons b bs =>
          simp only [isPrefix, Bool.and_eq_true, beq_iff_eq] at h
          rcases h with ⟨rfl, htail⟩
          have hlen : as.length = bs.length := by simpa using hl
          rw [ih bs hlen htail]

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

theorem avoid_finite_bad_lists (m D K : Nat)
    (hK : K < 2 ^ D) (hm : D < m)
    (bad : List (List (List Bool)))
    (hbadCount : bad.length ≤ K)
    (hbadSize : ∀ B, B ∈ bad → B.length ≤ 2 ^ (m - D - 1))
    (hbadWords : ∀ B, B ∈ bad → ∀ w, w ∈ B → w.length = m) :
    let v := descend m [] bad.flatten
    v.length = m ∧ ∀ B, B ∈ bad → v ∉ B := by
  intro v
  let entries := bad.flatten
  have hentryWords : ∀ w, w ∈ entries → w.length = m := by
    intro w hw
    rcases List.mem_flatten.mp hw with ⟨B, hB, hwB⟩
    exact hbadWords B hB w hwB
  have hfloat :
      entries.length = (bad.map (fun B => B.length)).sum := by
    exact List.length_flatten
  have hlistLe :
      (bad.map (fun B => B.length)).sum ≤
        (2 ^ (m - D - 1)) * bad.length := by
    exact sum_map_le_const bad (fun B => B.length)
      (2 ^ (m - D - 1)) hbadSize
  have hlenLe : entries.length ≤ K * 2 ^ (m - D - 1) := by
    calc
      entries.length = (bad.map (fun B => B.length)).sum := hfloat
      _ ≤ 2 ^ (m - D - 1) * bad.length := hlistLe
      _ = bad.length * 2 ^ (m - D - 1) := Nat.mul_comm _ _
      _ ≤ K * 2 ^ (m - D - 1) :=
        Nat.mul_le_mul_right _ hbadCount
  have hpowPos : 0 < 2 ^ (m - D - 1) :=
    Nat.pow_pos (by decide : 0 < 2)
  have hDadd : D + (m - D - 1) = m - 1 := by omega
  have hstrict : entries.length < 2 ^ (m - 1) := by
    calc
      entries.length ≤ K * 2 ^ (m - D - 1) := hlenLe
      _ < 2 ^ D * 2 ^ (m - D - 1) :=
        Nat.mul_lt_mul_of_pos_right hK hpowPos
      _ = 2 ^ (D + (m - D - 1)) := (Nat.pow_add 2 D (m - D - 1)).symm
      _ = 2 ^ (m - 1) := by rw [hDadd]
  have hbound := descend_count_bound m [] entries (by
    intro w hw
    simpa using (hentryWords w hw).symm)
  have hentriesLen : countHere [] entries = entries.length := by
    simp [countHere, isPrefix]
  have hbound' : countHere v entries * 2 ^ m ≤ entries.length := by
    rw [← hentriesLen]
    exact hbound
  have hfinalMul : countHere v entries * 2 ^ m < 2 ^ (m - 1) :=
    Nat.lt_of_le_of_lt hbound' hstrict
  have hmpos : 0 < m := by omega
  have hmEq : m = (m - 1) + 1 := by omega
  have hmul :
      (2 * countHere v entries) * 2 ^ (m - 1) <
        1 * 2 ^ (m - 1) := by
    have hp : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv => lhs; rw [hmEq]
      rw [Nat.pow_succ]
      omega
    rw [hp] at hfinalMul
    have : countHere v entries * (2 * 2 ^ (m - 1)) =
        (2 * countHere v entries) * 2 ^ (m - 1) := by ac_rfl
    rw [this] at hfinalMul
    simpa using hfinalMul
  have hcancel := Nat.lt_of_mul_lt_mul_right hmul
  have hcountZero : countHere v entries = 0 := by omega
  constructor
  · simpa [v] using descend_length m [] entries
  · intro B hB hvB
    have hvlen : v.length = m := by
      simpa [v] using descend_length m [] entries
    have hpref : isPrefix v v = true := by
      induction v with
      | nil => rfl
      | cons a as ih => simp [isPrefix, ih]
    have hmem : v ∈ entries := List.mem_flatten.mpr ⟨B, hB, hvB⟩
    have hmemFilter : v ∈ entries.filter (isPrefix v) :=
      List.mem_filter.mpr ⟨hmem, hpref⟩
    have hpos : 0 < countHere v entries :=
      List.length_pos_of_mem hmemFilter
    omega

/-! ## Explicit binary affine spaces with triangular bases -/

abbrev Word := List Bool
abbrev Schedule := List (Option Word)

/-- Modulo-two dot product. -/
def dot : Word → Word → Bool
  | a :: as, b :: bs => (a && b) ^^ dot as bs
  | _, _ => false

/-- Vector addition over `GF(2)`. -/
def add (a b : Word) : Word := List.zipWith Bool.xor a b

@[simp] theorem dot_nil_left (z : Word) : dot [] z = false := by
  cases z <;> rfl

@[simp] theorem dot_nil_right (x : Word) : dot x [] = false := by
  cases x <;> rfl

@[simp] theorem add_cons (a b : Bool) (x y : Word) :
    add (a :: x) (b :: y) = (a ^^ b) :: add x y := rfl

@[simp] theorem length_add (x y : Word) :
    (add x y).length = min x.length y.length := List.length_zipWith

theorem dot_add {x y : Word} (z : Word) (h : x.length = y.length) :
    dot (add x y) z = (dot x z ^^ dot y z) := by
  induction x generalizing y z with
  | nil =>
      cases y with
      | nil => simp [add]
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

/-- The affine points over `GF(2)` obtained by adding any subset of rows to
the offset. -/
inductive AffinePoint : List Word → Word → Word → Prop where
  | base (a : Word) : AffinePoint [] a a
  | skip {r rs a x} : AffinePoint rs a x → AffinePoint (r :: rs) a x
  | take {r rs a x} : AffinePoint rs a x → AffinePoint (r :: rs) a (add r x)

def affinePoints (a : Word) : List Word → List Word
  | [] => [a]
  | r :: rs =>
      let tail := affinePoints a rs
      tail ++ tail.map (fun x => add r x)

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
      simp only [affinePoints, List.mem_append, List.mem_map]
      constructor
      · rintro (hx | ⟨y, hy, rfl⟩)
        · exact .skip ((ih x).mp hx)
        · exact .take ((ih y).mp hy)
      · intro h
        cases h with
        | skip hx => exact Or.inl ((ih x).mpr hx)
        | take hx => exact Or.inr ⟨_, (ih _).mpr hx, rfl⟩

theorem affinePoints_length (a : Word) (rows : List Word) :
    (affinePoints a rows).length = 2 ^ rows.length := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      simp [affinePoints, ih, Nat.pow_succ]
      omega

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

/-- A triangular schedule.  A `none` entry contributes a free coordinate;
`some r` contributes a pivot equation with trailing coefficients `r`. -/
def directions : Schedule → List Word
  | [] => []
  | none :: ps => (directions ps).map (false :: ·)
  | some r :: ps => (true :: r) :: (directions ps).map (false :: ·)

def rank : Schedule → Nat
  | [] => 0
  | none :: rest => rank rest
  | some _ :: rest => rank rest + 1

@[simp] theorem rank_none (rest : Schedule) : rank (none :: rest) = rank rest := rfl

@[simp] theorem rank_some (r : Word) (rest : Schedule) :
    rank (some r :: rest) = rank rest + 1 := rfl

theorem rank_le_length (steps : Schedule) : rank steps ≤ steps.length := by
  induction steps with
  | nil => decide
  | cons p ps ih =>
      cases p <;> simp only [rank_none, rank_some, List.length_cons] <;> omega

theorem rank_append (xs ys : Schedule) :
    rank (xs ++ ys) = rank xs + rank ys := by
  induction xs with
  | nil => simp [rank]
  | cons x xs ih => cases x <;> simp [ih, Nat.add_right_comm]

@[simp] theorem rank_reverse (xs : Schedule) :
    rank xs.reverse = rank xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, rank_append, ih]
      cases x <;> rfl

theorem directions_length (ps : Schedule) :
    (directions ps).length = rank ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [directions, ih]

theorem directions_length_le (ps : Schedule) : (directions ps).length ≤ ps.length := by
  rw [directions_length]
  exact rank_le_length ps

def equation (p : Option Word) (b : Bool) (suffix : Word) : Prop :=
  match p with
  | none => True
  | some r => b = dot r suffix

def satisfies : Schedule → Word → Prop
  | [], _ => True
  | _ :: _, [] => False
  | p :: ps, b :: suffix => equation p b suffix ∧ satisfies ps suffix

def orthogonal (rows : List Word) (z : Word) : Prop :=
  ∀ row ∈ rows, dot row z = false

theorem satisfies_directions {ps : Schedule} {z : Word}
    (hz : z.length = ps.length) :
    satisfies ps z ↔ orthogonal (directions ps) z := by
  induction ps generalizing z with
  | nil =>
      cases z with
      | nil => simp [satisfies, directions, orthogonal]
      | cons _ _ => simp at hz
  | cons p ps ih =>
      cases z with
      | nil => simp at hz
      | cons b z =>
          have hzTail : z.length = ps.length := by simpa using hz
          cases p with
          | none =>
              simp only [satisfies, equation, directions, orthogonal, List.mem_map]
              constructor
              · rintro ⟨_, hs⟩
                have ho := (ih (z := z) hzTail).mp hs
                intro row hrow
                rcases hrow with ⟨tail, htail, rfl⟩
                simpa [dot] using ho tail htail
              · intro hall
                have ho : orthogonal (directions ps) z := by
                  intro tail htail
                  simpa [dot] using hall (false :: tail)
                    ⟨tail, htail, rfl⟩
                exact ⟨True.intro, (ih (z := z) hzTail).mpr ho⟩
          | some r =>
              simp only [satisfies, equation, directions, orthogonal,
                List.mem_cons, List.mem_map]
              constructor
              · rintro ⟨hb, hs⟩ row hrow
                rcases hrow with rfl | ⟨tail, htail, rfl⟩
                · change (b ^^ dot r z) = false
                  cases b <;> cases hv : dot r z <;>
                    first | rfl | (rw [hv] at hb; contradiction)
                · have ho := (ih (z := z) hzTail).mp hs
                  simpa [dot] using ho tail htail
              · intro hall
                have hhead := hall (true :: r) (Or.inl rfl)
                change (b ^^ dot r z) = false at hhead
                have hb : b = dot r z := by
                  cases b <;> cases hv : dot r z <;>
                    first
                    | rfl
                    | (rw [hv] at hhead; contradiction)
                have ho : orthogonal (directions ps) z := by
                  intro tail htail
                  simpa [dot] using hall (false :: tail)
                    (Or.inr ⟨tail, htail, rfl⟩)
                exact ⟨hb, (ih (z := z) hzTail).mpr ho⟩

/-- Duplicate-free reference enumeration of all masks satisfying a schedule. -/
def kernel : Schedule → List Word
  | [] => [[]]
  | none :: ps =>
      let tail := kernel ps
      tail.map (false :: ·) ++ tail.map (true :: ·)
  | some r :: ps => (kernel ps).map (fun z => dot r z :: z)

theorem mem_kernel {ps : Schedule} {z : Word} :
    z ∈ kernel ps ↔ z.length = ps.length ∧ satisfies ps z := by
  induction ps generalizing z with
  | nil => simp [kernel, satisfies]
  | cons p ps ih =>
      cases z with
      | nil => cases p <;> simp [kernel]
      | cons b z =>
          cases p with
          | none =>
              cases b <;> simp [kernel, satisfies, equation, ih]
          | some r =>
              simp only [kernel, List.mem_map, List.cons.injEq, List.length_cons,
                Nat.add_right_cancel_iff, satisfies, equation]
              constructor
              · rintro ⟨_, hm, hb, rfl⟩
                exact ⟨(ih.mp hm).1, hb.symm, (ih.mp hm).2⟩
              · rintro ⟨hlen, hb, hs⟩
                exact ⟨z, ih.mpr ⟨hlen, hs⟩, hb.symm, rfl⟩

theorem length_kernel (ps : Schedule) :
    (kernel ps).length = 2 ^ (ps.length - rank ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases p with
      | none =>
          simp only [kernel, List.length_append, List.length_map, ih,
            List.length_cons, rank_none]
          rw [show ps.length + 1 - rank ps = (ps.length - rank ps) + 1 by
            have := rank_le_length ps
            omega, Nat.pow_succ, Nat.mul_two]
      | some r => simp [kernel, ih]

theorem nodup_prepend {head : Word → Bool} {zs : List Word}
    (h : zs.Nodup) : (zs.map (fun z => head z :: z)).Nodup := by
  induction zs with
  | nil => simp
  | cons z zs ih =>
      rcases List.nodup_cons.mp h with ⟨hn, hzs⟩
      apply List.nodup_cons.mpr
      refine ⟨?_, ih hzs⟩
      rintro hm
      obtain ⟨w, hw, he⟩ := List.mem_map.mp hm
      exact hn ((List.cons.inj he).2 ▸ hw)

theorem nodup_prepend_both {zs : List Word} (h : zs.Nodup) :
    (zs.map (false :: ·) ++ zs.map (true :: ·)).Nodup := by
  have aux {xs ys : List Word} (hx : xs.Nodup) (hy : ys.Nodup)
      (hd : ∀ x ∈ xs, x ∉ ys) : (xs ++ ys).Nodup := by
    induction xs with
    | nil => exact hy
    | cons x xs ih =>
        obtain ⟨hn, ht⟩ := List.nodup_cons.mp hx
        exact List.nodup_cons.mpr
          ⟨fun hm => (List.mem_append.mp hm).elim hn
              (hd x List.mem_cons_self),
            ih ht (fun y hy => hd y (List.mem_cons_of_mem _ hy))⟩
  apply aux (nodup_prepend h) (nodup_prepend h)
  intro x hx hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
  obtain ⟨_, _, he⟩ := List.mem_map.mp hy
  cases he

theorem nodup_kernel (ps : Schedule) : (kernel ps).Nodup := by
  induction ps with
  | nil => simp [kernel]
  | cons p ps ih =>
      cases p with
      | none => exact nodup_prepend_both ih
      | some r => exact nodup_prepend ih

theorem mem_kernel_directions (ps : Schedule) (z : Word) :
    z ∈ kernel ps ↔ z.length = ps.length ∧ orthogonal (directions ps) z := by
  rw [mem_kernel]
  constructor
  · rintro ⟨hlen, hs⟩
    exact ⟨hlen, (satisfies_directions hlen).mp hs⟩
  · rintro ⟨hlen, ho⟩
    exact ⟨hlen, (satisfies_directions hlen).mpr ho⟩

/-! ## Shaped candidate bases and finite point enumeration -/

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

theorem Candidate.points_length (a : Candidate) :
    a.points.length = 2 ^ a.dimension :=
  affinePoints_length a.base a.basis

theorem Candidate.mem_points_iff (a : Candidate) (x : Word) :
    x ∈ a.points ↔ AffinePoint a.basis a.base x :=
  mem_affinePoints_iff a.base a.basis x

theorem Candidate.points_width {n : Nat} {a : Candidate}
    (hw : a.WellFormed n) {x : Word} (hx : x ∈ a.points) :
    x.length = n := by
  rw [Candidate.mem_points_iff] at hx
  exact hx.width (hw.2.basis_width) hw.1

def Candidate.Splits (a : Candidate) (z : Word) : Prop :=
  ∀ b : Bool, ∃ w ∈ a.points, dot z w = b

def Candidate.constantMasks (a : Candidate) : List Word :=
  kernel a.pivots

theorem Candidate.constantMasks_length {n : Nat} {a : Candidate}
    (hw : a.WellFormed n) :
    a.constantMasks.length = 2 ^ (n - a.dimension) := by
  simp only [Candidate.constantMasks, length_kernel, Candidate.dimension,
    Candidate.basis, directions_length, hw.2.length]

theorem Candidate.mem_constantMasks_iff {n : Nat} {a : Candidate}
    (hw : a.WellFormed n) (z : Word) :
    z ∈ a.constantMasks ↔ z.length = n ∧ orthogonal a.basis z := by
  rw [Candidate.constantMasks, mem_kernel_directions]
  constructor
  · rintro ⟨hlen, ho⟩
    exact ⟨hlen.trans hw.2.length, ho⟩
  · rintro ⟨hlen, ho⟩
    exact ⟨hlen.trans hw.2.length.symm, ho⟩

theorem affine_orthogonal {rows : List Word} {a x z : Word}
    (p : AffinePoint rows a x)
    (hw : ∀ r ∈ rows, r.length = a.length)
    (h : orthogonal rows z) :
    x.length = a.length ∧ dot x z = dot a z := by
  induction p with
  | base => simp
  | skip _ ih =>
      exact ih (fun r hr => hw r (List.mem_cons_of_mem _ hr))
        (fun r hr => h r (List.mem_cons_of_mem _ hr))
  | @take r rs a x _ ih =>
      obtain ⟨hlen, hdot⟩ := ih
        (fun s hs => hw s (List.mem_cons_of_mem _ hs))
        (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hr := hw r List.mem_cons_self
      rw [length_add, hr, hlen, Nat.min_self,
        dot_add z (hr.trans hlen.symm), h r List.mem_cons_self, hdot]
      simp

theorem orthogonal_or_direction (rows : List Word) (z : Word) :
    orthogonal rows z ∨ ∃ r ∈ rows, dot r z = true := by
  induction rows with
  | nil => exact Or.inl (by simp [orthogonal])
  | cons r rs ih =>
      cases h : dot r z with
      | true => exact Or.inr ⟨r, List.mem_cons_self, h⟩
      | false =>
          rcases ih with good | ⟨s, hs, hv⟩
          · exact Or.inl (fun s hs => (List.mem_cons.mp hs).elim
              (· ▸ h) (good s))
          · exact Or.inr ⟨s, List.mem_cons_of_mem _ hs, hv⟩

theorem Candidate.splits_iff {n : Nat} {a : Candidate}
    (hw : a.WellFormed n) (z : Word) :
    a.Splits z ↔ ¬ orthogonal a.basis z := by
  constructor
  · intro both good
    obtain ⟨x, hx, hdot⟩ := both (!dot a.base z)
    have hx' := (Candidate.mem_points_iff a x).mp hx
    have he := (affine_orthogonal hx' (fun r hr =>
        (hw.2.basis_width r hr).trans hw.1.symm) good).2
    rw [dot_comm z x] at hdot
    cases hv : dot a.base z <;> simp_all
  · intro bad b
    obtain good | ⟨r, hr, hv⟩ := orthogonal_or_direction a.basis z
    · exact False.elim (bad good)
    have hrw := hw.2.basis_width r hr
    have hd := dot_add z (hrw.trans hw.1.symm)
    rw [hv] at hd
    by_cases hb : dot a.base z = b
    · have hmem : a.base ∈ a.points :=
        (Candidate.mem_points_iff a a.base).mpr (AffinePoint.offset _ _)
      exact ⟨a.base, hmem, by rw [dot_comm]; exact hb⟩
    · have hmem : add r a.base ∈ a.points :=
        (Candidate.mem_points_iff a _).mpr
          (AffinePoint.direction a.base hr)
      refine ⟨add r a.base, hmem, ?_⟩
      rw [dot_comm]
      rw [hd]
      cases b <;> cases hval : dot a.base z <;> simp_all

/-! ## Parity hulls and codimension-one cuts -/

/-- The intersection of all parity hyperplanes containing `S`.  Over `GF(2)`
this is the affine hull of `S`. -/
def ParityHull (S : Word → Prop) (x : Word) : Prop :=
  ∀ z b, (∀ y, S y → dot z y = b) → dot z x = b

/-- `A` is a genuine hull certificate for `S`: it covers every member of `S`,
and every point of `A` lies in every parity hyperplane containing `S`. -/
def Genuine (S : Word → Prop) (a : Candidate) : Prop :=
  (∀ w, S w → w ∈ a.points) ∧
  (∀ w, w ∈ a.points → ParityHull S w)

theorem attained_on_witness {S : Word → Prop} {x z : Word} {b : Bool}
    (hx : ParityHull S x) (hb : dot z x = b) :
    ∃ y, S y ∧ dot z y = b := by
  by_cases h : ∃ y, S y ∧ dot z y = b
  · exact h
  · exfalso
    have hall : ∀ y, S y → dot z y = !b := by
      intro y hy
      have hn : dot z y ≠ b := by
        intro he
        exact h ⟨y, hy, he⟩
      cases hyv : dot z y <;> cases b <;> simp_all
    have hx' := hx z (!b) hall
    cases b <;> simp_all

theorem genuine_nonempty {S : Word → Prop} {a : Candidate}
    (ha : Genuine S a) : ∃ w, S w := by
  have hbase : a.base ∈ a.points :=
    (Candidate.mem_points_iff a a.base).mpr (AffinePoint.offset _ _)
  have hh := ha.2 a.base hbase
  obtain ⟨w, hw, _⟩ := attained_on_witness hh (z := []) (b := false) (by simp [dot])
  exact ⟨w, hw⟩

/-- A nonconstant parity on a genuine hull is attained on both sides by real
witnesses, and every witness on a chosen side remains a witness after the cut. -/
theorem genuine_split_attains
    {S : Word → Prop} {a : Candidate} {z : Word}
    (ha : Genuine S a) (hsplit : a.Splits z) :
    ∀ b : Bool, ∃ w, S w ∧ dot z w = b := by
  intro b
  obtain ⟨x, hx, hxb⟩ := hsplit b
  exact attained_on_witness (ha.2 x hx) hxb

/-- Restricting to one side of a hyperplane gives a genuine hull inside the
old hull and inside that hyperplane; the opposite side also has a hull point. -/
theorem prune_hull_contract
    {S : Word → Prop} {a : Candidate} {z : Word} (b : Bool)
    (ha : Genuine S a) (hsplit : a.Splits z) :
    let T := fun x => S x ∧ dot z x = b
    (∃ x, T x) ∧
      (∀ x, ParityHull T x → ParityHull S x ∧ dot z x = b) ∧
      (∃ x ∈ a.points, dot z x = !b) := by
  intro T
  obtain ⟨w, hw, hwb⟩ := genuine_split_attains ha hsplit b
  obtain ⟨q, hq, hqb⟩ := hsplit (!b)
  refine ⟨⟨w, hw, hwb⟩, ?_, ⟨q, hq, hqb⟩⟩
  intro x hx
  constructor
  · intro u c hconst
    apply hx u c
    intro y hy
    exact hconst y hy.1
  · exact hx z b (fun y hy => hy.2)

/-! ## Polynomial avoidance from bad-mask incidence counts -/

/-- For one candidate, `constantMasks` is the complete duplicate-free list of
masks on which its parity is constant.  Its cardinality is `2^(n - dim)`. -/
def badMaskLists (cands : List Candidate) :
    List (List Word) :=
  cands.map (fun a => Candidate.constantMasks a)

/-- The mask constructed by the finite conditional-expectation descent. -/
def avoidingMask (n : Nat) (cands : List Candidate) : Word :=
  descend n [] (badMaskLists cands).flatten

theorem bad_mask_incidence_bound {n d : Nat} (hd : d < n)
    (cands : List Candidate)
    (hwf : ∀ a ∈ cands, a.WellFormed n)
    (hhigh : ∀ a ∈ cands, d < a.dimension)
    (hfew : cands.length < 2 ^ d) :
    let entries := (badMaskLists cands).flatten
    entries.length ≤ cands.length * 2 ^ (n - d - 1) ∧
      entries.length < 2 ^ n := by
  intro entries
  have hlength : entries.length =
      (cands.map (fun a => (Candidate.constantMasks a).length)).sum := by
    dsimp [entries, badMaskLists]
    rw [List.length_flatten]
    change ((cands.map (fun a => Candidate.constantMasks a)).map List.length).sum = _
    rw [List.map_map]
    rfl
  have hlist : (cands.map (fun a => (Candidate.constantMasks a).length)).sum ≤
      cands.length * 2 ^ (n - d - 1) := by
    have hsize : ∀ a ∈ cands,
        (Candidate.constantMasks a).length ≤ 2 ^ (n - d - 1) := by
      intro a ha
      rw [Candidate.constantMasks_length (hwf a ha)]
      have hdim := hhigh a ha
      have hsub : n - a.dimension ≤ n - d - 1 := by omega
      exact Nat.pow_le_pow_right (by decide : 0 < 2) hsub
    calc
      (cands.map (fun a => (Candidate.constantMasks a).length)).sum
          ≤ 2 ^ (n - d - 1) * cands.length :=
        sum_map_le_const cands
          (fun a => (Candidate.constantMasks a).length)
          (2 ^ (n - d - 1)) hsize
      _ = cands.length * 2 ^ (n - d - 1) := Nat.mul_comm _ _
  have hle : entries.length ≤ cands.length * 2 ^ (n - d - 1) := by
    rw [hlength]
    exact hlist
  have hpowpos : 0 < 2 ^ (n - d - 1) :=
    Nat.pow_pos (by decide : 0 < 2)
  have hstrict1 : entries.length < 2 ^ d * 2 ^ (n - d - 1) := by
    exact Nat.lt_of_le_of_lt hle
      (Nat.mul_lt_mul_of_pos_right hfew hpowpos)
  have hstrict2 : entries.length < 2 ^ (n - 1) := by
    calc
      entries.length < 2 ^ d * 2 ^ (n - d - 1) := hstrict1
      _ = 2 ^ (d + (n - d - 1)) := (Nat.pow_add 2 d (n - d - 1)).symm
      _ = 2 ^ (n - 1) := by congr 1; omega
  have hltPow : 2 ^ (n - 1) < 2 ^ n := by
    have hn : n = (n - 1) + 1 := by omega
    conv => rhs; rw [hn]
    exact Nat.pow_lt_pow_succ (by decide : 1 < 2)
  exact ⟨hle, Nat.lt_trans hstrict2 hltPow⟩

theorem avoiding_mask_spec {n d : Nat} (hd : d < n)
    (cands : List Candidate)
    (hwf : ∀ a ∈ cands, a.WellFormed n)
    (hhigh : ∀ a ∈ cands, d < a.dimension)
    (hfew : cands.length < 2 ^ d) :
    let z := avoidingMask n cands
    z.length = n ∧ ∀ a ∈ cands, a.Splits z := by
  intro z
  let bad := badMaskLists cands
  have hK : cands.length < 2 ^ d := hfew
  have hbadCount : bad.length ≤ cands.length := by
    simp [bad, badMaskLists]
  have hbadSize : ∀ B, B ∈ bad → B.length ≤ 2 ^ (n - d - 1) := by
    intro B hB
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hB
    rw [Candidate.constantMasks_length (hwf a ha)]
    have hsub : n - a.dimension ≤ n - d - 1 := by
      have := hhigh a ha
      omega
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hsub
  have hbadWords : ∀ B, B ∈ bad → ∀ w, w ∈ B → w.length = n := by
    intro B hB w hw
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hB
    exact (Candidate.mem_constantMasks_iff (hwf a ha) w).mp hw |>.1
  have havoid := avoid_finite_bad_lists n d cands.length hK hd bad
    hbadCount hbadSize hbadWords
  have hzlen : z.length = n := by
    simpa [z, avoidingMask, bad, badMaskLists] using havoid.1
  refine ⟨hzlen, ?_⟩
  intro a ha
  apply (Candidate.splits_iff (hwf a ha) z).mpr
  intro ho
  have hmemMask : z ∈ Candidate.constantMasks a :=
    (Candidate.mem_constantMasks_iff (hwf a ha) z).mpr ⟨hzlen, ho⟩
  have hB : Candidate.constantMasks a ∈ bad :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hnot : z ∉ Candidate.constantMasks a := by
    simpa [z, avoidingMask, bad, badMaskLists] using
      havoid.2 (Candidate.constantMasks a) hB
  exact hnot hmemMask

/-! ## Deterministic polynomial-stage splitting -/

structure WeightedCandidate where
  steps : Schedule
  weight : Nat

def wadvance (b : Bool) (suffix : Word) (c : WeightedCandidate) :
    WeightedCandidate :=
  match c.steps with
  | [] => c
  | none :: ps => ⟨ps, c.weight⟩
  | some row :: ps =>
      ⟨ps, if b == dot row suffix then c.weight + c.weight else 0⟩

def wscore (cs : List WeightedCandidate) : Nat :=
  (cs.map WeightedCandidate.weight).sum

def wbranch (b : Bool) (suffix : Word) (cs : List WeightedCandidate) :
    List WeightedCandidate :=
  cs.map (wadvance b suffix)

def wchoose (suffix : Word) (cs : List WeightedCandidate) :
    Bool × List WeightedCandidate :=
  let left := wbranch false suffix cs
  let right := wbranch true suffix cs
  if wscore left ≤ wscore right then (false, left) else (true, right)

def fillMask : Nat → Word → List WeightedCandidate →
    Word × List WeightedCandidate
  | 0, suffix, cs => (suffix, cs)
  | n + 1, suffix, cs =>
      let (b, next) := wchoose suffix cs
      fillMask n (b :: suffix) next

theorem wadvance_weights (suffix : Word) (c : WeightedCandidate) :
    (wadvance false suffix c).weight + (wadvance true suffix c).weight =
      c.weight + c.weight := by
  cases c with
  | mk ps w =>
      cases ps with
      | nil => rfl
      | cons p ps =>
          cases p with
          | none => rfl
          | some row =>
              cases h : dot row suffix <;> simp [wadvance, h]

theorem wscore_branches (suffix : Word) (cs : List WeightedCandidate) :
    wscore (wbranch false suffix cs) +
        wscore (wbranch true suffix cs) =
      2 * wscore cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      change ((wadvance false suffix c).weight +
          wscore (wbranch false suffix cs)) +
        ((wadvance true suffix c).weight +
          wscore (wbranch true suffix cs)) =
        2 * (c.weight + wscore cs)
      have h := wadvance_weights suffix c
      omega

theorem wchoose_spec (suffix : Word) (cs : List WeightedCandidate) :
    ∃ b, wchoose suffix cs = (b, wbranch b suffix cs) ∧
      wscore (wbranch b suffix cs) ≤ wscore cs := by
  have h := wscore_branches suffix cs
  dsimp only [wchoose]
  split
  · exact ⟨false, rfl, by omega⟩
  · exact ⟨true, rfl, by omega⟩

theorem wweight_le_score {c : WeightedCandidate}
    {cs : List WeightedCandidate} (h : c ∈ cs) :
    c.weight ≤ wscore cs := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
      change c.weight ≤ d.weight + wscore cs
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := ih hm
        omega

theorem satisfies_append {ps : Schedule} {pre : Word}
    (h : ps.length = pre.length) (qs : Schedule) (zs : Word) :
    satisfies (ps ++ qs) (pre ++ zs) ↔
      satisfies ps (pre ++ zs) ∧ satisfies qs zs := by
  induction ps generalizing pre with
  | nil =>
      have hp : pre = [] :=
        List.length_eq_zero_iff.mp (by simpa using h.symm)
      simp [hp, satisfies]
  | cons p ps ih =>
      cases pre with
      | nil => simp at h
      | cons b pre =>
          simp only [List.cons_append, satisfies, ih (by simpa using h), and_assoc]

theorem wadvance_keeps {p : Option Word} {ps : Schedule} {b : Bool}
    {suffix : Word} {w : Nat} (h : equation p b suffix) :
    w * 2 ^ rank (p :: ps) =
      (wadvance b suffix ⟨p :: ps, w⟩).weight * 2 ^ rank ps := by
  cases p with
  | none => rfl
  | some r =>
      change b = dot r suffix at h
      simp [wadvance, h, Nat.pow_succ, Nat.mul_add, Nat.add_mul, Nat.mul_two]

theorem fillMask_spec (n : Nat) (suffix : Word)
    (cs : List WeightedCandidate)
    (width : ∀ c ∈ cs, c.steps.length = n) :
    let out := fillMask n suffix cs
    (∃ pre : Word, pre.length = n ∧ out.1 = pre ++ suffix) ∧
      wscore out.2 ≤ wscore cs ∧
      ∀ c ∈ cs, satisfies c.steps.reverse out.1 →
        c.weight * 2 ^ rank c.steps ≤ wscore out.2 := by
  induction n generalizing suffix cs with
  | zero =>
      refine ⟨⟨[], rfl, rfl⟩, Nat.le_refl _, ?_⟩
      intro c hm _
      have hc : c.steps = [] := List.length_eq_zero_iff.mp (width c hm)
      simpa [fillMask, hc, rank] using wweight_le_score hm
  | succ n ih =>
      obtain ⟨b, hb, hscore⟩ := wchoose_spec suffix cs
      have hwidth : ∀ c ∈ wbranch b suffix cs, c.steps.length = n := by
        intro c hm
        obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
        have h := width d hd
        cases d with
        | mk ps w =>
            cases ps with
            | nil => simp at h
            | cons p ps => cases p <;> simpa [wadvance] using h
      obtain ⟨⟨pre, hpre, hz⟩, hs, hall⟩ :=
        ih (b :: suffix) (wbranch b suffix cs) hwidth
      dsimp only
      rw [fillMask, hb]
      refine ⟨⟨pre ++ [b], by simp [hpre],
          by simpa [List.append_assoc] using hz⟩,
        Nat.le_trans hs hscore, ?_⟩
      intro c hc hsat
      have h := width c hc
      cases c with
      | mk ps w =>
          cases ps with
          | nil => simp at h
          | cons p ps =>
              have len : ps.reverse.length = pre.length := by simp_all
              have hsat' : satisfies ps.reverse (pre ++ b :: suffix) ∧
                  equation p b suffix := by
                simpa [hz, List.reverse_cons, satisfies_append len [p]
                  (b :: suffix), satisfies] using hsat
              have hm : wadvance b suffix ⟨p :: ps, w⟩ ∈
                  wbranch b suffix cs :=
                List.mem_map.mpr ⟨_, hc, rfl⟩
              have htail : (wadvance b suffix ⟨p :: ps, w⟩).steps = ps := by
                cases p <;> rfl
              have hp := hall _ hm (by simpa [hz, htail] using hsat'.1)
              rw [htail] at hp
              change w * 2 ^ rank (p :: ps) ≤ _
              rw [wadvance_keeps hsat'.2]
              exact hp

def polynomialPrepare (n : Nat) (a : Candidate) : WeightedCandidate :=
  ⟨a.pivots.reverse, 2 ^ (n - rank a.pivots)⟩

def polynomialMask (n : Nat) (cands : List Candidate) : Word :=
  (fillMask n [] (cands.map (polynomialPrepare n))).1

theorem sum_map_mul_left {α : Type} (c : Nat) (f : α → Nat) (l : List α) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp [ih, Nat.mul_add]

theorem sum_map_lt_length_mul {α : Type} (l : List α) (f : α → Nat)
    (B : Nat) (h : ∀ x ∈ l, f x < B) (hne : l ≠ []) :
    (l.map f).sum < l.length * B := by
  induction l with
  | nil => contradiction
  | cons x xs ih =>
      have hx : f x < B := h x (by simp)
      cases xs with
      | nil =>
          simpa using hx
      | cons y ys =>
          have htail : ∀ a ∈ y :: ys, f a < B := by
            intro a ha
            exact h a (List.mem_cons_of_mem x ha)
          have hrec := ih htail (by simp)
          have hrec' : ((y :: ys).map f).sum < (ys.length + 1) * B := by
            simpa using hrec
          calc
            f x + ((y :: ys).map f).sum
                < B + (ys.length + 1) * B :=
              Nat.add_lt_add hx hrec'
            _ = (ys.length + 1 + 1) * B := by
              simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul]
              ac_rfl

theorem failure_weight_mul_bound {n K : Nat} {a : Candidate}
    (hwf : a.WellFormed n) (hhigh : 2 * K < 2 ^ a.dimension) :
    2 * K * 2 ^ (n - a.dimension) < 2 ^ n := by
  have hdimLe : a.dimension ≤ n := by
    rw [Candidate.dimension, Candidate.basis, directions_length]
    exact Nat.le_trans (rank_le_length a.pivots) (Nat.le_of_eq hwf.2.length)
  have hpos : 0 < 2 ^ (n - a.dimension) :=
    Nat.pow_pos (by decide : 0 < 2)
  calc
    2 * K * 2 ^ (n - a.dimension)
        < 2 ^ a.dimension * 2 ^ (n - a.dimension) :=
      Nat.mul_lt_mul_of_pos_right hhigh hpos
    _ = 2 ^ (a.dimension + (n - a.dimension)) :=
      (Nat.pow_add 2 a.dimension (n - a.dimension)).symm
    _ = 2 ^ n := by rw [Nat.add_sub_of_le hdimLe]

theorem polynomial_score_bound {n K : Nat} (cands : List Candidate)
    (hlen : cands.length = K)
    (hwf : ∀ a ∈ cands, a.WellFormed n)
    (hhigh : ∀ a ∈ cands, 2 * K < 2 ^ a.dimension) :
    (cands.map (fun a => 2 ^ (n - rank a.pivots))).sum < 2 ^ n := by
  subst K
  cases cands with
  | nil =>
      simp [Nat.pow_pos (by decide : 0 < 2)]
  | cons a as =>
      let B := 2 ^ n
      let f := fun x : Candidate => 2 ^ (n - x.dimension)
      have hmem : a ∈ a :: as := List.mem_cons_self
      have hall : ∀ x ∈ a :: as, 2 * (a :: as).length * f x < B := by
        intro x hx
        have h := failure_weight_mul_bound (hwf x hx) (hhigh x hx)
        simpa [f, B, Candidate.dimension, Candidate.basis, directions_length] using h
      have hsum := sum_map_lt_length_mul (a :: as)
        (fun x => 2 * (a :: as).length * f x) B hall (by simp)
      have hmap :
          ((a :: as).map (fun x => 2 * (a :: as).length * f x)).sum =
            2 * (a :: as).length * ((a :: as).map f).sum :=
        sum_map_mul_left _ f _
      rw [hmap] at hsum
      have hcancel :
          (a :: as).length * (2 * ((a :: as).map f).sum) <
            (a :: as).length * B := by
        calc
          (a :: as).length * (2 * ((a :: as).map f).sum)
              = 2 * (a :: as).length * ((a :: as).map f).sum := by ac_rfl
          _ < (a :: as).length * B := hsum
      have htwo : 2 * ((a :: as).map f).sum < B :=
        Nat.lt_of_mul_lt_mul_left hcancel
      have hposList : 0 < (a :: as).length := by simp
      have hBpos : 0 < B := Nat.pow_pos (by decide : 0 < 2)
      have hf : ((a :: as).map f).sum < B := by omega
      simpa [f, B, Candidate.dimension, Candidate.basis, directions_length] using hf

theorem polynomial_split_spec {n : Nat} (cands : List Candidate)
    (formed : ∀ a ∈ cands, Shaped n a.pivots ∧ a.base.length = n)
    (hscore : (cands.map (fun a => 2 ^ (n - rank a.pivots))).sum < 2 ^ n) :
    let z := polynomialMask n cands
    z.length = n ∧ ∀ a ∈ cands, a.Splits z := by
  intro z
  let prepared := cands.map (polynomialPrepare n)
  have hwidth : ∀ c ∈ prepared, c.steps.length = n := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    simpa [polynomialPrepare] using (formed a ha).1.length
  obtain ⟨⟨pre, hpre, hz⟩, hle, hall⟩ :=
    fillMask_spec n [] prepared hwidth
  have hzlen : z.length = n := by
    change (fillMask n [] prepared).1.length = n
    rw [hz]
    simpa using hpre
  refine ⟨hzlen, ?_⟩
  intro a ha
  have haFormed := formed a ha
  have hwf : a.WellFormed n := ⟨haFormed.2, haFormed.1⟩
  apply (Candidate.splits_iff hwf z).mpr
  intro ho
  have hsat : satisfies (polynomialPrepare n a).steps.reverse z := by
    have hlen : z.length = a.pivots.length :=
      hzlen.trans haFormed.1.length.symm
    have hpiv : satisfies a.pivots z :=
      (satisfies_directions hlen).mpr ho
    simpa [polynomialPrepare] using hpiv
  have hmem : polynomialPrepare n a ∈ prepared :=
    List.mem_map.mpr ⟨a, ha, rfl⟩
  have hp := hall _ hmem hsat
  have hrank : rank (polynomialPrepare n a).steps = a.dimension := by
    simp [polynomialPrepare, Candidate.dimension, Candidate.basis,
      directions_length]
  have hrankLe : rank (polynomialPrepare n a).steps ≤ n := by
    rw [hrank]
    have hdimLe : a.dimension ≤ n := by
      rw [Candidate.dimension, Candidate.basis, directions_length]
      exact Nat.le_trans (rank_le_length a.pivots)
        (Nat.le_of_eq haFormed.1.length)
    exact hdimLe
  have hprod : (polynomialPrepare n a).weight *
      2 ^ rank (polynomialPrepare n a).steps = 2 ^ n := by
    change 2 ^ (n - rank a.pivots) *
      2 ^ rank (polynomialPrepare n a).steps = 2 ^ n
    rw [hrank]
    have hrankEq : rank a.pivots = a.dimension := by
      simp [Candidate.dimension, Candidate.basis, directions_length]
    rw [hrankEq]
    rw [← Nat.pow_add]
    congr 1
    omega
  rw [hprod] at hp
  have hleInit : wscore (fillMask n [] prepared).2 ≤
      (cands.map (fun a => 2 ^ (n - rank a.pivots))).sum := by
    simpa [prepared, wscore, polynomialPrepare] using hle
  omega

/-- If fewer than a quarter of the candidates have a given dimension, or more
generally if `2 * cands.length < 2 ^ dim` for every candidate, one width-`n`
linear functional varies on every candidate simultaneously. -/
theorem high_dimensional_common_split {n : Nat} (cands : List Candidate)
    (formed : ∀ a ∈ cands, Shaped n a.pivots ∧ a.base.length = n)
    (hhigh : ∀ a ∈ cands, 2 * cands.length < 2 ^ a.dimension) :
    let z := polynomialMask n cands
    z.length = n ∧ ∀ a ∈ cands, a.Splits z := by
  apply polynomial_split_spec cands formed
  exact polynomial_score_bound cands rfl
    (fun a ha => ⟨(formed a ha).2, (formed a ha).1⟩) hhigh

def small (K : Nat) (a : Candidate) : Bool :=
  2 ^ a.dimension ≤ 2 * K

def probes (K : Nat) (cands : List Candidate) : List Word :=
  (cands.filter (small K)).flatMap Candidate.points

theorem probes_length_le (K : Nat) (cands : List Candidate) :
    (probes K cands).length ≤ 2 * K * cands.length := by
  induction cands with
  | nil => simp [probes]
  | cons a rest ih =>
      cases h : small K a with
      | false =>
          simp only [probes, List.filter_cons, h, Bool.false_eq_true, if_false,
            List.flatMap_cons]
          exact Nat.le_trans ih (Nat.mul_le_mul_left (2 * K) (Nat.le_succ _))
      | true =>
          have ha : 2 ^ a.dimension ≤ 2 * K := by
            simpa [small] using h
          have hlen := Candidate.points_length a
          simp only [probes, List.filter_cons, h, if_true, List.flatMap_cons,
            List.length_append]
          change a.points.length + (probes K rest).length ≤
            2 * K * (rest.length + 1)
          rw [hlen]
          have hsum := Nat.add_le_add ha ih
          rw [Nat.mul_succ]
          exact Nat.le_trans hsum (Nat.le_of_eq (Nat.add_comm (2 * K) _))

/-- Eliminating one coordinate by its pivot mask. -/
def inflate : Word → Word → Word
  | [], x => x
  | true :: z, x => dot z x :: x
  | false :: z, b :: x => b :: inflate z x
  | false :: _, [] => []

def dropPivot : Word → Word → Word
  | [], x => x
  | true :: _, _ :: x => x
  | false :: z, b :: x => b :: dropPivot z x
  | _ :: _, [] => []

theorem dot_zero_left (z x : Word) (h : true ∉ z) : dot z x = false := by
  induction z generalizing x with
  | nil => rfl
  | cons b bs ih =>
      have hb : b = false := by
        cases b <;> simp_all
      have ht : true ∉ bs := fun hx => h (List.mem_cons_of_mem _ hx)
      cases x <;> simp [hb, dot, ih _ ht]

theorem drop_length (z x : Word) (nz : true ∈ z) (h : x.length = z.length) :
    (dropPivot z x).length + 1 = x.length := by
  induction z generalizing x with
  | nil => simp at nz
  | cons a z ih =>
      cases x with
      | nil => simp at h
      | cons b x =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at h
          cases a <;> simp_all [dropPivot]

theorem inflate_drop (z x : Word) (width : x.length = z.length)
    (zero : dot z x = false) : inflate z (dropPivot z x) = x := by
  induction z generalizing x with
  | nil => rfl
  | cons a z ih =>
      cases x with
      | nil => simp at width
      | cons b x =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at width
          cases a with
          | false =>
              simp [inflate, dropPivot, ih x width
                (by simpa [dot] using zero)]
          | true =>
              simp only [dot, Bool.true_and] at zero
              cases b <;> cases hv : dot z x <;> simp_all [inflate, dropPivot]

theorem inflate_spec (z x : Word) (nz : true ∈ z)
    (h : x.length + 1 = z.length) :
    (inflate z x).length = z.length ∧ dot z (inflate z x) = false := by
  induction z generalizing x with
  | nil => simp at nz
  | cons a z ih =>
      cases a with
      | true => simp_all [inflate, dot]
      | false =>
          have ht : true ∈ z := by simpa using nz
          cases x with
          | nil =>
              simp only [List.length_nil, List.length_cons] at h
              have hz : z = [] := List.length_eq_zero_iff.mp (by omega)
              simp [hz] at ht
          | cons b x =>
              have hr : x.length + 1 = z.length := by simpa using h
              obtain ⟨hw, hv⟩ := ih x ht hr
              simp [inflate, dot, hw, hv]

/-- History of masks, newest first. -/
def decode (history : List Word) (x : Word) : Word :=
  history.foldl (fun w z => inflate z w) x

@[simp] theorem decode_cons (z : Word) (zs : List Word) (x : Word) :
    decode (z :: zs) x = decode zs (inflate z x) := rfl

inductive History : Nat → Nat → List Word → Prop where
  | start (n) : History n n []
  | cut {n k zs z} : History n (k + 1) zs → z.length = k + 1 →
      true ∈ z → History n k (z :: zs)

theorem History.width {n k zs} (h : History n k zs) {x : Word}
    (hw : x.length = k) : (decode zs x).length = n := by
  induction h generalizing x with
  | start => exact hw
  | cut prev len nz ih =>
      rw [decode_cons]
      apply ih
      exact ((inflate_spec _ _ nz (by omega)).1).trans len

theorem History.rounds {n k zs} (h : History n k zs) :
    zs.length + k = n := by
  induction h with
  | start => simp
  | cut prev len nz ih => simp only [List.length_cons]; omega

theorem History.maskBits {n k zs} (h : History n k zs) :
    (zs.map List.length).sum ≤ zs.length * n := by
  induction h with
  | start => simp
  | cut prev len nz ih =>
      have bound := prev.rounds
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega

def valid (check : Word → Bool) (k : Nat) (hs : List Word)
    (w : Word) : Bool :=
  w.length == k && check (decode hs w)

def Models (check : Word → Bool) (k : Nat) (hs : List Word)
    (w : Word) : Prop :=
  valid check k hs w = true

abbrev HullLister := Nat → List Word → List Candidate

/-- One deterministic search round followed by either a witness or a
codimension-one cut.  The second component counts visited stages. -/
def searchRun (check : Word → Bool) (listHulls : HullLister) :
    Nat → List Word → Option Word × Nat
  | 0, hs =>
      (if check (decode hs []) then some (decode hs []) else none, 1)
  | k + 1, hs =>
      let L := listHulls (k + 1) hs
      match (probes L.length L).find? (valid check (k + 1) hs) with
      | some w => (some (decode hs w), 1)
      | none =>
          let K := L.length
          let big := L.filter (fun a => !small K a)
          let z := polynomialMask (k + 1) big
          if z.length == k + 1 && z.contains true then
            let out := searchRun check listHulls k (z :: hs)
            (out.1, out.2 + 1)
          else
            (none, 1)

def search (check : Word → Bool) (listHulls : HullLister)
    (n : Nat) : Option Word :=
  (searchRun check listHulls n []).1

theorem searchRun_sound (check : Word → Bool) (listHulls : HullLister)
    {n k hs} (hist : History n k hs) {x : Word} {rounds : Nat}
    (ans : searchRun check listHulls k hs = (some x, rounds)) :
    x.length = n ∧ check x = true := by
  induction k generalizing hs x rounds with
  | zero =>
      rw [searchRun] at ans
      split at ans
      · rename_i hc
        simp only [Prod.mk.injEq, Option.some.injEq] at ans
        obtain ⟨rfl, _⟩ := ans
        exact ⟨hist.width rfl, hc⟩
      · simp at ans
  | succ k ih =>
      rw [searchRun] at ans
      dsimp only at ans
      split at ans
      · rename_i w he
        have hv := List.find?_some he
        simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
        simp only [Prod.mk.injEq, Option.some.injEq] at ans
        obtain ⟨rfl, _⟩ := ans
        exact ⟨hist.width hv.1, hv.2⟩
      · split at ans
        · rename_i hz
          simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hz
          rcases hnext : searchRun check listHulls k
              (polynomialMask (k + 1)
                ((listHulls (k + 1) hs).filter fun a =>
                  !small (listHulls (k + 1) hs).length a) :: hs) with
            ⟨res, st⟩
          simp only [hnext] at ans
          simp at ans
          obtain ⟨hx, _⟩ := ans
          subst res
          exact ih (.cut hist hz.1 hz.2) hnext
        · simp at ans

theorem searchRun_complete (check : Word → Bool) (listHulls : HullLister)
    {n : Nat}
    (formed : ∀ k hs, History n k hs → ∀ a ∈ listHulls k hs,
      Shaped k a.pivots ∧ a.base.length = k)
    (lists : ∀ k hs, History n k hs →
      (∃ w, Models check k hs w) →
      ∃ a ∈ listHulls k hs, Genuine (Models check k hs) a)
    {k hs} (hist : History n k hs)
    (sat : ∃ w, Models check k hs w) :
    ∃ x rounds, searchRun check listHulls k hs = (some x, rounds) := by
  induction k generalizing hs with
  | zero =>
      obtain ⟨w, hw⟩ := sat
      simp only [Models, valid, Bool.and_eq_true, beq_iff_eq] at hw
      have hwNil : w = [] := List.length_eq_zero_iff.mp hw.1
      subst w
      refine ⟨decode hs [], 1, ?_⟩
      simp [searchRun, hw.2]
  | succ k ih =>
      let L := listHulls (k + 1) hs
      let K := L.length
      let big := L.filter (fun a => !small K a)
      let z := polynomialMask (k + 1) big
      obtain ⟨A, hA, hcover, hhull⟩ := lists (k + 1) hs hist sat
      change A ∈ L at hA
      cases hfind : (probes L.length L).find? (valid check (k + 1) hs) with
      | some w =>
          rw [searchRun]
          simp only [L, z, K, big, hfind]
          exact ⟨decode hs w, 1, rfl⟩
      | none =>
          have hlarge : small K A = false := by
            cases hsmallA : small K A with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨w, hw⟩ := sat
                have hcoverW : w ∈ A.points := hcover w hw
                have hmemProbe : w ∈ probes L.length L :=
                  List.mem_flatMap.mpr
                    ⟨A, List.mem_filter.mpr ⟨hA, hsmallA⟩, hcoverW⟩
                have hfalse := List.find?_eq_none.mp hfind w hmemProbe
                have htrue : valid check (k + 1) hs w = true := hw
                rw [htrue] at hfalse
                exact hfalse rfl
          have hAbig : A ∈ big :=
            List.mem_filter.mpr ⟨hA, by simpa using hlarge⟩
          have formedBig :
              ∀ a ∈ big, Shaped (k + 1) a.pivots ∧ a.base.length = k + 1 := by
            intro a ha
            exact formed (k + 1) hs hist a (List.mem_filter.mp ha).1
          have hwfBig : ∀ a ∈ big, a.WellFormed (k + 1) := by
            intro a ha
            exact ⟨(formedBig a ha).2, (formedBig a ha).1⟩
          have hhighBig : ∀ a ∈ big,
              2 * big.length < 2 ^ a.dimension := by
            intro a ha
            have hm := List.mem_filter.mp ha
            have hnot : small K a = false := by
              simpa using hm.2
            have hstrictK : 2 * K < 2 ^ a.dimension := by
              have hle : ¬ 2 ^ a.dimension ≤ 2 * K := by
                simpa [small] using hnot
              exact Nat.lt_of_not_le hle
            have hlenLe : big.length ≤ K := List.length_filter_le _ _
            have hmul := Nat.mul_le_mul_left 2 hlenLe
            omega
          have hscore := polynomial_score_bound big rfl hwfBig hhighBig
          obtain ⟨hzlen, hzsplit⟩ :=
            polynomial_split_spec (n := k + 1) big formedBig hscore
          have hsplitA := hzsplit A hAbig
          obtain ⟨p, hp, hp1⟩ := hsplitA true
          have hnz : true ∈ z := by
            by_cases hz : true ∈ z
            · exact hz
            · exfalso
              have hzero := dot_zero_left z p hz
              rw [hzero] at hp1
              cases hp1
          obtain ⟨q, hq, hq0⟩ := hsplitA false
          obtain ⟨w, hSw, hzw0⟩ :=
            attained_on_witness (hhull q hq) hq0
          simp only [Models, valid, Bool.and_eq_true, beq_iff_eq] at hSw
          have wh : w.length = z.length := hSw.1.trans hzlen.symm
          have nextSat : Models check k (z :: hs) (dropPivot z w) := by
            simp only [Models, valid, Bool.and_eq_true, beq_iff_eq, decode_cons]
            exact ⟨by have := drop_length z w hnz wh; omega,
              by rw [inflate_drop z w wh hzw0]; exact hSw.2⟩
          have hzlen' : z.length = k + 1 := hzlen
          obtain ⟨x, rounds, hrun⟩ :=
            ih (.cut hist hzlen' hnz) ⟨_, nextSat⟩
          refine ⟨x, rounds + 1, ?_⟩
          rw [searchRun]
          simp only [L, K, big, z, hfind]
          have hif : (z.length == k + 1 && z.contains true) = true := by
            simp [hzlen', hnz]
          rw [hif]
          simp only [if_true]
          rw [hrun]

theorem searchRun_rounds_le (check : Word → Bool) (listHulls : HullLister) :
    ∀ k hs, (searchRun check listHulls k hs).2 ≤ k + 1
  | 0, hs => by simp [searchRun]
  | k + 1, hs => by
      rw [searchRun]
      dsimp only
      split
      · simp
      · split
        · rename_i hz
          rcases hnext : searchRun check listHulls k
              (polynomialMask (k + 1)
                ((listHulls (k + 1) hs).filter fun a =>
                  !small (listHulls (k + 1) hs).length a) :: hs) with
            ⟨res, st⟩
          simp only [hnext]
          have ih := searchRun_rounds_le check listHulls k
            (polynomialMask (k + 1)
              ((listHulls (k + 1) hs).filter fun a =>
                !small (listHulls (k + 1) hs).length a) :: hs)
          rw [hnext] at ih
          omega
        · simp

theorem search_never_false (check : Word → Bool) (listHulls : HullLister)
    {n : Nat} {x : Word}
    (h : search check listHulls n = some x) :
    x.length = n ∧ check x = true := by
  rcases hrun : searchRun check listHulls n [] with ⟨res, rounds⟩
  rw [search, hrun] at h
  simp only [Option.some.injEq] at h
  subst res
  exact searchRun_sound check listHulls (.start n) hrun

/-- Empty instances can never produce a false witness. -/
theorem empty_reports_none (check : Word → Bool) (listHulls : HullLister)
    {n : Nat} (hempty : ∀ x, x.length = n → check x = false) :
    search check listHulls n = none := by
  cases hres : search check listHulls n with
  | none => rfl
  | some x =>
      exfalso
      have hs := search_never_false check listHulls hres
      have he := hempty x hs.1
      rw [hs.2] at he
      cases he

/-- The main correctness theorem for the affine-hull witness search.  The
`lists` premise supplies a fresh genuine hull candidate at each restricted
instance; `formed` states that every candidate is given by a valid triangular
basis in the current free coordinates. -/
theorem search_iff (check : Word → Bool) (listHulls : HullLister)
    {n : Nat}
    (formed : ∀ k hs, History n k hs → ∀ a ∈ listHulls k hs,
      Shaped k a.pivots ∧ a.base.length = k)
    (lists : ∀ k hs, History n k hs →
      (∃ w, Models check k hs w) →
      ∃ a ∈ listHulls k hs, Genuine (Models check k hs) a) :
    (∃ x, search check listHulls n = some x) ↔
      ∃ x, x.length = n ∧ check x = true := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, search_never_false check listHulls hx⟩
  · rintro ⟨x, hxlen, hxcheck⟩
    have sat : ∃ w, Models check n [] w := by
      refine ⟨x, ?_⟩
      simp [Models, valid, hxlen, hxcheck, decode]
    obtain ⟨y, rounds, hrun⟩ :=
      searchRun_complete check listHulls formed lists (.start n) sat
    refine ⟨y, ?_⟩
    rw [search, hrun]

theorem search_rounds_le (check : Word → Bool) (listHulls : HullLister)
    {n : Nat} {x : Word} (h : search check listHulls n = some x) :
    ∃ rounds, searchRun check listHulls n [] = (some x, rounds) ∧
      rounds ≤ n + 1 := by
  rcases hrun : searchRun check listHulls n [] with ⟨res, rounds⟩
  rw [search, hrun] at h
  simp only [Option.some.injEq] at h
  have hrunSome : (res, rounds) = (some x, rounds) := by
    rw [h]
  have hrounds : rounds ≤ n + 1 := by
    have hi := searchRun_rounds_le check listHulls n []
    rw [hrun] at hi
    exact hi
  exact ⟨rounds, hrunSome, hrounds⟩

/-! ## Axiom audit -/

#print axioms bad_mask_incidence_bound
#print axioms avoiding_mask_spec
#print axioms high_dimensional_common_split
#print axioms polynomial_split_spec
#print axioms genuine_split_attains
#print axioms prune_hull_contract
#print axioms search_never_false
#print axioms empty_reports_none
#print axioms search_iff
#print axioms search_rounds_le

end PNP.QueryCompressionKernel
