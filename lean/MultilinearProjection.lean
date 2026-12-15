import Lean

/-!
# NF-1 finite multilinear projection identity

This file formalizes the finite algebraic identity underlying NF-1, without
Mathlib and without the VNP-hardness or circuit-size reductions.

A finite variable family is encoded as follows:

* `Fin m` indexes the original variables and their chosen representative copy.
* `Fin K` indexes all remaining copy positions, with `parent : Fin K → Fin m`
  mapping each extra copy to its variable group. Thus `N = m + K`, and
  `N - m = K`.
* A clone assignment is `FullAssignment m K`. The first pass accepts exactly
  the assignments constant on every copy group; after consistency holds, the
  second pass checks the original 3-CNF on the representative bits.

`interpWith den point xs g init` is an integer Shannon interpolation. For a
variable `i`, it uses weights `den i - point i` and `point i` for values
`false` and `true`. Taking `den = 1` gives the canonical multilinear extension
over `Int`. On extra copies, taking `point = 1` and `den = 2` represents the
substitution `1/2` while clearing its denominator. Every extra copy therefore
contributes a factor `2`, so the displayed equality is precisely
`2^K * P_clone(x, 1/2) = P_formula(x)`, i.e.
`2^(N-m) * P_clone(x, 1/2) = P_formula(x)`.

The result is only a finite algebraic identity. It does not formalize Hrubeš's
VNP-complete family, uniform formula construction, VP/VNP circuit bounds,
hardness reductions, or any statement about P versus NP.
-/

namespace PNP.MultilinearProjection

abbrev BaseAssignment (m : Nat) := Fin m → Bool
abbrev ClonePosition (m K : Nat) := Sum (Fin m) (Fin K)
abbrev FullAssignment (m K : Nat) := ClonePosition m K → Bool

def totalPositions (m K : Nat) : Nat := m + K

theorem totalPositions_sub (m K : Nat) : totalPositions m K - m = K := by
  rw [totalPositions]
  omega

def setBit {ι : Type} [DecidableEq ι] (a : ι → Bool) (i : ι) (v : Bool) :
    ι → Bool :=
  fun j => if j = i then v else a j

@[simp] theorem setBit_same {ι : Type} [DecidableEq ι] (a : ι → Bool)
    (i : ι) (v : Bool) : setBit a i v i = v := by
  simp [setBit]

@[simp] theorem setBit_ne {ι : Type} [DecidableEq ι] (a : ι → Bool)
    (i j : ι) (v : Bool) (h : j ≠ i) : setBit a i v j = a j := by
  simp [setBit, h]

inductive Lit (m : Nat) where
  | pos : Fin m → Lit m
  | neg : Fin m → Lit m

def Lit.eval {m : Nat} (a : BaseAssignment m) : Lit m → Bool
  | .pos j => a j
  | .neg j => !(a j)

abbrev Clause (m : Nat) := Lit m × Lit m × Lit m
abbrev CNF (m : Nat) := List (Clause m)

def clauseHolds {m : Nat} (c : Clause m) (a : BaseAssignment m) : Bool :=
  c.1.eval a || c.2.1.eval a || c.2.2.eval a

def formulaHolds {m : Nat} (F : CNF m) (a : BaseAssignment m) : Bool :=
  F.all (fun c => clauseHolds c a)

def formulaIndicator {m : Nat} (F : CNF m) (a : BaseAssignment m) : Int :=
  if formulaHolds F a = true then 1 else 0

def repBits {m K : Nat} (z : FullAssignment m K) : BaseAssignment m :=
  fun j => z (.inl j)

def firstPass {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) : Bool :=
  (List.finRange K).all (fun c => z (.inr c) == z (.inl (parent c)))

def secondPass {m K : Nat} (F : CNF m) (z : FullAssignment m K) : Bool :=
  formulaHolds F (repBits z)

def twoPassAccept {m K : Nat} (F : CNF m) (parent : Fin K → Fin m)
    (z : FullAssignment m K) : Bool :=
  firstPass parent z && secondPass F z

def twoPassIndicator {m K : Nat} (F : CNF m) (parent : Fin K → Fin m)
    (z : FullAssignment m K) : Int :=
  if twoPassAccept F parent z = true then 1 else 0

def extendClones {m K : Nat} (parent : Fin K → Fin m)
    (a : BaseAssignment m) : FullAssignment m K
  | .inl j => a j
  | .inr c => a (parent c)

def Accepted {m K : Nat} (F : CNF m) (parent : Fin K → Fin m) :=
  {z : FullAssignment m K // twoPassAccept F parent z = true}

def Satisfying {m : Nat} (F : CNF m) :=
  {a : BaseAssignment m // formulaHolds F a = true}

def acceptToSat {m K : Nat} {F : CNF m} {parent : Fin K → Fin m}
    (z : Accepted F parent) : Satisfying F :=
  ⟨repBits z.val, by
    have hz := z.property
    simp only [twoPassAccept, Bool.and_eq_true] at hz
    simpa [secondPass] using hz.2⟩

def satToAccept {m K : Nat} {F : CNF m} {parent : Fin K → Fin m}
    (a : Satisfying F) : Accepted F parent := by
  refine ⟨extendClones parent a.val, ?_⟩
  simp only [twoPassAccept, Bool.and_eq_true]
  constructor
  · rw [firstPass, List.all_eq_true]
    intro c hc
    simp [extendClones, beq_iff_eq]
  · simpa [secondPass, repBits, extendClones] using a.property

@[simp] theorem repBits_extendClones {m K : Nat} (parent : Fin K → Fin m)
    (a : BaseAssignment m) : repBits (extendClones parent a) = a := by
  funext j
  rfl

theorem mem_finRange {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      by_cases hlast : i.val = n
      · have hi : i = Fin.last n := Fin.ext (by simpa [Fin.last] using hlast)
        rw [hi, List.finRange_succ_last]
        simp
      · have hlt : i.val < n := by omega
        let k : Fin n := ⟨i.val, hlt⟩
        have hk : k.castSucc = i := Fin.ext rfl
        rw [List.finRange_succ_last, List.mem_append]
        left
        rw [List.mem_map]
        exact ⟨k, ih k, hk⟩

theorem acceptToSat_satToAccept {m K : Nat} (F : CNF m)
    (parent : Fin K → Fin m) (z : Accepted F parent) :
    satToAccept (parent := parent) (acceptToSat (F := F) (parent := parent) z) = z := by
  apply Subtype.ext
  funext p
  have hz := z.property
  simp only [twoPassAccept, Bool.and_eq_true] at hz
  have hfirst : firstPass parent z.val = true := hz.1
  simp only [firstPass, List.all_eq_true, beq_iff_eq] at hfirst
  cases p with
  | inl j => rfl
  | inr c =>
      simp only [satToAccept, acceptToSat, extendClones]
      exact (hfirst c (mem_finRange c)).symm

theorem satToAccept_acceptToSat {m K : Nat} (F : CNF m)
    (parent : Fin K → Fin m) (a : Satisfying F) :
    acceptToSat (parent := parent) (satToAccept (F := F) (parent := parent) a) = a := by
  apply Subtype.ext
  change repBits (extendClones parent a.val) = a.val
  exact repBits_extendClones parent a.val

def interpWith {ι : Type} [DecidableEq ι]
    (den point : ι → Int) : (xs : List ι) → ((ι → Bool) → Int) →
      (ι → Bool) → Int
  | [], g, init => g init
  | i :: rest, g, init =>
      (den i - point i) * interpWith den point rest g (setBit init i false)
      + point i * interpWith den point rest g (setBit init i true)

def interpolate {ι : Type} [DecidableEq ι] (xs : List ι)
    (g : (ι → Bool) → Int) (point : ι → Int) : Int :=
  interpWith (fun _ => 1) point xs g (fun _ => false)

theorem nodup_map_of_injective {α β : Type}
    (xs : List α) (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (hxs : xs.Nodup) : (xs.map f).Nodup := by
  change List.Pairwise (fun a b : β => a ≠ b) (xs.map f)
  rw [List.pairwise_map]
  change List.Pairwise (fun a b : α => a ≠ b) xs at hxs
  exact List.Pairwise.imp (fun {a b} hne heq => hne (hf a b heq)) hxs

theorem finRange_nodup (n : Nat) : (List.finRange n).Nodup := by
  induction n with
  | zero => simp [List.Nodup]
  | succ n ih =>
      rw [List.finRange_succ]
      rw [List.nodup_cons]
      constructor
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨i, _, hi⟩
        cases hi
      · exact nodup_map_of_injective (List.finRange n) Fin.succ
          (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h)) ih

theorem interpWith_append {ι : Type} [DecidableEq ι]
    (den point : ι → Int) (xs ys : List ι) (g : (ι → Bool) → Int)
    (init : ι → Bool) :
    interpWith den point (xs ++ ys) g init =
      interpWith den point xs
        (fun mid => interpWith den point ys g mid) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.cons_append, interpWith]
      rw [ih, ih]

theorem interpWith_congr {ι : Type} [DecidableEq ι]
    (den₁ den₂ point₁ point₂ : ι → Int) (xs : List ι) (hnd : xs.Nodup)
    (g₁ g₂ : (ι → Bool) → Int) (init₁ init₂ : ι → Bool)
    (hg : ∀ a, g₁ a = g₂ a)
    (hden : ∀ i, i ∈ xs → den₁ i = den₂ i)
    (hpoint : ∀ i, i ∈ xs → point₁ i = point₂ i)
    (hinit : ∀ i, i ∉ xs → init₁ i = init₂ i) :
    interpWith den₁ point₁ xs g₁ init₁ =
      interpWith den₂ point₂ xs g₂ init₂ := by
  induction xs generalizing init₁ init₂ with
  | nil =>
      simp only [interpWith]
      have hsets : init₁ = init₂ := by
        funext i
        exact hinit i (List.not_mem_nil)
      rw [hsets, hg]
  | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hinot, hndrest⟩
      simp only [interpWith]
      rw [hden i (List.mem_cons_self), hpoint i (List.mem_cons_self)]
      have hrec : ∀ v : Bool,
          interpWith den₁ point₁ rest g₁ (setBit init₁ i v) =
            interpWith den₂ point₂ rest g₂ (setBit init₂ i v) := by
        intro v
        apply ih hndrest (setBit init₁ i v) (setBit init₂ i v)
        · intro j hj
          exact hden j (List.mem_cons_of_mem i hj)
        · intro j hj
          exact hpoint j (List.mem_cons_of_mem i hj)
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp [setBit]
          · have hnot : j ∉ i :: rest := by
              intro hm
              rcases List.mem_cons.mp hm with h1 | h2
              · exact hji h1
              · exact hj h2
            simp [setBit, hji, hinit j hnot]
      rw [hrec false, hrec true]

theorem interpWith_map_embed {α β : Type} [DecidableEq α] [DecidableEq β]
    (emb : α → β) (hemb : ∀ x y, emb x = emb y → x = y)
    (xs : List α) (f : (α → Bool) → Int)
    (denα pointα : α → Int) (denβ pointβ : β → Int)
    (initα : α → Bool) (initβ : β → Bool)
    (hden : ∀ x, denβ (emb x) = denα x)
    (hpoint : ∀ x, pointβ (emb x) = pointα x)
    (hinit : ∀ x, initβ (emb x) = initα x) :
    interpWith denβ pointβ (xs.map emb)
      (fun z => f (fun x => z (emb x))) initβ =
    interpWith denα pointα xs f initα := by
  induction xs generalizing initα initβ with
  | nil =>
      simp only [List.map_nil, interpWith]
      congr 1
      funext x
      exact hinit x
  | cons x rest ih =>
      simp only [List.map_cons, interpWith]
      rw [hden x, hpoint x]
      have hset : ∀ (v : Bool) (y : α),
          setBit initβ (emb x) v (emb y) = setBit initα x v y := by
        intro v y
        by_cases hyx : y = x
        · subst y
          simp [setBit]
        · have hemp : emb y ≠ emb x := fun h => hyx (hemb y x h)
          simp [setBit, hyx, hemp, hinit y]
      rw [ih _ _ (hset false)]
      rw [ih _ _ (hset true)]

theorem interpWith_boolean {ι : Type} [DecidableEq ι]
    (den point : ι → Int) (xs : List ι) (hnd : xs.Nodup)
    (g : (ι → Bool) → Int) (a init : ι → Bool)
    (hden : ∀ i, i ∈ xs → den i = 1)
    (hpoint : ∀ i, i ∈ xs → point i = if a i then 1 else 0)
    (hinit : ∀ i, i ∉ xs → init i = a i) :
    interpWith den point xs g init = g a := by
  induction xs generalizing init with
  | nil =>
      simp only [interpWith]
      congr 1
      funext i
      exact hinit i (List.not_mem_nil)
  | cons i rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨himem, hndrest⟩
      simp only [interpWith]
      rw [hden i (List.mem_cons_self), hpoint i (List.mem_cons_self)]
      have hrest : ∀ v : Bool, v = a i →
          interpWith den point rest g (setBit init i v) = g a := by
        intro v hv
        apply ih hndrest
        · intro j hj
          exact hden j (List.mem_cons_of_mem i hj)
        · intro j hj
          exact hpoint j (List.mem_cons_of_mem i hj)
        · intro j hj
          by_cases hji : j = i
          · subst j
            simp [setBit, hv]
          · have hnot : j ∉ i :: rest := by
              intro hm
              rcases List.mem_cons.mp hm with h1 | h2
              · exact hji h1
              · exact hj h2
            simp [setBit, hji, hinit j hnot]
      cases hbit : a i
      · simp [hbit, hrest false (by simp [hbit])]
      · simp [hbit, hrest true (by simp [hbit])]

theorem interpolate_boolean (n : Nat)
    (g : (Fin n → Bool) → Int) (a : Fin n → Bool) :
    interpolate (List.finRange n) g
        (fun j => if a j then (1 : Int) else 0) = g a := by
  apply interpWith_boolean (den := fun _ => (1 : Int))
  · exact finRange_nodup n
  · intro i hi
    rfl
  · intro i hi
    rfl
  · intro i hi
    exact absurd (mem_finRange i) hi

theorem interpolate_table_unique {n : Nat}
    (g₁ g₂ : (Fin n → Bool) → Int)
    (h : ∀ x : Fin n → Int,
      interpolate (List.finRange n) g₁ x =
        interpolate (List.finRange n) g₂ x) :
    g₁ = g₂ := by
  funext a
  have ha := h (fun j => if a j then (1 : Int) else 0)
  rw [interpolate_boolean n g₁ a, interpolate_boolean n g₂ a] at ha
  exact ha

def goodClones {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) (rest : List (Fin K)) : Bool :=
  (List.finRange K).all (fun c =>
    decide (c ∈ rest) || (z (.inr c) == z (.inl (parent c))))

theorem goodClones_eq_true_iff {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) (rest : List (Fin K)) :
    goodClones parent z rest = true ↔
      ∀ c : Fin K, c ∈ rest ∨ z (.inr c) = z (.inl (parent c)) := by
  simp [goodClones, List.all_eq_true, beq_iff_eq, mem_finRange]

theorem firstPass_eq_true_iff {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) :
    firstPass parent z = true ↔
      ∀ c : Fin K, z (.inr c) = z (.inl (parent c)) := by
  simp [firstPass, List.all_eq_true, beq_iff_eq, mem_finRange]

theorem firstPass_eq_extend_iff {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) :
    firstPass parent z = true ↔ z = extendClones parent (repBits z) := by
  constructor
  · intro h
    have hc := (firstPass_eq_true_iff parent z).mp h
    funext p
    cases p with
    | inl j => rfl
    | inr c => exact hc c
  · intro h
    rw [h, firstPass, List.all_eq_true]
    intro c hc
    simp [extendClones, beq_iff_eq]

theorem twoPassAccept_extend_iff {m K : Nat} (F : CNF m)
    (parent : Fin K → Fin m) (a : BaseAssignment m) :
    twoPassAccept F parent (extendClones parent a) = true ↔
      formulaHolds F a = true := by
  constructor
  · intro h
    rw [twoPassAccept, Bool.and_eq_true] at h
    simpa [secondPass, repBits_extendClones] using h.2
  · intro h
    rw [twoPassAccept, Bool.and_eq_true, firstPass_eq_extend_iff]
    constructor
    · rfl
    · simpa [secondPass, repBits_extendClones] using h

theorem goodClones_empty_eq_true_iff {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) :
    goodClones parent z [] = true ↔ firstPass parent z = true := by
  rw [goodClones_eq_true_iff, firstPass_eq_true_iff]
  constructor
  · intro h c
    rcases h c with hmem | heq
    · cases hmem
    · exact heq
  · intro h c
    exact Or.inr (h c)

theorem goodClones_full {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) :
    goodClones parent z (List.finRange K) = true := by
  rw [goodClones_eq_true_iff]
  intro c
  exact Or.inl (mem_finRange c)

theorem twoPassIndicator_eq_nil {m K : Nat} (F : CNF m)
    (parent : Fin K → Fin m) (z : FullAssignment m K) :
    twoPassIndicator F parent z =
      if goodClones parent z [] then formulaIndicator F (repBits z) else 0 := by
  cases hg : goodClones parent z [] with
  | false =>
      have hf : firstPass parent z ≠ true := by
        intro h
        exact Bool.noConfusion ((goodClones_empty_eq_true_iff parent z).mpr h ▸ hg)
      have hff : firstPass parent z = false := by
        cases h : firstPass parent z <;> simp_all
      simp [twoPassIndicator, twoPassAccept, hg, hff]
  | true =>
      have hf : firstPass parent z = true :=
        (goodClones_empty_eq_true_iff parent z).mp hg
      simp [twoPassIndicator, twoPassAccept, secondPass, formulaIndicator, hf]

theorem setBit_repBits_inr {m K : Nat} (z : FullAssignment m K)
    (c : Fin K) (v : Bool) :
    repBits (setBit z (.inr c) v) = repBits z := by
  funext j
  simp [repBits, setBit]

theorem goodClones_step {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) (c : Fin K) (rest : List (Fin K))
    (hc : c ∉ rest) (v : Bool) :
    goodClones parent (setBit z (.inr c) v) rest = true ↔
      goodClones parent z (c :: rest) = true ∧
        v = z (.inl (parent c)) := by
  rw [goodClones_eq_true_iff, goodClones_eq_true_iff]
  constructor
  · intro h
    constructor
    · intro x
      by_cases hxrest : x ∈ rest
      · exact Or.inl (List.mem_cons_of_mem c hxrest)
      · by_cases hxc : x = c
        · subst x
          exact Or.inl (List.mem_cons_self)
        · have hxx : x ∉ c :: rest := by
            intro hm
            rcases List.mem_cons.mp hm with h1 | h2
            · exact hxc h1
            · exact hxrest h2
          rcases h x with hmem | heq
          · exact absurd hmem hxrest
          · exact Or.inr (by
              have heq' := heq
              simp [setBit, hxc] at heq'
              exact heq')
    · have hv := h c
      rcases hv with hmem | heq
      · exact absurd hmem hc
      · have heq' := heq
        simp [setBit] at heq'
        exact heq'
  · intro h x
    rcases h.1 x with hmem | heq
    · rcases List.mem_cons.mp hmem with rfl | hmemrest
      · have hv := h.2
        simp [setBit, hv]
      · exact Or.inl hmemrest
    · by_cases hxc : x = c
      · subst x
        have hv := h.2
        simp [setBit, hv]
      · exact Or.inr (by simpa [setBit, hxc] using heq)

theorem goodClones_step_eq {m K : Nat} (parent : Fin K → Fin m)
    (z : FullAssignment m K) (c : Fin K) (rest : List (Fin K))
    (hc : c ∉ rest) (v : Bool) :
    goodClones parent (setBit z (.inr c) v) rest =
      (goodClones parent z (c :: rest) &&
        decide (v = z (.inl (parent c)))) := by
  apply Bool.eq_iff_iff.mpr
  rw [goodClones_step parent z c rest hc v, Bool.and_eq_true,
    decide_eq_true_eq]

theorem interpWith_clones_aux {m K : Nat} (F : CNF m)
    (parent : Fin K → Fin m) (cs : List (Fin K)) (hnd : cs.Nodup)
    (z : FullAssignment m K) :
    interpWith (fun _ : ClonePosition m K => (2 : Int))
        (fun _ => (1 : Int)) (cs.map Sum.inr) (twoPassIndicator F parent) z =
      if goodClones parent z cs then formulaIndicator F (repBits z) else 0 := by
  induction cs generalizing z with
  | nil =>
      simpa only [List.map_nil, interpWith] using
        twoPassIndicator_eq_nil F parent z
  | cons c rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hcnot, hndrest⟩
      simp only [List.map_cons, interpWith]
      have h0 := ih hndrest (setBit z (.inr c) false)
      have h1 := ih hndrest (setBit z (.inr c) true)
      rw [setBit_repBits_inr] at h0 h1
      rw [h0, h1,
        goodClones_step_eq parent z c rest hcnot false,
        goodClones_step_eq parent z c rest hcnot true]
      cases hg : goodClones parent z (c :: rest) <;>
        cases hb : z (.inl (parent c)) <;> simp [hg, hb]

def denominatorProduct {ι : Type} (den : ι → Int) : List ι → Int
  | [] => 1
  | i :: rest => den i * denominatorProduct den rest

theorem denominatorProduct_append {ι : Type} (den : ι → Int)
    (xs ys : List ι) :
    denominatorProduct den (xs ++ ys) =
      denominatorProduct den xs * denominatorProduct den ys := by
  induction xs with
  | nil => simp [denominatorProduct]
  | cons x rest ih =>
      simp only [List.cons_append, denominatorProduct, ih]
      ac_rfl

theorem denominatorProduct_map {α β : Type} (f : α → β) (den : β → Int)
    (xs : List α) :
    denominatorProduct den (xs.map f) =
      denominatorProduct (fun x => den (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.map_cons, denominatorProduct, ih]

theorem int_one_pow (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Int.pow_succ, ih, Int.mul_one]

theorem denominatorProduct_map_constant {α : Type} (c : Int) (xs : List α) :
    denominatorProduct (fun _ : α => c) xs = c ^ xs.length := by
  induction xs with
  | nil => simp [denominatorProduct]
  | cons x rest ih =>
      simp only [denominatorProduct, ih, List.length_cons, Nat.pow_succ]
      exact Int.mul_comm c (c ^ rest.length)

def projectionDenominator {m K : Nat} : ClonePosition m K → Int
  | .inl _ => 1
  | .inr _ => 2

def projectionNumerator {m K : Nat} (x : Fin m → Int) :
    ClonePosition m K → Int
  | .inl j => x j
  | .inr _ => 1

@[simp] theorem projectionDenominator_inl {m K : Nat} (j : Fin m) :
    projectionDenominator (m := m) (K := K) (.inl j) = 1 := rfl

@[simp] theorem projectionDenominator_inr {m K : Nat} (c : Fin K) :
    projectionDenominator (m := m) (K := K) (.inr c) = 2 := rfl

@[simp] theorem projectionNumerator_inl {m K : Nat} (x : Fin m → Int)
    (j : Fin m) :
    projectionNumerator (m := m) (K := K) x (.inl j) = x j := rfl

@[simp] theorem projectionNumerator_inr {m K : Nat} (x : Fin m → Int)
    (c : Fin K) :
    projectionNumerator (m := m) (K := K) x (.inr c) = 1 := rfl

theorem projectionDenominator_product (m K : Nat) :
    denominatorProduct (projectionDenominator (m := m) (K := K))
        (((List.finRange m).map Sum.inl) ++
          ((List.finRange K).map Sum.inr)) =
      2 ^ (totalPositions m K - m) := by
  rw [denominatorProduct_append]
  have hreps :
      denominatorProduct (projectionDenominator (m := m) (K := K))
          ((List.finRange m).map Sum.inl) = 1 := by
    rw [denominatorProduct_map]
    have hfun : (fun j : Fin m =>
        projectionDenominator (m := m) (K := K) (Sum.inl j)) = fun _ => 1 := by
      funext j
      exact projectionDenominator_inl j
    rw [hfun, denominatorProduct_map_constant, List.length_finRange,
      int_one_pow]
  have hclones :
      denominatorProduct (projectionDenominator (m := m) (K := K))
          ((List.finRange K).map Sum.inr) = 2 ^ K := by
    rw [denominatorProduct_map]
    have hfun : (fun c : Fin K =>
        projectionDenominator (m := m) (K := K) (Sum.inr c)) = fun _ => 2 := by
      funext c
      exact projectionDenominator_inr c
    rw [hfun, denominatorProduct_map_constant, List.length_finRange]
  rw [hreps, hclones, totalPositions_sub]
  simp

theorem projection_identity {m K : Nat} (F : CNF m)
    (parent : Fin K → Fin m) (x : Fin m → Int) :
    let reps : List (ClonePosition m K) :=
      (List.finRange m).map Sum.inl
    let clones : List (ClonePosition m K) :=
      (List.finRange K).map Sum.inr
    interpWith (projectionDenominator (m := m) (K := K))
        (projectionNumerator (m := m) (K := K) x) (reps ++ clones)
        (twoPassIndicator F parent) (fun _ => false) =
      interpolate (List.finRange m) (formulaIndicator F) x := by
  intro reps clones
  dsimp only [reps, clones]
  rw [interpWith_append]
  have htail : ∀ mid : FullAssignment m K,
      interpWith (projectionDenominator (m := m) (K := K))
          (projectionNumerator (m := m) (K := K) x)
          ((List.finRange K).map Sum.inr) (twoPassIndicator F parent) mid
        = formulaIndicator F (repBits mid) := by
    intro mid
    have h := interpWith_clones_aux F parent (List.finRange K)
      (finRange_nodup K) mid
    have hconst : interpWith (projectionDenominator (m := m) (K := K))
          (projectionNumerator (m := m) (K := K) x)
          ((List.finRange K).map Sum.inr) (twoPassIndicator F parent) mid =
        interpWith (fun _ : ClonePosition m K => (2 : Int))
          (fun _ => (1 : Int))
          ((List.finRange K).map Sum.inr) (twoPassIndicator F parent) mid := by
      apply interpWith_congr
      · exact finRange_nodup K |> nodup_map_of_injective _ Sum.inr
          (by intro a b h; cases h; rfl)
      · intro a; rfl
      · intro i hi
        rcases List.mem_map.mp hi with ⟨c, hc, rfl⟩
        rfl
      · intro i hi
        rcases List.mem_map.mp hi with ⟨c, hc, rfl⟩
        rfl
      · intro i hi; rfl
    rw [hconst]
    simpa [goodClones_full] using h
  have hfun :
      (fun mid : FullAssignment m K =>
        interpWith (projectionDenominator (m := m) (K := K))
          (projectionNumerator (m := m) (K := K) x)
          ((List.finRange K).map Sum.inr) (twoPassIndicator F parent) mid) =
      (fun mid : FullAssignment m K => formulaIndicator F (repBits mid)) := by
    funext mid
    exact htail mid
  rw [hfun]
  have hleaf :
      (fun mid : FullAssignment m K => formulaIndicator F (repBits mid)) =
      (fun z : FullAssignment m K =>
        formulaIndicator F (fun j => z (Sum.inl j))) := by
    rfl
  rw [hleaf]
  have hemb : ∀ j₁ j₂ : Fin m, (Sum.inl j₁ : ClonePosition m K) =
      Sum.inl j₂ → j₁ = j₂ := by
    intro j₁ j₂ h
    cases h
    rfl
  have hmain := interpWith_map_embed
    (α := Fin m) (β := ClonePosition m K)
    (emb := Sum.inl) hemb (List.finRange m)
    (formulaIndicator F)
    (fun _ => (1 : Int)) x
    (projectionDenominator (m := m) (K := K))
    (projectionNumerator (m := m) (K := K) x)
    (fun _ => false) (fun _ => false)
    (by intro j; rfl) (by intro j; rfl) (by intro j; rfl)
  simpa [interpolate] using hmain

#print axioms twoPassAccept
#print axioms acceptToSat_satToAccept
#print axioms interpolate_table_unique
#print axioms projectionDenominator_product
#print axioms projection_identity

end PNP.MultilinearProjection
