import Lean

/-!
# NF-6 paired-program identity over `R_m`

This file combines the two-pass program semantics of
`MultilinearProjection` with the paired-weight ring of `PairedRingGeneral`.
It is a standalone Lean 4.19 file with no Mathlib dependency.

For `m ≥ 2`, let

* `R_m = (Z/mZ)[t]/(t² - t - 1)`,
* `F` be a finite 3-CNF whose `N` literal occurrences are indexed by `Fin N`,
* each occurrence duplicate a value bit `z_i` and a private pairing bit `w_i`.

The first pass checks that every occurrence group belonging to the same
original variable has one common `z` value and one common `w` value.  The
second pass evaluates the 3-CNF on the representative `z` bits and ignores
the `w` bits.  Accepted paired assignments are in bijection with satisfying
base assignments.

At the paired point `(t, 1 - t)`, each accepted pair has weight
`(-1)^N`.  Therefore the canonical multilinear extension evaluated there is
exactly `(-1)^N` times the number of satisfying assignments in `R_m`.

Only this finite combinatorial/algebraic identity is formalized.  No
modular-counting complexity reduction is asserted.
-/

namespace PNP.PairedProgramIdentity

/-! ## Finite 3-CNF and occurrence layout -/

inductive Literal (n : Nat) where
  | pos : Fin n → Literal n
  | neg : Fin n → Literal n
  deriving DecidableEq

def Literal.var {n : Nat} : Literal n → Fin n
  | .pos j => j
  | .neg j => j

def Literal.eval {n : Nat} (a : Fin n → Bool) : Literal n → Bool
  | .pos j => a j
  | .neg j => !(a j)

abbrev BaseAssignment (n : Nat) := Fin n → Bool
abbrev FormulaTable (n : Nat) := BaseAssignment n → Bool

/-- A 3-clause is a triple of literal-occurrence indices.  Repeated indices
are allowed, so unit and binary clauses are represented by repetition. -/
abbrev ClauseOccurrence (N : Nat) := Fin N × Fin N × Fin N

/-- A finite 3-CNF over the `N` occurrence positions. -/
abbrev CNF3 (N : Nat) := List (ClauseOccurrence N)

def clauseHolds {n N : Nat} (occ : Fin N → Literal n)
    (a : BaseAssignment n) (c : ClauseOccurrence N) : Bool :=
  (occ c.1).eval a || (occ c.2.1).eval a || (occ c.2.2).eval a

def formulaHolds {n N : Nat} (occ : Fin N → Literal n)
    (F : CNF3 N) (a : BaseAssignment n) : Bool :=
  F.all (fun c => clauseHolds occ a c)

def formulaIndicator {n N : Nat} (occ : Fin N → Literal n)
    (F : CNF3 N) (a : BaseAssignment n) : Int :=
  if formulaHolds occ F a = true then 1 else 0

/-- The occurrence layout records the literal at every position and chooses
one representative occurrence for each variable. -/
structure Layout (n N : Nat) where
  occ : Fin N → Literal n
  rep : Fin n → Fin N
  rep_var : ∀ j, (occ (rep j)).var = j

/-! ## Paired two-pass program -/

abbrev PairedAssignment (N : Nat) := Fin N → (Bool × Bool)

def zBit {N : Nat} (p : PairedAssignment N) (i : Fin N) : Bool :=
  (p i).1

def wBit {N : Nat} (p : PairedAssignment N) (i : Fin N) : Bool :=
  (p i).2

def representativeBits {n N : Nat} (L : Layout n N)
    (p : PairedAssignment N) : BaseAssignment n :=
  fun j => zBit p (L.rep j)

/-- First pass: within each variable group, both `z_i` and `w_i` agree with
the representative `z` bit of that group.  Hence all `2 * r` bits in a
variable group are equal. -/
def firstPass {n N : Nat} (L : Layout n N)
    (p : PairedAssignment N) : Bool :=
  (List.finRange N).all fun i =>
    let r := L.rep (L.occ i).var
    (zBit p i == zBit p r) && (wBit p i == zBit p r)

/-- Second pass: evaluate the formula using the representative `z` bits. -/
def secondPass {n N : Nat} (formula : FormulaTable n) (L : Layout n N)
    (p : PairedAssignment N) : Bool :=
  formula (representativeBits L p)

def twoPassAccept {n N : Nat} (formula : FormulaTable n) (L : Layout n N)
    (p : PairedAssignment N) : Bool :=
  firstPass L p && secondPass formula L p

def twoPassIndicator {n N : Nat} (formula : FormulaTable n)
    (L : Layout n N) (p : PairedAssignment N) : Int :=
  if twoPassAccept formula L p = true then 1 else 0

def extendPaired {n N : Nat} (L : Layout n N)
    (a : BaseAssignment n) : PairedAssignment N :=
  fun i =>
    let b := a (L.occ i).var
    (b, b)

theorem mem_finRange {k : Nat} (i : Fin k) : i ∈ List.finRange k := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
      by_cases hlast : i.val = k
      · have hi : i = Fin.last k := Fin.ext (by simpa [Fin.last] using hlast)
        rw [hi, List.finRange_succ_last]
        simp
      · have hlt : i.val < k := by omega
        let j : Fin k := ⟨i.val, hlt⟩
        have hj : j.castSucc = i := Fin.ext rfl
        rw [List.finRange_succ_last, List.mem_append]
        left
        rw [List.mem_map]
        exact ⟨j, ih j, hj⟩

theorem firstPass_eq_true_iff {n N : Nat} (L : Layout n N)
    (p : PairedAssignment N) :
    firstPass L p = true ↔
      ∀ i : Fin N,
        zBit p i = zBit p (L.rep (L.occ i).var) ∧
        wBit p i = zBit p (L.rep (L.occ i).var) := by
  simp only [firstPass, List.all_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h i
    exact h i (mem_finRange i)
  · intro h i _
    exact h i

theorem firstPass_extendPaired {n N : Nat} (L : Layout n N)
    (a : BaseAssignment n) :
    firstPass L (extendPaired L a) = true := by
  rw [firstPass_eq_true_iff]
  intro i
  constructor <;>
    simp only [zBit, wBit, extendPaired, L.rep_var]

theorem repBits_extendPaired {n N : Nat} (L : Layout n N)
    (a : BaseAssignment n) :
    representativeBits L (extendPaired L a) = a := by
  funext j
  simp only [representativeBits, zBit, extendPaired, L.rep_var]

theorem firstPass_eq_extend_iff {n N : Nat} (L : Layout n N)
    (p : PairedAssignment N) :
    firstPass L p = true ↔ p = extendPaired L (representativeBits L p) := by
  constructor
  · intro h
    have hc := (firstPass_eq_true_iff L p).mp h
    funext i
    rcases hc i with ⟨hz, hw⟩
    apply Prod.ext
    · exact hz
    · exact hw
  · intro h
    rw [h]
    exact firstPass_extendPaired L (representativeBits L p)

theorem twoPassAccept_extend_iff {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N)
    (a : BaseAssignment n) :
    twoPassAccept formula L (extendPaired L a) = true ↔
      formula a = true := by
  constructor
  · intro h
    rw [twoPassAccept, Bool.and_eq_true] at h
    simpa [secondPass, repBits_extendPaired] using h.2
  · intro h
    rw [twoPassAccept, Bool.and_eq_true]
    constructor
    · exact firstPass_extendPaired L a
    · simpa [secondPass, repBits_extendPaired] using h

/-! ## Bijection between accepted paired assignments and satisfying
assignments -/

abbrev Satisfying {n : Nat} (formula : FormulaTable n) :=
  {a : BaseAssignment n // formula a = true}

abbrev Accepted {n N : Nat} (formula : FormulaTable n) (L : Layout n N) :=
  {p : PairedAssignment N // twoPassAccept formula L p = true}

def acceptToSat {n N : Nat} {formula : FormulaTable n} {L : Layout n N}
    (p : Accepted formula L) : Satisfying formula :=
  ⟨representativeBits L p.val, by
    have hp := p.property
    rw [twoPassAccept, Bool.and_eq_true] at hp
    simpa [secondPass] using hp.2⟩

def satToAccept {n N : Nat} {formula : FormulaTable n} {L : Layout n N}
    (a : Satisfying formula) : Accepted formula L := by
  refine ⟨extendPaired L a.val, ?_⟩
  exact (twoPassAccept_extend_iff formula L a.val).mpr a.property

theorem satToAccept_acceptToSat {n N : Nat} {formula : FormulaTable n}
    {L : Layout n N} (p : Accepted formula L) :
    satToAccept (acceptToSat p) = p := by
  apply Subtype.ext
  have hfirst : firstPass L p.val = true := by
    have hp := p.property
    rw [twoPassAccept, Bool.and_eq_true] at hp
    exact hp.1
  exact ((firstPass_eq_extend_iff L p.val).mp hfirst).symm

theorem acceptToSat_satToAccept {n N : Nat} {formula : FormulaTable n}
    {L : Layout n N} (a : Satisfying formula) :
    acceptToSat (L := L) (satToAccept (formula := formula) (L := L) a) = a := by
  apply Subtype.ext
  exact repBits_extendPaired (L := L) a.val

/-! ## The ring `R_m = (Z/mZ)[t]/(t² - t - 1)` -/

abbrev ZMod (m : Nat) := Fin m
abbrev R (m : Nat) := Fin m × Fin m

def zZero {m : Nat} (hm : 2 ≤ m) : ZMod m := ⟨0, by omega⟩
def zOne {m : Nat} (hm : 2 ≤ m) : ZMod m := ⟨1, by omega⟩
def zMinusOne {m : Nat} (hm : 2 ≤ m) : ZMod m := ⟨m - 1, by omega⟩

def zSub {m : Nat} (hm : 2 ≤ m) (x y : ZMod m) : ZMod m :=
  ⟨(x.val + m - y.val) % m, Nat.mod_lt _ (by omega)⟩

def rZero {m : Nat} (hm : 2 ≤ m) : R m := (zZero hm, zZero hm)
def rOne {m : Nat} (hm : 2 ≤ m) : R m := (zOne hm, zZero hm)
def rMinusOne {m : Nat} (hm : 2 ≤ m) : R m := (zMinusOne hm, zZero hm)
def rT {m : Nat} (hm : 2 ≤ m) : R m := (zZero hm, zOne hm)
def rOneMinusT {m : Nat} (hm : 2 ≤ m) : R m := (zOne hm, zMinusOne hm)
def rTMinusOne {m : Nat} (hm : 2 ≤ m) : R m := (zMinusOne hm, zOne hm)
def rNegT {m : Nat} (hm : 2 ≤ m) : R m := (zZero hm, zMinusOne hm)

def rAdd {m : Nat} (x y : R m) : R m := (x.1 + y.1, x.2 + y.2)

def rSub {m : Nat} (hm : 2 ≤ m) (x y : R m) : R m :=
  (zSub hm x.1 y.1, zSub hm x.2 y.2)

def rMul {m : Nat} (x y : R m) : R m :=
  (x.1 * y.1 + x.2 * y.2,
   x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

theorem rMul_comm {m : Nat} (x y : R m) :
    rMul x y = rMul y x := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [rMul, Fin.val_add, Fin.val_mul,
      ← Nat.add_mod, ← Nat.mul_mod, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.mod_mod, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm,
      Nat.add_assoc]

theorem one_minus_one_sq_mod {m : Nat} (hm : 2 ≤ m) :
    ((m - 1) * (m - 1)) % m = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hsq : (k + 2 - 1) * (k + 2 - 1) = (k + 2) * k + 1 := by
    simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm,
      Nat.mul_left_comm, Nat.mul_assoc]
    omega
  rw [hsq, Nat.mul_add_mod_self_left]
  exact Nat.mod_eq_of_lt (by omega)

theorem t_mul_tMinusOne (m : Nat) (hm : 2 ≤ m) :
    rMul (rT hm) (rTMinusOne hm) = rOne hm := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [rMul, rT, rTMinusOne, rOne, zZero, zOne, zMinusOne,
      Fin.val_add, Fin.val_mul,
      ← Nat.add_mod, ← Nat.mul_mod, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.mod_mod, Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one,
      Nat.zero_add]
  · exact Nat.mod_eq_of_lt (by omega)
  · have hsum : (m - 1) + 1 = m := by omega
    rw [hsum, Nat.mod_self]

theorem t_mul_oneMinusT (m : Nat) (hm : 2 ≤ m) :
    rMul (rT hm) (rOneMinusT hm) = rMinusOne hm := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [rMul, rT, rOneMinusT, rMinusOne, zZero, zOne, zMinusOne,
      Fin.val_add, Fin.val_mul,
      ← Nat.add_mod, ← Nat.mul_mod, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.mod_mod, Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one,
      Nat.zero_add]
  · exact Nat.mod_eq_of_lt (by omega)
  · have hsum : 0 + 1 + (m - 1) = m := by omega
    rw [hsum, Nat.mod_self]

theorem oneMinusT_mul_t (m : Nat) (hm : 2 ≤ m) :
    rMul (rOneMinusT hm) (rT hm) = rMinusOne hm := by
  rw [rMul_comm]
  exact t_mul_oneMinusT m hm

theorem rMul_one (m : Nat) (hm : 2 ≤ m) (x : R m) :
    rMul x (rOne hm) = x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;> apply Fin.ext <;>
    simp [rMul, rOne, zZero, zOne, Fin.val_add, Fin.val_mul,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem rOne_mul (m : Nat) (hm : 2 ≤ m) (x : R m) :
    rMul (rOne hm) x = x := by
  rw [rMul_comm]
  exact rMul_one m hm x

theorem rMinusOne_mul_self (m : Nat) (hm : 2 ≤ m) :
    rMul (rMinusOne hm) (rMinusOne hm) = rOne hm := by
  have hsq := one_minus_one_sq_mod hm
  apply Prod.ext
  · apply Fin.ext
    simpa [rMul, rMinusOne, rOne, zZero, zOne, zMinusOne,
      Fin.val_add, Fin.val_mul] using hsq
  · apply Fin.ext
    simp [rMul, rMinusOne, rOne, zZero, zOne, zMinusOne,
      Fin.val_add, Fin.val_mul]

theorem rMinusOne_mul_one (m : Nat) (hm : 2 ≤ m) :
    rMul (rMinusOne hm) (rOne hm) = rMinusOne hm :=
  rMul_one m hm (rMinusOne hm)

theorem rOne_mul_minusOne (m : Nat) (hm : 2 ≤ m) :
    rMul (rOne hm) (rMinusOne hm) = rMinusOne hm :=
  rOne_mul m hm (rMinusOne hm)

def rNegOnePow (m : Nat) (hm : 2 ≤ m) : Nat → R m
  | 0 => rOne hm
  | n + 1 => if n % 2 = 0 then rMinusOne hm else rOne hm

theorem rNegOnePow_eq_parity (m : Nat) (hm : 2 ≤ m) (N : Nat) :
    rNegOnePow m hm N =
      if N % 2 = 0 then rOne hm else rMinusOne hm := by
  cases N with
  | zero => simp [rNegOnePow]
  | succ n =>
      simp only [rNegOnePow]
      cases h : n % 2 with
      | zero =>
          have hodd : (n + 1) % 2 = 1 := by omega
          simp [h, hodd]
      | succ k =>
          have heven : (n + 1) % 2 = 0 := by omega
          simp [h, heven]

theorem rOne_mul_rNegOnePow (m : Nat) (hm : 2 ≤ m) (N : Nat) :
    rMul (rOne hm) (rNegOnePow m hm N) = rNegOnePow m hm N :=
  rOne_mul m hm _

theorem rMinusOne_mul_rNegOnePow (m : Nat) (hm : 2 ≤ m) (N : Nat) :
    rMul (rMinusOne hm) (rNegOnePow m hm N) = rNegOnePow m hm (N + 1) := by
  cases h : N % 2 with
  | zero =>
      have hsucc : (N + 1) % 2 = 1 := by omega
      rw [rNegOnePow_eq_parity, rNegOnePow_eq_parity]
      simp [h, hsucc, rMinusOne_mul_one]
  | succ k =>
      have hsucc : (N + 1) % 2 = 0 := by omega
      rw [rNegOnePow_eq_parity, rNegOnePow_eq_parity]
      simp [h, hsucc, rMinusOne_mul_self]

def rSum (m : Nat) (hm : 2 ≤ m) : List (R m) → R m
  | [] => rZero hm
  | x :: xs => rAdd x (rSum m hm xs)

def rRepeatAdd (m : Nat) (hm : 2 ≤ m) : Nat → R m → R m
  | 0, _ => rZero hm
  | n + 1, x => rAdd x (rRepeatAdd m hm n x)

theorem rAdd_zero_left (m : Nat) (hm : 2 ≤ m) (x : R m) :
    rAdd (rZero hm) x = x := by
  rcases x with ⟨a, b⟩
  apply Prod.ext <;> apply Fin.ext <;>
    simp [rAdd, rZero, zZero, Fin.val_add,
      Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

theorem rSum_map_const {α : Type} (m : Nat) (hm : 2 ≤ m)
    (xs : List α) (c : R m) :
    rSum m hm (xs.map (fun _ => c)) =
      rRepeatAdd m hm xs.length c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [rSum, rRepeatAdd, ih]

/-! ## Paired-point coordinate weights -/

def coordWeight {m : Nat} (hm : 2 ≤ m) (point : R m) (bit : Bool) : R m :=
  if bit then point else rSub hm (rOne hm) point

def zPointWeight (m : Nat) (hm : 2 ≤ m) (bit : Bool) : R m :=
  coordWeight hm (rT hm) bit

def wPointWeight (m : Nat) (hm : 2 ≤ m) (bit : Bool) : R m :=
  coordWeight hm (rOneMinusT hm) bit

theorem rSub_one_oneMinusT (m : Nat) (hm : 2 ≤ m) :
    rSub hm (rOne hm) (rOneMinusT hm) = rT hm := by
  apply Prod.ext <;> apply Fin.ext
  · simp [rSub, rOne, rOneMinusT, rT, zOne, zMinusOne, zZero, zSub]
    have h : 1 + m - 1 = m := by omega
    rw [h, Nat.mod_self]
  · simp [rSub, rOne, rOneMinusT, rT, zOne, zMinusOne, zZero, zSub]
    have h : m - (m - 1) = 1 := by omega
    rw [h, Nat.mod_eq_of_lt (by omega)]

theorem rSub_one_t (m : Nat) (hm : 2 ≤ m) :
    rSub hm (rOne hm) (rT hm) = rOneMinusT hm := by
  apply Prod.ext <;> apply Fin.ext
  · simp [rSub, rOne, rOneMinusT, rT, zOne, zMinusOne, zZero, zSub]
    exact Nat.mod_eq_of_lt (by omega)
  · simp [rSub, rOne, rOneMinusT, rT, zOne, zMinusOne, zZero, zSub]

theorem zPointWeight_true (m : Nat) (hm : 2 ≤ m) :
    zPointWeight m hm true = rT hm := rfl

theorem zPointWeight_false (m : Nat) (hm : 2 ≤ m) :
    zPointWeight m hm false = rOneMinusT hm := by
  simp [zPointWeight, coordWeight, rSub_one_t]

theorem wPointWeight_true (m : Nat) (hm : 2 ≤ m) :
    wPointWeight m hm true = rOneMinusT hm := rfl

theorem wPointWeight_false (m : Nat) (hm : 2 ≤ m) :
    wPointWeight m hm false = rT hm := by
  simp [wPointWeight, coordWeight, rSub_one_oneMinusT]

def pairPointWeight (m : Nat) (hm : 2 ≤ m) (pair : Bool × Bool) : R m :=
  rMul (zPointWeight m hm pair.1) (wPointWeight m hm pair.2)

theorem pairPointWeight_consistent (m : Nat) (hm : 2 ≤ m) (bit : Bool) :
    pairPointWeight m hm (bit, bit) = rMinusOne hm := by
  cases bit with
  | false =>
      simp [pairPointWeight, zPointWeight_false, wPointWeight_false,
        oneMinusT_mul_t]
  | true =>
      simp [pairPointWeight, zPointWeight_true, wPointWeight_true,
        t_mul_oneMinusT]

def pairWeightProduct (m : Nat) (hm : 2 ≤ m) : List (Bool × Bool) → R m
  | [] => rOne hm
  | pair :: rest =>
      rMul (pairPointWeight m hm pair) (pairWeightProduct m hm rest)

theorem pairWeightProduct_consistent (m : Nat) (hm : 2 ≤ m)
    (pairs : List (Bool × Bool))
    (h : ∀ pair, pair ∈ pairs → pair.1 = pair.2) :
    pairWeightProduct m hm pairs = rNegOnePow m hm pairs.length := by
  induction pairs with
  | nil => rfl
  | cons pair rest ih =>
      have hp : pair.1 = pair.2 := h pair (List.mem_cons_self ..)
      have hrest : ∀ q, q ∈ rest → q.1 = q.2 :=
        fun q hq => h q (List.mem_cons_of_mem pair hq)
      rw [pairWeightProduct, ih hrest]
      cases pair with
      | mk z w =>
          simp only at hp
          subst w
          rw [pairPointWeight_consistent]
          exact rMinusOne_mul_rNegOnePow m hm rest.length

def pairedAssignmentWeight {m N : Nat} (hm : 2 ≤ m)
    (p : PairedAssignment N) : R m :=
  pairWeightProduct m hm
    ((List.finRange N).map (fun i => p i))

theorem pairedAssignmentWeight_of_firstPass {m N : Nat} (hm : 2 ≤ m)
    {n : Nat} (L : Layout n N) {p : PairedAssignment N}
    (hfirst : firstPass L p = true) :
    pairedAssignmentWeight hm p = rNegOnePow m hm N := by
  rw [pairedAssignmentWeight]
  have hcoord := (firstPass_eq_true_iff L p).mp hfirst
  have h : ∀ pair, pair ∈ (List.finRange N).map (fun i => p i) →
      pair.1 = pair.2 := by
    intro pair hpair
    rcases List.mem_map.mp hpair with ⟨i, _, rfl⟩
    rcases hcoord i with ⟨hz, hw⟩
    change zBit p i = wBit p i
    exact hz.trans hw.symm
  rw [pairWeightProduct_consistent m hm _ h]
  simp

/-! ## Finite word enumeration and coding of assignments -/

def extendLists {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 =>
      (extendLists alphabet n).flatMap fun xs =>
        alphabet.map (fun a => a :: xs)

theorem length_of_mem_extendLists {α : Type} (alphabet : List α)
    {n : Nat} {xs : List α} (h : xs ∈ extendLists alphabet n) :
    xs.length = n := by
  induction n generalizing xs with
  | zero =>
      simp only [extendLists, List.mem_cons, List.not_mem_nil, or_false] at h
      subst xs
      rfl
  | succ n ih =>
      simp only [extendLists, List.mem_flatMap, List.mem_map] at h
      rcases h with ⟨tail, htail, a, _ha, rfl⟩
      simp [ih htail]

theorem mem_extendLists_of_length {α : Type} (alphabet : List α)
    (hcover : ∀ a : α, a ∈ alphabet) {n : Nat} {xs : List α}
    (h : xs.length = n) : xs ∈ extendLists alphabet n := by
  induction n generalizing xs with
  | zero =>
      cases xs with
      | nil => simp [extendLists]
      | cons x rest => simp at h
  | succ n ih =>
      cases xs with
      | nil => simp at h
      | cons x rest =>
          have hrest : rest.length = n := by simpa using h
          simp only [extendLists, List.mem_flatMap, List.mem_map]
          refine ⟨rest, ih hrest, x, hcover x, ?_⟩
          rfl

theorem nodup_append {α : Type} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hdisj : ∀ x, x ∈ l₁ → x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a as ih =>
      have hcons := List.nodup_cons.mp h₁
      apply List.nodup_cons.mpr
      constructor
      · intro hmem
        rcases List.mem_append.mp hmem with hleft | hright
        · exact hcons.1 hleft
        · exact hdisj a (List.mem_cons_self ..) hright
      · exact ih hcons.2
          (fun x hx => hdisj x (List.mem_cons_of_mem a hx))

theorem nodup_flatMap {α β : Type} {l : List α} {f : α → List β}
    (hl : l.Nodup)
    (hf : ∀ a, a ∈ l → (f a).Nodup)
    (hdisj : ∀ a b, a ∈ l → b ∈ l → a ≠ b →
      ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      rw [List.nodup_cons] at hl
      simp only [List.flatMap_cons]
      refine nodup_append (hf a (List.mem_cons_self ..)) (ih hl.2 ?_ ?_) ?_
      · intro b hb
        exact hf b (List.mem_cons_of_mem a hb)
      · intro b c hb hc hbc
        exact hdisj b c (List.mem_cons_of_mem a hb)
          (List.mem_cons_of_mem a hc) hbc
      · intro x hxa hxrest
        rcases List.mem_flatMap.mp hxrest with ⟨b, hb, hxb⟩
        have hab : a ≠ b := by
          intro hab
          subst hab
          exact hl.1 hb
        exact hdisj a b (List.mem_cons_self ..) (List.mem_cons_of_mem a hb)
          hab (x := x) hxa hxb

theorem nodup_map_of_injective {α β : Type}
    (xs : List α) (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    (hxs : xs.Nodup) : (xs.map f).Nodup := by
  change List.Pairwise (fun a b : β => a ≠ b) (xs.map f)
  rw [List.pairwise_map]
  change List.Pairwise (fun a b : α => a ≠ b) xs at hxs
  exact List.Pairwise.imp (fun {a b} hne heq => hne (hf a b heq)) hxs

theorem nodup_extendLists {α : Type} (alphabet : List α)
    (halphabet : alphabet.Nodup) :
    ∀ n : Nat, (extendLists alphabet n).Nodup
  | 0 => by simp [extendLists]
  | n + 1 => by
      simp only [extendLists]
      refine nodup_flatMap (nodup_extendLists alphabet halphabet n) ?_ ?_
      · intro xs _hxs
        apply nodup_map_of_injective alphabet
          (fun a => a :: xs)
        · intro a b h
          injection h
        · exact halphabet
      · intro xs ys hxs hys hne
        intro pair hpairx hpairy
        rcases List.mem_map.mp hpairx with ⟨a, _, ha⟩
        rcases List.mem_map.mp hpairy with ⟨b, _, hb⟩
        have hcons : a :: xs = b :: ys := ha.trans hb.symm
        injection hcons with _ htail
        exact hne htail

def allBaseWords (n : Nat) : List (List Bool) :=
  extendLists [false, true] n

def allPairedWords (N : Nat) : List (List (Bool × Bool)) :=
  extendLists
    [(false, false), (false, true), (true, false), (true, true)] N

theorem mem_allBaseWords_iff (n : Nat) (w : List Bool) :
    w ∈ allBaseWords n ↔ w.length = n := by
  constructor
  · exact length_of_mem_extendLists _
  · intro h
    apply mem_extendLists_of_length
    · intro b
      cases b <;> simp
    · exact h

theorem mem_allPairedWords_iff (N : Nat) (w : List (Bool × Bool)) :
    w ∈ allPairedWords N ↔ w.length = N := by
  constructor
  · exact length_of_mem_extendLists _
  · intro h
    apply mem_extendLists_of_length
    · intro pair
      rcases pair with ⟨z, w⟩
      cases z <;> cases w <;> simp
    · exact h

theorem nodup_allBaseWords (n : Nat) : (allBaseWords n).Nodup := by
  apply nodup_extendLists
  decide

theorem nodup_allPairedWords (N : Nat) : (allPairedWords N).Nodup := by
  apply nodup_extendLists
  decide

def decodeBase (n : Nat) (w : List Bool) : BaseAssignment n :=
  fun i => w.getD i.val false

def decodePaired (N : Nat) (w : List (Bool × Bool)) : PairedAssignment N :=
  fun i => w.getD i.val (false, false)

def encodeBase {n : Nat} (a : BaseAssignment n) : List Bool :=
  List.ofFn a

def encodePaired {N : Nat} (p : PairedAssignment N) :
    List (Bool × Bool) :=
  List.ofFn p

theorem getD_of_lt {α : Type} (w : List α) (i : Nat)
    (hi : i < w.length) (d : α) : w.getD i d = w[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem decodeBase_encodeBase {n : Nat} (a : BaseAssignment n) :
    decodeBase n (encodeBase a) = a := by
  funext i
  simp [decodeBase, encodeBase, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]

theorem decodePaired_encodePaired {N : Nat} (p : PairedAssignment N) :
    decodePaired N (encodePaired p) = p := by
  funext i
  simp [decodePaired, encodePaired, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn]

theorem encodeBase_decodeBase {n : Nat} {w : List Bool}
    (hw : w.length = n) : encodeBase (decodeBase n w) = w := by
  apply List.ext_getElem
  · simp [encodeBase, hw]
  · intro i h₁ h₂
    change (List.ofFn (decodeBase n w))[i] = w[i]
    rw [List.getElem_ofFn]
    exact getD_of_lt w i h₂ false

theorem encodePaired_decodePaired {N : Nat} {w : List (Bool × Bool)}
    (hw : w.length = N) :
    encodePaired (decodePaired N w) = w := by
  apply List.ext_getElem
  · simp [encodePaired, hw]
  · intro i h₁ h₂
    change (List.ofFn (decodePaired N w))[i] = w[i]
    rw [List.getElem_ofFn]
    exact getD_of_lt w i h₂ (false, false)

theorem length_le_of_nodup_subset {α : Type} [BEq α] [LawfulBEq α]
    {xs ys : List α} (hxs : xs.Nodup)
    (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction ys generalizing xs with
  | nil =>
      have hnil : xs = [] := by
        cases xs with
        | nil => rfl
        | cons a as =>
            have ha := hsub a (List.mem_cons_self ..)
            simp at ha
      simp [hnil]
  | cons y ys ih =>
      have hxs' : (xs.erase y).Nodup := List.Nodup.erase y hxs
      have hnot : y ∉ xs.erase y := by
        clear ih hsub hxs'
        induction xs with
        | nil => simp
        | cons x xs ihx =>
            rw [List.nodup_cons] at hxs
            rw [List.erase_cons]
            by_cases hxy : (x == y) = true
            · rw [if_pos hxy]
              intro hmem
              have hxy' : x = y := by simpa using hxy
              subst x
              exact hxs.1 hmem
            · rw [if_neg hxy]
              intro hmem
              simp only [List.mem_cons] at hmem
              rcases hmem with hhead | htail
              · have hxy_ne : x ≠ y := by
                  intro hxy_eq
                  subst x
                  simp at hxy
                exact hxy_ne hhead.symm
              · exact ihx hxs.2 htail
      have hsub' : ∀ x, x ∈ xs.erase y → x ∈ ys := by
        intro x hx
        have hxne : x ≠ y := by
          intro hxy
          subst x
          exact hnot hx
        have hxmem : x ∈ xs :=
          (List.mem_erase_of_ne hxne).mp hx
        rcases List.mem_cons.mp (hsub x hxmem) with hhead | htail
        · exact False.elim (hxne hhead)
        · exact htail
      have hbound := ih hxs' hsub'
      simp only [List.length_cons]
      by_cases hy : y ∈ xs
      · have hlen := List.length_erase_of_mem hy
        have hpos := List.length_pos_of_mem hy
        omega
      · have herase := List.erase_of_not_mem hy
        have hbound' : xs.length ≤ ys.length := by
          simpa [herase] using hbound
        omega

theorem nodup_map_of_inj_on {α β : Type}
    (xs : List α) (f : α → β) (hxs : xs.Nodup)
    (hf : ∀ x, x ∈ xs → ∀ y, y ∈ xs → f x = f y → x = y) :
    (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      rw [List.nodup_cons] at hxs
      rw [List.map_cons, List.nodup_cons]
      constructor
      · intro hmem
        rcases List.mem_map.mp hmem with ⟨y, hy, hxy⟩
        have hxmem : x ∈ x :: xs := List.mem_cons_self ..
        have hymem : y ∈ x :: xs := List.mem_cons_of_mem x hy
        have hxy' : x = y := hf x hxmem y hymem hxy.symm
        subst y
        exact hxs.1 hy
      · apply ih hxs.2
        intro a ha b hb hab
        exact hf a (List.mem_cons_of_mem x ha)
          b (List.mem_cons_of_mem x hb) hab

/-! ## Enumerated satisfying and accepted assignments -/

def satisfyingWords {n : Nat} (formula : FormulaTable n) : List (List Bool) :=
  (allBaseWords n).filter (fun w => formula (decodeBase n w))

def acceptedWords {n N : Nat} (formula : FormulaTable n) (L : Layout n N) :
    List (List (Bool × Bool)) :=
  (allPairedWords N).filter
    (fun w => twoPassAccept formula L (decodePaired N w))

def extendPairedWord {n N : Nat} (L : Layout n N) (w : List Bool) :
    List (Bool × Bool) :=
  encodePaired (extendPaired L (decodeBase n w))

def acceptedToBaseWord {n N : Nat} (L : Layout n N)
    (w : List (Bool × Bool)) : List Bool :=
  encodeBase (representativeBits L (decodePaired N w))

theorem extendPairedWord_length {n N : Nat} (L : Layout n N)
    (w : List Bool) : (extendPairedWord L w).length = N := by
  simp [extendPairedWord, encodePaired]

theorem acceptedToBaseWord_length {n N : Nat} (L : Layout n N)
    (w : List (Bool × Bool)) : (acceptedToBaseWord L w).length = n := by
  simp [acceptedToBaseWord, encodeBase]

theorem decodePaired_extendPairedWord {n N : Nat} (L : Layout n N)
    (w : List Bool) :
    decodePaired N (extendPairedWord L w) =
      extendPaired L (decodeBase n w) := by
  exact decodePaired_encodePaired _

theorem decodeBase_acceptedToBaseWord {n N : Nat} (L : Layout n N)
    (w : List (Bool × Bool)) :
    decodeBase n (acceptedToBaseWord L w) =
      representativeBits L (decodePaired N w) := by
  exact decodeBase_encodeBase _

theorem extendPairedWord_mem_allPairedWords {n N : Nat} (L : Layout n N)
    (w : List Bool) :
    extendPairedWord L w ∈ allPairedWords N :=
  (mem_allPairedWords_iff N _).mpr (extendPairedWord_length L w)

theorem acceptedToBaseWord_mem_allBaseWords {n N : Nat} (L : Layout n N)
    (w : List (Bool × Bool)) :
    acceptedToBaseWord L w ∈ allBaseWords n :=
  (mem_allBaseWords_iff n _).mpr (acceptedToBaseWord_length L w)

theorem twoPassAccept_extendPairedWord_iff {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N) (w : List Bool) :
    twoPassAccept formula L (decodePaired N (extendPairedWord L w)) = true ↔
      formula (decodeBase n w) = true := by
  rw [decodePaired_extendPairedWord]
  exact twoPassAccept_extend_iff formula L (decodeBase n w)

theorem extendPairedWord_inj_on {n N : Nat} (L : Layout n N) :
    ∀ w₁, w₁ ∈ allBaseWords n →
      ∀ w₂, w₂ ∈ allBaseWords n →
        extendPairedWord L w₁ = extendPairedWord L w₂ → w₁ = w₂ := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hdecode :
      extendPaired L (decodeBase n w₁) =
        extendPaired L (decodeBase n w₂) := by
    have h := congrArg (decodePaired N) heq
    simpa [decodePaired_extendPairedWord] using h
  have hbits :
      decodeBase n w₁ = decodeBase n w₂ := by
    have h := congrArg (representativeBits L) hdecode
    simpa [repBits_extendPaired] using h
  have hl₁ : w₁.length = n := (mem_allBaseWords_iff n w₁).mp hw₁
  have hl₂ : w₂.length = n := (mem_allBaseWords_iff n w₂).mp hw₂
  calc
    w₁ = encodeBase (decodeBase n w₁) :=
      (encodeBase_decodeBase hl₁).symm
    _ = encodeBase (decodeBase n w₂) := by rw [hbits]
    _ = w₂ := encodeBase_decodeBase hl₂

theorem acceptedToBaseWord_inj_on {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N) :
    ∀ w₁, w₁ ∈ acceptedWords formula L →
      ∀ w₂, w₂ ∈ acceptedWords formula L →
        acceptedToBaseWord L w₁ = acceptedToBaseWord L w₂ → w₁ = w₂ := by
  intro w₁ hw₁ w₂ hw₂ heq
  have hbits :
      representativeBits L (decodePaired N w₁) =
        representativeBits L (decodePaired N w₂) := by
    have h := congrArg (decodeBase n) heq
    simpa [decodeBase_acceptedToBaseWord] using h
  have ha₁ := (List.mem_filter.mp hw₁).2
  have ha₂ := (List.mem_filter.mp hw₂).2
  have hf₁ : firstPass L (decodePaired N w₁) = true := by
    rw [twoPassAccept, Bool.and_eq_true] at ha₁
    exact ha₁.1
  have hf₂ : firstPass L (decodePaired N w₂) = true := by
    rw [twoPassAccept, Bool.and_eq_true] at ha₂
    exact ha₂.1
  have hp₁ := (firstPass_eq_extend_iff L (decodePaired N w₁)).mp hf₁
  have hp₂ := (firstPass_eq_extend_iff L (decodePaired N w₂)).mp hf₂
  have hp : decodePaired N w₁ = decodePaired N w₂ := by
    rw [hp₁, hp₂, hbits]
  have hl₁ : w₁.length = N :=
    (mem_allPairedWords_iff N w₁).mp (List.mem_filter.mp hw₁).1
  have hl₂ : w₂.length = N :=
    (mem_allPairedWords_iff N w₂).mp (List.mem_filter.mp hw₂).1
  calc
    w₁ = encodePaired (decodePaired N w₁) :=
      (encodePaired_decodePaired hl₁).symm
    _ = encodePaired (decodePaired N w₂) := by rw [hp]
    _ = w₂ := encodePaired_decodePaired hl₂

theorem satisfyingWords_map_subset {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N) :
    ∀ w, w ∈ satisfyingWords formula →
      extendPairedWord L w ∈ acceptedWords formula L := by
  intro w hw
  rcases List.mem_filter.mp hw with ⟨hwBase, hsat⟩
  unfold acceptedWords
  rw [List.mem_filter]
  constructor
  · exact extendPairedWord_mem_allPairedWords L w
  · exact (twoPassAccept_extendPairedWord_iff formula L w).mpr hsat

theorem acceptedWords_map_subset {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N) :
    ∀ w, w ∈ acceptedWords formula L →
      acceptedToBaseWord L w ∈ satisfyingWords formula := by
  intro w hw
  unfold satisfyingWords
  rw [List.mem_filter]
  constructor
  · exact acceptedToBaseWord_mem_allBaseWords L w
  · rw [decodeBase_acceptedToBaseWord]
    have ha := (List.mem_filter.mp hw).2
    rw [twoPassAccept, Bool.and_eq_true] at ha
    simpa [secondPass] using ha.2

theorem acceptedWords_length_eq_satisfyingWords_length {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N) :
    (acceptedWords formula L).length = (satisfyingWords formula).length := by
  have hsatNodup : (satisfyingWords formula).Nodup := by
    exact List.Sublist.nodup (List.filter_sublist)
      (nodup_allBaseWords n)
  have haccNodup : (acceptedWords formula L).Nodup := by
    exact List.Sublist.nodup (List.filter_sublist)
      (nodup_allPairedWords N)
  have hmapSatNodup :
      ((satisfyingWords formula).map (extendPairedWord L)).Nodup := by
    apply nodup_map_of_inj_on
    · exact hsatNodup
    · intro w₁ hw₁ w₂ hw₂ heq
      exact extendPairedWord_inj_on L w₁ (List.mem_filter.mp hw₁).1
        w₂ (List.mem_filter.mp hw₂).1 heq
  have hle₁ : (satisfyingWords formula).length ≤
      (acceptedWords formula L).length := by
    have hsub : ∀ x, x ∈ (satisfyingWords formula).map (extendPairedWord L) →
        x ∈ acceptedWords formula L := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact satisfyingWords_map_subset formula L w hw
    have h := length_le_of_nodup_subset hmapSatNodup hsub
    simpa using h
  have hmapAccNodup :
      ((acceptedWords formula L).map (acceptedToBaseWord L)).Nodup := by
    apply nodup_map_of_inj_on
    · exact haccNodup
    · exact acceptedToBaseWord_inj_on formula L
  have hle₂ : (acceptedWords formula L).length ≤
      (satisfyingWords formula).length := by
    have hsub : ∀ x, x ∈ (acceptedWords formula L).map (acceptedToBaseWord L) →
        x ∈ satisfyingWords formula := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
      exact acceptedWords_map_subset formula L w hw
    have h := length_le_of_nodup_subset hmapAccNodup hsub
    simpa using h
  omega

/-! ## Canonical multilinear evaluation at the paired point -/

def weightedEvaluation {m : Nat} (hm : 2 ≤ m) {n N : Nat}
    (formula : FormulaTable n) (L : Layout n N) : R m :=
  rSum m hm ((allPairedWords N).map fun w =>
    let p := decodePaired N w
    if twoPassAccept formula L p = true then
      pairedAssignmentWeight hm p
    else
      rZero hm)

theorem rSum_indicator_eq_filter {α : Type} (m : Nat) (hm : 2 ≤ m)
    (xs : List α) (pred : α → Bool) (f : α → R m) :
    rSum m hm (xs.map (fun x => if pred x = true then f x else rZero hm)) =
      rSum m hm ((xs.filter pred).map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : pred x = true
      · simp [hx, rSum, ih]
      · have hfalse : pred x = false := by
          cases hpred : pred x <;> simp_all
        simp only [hfalse, Bool.false_eq_true, if_false, List.filter_cons,
          List.map_cons, rSum]
        rw [rAdd_zero_left, ih]

theorem weightedEvaluation_eq_filter_sum {m : Nat} (hm : 2 ≤ m)
    {n N : Nat} (formula : FormulaTable n) (L : Layout n N) :
    weightedEvaluation hm formula L =
      rSum m hm
        ((acceptedWords formula L).map
          (fun w => pairedAssignmentWeight hm (decodePaired N w))) := by
  unfold weightedEvaluation acceptedWords
  exact rSum_indicator_eq_filter m hm (allPairedWords N)
    (fun w => twoPassAccept formula L (decodePaired N w))
    (fun w => pairedAssignmentWeight hm (decodePaired N w))

theorem weightedEvaluation_eq_sign_repeatAdd {m : Nat} (hm : 2 ≤ m)
    {n N : Nat} (formula : FormulaTable n) (L : Layout n N) :
    weightedEvaluation hm formula L =
      rRepeatAdd m hm (acceptedWords formula L).length (rNegOnePow m hm N) := by
  rw [weightedEvaluation_eq_filter_sum]
  have hconst :
      (acceptedWords formula L).map
          (fun w => pairedAssignmentWeight hm (decodePaired N w)) =
        (acceptedWords formula L).map (fun _ => rNegOnePow m hm N) := by
    apply List.map_congr_left
    intro w hw
    have ha := (List.mem_filter.mp hw).2
    have hf : firstPass L (decodePaired N w) = true := by
      rw [twoPassAccept, Bool.and_eq_true] at ha
      exact ha.1
    exact pairedAssignmentWeight_of_firstPass hm L hf
  rw [hconst]
  exact rSum_map_const m hm (acceptedWords formula L) _

theorem pairedProgram_weighted_identity {m : Nat} (hm : 2 ≤ m)
    {n N : Nat} (formula : FormulaTable n) (L : Layout n N) :
    weightedEvaluation hm formula L =
      rRepeatAdd m hm (satisfyingWords formula).length (rNegOnePow m hm N) := by
  rw [weightedEvaluation_eq_sign_repeatAdd,
    acceptedWords_length_eq_satisfyingWords_length formula L]

theorem pairedProgram_weighted_identity_parity {m : Nat} (hm : 2 ≤ m)
    {n N : Nat} (formula : FormulaTable n) (L : Layout n N) :
    weightedEvaluation hm formula L =
      rRepeatAdd m hm (satisfyingWords formula).length
        (if N % 2 = 0 then rOne hm else rMinusOne hm) := by
  rw [pairedProgram_weighted_identity, rNegOnePow_eq_parity]

def formulaSatCount {n N : Nat} (occ : Fin N → Literal n) (F : CNF3 N) : Nat :=
  (satisfyingWords (formulaHolds occ F)).length

theorem cnf_pairedProgram_weighted_identity {m : Nat} (hm : 2 ≤ m)
    {n N : Nat} (F : CNF3 N) (L : Layout n N) :
    weightedEvaluation hm (formulaHolds L.occ F) L =
      rRepeatAdd m hm (formulaSatCount L.occ F) (rNegOnePow m hm N) := by
  exact pairedProgram_weighted_identity hm (formulaHolds L.occ F) L

theorem cnf_pairedProgram_weighted_identity_parity {m : Nat} (hm : 2 ≤ m)
    {n N : Nat} (F : CNF3 N) (L : Layout n N) :
    weightedEvaluation hm (formulaHolds L.occ F) L =
      rRepeatAdd m hm (formulaSatCount L.occ F)
        (if N % 2 = 0 then rOne hm else rMinusOne hm) := by
  exact pairedProgram_weighted_identity_parity hm (formulaHolds L.occ F) L

theorem cnf_acceptToSat_satToAccept {n N : Nat}
    (F : CNF3 N) (L : Layout n N)
    (p : Accepted (formulaHolds L.occ F) L) :
    satToAccept (acceptToSat p) = p :=
  satToAccept_acceptToSat p

theorem cnf_satToAccept_acceptToSat {n N : Nat}
    (F : CNF3 N) (L : Layout n N)
    (a : Satisfying (formulaHolds L.occ F)) :
    acceptToSat (satToAccept (L := L) a) = a :=
  acceptToSat_satToAccept a

#print axioms satToAccept_acceptToSat
#print axioms acceptToSat_satToAccept
#print axioms pairedAssignmentWeight_of_firstPass
#print axioms acceptedWords_length_eq_satisfyingWords_length
#print axioms pairedProgram_weighted_identity
#print axioms pairedProgram_weighted_identity_parity
#print axioms cnf_pairedProgram_weighted_identity
#print axioms cnf_pairedProgram_weighted_identity_parity

end PNP.PairedProgramIdentity
