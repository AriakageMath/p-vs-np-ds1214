import Lean

namespace PNP.PairedRingGeneral

abbrev ZMod (m : Nat) := Fin m

def zZero {m : Nat} (hm : 2 ≤ m) : ZMod m :=
  ⟨0, by omega⟩

def zOne {m : Nat} (hm : 2 ≤ m) : ZMod m :=
  ⟨1, by omega⟩

def zTwo {m : Nat} (hm : 2 < m) : ZMod m :=
  ⟨2, hm⟩

def zMinusOne {m : Nat} (hm : 2 ≤ m) : ZMod m :=
  ⟨m - 1, by omega⟩

def zSub {m : Nat} (hm : 2 ≤ m) (x y : ZMod m) : ZMod m :=
  ⟨(x.val + m - y.val) % m, Nat.mod_lt _ (by omega)⟩

abbrev R (m : Nat) := Fin m × Fin m

def rZero {m : Nat} (hm : 2 ≤ m) : R m :=
  (zZero hm, zZero hm)

def rOne {m : Nat} (hm : 2 ≤ m) : R m :=
  (zOne hm, zZero hm)

def rMinusOne {m : Nat} (hm : 2 ≤ m) : R m :=
  (zMinusOne hm, zZero hm)

def rAdd {m : Nat} (x y : R m) : R m :=
  (x.1 + y.1, x.2 + y.2)

def rSub {m : Nat} (hm : 2 ≤ m) (x y : R m) : R m :=
  (zSub hm x.1 y.1, zSub hm x.2 y.2)

def rMul {m : Nat} (x y : R m) : R m :=
  (x.1 * y.1 + x.2 * y.2,
   x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def rT {m : Nat} (hm : 2 ≤ m) : R m :=
  (zZero hm, zOne hm)

def rOneMinusT {m : Nat} (hm : 2 ≤ m) : R m :=
  (zOne hm, zMinusOne hm)

def rTMinusOne {m : Nat} (hm : 2 ≤ m) : R m :=
  (zMinusOne hm, zOne hm)

def rNegT {m : Nat} (hm : 2 ≤ m) : R m :=
  (zZero hm, zMinusOne hm)

def R.IsUnit {m : Nat} (hm : 2 ≤ m) (x : R m) : Prop :=
  ∃ y : R m, rMul x y = rOne hm ∧ rMul y x = rOne hm

theorem rMul_comm {m : Nat} (x y : R m) :
    rMul x y = rMul y x := by
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [rMul, Fin.val_add, Fin.val_mul,
      ← Nat.add_mod, ← Nat.mul_mod, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.mod_mod, Nat.mul_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

theorem one_minus_one_sq {m : Nat} (hm : 2 ≤ m) :
    (m - 1) * (m - 1) = m * (m - 2) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  simp [Nat.add_mul, Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  omega

theorem one_minus_one_sq_mod {m : Nat} (hm : 2 ≤ m) :
    ((m - 1) * (m - 1)) % m = 1 := by
  rw [one_minus_one_sq hm, Nat.mul_add_mod_self_left]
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

theorem oneMinusT_mul_negT (m : Nat) (hm : 2 ≤ m) :
    rMul (rOneMinusT hm) (rNegT hm) = rOne hm := by
  have hsq := one_minus_one_sq_mod hm
  apply Prod.ext <;> apply Fin.ext <;>
    simp only [rMul, rOneMinusT, rNegT, rOne, zZero, zOne, zMinusOne,
      Fin.val_add, Fin.val_mul,
      ← Nat.add_mod, ← Nat.mul_mod, Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.mod_mod, Nat.zero_mul, Nat.mul_zero, Nat.one_mul, Nat.mul_one,
      Nat.zero_add]
  · simpa using hsq
  · have hsum : (m - 1) + 0 + (m - 1) * (m - 1) = m + m * (m - 2) := by
      rw [one_minus_one_sq hm]
      omega
    rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_self]

theorem t_isUnit (m : Nat) (hm : 2 ≤ m) :
    R.IsUnit hm (rT hm) :=
  ⟨rTMinusOne hm, t_mul_tMinusOne m hm, by
    rw [rMul_comm]
    exact t_mul_tMinusOne m hm⟩

theorem oneMinusT_isUnit (m : Nat) (hm : 2 ≤ m) :
    R.IsUnit hm (rOneMinusT hm) :=
  ⟨rNegT hm, oneMinusT_mul_negT m hm, by
    rw [rMul_comm]
    exact oneMinusT_mul_negT m hm⟩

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

theorem ring_pairing_laws (m : Nat) (hm : 2 ≤ m) :
    R.IsUnit hm (rT hm) ∧
    R.IsUnit hm (rOneMinusT hm) ∧
    rMul (rT hm) (rOneMinusT hm) = rMinusOne hm ∧
    rMul (rOneMinusT hm) (rT hm) = rMinusOne hm :=
  ⟨t_isUnit m hm, oneMinusT_isUnit m hm,
    t_mul_oneMinusT m hm, oneMinusT_mul_t m hm⟩

def pairedWeight {m : Nat} (hm : 2 ≤ m) : Bool → R m
  | false => rMul (rOneMinusT hm) (rT hm)
  | true => rMul (rT hm) (rOneMinusT hm)

theorem pairedWeight_false (m : Nat) (hm : 2 ≤ m) :
    pairedWeight hm false = rMinusOne hm :=
  oneMinusT_mul_t m hm

theorem pairedWeight_true (m : Nat) (hm : 2 ≤ m) :
    pairedWeight hm true = rMinusOne hm :=
  t_mul_oneMinusT m hm

theorem pairedWeight_eq_minusOne (m : Nat) (hm : 2 ≤ m) (bit : Bool) :
    pairedWeight hm bit = rMinusOne hm := by
  cases bit with
  | false => exact pairedWeight_false m hm
  | true => exact pairedWeight_true m hm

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

theorem rMul_one (m : Nat) (hm : 2 ≤ m) (x : R m) :
    rMul x (rOne hm) = x := by
  cases x with
  | mk a b =>
      apply Prod.ext <;> apply Fin.ext <;>
        simp [rMul, rOne, zZero, zOne, Fin.val_add, Fin.val_mul,
          Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

def pairWeightProduct {m : Nat} (hm : 2 ≤ m) : List Bool → R m
  | [] => rOne hm
  | bit :: bits =>
      rMul (pairedWeight hm bit) (pairWeightProduct hm bits)

theorem pairWeightProduct_eq_sign (m : Nat) (hm : 2 ≤ m)
    (bits : List Bool) :
    pairWeightProduct hm bits =
      if bits.length % 2 = 0 then rOne hm else rMinusOne hm := by
  induction bits with
  | nil => simp [pairWeightProduct]
  | cons bit bits ih =>
      simp only [pairWeightProduct, pairedWeight_eq_minusOne]
      rw [ih]
      have hlen : (bit :: bits).length % 2 =
          (bits.length + 1) % 2 := rfl
      rw [hlen]
      cases hpar : bits.length % 2 with
      | zero =>
          have hodd : (bits.length + 1) % 2 = 1 := by omega
          simp [hpar, hodd, rMul_one m hm]
      | succ n =>
          have heven : (bits.length + 1) % 2 = 0 := by omega
          simp [hpar, heven, rMinusOne_mul_self m hm]

def rSum (m : Nat) (hm : 2 ≤ m) : List (R m) → R m
  | [] => rZero hm
  | x :: xs => rAdd x (rSum m hm xs)

def rRepeatAdd (m : Nat) (hm : 2 ≤ m) : Nat → R m → R m
  | 0, _ => rZero hm
  | n + 1, x => rAdd x (rRepeatAdd m hm n x)

theorem rSum_map_const {α : Type} (m : Nat) (hm : 2 ≤ m)
    (xs : List α) (c : R m) :
    rSum m hm (xs.map fun _ => c) =
      rRepeatAdd m hm xs.length c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [rSum, rRepeatAdd, ih]

theorem paired_solution_weight_sum (m : Nat) (hm : 2 ≤ m)
    (solutions : List (List Bool)) (N : Nat)
    (hlen : ∀ bits, bits ∈ solutions → bits.length = N) :
    rSum m hm (solutions.map (pairWeightProduct hm)) =
      rRepeatAdd m hm solutions.length
        (if N % 2 = 0 then rOne hm else rMinusOne hm) := by
  have hmap :
      solutions.map (pairWeightProduct hm) =
        solutions.map (fun _ =>
          if N % 2 = 0 then rOne hm else rMinusOne hm) := by
    apply List.map_congr_left
    intro bits hbits
    rw [pairWeightProduct_eq_sign, hlen bits hbits]
  rw [hmap]
  exact rSum_map_const m hm solutions
    (if N % 2 = 0 then rOne hm else rMinusOne hm)

def zMul {m : Nat} (x y : ZMod m) : ZMod m :=
  x * y

def ZMod.IsUnit {m : Nat} (hm : 2 ≤ m) (u : ZMod m) : Prop :=
  ∃ v : ZMod m, zMul u v = zOne hm ∧ zMul v u = zOne hm

theorem zMul_comm {m : Nat} (x y : ZMod m) :
    zMul x y = zMul y x := by
  apply Fin.ext
  simp only [zMul, Fin.val_mul, Nat.mul_comm]

def IsOddModulus (m : Nat) : Prop :=
  ∃ k, m = 2 * k + 1

theorem odd_of_not_even (n : Nat) (h : ¬ ∃ a, n = 2 * a) :
    ∃ a, n = 2 * a + 1 := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · exfalso
    apply h
    refine ⟨n / 2, ?_⟩
    have hd := Nat.div_add_mod n 2
    omega
  · refine ⟨n / 2, ?_⟩
    have hd := Nat.div_add_mod n 2
    omega

theorem even_mul_mod_even (a v k : Nat) :
    ((2 * a) * v) % (2 * k) = 2 * ((a * v) % k) := by
  have hleft : (2 * a) * v = (a * v) * 2 := by ac_rfl
  have hright : 2 * k = k * 2 := by ac_rfl
  rw [hleft, hright, Nat.mul_mod_mul_right, Nat.mul_comm]

theorem even_mul_mod_ne_one (a v k : Nat) :
    ((2 * a) * v) % (2 * k) ≠ 1 := by
  rw [even_mul_mod_even]
  intro h
  omega

theorem negOne_isUnit (m : Nat) (hm : 2 ≤ m) :
    ZMod.IsUnit hm (zMinusOne hm) := by
  have hsq : zMul (zMinusOne hm) (zMinusOne hm) = zOne hm := by
    apply Fin.ext
    simp only [zMul, zMinusOne, zOne, Fin.val_mul]
    exact one_minus_one_sq_mod hm
  exact ⟨zMinusOne hm, hsq, hsq⟩

theorem no_complementary_units_even (k : Nat) (hm : 2 ≤ 2 * k) :
    ¬ ∃ u : ZMod (2 * k),
      ZMod.IsUnit hm u ∧
      ZMod.IsUnit hm (zSub hm (zOne hm) u) := by
  rintro ⟨u, ⟨v, huv, _⟩, ⟨w, hzw, _⟩⟩
  have huv_val : (u.val * v.val) % (2 * k) = 1 := by
    have h := congrArg Fin.val huv
    simpa [zMul, zOne, Fin.val_mul] using h
  have hu_not_even : ¬ ∃ a, u.val = 2 * a := by
    rintro ⟨a, ha⟩
    rw [ha] at huv_val
    exact even_mul_mod_ne_one a v.val k huv_val
  obtain ⟨a, ha⟩ := odd_of_not_even u.val hu_not_even
  have ha_lt_k : a < k := by
    have hul := u.isLt
    omega
  let z : ZMod (2 * k) := zSub hm (zOne hm) u
  have hz_val : z.val = 2 * ((k - a) % k) := by
    dsimp [z, zSub, zOne]
    have hraw : 1 + 2 * k - u.val = 2 * (k - a) := by omega
    have hmod : (1 + 2 * k - u.val) % (2 * k) =
        2 * ((k - a) % k) := by
      rw [hraw, Nat.mul_comm 2 (k - a), Nat.mul_comm 2 k,
        Nat.mul_mod_mul_right, Nat.mul_comm]
    exact hmod
  have hzw_val : (z.val * w.val) % (2 * k) = 1 := by
    have h := congrArg Fin.val hzw
    simpa [z, zMul, zOne, Fin.val_mul] using h
  rw [hz_val] at hzw_val
  exact even_mul_mod_ne_one ((k - a) % k) w.val k hzw_val

theorem zmod_exists_complementary_units_iff_odd
    (m : Nat) (hm : 2 ≤ m) :
    (∃ u : ZMod m,
      ZMod.IsUnit hm u ∧ ZMod.IsUnit hm (zSub hm (zOne hm) u)) ↔
    IsOddModulus m := by
  constructor
  · rintro ⟨u, hu, hcomp⟩
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · exfalso
      have hd := Nat.div_add_mod m 2
      obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k := ⟨m / 2, by omega⟩
      exact no_complementary_units_even k (by omega) ⟨u, hu, hcomp⟩
    · refine ⟨m / 2, ?_⟩
      have hd := Nat.div_add_mod m 2
      omega
  · rintro ⟨k, rfl⟩
    have hk : 1 ≤ k := by omega
    have hm3 : 2 < 2 * k + 1 := by omega
    let u : ZMod (2 * k + 1) := zTwo hm3
    let v : ZMod (2 * k + 1) := ⟨k + 1, by omega⟩
    have huv : zMul u v = zOne (by omega) := by
      apply Fin.ext
      simp only [zMul, u, zTwo, v, zOne, Fin.val_mul]
      have hprod : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hm1 : 1 < 2 * k + 1 := by omega
      have hsum : (2 * k + 1) + 1 = 1 + (2 * k + 1) * 1 := by omega
      rw [hprod, hsum, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hm1]
    have hu_unit : ZMod.IsUnit (by omega : 2 ≤ 2 * k + 1) u :=
      ⟨v, huv, by
        rw [zMul_comm]
        exact huv⟩
    have hu_comp : zSub (by omega : 2 ≤ 2 * k + 1)
        (zOne (by omega)) u = zMinusOne (by omega) := by
      apply Fin.ext
      simp only [zSub, zOne, zMinusOne, u, zTwo]
      have hraw : 1 + (2 * k + 1) - 2 = 2 * k := by omega
      rw [hraw]
      have hsub : 2 * k = (2 * k + 1) - 1 := by omega
      rw [hsub]
      exact Nat.mod_eq_of_lt (by omega)
    have hcomp_unit : ZMod.IsUnit (by omega : 2 ≤ 2 * k + 1)
        (zSub (by omega) (zOne (by omega)) u) := by
      rw [hu_comp]
      exact negOne_isUnit (2 * k + 1) (by omega)
    exact ⟨u, hu_unit, hcomp_unit⟩

#print axioms t_isUnit
#print axioms oneMinusT_isUnit
#print axioms t_mul_oneMinusT
#print axioms oneMinusT_mul_t
#print axioms ring_pairing_laws
#print axioms pairedWeight_false
#print axioms pairedWeight_true
#print axioms pairedWeight_eq_minusOne
#print axioms pairWeightProduct_eq_sign
#print axioms paired_solution_weight_sum
#print axioms no_complementary_units_even
#print axioms zmod_exists_complementary_units_iff_odd

end PNP.PairedRingGeneral
