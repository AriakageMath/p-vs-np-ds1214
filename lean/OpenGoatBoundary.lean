import Lean

/-!
# NF-8: OpenGoat representation-threshold arithmetic boundary

This file is deliberately independent of Mathlib and formalizes only the
elementary arithmetic behind NF-8.  It does not formalize Boolean circuits,
the one-hot encoding of graph rows and columns, or the conversion constructed
in OpenGoat's Lean development.  In particular, no conversion theorem is
introduced as an unproved global declaration here.

The externally supplied conversion upper bound used at the boundary is the
one recorded in the OpenGoat Lean entries `L-meta-11096` and `L-meta-12318`:

    repSize <= 2s + 4n + 2k * 2^(ceil((k + 1) / 2)),

where `n = 2^k` and `s` is the size of a general Boolean circuit computing
the bipartite adjacency function.  For natural numbers,

    ceil((k + 1) / 2) = (k + 2) / 2 = k / 2 + 1,

which is the function `ceilHalf` defined below.  The Lean theorems in this
file prove that if `s <= C * k^c`, then for every fixed `d >= 1` the displayed
upper bound is eventually strictly below `4n + n / d`.  Thus an eventual
requirement `repSize > 4n + n / d` is incompatible with this upper bound.

Theorems:
* `eventual_openGoat_bound`: the arithmetic upper bound eventually lies
  strictly below the route threshold.
* `representation_eventually_below_barrier`: the same conclusion for an
  abstract `repSize` satisfying the external circuit/conversion inequalities.
* `excludes_eventual_openGoat_route`: the arithmetic exclusion of the route's
  required eventual lower bound.
-/

namespace PNP.OpenGoatBoundary

/-- `ceil((k + 1) / 2)` in natural-number arithmetic. -/
def ceilHalf (k : Nat) : Nat := (k + 2) / 2

/-- The external OpenGoat conversion upper bound on representation size. -/
def openGoatUpperBound (s n k : Nat) : Nat :=
  2 * s + 4 * n + 2 * k * 2 ^ ceilHalf k

/-- The OpenGoat route's threshold `4n + n / d` (with natural division). -/
def openGoatBarrier (n d : Nat) : Nat :=
  4 * n + n / d

theorem ceilHalf_eq_div_add_one (k : Nat) :
    ceilHalf k = k / 2 + 1 := by
  unfold ceilHalf
  omega

theorem ceilHalf_two_mul (m : Nat) :
    ceilHalf (2 * m) = m + 1 := by
  rw [ceilHalf_eq_div_add_one]
  omega

theorem ceilHalf_two_mul_add_one (m : Nat) :
    ceilHalf (2 * m + 1) = m + 1 := by
  rw [ceilHalf_eq_div_add_one]
  omega

theorem self_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n := by
  intro n
  induction n with
  | zero => decide
  | succ n ih =>
      cases n with
      | zero => decide
      | succ n =>
          have hlin : n + 1 + 1 ≤ 2 * (n + 1) := by omega
          calc
            n + 1 + 1 ≤ 2 * (n + 1) := hlin
            _ ≤ 2 * 2 ^ (n + 1) := Nat.mul_le_mul_left 2 ih
            _ = 2 ^ (n + 2) := by
              rw [Nat.pow_succ 2 (n + 1), Nat.mul_comm]

theorem mul_four_self_le_two_pow (n : Nat) :
    4 * n ≤ 2 ^ (n + 2) := by
  calc
    4 * n ≤ 4 * 2 ^ n := Nat.mul_le_mul_left 4 (self_le_two_pow n)
    _ = 2 ^ (n + 2) := by
      rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]

theorem one_le_pow {a n : Nat} (ha : 1 ≤ a) : 1 ≤ a ^ n := by
  have hpos : 0 < a ^ n := Nat.pow_pos (by omega)
  omega

/-- On blocks of length `4e`, raising to the `e`-th power costs at most
three binary digits per block element. -/
theorem pow_le_block (e start blocks : Nat) (_he : 1 ≤ e) (hstart : e ≤ start) :
    (start + blocks * (4 * e)) ^ e ≤
      2 ^ (3 * e * blocks) * start ^ e := by
  induction blocks with
  | zero => simp
  | succ blocks ih =>
      let current := start + blocks * (4 * e)
      have hcurrent : e ≤ current := by
        dsimp [current]
        omega
      have hstep : current + 4 * e ≤ 5 * current := by omega
      have htoFive : (current + 4 * e) ^ e ≤ (5 * current) ^ e :=
        Nat.pow_le_pow_left hstep e
      have hfiveToEight : (5 * current) ^ e ≤ (8 * current) ^ e :=
        Nat.pow_le_pow_left (by omega) e
      have height : (8 * current) ^ e = 2 ^ (3 * e) * current ^ e := by
        rw [Nat.mul_pow]
        congr 1
        rw [show (8 : Nat) = 2 ^ 3 by decide, Nat.pow_mul]
      have hnext :
          (current + 4 * e) ^ e ≤ 2 ^ (3 * e) * current ^ e :=
        Nat.le_trans htoFive
          (Nat.le_trans hfiveToEight (Nat.le_of_eq height))
      have hindex :
          start + (blocks + 1) * (4 * e) = current + 4 * e := by
        dsimp [current]
        rw [Nat.add_mul, Nat.one_mul]
        ac_rfl
      rw [hindex]
      calc
        (current + 4 * e) ^ e
            ≤ 2 ^ (3 * e) * current ^ e := hnext
        _ ≤ 2 ^ (3 * e) * (2 ^ (3 * e * blocks) * start ^ e) :=
          Nat.mul_le_mul_left _ ih
        _ = 2 ^ (3 * e) * 2 ^ (3 * e * blocks) * start ^ e := by ac_rfl
        _ = 2 ^ (3 * e + 3 * e * blocks) * start ^ e := by
          rw [← Nat.pow_add]
        _ = 2 ^ (3 * e * (blocks + 1)) * start ^ e := by
          congr 1
          rw [Nat.mul_add, Nat.mul_one]
          ac_rfl

/-- For fixed `C`, `c`, and `M`, `C * k^c * 2^M` is eventually at most `2^k`. -/
theorem poly_mul_pow_le (C c M : Nat) :
    ∃ K, ∀ k ≥ K, C * k ^ c * 2 ^ M ≤ 2 ^ k := by
  rcases Nat.eq_zero_or_pos c with hc | hcpos
  · subst c
    refine ⟨C + M, ?_⟩
    intro k hk
    have hC := self_le_two_pow C
    calc
      C * k ^ 0 * 2 ^ M = C * 2 ^ M := by simp
      _ ≤ 2 ^ C * 2 ^ M := Nat.mul_le_mul_right _ hC
      _ = 2 ^ (C + M) := (Nat.pow_add 2 C M).symm
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  · let constant := C + c * c + M
    let K := 9 * c + 4 * constant
    refine ⟨K, ?_⟩
    intro k hk
    let blocks := (k - c) / (4 * c)
    have hck : c ≤ k := by
      dsimp [K, constant] at hk
      omega
    have hdiv : 4 * c * blocks ≤ k - c := by
      dsimp [blocks]
      exact Nat.mul_div_le (k - c) (4 * c)
    have hkleBlock : k ≤ c + (blocks + 1) * (4 * c) := by
      have hdecomp := Nat.div_add_mod (k - c) (4 * c)
      have hmod := Nat.mod_lt (k - c) (by omega : 0 < 4 * c)
      have hblocks : blocks = (k - c) / (4 * c) := rfl
      have hstep : (blocks + 1) * (4 * c) = 4 * c * blocks + 4 * c := by
        rw [Nat.add_mul, Nat.one_mul]
        ac_rfl
      have hrep : 4 * c * blocks + (k - c) % (4 * c) = k - c := by
        simpa [hblocks] using hdecomp
      omega
    let blockPower := 2 ^ (3 * c * (blocks + 1))
    have hkPow : k ^ c ≤ blockPower * c ^ c := by
      have hmono : k ^ c ≤ (c + (blocks + 1) * (4 * c)) ^ c :=
        Nat.pow_le_pow_left hkleBlock c
      have hblock :=
        pow_le_block c c (blocks + 1) hcpos (Nat.le_refl c)
      exact Nat.le_trans hmono hblock
    have hcPow : c ^ c ≤ 2 ^ (c * c) := by
      calc
        c ^ c ≤ (2 ^ c) ^ c := Nat.pow_le_pow_left (self_le_two_pow c) c
        _ = 2 ^ (c * c) := (Nat.pow_mul 2 c c).symm
    have hconst : C * c ^ c ≤ 2 ^ (C + c * c) := by
      calc
        C * c ^ c ≤ 2 ^ C * c ^ c := Nat.mul_le_mul_right _ (self_le_two_pow C)
        _ ≤ 2 ^ C * 2 ^ (c * c) := Nat.mul_le_mul_left _ hcPow
        _ = 2 ^ (C + c * c) := (Nat.pow_add 2 C (c * c)).symm
    let blockIndex := c * (blocks + 1)
    have hblockPower : blockPower = 2 ^ (3 * blockIndex) := by
      dsimp [blockPower, blockIndex]
      congr 1
      ac_rfl
    have hblockBoundary : 4 * c * blocks + c ≤ k := by omega
    have hfourBlock : 4 * blockIndex ≤ k + 3 * c := by
      dsimp [blockIndex]
      have hEq : 4 * (c * (blocks + 1)) = 4 * c * blocks + 4 * c := by
        rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
        ac_rfl
      omega
    have hexponent : 3 * blockIndex + (C + c * c + M) ≤ k := by
      have hmul :
          4 * (3 * blockIndex + (C + c * c + M)) ≤ 4 * k := by
        have hk' : 9 * c + 4 * constant ≤ k := by
          simpa [K] using hk
        dsimp [constant] at hk'
        calc
          4 * (3 * blockIndex + (C + c * c + M))
              = 3 * (4 * blockIndex) + 4 * (C + c * c + M) := by
            rw [Nat.mul_add]
            ac_rfl
          _ ≤ 3 * (k + 3 * c) + 4 * (C + c * c + M) := by
            exact Nat.add_le_add_right (Nat.mul_le_mul_left 3 hfourBlock) _
          _ = 3 * k + (9 * c + 4 * (C + c * c + M)) := by
            rw [Nat.mul_add]
            have h9 : 3 * (3 * c) = 9 * c := by omega
            rw [h9]
            ac_rfl
          _ ≤ 3 * k + k := by exact Nat.add_le_add_left hk' _
          _ = 4 * k := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by decide)
    calc
      C * k ^ c * 2 ^ M
          ≤ C * (blockPower * c ^ c) * 2 ^ M :=
        Nat.mul_le_mul_right (2 ^ M) (Nat.mul_le_mul_left C hkPow)
      _ = (C * c ^ c) * (blockPower * 2 ^ M) := by ac_rfl
      _ ≤ 2 ^ (C + c * c) * (blockPower * 2 ^ M) :=
        Nat.mul_le_mul_right _ hconst
      _ = 2 ^ (C + c * c) * (2 ^ (3 * blockIndex) * 2 ^ M) := by
        rw [hblockPower]
      _ = 2 ^ (C + c * c) * 2 ^ (3 * blockIndex + M) := by
        rw [Nat.pow_add 2 (3 * blockIndex) M]
      _ = 2 ^ (C + c * c + (3 * blockIndex + M)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (3 * blockIndex + (C + c * c + M)) := by
        congr 1
        ac_rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hexponent

theorem linear_le_two_pow (q : Nat) :
    8 * q + 24 ≤ 2 ^ (q + 6) := by
  induction q with
  | zero => decide
  | succ q ih =>
      have hpower : 8 ≤ 2 ^ (q + 6) := by
        calc
          8 = 2 ^ 3 := by decide
          _ ≤ 2 ^ (q + 6) := Nat.pow_le_pow_right (by decide) (by omega)
      calc
        8 * (q + 1) + 24 = (8 * q + 24) + 8 := by omega
        _ ≤ 2 ^ (q + 6) + 2 ^ (q + 6) :=
          Nat.add_le_add ih hpower
        _ = 2 * 2 ^ (q + 6) := (Nat.two_mul _).symm
        _ = 2 ^ (q + 6 + 1) := by
          rw [Nat.pow_succ 2 (q + 6), Nat.mul_comm]
        _ = 2 ^ (q + 1 + 6) := by rfl

theorem four_mul_le_two_pow {m q : Nat} (h : 2 * q + 6 ≤ m) :
    4 * m * 2 ^ q ≤ 2 ^ m := by
  have hlinear := linear_le_two_pow q
  let start := 2 * q + 6
  have hbase : 4 * start * 2 ^ q ≤ 2 ^ start := by
    calc
      4 * start * 2 ^ q = (8 * q + 24) * 2 ^ q := by
        dsimp [start]
        have : 4 * (2 * q + 6) = 8 * q + 24 := by omega
        rw [this]
      _ ≤ 2 ^ (q + 6) * 2 ^ q := Nat.mul_le_mul_right _ hlinear
      _ = 2 ^ (2 * q + 6) := by
        rw [← Nat.pow_add]
        congr 1
        omega
      _ = 2 ^ start := by dsimp [start]
  obtain ⟨extra, hextra⟩ := Nat.exists_eq_add_of_le h
  have haux : ∀ r : Nat,
      4 * (start + r) * 2 ^ q ≤ 2 ^ (start + r) := by
    intro r
    induction r with
    | zero => simpa using hbase
    | succ r ih =>
        have htail : 4 * 2 ^ q ≤ 2 ^ (start + r) := by
          calc
            4 * 2 ^ q = 2 ^ 2 * 2 ^ q := by
              rw [show (4 : Nat) = 2 ^ 2 by decide]
            _ = 2 ^ (q + 2) := by
              rw [← Nat.pow_add]
              congr 1
              omega
            _ ≤ 2 ^ (start + r) := by
              apply Nat.pow_le_pow_right (by decide)
              dsimp [start]
              omega
        have hnext :
            4 * (start + r + 1) * 2 ^ q ≤
              2 ^ (start + r) + 2 ^ (start + r) := by
          calc
            4 * (start + r + 1) * 2 ^ q
                = 4 * (start + r) * 2 ^ q + 4 * 2 ^ q := by
              rw [Nat.mul_succ, Nat.add_mul]
            _ ≤ 2 ^ (start + r) + 2 ^ (start + r) :=
              Nat.add_le_add ih htail
        calc
          4 * (start + (r + 1)) * 2 ^ q
              = 4 * (start + r + 1) * 2 ^ q := by
            have harg : start + (r + 1) = start + r + 1 :=
              Nat.add_assoc start r 1
            rw [harg]
          _ ≤ 2 ^ (start + r) + 2 ^ (start + r) := hnext
          _ = 2 * 2 ^ (start + r) := (Nat.two_mul _).symm
          _ = 2 ^ (start + r + 1) := by
            rw [Nat.pow_succ 2 (start + r), Nat.mul_comm]
          _ = 2 ^ (start + (r + 1)) := by
            rw [Nat.add_assoc]
  simpa [hextra] using haux extra

/-- The OpenGoat correction term with an extra factor `2^M` is eventually
at most `2^k`. -/
theorem diagonal_mul_pow_le (M : Nat) :
    ∃ K, ∀ k ≥ K,
      2 * k * 2 ^ ceilHalf k * 2 ^ M ≤ 2 ^ k := by
  refine ⟨4 * M + 18, ?_⟩
  intro k hk
  let m := k / 2
  let q := M + 2
  have hqindex : 2 * q + 6 ≤ m + 1 := by
    dsimp [q, m]
    omega
  have hblock := four_mul_le_two_pow hqindex
  have hkBlock : 2 * k ≤ 4 * (m + 1) := by
    dsimp [m]
    omega
  have hceil : ceilHalf k = m + 1 := by
    rw [ceilHalf_eq_div_add_one]
  have hmono :
      2 * k * 2 ^ ceilHalf k * 2 ^ M ≤
        4 * (m + 1) * 2 ^ (m + 1) * 2 ^ M := by
    have h1 : 2 * k * 2 ^ ceilHalf k ≤
        4 * (m + 1) * 2 ^ (m + 1) := by
      rw [hceil]
      exact Nat.mul_le_mul_right _ hkBlock
    exact Nat.mul_le_mul_right _ h1
  have hmOne : 1 ≤ m := by dsimp [m]; omega
  have hpowEq :
      4 * (m + 1) * 2 ^ (m + 1) * 2 ^ M =
        (4 * (m + 1) * 2 ^ q) * 2 ^ (m - 1) := by
    have hexponent : m + 1 + M = q + (m - 1) := by
      dsimp [q]
      omega
    calc
      4 * (m + 1) * 2 ^ (m + 1) * 2 ^ M
          = 4 * (m + 1) * (2 ^ (m + 1) * 2 ^ M) := by ac_rfl
      _ = 4 * (m + 1) * 2 ^ (m + 1 + M) := by
        rw [Nat.pow_add 2 (m + 1) M]
      _ = 4 * (m + 1) * 2 ^ (q + (m - 1)) := by
        rw [hexponent]
      _ = 4 * (m + 1) * (2 ^ q * 2 ^ (m - 1)) := by
        rw [Nat.pow_add 2 q (m - 1)]
      _ = (4 * (m + 1) * 2 ^ q) * 2 ^ (m - 1) := by ac_rfl
  calc
    2 * k * 2 ^ ceilHalf k * 2 ^ M
        ≤ 4 * (m + 1) * 2 ^ (m + 1) * 2 ^ M := hmono
    _ = (4 * (m + 1) * 2 ^ q) * 2 ^ (m - 1) := hpowEq
    _ ≤ 2 ^ (m + 1) * 2 ^ (m - 1) :=
      Nat.mul_le_mul_right _ hblock
    _ = 2 ^ (2 * m) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    _ ≤ 2 ^ k := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [m]
      omega

/-- The arithmetic cancellation core: for fixed circuit exponent and
coefficient, `s <= C * k^c` reduces the threshold question to
`d * (A + 1) <= 2^k`. -/
theorem core_arithmetic_bound (C c d : Nat) (_hd : 1 ≤ d) :
    ∃ K, ∀ k ≥ K,
      d * (2 * C * k ^ c + 2 * k * 2 ^ ceilHalf k + 1) < 2 ^ k := by
  obtain ⟨Kp, hKp⟩ := poly_mul_pow_le (2 * C + 1) c (d + 2)
  obtain ⟨Kd, hKd⟩ := diagonal_mul_pow_le (d + 2)
  refine ⟨max (max Kp Kd) 1, ?_⟩
  intro k hk
  have hkmax : max Kp Kd ≤ k :=
    Nat.le_trans (Nat.le_max_left (max Kp Kd) 1) hk
  have hkp : Kp ≤ k :=
    Nat.le_trans (Nat.le_max_left Kp Kd) hkmax
  have hkd : Kd ≤ k :=
    Nat.le_trans (Nat.le_max_right Kp Kd) hkmax
  have hkone : 1 ≤ k :=
    Nat.le_trans (Nat.le_max_right (max Kp Kd) 1) hk
  let polyTerm := (2 * C + 1) * k ^ c
  let diagTerm := 2 * k * 2 ^ ceilHalf k
  have hpoly := hKp k hkp
  have hdiag := hKd k hkd
  have hdPow : 4 * d ≤ 2 ^ (d + 2) := mul_four_self_le_two_pow d
  have h4dPoly : 4 * (d * polyTerm) ≤ 2 ^ k := by
    calc
      4 * (d * polyTerm) = polyTerm * (4 * d) := by ac_rfl
      _ ≤ polyTerm * 2 ^ (d + 2) := Nat.mul_le_mul_left _ hdPow
      _ ≤ 2 ^ k := by simpa [polyTerm] using hpoly
  have h4dDiag : 4 * (d * diagTerm) ≤ 2 ^ k := by
    calc
      4 * (d * diagTerm) = diagTerm * (4 * d) := by ac_rfl
      _ ≤ diagTerm * 2 ^ (d + 2) := Nat.mul_le_mul_left _ hdPow
      _ ≤ 2 ^ k := by simpa [diagTerm] using hdiag
  have h4sum :
      4 * (d * (polyTerm + diagTerm)) ≤ 2 ^ (k + 1) := by
    calc
      4 * (d * (polyTerm + diagTerm))
          = 4 * (d * polyTerm) + 4 * (d * diagTerm) := by
        rw [Nat.mul_add, Nat.mul_add]
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add h4dPoly h4dDiag
      _ = 2 * 2 ^ k := (Nat.two_mul _).symm
      _ = 2 ^ (k + 1) := by
        rw [Nat.pow_succ 2 k, Nat.mul_comm]
  have hpowpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  have hltPow : 2 ^ (k + 1) < 4 * 2 ^ k := by
    rw [Nat.pow_succ 2 k, Nat.mul_comm]
    omega
  have h4lt : 4 * (d * (polyTerm + diagTerm)) < 4 * 2 ^ k :=
    Nat.lt_of_le_of_lt h4sum hltPow
  have hsum : d * (polyTerm + diagTerm) < 2 ^ k := by omega
  have hkPowPos : 0 < k ^ c := Nat.pow_pos (by omega)
  have hcompare :
      2 * C * k ^ c + diagTerm + 1 ≤ polyTerm + diagTerm := by
    dsimp [polyTerm]
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hle :
      d * (2 * C * k ^ c + diagTerm + 1) ≤
        d * (polyTerm + diagTerm) :=
    Nat.mul_le_mul_left d hcompare
  exact Nat.lt_of_le_of_lt hle hsum

/-- The external OpenGoat upper bound with polynomial circuit-size budget
`C * k^c` is eventually strictly below `4n + n / d`, for `n = 2^k`. -/
theorem eventual_openGoat_bound (C c d : Nat) (hd : 1 ≤ d) :
    ∃ K, ∀ k ≥ K,
      openGoatUpperBound (C * k ^ c) (2 ^ k) k <
        openGoatBarrier (2 ^ k) d := by
  obtain ⟨K, hK⟩ := core_arithmetic_bound C c d hd
  refine ⟨K, ?_⟩
  intro k hk
  have hcore := hK k hk
  let coreTerm := 2 * (C * k ^ c) + 2 * k * 2 ^ ceilHalf k
  have hcore' : d * (coreTerm + 1) < 2 ^ k := by
    simpa [coreTerm, Nat.mul_assoc] using hcore
  have hdivCore : coreTerm < 2 ^ k / d := by
    have hstep : coreTerm + 1 ≤ 2 ^ k / d := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d)).2
      rw [Nat.mul_comm]
      exact Nat.le_of_lt hcore'
    exact Nat.lt_of_succ_le hstep
  unfold openGoatUpperBound openGoatBarrier
  have hleft :
      2 * (C * k ^ c) + 4 * 2 ^ k + 2 * k * 2 ^ ceilHalf k =
        coreTerm + 4 * 2 ^ k := by
    dsimp [coreTerm]
    ac_rfl
  rw [hleft]
  rw [Nat.add_comm coreTerm (4 * 2 ^ k)]
  exact Nat.add_lt_add_left hdivCore (4 * 2 ^ k)

/-- Lift the arithmetic theorem to an abstract representation size satisfying
the circuit-size budget and the external conversion upper bound. -/
theorem representation_eventually_below_barrier
    (circuitSize repSize : Nat → Nat)
    (C c d : Nat) (hd : 1 ≤ d)
    (hCircuit : ∀ k, circuitSize k ≤ C * k ^ c)
    (hConvert : ∀ k,
      repSize (2 ^ k) ≤
        openGoatUpperBound (circuitSize k) (2 ^ k) k) :
    ∃ K, ∀ k ≥ K,
      repSize (2 ^ k) < openGoatBarrier (2 ^ k) d := by
  obtain ⟨K, hK⟩ := eventual_openGoat_bound C c d hd
  refine ⟨K, ?_⟩
  intro k hk
  have hUpper :
      openGoatUpperBound (circuitSize k) (2 ^ k) k ≤
        openGoatUpperBound (C * k ^ c) (2 ^ k) k := by
    unfold openGoatUpperBound
    have hmono := Nat.mul_le_mul_left 2 (hCircuit k)
    omega
  exact Nat.lt_of_le_of_lt (hConvert k)
    (Nat.lt_of_le_of_lt hUpper (hK k hk))

/-- No representation family satisfying the circuit/conversion hypotheses can
eventually satisfy the strict OpenGoat route threshold
`repSize > 4n + n / d`. -/
theorem excludes_eventual_openGoat_route
    (circuitSize repSize : Nat → Nat)
    (C c d : Nat) (hd : 1 ≤ d)
    (hCircuit : ∀ k, circuitSize k ≤ C * k ^ c)
    (hConvert : ∀ k,
      repSize (2 ^ k) ≤
        openGoatUpperBound (circuitSize k) (2 ^ k) k) :
    ¬ ∃ K, ∀ k ≥ K,
      openGoatBarrier (2 ^ k) d < repSize (2 ^ k) := by
  intro hRoute
  obtain ⟨Kbelow, hBelow⟩ :=
    representation_eventually_below_barrier
      circuitSize repSize C c d hd hCircuit hConvert
  obtain ⟨Kroute, hRoute'⟩ := hRoute
  let k := max Kbelow Kroute
  have h1 := hBelow k (Nat.le_max_left _ _)
  have h2 := hRoute' k (Nat.le_max_right _ _)
  exact Nat.lt_irrefl _ (Nat.lt_trans h1 h2)

/-! The special case `s <= k^c` is `C = 1`. -/
theorem polynomial_circuit_eventually_below_barrier (c d : Nat) (hd : 1 ≤ d) :
    ∃ K, ∀ k ≥ K,
      openGoatUpperBound (k ^ c) (2 ^ k) k <
        openGoatBarrier (2 ^ k) d := by
  simpa using eventual_openGoat_bound 1 c d hd

#print axioms ceilHalf_eq_div_add_one
#print axioms core_arithmetic_bound
#print axioms eventual_openGoat_bound
#print axioms representation_eventually_below_barrier
#print axioms excludes_eventual_openGoat_route
#print axioms polynomial_circuit_eventually_below_barrier

end PNP.OpenGoatBoundary
