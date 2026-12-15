import Lean

namespace PNP.GF4Counterexample

inductive K where
  | zero | one | a | b
  deriving DecidableEq

def mul : K → K → K
  | .zero, _ | _, .zero => .zero
  | .one, x | x, .one => x
  | .a, .a => .b
  | .b, .b => .a
  | .a, .b | .b, .a => .one

def isNonzero : K → Bool
  | .zero => false
  | .one | .a | .b => true

def allNonzero : List K → Bool
  | [] => true
  | x :: xs => isNonzero x && allNonzero xs

def listAnd : List K → K
  | [] => .one
  | x :: xs => mul x (listAnd xs)

def allAssignments : Nat → List (List K)
  | 0 => [[]]
  | n + 1 =>
      (allAssignments n).flatMap fun xs =>
        [K.zero :: xs, K.one :: xs, K.a :: xs, K.b :: xs]

def countWhere {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countWhere p xs

theorem countWhere_append {α : Type} (p : α → Bool)
    (l₁ l₂ : List α) :
    countWhere p (l₁ ++ l₂) = countWhere p l₁ + countWhere p l₂ := by
  induction l₁ with
  | nil => simp [countWhere]
  | cons x xs ih =>
      simp [countWhere, ih, Nat.add_assoc]

theorem countWhere_flatMap {α β : Type} (p : β → Bool)
    (f : α → List β) (l : List α) :
    countWhere p (l.flatMap f) =
      (l.map (fun x => countWhere p (f x))).sum := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [countWhere_append, ih]

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = c * l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp [ih, Nat.mul_succ, Nat.add_comm]

theorem sum_map_indicator {α : Type} (p : α → Bool) (c : Nat)
    (l : List α) :
    (l.map (fun x => if p x then c else 0)).sum =
      c * countWhere p l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases h : p x <;>
        simp [countWhere, h, ih, Nat.mul_succ, Nat.mul_add, Nat.add_comm]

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
        exact hdisj (a := a) (b := b) (by simp) (by simp [hb])
          hab (x := x) hxa hxb

theorem nodup_allAssignments (n : Nat) :
    (allAssignments n).Nodup := by
  induction n with
  | zero => simp [allAssignments]
  | succ n ih =>
      simp only [allAssignments]
      refine nodup_flatMap ih ?_ ?_
      · intro xs hxs
        simp [List.nodup_cons]
      · intro ys zs hy hz hne
        intro x hx hx'
        simp [List.mem_cons] at hx hx'
        rcases hx with h | h | h | h <;>
          rcases hx' with h' | h' | h' | h'
        all_goals
          have hEq : ys = zs := by
            injection h.symm.trans h'
          exact hne hEq

theorem mem_allAssignments_of_length (n : Nat) :
    ∀ xs : List K, xs.length = n → xs ∈ allAssignments n := by
  induction n with
  | zero =>
      intro xs h
      cases xs with
      | nil => simp [allAssignments]
      | cons x xs => simp at h
  | succ n ih =>
      intro xs h
      cases xs with
      | nil => simp at h
      | cons x xs =>
          have htail : xs.length = n := by simpa using h
          have hmem := ih xs htail
          simp only [allAssignments]
          apply List.mem_flatMap.mpr
          refine ⟨xs, hmem, ?_⟩
          cases x <;> simp

theorem allAssignments_length (n : Nat) :
    (allAssignments n).length = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allAssignments, List.length_flatMap]
      have hmap :
          List.map
              (fun xs : List K =>
                [K.zero :: xs, K.one :: xs, K.a :: xs, K.b :: xs].length)
              (allAssignments n) =
            List.map (fun _ : List K => 4) (allAssignments n) := by
        apply List.map_congr_left
        intro xs hx
        rfl
      rw [hmap, sum_map_const, ih, Nat.pow_succ, Nat.mul_comm]

theorem allAssignments_nonzero_count (n : Nat) :
    countWhere allNonzero (allAssignments n) = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allAssignments, countWhere_flatMap]
      have hmap :
          List.map
              (fun xs : List K =>
                countWhere allNonzero
                  [K.zero :: xs, K.one :: xs, K.a :: xs, K.b :: xs])
              (allAssignments n) =
            List.map (fun xs : List K =>
              if allNonzero xs then 3 else 0) (allAssignments n) := by
        apply List.map_congr_left
        intro xs hx
        cases h : allNonzero xs <;> simp [countWhere, allNonzero, h, isNonzero]
      rw [hmap, sum_map_indicator, ih, Nat.pow_succ, Nat.mul_comm]

theorem listAnd_nonzero_of_allNonzero (xs : List K)
    (h : allNonzero xs = true) : listAnd xs ≠ .zero := by
  induction xs with
  | nil => simp [listAnd]
  | cons x xs ih =>
      have hx : isNonzero x = true := by
        simp only [allNonzero, Bool.and_eq_true] at h
        exact h.1
      have hxs : allNonzero xs = true := by
        simp only [allNonzero, Bool.and_eq_true] at h
        exact h.2
      have ih' := ih hxs
      cases x <;> cases hval : listAnd xs <;>
        simp_all [isNonzero, listAnd, mul]

def point17 : List K := List.replicate 17 K.one

theorem point17_is_nonzero : allNonzero point17 = true := by
  decide

theorem point17_and_nonzero : listAnd point17 ≠ .zero :=
  listAnd_nonzero_of_allNonzero point17 point17_is_nonzero

theorem point17_zero_function : listAnd (List.replicate 17 K.zero) = .zero := by
  simp [listAnd, mul]

theorem c17_exact : 3 ^ 17 = 129140163 := by decide
theorem q17_exact : 4 ^ 17 = 17179869184 := by decide

theorem gf4_17_vars_error_under_1pct :
    100 * countWhere allNonzero (allAssignments 17) <
      (allAssignments 17).length := by
  rw [allAssignments_nonzero_count, allAssignments_length]
  decide

theorem gf4_17_vars_accuracy_over_99pct :
    100 * ((allAssignments 17).length -
        countWhere allNonzero (allAssignments 17)) >
      99 * (allAssignments 17).length := by
  have herr : 100 * countWhere allNonzero (allAssignments 17) <
      (allAssignments 17).length := gf4_17_vars_error_under_1pct
  have hlen : countWhere allNonzero (allAssignments 17) ≤
      (allAssignments 17).length := by omega
  omega

theorem earlier_pow_bound {a b bound n : Nat}
    (hba : b ≤ a) (hb : 0 < b) (hn : n ≤ bound)
    (hbound : a ^ bound ≤ 100 * b ^ bound) :
    a ^ n ≤ 100 * b ^ n := by
  let extra := bound - n
  have hsum : bound = n + extra := by omega
  have hpow := hbound
  rw [hsum, Nat.pow_add, Nat.pow_add] at hpow
  have hmono : b ^ extra ≤ a ^ extra := Nat.pow_le_pow_left hba extra
  have hleft : a ^ n * b ^ extra ≤ a ^ n * a ^ extra :=
    Nat.mul_le_mul_left _ hmono
  have hright : a ^ n * a ^ extra ≤ 100 * b ^ n * b ^ extra := by
    have : a ^ n * a ^ extra ≤ 100 * (b ^ n * b ^ extra) := hpow
    calc
      a ^ n * a ^ extra ≤ 100 * (b ^ n * b ^ extra) := this
      _ = 100 * b ^ n * b ^ extra := by ac_rfl
  have hcancel :
      a ^ n * b ^ extra ≤ (100 * b ^ n) * b ^ extra :=
    Nat.le_trans hleft hright
  exact Nat.le_of_mul_le_mul_right hcancel (Nat.pow_pos hb)

theorem q2_first_99pct_threshold_is_7 :
    (∀ n, n < 7 → 2 ^ n ≤ 100 * 1 ^ n) ∧
    100 * 1 ^ 7 < 2 ^ 7 := by
  constructor
  · intro n hn
    exact earlier_pow_bound (a := 2) (b := 1) (bound := 6) (n := n)
      (by decide) (by decide) (by omega) (by decide)
  · decide

theorem q3_first_99pct_threshold_is_12 :
    (∀ n, n < 12 → 3 ^ n ≤ 100 * 2 ^ n) ∧
    100 * 2 ^ 12 < 3 ^ 12 := by
  constructor
  · intro n hn
    exact earlier_pow_bound (a := 3) (b := 2) (bound := 11) (n := n)
      (by decide) (by decide) (by omega) (by decide)
  · decide

theorem q4_first_99pct_threshold_is_17 :
    (∀ n, n < 17 → 4 ^ n ≤ 100 * 3 ^ n) ∧
    100 * 3 ^ 17 < 4 ^ 17 := by
  constructor
  · intro n hn
    exact earlier_pow_bound (a := 4) (b := 3) (bound := 16) (n := n)
      (by decide) (by decide) (by omega) (by decide)
  · decide

theorem q5_first_99pct_threshold_is_21 :
    (∀ n, n < 21 → 5 ^ n ≤ 100 * 4 ^ n) ∧
    100 * 4 ^ 21 < 5 ^ 21 := by
  constructor
  · intro n hn
    exact earlier_pow_bound (a := 5) (b := 4) (bound := 20) (n := n)
      (by decide) (by decide) (by omega) (by decide)
  · decide

def zeroBlackBox (_ : List K) : K := .zero

def andBlackBox (xs : List K) : K := listAnd xs

theorem gf4_blackbox_indistinguishability :
    let total := (allAssignments 17).length
    let zeroCorrect := total
    let andCorrect := total - countWhere allNonzero (allAssignments 17)
    zeroCorrect = total ∧
      100 * andCorrect > 99 * total ∧
      andBlackBox point17 ≠ zeroBlackBox point17 := by
  dsimp only
  refine ⟨rfl, gf4_17_vars_accuracy_over_99pct, ?_⟩
  intro h
  have hnz := point17_and_nonzero
  exact hnz (by simpa [andBlackBox, zeroBlackBox] using h)

#print axioms allAssignments_nonzero_count
#print axioms nodup_allAssignments
#print axioms gf4_17_vars_accuracy_over_99pct
#print axioms q4_first_99pct_threshold_is_17
#print axioms q2_first_99pct_threshold_is_7
#print axioms q3_first_99pct_threshold_is_12
#print axioms q5_first_99pct_threshold_is_21
#print axioms point17_and_nonzero
#print axioms gf4_blackbox_indistinguishability

end PNP.GF4Counterexample
