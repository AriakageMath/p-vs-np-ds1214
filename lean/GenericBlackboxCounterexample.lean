import Lean

namespace PNP.GenericBlackboxCounterexample

/-! ## Generic counting helpers -/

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

theorem countWhere_map {α β : Type} (p : β → Bool)
    (f : α → β) (l : List α) :
    countWhere p (l.map f) = countWhere (fun x => p (f x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp [countWhere, ih]

theorem countWhere_eq_length_of_all_true {α : Type} (p : α → Bool)
    (l : List α) (h : ∀ x, x ∈ l → p x = true) :
    countWhere p l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : p x = true := h x (by simp)
      have hxs : ∀ y, y ∈ xs → p y = true := by
        intro y hy
        exact h y (by simp [hy])
      simp [countWhere, hx, ih hxs, Nat.add_comm]

theorem countWhere_eq_zero_of_all_false {α : Type} (p : α → Bool)
    (l : List α) (h : ∀ x, x ∈ l → p x = false) :
    countWhere p l = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx : p x = false := h x (by simp)
      have hxs : ∀ y, y ∈ xs → p y = false := by
        intro y hy
        exact h y (by simp [hy])
      simp [countWhere, hx, ih hxs]

theorem countWhere_le_length {α : Type} (p : α → Bool) (l : List α) :
    countWhere p l ≤ l.length := by
  induction l with
  | nil => simp [countWhere]
  | cons x xs ih =>
      cases hx : p x <;> simp [countWhere, hx] <;> omega

theorem countWhere_add_complement {α : Type} (p : α → Bool) (l : List α) :
    countWhere p l + countWhere (fun x => !p x) l = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      cases hx : p x <;> simp [countWhere, hx, ih] <;> omega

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

/-! ## Enumerating all `Fin q` strings of length `n` -/

theorem mem_finRange (q : Nat) (x : Fin q) : x ∈ List.finRange q := by
  rw [List.finRange, List.mem_ofFn]
  exact ⟨x, rfl⟩

theorem nodup_finRange (q : Nat) : (List.finRange q).Nodup := by
  induction q with
  | zero => simp [List.finRange_zero]
  | succ q ih =>
      rw [List.finRange_succ_last]
      refine nodup_append ?_ (by simp) ?_
      · rw [List.Nodup, List.pairwise_map]
        exact ih.imp (fun {a b} hne heq => hne (Fin.castSucc_inj.mp heq))
      · intro x hx
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        intro hmem
        simp only [List.mem_singleton] at hmem
        have hval := congrArg Fin.val hmem
        simp at hval
        exact (Nat.ne_of_lt a.isLt) hval

def allValues (q : Nat) : List (Fin q) := List.finRange q

theorem allValues_nodup (q : Nat) : (allValues q).Nodup :=
  nodup_finRange q

theorem mem_allValues (q : Nat) (x : Fin q) : x ∈ allValues q :=
  mem_finRange q x

theorem allValues_length (q : Nat) : (allValues q).length = q := by
  simp [allValues]

def allAssignments (q : Nat) : Nat → List (List (Fin q))
  | 0 => [[]]
  | n + 1 =>
      (allAssignments q n).flatMap fun xs =>
        (allValues q).map fun x => x :: xs

theorem nodup_allAssignments (q n : Nat) :
    (allAssignments q n).Nodup := by
  induction n with
  | zero => simp [allAssignments]
  | succ n ih =>
      simp only [allAssignments]
      refine nodup_flatMap ih ?_ ?_
      · intro xs hxs
        rw [List.Nodup, List.pairwise_map]
        exact (allValues_nodup q).imp
          (fun {a b} hne heq => by
            cases heq
            exact hne rfl)
      · intro ys zs hy hz hne x hx hx'
        rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hx' with ⟨b, hb, h⟩
        have hEq : ys = zs := by
          cases h
          rfl
        exact hne hEq

theorem mem_allAssignments_of_length (q n : Nat) :
    ∀ xs : List (Fin q), xs.length = n → xs ∈ allAssignments q n := by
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
          exact List.mem_map.mpr ⟨x, mem_allValues q x, rfl⟩

theorem allAssignments_length (q n : Nat) :
    (allAssignments q n).length = q ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allAssignments, List.length_flatMap]
      have hmap :
          List.map
              (fun xs : List (Fin q) =>
                ((allValues q).map fun x => x :: xs).length)
              (allAssignments q n) =
            List.map (fun _ : List (Fin q) => q) (allAssignments q n) := by
        apply List.map_congr_left
        intro xs hx
        simp [allValues_length]
      rw [hmap, sum_map_const, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## Zero-support count -/

def isNonzero {q : Nat} (x : Fin q) : Bool := x.val != 0

def allNonzero {q : Nat} : List (Fin q) → Bool
  | [] => true
  | x :: xs => isNonzero x && allNonzero xs

theorem countWhere_nonzero_finRange (q : Nat) :
    countWhere isNonzero (List.finRange q) = q - 1 := by
  cases q with
  | zero => simp [List.finRange_zero, countWhere]
  | succ q =>
      rw [List.finRange_succ]
      simp only [countWhere]
      have hzero : isNonzero (0 : Fin (q + 1)) = false := by
        simp [isNonzero]
      rw [hzero]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [countWhere_map]
      have hall :
          countWhere
              (fun x : Fin q => isNonzero (Fin.succ x))
              (List.finRange q) = q := by
        have h := countWhere_eq_length_of_all_true
          (fun x : Fin q => isNonzero (Fin.succ x))
          (List.finRange q) (by
            intro x hx
            simp [isNonzero])
        simpa using h
      rw [hall]
      simp

theorem countWhere_nonzero_allValues (q : Nat) :
    countWhere isNonzero (allValues q) = q - 1 :=
  countWhere_nonzero_finRange q

theorem allAssignments_nonzero_count (q n : Nat) :
    countWhere allNonzero (allAssignments q n) = (q - 1) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [allAssignments, countWhere_flatMap]
      have hmap :
          List.map
              (fun xs : List (Fin q) =>
                countWhere allNonzero
                  ((allValues q).map fun x => x :: xs))
              (allAssignments q n) =
            List.map
              (fun xs : List (Fin q) =>
                if allNonzero xs then q - 1 else 0)
              (allAssignments q n) := by
        apply List.map_congr_left
        intro xs hx
        rw [countWhere_map]
        cases h : allNonzero xs
        · have hfalse :
              ∀ x : Fin q,
                x ∈ allValues q →
                  (fun x : Fin q => allNonzero (x :: xs)) x = false := by
            intro x _
            simp [allNonzero, h]
          rw [countWhere_eq_zero_of_all_false _ _ hfalse]
          simp [h]
        · have hsame :
              (fun x : Fin q => allNonzero (x :: xs)) = isNonzero := by
            funext x
            simp [allNonzero, h]
          rw [hsame, countWhere_nonzero_allValues]
          simp [h]
      rw [hmap, sum_map_indicator, ih, Nat.pow_succ, Nat.mul_comm]

/-! ## The `q`-ary AND black box -/

def zeroValue (q : Nat) (hq : 2 ≤ q) : Fin q := ⟨0, by omega⟩

def oneValue (q : Nat) (hq : 2 ≤ q) : Fin q := ⟨1, by omega⟩

def qAnd (q : Nat) (hq : 2 ≤ q) (xs : List (Fin q)) : Fin q :=
  if allNonzero xs then oneValue q hq else zeroValue q hq

def andBlackBox (q : Nat) (hq : 2 ≤ q) : List (Fin q) → Fin q :=
  qAnd q hq

def zeroBlackBox (q : Nat) (hq : 2 ≤ q) : List (Fin q) → Fin q :=
  fun _ => zeroValue q hq

def zeroBlackBoxCorrect (q : Nat) (hq : 2 ≤ q)
    (xs : List (Fin q)) : Bool :=
  decide (zeroBlackBox q hq xs = andBlackBox q hq xs)

def allOnePoint (q n : Nat) (hq : 2 ≤ q) : List (Fin q) :=
  List.replicate n (oneValue q hq)

theorem qAnd_nonzero_iff_allNonzero (q : Nat) (hq : 2 ≤ q)
    (xs : List (Fin q)) :
    isNonzero (qAnd q hq xs) = true ↔ allNonzero xs = true := by
  unfold qAnd isNonzero zeroValue oneValue
  split <;> simp_all

theorem andBlackBox_nonzero_iff_allNonzero (q : Nat) (hq : 2 ≤ q)
    (xs : List (Fin q)) :
    isNonzero (andBlackBox q hq xs) = true ↔ allNonzero xs = true :=
  qAnd_nonzero_iff_allNonzero q hq xs

theorem allNonzero_replicate_of_nonzero {q : Nat} (x : Fin q)
    (hx : isNonzero x = true) (n : Nat) :
    allNonzero (List.replicate n x) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [List.replicate_succ, allNonzero, hx, ih]

theorem allOnePoint_and_nonzero (q n : Nat) (hq : 2 ≤ q) :
    isNonzero (andBlackBox q hq (allOnePoint q n hq)) = true := by
  unfold andBlackBox allOnePoint
  rw [qAnd_nonzero_iff_allNonzero]
  apply allNonzero_replicate_of_nonzero
  simp [oneValue, isNonzero]

theorem allOnePoint_zero (q n : Nat) (hq : 2 ≤ q) :
    zeroBlackBox q hq (allOnePoint q n hq) = zeroValue q hq := rfl

theorem blackboxes_differ_at_allOnePoint (q n : Nat) (hq : 2 ≤ q) :
    andBlackBox q hq (allOnePoint q n hq) ≠
      zeroBlackBox q hq (allOnePoint q n hq) := by
  intro h
  have hnz := allOnePoint_and_nonzero q n hq
  rw [h, allOnePoint_zero] at hnz
  simp [isNonzero, zeroValue] at hnz

theorem zeroBlackBoxCorrect_eq_not_allNonzero
    (q : Nat) (hq : 2 ≤ q) (xs : List (Fin q)) :
    zeroBlackBoxCorrect q hq xs = !allNonzero xs := by
  unfold zeroBlackBoxCorrect zeroBlackBox andBlackBox qAnd zeroValue oneValue
  cases h : allNonzero xs <;> simp [h]

theorem zeroBlackBoxCorrect_count (q n : Nat) (hq : 2 ≤ q) :
    countWhere (zeroBlackBoxCorrect q hq) (allAssignments q n) =
      (allAssignments q n).length -
        countWhere allNonzero (allAssignments q n) := by
  have hfun : zeroBlackBoxCorrect q hq = fun xs => !allNonzero xs := by
    funext xs
    exact zeroBlackBoxCorrect_eq_not_allNonzero q hq xs
  rw [hfun]
  have hsum := countWhere_add_complement allNonzero (allAssignments q n)
  omega

/-! ## Integer-form accuracy bound -/

theorem integer_accuracy_inequality
    {q n d k : Nat} (hk : k ≤ d)
    (hbound : d * (q - 1) ^ n ≤ k * q ^ n) :
    (d - k) * q ^ n ≤
      d * (q ^ n - (q - 1) ^ n) := by
  have hbase : q - 1 ≤ q := Nat.sub_le q 1
  have hpow : (q - 1) ^ n ≤ q ^ n :=
    Nat.pow_le_pow_left hbase n
  have hdk : (d - k) * q ^ n = d * q ^ n - k * q ^ n := by
    rw [Nat.sub_mul]
  have hmulsub : d * (q ^ n - (q - 1) ^ n) =
      d * q ^ n - d * (q - 1) ^ n := by
    rw [Nat.mul_sub_left_distrib]
  have hle : k * q ^ n ≤ d * q ^ n := Nat.mul_le_mul_right _ hk
  have hsub :
      d * q ^ n - k * q ^ n ≤ d * q ^ n - d * (q - 1) ^ n :=
    Nat.sub_le_sub_left hbound _
  rw [hmulsub, hdk]
  exact hsub

theorem zero_blackbox_accuracy_from_integer_bound
    {q n d k : Nat} (hq : 2 ≤ q) (hk : k ≤ d)
    (hbound : d * (q - 1) ^ n ≤ k * q ^ n) :
    (d - k) * (allAssignments q n).length ≤
      d * countWhere (zeroBlackBoxCorrect q hq) (allAssignments q n) := by
  rw [zeroBlackBoxCorrect_count, allAssignments_length,
    allAssignments_nonzero_count]
  exact integer_accuracy_inequality hk hbound

theorem zero_blackbox_accuracy_at_least_99pct
    {q n : Nat} (hq : 2 ≤ q) (hbound : 100 * (q - 1) ^ n ≤ q ^ n) :
    99 * (allAssignments q n).length ≤
      100 * countWhere (zeroBlackBoxCorrect q hq) (allAssignments q n) := by
  have hbound' : 100 * (q - 1) ^ n ≤ 1 * q ^ n := by
    simpa using hbound
  simpa using
    zero_blackbox_accuracy_from_integer_bound (d := 100) (k := 1)
      hq (by omega) hbound'

theorem generic_blackbox_accuracy_and_distinction
    {q n : Nat} (hq : 2 ≤ q) (hbound : 100 * (q - 1) ^ n ≤ q ^ n) :
    99 * (allAssignments q n).length ≤
      100 * countWhere (zeroBlackBoxCorrect q hq) (allAssignments q n) ∧
    andBlackBox q hq (allOnePoint q n hq) ≠
      zeroBlackBox q hq (allOnePoint q n hq) := by
  exact ⟨zero_blackbox_accuracy_at_least_99pct hq hbound,
    blackboxes_differ_at_allOnePoint q n hq⟩

/-! ## First positive error-rate thresholds -/

theorem earlier_pow_bound_strict {a b bound n : Nat}
    (hba : b ≤ a) (hn : n ≤ bound)
    (hbound : a ^ bound < 100 * b ^ bound) :
    a ^ n < 100 * b ^ n := by
  let extra := bound - n
  have hsum : bound = n + extra := by omega
  have hpow := hbound
  rw [hsum, Nat.pow_add, Nat.pow_add] at hpow
  have hmono : b ^ extra ≤ a ^ extra := Nat.pow_le_pow_left hba extra
  have hleft : a ^ n * b ^ extra ≤ a ^ n * a ^ extra :=
    Nat.mul_le_mul_left _ hmono
  have hright : a ^ n * a ^ extra < 100 * b ^ n * b ^ extra := by
    rw [Nat.mul_assoc]
    exact hpow
  have hcancel :
      a ^ n * b ^ extra < (100 * b ^ n) * b ^ extra :=
    Nat.lt_of_le_of_lt hleft hright
  exact Nat.lt_of_mul_lt_mul_right hcancel

theorem q2_first_99pct_threshold_is_7 :
    (∀ n, 1 ≤ n → n < 7 → 2 ^ n < 100 * 1 ^ n) ∧
    100 * 1 ^ 7 < 2 ^ 7 := by
  constructor
  · intro n hn hlt
    exact earlier_pow_bound_strict (a := 2) (b := 1) (bound := 6) (n := n)
      (by decide) (by omega) (by decide)
  · decide

theorem q3_first_99pct_threshold_is_12 :
    (∀ n, 1 ≤ n → n < 12 → 3 ^ n < 100 * 2 ^ n) ∧
    100 * 2 ^ 12 < 3 ^ 12 := by
  constructor
  · intro n hn hlt
    exact earlier_pow_bound_strict (a := 3) (b := 2) (bound := 11) (n := n)
      (by decide) (by omega) (by decide)
  · decide

theorem q4_first_99pct_threshold_is_17 :
    (∀ n, 1 ≤ n → n < 17 → 4 ^ n < 100 * 3 ^ n) ∧
    100 * 3 ^ 17 < 4 ^ 17 := by
  constructor
  · intro n hn hlt
    exact earlier_pow_bound_strict (a := 4) (b := 3) (bound := 16) (n := n)
      (by decide) (by omega) (by decide)
  · decide

theorem q5_first_99pct_threshold_is_21 :
    (∀ n, 1 ≤ n → n < 21 → 5 ^ n < 100 * 4 ^ n) ∧
    100 * 4 ^ 21 < 5 ^ 21 := by
  constructor
  · intro n hn hlt
    exact earlier_pow_bound_strict (a := 5) (b := 4) (bound := 20) (n := n)
      (by decide) (by omega) (by decide)
  · decide

#print axioms allAssignments_length
#print axioms nodup_allAssignments
#print axioms mem_allAssignments_of_length
#print axioms allAssignments_nonzero_count
#print axioms andBlackBox_nonzero_iff_allNonzero
#print axioms blackboxes_differ_at_allOnePoint
#print axioms zeroBlackBoxCorrect_count
#print axioms zero_blackbox_accuracy_from_integer_bound
#print axioms zero_blackbox_accuracy_at_least_99pct
#print axioms generic_blackbox_accuracy_and_distinction
#print axioms q2_first_99pct_threshold_is_7
#print axioms q3_first_99pct_threshold_is_12
#print axioms q4_first_99pct_threshold_is_17
#print axioms q5_first_99pct_threshold_is_21

end PNP.GenericBlackboxCounterexample
