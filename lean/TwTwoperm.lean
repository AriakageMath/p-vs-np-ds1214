import Lean

namespace PNP.TwTwoperm

structure Perm (n : Nat) where
  toFun : Fin n → Fin n
  injective : ∀ {i j : Fin n}, toFun i = toFun j → i = j
  surjective : ∀ j : Fin n, ∃ i : Fin n, toFun i = j

theorem Perm.ext {n : Nat} {σ τ : Perm n} (h : ∀ i, σ.toFun i = τ.toFun i) :
    σ = τ := by
  cases σ with
  | mk sf si ss =>
      cases τ with
      | mk tf ti ts =>
          congr
          funext i
          exact h i

instance {n : Nat} : CoeFun (Perm n) (fun _ => Fin n → Fin n) where
  coe := Perm.toFun

def reverseMap (n : Nat) (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by omega⟩

def reversePerm (n : Nat) : Perm n where
  toFun := reverseMap n
  injective := by
    intro i j h
    apply Fin.ext
    have hv := congrArg Fin.val h
    simp [reverseMap] at hv
    omega
  surjective := by
    intro j
    refine ⟨reverseMap n j, ?_⟩
    apply Fin.ext
    simp [reverseMap]
    omega

def swapFirstMap (n : Nat) (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then
    ⟨n - 2, by omega⟩
  else if i.val = 1 then
    ⟨n - 1, by omega⟩
  else
    ⟨n - 1 - i.val, by omega⟩

def swapFirstInv (n : Nat) (hn : 3 ≤ n) (j : Fin n) : Fin n :=
  if j.val = n - 2 then
    ⟨0, by omega⟩
  else if j.val = n - 1 then
    ⟨1, by omega⟩
  else
    ⟨n - 1 - j.val, by omega⟩

theorem swapFirstMap_inv (n : Nat) (hn : 3 ≤ n) (i : Fin n) :
    swapFirstInv n hn (swapFirstMap n hn i) = i := by
  apply Fin.ext
  by_cases h0 : i.val = 0
  · have hm : (swapFirstMap n hn i).val = n - 2 := by
      simp [swapFirstMap, h0]
    simp [swapFirstInv, hm, h0]
  · by_cases h1 : i.val = 1
    · have hm : (swapFirstMap n hn i).val = n - 1 := by
        simp [swapFirstMap, h0, h1]
      have hne : n - 1 ≠ n - 2 := by omega
      simp [swapFirstInv, hm, hne, h1]
    · have hm : (swapFirstMap n hn i).val = n - 1 - i.val := by
        simp [swapFirstMap, h0, h1]
      have hne0 : n - 1 - i.val ≠ n - 2 := by omega
      have hne1 : n - 1 - i.val ≠ n - 1 := by omega
      simp [swapFirstInv, hm, hne0, hne1]
      omega

theorem swapFirstInv_map (n : Nat) (hn : 3 ≤ n) (j : Fin n) :
    swapFirstMap n hn (swapFirstInv n hn j) = j := by
  apply Fin.ext
  by_cases h0 : j.val = n - 2
  · have hm : (swapFirstInv n hn j).val = 0 := by
      simp [swapFirstInv, h0]
    simp [swapFirstMap, hm, h0]
  · by_cases h1 : j.val = n - 1
    · have hne : n - 1 ≠ n - 2 := by omega
      have hm : (swapFirstInv n hn j).val = 1 := by
        simp [swapFirstInv, h0, h1, hne]
      simp [swapFirstMap, hm, h1]
    · have hm : (swapFirstInv n hn j).val = n - 1 - j.val := by
        simp [swapFirstInv, h0, h1]
      have hne0 : n - 1 - j.val ≠ 0 := by omega
      have hne1 : n - 1 - j.val ≠ 1 := by omega
      simp [swapFirstMap, hm, hne0, hne1]
      omega

def swapFirstPerm (n : Nat) (hn : 3 ≤ n) : Perm n where
  toFun := swapFirstMap n hn
  injective := by
    intro i j h
    rw [← swapFirstMap_inv n hn i, ← swapFirstMap_inv n hn j, h]
  surjective := by
    intro j
    exact ⟨swapFirstInv n hn j, swapFirstInv_map n hn j⟩

inductive Pattern3 where
  | p012
  | p021
  | p102
  | p120
  | p201
  | p210
  deriving DecidableEq

def AllowedPattern : Pattern3 → Prop
  | .p120 => True
  | .p210 => True
  | _ => False

def patternOf {n : Nat} (a b c : Fin n) : Pattern3 :=
  if a < b then
    if b < c then .p012
    else if a < c then .p021
    else .p120
  else
    if a < c then .p102
    else if b < c then .p201
    else .p210

def patternAt {n : Nat} (σ : Perm n) (i j k : Fin n) : Pattern3 :=
  patternOf (σ i) (σ j) (σ k)

theorem allowed_of_first_lt {n : Nat} {a b c : Fin n}
    (h : AllowedPattern (patternOf a b c)) (hab : a < b) (hac : a ≠ c) :
    c < a := by
  by_cases hbc : b < c
  · have hp : patternOf a b c = .p012 := by simp [patternOf, hab, hbc]
    rw [hp] at h
    simp [AllowedPattern] at h
  · by_cases hac' : a < c
    · have hp : patternOf a b c = .p021 := by simp [patternOf, hab, hbc, hac']
      rw [hp] at h
      simp [AllowedPattern] at h
    · have hne : c.val ≠ a.val := by
        intro hv
        exact hac (Fin.ext hv.symm)
      show c.val < a.val
      omega

theorem allowed_of_first_gt {n : Nat} {a b c : Fin n}
    (h : AllowedPattern (patternOf a b c)) (hba : b < a)
    (hac : a ≠ c) (hbc : b ≠ c) :
    c < a ∧ c < b := by
  have hab : ¬a < b := by
    show ¬a.val < b.val
    omega
  by_cases hac' : a < c
  · have hp : patternOf a b c = .p102 := by
      simp [patternOf, hab, hac']
    rw [hp] at h
    simp [AllowedPattern] at h
  · have hca : c < a := by
      have hne : c.val ≠ a.val := by
        intro hv
        exact hac (Fin.ext hv.symm)
      show c.val < a.val
      omega
    by_cases hbc' : b < c
    · have hp : patternOf a b c = .p201 := by
        simp [patternOf, hab, hac', hbc']
      rw [hp] at h
      simp [AllowedPattern] at h
    · have hcb : c < b := by
        have hne : c.val ≠ b.val := by
          intro hv
          exact hbc (Fin.ext hv.symm)
        show c.val < b.val
        omega
      exact ⟨hca, hcb⟩

theorem patternOf_210 {n : Nat} {a b c : Fin n}
    (hba : b < a) (hcb : c < b) :
    patternOf a b c = .p210 := by
  have hab : ¬a < b := Nat.lt_asymm hba
  have hca : c < a := Nat.lt_trans hcb hba
  have hac : ¬a < c := Nat.lt_asymm hca
  have hbc : ¬b < c := Nat.lt_asymm hcb
  simp [patternOf, hab, hac, hbc]

theorem patternOf_120 {n : Nat} {a b c : Fin n}
    (hab : a < b) (hca : c < a) :
    patternOf a b c = .p120 := by
  have hbc : ¬b < c := Nat.lt_asymm (Nat.lt_trans hca hab)
  have hac : ¬a < c := Nat.lt_asymm hca
  simp [patternOf, hab, hbc, hac]

theorem pattern_012_orders {n : Nat} {a b c : Fin n}
    (h : patternOf a b c = .p012) : a < b ∧ b < c := by
  by_cases hab : a < b
  · by_cases hbc : b < c
    · exact ⟨hab, hbc⟩
    · by_cases hac : a < c <;> simp [patternOf, hab, hbc, hac] at h
  · by_cases hbc : b < c <;> by_cases hac : a < c <;>
      simp [patternOf, hab, hbc, hac] at h

theorem pattern_021_orders {n : Nat} {a b c : Fin n}
    (h : patternOf a b c = .p021)
    (hbc_ne : b ≠ c) :
    a < c ∧ c < b := by
  have lt_of_ne (x y : Fin n) (hne : x ≠ y) :
      x < y ∨ y < x := by
    have hv : x.val ≠ y.val := by
      intro hv
      exact hne (Fin.ext hv)
    by_cases hxy : x.val < y.val
    · exact Or.inl (show x.val < y.val from hxy)
    · exact Or.inr (by show y.val < x.val; omega)
  by_cases hab : a < b
  · by_cases hbc : b < c
    · simp [patternOf, hab, hbc] at h
    · by_cases hac : a < c
      · refine ⟨hac, ?_⟩
        rcases lt_of_ne b c hbc_ne with h | h
        · exact False.elim (hbc h)
        · exact h
      · simp [patternOf, hab, hbc, hac] at h
  · by_cases hbc : b < c <;> by_cases hac : a < c <;>
      simp [patternOf, hab, hbc, hac] at h

theorem pattern_102_orders {n : Nat} {a b c : Fin n}
    (h : patternOf a b c = .p102)
    (hab_ne : a ≠ b) :
    b < a ∧ a < c := by
  by_cases hab : a < b
  · by_cases hbc : b < c <;> by_cases hac : a < c <;>
      simp [patternOf, hab, hbc, hac] at h
  · have hba : b < a := by
      have hv : a.val ≠ b.val := by intro hv; exact hab_ne (Fin.ext hv)
      show b.val < a.val
      by_cases hb : b.val < a.val
      · exact hb
      · omega
    by_cases hac : a < c
    · exact ⟨hba, hac⟩
    · by_cases hbc : b < c <;>
        simp [patternOf, hab, hac, hbc] at h

theorem pattern_201_orders {n : Nat} {a b c : Fin n}
    (h : patternOf a b c = .p201)
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) :
    b < c ∧ c < a := by
  by_cases hab : a < b
  · by_cases hbc : b < c <;> by_cases hac : a < c <;>
      simp [patternOf, hab, hbc, hac] at h
  · have hba : b < a := by
      have hv : a.val ≠ b.val := by intro hv; exact hab_ne (Fin.ext hv)
      show b.val < a.val
      by_cases hb : b.val < a.val
      · exact hb
      · omega
    by_cases hac : a < c
    · simp [patternOf, hab, hac] at h
    · have hca : c < a := by
        have hv : a.val ≠ c.val := by intro hv; exact hac_ne (Fin.ext hv)
        show c.val < a.val
        by_cases hc : c.val < a.val
        · exact hc
        · omega
      by_cases hbc : b < c
      · exact ⟨hbc, hca⟩
      · simp [patternOf, hab, hac, hbc] at h

theorem strict_decreasing_fin_eq {m : Nat} (f : Fin m → Fin m)
    (h : ∀ i j : Fin m, i < j → f j < f i) :
    ∀ i : Fin m, (f i).val = m - 1 - i.val := by
  have upper : ∀ k (hk : k < m), (f ⟨k, hk⟩).val + k ≤ m - 1 := by
    intro k
    induction k with
    | zero =>
        intro hk
        omega
    | succ k ih =>
        intro hk
        have hk0 : k < m := by omega
        have hlt : (⟨k, hk0⟩ : Fin m) < ⟨k + 1, hk⟩ := by
          show k < k + 1
          omega
        have hf := h ⟨k, hk0⟩ ⟨k + 1, hk⟩ hlt
        have hix := ih hk0
        omega
  have lowerAux : ∀ t (ht : t < m),
      (f ⟨m - 1 - t, by omega⟩).val ≥ t := by
    intro t
    induction t with
    | zero =>
        intro ht
        omega
    | succ t ih =>
        intro ht
        have ht' : t < m := by omega
        have hlt : (⟨m - 1 - (t + 1), by omega⟩ : Fin m) <
            (⟨m - 1 - t, by omega⟩ : Fin m) := by
          show m - 1 - (t + 1) < m - 1 - t
          omega
        have hf := h _ _ hlt
        have hit := ih ht'
        omega
  intro i
  have hmpos : 0 < m := by have := i.isLt; omega
  have hu := upper i.val i.isLt
  have hi0 : (⟨i.val, i.isLt⟩ : Fin m) = i := by apply Fin.ext; rfl
  rw [hi0] at hu
  have hl := lowerAux (m - 1 - i.val) (by omega)
  have hidx : (⟨m - 1 - (m - 1 - i.val), by omega⟩ : Fin m) = i := by
    apply Fin.ext
    simp
    omega
  rw [hidx] at hl
  omega

def AvoidsForbidden {n : Nat} (σ : Perm n) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → AllowedPattern (patternAt σ i j k)

def HasForbiddenPattern {n : Nat} (σ : Perm n) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ ¬AllowedPattern (patternAt σ i j k)

theorem no_forbidden_iff_avoids {n : Nat} (σ : Perm n) :
    ¬HasForbiddenPattern σ ↔ AvoidsForbidden σ := by
  constructor
  · intro hno i j k hij hjk
    by_cases hallow : AllowedPattern (patternAt σ i j k)
    · exact hallow
    · exact False.elim (hno ⟨i, j, k, hij, hjk, hallow⟩)
  · intro hav hforb
    obtain ⟨i, j, k, hij, hjk, hnot⟩ := hforb
    exact hnot (hav i j k hij hjk)

def IsReverse {n : Nat} (σ : Perm n) : Prop :=
  ∀ i, σ i = reverseMap n i

def IsSwapFirst {n : Nat} (hn : 3 ≤ n) (σ : Perm n) : Prop :=
  ∀ i, σ i = swapFirstMap n hn i

theorem reverse_avoids_forbidden (n : Nat) :
    AvoidsForbidden (reversePerm n) := by
  intro i j k hij hjk
  have hji : reverseMap n j < reverseMap n i := by
    show n - 1 - j.val < n - 1 - i.val
    have hijv : i.val < j.val := hij
    omega
  have hkj : reverseMap n k < reverseMap n j := by
    show n - 1 - k.val < n - 1 - j.val
    have hjkv : j.val < k.val := hjk
    omega
  have hp : patternAt (reversePerm n) i j k = .p210 :=
    patternOf_210 hji hkj
  rw [hp]
  trivial

theorem swapFirstMap_zero_val (n : Nat) (hn : 3 ≤ n) (i : Fin n)
    (h : i.val = 0) :
    (swapFirstMap n hn i).val = n - 2 := by
  simp [swapFirstMap, h]

theorem swapFirstMap_one_val (n : Nat) (hn : 3 ≤ n) (i : Fin n)
    (h : i.val = 1) :
    (swapFirstMap n hn i).val = n - 1 := by
  have h0 : i.val ≠ 0 := by omega
  simp [swapFirstMap, h0, h]

theorem swapFirstMap_ge_two_val (n : Nat) (hn : 3 ≤ n) (i : Fin n)
    (h : 2 ≤ i.val) :
    (swapFirstMap n hn i).val = n - 1 - i.val := by
  have h0 : i.val ≠ 0 := by omega
  have h1 : i.val ≠ 1 := by omega
  simp [swapFirstMap, h0, h1]

theorem swapFirst_avoids_forbidden (n : Nat) (hn : 3 ≤ n) :
    AvoidsForbidden (swapFirstPerm n hn) := by
  intro i j k hij hjk
  have hijv : i.val < j.val := hij
  have hjkv : j.val < k.val := hjk
  by_cases hi0 : i.val = 0
  · have hk2 : 2 ≤ k.val := by omega
    have haval : (swapFirstMap n hn i).val = n - 2 :=
      swapFirstMap_zero_val n hn i hi0
    have hkval : (swapFirstMap n hn k).val = n - 1 - k.val :=
      swapFirstMap_ge_two_val n hn k hk2
    have hca : swapFirstMap n hn k < swapFirstMap n hn i := by
      show (swapFirstMap n hn k).val < (swapFirstMap n hn i).val
      rw [hkval, haval]
      omega
    by_cases hj1 : j.val = 1
    · have hab : swapFirstMap n hn i < swapFirstMap n hn j := by
        show (swapFirstMap n hn i).val < (swapFirstMap n hn j).val
        rw [haval, swapFirstMap_one_val n hn j hj1]
        omega
      have hp : patternAt (swapFirstPerm n hn) i j k = .p120 := by
        change patternOf (swapFirstMap n hn i) (swapFirstMap n hn j)
          (swapFirstMap n hn k) = .p120
        exact patternOf_120 hab hca
      rw [hp]
      trivial
    · have hj2 : 2 ≤ j.val := by omega
      have hbval : (swapFirstMap n hn j).val = n - 1 - j.val :=
        swapFirstMap_ge_two_val n hn j hj2
      have hba : swapFirstMap n hn j < swapFirstMap n hn i := by
        show (swapFirstMap n hn j).val < (swapFirstMap n hn i).val
        rw [hbval, haval]
        omega
      have hcb : swapFirstMap n hn k < swapFirstMap n hn j := by
        show (swapFirstMap n hn k).val < (swapFirstMap n hn j).val
        rw [hkval, hbval]
        omega
      have hp : patternAt (swapFirstPerm n hn) i j k = .p210 := by
        change patternOf (swapFirstMap n hn i) (swapFirstMap n hn j)
          (swapFirstMap n hn k) = .p210
        exact patternOf_210 hba hcb
      rw [hp]
      trivial
  · by_cases hi1 : i.val = 1
    · have hj2 : 2 ≤ j.val := by omega
      have hk2 : 2 ≤ k.val := by omega
      have haval : (swapFirstMap n hn i).val = n - 1 :=
        swapFirstMap_one_val n hn i hi1
      have hbval : (swapFirstMap n hn j).val = n - 1 - j.val :=
        swapFirstMap_ge_two_val n hn j hj2
      have hcval : (swapFirstMap n hn k).val = n - 1 - k.val :=
        swapFirstMap_ge_two_val n hn k hk2
      have hba : swapFirstMap n hn j < swapFirstMap n hn i := by
        show (swapFirstMap n hn j).val < (swapFirstMap n hn i).val
        rw [hbval, haval]
        omega
      have hcb : swapFirstMap n hn k < swapFirstMap n hn j := by
        show (swapFirstMap n hn k).val < (swapFirstMap n hn j).val
        rw [hcval, hbval]
        omega
      have hp : patternAt (swapFirstPerm n hn) i j k = .p210 := by
        change patternOf (swapFirstMap n hn i) (swapFirstMap n hn j)
          (swapFirstMap n hn k) = .p210
        exact patternOf_210 hba hcb
      rw [hp]
      trivial
    · have hi2 : 2 ≤ i.val := by omega
      have hj2 : 2 ≤ j.val := by omega
      have hk2 : 2 ≤ k.val := by omega
      have haval : (swapFirstMap n hn i).val = n - 1 - i.val :=
        swapFirstMap_ge_two_val n hn i hi2
      have hbval : (swapFirstMap n hn j).val = n - 1 - j.val :=
        swapFirstMap_ge_two_val n hn j hj2
      have hcval : (swapFirstMap n hn k).val = n - 1 - k.val :=
        swapFirstMap_ge_two_val n hn k hk2
      have hba : swapFirstMap n hn j < swapFirstMap n hn i := by
        show (swapFirstMap n hn j).val < (swapFirstMap n hn i).val
        rw [hbval, haval]
        omega
      have hcb : swapFirstMap n hn k < swapFirstMap n hn j := by
        show (swapFirstMap n hn k).val < (swapFirstMap n hn j).val
        rw [hcval, hbval]
        omega
      have hp : patternAt (swapFirstPerm n hn) i j k = .p210 := by
        change patternOf (swapFirstMap n hn i) (swapFirstMap n hn j)
          (swapFirstMap n hn k) = .p210
        exact patternOf_210 hba hcb
      rw [hp]
      trivial

theorem pattern_avoidance_classification (n : Nat) (hn : 3 ≤ n) (σ : Perm n)
    (havoid : AvoidsForbidden σ) :
    IsReverse σ ∨ IsSwapFirst hn σ := by
  let zero : Fin n := ⟨0, by omega⟩
  let one : Fin n := ⟨1, by omega⟩
  have hzero_lt_one : zero < one := by
    show (0 : Nat) < 1
    omega
  have hval_ne : ∀ {i j : Fin n}, i ≠ j → σ i ≠ σ j := by
    intro i j hij h
    exact hij (σ.injective h)
  by_cases hab : σ zero < σ one
  · right
    have htail : ∀ k : Fin n, 2 ≤ k.val → σ k < σ zero := by
      intro k hk
      have h1k : one < k := by
        show (1 : Nat) < k.val
        omega
      have h01k := havoid zero one k hzero_lt_one h1k
      have hzk : zero ≠ k := by
        intro h
        have hv := congrArg Fin.val h
        simp [zero] at hv
        omega
      exact allowed_of_first_lt h01k hab (hval_ne hzk)
    have hbval : (σ one).val = n - 1 := by
      by_cases hltb : (σ one).val < n - 1
      · let top : Fin n := ⟨n - 1, by omega⟩
        obtain ⟨m, hm⟩ := σ.surjective top
        have hmval : (σ m).val = n - 1 := by rw [hm]
        by_cases hm0 : m.val = 0
        · have hme : m = zero := by apply Fin.ext; simp [zero, hm0]
          rw [hme] at hmval
          have h01 : (σ zero).val < (σ one).val := hab
          simp [zero, one] at h01
          omega
        · by_cases hm1 : m.val = 1
          · have hme : m = one := by apply Fin.ext; simp [one, hm1]
            rw [hme] at hmval
            omega
          · have hm2 : 2 ≤ m.val := by omega
            have hv : (σ m).val < (σ zero).val := htail m hm2
            have h01 : (σ zero).val < (σ one).val := hab
            simp [zero, one] at hv h01
            omega
      · have := (σ one).isLt
        omega
    have haval : (σ zero).val = n - 2 := by
      by_cases halta : (σ zero).val < n - 2
      · let target : Fin n := ⟨n - 2, by omega⟩
        obtain ⟨m, hm⟩ := σ.surjective target
        have hmval : (σ m).val = n - 2 := by rw [hm]
        by_cases hm0 : m.val = 0
        · have hme : m = zero := by apply Fin.ext; simp [zero, hm0]
          rw [hme] at hmval
          omega
        · by_cases hm1 : m.val = 1
          · have hme : m = one := by apply Fin.ext; simp [one, hm1]
            rw [hme] at hmval
            omega
          · have hm2 : 2 ≤ m.val := by omega
            have hv : (σ m).val < (σ zero).val := htail m hm2
            omega
      · have h01 : (σ zero).val < (σ one).val := hab
        simp [zero, one] at h01
        omega
    have htail_anti : ∀ i j : Fin n, 2 ≤ i.val → i < j → σ j < σ i := by
      intro i j hi hij
      have hijv : i.val < j.val := hij
      have hzi : zero < i := by
        show (0 : Nat) < i.val
        omega
      have hzj : zero < j := by
        show (0 : Nat) < j.val
        omega
      have h0ij := havoid zero i j hzi hij
      have hia : σ i < σ zero := htail i hi
      have hja : σ j < σ zero := htail j (by omega)
      have h0j_ne : zero ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        simp [zero] at hv
        omega
      have hij_ne : i ≠ j := by
        intro h
        have hv := congrArg Fin.val h
        omega
      exact (allowed_of_first_gt h0ij hia (hval_ne h0j_ne) (hval_ne hij_ne)).2
    let g : Fin (n - 2) → Fin (n - 2) := fun t =>
      let idx : Fin n := ⟨t.val + 2, by omega⟩
      ⟨(σ idx).val, by
        have hi2 : 2 ≤ idx.val := by
          show (2 : Nat) ≤ t.val + 2
          omega
        have hv : (σ idx).val < (σ zero).val := htail idx hi2
        omega⟩
    have hg : ∀ i j : Fin (n - 2), i < j → g j < g i := by
      intro i j hij
      have hiv : i.val < j.val := hij
      have hi2 : 2 ≤ i.val + 2 := by omega
      have ha := htail_anti ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩
        hi2 (by show i.val + 2 < j.val + 2; omega)
      show (g j).val < (g i).val
      exact (ha : (σ ⟨j.val + 2, by omega⟩).val <
        (σ ⟨i.val + 2, by omega⟩).val)
    have htail_val : ∀ k : Fin n, 2 ≤ k.val → (σ k).val = n - 1 - k.val := by
      intro k hk
      let t : Fin (n - 2) := ⟨k.val - 2, by omega⟩
      have hgval := strict_decreasing_fin_eq g hg t
      have hidx : (⟨t.val + 2, by omega⟩ : Fin n) = k := by
        apply Fin.ext
        simp [t]
        omega
      have hgt : (g t).val = (σ k).val := by
        show (σ ⟨t.val + 2, by omega⟩).val = (σ k).val
        rw [hidx]
      rw [hgt] at hgval
      simp [t] at hgval
      omega
    intro i
    apply Fin.ext
    by_cases h0 : i.val = 0
    · have hi : i = zero := by apply Fin.ext; simp [zero, h0]
      rw [hi]
      have hmap : (swapFirstMap n hn zero).val = n - 2 := by
        simp [swapFirstMap, zero]
      rw [hmap]
      exact haval
    · by_cases h1 : i.val = 1
      · have hi : i = one := by apply Fin.ext; simp [one, h1]
        rw [hi]
        have hmap : (swapFirstMap n hn one).val = n - 1 := by
          simp [swapFirstMap, one]
        rw [hmap]
        exact hbval
      · have hi2 : 2 ≤ i.val := by omega
        have hmap : (swapFirstMap n hn i).val = n - 1 - i.val := by
          simp [swapFirstMap, h0, h1]
        rw [hmap]
        exact htail_val i hi2
  · left
    have h01index : zero ≠ one := by
      intro h
      have hv := congrArg Fin.val h
      simp [zero, one] at hv
    have hba : σ one < σ zero := by
      show (σ one).val < (σ zero).val
      have hne := hval_ne h01index
      have hvne : (σ zero).val ≠ (σ one).val := by
        intro h
        exact hne (Fin.ext h)
      omega
    have htail : ∀ k : Fin n, 2 ≤ k.val → σ k < σ one := by
      intro k hk
      have h1k : one < k := by
        show (1 : Nat) < k.val
        omega
      have h01k := havoid zero one k hzero_lt_one h1k
      have h0k_ne : σ zero ≠ σ k := by
        apply hval_ne
        intro h
        have hv := congrArg Fin.val h
        simp [zero] at hv
        omega
      have h1k_ne : σ one ≠ σ k := by
        apply hval_ne
        intro h
        have hv := congrArg Fin.val h
        simp [one] at hv
        omega
      exact (allowed_of_first_gt h01k hba h0k_ne h1k_ne).2
    have hav : (σ zero).val = n - 1 := by
      by_cases halta : (σ zero).val < n - 1
      · have hbta : (σ one).val < n - 1 := by
          have hv : (σ one).val < (σ zero).val := hba
          omega
        let top : Fin n := ⟨n - 1, by omega⟩
        obtain ⟨m, hm⟩ := σ.surjective top
        have hmval : (σ m).val = n - 1 := by rw [hm]
        by_cases hm0 : m.val = 0
        · have hme : m = zero := by apply Fin.ext; simp [zero, hm0]
          rw [hme] at hmval
          omega
        · by_cases hm1 : m.val = 1
          · have hme : m = one := by apply Fin.ext; simp [one, hm1]
            rw [hme] at hmval
            omega
          · have hm2 : 2 ≤ m.val := by omega
            have hv : (σ m).val < (σ one).val := htail m hm2
            omega
      · have := (σ zero).isLt
        omega
    have hbv : (σ one).val = n - 2 := by
      by_cases hbta : (σ one).val < n - 2
      · let target : Fin n := ⟨n - 2, by omega⟩
        obtain ⟨m, hm⟩ := σ.surjective target
        have hmval : (σ m).val = n - 2 := by rw [hm]
        by_cases hm0 : m.val = 0
        · have hme : m = zero := by apply Fin.ext; simp [zero, hm0]
          rw [hme] at hmval
          omega
        · by_cases hm1 : m.val = 1
          · have hme : m = one := by apply Fin.ext; simp [one, hm1]
            rw [hme] at hmval
            omega
          · have hm2 : 2 ≤ m.val := by omega
            have hv : (σ m).val < (σ one).val := htail m hm2
            omega
      · have hv : (σ one).val < (σ zero).val := hba
        omega
    have hanti : ∀ i j : Fin n, i < j → σ j < σ i := by
      intro i j hij
      have hijv : i.val < j.val := hij
      by_cases hi0 : i.val = 0
      · have hi : i = zero := by apply Fin.ext; simp [zero, hi0]
        rw [hi]
        by_cases hj1 : j.val = 1
        · have hj : j = one := by apply Fin.ext; simp [one, hj1]
          rw [hj]
          exact hba
        · have hj2 : 2 ≤ j.val := by omega
          exact Nat.lt_trans (htail j hj2) hba
      · by_cases hi1 : i.val = 1
        · have hi : i = one := by apply Fin.ext; simp [one, hi1]
          have hj2 : 2 ≤ j.val := by omega
          rw [hi]
          exact htail j hj2
        · have hi2 : 2 ≤ i.val := by omega
          have hi_lt_a : σ i < σ zero := Nat.lt_trans (htail i hi2) hba
          have hzero_i : zero < i := by
            show (0 : Nat) < i.val
            omega
          have h0ij := havoid zero i j hzero_i hij
          have h0j_ne : σ zero ≠ σ j := by
            apply hval_ne
            intro h
            have hv := congrArg Fin.val h
            simp [zero] at hv
            omega
          have hij_ne : σ i ≠ σ j := by
            apply hval_ne
            intro h
            have hv := congrArg Fin.val h
            omega
          exact (allowed_of_first_gt h0ij hi_lt_a h0j_ne hij_ne).2
    intro i
    apply Fin.ext
    have hval := strict_decreasing_fin_eq σ hanti i
    change (σ i).val = (reverseMap n i).val
    rw [hval]
    simp [reverseMap]

inductive HVertex (n : Nat) where
  | A (i : Fin n)
  | C
  | B (i : Fin n)
  deriving DecidableEq

def hEdge (n : Nat) (σ : Perm n) : HVertex n → HVertex n → Bool
  | .A i, .A j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | .B i, .B j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | .A i, .C => decide (i.val + 1 = n)
  | .C, .A i => decide (i.val + 1 = n)
  | .C, .B j => decide (j.val = 0)
  | .B j, .C => decide (j.val = 0)
  | .A i, .B j => decide (σ.toFun i = j)
  | .B j, .A i => decide (σ.toFun i = j)
  | _, _ => false

theorem hEdge_symm (n : Nat) (σ : Perm n) (u v : HVertex n) :
    hEdge n σ u v = hEdge n σ v u := by
  cases u with
  | A i =>
      cases v with
      | A j =>
          simp [hEdge, Or.comm]
      | C => rfl
      | B j => rfl
  | C =>
      cases v with
      | A i => rfl
      | C => rfl
      | B j => rfl
  | B i =>
      cases v with
      | A j => rfl
      | C => rfl
      | B j => simp [hEdge, Or.comm]

theorem hEdge_symm_imp (n : Nat) (σ : Perm n) (u v : HVertex n)
    (h : hEdge n σ u v = true) : hEdge n σ v u = true := by
  rw [← hEdge_symm]
  exact h

theorem hEdge_A_step (n : Nat) (σ : Perm n) (i : Fin n) (h : i.val + 1 < n) :
    hEdge n σ (HVertex.A i) (HVertex.A ⟨i.val + 1, h⟩) = true := by
  simp [hEdge]

theorem hEdge_B_step (n : Nat) (σ : Perm n) (i : Fin n) (h : i.val + 1 < n) :
    hEdge n σ (HVertex.B i) (HVertex.B ⟨i.val + 1, h⟩) = true := by
  simp [hEdge]

theorem hEdge_center_last (n : Nat) (σ : Perm n) (hn : 1 ≤ n) :
    hEdge n σ HVertex.C (HVertex.A ⟨n - 1, by omega⟩) = true := by
  simp [hEdge]
  omega

theorem hEdge_match (n : Nat) (σ : Perm n) (i j : Fin n) (h : σ i = j) :
    hEdge n σ (HVertex.A i) (HVertex.B j) = true := by
  simp [hEdge, h]

inductive Bag2 (V : Type) where
  | zero
  | one (a : V)
  | two (a b : V)

def Bag2.Mem {V : Type} : Bag2 V → V → Prop
  | .zero, _ => False
  | .one a, x => x = a
  | .two a b, x => x = a ∨ x = b

def SimplicialElim {V : Type} (F : V → V → Bool) : List V → Prop
  | [] => True
  | v :: rest =>
      ∃ p : Bag2 V,
        (∀ u, u ∈ rest → F v u = true → p.Mem u) ∧
        (∀ a b, p.Mem a → p.Mem b → a ≠ b → F a b = true) ∧
        SimplicialElim F rest

def HasWidthTwoCompletion {V : Type} (E : V → V → Bool) : Prop :=
  ∃ F : V → V → Bool,
    (∀ u v, E u v = true → F u v = true) ∧
    (∀ u v, F u v = true → F v u = true) ∧
    ∃ order : List V,
      order.Nodup ∧ (∀ v, v ∈ order) ∧ SimplicialElim F order

def TwLE2 (n : Nat) (σ : Perm n) : Prop :=
  HasWidthTwoCompletion (hEdge n σ)

def reverseIndex (n : Nat) (i : Fin n) : Fin n :=
  ⟨n - 1 - i.val, by omega⟩

def enumPair (n : Nat) (k : Fin (2 * n)) : HVertex n :=
  if k.val % 2 = 0 then
    HVertex.A ⟨k.val / 2, by omega⟩
  else
    HVertex.B (reverseIndex n ⟨k.val / 2, by omega⟩)

def goodOrder (n : Nat) : List (HVertex n) :=
  HVertex.C :: List.ofFn (enumPair n)

def enumSuffix (n r : Nat) (hr : r ≤ 2 * n) : List (HVertex n) :=
  List.ofFn (fun j : Fin r =>
    enumPair n ⟨2 * n - r + j.val, by omega⟩)

theorem enumSuffix_zero (n : Nat) (h : 0 ≤ 2 * n) :
    enumSuffix n 0 h = [] := by
  simp [enumSuffix]

theorem enumSuffix_succ (n r : Nat) (hr : r + 1 ≤ 2 * n) :
    enumSuffix n (r + 1) hr =
      enumPair n ⟨2 * n - (r + 1), by omega⟩ ::
        enumSuffix n r (by omega) := by
  unfold enumSuffix
  rw [List.ofFn_succ]
  have hhead :
      enumPair n ⟨2 * n - (r + 1) + (0 : Fin (r + 1)).val, by omega⟩ =
        enumPair n ⟨2 * n - (r + 1), by omega⟩ := by
    congr 1
  have htail :
      (List.ofFn fun i : Fin r =>
        enumPair n ⟨2 * n - (r + 1) + i.succ.val, by omega⟩) =
      (List.ofFn fun j : Fin r =>
        enumPair n ⟨2 * n - r + j.val, by omega⟩) := by
    congr
    funext j
    congr 1
    apply Fin.ext
    simp
    omega
  rw [hhead, htail]

theorem enumPair_eq_A {n : Nat} {k : Fin (2 * n)} {i : Fin n}
    (h : enumPair n k = HVertex.A i) : k.val = 2 * i.val := by
  unfold enumPair at h
  by_cases hp : k.val % 2 = 0
  · simp only [hp, if_true, HVertex.A.injEq] at h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  · simp only [hp, if_false] at h
    cases h

theorem enumPair_eq_B {n : Nat} {k : Fin (2 * n)} {i : Fin n}
    (h : enumPair n k = HVertex.B i) : k.val = 2 * (n - 1 - i.val) + 1 := by
  unfold enumPair at h
  by_cases hp : k.val % 2 = 0
  · simp only [hp, if_true] at h
    cases h
  · simp only [hp, if_false] at h
    simp only [HVertex.B.injEq] at h
    have hv := congrArg Fin.val h
    simp [reverseIndex] at hv
    omega

theorem enumPair_not_C (n : Nat) (k : Fin (2 * n)) :
    enumPair n k ≠ HVertex.C := by
  unfold enumPair
  by_cases hp : k.val % 2 = 0 <;> simp [hp]

def completion (swap : Bool) (n : Nat) : HVertex n → HVertex n → Bool
  | .A i, .A j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | .B i, .B j => decide (i.val + 1 = j.val ∨ j.val + 1 = i.val)
  | .A i, .C => decide (i.val + 1 = n)
  | .C, .A i => decide (i.val + 1 = n)
  | .C, .B j => decide (j.val = 0)
  | .B j, .C => decide (j.val = 0)
  | .A i, .B j =>
      if swap then
        decide ((i.val = 1 ∧ j.val = n - 1) ∨
          (i.val = 1 ∧ j.val = n - 2) ∨
          (i.val = 0 ∧ j.val = n - 2) ∨
          (2 ≤ i.val ∧ i.val + j.val = n - 1) ∨
          i.val + j.val = n)
      else
        decide (i.val + j.val = n - 1 ∨ i.val + j.val = n)
  | .B j, .A i =>
      if swap then
        decide ((i.val = 1 ∧ j.val = n - 1) ∨
          (i.val = 1 ∧ j.val = n - 2) ∨
          (i.val = 0 ∧ j.val = n - 2) ∨
          (2 ≤ i.val ∧ i.val + j.val = n - 1) ∨
          i.val + j.val = n)
      else
        decide (i.val + j.val = n - 1 ∨ i.val + j.val = n)
  | _, _ => false

theorem completion_symm (swap : Bool) (n : Nat) (u v : HVertex n) :
    completion swap n u v = completion swap n v u := by
  cases u with
  | A i =>
      cases v with
      | A j => simp [completion, Or.comm]
      | C => rfl
      | B j => rfl
  | C =>
      cases v with
      | A i => rfl
      | C => rfl
      | B j => rfl
  | B i =>
      cases v with
      | A j => rfl
      | C => rfl
      | B j => simp [completion, Or.comm]

def bParent (swap : Bool) (n : Nat) (hn : 3 ≤ n) (i : Fin n) : Fin n :=
  if swap ∧ i.val = 0 then
    ⟨n - 2, by omega⟩
  else
    reverseIndex n i

theorem completion_A_B_later_eq_parent (n : Nat) (hn : 3 ≤ n)
    (swap : Bool) (i l : Fin n)
    (hle : l.val ≤ n - 1 - i.val)
    (hF : completion swap n (HVertex.A i) (HVertex.B l) = true) :
    l = bParent swap n hn i := by
  apply Fin.ext
  by_cases hs : swap
  · subst swap
    simp [completion] at hF
    unfold bParent
    by_cases hi0 : i.val = 0
    · simp [hi0, reverseIndex] at hF ⊢
      have := l.isLt
      omega
    · have hi1le : 1 ≤ i.val := by omega
      simp [hi0, reverseIndex] at hF ⊢
      have := l.isLt
      omega
  · have hsfalse : swap = false := by cases swap <;> simp_all
    subst swap
    simp [completion] at hF
    unfold bParent
    simp [reverseIndex] at hF ⊢
    omega

theorem completion_parent_clique (n : Nat) (hn : 3 ≤ n)
    (swap : Bool) (i : Fin n) (hnext : i.val + 1 < n) :
    completion swap n (HVertex.A ⟨i.val + 1, hnext⟩)
      (HVertex.B (bParent swap n hn i)) = true := by
  by_cases hs : swap
  · subst swap
    unfold completion bParent
    by_cases hi0 : i.val = 0
    · rw [if_pos (by simp [hi0])]
      simp [reverseIndex]
      omega
    · rw [if_neg (by simp [hi0])]
      simp [reverseIndex]
      have := i.isLt
      omega
  · unfold completion bParent
    rw [if_neg (by intro h; exact hs h.1)]
    simp [hs, reverseIndex]
    have := i.isLt
    omega

theorem completion_center_clique (n : Nat) (hn : 3 ≤ n) (swap : Bool) :
    completion swap n (HVertex.A ⟨n - 1, by omega⟩) (HVertex.B ⟨0, by omega⟩) = true := by
  unfold completion
  by_cases hs : swap <;> simp [hs]
  · have h1 : 2 ≤ n - 1 := by omega
    omega

theorem completion_B_A_later_eq_next (n : Nat) (swap : Bool)
    (i j l : Fin n)
    (hj : j.val = n - 1 - i.val)
    (hge : i.val + 1 ≤ l.val)
    (hF : completion swap n (HVertex.B j) (HVertex.A l) = true) :
    l.val = i.val + 1 := by
  by_cases hs : swap
  · subst swap
    simp [completion] at hF
    omega
  · have hsfalse : swap = false := by cases swap <;> simp_all
    subst swap
    simp [completion] at hF
    omega

theorem completion_A_A_later_eq_next (n : Nat) (swap : Bool)
    (i l : Fin n) (hgt : i.val < l.val)
    (hF : completion swap n (HVertex.A i) (HVertex.A l) = true) :
    l.val = i.val + 1 := by
  simp [completion] at hF
  omega

theorem completion_Bstep_clique (n : Nat) (hn : 3 ≤ n) (swap : Bool)
    (i j : Fin n) (hnext : i.val + 1 < n)
    (hj : j.val = n - 1 - i.val) :
    completion swap n (HVertex.A ⟨i.val + 1, hnext⟩)
      (HVertex.B ⟨j.val - 1, by omega⟩) = true := by
  unfold completion
  by_cases hs : swap
  · subst swap
    simp
    by_cases hi0 : i.val = 0
    · simp [hi0]
      omega
    · simp [hi0]
      omega
  · have hsfalse : swap = false := by cases swap <;> simp_all
    subst swap
    simp
    omega

theorem enumPair_injective (n : Nat) :
    ∀ i j : Fin (2 * n), enumPair n i = enumPair n j → i = j := by
  intro i j hij
  unfold enumPair at hij
  by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
  · simp only [hi, hj, if_true, HVertex.A.injEq] at hij
    have hv := congrArg Fin.val hij
    simp at hv
    apply Fin.ext
    omega
  · simp only [hi, hj, if_true, if_false] at hij
    cases hij
  · simp only [hi, hj, if_true, if_false] at hij
    cases hij
  · simp only [hi, hj, if_false, HVertex.B.injEq] at hij
    have hv := congrArg Fin.val hij
    simp [reverseIndex] at hv
    apply Fin.ext
    omega

theorem list_nodup_ofFn_of_injective {α : Type} :
    ∀ {m : Nat} (f : Fin m → α),
      (∀ i j, f i = f j → i = j) → (List.ofFn f).Nodup
  | 0, f, _ => by simp [List.ofFn_zero]
  | m + 1, f, hinj => by
      rw [List.ofFn_succ, List.nodup_cons]
      constructor
      · intro hmem
        rw [List.mem_ofFn] at hmem
        obtain ⟨j, hj⟩ := hmem
        have heq := hinj 0 j.succ (by simpa using hj.symm)
        have hv := congrArg Fin.val heq
        simp at hv
      · apply list_nodup_ofFn_of_injective (fun i => f i.succ)
        intro i j hij
        have heq := hinj i.succ j.succ hij
        apply Fin.ext
        have hv := congrArg Fin.val heq
        simp at hv
        omega

theorem goodOrder_nodup (n : Nat) : (goodOrder n).Nodup := by
  rw [goodOrder, List.nodup_cons]
  constructor
  · intro hm
    rw [List.mem_ofFn] at hm
    obtain ⟨k, hk⟩ := hm
    unfold enumPair at hk
    by_cases h : k.val % 2 = 0 <;> simp [h] at hk
  · exact list_nodup_ofFn_of_injective (enumPair n) (enumPair_injective n)

theorem goodOrder_covers (n : Nat) (v : HVertex n) : v ∈ goodOrder n := by
  rw [goodOrder]
  cases v with
  | C => simp
  | A i =>
      apply List.mem_cons_of_mem
      rw [List.mem_ofFn]
      let k : Fin (2 * n) := ⟨2 * i.val, by omega⟩
      refine ⟨k, ?_⟩
      unfold enumPair
      have hmod : k.val % 2 = 0 := by simp [k]
      simp [hmod]
      apply Fin.ext
      simp [k]
  | B j =>
      apply List.mem_cons_of_mem
      rw [List.mem_ofFn]
      let i := reverseIndex n j
      let k : Fin (2 * n) := ⟨2 * i.val + 1, by omega⟩
      refine ⟨k, ?_⟩
      unfold enumPair
      have hmod : k.val % 2 ≠ 0 := by simp [k]
      simp [hmod]
      apply Fin.ext
      simp [k, i, reverseIndex]
      try omega

inductive Walk {V : Type} (F : V → V → Bool) (B : V → Prop) :
    V → V → List V → Prop
  | base (x : V) (hx : B x) : Walk F B x x []
  | cons {x y z : V} {l : List V} (hx : B x) (hy : B y)
      (hxy : F x y = true) (htail : Walk F B y z l) :
      Walk F B x z (y :: l)

def AvoidResult {V : Type} (F : V → V → Bool) (B : V → Prop)
    (v x y : V) : Prop :=
  (x ≠ v → ∃ l', Walk F (fun q => B q ∧ q ≠ v) x y l') ∧
  (x = v → ∃ w l', B w ∧ w ≠ v ∧ F v w = true ∧
    Walk F (fun q => B q ∧ q ≠ v) w y l')

theorem walk_avoid_result {V : Type} {F : V → V → Bool} {B : V → Prop}
    {v : V}
    (hsym : ∀ a b, F a b = true → F b a = true)
    (hclique : ∀ a b, B a → B b → a ≠ v → b ≠ v →
      F v a = true → F v b = true → a ≠ b → F a b = true)
    {x y : V} {l : List V} (hw : Walk F B x y l) (hy : y ≠ v) :
    AvoidResult F B v x y := by
  induction hw with
  | base x hb =>
      refine ⟨?_, ?_⟩
      · intro hxv
        exact ⟨[], Walk.base x ⟨hb, hxv⟩⟩
      · intro hxv
        exact False.elim (hy hxv)
  | @cons a mid z l hba hbmid hbid htail ih =>
      obtain ⟨ih_path, ih_exit⟩ := ih hy
      refine ⟨?_, ?_⟩
      · intro hav
        by_cases hmid : mid = v
        · have hbidv : F a v = true := by simpa [hmid] using hbid
          obtain ⟨w, l', hbw, hwv, hvw, hpath⟩ := ih_exit hmid
          have hva := hsym a v hbidv
          by_cases haw : a = w
          · subst w
            exact ⟨l', hpath⟩
          · have hawe := hclique a w hba hbw hav hwv hva hvw haw
            exact ⟨w :: l', Walk.cons ⟨hba, hav⟩ ⟨hbw, hwv⟩ hawe hpath⟩
        · obtain ⟨l', hpath⟩ := ih_path hmid
          exact ⟨mid :: l', Walk.cons ⟨hba, hav⟩ ⟨hbmid, hmid⟩ hbid hpath⟩
      · intro hav
        by_cases hmid : mid = v
        · exact ih_exit hmid
        · obtain ⟨l', hpath⟩ := ih_path hmid
          have hvm : F v mid = true := by
            rw [← hav]
            exact hbid
          exact ⟨mid, l', hbmid, hmid, hvm, hpath⟩

theorem walk_append {V : Type} {F : V → V → Bool} {B : V → Prop}
    {x y z : V} {l₁ l₂ : List V}
    (h₁ : Walk F B x y l₁) (h₂ : Walk F B y z l₂) :
    ∃ l, Walk F B x z l := by
  induction h₁ with
  | base x hx => exact ⟨l₂, h₂⟩
  | cons hx hy hxy htail ih =>
      obtain ⟨l, h⟩ := ih h₂
      exact ⟨_, Walk.cons hx hy hxy h⟩

theorem walk_reverse {V : Type} {F : V → V → Bool} {B : V → Prop}
    (hsym : ∀ a b, F a b = true → F b a = true)
    {x y : V} {l : List V} (hw : Walk F B x y l) :
    ∃ l', Walk F B y x l' := by
  induction hw with
  | base x hx => exact ⟨[], Walk.base x hx⟩
  | @cons x mid z l hx hmid hxmid htail ih =>
      obtain ⟨l', hpath⟩ := ih
      have hedge : Walk F B mid x [x] :=
        Walk.cons hmid hx (hsym x mid hxmid) (Walk.base x hx)
      obtain ⟨l, h⟩ := walk_append hpath hedge
      exact ⟨l, h⟩

structure K4MinorOn {V : Type} (F : V → V → Bool) (S : V → Prop) where
  branch : Fin 4 → V → Prop
  root : Fin 4 → V
  subset : ∀ i x, branch i x → S x
  root_mem : ∀ i, branch i (root i)
  disjoint : ∀ i j, i ≠ j → ∀ x, branch i x → branch j x → False
  connected : ∀ i x, branch i x → ∃ l, Walk F (branch i) (root i) x l
  adjacent : ∀ i j, i ≠ j →
    ∃ x y, branch i x ∧ branch j y ∧ F x y = true

theorem bag2_mem_three_false {V : Type} (p : Bag2 V) {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : p.Mem a) (hb : p.Mem b) (hc : p.Mem c) : False := by
  cases p with
  | zero => simp [Bag2.Mem] at ha
  | one x =>
      simp [Bag2.Mem] at ha hb hc
      simp_all
  | two x y =>
      simp [Bag2.Mem] at ha hb hc
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        rcases hc with rfl | rfl <;> simp_all

theorem fin4_other_three (k : Fin 4) :
    ∃ i j l : Fin 4, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
      i ≠ k ∧ j ≠ k ∧ l ≠ k := by
  match h : k.val with
  | 0 =>
      refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro heq; have hv := congrArg Fin.val heq; simp at hv; try omega)
  | 1 =>
      refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro heq; have hv := congrArg Fin.val heq; simp at hv; try omega)
  | 2 =>
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨3, by omega⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro heq; have hv := congrArg Fin.val heq; simp at hv; try omega)
  | n + 3 =>
      have hk : k.val = 3 := by omega
      refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
        ?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals (intro heq; have hv := congrArg Fin.val heq; simp at hv; try omega)

theorem fin4_elim {motive : Fin 4 → Prop}
    (h0 : motive 0) (h1 : motive 1) (h2 : motive 2) (h3 : motive 3) :
    ∀ r : Fin 4, motive r := by
  intro r
  match h : r.val with
  | 0 =>
      have hr : r = 0 := Fin.ext (by simpa using h)
      rw [hr]
      exact h0
  | 1 =>
      have hr : r = 1 := Fin.ext (by simpa using h)
      rw [hr]
      exact h1
  | 2 =>
      have hr : r = 2 := Fin.ext (by simpa using h)
      rw [hr]
      exact h2
  | 3 =>
      have hr : r = 3 := Fin.ext (by simpa using h)
      rw [hr]
      exact h3
  | n + 4 =>
      have := r.isLt
      omega

theorem fin4_adjacent_of_pairs {V : Type} {F : V → V → Bool}
    (hsym : ∀ a b, F a b = true → F b a = true)
    {B : Fin 4 → V → Prop}
    (h01 : ∃ x y, B 0 x ∧ B 1 y ∧ F x y = true)
    (h02 : ∃ x y, B 0 x ∧ B 2 y ∧ F x y = true)
    (h03 : ∃ x y, B 0 x ∧ B 3 y ∧ F x y = true)
    (h12 : ∃ x y, B 1 x ∧ B 2 y ∧ F x y = true)
    (h13 : ∃ x y, B 1 x ∧ B 3 y ∧ F x y = true)
    (h23 : ∃ x y, B 2 x ∧ B 3 y ∧ F x y = true) :
    ∀ i j : Fin 4, i ≠ j →
      ∃ x y, B i x ∧ B j y ∧ F x y = true := by
  have ordered : ∀ i j : Fin 4, i.val < j.val →
      ∃ x y, B i x ∧ B j y ∧ F x y = true := by
    intro i j hij
    revert hij
    revert j
    refine fin4_elim (motive := fun i => ∀ j, i.val < j.val →
      ∃ x y, B i x ∧ B j y ∧ F x y = true) ?_ ?_ ?_ ?_ i
    · intro j hij
      match h : j.val with
      | 0 => omega
      | 1 =>
          have hj : j = 1 := Fin.ext (by simpa using h)
          rw [hj]; exact h01
      | 2 =>
          have hj : j = 2 := Fin.ext (by simpa using h)
          rw [hj]; exact h02
      | 3 =>
          have hj : j = 3 := Fin.ext (by simpa using h)
          rw [hj]; exact h03
      | n + 4 => have := j.isLt; omega
    · intro j hij
      match h : j.val with
      | 0 => omega
      | 1 => omega
      | 2 =>
          have hj : j = 2 := Fin.ext (by simpa using h)
          rw [hj]; exact h12
      | 3 =>
          have hj : j = 3 := Fin.ext (by simpa using h)
          rw [hj]; exact h13
      | n + 4 => have := j.isLt; omega
    · intro j hij
      match h : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 =>
          have hj : j = 3 := Fin.ext (by simpa using h)
          rw [hj]; exact h23
      | n + 4 => have := j.isLt; omega
    · intro j hij
      match h : j.val with
      | 0 => omega
      | 1 => omega
      | 2 => omega
      | 3 => omega
      | n + 4 => have := j.isLt; omega
  intro i j hij
  have hv : i.val ≠ j.val := by
    intro h
    exact hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · exact ordered i j hlt
  · have hgt : j.val < i.val := by omega
    obtain ⟨x, y, hx, hy, hedge⟩ := ordered j i hgt
    exact ⟨y, x, hy, hx, hsym x y hedge⟩

theorem walk_mono {V : Type} {E F : V → V → Bool}
    (hEF : ∀ a b, E a b = true → F a b = true)
    {B : V → Prop} {x y : V} {l : List V} (hw : Walk E B x y l) :
    Walk F B x y l := by
  induction hw with
  | base x hx => exact Walk.base x hx
  | cons hx hy hxy htail ih =>
      exact Walk.cons hx hy (hEF _ _ hxy) ih

theorem walk_restrict_not_mem {V : Type} {F : V → V → Bool} {B : V → Prop}
    {v : V} (hv : ¬B v) {x y : V} {l : List V}
    (hw : Walk F B x y l) :
    Walk F (fun q => B q ∧ q ≠ v) x y l := by
  induction hw with
  | base x hx => exact Walk.base x ⟨hx, fun h => hv (h ▸ hx)⟩
  | cons hx hy hxy htail ih =>
      exact Walk.cons ⟨hx, fun h => hv (h ▸ hx)⟩
        ⟨hy, fun h => hv (h ▸ hy)⟩ hxy ih

theorem walk_weaken {V : Type} {F : V → V → Bool} {B C : V → Prop}
    (hBC : ∀ x, B x → C x) {x y : V} {l : List V}
    (hw : Walk F B x y l) : Walk F C x y l := by
  induction hw with
  | base x hx => exact Walk.base x (hBC x hx)
  | cons hx hy hxy htail ih =>
      exact Walk.cons (hBC _ hx) (hBC _ hy) hxy ih

def ASegment (n : Nat) (lo hi : Nat) : HVertex n → Prop
  | .A i => lo ≤ i.val ∧ i.val ≤ hi
  | _ => False

def BSegment (n : Nat) (lo hi : Nat) : HVertex n → Prop
  | .B i => lo ≤ i.val ∧ i.val ≤ hi
  | _ => False

theorem A_segment_up (n : Nat) (σ : Perm n) {s t : Fin n}
    (hst : s.val ≤ t.val) :
    ∃ l, Walk (hEdge n σ) (ASegment n s.val t.val)
      (HVertex.A s) (HVertex.A t) l := by
  by_cases heq : s.val = t.val
  · have st : s = t := Fin.ext heq
    subst t
    exact ⟨[], Walk.base _ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · let s' : Fin n := ⟨s.val + 1, by omega⟩
    have hst' : s'.val ≤ t.val := by
      have hs1 : s'.val = s.val + 1 := rfl
      omega
    have hs'lo : s.val ≤ s'.val := by
      have hs1 : s'.val = s.val + 1 := rfl
      omega
    obtain ⟨l, hwalk⟩ := A_segment_up n σ (s := s') (t := t) hst'
    have htail := walk_weaken
      (F := hEdge n σ)
      (B := ASegment n s'.val t.val)
      (C := ASegment n s.val t.val)
      (by
        intro x hx
        cases x with
        | A i =>
            have hx' : s.val + 1 ≤ i.val := hx.1
            exact ⟨by omega, hx.2⟩
        | C => exact False.elim hx
        | B i => exact False.elim hx)
      hwalk
    have hedge : hEdge n σ (HVertex.A s) (HVertex.A s') = true := by
      simp [hEdge, s']
    exact ⟨HVertex.A s' :: l,
      Walk.cons (x := HVertex.A s) (y := HVertex.A s') (z := HVertex.A t) (l := l)
        ⟨Nat.le_refl _, hst⟩ ⟨hs'lo, hst'⟩ hedge htail⟩
termination_by t.val - s.val
decreasing_by simp [s']; omega

theorem B_segment_up (n : Nat) (σ : Perm n) {s t : Fin n}
    (hst : s.val ≤ t.val) :
    ∃ l, Walk (hEdge n σ) (BSegment n s.val t.val)
      (HVertex.B s) (HVertex.B t) l := by
  by_cases heq : s.val = t.val
  · have st : s = t := Fin.ext heq
    subst t
    exact ⟨[], Walk.base _ ⟨Nat.le_refl _, Nat.le_refl _⟩⟩
  · let s' : Fin n := ⟨s.val + 1, by omega⟩
    have hst' : s'.val ≤ t.val := by
      have hs1 : s'.val = s.val + 1 := rfl
      omega
    have hs'lo : s.val ≤ s'.val := by
      have hs1 : s'.val = s.val + 1 := rfl
      omega
    obtain ⟨l, hwalk⟩ := B_segment_up n σ (s := s') (t := t) hst'
    have htail := walk_weaken
      (F := hEdge n σ)
      (B := BSegment n s'.val t.val)
      (C := BSegment n s.val t.val)
      (by
        intro x hx
        cases x with
        | B i =>
            have hx' : s.val + 1 ≤ i.val := hx.1
            exact ⟨by omega, hx.2⟩
        | C => exact False.elim hx
        | A i => exact False.elim hx)
      hwalk
    have hedge : hEdge n σ (HVertex.B s) (HVertex.B s') = true := by
      simp [hEdge, s']
    exact ⟨HVertex.B s' :: l,
      Walk.cons (x := HVertex.B s) (y := HVertex.B s') (z := HVertex.B t) (l := l)
        ⟨Nat.le_refl _, hst⟩ ⟨hs'lo, hst'⟩ hedge htail⟩
termination_by t.val - s.val
decreasing_by simp [s']; omega

theorem A_segment_between (n : Nat) (σ : Perm n) (s t : Fin n) :
    ∃ l, Walk (hEdge n σ)
      (ASegment n (min s.val t.val) (max s.val t.val))
      (HVertex.A s) (HVertex.A t) l := by
  by_cases hst : s.val ≤ t.val
  · have hmin : min s.val t.val = s.val := Nat.min_eq_left hst
    have hmax : max s.val t.val = t.val := Nat.max_eq_right hst
    obtain ⟨l, hw⟩ := A_segment_up n σ hst
    rw [hmin, hmax]
    exact ⟨l, hw⟩
  · have hts : t.val ≤ s.val := by omega
    have hmin : min s.val t.val = t.val := Nat.min_eq_right hts
    have hmax : max s.val t.val = s.val := Nat.max_eq_left hts
    obtain ⟨l, hw⟩ := A_segment_up n σ (s := t) (t := s) hts
    obtain ⟨l', hw'⟩ := walk_reverse (hEdge_symm_imp n σ) hw
    rw [hmin, hmax]
    exact ⟨l', hw'⟩

theorem B_segment_between (n : Nat) (σ : Perm n) (s t : Fin n) :
    ∃ l, Walk (hEdge n σ)
      (BSegment n (min s.val t.val) (max s.val t.val))
      (HVertex.B s) (HVertex.B t) l := by
  by_cases hst : s.val ≤ t.val
  · have hmin : min s.val t.val = s.val := Nat.min_eq_left hst
    have hmax : max s.val t.val = t.val := Nat.max_eq_right hst
    obtain ⟨l, hw⟩ := B_segment_up n σ hst
    rw [hmin, hmax]
    exact ⟨l, hw⟩
  · have hts : t.val ≤ s.val := by omega
    have hmin : min s.val t.val = t.val := Nat.min_eq_right hts
    have hmax : max s.val t.val = s.val := Nat.max_eq_left hts
    obtain ⟨l, hw⟩ := B_segment_up n σ (s := t) (t := s) hts
    obtain ⟨l', hw'⟩ := walk_reverse (hEdge_symm_imp n σ) hw
    rw [hmin, hmax]
    exact ⟨l', hw'⟩

def k4MinorOn_mono {V : Type} {E F : V → V → Bool} {S : V → Prop}
    (hEF : ∀ a b, E a b = true → F a b = true)
    (hm : K4MinorOn E S) : K4MinorOn F S where
  branch := hm.branch
  root := hm.root
  subset := hm.subset
  root_mem := hm.root_mem
  disjoint := hm.disjoint
  connected := by
    intro i x hx
    obtain ⟨l, hw⟩ := hm.connected i x hx
    exact ⟨l, walk_mono hEF hw⟩
  adjacent := by
    intro i j hij
    obtain ⟨x, y, hx, hy, hxy⟩ := hm.adjacent i j hij
    exact ⟨x, y, hx, hy, hEF _ _ hxy⟩

theorem k4_remove_step {V : Type} {F : V → V → Bool} {v : V} {rest : List V}
    (hsym : ∀ a b, F a b = true → F b a = true)
    (p : Bag2 V)
    (hcov : ∀ u, u ∈ rest → F v u = true → p.Mem u)
    (hclique : ∀ a b, p.Mem a → p.Mem b → a ≠ b → F a b = true)
    (hm : K4MinorOn F (fun x => x = v ∨ x ∈ rest)) :
    Nonempty (K4MinorOn F (fun x => x ∈ rest)) := by
  let B := hm.branch
  by_cases hcontains : ∃ k, B k v
  · obtain ⟨k, hkv⟩ := hcontains
    have hnotOther : ∀ i, i ≠ k → ¬B i v := by
      intro i hik hiv
      exact hm.disjoint i k hik v hiv hkv
    have inRest : ∀ x, B k x → x ≠ v → x ∈ rest := by
      intro x hx hxv
      rcases hm.subset k x hx with hxv' | hxr
      · exact False.elim (hxv hxv')
      · exact hxr
    have neighborClique :
        ∀ a b, B k a → B k b → a ≠ v → b ≠ v →
          F v a = true → F v b = true → a ≠ b → F a b = true := by
      intro a b hka hkb hav hbv hva hvb hab
      exact hclique a b (hcov a (inRest a hka hav) hva)
        (hcov b (inRest b hkb hbv) hvb) hab
    have hother : ∃ u, B k u ∧ u ≠ v := by
      by_cases hex : ∃ u, B k u ∧ u ≠ v
      · exact hex
      apply False.elim
      obtain ⟨i, j, l, hij, hil, hjl, hik, hjk, hlk⟩ :=
        fin4_other_three k
      have getBranch : ∀ q, q ≠ k →
          ∃ y, B q y ∧ y ≠ v ∧ y ∈ rest ∧ F v y = true := by
        intro q hqk
        obtain ⟨x, y, hkx, hqy, hxy⟩ := hm.adjacent k q hqk.symm
        have hxv : x = v := by
          by_cases hxev : x = v
          · exact hxev
          · exact False.elim (hex ⟨x, hkx, hxev⟩)
        have hyv : y ≠ v := by
          intro hyev
          exact hm.disjoint q k hqk v (by simpa [hyev] using hqy) hkv
        have hyrest : y ∈ rest := by
          rcases hm.subset q y hqy with hyv' | hyr
          · exact False.elim (hyv hyv')
          · exact hyr
        refine ⟨y, hqy, hyv, hyrest, ?_⟩
        rw [← hxv]
        exact hxy
      obtain ⟨yi, hyiB, hyiv, hyir, hvyi⟩ := getBranch i hik
      obtain ⟨yj, hyjB, hyjv, hyjr, hvyj⟩ := getBranch j hjk
      obtain ⟨yl, hylB, hylv, hylr, hvyl⟩ := getBranch l hlk
      have hyij : yi ≠ yj := by
        intro h
        exact hm.disjoint i j hij yi hyiB (by simpa [h] using hyjB)
      have hyil : yi ≠ yl := by
        intro h
        exact hm.disjoint i l hil yi hyiB (by simpa [h] using hylB)
      have hyjl : yj ≠ yl := by
        intro h
        exact hm.disjoint j l hjl yj hyjB (by simpa [h] using hylB)
      exact bag2_mem_three_false p hyij hyil hyjl
        (hcov yi hyir hvyi) (hcov yj hyjr hvyj) (hcov yl hylr hvyl)
    obtain ⟨u0, hku0, hu0v⟩ := hother
    obtain ⟨lrV, hrootV⟩ := hm.connected k v hkv
    obtain ⟨lrU, hrootU⟩ := hm.connected k u0 hku0
    obtain ⟨lrV', hVroot⟩ := walk_reverse hsym hrootV
    obtain ⟨lVU, hVU⟩ := walk_append hVroot hrootU
    obtain ⟨_, hexit⟩ := walk_avoid_result hsym neighborClique hVU hu0v
    obtain ⟨a, la, hka, hav, hva, hpa0⟩ := hexit rfl
    have haRest : a ∈ rest := inRest a hka hav
    have haMem : p.Mem a := hcov a haRest hva
    let root' : Fin 4 → V := fun i => if i = k then a else hm.root i
    have root_notV : ∀ i, i ≠ k → hm.root i ≠ v := by
      intro i hik hrv
      have h0 : B i (hm.root i) := hm.root_mem i
      have hiv : B i v := hrv ▸ h0
      exact hm.disjoint k i hik.symm v hkv hiv
    have walkFromV : ∀ x, B k x → ∃ l, Walk F (B k) v x l := by
      intro x hkx
      obtain ⟨lrVx, hrootVx⟩ := hm.connected k v hkv
      obtain ⟨lrVx', hVxRoot⟩ := walk_reverse hsym hrootVx
      obtain ⟨lrx, hrootx⟩ := hm.connected k x hkx
      obtain ⟨l, hwalk⟩ := walk_append hVxRoot hrootx
      exact ⟨l, hwalk⟩
    refine ⟨{
      branch := fun i x =>
        if i = k then B i x ∧ x ≠ v else B i x
      root := root'
      subset := ?_
      root_mem := ?_
      disjoint := ?_
      connected := ?_
      adjacent := ?_
    }⟩
    · intro i x hx
      by_cases hik : i = k
      · subst i
        simp only [if_pos rfl] at hx
        exact inRest x hx.1 hx.2
      · simp only [if_neg hik] at hx
        rcases hm.subset i x hx with hxv | hxr
        · exact False.elim (hnotOther i hik (hxv ▸ hx))
        · exact hxr
    · intro i
      by_cases hik : i = k
      · subst i
        simp only [if_pos rfl, root']
        exact ⟨hka, hav⟩
      · simp only [if_neg hik, root']
        exact hm.root_mem i
    · intro i j hij x hix hjx
      by_cases hik : i = k
      · subst i
        simp only [if_pos rfl] at hix
        by_cases hjk : j = k
        · exact hij hjk.symm
        simp only [if_neg hjk] at hjx
        exact hm.disjoint k j hij x hix.1 hjx
      · simp only [if_neg hik] at hix
        by_cases hjk : j = k
        · subst j
          simp only [if_pos rfl] at hjx
          exact hm.disjoint i k hij x hix hjx.1
        · simp only [if_neg hjk] at hjx
          exact hm.disjoint i j hij x hix hjx
    · intro i x hx
      by_cases hik : i = k
      · subst i
        simp only [if_pos rfl, root'] at hx ⊢
        obtain ⟨walkvx, hwalkvx⟩ := walkFromV x hx.1
        obtain ⟨_, hexitX⟩ := walk_avoid_result hsym neighborClique hwalkvx hx.2
        obtain ⟨w, lw, hkw, hwv, hvw, hpw⟩ := hexitX rfl
        by_cases haw : a = w
        · subst w
          exact ⟨lw, hpw⟩
        · have hawe := neighborClique a w hka hkw hav hwv hva hvw haw
          exact ⟨w :: lw, Walk.cons ⟨hka, hav⟩ ⟨hkw, hwv⟩ hawe hpw⟩
      · simp only [if_neg hik, root'] at hx ⊢
        obtain ⟨l, hwalk⟩ := hm.connected i x hx
        exact ⟨l, hwalk⟩
    · intro i j hij
      have adjToK : ∀ q, q ≠ k →
          ∃ a' x', B k a' ∧ a' ≠ v ∧ B q x' ∧ F a' x' = true := by
        intro q hqk
        obtain ⟨x, y, hkx, hqy, hxy⟩ := hm.adjacent k q (fun h => hqk h.symm)
        by_cases hxv : x = v
        · subst x
          have hyv : y ≠ v := by
            intro hyv
            apply hm.disjoint k q (fun h => hqk h.symm) v hkv
            rw [hyv] at hqy
            exact hqy
          have hyrest : y ∈ rest := by
            rcases hm.subset q y hqy with hyv' | hyr
            · exact False.elim (hyv hyv')
            · exact hyr
          have hyMem := hcov y hyrest hxy
          have hay : a ≠ y := by
            intro hay
            apply hm.disjoint k q (fun h => hqk h.symm) a hka
            rw [hay]
            exact hqy
          have hayEdge := hclique a y haMem hyMem hay
          exact ⟨a, y, hka, hav, hqy, hayEdge⟩
        · have hyv : y ≠ v := by
            intro hyv
            apply hm.disjoint k q (fun h => hqk h.symm) v hkv
            rw [hyv] at hqy
            exact hqy
          exact ⟨x, y, hkx, hxv, hqy, hxy⟩
      by_cases hik : i = k
      · subst i
        obtain ⟨a', x', haB, haV, hxB, hedge⟩ := adjToK j hij.symm
        refine ⟨a', x', ?_, ?_, hedge⟩
        · rw [if_pos rfl]
          exact ⟨haB, haV⟩
        · rw [if_neg hij.symm]
          exact hxB
      · by_cases hjk : j = k
        · subst j
          obtain ⟨a', x', haB, haV, hxB, hedge⟩ := adjToK i hij
          refine ⟨x', a', ?_, ?_, hsym a' x' hedge⟩
          · rw [if_neg hik]
            exact hxB
          · rw [if_pos rfl]
            exact ⟨haB, haV⟩
        · obtain ⟨x, y, hix, hjy, hxy⟩ := hm.adjacent i j hij
          refine ⟨x, y, ?_, ?_, hxy⟩
          · simp only [if_neg hik]; exact hix
          · simp only [if_neg hjk]; exact hjy
  · refine ⟨{
      branch := hm.branch
      root := hm.root
      subset := ?_
      root_mem := hm.root_mem
      disjoint := hm.disjoint
      connected := hm.connected
      adjacent := hm.adjacent
    }⟩
    intro i x hx
    rcases hm.subset i x hx with hxv | hxr
    · exact False.elim (hcontains ⟨i, hxv ▸ hx⟩)
    · exact hxr

theorem no_k4_of_simplicial {V : Type} (F : V → V → Bool)
    (hsym : ∀ a b, F a b = true → F b a = true) :
    ∀ order : List V, order.Nodup → SimplicialElim F order →
    K4MinorOn F (fun x => x ∈ order) → False := by
  intro order
  induction order with
  | nil =>
      intro _ _ hm
      exact List.not_mem_nil (hm.subset 0 (hm.root 0) (hm.root_mem 0))
  | cons v rest ih =>
      intro hnod hsim hm
      let hr := List.nodup_cons.mp hnod
      let hs := hsim
      let hmBig : K4MinorOn F (fun x => x = v ∨ x ∈ rest) := {
        branch := hm.branch
        root := hm.root
        subset := by
          intro i x hx
          exact List.mem_cons.mp (hm.subset i x hx)
        root_mem := hm.root_mem
        disjoint := hm.disjoint
        connected := hm.connected
        adjacent := hm.adjacent
      }
      let hmStep := k4_remove_step hsym hs.choose hs.choose_spec.1
        hs.choose_spec.2.1 hmBig
      obtain ⟨hmRest⟩ := hmStep
      exact ih hr.2 hs.choose_spec.2.2 hmRest

theorem k4_minor_not_twLE2 {n : Nat} {σ : Perm n}
    (hminor : K4MinorOn (hEdge n σ) (fun _ => True)) :
    ¬TwLE2 n σ := by
  rintro ⟨F, hEF, hsym, order, hnod, hcover, hsim⟩
  have hminorF := k4MinorOn_mono hEF hminor
  have hminorOrder : K4MinorOn F (fun x => x ∈ order) := {
    branch := hminorF.branch
    root := hminorF.root
    subset := by intro i x _; exact hcover x
    root_mem := hminorF.root_mem
    disjoint := hminorF.disjoint
    connected := hminorF.connected
    adjacent := hminorF.adjacent
  }
  exact no_k4_of_simplicial F hsym order hnod hsim hminorOrder

theorem simplicial_suffix (n : Nat) (hn : 3 ≤ n) (swap : Bool) :
    ∀ r (hr : r ≤ 2 * n),
      SimplicialElim (completion swap n) (enumSuffix n r hr) := by
  intro r
  induction r with
  | zero =>
      intro hr
      rw [enumSuffix_zero]
      trivial
  | succ r ih =>
      intro hr
      rw [enumSuffix_succ]
      let pos : Fin (2 * n) := ⟨2 * n - (r + 1), by omega⟩
      have hrec := ih (by omega)
      have later : ∀ u, u ∈ enumSuffix n r (by omega) →
          ∃ idx : Fin (2 * n), enumPair n idx = u ∧ pos.val < idx.val := by
        intro u hu
        rw [enumSuffix, List.mem_ofFn] at hu
        obtain ⟨j, hj⟩ := hu
        let idx : Fin (2 * n) := ⟨2 * n - r + j.val, by omega⟩
        refine ⟨idx, hj, ?_⟩
        simp [idx, pos]
        omega
      by_cases hp : pos.val % 2 = 0
      · let i : Fin n := ⟨pos.val / 2, by omega⟩
        have hpos2 : pos.val = 2 * i.val := by
          simp [i]
          omega
        have hcur : enumPair n pos = HVertex.A i := by
          unfold enumPair
          simp [hp, i]
        rw [hcur]
        by_cases hnext : i.val + 1 < n
        · let inext : Fin n := ⟨i.val + 1, hnext⟩
          refine ⟨Bag2.two (HVertex.A inext) (HVertex.B (bParent swap n hn i)), ?_, ?_, hrec⟩
          · intro u hu hF
            obtain ⟨idx, hEq, hGt⟩ := later u hu
            cases u with
            | C => exact False.elim ((enumPair_not_C n idx) hEq)
            | A l =>
                have ha := enumPair_eq_A hEq
                have hgt : i.val < l.val := by omega
                have hnextl := completion_A_A_later_eq_next n swap i l hgt hF
                simp [Bag2.Mem]
                apply Fin.ext
                simp [inext]
                omega
            | B l =>
                have hb := enumPair_eq_B hEq
                have hle : l.val ≤ n - 1 - i.val := by omega
                have hlp := completion_A_B_later_eq_parent n hn swap i l hle hF
                simp [Bag2.Mem]
                rw [hlp]
          · intro a b ha hb hab
            simp [Bag2.Mem] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact False.elim (hab rfl)
            · exact completion_parent_clique n hn swap i hnext
            · rw [completion_symm]
              exact completion_parent_clique n hn swap i hnext
            · exact False.elim (hab rfl)
        · have hilast : i.val = n - 1 := by
            have := i.isLt
            omega
          refine ⟨Bag2.one (HVertex.B (bParent swap n hn i)), ?_, ?_, hrec⟩
          · intro u hu hF
            obtain ⟨idx, hEq, hGt⟩ := later u hu
            cases u with
            | C => exact False.elim ((enumPair_not_C n idx) hEq)
            | A l =>
                have ha := enumPair_eq_A hEq
                have := l.isLt
                omega
            | B l =>
                have hb := enumPair_eq_B hEq
                have hle : l.val ≤ n - 1 - i.val := by omega
                have hlp := completion_A_B_later_eq_parent n hn swap i l hle hF
                simp [Bag2.Mem]
                rw [hlp]
          · intro a b ha hb hab
            simp [Bag2.Mem] at ha hb
            rcases ha with rfl
            rcases hb with rfl
            exact False.elim (hab rfl)
      · let i : Fin n := ⟨pos.val / 2, by omega⟩
        have hpos2 : pos.val = 2 * i.val + 1 := by
          simp [i]
          omega
        let j : Fin n := reverseIndex n i
        have hcur : enumPair n pos = HVertex.B j := by
          unfold enumPair
          simp [hp, i, j]
        rw [hcur]
        have hj : j.val = n - 1 - i.val := rfl
        by_cases hjpos : j.val = 0
        · have hin : i.val = n - 1 := by omega
          refine ⟨Bag2.zero, ?_, ?_, hrec⟩
          · intro u hu hF
            obtain ⟨idx, hEq, hGt⟩ := later u hu
            cases u with
            | C => exact False.elim ((enumPair_not_C n idx) hEq)
            | A l =>
                have ha := enumPair_eq_A hEq
                have := l.isLt
                omega
            | B l =>
                have hb := enumPair_eq_B hEq
                omega
          · intro a b ha _ _
            simp [Bag2.Mem] at ha
        · have hjne : 0 < j.val := by omega
          let prev : Fin n := ⟨j.val - 1, by omega⟩
          have hin : i.val + 1 < n := by omega
          let inext : Fin n := ⟨i.val + 1, hin⟩
          refine ⟨Bag2.two (HVertex.A inext) (HVertex.B prev), ?_, ?_, hrec⟩
          · intro u hu hF
            obtain ⟨idx, hEq, hGt⟩ := later u hu
            cases u with
            | C => exact False.elim ((enumPair_not_C n idx) hEq)
            | A l =>
                have ha := enumPair_eq_A hEq
                have hge : i.val + 1 ≤ l.val := by omega
                have hnextl := completion_B_A_later_eq_next n swap i j l hj hge hF
                simp [Bag2.Mem]
                apply Fin.ext
                simp [inext]
                omega
            | B l =>
                have hb := enumPair_eq_B hEq
                simp [completion] at hF
                simp [Bag2.Mem]
                apply Fin.ext
                simp [prev]
                omega
          · intro a b ha hb hab
            simp [Bag2.Mem] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact False.elim (hab rfl)
            · exact completion_Bstep_clique n hn swap i j hin hj
            · rw [completion_symm]
              exact completion_Bstep_clique n hn swap i j hin hj
            · exact False.elim (hab rfl)

theorem simplicial_goodOrder (n : Nat) (hn : 3 ≤ n) (swap : Bool) :
    SimplicialElim (completion swap n) (goodOrder n) := by
  have hfull : enumSuffix n (2 * n) (by omega) = List.ofFn (enumPair n) := by
    unfold enumSuffix
    congr
    funext j
    congr 1
    apply Fin.ext
    simp
  unfold goodOrder
  rw [← hfull]
  refine ⟨Bag2.two (HVertex.A ⟨n - 1, by omega⟩) (HVertex.B ⟨0, by omega⟩), ?_, ?_, ?_⟩
  · intro u hu hF
    rw [enumSuffix, List.mem_ofFn] at hu
    obtain ⟨k, hk⟩ := hu
    cases u with
    | C => exact False.elim ((enumPair_not_C n _) hk)
    | A l =>
        simp [completion] at hF
        simp [Bag2.Mem]
        apply Fin.ext
        simp
        omega
    | B l =>
        simp [completion] at hF
        simp [Bag2.Mem]
        apply Fin.ext
        simp
        omega
  · intro a b ha hb hab
    simp [Bag2.Mem] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hab rfl)
    · exact completion_center_clique n hn swap
    · rw [completion_symm]
      exact completion_center_clique n hn swap
    · exact False.elim (hab rfl)
  · exact simplicial_suffix n hn swap (2 * n) (by omega)

theorem hEdge_le_completion_reverse (n : Nat) :
    ∀ u v : HVertex n,
      hEdge n (reversePerm n) u v = true →
        completion false n u v = true := by
  have hmatch : ∀ i j : Fin n, reverseIndex n i = j →
      completion false n (HVertex.A i) (HVertex.B j) = true := by
    intro i j hij
    simp [completion]
    have hv := congrArg Fin.val hij
    simp [reverseIndex] at hv
    omega
  intro u v h
  cases u with
  | C =>
      cases v with
      | C => simp [hEdge] at h
      | A j => simpa [hEdge, completion] using h
      | B j => simpa [hEdge, completion] using h
  | A i =>
      cases v with
      | C => simpa [hEdge, completion] using h
      | A j => simpa [hEdge, completion, Or.comm] using h
      | B j =>
          simp [hEdge, reversePerm, reverseMap] at h
          exact hmatch i j (by simpa [reverseIndex] using h)
  | B i =>
      cases v with
      | C => simpa [hEdge, completion] using h
      | B j => simpa [hEdge, completion, Or.comm] using h
      | A j =>
          simp [hEdge, reversePerm, reverseMap] at h
          rw [completion_symm]
          exact hmatch j i (by simpa [reverseIndex] using h)

theorem hEdge_le_completion_swap (n : Nat) (hn : 3 ≤ n) :
    ∀ u v : HVertex n,
      hEdge n (swapFirstPerm n hn) u v = true →
        completion true n u v = true := by
  have hmatch : ∀ i j : Fin n,
      (if i.val = 0 then (⟨n - 2, by omega⟩ : Fin n)
       else if i.val = 1 then (⟨n - 1, by omega⟩ : Fin n)
       else ⟨n - 1 - i.val, by omega⟩) = j →
      completion true n (HVertex.A i) (HVertex.B j) = true := by
    intro i j hij
    simp [completion]
    by_cases h0 : i.val = 0
    · have hj := congrArg Fin.val (by simpa [h0] using hij)
      simp at hj
      have h1 : i.val ≠ 1 := by omega
      simp [h0, h1, hj]
      try omega
    · by_cases h1 : i.val = 1
      · have hj := congrArg Fin.val (by simpa [h0, h1] using hij)
        simp at hj
        simp [h0, h1, hj]
        try omega
      · have hge : 2 ≤ i.val := by omega
        have hj := congrArg Fin.val (by simpa [h0, h1] using hij)
        simp at hj
        simp [h0, h1, hge, hj]
        try omega
  intro u v h
  cases u with
  | C =>
      cases v with
      | C => simp [hEdge] at h
      | A j => simpa [hEdge, completion] using h
      | B j => simpa [hEdge, completion] using h
  | A i =>
      cases v with
      | C => simpa [hEdge, completion] using h
      | A j => simpa [hEdge, completion, Or.comm] using h
      | B j =>
          simp [hEdge, swapFirstPerm] at h
          exact hmatch i j h
  | B i =>
      cases v with
      | C => simpa [hEdge, completion] using h
      | B j => simpa [hEdge, completion, Or.comm] using h
      | A j =>
          simp [hEdge, swapFirstPerm] at h
          rw [completion_symm]
          exact hmatch j i h

theorem completion_symm_imp (swap : Bool) (n : Nat) (u v : HVertex n)
    (h : completion swap n u v = true) :
    completion swap n v u = true := by
  rw [← completion_symm]
  exact h

theorem twLE2_reverse (n : Nat) (hn : 3 ≤ n) :
    TwLE2 n (reversePerm n) := by
  refine ⟨completion false n, hEdge_le_completion_reverse n,
    completion_symm_imp false n, goodOrder n, goodOrder_nodup n,
    goodOrder_covers n, simplicial_goodOrder n hn false⟩

theorem twLE2_swapFirst (n : Nat) (hn : 3 ≤ n) :
    TwLE2 n (swapFirstPerm n hn) := by
  refine ⟨completion true n, hEdge_le_completion_swap n hn,
    completion_symm_imp true n, goodOrder n, goodOrder_nodup n,
    goodOrder_covers n, simplicial_goodOrder n hn true⟩

def k4Minor_X (n : Nat) (hn : 3 ≤ n) (σ : Perm n)
    (j k p q a b c : Fin n)
    (hjk : j < k)
    (hpj : p.val ≤ j.val) (hqj : q.val ≤ j.val)
    (hpa : σ p = a) (hqb : σ q = b) (hkc : σ k = c)
    (hab : a < b) (hbc : b < c) :
    K4MinorOn (hEdge n σ) (fun _ => True) := by
  have hkn : k.val < n := k.isLt
  have hjltk : j.val < k.val := hjk
  have hjn : j.val + 1 < n := by omega
  have habn : a.val < b.val := hab
  have hbcn : b.val < c.val := hbc
  have han : a.val < n := a.isLt
  let tag : HVertex n → Fin 4 := fun x =>
    match x with
    | .A t => if t.val ≤ j.val then 0 else 1
    | .C => 1
    | .B t => if t.val ≤ a.val then 2 else if t.val ≤ b.val then 3 else 1
  let branch : Fin 4 → HVertex n → Prop := fun r x => tag x = r
  let root : Fin 4 → HVertex n := fun r =>
    match r.val with
    | 0 => HVertex.A j
    | 1 => HVertex.C
    | 2 => HVertex.B a
    | _ => HVertex.B b
  have aWalk0 : ∀ s t : Fin n, s.val ≤ j.val → t.val ≤ j.val →
      ∃ l, Walk (hEdge n σ) (branch 0) (HVertex.A s) (HVertex.A t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := A_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 0
    cases z with
    | A r =>
        have hr : min s.val t.val ≤ r.val ∧ r.val ≤ max s.val t.val := hz
        have hle : r.val ≤ j.val := by omega
        simp [tag, hle]
    | C => exact False.elim hz
    | B r => exact False.elim hz
  have aWalk1 : ∀ s t : Fin n, j.val < s.val → j.val < t.val →
      ∃ l, Walk (hEdge n σ) (branch 1) (HVertex.A s) (HVertex.A t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := A_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 1
    cases z with
    | A r =>
        have hr : min s.val t.val ≤ r.val ∧ r.val ≤ max s.val t.val := hz
        have hgt : ¬r.val ≤ j.val := by omega
        simp [tag, hgt]
    | C => exact False.elim hz
    | B r => exact False.elim hz
  have bWalk1 : ∀ s t : Fin n, b.val < s.val → b.val < t.val →
      ∃ l, Walk (hEdge n σ) (branch 1) (HVertex.B s) (HVertex.B t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := B_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 1
    cases z with
    | B r =>
        have hr : min s.val t.val ≤ r.val ∧ r.val ≤ max s.val t.val := hz
        have hna : ¬r.val ≤ a.val := by omega
        have hnb : ¬r.val ≤ b.val := by omega
        simp [tag, hna, hnb]
    | C => exact False.elim hz
    | A r => exact False.elim hz
  have bWalk2 : ∀ s t : Fin n, s.val ≤ a.val → t.val ≤ a.val →
      ∃ l, Walk (hEdge n σ) (branch 2) (HVertex.B s) (HVertex.B t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := B_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 2
    cases z with
    | B r =>
        have hr : min s.val t.val ≤ r.val ∧ r.val ≤ max s.val t.val := hz
        have hle : r.val ≤ a.val := by omega
        simp [tag, hle]
    | C => exact False.elim hz
    | A r => exact False.elim hz
  have bWalk3 : ∀ s t : Fin n,
      a.val < s.val → s.val ≤ b.val → a.val < t.val → t.val ≤ b.val →
      ∃ l, Walk (hEdge n σ) (branch 3) (HVertex.B s) (HVertex.B t) l := by
    intro s t hsa hsb hta htb
    obtain ⟨l, hw⟩ := B_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 3
    cases z with
    | B r =>
        have hr : min s.val t.val ≤ r.val ∧ r.val ≤ max s.val t.val := hz
        have hna : ¬r.val ≤ a.val := by omega
        have hle : r.val ≤ b.val := by omega
        simp [tag, hna, hle]
    | C => exact False.elim hz
    | A r => exact False.elim hz
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_val : last.val = n - 1 := rfl
  have hlastTag : tag (HVertex.A last) = 1 := by
    have hne : ¬last.val ≤ j.val := by omega
    simp [tag, last, hne]
  have hCtag : tag HVertex.C = 1 := rfl
  have wCtoLast : Walk (hEdge n σ) (branch 1) HVertex.C (HVertex.A last) [HVertex.A last] :=
    Walk.cons hCtag hlastTag (hEdge_center_last n σ (by omega))
      (Walk.base (HVertex.A last) hlastTag)
  have kTag : tag (HVertex.A k) = 1 := by
    have hne : ¬k.val ≤ j.val := by omega
    simp [tag, hne]
  have bCTag : tag (HVertex.B c) = 1 := by
    have hna : ¬c.val ≤ a.val := by omega
    have hnb : ¬c.val ≤ b.val := by omega
    simp [tag, hna, hnb]
  have hmatchKC : hEdge n σ (HVertex.A k) (HVertex.B c) = true :=
    hEdge_match n σ k c hkc
  have wMatch : Walk (hEdge n σ) (branch 1) (HVertex.A k) (HVertex.B c) [HVertex.B c] :=
    Walk.cons kTag bCTag hmatchKC (Walk.base (HVertex.B c) bCTag)
  have hroot0 : branch 0 (root 0) := by
    change tag (HVertex.A j) = 0
    simp [tag]
  have hroot1 : branch 1 (root 1) := by
    change tag HVertex.C = 1
    rfl
  have hroot2 : branch 2 (root 2) := by
    change tag (HVertex.B a) = 2
    simp [tag]
  have hroot3 : branch 3 (root 3) := by
    change tag (HVertex.B b) = 3
    have hna : ¬b.val ≤ a.val := by omega
    simp [tag, hna]
  refine {
    branch := branch
    root := root
    subset := by intro _ _ _; trivial
    root_mem := ?_
    disjoint := ?_
    connected := ?_
    adjacent := ?_
  }
  · intro r
    exact fin4_elim (motive := fun r => branch r (root r))
      hroot0 hroot1 hroot2 hroot3 r
  · intro r s hrs x hr hs
    change tag x = r at hr
    change tag x = s at hs
    exact hrs (hr.symm.trans hs)
  · intro r x hx
    change tag x = r at hx
    refine fin4_elim (motive := fun r => tag x = r →
      ∃ l, Walk (hEdge n σ) (branch r) (root r) x l) ?_ ?_ ?_ ?_ r hx
    · intro hx0
      cases x with
      | C =>
          have htag : tag HVertex.C = 1 := rfl
          rw [htag] at hx0
          exact absurd hx0 (by decide)
      | B t =>
          by_cases hta : t.val ≤ a.val
          · have htag : tag (HVertex.B t) = 2 := by simp [tag, hta]
            rw [htag] at hx0
            exact absurd hx0 (by decide)
          · by_cases htb : t.val ≤ b.val
            · have htag : tag (HVertex.B t) = 3 := by simp [tag, hta, htb]
              rw [htag] at hx0
              exact absurd hx0 (by decide)
            · have htag : tag (HVertex.B t) = 1 := by simp [tag, hta, htb]
              rw [htag] at hx0
              exact absurd hx0 (by decide)
      | A t =>
          have ht : t.val ≤ j.val := by
            by_cases h : t.val ≤ j.val
            · exact h
            · have htag : tag (HVertex.A t) = 1 := by simp [tag, h]
              rw [htag] at hx0
              exact absurd hx0 (by decide)
          obtain ⟨l, w⟩ := aWalk0 j t (by omega) ht
          exact ⟨l, w⟩
    · intro hx1
      cases x with
      | C => exact ⟨[], Walk.base HVertex.C rfl⟩
      | A t =>
          have ht : j.val < t.val := by
            by_cases h : t.val ≤ j.val
            · have htag : tag (HVertex.A t) = 0 := by simp [tag, h]
              rw [htag] at hx1
              exact absurd hx1 (by decide)
            · omega
          have hjs : j.val < last.val := by omega
          obtain ⟨l1, w1⟩ := aWalk1 last t hjs ht
          obtain ⟨l, w⟩ := walk_append wCtoLast w1
          exact ⟨l, w⟩
      | B t =>
          have hta : ¬t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · have htag : tag (HVertex.B t) = 2 := by simp [tag, h]
              rw [htag] at hx1
              exact absurd hx1 (by decide)
            · exact h
          have htb : ¬t.val ≤ b.val := by
            by_cases h : t.val ≤ b.val
            · have htag : tag (HVertex.B t) = 3 := by simp [tag, hta, h]
              rw [htag] at hx1
              exact absurd hx1 (by decide)
            · exact h
          have hbt : b.val < t.val := by omega
          have hjk' : j.val < k.val := hjk
          have hklast : j.val < last.val := by omega
          obtain ⟨l2, w2⟩ := aWalk1 last k hklast hjk'
          obtain ⟨l3, w3⟩ := bWalk1 c t (by omega) hbt
          obtain ⟨l12, w12⟩ := walk_append wCtoLast w2
          obtain ⟨l123, w123⟩ := walk_append w12 wMatch
          obtain ⟨l, w⟩ := walk_append w123 w3
          exact ⟨l, w⟩
    · intro hx2
      cases x with
      | C =>
          have htag : tag HVertex.C = 1 := rfl
          rw [htag] at hx2
          exact absurd hx2 (by decide)
      | A t =>
          by_cases h : t.val ≤ j.val
          · have htag : tag (HVertex.A t) = 0 := by simp [tag, h]
            rw [htag] at hx2
            exact absurd hx2 (by decide)
          · have htag : tag (HVertex.A t) = 1 := by simp [tag, h]
            rw [htag] at hx2
            exact absurd hx2 (by decide)
      | B t =>
          have ht : t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · exact h
            · by_cases hb : t.val ≤ b.val
              · have htag : tag (HVertex.B t) = 3 := by simp [tag, h, hb]
                rw [htag] at hx2
                exact absurd hx2 (by decide)
              · have htag : tag (HVertex.B t) = 1 := by simp [tag, h, hb]
                rw [htag] at hx2
                exact absurd hx2 (by decide)
          obtain ⟨l, w⟩ := bWalk2 a t (by omega) ht
          exact ⟨l, w⟩
    · intro hx3
      cases x with
      | C =>
          have htag : tag HVertex.C = 1 := rfl
          rw [htag] at hx3
          exact absurd hx3 (by decide)
      | A t =>
          by_cases h : t.val ≤ j.val
          · have htag : tag (HVertex.A t) = 0 := by simp [tag, h]
            rw [htag] at hx3
            exact absurd hx3 (by decide)
          · have htag : tag (HVertex.A t) = 1 := by simp [tag, h]
            rw [htag] at hx3
            exact absurd hx3 (by decide)
      | B t =>
          have hta : ¬t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · have htag : tag (HVertex.B t) = 2 := by simp [tag, h]
              rw [htag] at hx3
              exact absurd hx3 (by decide)
            · exact h
          have htb : t.val ≤ b.val := by
            by_cases h : t.val ≤ b.val
            · exact h
            · have htag : tag (HVertex.B t) = 1 := by simp [tag, hta, h]
              rw [htag] at hx3
              exact absurd hx3 (by decide)
          obtain ⟨l, w⟩ := bWalk3 b t (by omega) (by omega) (by omega) htb
          exact ⟨l, w⟩
  · apply fin4_adjacent_of_pairs (hEdge_symm_imp n σ)
    · refine ⟨HVertex.A j, HVertex.A ⟨j.val + 1, hjn⟩, ?_, ?_,
        hEdge_A_step n σ j hjn⟩
      · change tag (HVertex.A j) = 0; simp [tag]
      · change tag (HVertex.A ⟨j.val + 1, hjn⟩) = 1
        have h : ¬(j.val + 1) ≤ j.val := by omega
        simp [tag, h]
    · refine ⟨HVertex.A p, HVertex.B a, ?_, ?_, hEdge_match n σ p a hpa⟩
      · change tag (HVertex.A p) = 0
        simp [tag, hpj]
      · change tag (HVertex.B a) = 2
        simp [tag]
    · refine ⟨HVertex.A q, HVertex.B b, ?_, ?_, hEdge_match n σ q b hqb⟩
      · change tag (HVertex.A q) = 0
        simp [tag, hqj]
      · change tag (HVertex.B b) = 3
        have hna : ¬b.val ≤ a.val := by omega
        simp [tag, hna]
    · refine ⟨HVertex.C, HVertex.B ⟨0, by omega⟩, ?_, ?_, ?_⟩
      · change tag HVertex.C = 1; rfl
      · change tag (HVertex.B ⟨0, by omega⟩) = 2
        simp [tag]
      · simp [hEdge]
    · refine ⟨HVertex.B ⟨b.val + 1, by omega⟩, HVertex.B b, ?_, ?_, ?_⟩
      · change tag (HVertex.B ⟨b.val + 1, by omega⟩) = 1
        have hna : ¬(b.val + 1) ≤ a.val := by omega
        have hnb : ¬(b.val + 1) ≤ b.val := by omega
        simp [tag, hna, hnb]
      · change tag (HVertex.B b) = 3
        have hna : ¬b.val ≤ a.val := by omega
        simp [tag, hna]
      · exact hEdge_symm_imp n σ _ _ (hEdge_B_step n σ b (by omega))
    · refine ⟨HVertex.B a, HVertex.B ⟨a.val + 1, by omega⟩, ?_, ?_, ?_⟩
      · change tag (HVertex.B a) = 2
        simp [tag]
      · change tag (HVertex.B ⟨a.val + 1, by omega⟩) = 3
        have hna : ¬(a.val + 1) ≤ a.val := by omega
        have hle : a.val + 1 ≤ b.val := by omega
        simp [tag, hna, hle]
      · exact hEdge_B_step n σ a (by omega)

def k4Minor_Y (n : Nat) (hn : 3 ≤ n) (σ : Perm n)
    (j k p r a b c : Fin n)
    (hjk : j < k)
    (hpj : p.val ≤ j.val) (hrj : r.val ≤ j.val)
    (hpa : σ p = a) (hkb : σ k = b) (hrc : σ r = c)
    (hab : a < b) (hbc : b < c) :
    K4MinorOn (hEdge n σ) (fun _ => True) := by
  have hkn : k.val < n := k.isLt
  have jltk : j.val < k.val := hjk
  have hjn : j.val + 1 < n := by omega
  have habn : a.val < b.val := hab
  have hbcn : b.val < c.val := hbc
  let tag : HVertex n → Fin 4 := fun x =>
    match x with
    | .A t => if t.val ≤ j.val then 0 else 1
    | .C => 1
    | .B t => if t.val ≤ a.val then 2 else if t.val ≤ b.val then 3 else 0
  let branch : Fin 4 → HVertex n → Prop := fun q x => tag x = q
  let root : Fin 4 → HVertex n := fun q =>
    match q.val with
    | 0 => HVertex.A j
    | 1 => HVertex.C
    | 2 => HVertex.B a
    | _ => HVertex.B b
  have aWalk0 : ∀ s t : Fin n, s.val ≤ j.val → t.val ≤ j.val →
      ∃ l, Walk (hEdge n σ) (branch 0) (HVertex.A s) (HVertex.A t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := A_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 0
    cases z with
    | A u =>
        have hu : min s.val t.val ≤ u.val ∧ u.val ≤ max s.val t.val := hz
        have hle : u.val ≤ j.val := by omega
        simp [tag, hle]
    | C => exact False.elim hz
    | B u => exact False.elim hz
  have aWalk1 : ∀ s t : Fin n, j.val < s.val → j.val < t.val →
      ∃ l, Walk (hEdge n σ) (branch 1) (HVertex.A s) (HVertex.A t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := A_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 1
    cases z with
    | A u =>
        have hu : min s.val t.val ≤ u.val ∧ u.val ≤ max s.val t.val := hz
        have hgt : ¬u.val ≤ j.val := by omega
        simp [tag, hgt]
    | C => exact False.elim hz
    | B u => exact False.elim hz
  have bWalk0 : ∀ s t : Fin n, b.val < s.val → b.val < t.val →
      ∃ l, Walk (hEdge n σ) (branch 0) (HVertex.B s) (HVertex.B t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := B_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 0
    cases z with
    | B u =>
        have hu : min s.val t.val ≤ u.val ∧ u.val ≤ max s.val t.val := hz
        have hna : ¬u.val ≤ a.val := by omega
        have hnb : ¬u.val ≤ b.val := by omega
        simp [tag, hna, hnb]
    | C => exact False.elim hz
    | A u => exact False.elim hz
  have bWalk2 : ∀ s t : Fin n, s.val ≤ a.val → t.val ≤ a.val →
      ∃ l, Walk (hEdge n σ) (branch 2) (HVertex.B s) (HVertex.B t) l := by
    intro s t hs ht
    obtain ⟨l, hw⟩ := B_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 2
    cases z with
    | B u =>
        have hu : min s.val t.val ≤ u.val ∧ u.val ≤ max s.val t.val := hz
        have hle : u.val ≤ a.val := by omega
        simp [tag, hle]
    | C => exact False.elim hz
    | A u => exact False.elim hz
  have bWalk3 : ∀ s t : Fin n,
      a.val < s.val → s.val ≤ b.val → a.val < t.val → t.val ≤ b.val →
      ∃ l, Walk (hEdge n σ) (branch 3) (HVertex.B s) (HVertex.B t) l := by
    intro s t hsa hsb hta htb
    obtain ⟨l, hw⟩ := B_segment_between n σ s t
    refine ⟨l, walk_weaken ?_ hw⟩
    intro z hz
    change tag z = 3
    cases z with
    | B u =>
        have hu : min s.val t.val ≤ u.val ∧ u.val ≤ max s.val t.val := hz
        have hna : ¬u.val ≤ a.val := by omega
        have hle : u.val ≤ b.val := by omega
        simp [tag, hna, hle]
    | C => exact False.elim hz
    | A u => exact False.elim hz
  let last : Fin n := ⟨n - 1, by omega⟩
  have hlast_val : last.val = n - 1 := rfl
  have hlastTag : tag (HVertex.A last) = 1 := by
    have hne : ¬last.val ≤ j.val := by omega
    simp [tag, last, hne]
  have hCtag : tag HVertex.C = 1 := rfl
  have wCtoLast : Walk (hEdge n σ) (branch 1) HVertex.C (HVertex.A last) [HVertex.A last] :=
    Walk.cons hCtag hlastTag (hEdge_center_last n σ (by omega))
      (Walk.base (HVertex.A last) hlastTag)
  have hroot0 : branch 0 (root 0) := by
    change tag (HVertex.A j) = 0
    simp [tag]
  have hroot1 : branch 1 (root 1) := by
    change tag HVertex.C = 1
    rfl
  have hroot2 : branch 2 (root 2) := by
    change tag (HVertex.B a) = 2
    simp [tag]
  have hroot3 : branch 3 (root 3) := by
    change tag (HVertex.B b) = 3
    have hna : ¬b.val ≤ a.val := by omega
    simp [tag, hna]
  refine {
    branch := branch
    root := root
    subset := by intro _ _ _; trivial
    root_mem := ?_
    disjoint := ?_
    connected := ?_
    adjacent := ?_
  }
  · intro q
    exact fin4_elim (motive := fun q => branch q (root q))
      hroot0 hroot1 hroot2 hroot3 q
  · intro q s hqs x hqx hsx
    change tag x = q at hqx
    change tag x = s at hsx
    exact hqs (hqx.symm.trans hsx)
  · intro q x hx
    change tag x = q at hx
    refine fin4_elim (motive := fun q => tag x = q →
      ∃ l, Walk (hEdge n σ) (branch q) (root q) x l) ?_ ?_ ?_ ?_ q hx
    · intro hx0
      cases x with
      | C =>
          have htag : tag HVertex.C = 1 := rfl
          rw [htag] at hx0
          exact absurd hx0 (by decide)
      | A t =>
          have ht : t.val ≤ j.val := by
            by_cases h : t.val ≤ j.val
            · exact h
            · have htag : tag (HVertex.A t) = 1 := by simp [tag, h]
              rw [htag] at hx0
              exact absurd hx0 (by decide)
          obtain ⟨l, w⟩ := aWalk0 j t (by omega) ht
          exact ⟨l, w⟩
      | B t =>
          have hta : ¬t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · have htag : tag (HVertex.B t) = 2 := by simp [tag, h]
              rw [htag] at hx0
              exact absurd hx0 (by decide)
            · exact h
          have htb : ¬t.val ≤ b.val := by
            by_cases h : t.val ≤ b.val
            · have htag : tag (HVertex.B t) = 3 := by simp [tag, hta, h]
              rw [htag] at hx0
              exact absurd hx0 (by decide)
            · exact h
          have hbt : b.val < t.val := by omega
          have hcr : c.val < n := c.isLt
          let lastA : Fin n := ⟨n - 1, by omega⟩
          have hlast_val : lastA.val = n - 1 := rfl
          obtain ⟨laj, waj⟩ := aWalk0 j r (by omega) hrj
          have hrTag : tag (HVertex.A r) = 0 := by
            simp [tag, hrj]
          have hcTag : tag (HVertex.B c) = 0 := by
            have hna : ¬c.val ≤ a.val := by omega
            have hnb : ¬c.val ≤ b.val := by omega
            simp [tag, hna, hnb]
          have wmatch : Walk (hEdge n σ) (branch 0) (HVertex.A r) (HVertex.B c) [HVertex.B c] :=
            Walk.cons hrTag hcTag (hEdge_match n σ r c hrc)
              (Walk.base (HVertex.B c) hcTag)
          obtain ⟨lct, wct⟩ := bWalk0 c t (by omega) hbt
          obtain ⟨l1, w1⟩ := walk_append waj wmatch
          obtain ⟨l, w⟩ := walk_append w1 wct
          exact ⟨l, w⟩
    · intro hx1
      cases x with
      | C => exact ⟨[], Walk.base HVertex.C rfl⟩
      | A t =>
          have ht : j.val < t.val := by
            by_cases h : t.val ≤ j.val
            · have htag : tag (HVertex.A t) = 0 := by simp [tag, h]
              rw [htag] at hx1
              exact absurd hx1 (by decide)
            · omega
          have hjs : j.val < last.val := by omega
          obtain ⟨l1, w1⟩ := aWalk1 last t hjs ht
          obtain ⟨l, w⟩ := walk_append wCtoLast w1
          exact ⟨l, w⟩
      | B t =>
          have hta : ¬t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · have htag : tag (HVertex.B t) = 2 := by simp [tag, h]
              rw [htag] at hx1
              exact absurd hx1 (by decide)
            · exact h
          have htb : ¬t.val ≤ b.val := by
            by_cases h : t.val ≤ b.val
            · have htag : tag (HVertex.B t) = 3 := by simp [tag, hta, h]
              rw [htag] at hx1
              exact absurd hx1 (by decide)
            · exact h
          have htag : tag (HVertex.B t) = 0 := by simp [tag, hta, htb]
          rw [htag] at hx1
          exact absurd hx1 (by decide)
    · intro hx2
      cases x with
      | C =>
          have htag : tag HVertex.C = 1 := rfl
          rw [htag] at hx2
          exact absurd hx2 (by decide)
      | A t =>
          by_cases h : t.val ≤ j.val
          · have htag : tag (HVertex.A t) = 0 := by simp [tag, h]
            rw [htag] at hx2
            exact absurd hx2 (by decide)
          · have htag : tag (HVertex.A t) = 1 := by simp [tag, h]
            rw [htag] at hx2
            exact absurd hx2 (by decide)
      | B t =>
          have ht : t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · exact h
            · by_cases hb : t.val ≤ b.val
              · have htag : tag (HVertex.B t) = 3 := by simp [tag, h, hb]
                rw [htag] at hx2
                exact absurd hx2 (by decide)
              · have htag : tag (HVertex.B t) = 0 := by simp [tag, h, hb]
                rw [htag] at hx2
                exact absurd hx2 (by decide)
          obtain ⟨l, w⟩ := bWalk2 a t (by omega) ht
          exact ⟨l, w⟩
    · intro hx3
      cases x with
      | C =>
          have htag : tag HVertex.C = 1 := rfl
          rw [htag] at hx3
          exact absurd hx3 (by decide)
      | A t =>
          by_cases h : t.val ≤ j.val
          · have htag : tag (HVertex.A t) = 0 := by simp [tag, h]
            rw [htag] at hx3
            exact absurd hx3 (by decide)
          · have htag : tag (HVertex.A t) = 1 := by simp [tag, h]
            rw [htag] at hx3
            exact absurd hx3 (by decide)
      | B t =>
          have hta : ¬t.val ≤ a.val := by
            by_cases h : t.val ≤ a.val
            · have htag : tag (HVertex.B t) = 2 := by simp [tag, h]
              rw [htag] at hx3
              exact absurd hx3 (by decide)
            · exact h
          have htb : t.val ≤ b.val := by
            by_cases h : t.val ≤ b.val
            · exact h
            · have htag : tag (HVertex.B t) = 0 := by simp [tag, hta, h]
              rw [htag] at hx3
              exact absurd hx3 (by decide)
          obtain ⟨l, w⟩ := bWalk3 b t (by omega) (by omega) (by omega) htb
          exact ⟨l, w⟩
  · apply fin4_adjacent_of_pairs (hEdge_symm_imp n σ)
    · refine ⟨HVertex.A j, HVertex.A ⟨j.val + 1, hjn⟩, ?_, ?_,
        hEdge_A_step n σ j hjn⟩
      · change tag (HVertex.A j) = 0; simp [tag]
      · change tag (HVertex.A ⟨j.val + 1, hjn⟩) = 1
        have h : ¬(j.val + 1) ≤ j.val := by omega
        simp [tag, h]
    · refine ⟨HVertex.A p, HVertex.B a, ?_, ?_, hEdge_match n σ p a hpa⟩
      · change tag (HVertex.A p) = 0
        simp [tag, hpj]
      · change tag (HVertex.B a) = 2
        simp [tag]
    · refine ⟨HVertex.B ⟨b.val + 1, by omega⟩, HVertex.B b, ?_, ?_, ?_⟩
      · change tag (HVertex.B ⟨b.val + 1, by omega⟩) = 0
        have hna : ¬(b.val + 1) ≤ a.val := by omega
        have hnb : ¬(b.val + 1) ≤ b.val := by omega
        simp [tag, hna, hnb]
      · change tag (HVertex.B b) = 3
        have hna : ¬b.val ≤ a.val := by omega
        simp [tag, hna]
      · exact hEdge_symm_imp n σ _ _ (hEdge_B_step n σ b (by omega))
    · refine ⟨HVertex.C, HVertex.B ⟨0, by omega⟩, ?_, ?_, ?_⟩
      · change tag HVertex.C = 1; rfl
      · change tag (HVertex.B ⟨0, by omega⟩) = 2
        simp [tag]
      · simp [hEdge]
    · refine ⟨HVertex.A k, HVertex.B b, ?_, ?_, hEdge_match n σ k b hkb⟩
      · change tag (HVertex.A k) = 1
        have h : ¬k.val ≤ j.val := by omega
        simp [tag, h]
      · change tag (HVertex.B b) = 3
        have hna : ¬b.val ≤ a.val := by omega
        simp [tag, hna]
    · refine ⟨HVertex.B a, HVertex.B ⟨a.val + 1, by omega⟩, ?_, ?_, ?_⟩
      · change tag (HVertex.B a) = 2
        simp [tag]
      · change tag (HVertex.B ⟨a.val + 1, by omega⟩) = 3
        have hna : ¬(a.val + 1) ≤ a.val := by omega
        have hle : a.val + 1 ≤ b.val := by omega
        simp [tag, hna, hle]
      · exact hEdge_B_step n σ a (by omega)

theorem forbidden_k4Minor {n : Nat} (hn : 3 ≤ n) (σ : Perm n)
    (hforb : HasForbiddenPattern σ) :
    Nonempty (K4MinorOn (hEdge n σ) (fun _ => True)) := by
  obtain ⟨i, j, k, hij, hjk, hnot⟩ := hforb
  have hne_ij : σ i ≠ σ j := by
    intro heq
    have hi := σ.injective heq
    have hv := congrArg Fin.val hi
    have hijv : i.val < j.val := hij
    omega
  have hne_jk : σ j ≠ σ k := by
    intro heq
    have hj := σ.injective heq
    have hv := congrArg Fin.val hj
    have hjkv : j.val < k.val := hjk
    omega
  have hne_ik : σ i ≠ σ k := by
    intro heq
    have hi := σ.injective heq
    have hv := congrArg Fin.val hi
    have hijv : i.val < j.val := hij
    have hjkv : j.val < k.val := hjk
    omega
  cases hp : patternAt σ i j k with
  | p120 =>
      rw [hp] at hnot
      simp [AllowedPattern] at hnot
  | p210 =>
      rw [hp] at hnot
      simp [AllowedPattern] at hnot
  | p012 =>
      have ho := pattern_012_orders hp
      exact ⟨k4Minor_X n hn σ j k i j (σ i) (σ j) (σ k)
        hjk (by omega) (by omega) rfl rfl rfl ho.1 ho.2⟩
  | p102 =>
      have ho := pattern_102_orders hp hne_ij
      exact ⟨k4Minor_X n hn σ j k j i (σ j) (σ i) (σ k)
        hjk (by omega) (by omega) rfl rfl rfl ho.1 ho.2⟩
  | p021 =>
      have ho := pattern_021_orders hp hne_jk
      exact ⟨k4Minor_Y n hn σ j k i j (σ i) (σ k) (σ j)
        hjk (by omega) (by omega) rfl rfl rfl ho.1 ho.2⟩
  | p201 =>
      have ho := pattern_201_orders hp hne_ij hne_ik
      exact ⟨k4Minor_Y n hn σ j k j i (σ j) (σ k) (σ i)
        hjk (by omega) (by omega) rfl rfl rfl ho.1 ho.2⟩

theorem pattern_avoidance_iff_two_permutations (n : Nat) (hn : 3 ≤ n)
    (σ : Perm n) :
    AvoidsForbidden σ ↔ IsReverse σ ∨ IsSwapFirst hn σ := by
  constructor
  · exact pattern_avoidance_classification n hn σ
  · intro h
    rcases h with hrev | hswap
    · intro i j k hij hjk
      have hpat : patternAt σ i j k = patternAt (reversePerm n) i j k := by
        unfold patternAt
        rw [hrev i, hrev j, hrev k]
        simp [reversePerm]
      rw [hpat]
      exact reverse_avoids_forbidden n i j k hij hjk
    · intro i j k hij hjk
      have hpat : patternAt σ i j k = patternAt (swapFirstPerm n hn) i j k := by
        unfold patternAt
        rw [hswap i, hswap j, hswap k]
        simp [swapFirstPerm]
      rw [hpat]
      exact swapFirst_avoids_forbidden n hn i j k hij hjk

theorem two_good_permutations_distinct (n : Nat) (hn : 3 ≤ n)
    (σ : Perm n) : ¬(IsReverse σ ∧ IsSwapFirst hn σ) := by
  intro h
  let zero : Fin n := ⟨0, by omega⟩
  have hrev := h.1 zero
  have hswap := h.2 zero
  have hv := congrArg Fin.val (hrev.symm.trans hswap)
  simp [zero, reverseMap, swapFirstMap] at hv
  omega

theorem twLE2_iff_no_forbidden (n : Nat) (hn : 3 ≤ n) (σ : Perm n) :
    TwLE2 n σ ↔ ¬HasForbiddenPattern σ := by
  constructor
  · intro ht hforb
    obtain ⟨hminor⟩ := forbidden_k4Minor hn σ hforb
    exact k4_minor_not_twLE2 hminor ht
  · intro hno
    have havoid : AvoidsForbidden σ := (no_forbidden_iff_avoids σ).1 hno
    have hgood := pattern_avoidance_classification n hn σ havoid
    rcases hgood with hrev | hswap
    · have hσ : σ = reversePerm n := Perm.ext hrev
      rw [hσ]
      exact twLE2_reverse n hn
    · have hσ : σ = swapFirstPerm n hn := Perm.ext hswap
      rw [hσ]
      exact twLE2_swapFirst n hn

theorem twLE2_iff_avoids_forbidden (n : Nat) (hn : 3 ≤ n) (σ : Perm n) :
    TwLE2 n σ ↔ AvoidsForbidden σ := by
  rw [twLE2_iff_no_forbidden n hn σ, no_forbidden_iff_avoids σ]

theorem twLE2_iff_two_permutations (n : Nat) (hn : 3 ≤ n) (σ : Perm n) :
    TwLE2 n σ ↔ IsReverse σ ∨ IsSwapFirst hn σ := by
  rw [twLE2_iff_avoids_forbidden n hn σ,
    pattern_avoidance_iff_two_permutations n hn σ]

theorem k4_minor_iff_not_twLE2_for_forbidden_model (n : Nat) (hn : 3 ≤ n)
    (σ : Perm n) :
    HasForbiddenPattern σ → TwLE2 n σ → False := by
  intro hf ht
  exact (twLE2_iff_no_forbidden n hn σ).1 ht hf

theorem tw2_permutation_theorem (n : Nat) (hn : 3 ≤ n) (σ : Perm n) :
    TwLE2 n σ ↔ IsReverse σ ∨ IsSwapFirst hn σ :=
  twLE2_iff_two_permutations n hn σ

#print axioms pattern_avoidance_iff_two_permutations
#print axioms forbidden_k4Minor
#print axioms twLE2_reverse
#print axioms twLE2_swapFirst
#print axioms twLE2_iff_two_permutations
#print axioms tw2_permutation_theorem

end PNP.TwTwoperm
