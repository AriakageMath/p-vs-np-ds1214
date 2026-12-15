import Lean

namespace PNP.AvoidUnion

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

#print axioms avoid_finite_bad_lists

end PNP.AvoidUnion
