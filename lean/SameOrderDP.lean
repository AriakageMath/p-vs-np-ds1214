import Lean

namespace PNP.SameOrderDP

class CommSemiring (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  one_mul : ∀ x, mul one x = x
  mul_one : ∀ x, mul x one = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)
  right_distrib : ∀ x y z, mul (add x y) z = add (mul x z) (mul y z)

section Laws

variable {R : Type} [S : CommSemiring R]

theorem zero_add (x : R) : S.add S.zero x = x := by
  rw [S.add_comm, S.add_zero]

theorem add_interchange (a b c d : R) :
    S.add (S.add a b) (S.add c d) =
      S.add (S.add a c) (S.add b d) := by
  calc
    S.add (S.add a b) (S.add c d) =
        S.add (S.add (S.add a b) c) d :=
      (S.add_assoc (S.add a b) c d).symm
    _ = S.add (S.add a (S.add b c)) d := by
      rw [← S.add_assoc a b c]
    _ = S.add (S.add a (S.add c b)) d := by
      rw [S.add_comm b c]
    _ = S.add (S.add (S.add a c) b) d := by
      rw [S.add_assoc a c b]
    _ = S.add (S.add a c) (S.add b d) :=
      S.add_assoc (S.add a c) b d

def lsum : List R → R
  | [] => S.zero
  | x :: xs => S.add x (lsum xs)

theorem lsum_nil : lsum (R := R) [] = S.zero := rfl

theorem lsum_cons (x : R) (xs : List R) :
    lsum (x :: xs) = S.add x (lsum xs) := rfl

theorem lsum_append (xs ys : List R) :
    lsum (xs ++ ys) = S.add (lsum xs) (lsum ys) := by
  induction xs with
  | nil => simp [lsum, zero_add]
  | cons x xs ih =>
      simp only [List.cons_append, lsum]
      rw [ih, S.add_assoc]

theorem lsum_map_zero {α : Type} (xs : List α) :
    lsum (xs.map (fun _ => S.zero)) = S.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change S.add S.zero (lsum (xs.map (fun _ => S.zero))) = S.zero
      rw [zero_add, ih]

theorem lsum_map_add {α : Type} (xs : List α) (f g : α → R) :
    lsum (xs.map (fun x => S.add (f x) (g x))) =
      S.add (lsum (xs.map f)) (lsum (xs.map g)) := by
  induction xs with
  | nil => simp [lsum, zero_add]
  | cons x xs ih =>
      simp only [List.map_cons, lsum]
      rw [ih]
      exact add_interchange (f x) (g x)
        (lsum (xs.map f)) (lsum (xs.map g))

theorem lsum_map_mul_left {α : Type} (xs : List α) (c : R) (f : α → R) :
    lsum (xs.map (fun x => S.mul c (f x))) =
      S.mul c (lsum (xs.map f)) := by
  induction xs with
  | nil => simp [lsum, S.mul_zero]
  | cons x xs ih =>
      simp only [List.map_cons, lsum]
      rw [S.left_distrib, ih]

theorem lsum_map_mul_right {α : Type} (xs : List α) (f : α → R) (c : R) :
    lsum (xs.map (fun x => S.mul (f x) c)) =
      S.mul (lsum (xs.map f)) c := by
  induction xs with
  | nil => simp [lsum, S.zero_mul]
  | cons x xs ih =>
      simp only [List.map_cons, lsum]
      rw [S.right_distrib, ih]

theorem lsum_map_congr {α : Type} {xs : List α} (f g : α → R)
    (h : ∀ x, x ∈ xs → f x = g x) :
    lsum (xs.map f) = lsum (xs.map g) := by
  congr 1
  exact List.map_congr_left h

theorem lsum_map_flatMap {ι β : Type} (f : β → R) (g : ι → List β)
    (xs : List ι) :
    lsum ((xs.flatMap g).map f) =
      lsum (xs.map (fun x => lsum ((g x).map f))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [List.map_append, lsum_append, ih]
      simp only [List.map_cons, lsum]

theorem lsum_fubini {ι κ : Type} (xs : List ι) (ys : List κ)
    (f : ι → κ → R) :
    lsum (xs.map (fun i => lsum (ys.map (fun j => f i j)))) =
      lsum (ys.map (fun j => lsum (xs.map (fun i => f i j)))) := by
  induction xs with
  | nil =>
      change S.zero = lsum (ys.map (fun _ => S.zero))
      exact (lsum_map_zero ys).symm
  | cons x rest ih =>
      change S.add (lsum (ys.map (fun j => f x j)))
          (lsum (rest.map (fun i => lsum (ys.map (fun j => f i j))))) =
        lsum (ys.map (fun j => S.add (f x j)
          (lsum (rest.map (fun i => f i j)))))
      rw [lsum_map_add, ih]

theorem nodup_map_of_injective {α β : Type} [DecidableEq α] [DecidableEq β]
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

theorem lsum_map_ite_eq_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (hxs : xs.Nodup) (x : α) (hx : x ∈ xs) (f : α → R) :
    lsum (xs.map (fun y => if y = x then f y else S.zero)) = f x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      rw [List.nodup_cons] at hxs
      rcases hxs with ⟨hnot, hnodup⟩
      rcases List.mem_cons.mp hx with hyx | hxys
      · have hxy : x = y := hyx
        subst y
        have htail :
            (ys.map (fun z => if z = x then f z else S.zero)) =
              ys.map (fun _ => S.zero) := by
          apply List.map_congr_left
          intro z hz
          rw [if_neg]
          intro hzy
          exact hnot (hzy ▸ hz)
        simp only [List.map_cons, htail, lsum]
        rw [if_pos trivial, lsum_map_zero, S.add_zero]
      · have hyx_ne : y ≠ x := by
          intro h
          subst h
          exact hnot hxys
        have htail := ih hnodup hxys
        simp only [List.map_cons, lsum]
        rw [if_neg hyx_ne, zero_add, htail]

def fsum (w : Nat) (f : Fin w → R) : R :=
  lsum ((List.finRange w).map f)

theorem fsum_add (w : Nat) (f g : Fin w → R) :
    fsum w (fun i => S.add (f i) (g i)) =
      S.add (fsum w f) (fsum w g) :=
  lsum_map_add (List.finRange w) f g

theorem fsum_mul_left (w : Nat) (c : R) (f : Fin w → R) :
    fsum w (fun i => S.mul c (f i)) = S.mul c (fsum w f) :=
  lsum_map_mul_left (List.finRange w) c f

theorem fsum_mul_right (w : Nat) (f : Fin w → R) (c : R) :
    fsum w (fun i => S.mul (f i) c) = S.mul (fsum w f) c :=
  lsum_map_mul_right (List.finRange w) f c

theorem fsum_congr (w : Nat) (f g : Fin w → R)
    (h : ∀ i, f i = g i) : fsum w f = fsum w g := by
  apply lsum_map_congr
  intro i _
  exact h i

theorem fsum_fubini (w : Nat) (f : Fin w → Fin w → R) :
    fsum w (fun i => fsum w (fun j => f i j)) =
      fsum w (fun j => fsum w (fun i => f i j)) :=
  lsum_fubini (List.finRange w) (List.finRange w) f

theorem mem_finRange {w : Nat} (i : Fin w) : i ∈ List.finRange w := by
  induction w with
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

theorem fsum_ite_eq_left (w : Nat) (i : Fin w) (f : Fin w → R) :
    fsum w (fun j => if j = i then f j else S.zero) = f i :=
  lsum_map_ite_eq_of_nodup (List.finRange w) (finRange_nodup w) i
    (mem_finRange i) f

theorem fsum_ite_eq_right (w : Nat) (i : Fin w) (f : Fin w → R) :
    fsum w (fun j => if i = j then f j else S.zero) = f i := by
  have hfun :
      (fun j : Fin w => if i = j then f j else S.zero) =
        (fun j : Fin w => if j = i then f j else S.zero) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · have hne : i ≠ j := fun h' => h h'.symm
      rw [if_neg h, if_neg hne]
  rw [hfun, fsum_ite_eq_left]

theorem fsum_ite_eq_and_left (w : Nat) (i : Fin w) (p : Prop) [Decidable p]
    (f : Fin w → R) :
    fsum w (fun j => if j = i ∧ p then f j else S.zero) =
      if p then f i else S.zero := by
  by_cases hp : p
  · have hfun :
        (fun j : Fin w => if j = i ∧ p then f j else S.zero) =
          (fun j : Fin w => if j = i then f j else S.zero) := by
      funext j
      simp [hp]
    rw [hfun, fsum_ite_eq_left, if_pos hp]
  · have hfun :
        (fun j : Fin w => if j = i ∧ p then f j else S.zero) =
          (fun _ : Fin w => S.zero) := by
      funext j
      simp [hp]
    rw [hfun]
    rw [if_neg hp]
    unfold fsum
    rw [lsum_map_zero]

theorem fsum_zero (w : Nat) : fsum w (fun _ : Fin w => S.zero) = S.zero := by
  unfold fsum
  exact lsum_map_zero (List.finRange w)

theorem lsum_map_ite {α : Type} (xs : List α) (p : Prop) [Decidable p]
    (f : α → R) :
    lsum (xs.map (fun x => if p then f x else S.zero)) =
      if p then lsum (xs.map f) else S.zero := by
  by_cases hp : p
  · simp [hp]
  · have hconst :
        (xs.map (fun x => if p then f x else S.zero)) =
          xs.map (fun _ => S.zero) := by
      apply List.map_congr_left
      intro x _
      rw [if_neg hp]
    rw [hconst, lsum_map_zero, if_neg hp]

theorem fsum_lsum_fubini {α : Type} (w : Nat) (xs : List α)
    (f : Fin w → α → R) :
    fsum w (fun i => lsum (xs.map (fun x => f i x))) =
      lsum (xs.map (fun x => fsum w (fun i => f i x))) :=
  lsum_fubini (List.finRange w) xs f

theorem fsum_fsum_lsum_fubini {α : Type} (w : Nat) (xs : List α)
    (f : Fin w → Fin w → α → R) :
    fsum w (fun i => fsum w (fun j => lsum (xs.map (fun x => f i j x)))) =
      lsum (xs.map (fun x => fsum w (fun i => fsum w (fun j => f i j x)))) := by
  have hinner (i : Fin w) :
      fsum w (fun j => lsum (xs.map (fun x => f i j x))) =
        lsum (xs.map (fun x => fsum w (fun j => f i j x))) :=
    fsum_lsum_fubini w xs (f i)
  rw [fsum_congr w _ _ hinner]
  exact fsum_lsum_fubini w xs (fun i x => fsum w (fun j => f i j x))

theorem fsum_fsum_add (w : Nat) (f g : Fin w → Fin w → R) :
    fsum w (fun i => fsum w (fun j => S.add (f i j) (g i j))) =
      S.add (fsum w (fun i => fsum w (f i))) (fsum w (fun i => fsum w (g i))) := by
  have hinner (i : Fin w) :
      fsum w (fun j => S.add (f i j) (g i j)) =
        S.add (fsum w (f i)) (fsum w (g i)) :=
    fsum_add w (f i) (g i)
  rw [fsum_congr w _ _ hinner]
  exact fsum_add w _ _

theorem fsum_fsum_step_collapse (w : Nat)
    (fstep gstep : Bool → Fin w → Fin w) (b : Bool)
    (s' t' i j : Fin w) (v : R) :
    fsum w (fun s => fsum w (fun t =>
      if fstep b s = s' ∧ gstep b t = t' then
        (if i = s ∧ j = t then v else S.zero)
      else
        S.zero)) =
      if fstep b i = s' ∧ gstep b j = t' then v else S.zero := by
  by_cases hf : fstep b i = s'
  · by_cases hg : gstep b j = t'
    · rw [if_pos ⟨hf, hg⟩]
      have hinner (s : Fin w) :
          fsum w (fun t =>
            if fstep b s = s' ∧ gstep b t = t' then
              (if i = s ∧ j = t then v else S.zero)
            else
              S.zero) =
          (if i = s then
            fsum w (fun t => if j = t then v else S.zero)
          else
            S.zero) := by
        by_cases hs : i = s
        · rw [if_pos hs]
          apply fsum_congr
          intro t
          have hfs : fstep b s = s' := by simpa [hs] using hf
          by_cases ht : j = t
          · have hgt : gstep b t = t' := by simpa [ht] using hg
            simp [hs, ht, hfs, hgt]
          · simp [hs, ht]
        · rw [if_neg hs]
          have hzero :
              (fun t : Fin w =>
                if fstep b s = s' ∧ gstep b t = t' then
                  (if i = s ∧ j = t then v else S.zero)
                else
                  S.zero) =
                (fun _ : Fin w => S.zero) := by
            funext t
            simp [hs]
          rw [hzero, fsum_zero]
      rw [fsum_congr w _ _ hinner]
      have houter :
          (fun s : Fin w =>
            if i = s then fsum w (fun t => if j = t then v else S.zero)
            else S.zero) =
          (fun s : Fin w => if i = s then v else S.zero) := by
        funext s
        rw [fsum_ite_eq_right w j (fun _ => v)]
      rw [houter, fsum_ite_eq_right]
    · rw [if_neg (fun h => hg h.2)]
      have hzero (s : Fin w) :
          fsum w (fun t =>
            if fstep b s = s' ∧ gstep b t = t' then
              (if i = s ∧ j = t then v else S.zero)
            else
              S.zero) = S.zero := by
        have hfun :
            (fun t : Fin w =>
              if fstep b s = s' ∧ gstep b t = t' then
                (if i = s ∧ j = t then v else S.zero)
              else
                S.zero) =
              (fun _ : Fin w => S.zero) := by
          funext t
          by_cases ht : j = t
          · have hgt : ¬ gstep b t = t' := by simpa [ht] using hg
            simp [ht, hgt]
          · simp [ht]
        rw [hfun, fsum_zero]
      rw [fsum_congr w _ _ hzero, fsum_zero]
  · rw [if_neg (fun h => hf h.1)]
    have hzero (s : Fin w) :
        fsum w (fun t =>
          if fstep b s = s' ∧ gstep b t = t' then
            (if i = s ∧ j = t then v else S.zero)
          else
            S.zero) = S.zero := by
      have hfun :
          (fun t : Fin w =>
            if fstep b s = s' ∧ gstep b t = t' then
              (if i = s ∧ j = t then v else S.zero)
            else
              S.zero) =
            (fun _ : Fin w => S.zero) := by
        funext t
        by_cases hs : i = s
        · have hfs : ¬ fstep b s = s' := by simpa [hs] using hf
          simp [hs, hfs]
        · simp [hs]
      rw [hfun, fsum_zero]
    rw [fsum_congr w _ _ hzero, fsum_zero]

structure Layer (w : Nat) (R : Type) where
  f : Bool → Fin w → Fin w
  g : Bool → Fin w → Fin w
  weight : Bool → R

def bitStrings : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (bitStrings n).map (fun bits => bits ++ [false]) ++
        (bitStrings n).map (fun bits => bits ++ [true])

theorem mem_bitStrings_length {n : Nat} {bits : List Bool}
    (h : bits ∈ bitStrings n) : bits.length = n := by
  induction n generalizing bits with
  | zero =>
      simp only [bitStrings, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      rfl
  | succ n ih =>
      simp only [bitStrings, List.mem_append, List.mem_map] at h
      rcases h with ⟨tail, htail, rfl⟩ | ⟨tail, htail, rfl⟩ <;>
        simp [ih htail]

theorem bitStrings_card (n : Nat) : (bitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bitStrings, List.length_append, List.length_map, ih]
      rw [Nat.pow_succ]
      omega

def weightProd : {w : Nat} → List (Layer w R) → List Bool → R
  | _, [], [] => S.one
  | _, L :: Ls, b :: bs =>
      S.mul (L.weight b) (weightProd Ls bs)
  | _, _, _ => S.one

def runF : {w : Nat} → List (Layer w R) → Fin w → List Bool → Fin w
  | _, [], s, _ => s
  | _, L :: Ls, s, b :: bs => runF Ls (L.f b s) bs
  | _, _ :: _, s, [] => s

def runG : {w : Nat} → List (Layer w R) → Fin w → List Bool → Fin w
  | _, [], s, _ => s
  | _, L :: Ls, s, b :: bs => runG Ls (L.g b s) bs
  | _, _ :: _, s, [] => s

theorem weightProd_append_last {w : Nat}
    (layers : List (Layer w R)) (L : Layer w R)
    (bits : List Bool) (b : Bool) (hlen : bits.length = layers.length) :
    weightProd (layers ++ [L]) (bits ++ [b]) =
      S.mul (weightProd layers bits) (L.weight b) := by
  induction layers generalizing bits with
  | nil =>
      cases bits with
      | nil => simp [weightProd, S.one_mul, S.mul_one]
      | cons _ _ => simp at hlen
  | cons L0 rest ih =>
      cases bits with
      | nil => simp at hlen
      | cons b0 bs =>
          simp only [List.cons_append, List.length_cons] at hlen ⊢
          have htail : bs.length = rest.length := by omega
          change S.mul (L0.weight b0)
              (weightProd (rest ++ [L]) (bs ++ [b])) =
            S.mul (S.mul (L0.weight b0) (weightProd rest bs)) (L.weight b)
          rw [ih bs htail, S.mul_assoc]

omit S in
theorem runF_append_last {w : Nat}
    (layers : List (Layer w R)) (L : Layer w R)
    (s0 : Fin w) (bits : List Bool) (b : Bool)
    (hlen : bits.length = layers.length) :
    runF (layers ++ [L]) s0 (bits ++ [b]) =
      L.f b (runF layers s0 bits) := by
  induction layers generalizing s0 bits with
  | nil =>
      cases bits with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons L0 rest ih =>
      cases bits with
      | nil => simp at hlen
      | cons b0 bs =>
          simp only [List.cons_append, List.length_cons] at hlen ⊢
          have htail : bs.length = rest.length := by omega
          exact ih (L0.f b0 s0) bs htail

omit S in
theorem runG_append_last {w : Nat}
    (layers : List (Layer w R)) (L : Layer w R)
    (z : Fin w) (bits : List Bool) (b : Bool)
    (hlen : bits.length = layers.length) :
    runG (layers ++ [L]) z (bits ++ [b]) =
      L.g b (runG layers z bits) := by
  induction layers generalizing z bits with
  | nil =>
      cases bits with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons L0 rest ih =>
      cases bits with
      | nil => simp at hlen
      | cons b0 bs =>
          simp only [List.cons_append, List.length_cons] at hlen ⊢
          have htail : bs.length = rest.length := by omega
          exact ih (L0.g b0 z) bs htail

abbrev TripleTable (w : Nat) (R : Type) :=
  Fin w → Fin w → Fin w → R

def tripleInit {w : Nat} (s0 : Fin w) : TripleTable w R :=
  fun s t z => if s0 = s ∧ z = t then S.one else S.zero

def boundedSum (f : Bool → R) : R :=
  S.add (f false) (f true)

def tripleGather {w : Nat} (L : Layer w R)
    (D : TripleTable w R) : TripleTable w R :=
  fun s' t' z =>
    fsum w fun s =>
      fsum w fun t =>
        boundedSum fun b =>
          if L.f b s = s' ∧ L.g b t = t' then
            S.mul (D s t z) (L.weight b)
          else
            S.zero

def sameDPAux {w : Nat} (s0 : Fin w) :
    List (Layer w R) → TripleTable w R
  | [] => tripleInit s0
  | L :: revPrefix => tripleGather L (sameDPAux s0 revPrefix)

def sameDP {w : Nat} (s0 : Fin w)
    (layers : List (Layer w R)) : TripleTable w R :=
  sameDPAux s0 layers.reverse

def sameOrderSpec {w : Nat} (s0 : Fin w)
    (layers : List (Layer w R)) : TripleTable w R :=
  fun s t z =>
    lsum ((bitStrings layers.length).map fun bits =>
      if runF layers s0 bits = s ∧ runG layers z bits = t then
        weightProd layers bits
      else
        S.zero)

theorem sameOrderSpec_append_last {w : Nat} (s0 : Fin w)
    (pref : List (Layer w R)) (L : Layer w R) (s t z : Fin w) :
    sameOrderSpec s0 (pref ++ [L]) s t z =
      S.add
        (lsum ((bitStrings pref.length).map fun bits =>
          if L.f false (runF pref s0 bits) = s ∧
              L.g false (runG pref z bits) = t then
            S.mul (weightProd pref bits) (L.weight false)
          else
            S.zero))
        (lsum ((bitStrings pref.length).map fun bits =>
          if L.f true (runF pref s0 bits) = s ∧
              L.g true (runG pref z bits) = t then
            S.mul (weightProd pref bits) (L.weight true)
          else
            S.zero)) := by
  unfold sameOrderSpec
  rw [List.length_append, List.length_singleton]
  change lsum (((bitStrings (pref.length + 1)).map fun bits =>
      if runF (pref ++ [L]) s0 bits = s ∧
          runG (pref ++ [L]) z bits = t then
        weightProd (pref ++ [L]) bits
      else
        S.zero)) = _
  rw [bitStrings, List.map_append, lsum_append]
  have hbranch (b : Bool) :
      lsum (((bitStrings pref.length).map (fun bits => bits ++ [b])).map
          (fun bits =>
            if runF (pref ++ [L]) s0 bits = s ∧
                runG (pref ++ [L]) z bits = t then
              weightProd (pref ++ [L]) bits
            else
              S.zero)) =
      lsum ((bitStrings pref.length).map fun bits =>
        if L.f b (runF pref s0 bits) = s ∧
            L.g b (runG pref z bits) = t then
          S.mul (weightProd pref bits) (L.weight b)
        else
          S.zero) := by
    rw [List.map_map]
    apply lsum_map_congr
    intro bits hbits
    have hlen : bits.length = pref.length := mem_bitStrings_length hbits
    change (if runF (pref ++ [L]) s0 (bits ++ [b]) = s ∧
          runG (pref ++ [L]) z (bits ++ [b]) = t then
        weightProd (pref ++ [L]) (bits ++ [b])
      else
        S.zero) =
      (if L.f b (runF pref s0 bits) = s ∧
          L.g b (runG pref z bits) = t then
        S.mul (weightProd pref bits) (L.weight b)
      else
        S.zero)
    rw [runF_append_last pref L s0 bits b hlen,
      runG_append_last pref L z bits b hlen,
      weightProd_append_last pref L bits b hlen]
  rw [hbranch false, hbranch true]

theorem tripleGather_bit_eq_spec {w : Nat} (s0 z : Fin w)
    (pref : List (Layer w R)) (L : Layer w R) (b : Bool)
    (s' t' : Fin w) :
    fsum w (fun s => fsum w (fun t =>
      if L.f b s = s' ∧ L.g b t = t' then
        S.mul (sameOrderSpec s0 pref s t z) (L.weight b)
      else
        S.zero)) =
    lsum ((bitStrings pref.length).map fun bits =>
      if L.f b (runF pref s0 bits) = s' ∧
          L.g b (runG pref z bits) = t' then
        S.mul (weightProd pref bits) (L.weight b)
      else
        S.zero) := by
  let bitsets := bitStrings pref.length
  have hst (s t : Fin w) :
      (if L.f b s = s' ∧ L.g b t = t' then
        S.mul (sameOrderSpec s0 pref s t z) (L.weight b)
      else
        S.zero) =
      lsum (bitsets.map fun bits =>
        if L.f b s = s' ∧ L.g b t = t' then
          (if runF pref s0 bits = s ∧ runG pref z bits = t then
            S.mul (weightProd pref bits) (L.weight b)
          else
            S.zero)
        else
          S.zero) := by
    by_cases hc : L.f b s = s' ∧ L.g b t = t'
    · rw [if_pos hc]
      simp only [sameOrderSpec, bitsets, if_pos hc]
      rw [← lsum_map_mul_right bitsets
        (fun bits =>
          if runF pref s0 bits = s ∧ runG pref z bits = t then
            weightProd pref bits
          else
            S.zero) (L.weight b)]
      apply lsum_map_congr
      intro bits _
      by_cases hr : runF pref s0 bits = s ∧ runG pref z bits = t
      · simp [hr]
      · simp [hr, S.zero_mul]
    · rw [if_neg hc]
      have hzero :
          (bitsets.map fun bits =>
            if L.f b s = s' ∧ L.g b t = t' then
              (if runF pref s0 bits = s ∧ runG pref z bits = t then
                S.mul (weightProd pref bits) (L.weight b)
              else
                S.zero)
            else
              S.zero) =
          bitsets.map (fun _ => S.zero) := by
        apply List.map_congr_left
        intro bits _
        rw [if_neg hc]
      rw [hzero, lsum_map_zero]
  have houter (s : Fin w) :
      fsum w (fun t =>
        if L.f b s = s' ∧ L.g b t = t' then
          S.mul (sameOrderSpec s0 pref s t z) (L.weight b)
        else
          S.zero) =
      fsum w (fun t =>
        lsum (bitsets.map fun bits =>
          if L.f b s = s' ∧ L.g b t = t' then
            (if runF pref s0 bits = s ∧ runG pref z bits = t then
              S.mul (weightProd pref bits) (L.weight b)
            else
              S.zero)
          else
            S.zero)) :=
    fsum_congr w _ _ (hst s)
  rw [fsum_congr w _ _ houter]
  rw [fsum_fsum_lsum_fubini w bitsets
    (fun s t bits =>
      if L.f b s = s' ∧ L.g b t = t' then
        (if runF pref s0 bits = s ∧ runG pref z bits = t then
          S.mul (weightProd pref bits) (L.weight b)
        else
          S.zero)
      else
        S.zero)]
  apply lsum_map_congr
  intro bits _
  exact fsum_fsum_step_collapse w L.f L.g b s' t'
    (runF pref s0 bits) (runG pref z bits)
    (S.mul (weightProd pref bits) (L.weight b))

theorem sameDPAux_eq_spec {w : Nat} (s0 : Fin w)
    (revLayers : List (Layer w R)) :
    sameDPAux s0 revLayers = sameOrderSpec s0 revLayers.reverse := by
  induction revLayers with
  | nil =>
      funext s t z
      simp only [sameDPAux, sameOrderSpec, tripleInit, bitStrings,
        List.reverse_nil, List.length_nil, List.map_cons, List.map_nil, runF, runG,
        weightProd, lsum]
      rw [S.add_zero]
  | cons L revPrefix ih =>
      funext s' t' z
      change tripleGather L (sameDPAux s0 revPrefix) s' t' z =
        sameOrderSpec s0 (L :: revPrefix).reverse s' t' z
      rw [ih, List.reverse_cons, sameOrderSpec_append_last]
      unfold tripleGather boundedSum
      rw [fsum_fsum_add]
      rw [tripleGather_bit_eq_spec s0 z revPrefix.reverse L false s' t',
        tripleGather_bit_eq_spec s0 z revPrefix.reverse L true s' t']

theorem sameDP_eq_spec {w : Nat} (s0 : Fin w) (layers : List (Layer w R)) :
    sameDP s0 layers = sameOrderSpec s0 layers := by
  unfold sameDP
  simpa using sameDPAux_eq_spec s0 layers.reverse

theorem sameDP_entry {w : Nat} (s0 : Fin w) (layers : List (Layer w R))
    (s t z : Fin w) :
    sameDP s0 layers s t z =
      lsum ((bitStrings layers.length).map fun bits =>
        if runF layers s0 bits = s ∧ runG layers z bits = t then
          weightProd layers bits
        else
          S.zero) :=
  congrFun (congrFun (congrFun (sameDP_eq_spec s0 layers) s) t) z

def runGRev {w : Nat} (layers : List (Layer w R))
    (z : Fin w) (bits : List Bool) : Fin w :=
  runG layers.reverse z bits.reverse

def bitStringsHead : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (bitStringsHead n).map (fun bits => false :: bits) ++
        (bitStringsHead n).map (fun bits => true :: bits)

theorem mem_bitStringsHead_length {n : Nat} {bits : List Bool}
    (h : bits ∈ bitStringsHead n) : bits.length = n := by
  induction n generalizing bits with
  | zero =>
      simp only [bitStringsHead, List.mem_cons, List.not_mem_nil, or_false] at h
      subst h
      rfl
  | succ n ih =>
      simp only [bitStringsHead, List.mem_append, List.mem_map] at h
      rcases h with ⟨tail, htail, rfl⟩ | ⟨tail, htail, rfl⟩ <;>
        simp [ih htail]

theorem bitStringsHead_card (n : Nat) :
    (bitStringsHead n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bitStringsHead, List.length_append, List.length_map, ih]
      rw [Nat.pow_succ]
      omega

omit S in
theorem runGRev_cons {w : Nat} (L : Layer w R)
    (rest : List (Layer w R)) (z : Fin w) (b : Bool)
    (tail : List Bool) (hlen : tail.length = rest.length) :
    runGRev (L :: rest) z (b :: tail) =
      L.g b (runGRev rest z tail) := by
  unfold runGRev
  rw [List.reverse_cons, List.reverse_cons]
  have hrlen : tail.reverse.length = rest.reverse.length := by
    simpa using hlen
  rw [runG_append_last rest.reverse L z tail.reverse b hrlen]

abbrev PairTable (w : Nat) (R : Type) :=
  Fin w → Fin w → R

def pairInit {w : Nat} : PairTable w R :=
  fun a c => if a = c then S.one else S.zero

def pairStep {w : Nat} (L : Layer w R)
    (D : PairTable w R) : PairTable w R :=
  fun a c =>
    fsum w fun c' =>
      boundedSum fun b =>
        if L.g b c' = c then
          S.mul (D (L.f b a) c') (L.weight b)
        else
          S.zero

def reverseDPAux {w : Nat} :
    List (Layer w R) → PairTable w R
  | [] => pairInit
  | L :: rest => pairStep L (reverseDPAux rest)

def reverseDP {w : Nat} (layers : List (Layer w R)) : PairTable w R :=
  reverseDPAux layers

def reverseSpec {w : Nat} (layers : List (Layer w R))
    (a c : Fin w) : R :=
  lsum ((bitStringsHead layers.length).map fun bits =>
    if runGRev layers (runF layers a bits) bits = c then
      weightProd layers bits
    else
      S.zero)

def allPairs (w : Nat) : List (Fin w × Fin w) :=
  (List.finRange w).flatMap fun a =>
    (List.finRange w).map fun c => (a, c)

def allTriples (w : Nat) : List (Fin w × Fin w × Fin w) :=
  (allPairs w).flatMap fun p =>
    (List.finRange w).map fun z => (p.1, p.2, z)

theorem length_flatMap_of_length {α β : Type} (xs : List α)
    (f : α → List β) (m : Nat) (hf : ∀ x, x ∈ xs → (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : (f x).length = m := hf x (by simp)
      have htail : ∀ y, y ∈ xs → (f y).length = m := by
        intro y hy
        exact hf y (by simp [hy])
      simp only [List.flatMap_cons, List.length_cons, List.length_append, hx, ih htail]
      rw [Nat.add_mul]
      omega

theorem allPairs_length (w : Nat) : (allPairs w).length = w * w := by
  unfold allPairs
  rw [length_flatMap_of_length (List.finRange w)
    (fun a => (List.finRange w).map fun c => (a, c)) w]
  · simp
  · intro a _
    simp

theorem allTriples_length (w : Nat) :
    (allTriples w).length = w * w * w := by
  unfold allTriples
  rw [length_flatMap_of_length (allPairs w)
    (fun p => (List.finRange w).map fun z => (p.1, p.2, z)) w]
  · rw [allPairs_length]
  · intro p _
    simp

def sameTransitions {w : Nat} (L : Layer w R)
    (D : TripleTable w R) :
    List (((Fin w × Fin w × Fin w) × R)) :=
  (allTriples w).flatMap fun (s, t, z) =>
    [ ((L.f false s, L.g false t, z),
        S.mul (D s t z) (L.weight false)),
      ((L.f true s, L.g true t, z),
        S.mul (D s t z) (L.weight true)) ]

theorem sameTransitions_length {w : Nat} (L : Layer w R)
    (D : TripleTable w R) :
    (sameTransitions L D).length = 2 * (w * w * w) := by
  unfold sameTransitions
  rw [length_flatMap_of_length (allTriples w) _ 2]
  · rw [allTriples_length]
    omega
  · intro x _
    simp

def reverseTransitions {w : Nat} (L : Layer w R)
    (D : PairTable w R) :
    List (((Fin w × Fin w) × R)) :=
  (allPairs w).flatMap fun (a, c') =>
    [ ((a, L.g false c'),
        S.mul (D (L.f false a) c') (L.weight false)),
      ((a, L.g true c'),
        S.mul (D (L.f true a) c') (L.weight true)) ]

theorem reverseTransitions_length {w : Nat} (L : Layer w R)
    (D : PairTable w R) :
    (reverseTransitions L D).length = 2 * (w * w) := by
  unfold reverseTransitions
  rw [length_flatMap_of_length (allPairs w) _ 2]
  · rw [allPairs_length]
    omega
  · intro x _
    simp

theorem fsum_step_collapse (w : Nat)
    (gstep : Bool → Fin w → Fin w) (b : Bool)
    (c i : Fin w) (v : R) :
    fsum w (fun c' =>
      if gstep b c' = c then
        (if i = c' then v else S.zero)
      else
        S.zero) =
      if gstep b i = c then v else S.zero := by
  by_cases hg : gstep b i = c
  · rw [if_pos hg]
    have hfun :
        (fun c' : Fin w =>
          if gstep b c' = c then
            (if i = c' then v else S.zero)
          else
            S.zero) =
        (fun c' : Fin w => if i = c' then v else S.zero) := by
      funext c'
      by_cases hci : i = c'
      · have hgc : gstep b c' = c := by simpa [hci] using hg
        simp [hci, hgc]
      · simp [hci]
    rw [hfun, fsum_ite_eq_right]
  · rw [if_neg hg]
    have hfun :
        (fun c' : Fin w =>
          if gstep b c' = c then
            (if i = c' then v else S.zero)
          else
            S.zero) =
        (fun _ : Fin w => S.zero) := by
      funext c'
      by_cases hci : i = c'
      · have hgc : ¬ gstep b c' = c := by simpa [hci] using hg
        simp [hgc]
      · simp [hci]
    rw [hfun, fsum_zero]

theorem reverseSpec_cons {w : Nat} (L : Layer w R)
    (rest : List (Layer w R)) (a c : Fin w) :
    reverseSpec (L :: rest) a c =
      S.add
        (lsum ((bitStringsHead rest.length).map fun tail =>
          if runGRev (L :: rest) (runF (L :: rest) a (false :: tail))
              (false :: tail) = c then
            S.mul (L.weight false) (weightProd rest tail)
          else
            S.zero))
        (lsum ((bitStringsHead rest.length).map fun tail =>
          if runGRev (L :: rest) (runF (L :: rest) a (true :: tail))
              (true :: tail) = c then
            S.mul (L.weight true) (weightProd rest tail)
          else
            S.zero)) := by
  unfold reverseSpec
  change lsum (((bitStringsHead (rest.length + 1)).map fun bits =>
      if runGRev (L :: rest) (runF (L :: rest) a bits) bits = c then
        weightProd (L :: rest) bits
      else
        S.zero)) = _
  rw [bitStringsHead, List.map_append, lsum_append]
  have hbranch (b : Bool) :
      lsum (((bitStringsHead rest.length).map (fun tail => b :: tail)).map
          (fun bits =>
            if runGRev (L :: rest) (runF (L :: rest) a bits) bits = c then
              weightProd (L :: rest) bits
            else
              S.zero)) =
      lsum ((bitStringsHead rest.length).map fun tail =>
        if runGRev (L :: rest) (runF (L :: rest) a (b :: tail))
            (b :: tail) = c then
          S.mul (L.weight b) (weightProd rest tail)
        else
          S.zero) := by
    rw [List.map_map]
    apply lsum_map_congr
    intro tail htail
    have hlen : tail.length = rest.length := mem_bitStringsHead_length htail
    change (if runGRev (L :: rest)
          (runF (L :: rest) a (b :: tail)) (b :: tail) = c then
        weightProd (L :: rest) (b :: tail)
      else
        S.zero) =
      (if runGRev (L :: rest) (runF (L :: rest) a (b :: tail))
          (b :: tail) = c then
        S.mul (L.weight b) (weightProd rest tail)
      else
        S.zero)
    rw [runGRev_cons L rest (runF (L :: rest) a (b :: tail)) b tail hlen]
    rfl
  rw [hbranch false, hbranch true]

theorem pairStep_bit_eq_spec {w : Nat} (L : Layer w R)
    (rest : List (Layer w R)) (b : Bool) (a c : Fin w) :
    fsum w (fun c' =>
      if L.g b c' = c then
        S.mul (reverseSpec rest (L.f b a) c') (L.weight b)
      else
        S.zero) =
    lsum ((bitStringsHead rest.length).map fun tail =>
      if runGRev (L :: rest) (runF (L :: rest) a (b :: tail))
          (b :: tail) = c then
        S.mul (L.weight b) (weightProd rest tail)
      else
        S.zero) := by
  let bitsets := bitStringsHead rest.length
  have hst (c' : Fin w) :
      (if L.g b c' = c then
        S.mul (reverseSpec rest (L.f b a) c') (L.weight b)
      else
        S.zero) =
      lsum (bitsets.map fun tail =>
        if L.g b c' = c then
          (if runGRev rest (runF rest (L.f b a) tail) tail = c' then
            S.mul (weightProd rest tail) (L.weight b)
          else
            S.zero)
        else
          S.zero) := by
    by_cases hc : L.g b c' = c
    · rw [if_pos hc]
      simp only [reverseSpec, bitsets, if_pos hc]
      rw [← lsum_map_mul_right bitsets
        (fun tail =>
          if runGRev rest (runF rest (L.f b a) tail) tail = c' then
            weightProd rest tail
          else
            S.zero) (L.weight b)]
      apply lsum_map_congr
      intro tail _
      by_cases hr : runGRev rest (runF rest (L.f b a) tail) tail = c'
      · simp [hr]
      · simp [hr, S.zero_mul]
    · rw [if_neg hc]
      have hzero :
          (bitsets.map fun tail =>
            if L.g b c' = c then
              (if runGRev rest (runF rest (L.f b a) tail) tail = c' then
                S.mul (weightProd rest tail) (L.weight b)
              else
                S.zero)
            else
              S.zero) =
          bitsets.map (fun _ => S.zero) := by
        apply List.map_congr_left
        intro tail _
        rw [if_neg hc]
      rw [hzero, lsum_map_zero]
  rw [fsum_congr w _ _ hst]
  rw [fsum_lsum_fubini w bitsets
    (fun c' tail =>
      if L.g b c' = c then
        (if runGRev rest (runF rest (L.f b a) tail) tail = c' then
          S.mul (weightProd rest tail) (L.weight b)
        else
          S.zero)
      else
        S.zero)]
  apply lsum_map_congr
  intro tail htail
  have hlen : tail.length = rest.length := mem_bitStringsHead_length htail
  rw [runGRev_cons L rest (runF (L :: rest) a (b :: tail)) b tail hlen]
  simp only [runF]
  rw [fsum_step_collapse w L.g b c
    (runGRev rest (runF rest (L.f b a) tail) tail)
    (S.mul (weightProd rest tail) (L.weight b))]
  rw [S.mul_comm]

theorem reverseDP_eq_spec {w : Nat} (layers : List (Layer w R)) :
    reverseDP layers = reverseSpec layers := by
  unfold reverseDP
  induction layers with
  | nil =>
      funext a c
      simp only [reverseDPAux, pairInit, reverseSpec, bitStringsHead,
        List.length_nil, List.map_cons, List.map_nil, runF, runGRev,
        runG, List.reverse_nil, weightProd, lsum]
      rw [S.add_zero]
  | cons L rest ih =>
      funext a c
      change pairStep L (reverseDPAux rest) a c = reverseSpec (L :: rest) a c
      rw [ih, reverseSpec_cons]
      unfold pairStep boundedSum
      rw [fsum_add]
      rw [pairStep_bit_eq_spec L rest false a c,
        pairStep_bit_eq_spec L rest true a c]

theorem reverseDP_entry {w : Nat} (layers : List (Layer w R))
    (a c : Fin w) :
    reverseDP layers a c =
      lsum ((bitStringsHead layers.length).map fun bits =>
        if runGRev layers (runF layers a bits) bits = c then
          weightProd layers bits
        else
          S.zero) :=
  congrFun (congrFun (reverseDP_eq_spec layers) a) c

end Laws

end PNP.SameOrderDP

#print axioms PNP.SameOrderDP.sameDP_eq_spec
#print axioms PNP.SameOrderDP.sameDP_entry
#print axioms PNP.SameOrderDP.reverseDP_eq_spec
#print axioms PNP.SameOrderDP.reverseDP_entry
