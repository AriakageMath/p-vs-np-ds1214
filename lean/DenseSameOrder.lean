import Lean

namespace PNP.DenseSameOrder

/-!
Dense same-order two-pass recurrences over an arbitrary commutative semiring.

For each layer and bit `b`, `M_b` and `N_b` are `w × w` transfer matrices
with rows indexed by old states and columns by new states.  The triple table
`denseDP s0 layers s t z` starts at `(s0, z, z)` and updates both state axes
by dense contraction.  `denseDP_eq_pathSum` proves that after an arbitrary
layer list it equals the sum over all bit strings of the bit weights times
the corresponding row-to-column matrix-product entries.

The operation-count definitions count the contraction/update terms in this
staged recurrence; `denseLayerOps_le_eight_mul_pow_four` gives the explicit
per-layer `O(w^4)` upper bound for positive width.
-/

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

theorem mul_four_rotate (a b c d : R) :
    S.mul (S.mul (S.mul a b) c) d =
      S.mul (S.mul a (S.mul b d)) c := by
  rw [S.mul_assoc (S.mul a b) c d]
  rw [S.mul_assoc a b (S.mul c d)]
  rw [S.mul_comm c d]
  rw [← S.mul_assoc b d c]
  rw [← S.mul_assoc a (S.mul b d) c]

theorem weight_contract_step (wb W P Q : R) :
    S.mul wb (S.mul (S.mul W P) Q) =
      S.mul (S.mul (S.mul W wb) P) Q := by
  rw [← S.mul_assoc wb (S.mul W P) Q]
  rw [← S.mul_assoc wb W P]
  rw [S.mul_comm wb W]

def lsum : List R → R
  | [] => S.zero
  | x :: xs => S.add x (lsum xs)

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

theorem fsum_lsum_fubini {α : Type} (w : Nat) (xs : List α)
    (f : Fin w → α → R) :
    fsum w (fun i => lsum (xs.map (fun x => f i x))) =
      lsum (xs.map (fun x => fsum w (fun i => f i x))) :=
  lsum_fubini (List.finRange w) xs f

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
  rw [hfun]
  unfold fsum
  apply lsum_map_ite_eq_of_nodup (List.finRange w) (finRange_nodup w) i
    (mem_finRange i) f

theorem fsum_ite_eq_left (w : Nat) (i : Fin w) (f : Fin w → R) :
    fsum w (fun j => if j = i then f j else S.zero) = f i := by
  have hfun :
      (fun j : Fin w => if j = i then f j else S.zero) =
        (fun j : Fin w => if i = j then f j else S.zero) := by
    funext j
    by_cases h : j = i
    · subst h
      simp
    · have hne : i ≠ j := fun h' => h h'.symm
      rw [if_neg h, if_neg hne]
  rw [hfun, fsum_ite_eq_right]

end Laws

abbrev Mat (w : Nat) (R : Type) := Fin w → Fin w → R

section Matrices

variable {R : Type} [S : CommSemiring R]

def matOne (w : Nat) : Mat w R :=
  fun i j => if i = j then S.one else S.zero

def matMul {w : Nat} (A B : Mat w R) : Mat w R :=
  fun i j => fsum w (fun k => S.mul (A i k) (B k j))

theorem matMul_assoc {w : Nat} (A B C : Mat w R) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  unfold matMul
  have hleft :
      fsum w (fun k => S.mul
        (fsum w (fun l => S.mul (A i l) (B l k))) (C k j)) =
      fsum w (fun k => fsum w (fun l =>
        S.mul (S.mul (A i l) (B l k)) (C k j))) := by
    apply fsum_congr
    intro k
    exact (fsum_mul_right (S := S) w _ _).symm
  rw [hleft]
  have hfubini :
      fsum w (fun k => fsum w (fun l =>
        S.mul (S.mul (A i l) (B l k)) (C k j))) =
      fsum w (fun l => fsum w (fun k =>
        S.mul (S.mul (A i l) (B l k)) (C k j))) := by
    rw [show fsum w (fun k => fsum w (fun l =>
        S.mul (S.mul (A i l) (B l k)) (C k j))) =
      lsum (List.finRange w |>.map (fun k =>
        lsum (List.finRange w |>.map (fun l =>
          S.mul (S.mul (A i l) (B l k)) (C k j))))) from rfl]
    exact lsum_fubini (List.finRange w) (List.finRange w)
      (fun k l => S.mul (S.mul (A i l) (B l k)) (C k j))
  rw [hfubini]
  apply fsum_congr
  intro l
  have hfun :
      (fun k => S.mul (S.mul (A i l) (B l k)) (C k j)) =
        (fun k => S.mul (A i l) (S.mul (B l k) (C k j))) := by
    funext k
    exact S.mul_assoc (A i l) (B l k) (C k j)
  rw [hfun, fsum_mul_left]

theorem matMul_one_right {w : Nat} (A : Mat w R) :
    matMul A (matOne w) = A := by
  funext i j
  unfold matMul matOne
  have hfun :
      (fun k : Fin w => S.mul (A i k) (if k = j then S.one else S.zero)) =
        (fun k : Fin w => if k = j then S.mul (A i k) S.one else S.zero) := by
    funext k
    by_cases h : k = j
    · simp [h]
    · simp [h, S.mul_zero]
  rw [hfun, fsum_ite_eq_left]
  exact S.mul_one (A i j)

theorem matMul_one_left {w : Nat} (A : Mat w R) :
    matMul (matOne w) A = A := by
  funext i j
  unfold matMul matOne
  have hfun :
      (fun k : Fin w => S.mul (if i = k then S.one else S.zero) (A k j)) =
        (fun k : Fin w => if i = k then S.mul S.one (A k j) else S.zero) := by
    funext k
    by_cases h : i = k
    · simp [h]
    · simp [h, S.zero_mul]
  rw [hfun, fsum_ite_eq_right]
  exact S.one_mul (A i j)

end Matrices

structure Layer (w : Nat) (R : Type) where
  weight0 : R
  weight1 : R
  M0 : Mat w R
  M1 : Mat w R
  N0 : Mat w R
  N1 : Mat w R

namespace Layer

variable {w : Nat} {R : Type} (L : Layer w R)

def bitWeight (b : Bool) : R :=
  if b then L.weight1 else L.weight0

def bitM (b : Bool) : Mat w R :=
  if b then L.M1 else L.M0

def bitN (b : Bool) : Mat w R :=
  if b then L.N1 else L.N0

end Layer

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

theorem bitStrings_length (n : Nat) : (bitStrings n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bitStrings, List.length_append, List.length_map, ih]
      rw [Nat.pow_succ]
      omega

section DenseSemantics

variable {R : Type} [S : CommSemiring R]

def weightProd {w : Nat} :
    List (Layer w R) → List Bool → R
  | [], [] => S.one
  | L :: Ls, b :: bs =>
      S.mul (L.bitWeight b) (weightProd Ls bs)
  | _, _ => S.one

def matrixProd {w : Nat}
    (choose : Layer w R → Bool → Mat w R) :
    List (Layer w R) → List Bool → Mat w R
  | [], [] => matOne w
  | L :: Ls, b :: bs => matMul (choose L b) (matrixProd choose Ls bs)
  | _, _ => matOne w

def mProd {w : Nat} (layers : List (Layer w R)) (bits : List Bool) : Mat w R :=
  matrixProd (fun L b => L.bitM b) layers bits

def nProd {w : Nat} (layers : List (Layer w R)) (bits : List Bool) : Mat w R :=
  matrixProd (fun L b => L.bitN b) layers bits

theorem weightProd_append_last {w : Nat}
    (layers : List (Layer w R)) (L : Layer w R)
    (bits : List Bool) (b : Bool) (hlen : bits.length = layers.length) :
    weightProd (layers ++ [L]) (bits ++ [b]) =
      S.mul (weightProd layers bits) (L.bitWeight b) := by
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
          change S.mul (L0.bitWeight b0)
              (weightProd (rest ++ [L]) (bs ++ [b])) =
            S.mul (S.mul (L0.bitWeight b0) (weightProd rest bs))
              (L.bitWeight b)
          rw [ih bs htail, S.mul_assoc]

theorem matrixProd_append_last {w : Nat}
    (choose : Layer w R → Bool → Mat w R)
    (layers : List (Layer w R)) (L : Layer w R)
    (bits : List Bool) (b : Bool) (hlen : bits.length = layers.length) :
    matrixProd choose (layers ++ [L]) (bits ++ [b]) =
      matMul (matrixProd choose layers bits) (choose L b) := by
  induction layers generalizing bits with
  | nil =>
      cases bits with
      | nil =>
          simp only [List.nil_append, List.singleton_append]
          change matMul (choose L b) (matOne w) =
            matMul (matOne w) (choose L b)
          rw [matMul_one_right, matMul_one_left]
      | cons _ _ => simp at hlen
  | cons L0 rest ih =>
      cases bits with
      | nil => simp at hlen
      | cons b0 bs =>
          simp only [List.cons_append, List.length_cons] at hlen ⊢
          have htail : bs.length = rest.length := by omega
          change matMul (choose L0 b0)
              (matrixProd choose (rest ++ [L]) (bs ++ [b])) =
            matMul (matMul (choose L0 b0) (matrixProd choose rest bs))
              (choose L b)
          rw [ih bs htail, matMul_assoc]

theorem mProd_append_last {w : Nat}
    (layers : List (Layer w R)) (L : Layer w R)
    (bits : List Bool) (b : Bool) (hlen : bits.length = layers.length) :
    mProd (layers ++ [L]) (bits ++ [b]) =
      matMul (mProd layers bits) (L.bitM b) :=
  matrixProd_append_last (fun L' b' => L'.bitM b') layers L bits b hlen

theorem nProd_append_last {w : Nat}
    (layers : List (Layer w R)) (L : Layer w R)
    (bits : List Bool) (b : Bool) (hlen : bits.length = layers.length) :
    nProd (layers ++ [L]) (bits ++ [b]) =
      matMul (nProd layers bits) (L.bitN b) :=
  matrixProd_append_last (fun L' b' => L'.bitN b') layers L bits b hlen

def denseEntry {w : Nat} (s0 z s t : Fin w)
    (layers : List (Layer w R)) (bits : List Bool) : R :=
  S.mul (S.mul (weightProd layers bits) (mProd layers bits s0 s))
    (nProd layers bits z t)

def denseSpec {w : Nat} (s0 : Fin w) (layers : List (Layer w R))
    (s t z : Fin w) : R :=
  lsum ((bitStrings layers.length).map
    (fun bits => denseEntry s0 z s t layers bits))

def denseInit {w : Nat} (s0 : Fin w) (s t z : Fin w) : R :=
  if s0 = s ∧ z = t then S.one else S.zero

theorem denseInit_eq_spec_nil {w : Nat} (s0 : Fin w) :
    denseInit (S := S) s0 = denseSpec (R := R) s0 [] := by
  funext s t z
  by_cases hs : s0 = s <;> by_cases ht : z = t
  all_goals
    simp [denseInit, denseSpec, denseEntry, bitStrings, weightProd, mProd,
      nProd, matrixProd, matOne, List.length_nil, hs, ht, S.one_mul,
      S.mul_one, S.mul_zero, S.zero_mul, S.add_zero, lsum]

abbrev TripleTable (w : Nat) (R : Type) :=
  Fin w → Fin w → Fin w → R

def contractFirst {w : Nat} (L : Layer w R) (b : Bool)
    (D : TripleTable w R) (s' t z : Fin w) : R :=
  fsum w (fun s => S.mul (D s t z) (L.bitM b s s'))

def contractSecond {w : Nat} (L : Layer w R) (b : Bool)
    (U : TripleTable w R) (s' t' z : Fin w) : R :=
  fsum w (fun t => S.mul (U s' t z) (L.bitN b t t'))

def denseBranch {w : Nat} (L : Layer w R) (b : Bool)
    (D : TripleTable w R) (s' t' z : Fin w) : R :=
  S.mul (L.bitWeight b)
    (contractSecond L b (contractFirst L b D) s' t' z)

def denseStep {w : Nat} (L : Layer w R)
    (D : TripleTable w R) (s' t' z : Fin w) : R :=
  S.add
    (denseBranch L false D s' t' z)
    (denseBranch L true D s' t' z)

def denseRun {w : Nat} (D : TripleTable w R) :
    List (Layer w R) → TripleTable w R
  | [] => D
  | L :: rest => denseRun (denseStep L D) rest

def denseDP {w : Nat} (s0 : Fin w)
    (layers : List (Layer w R)) : TripleTable w R :=
  denseRun (denseInit s0) layers

theorem contractFirst_of_lsum {w : Nat} {α : Type}
    (xs : List α) (W : α → R)
    (P : α → Fin w → Fin w → R) (Q : α → Fin w → R)
    (M : Fin w → Fin w → R) (r s' t : Fin w) :
    fsum w (fun s => S.mul
      (lsum (xs.map (fun x =>
        S.mul (S.mul (W x) (P x r s)) (Q x t))))
      (M s s')) =
    lsum (xs.map (fun x =>
      S.mul (S.mul (W x)
        (fsum w (fun s => S.mul (P x r s) (M s s'))))
        (Q x t))) := by
  have hpull (s : Fin w) :
      S.mul
          (lsum (xs.map (fun x =>
            S.mul (S.mul (W x) (P x r s)) (Q x t))))
          (M s s') =
        lsum (xs.map (fun x =>
          S.mul (S.mul (S.mul (W x) (P x r s)) (Q x t)) (M s s'))) :=
    (lsum_map_mul_right xs _ _).symm
  rw [fsum_congr w _ _ hpull]
  rw [fsum_lsum_fubini]
  apply lsum_map_congr
  intro x _
  rw [fsum_congr w _ _
    (fun s => mul_four_rotate (W x) (P x r s) (Q x t) (M s s'))]
  rw [fsum_mul_right, fsum_mul_left]

theorem contractSecond_of_lsum {w : Nat} {α : Type}
    (xs : List α) (W : α → R) (P : α → R)
    (Q : α → Fin w → R) (N : Fin w → Fin w → R)
    (t' : Fin w) :
    fsum w (fun t => S.mul
      (lsum (xs.map (fun x =>
        S.mul (S.mul (W x) (P x)) (Q x t))))
      (N t t')) =
    lsum (xs.map (fun x =>
      S.mul (S.mul (W x) (P x))
        (fsum w (fun t => S.mul (Q x t) (N t t'))))) := by
  have hpull (t : Fin w) :
      S.mul
          (lsum (xs.map (fun x =>
            S.mul (S.mul (W x) (P x)) (Q x t))))
          (N t t') =
        lsum (xs.map (fun x =>
          S.mul (S.mul (S.mul (W x) (P x)) (Q x t)) (N t t'))) :=
    (lsum_map_mul_right xs _ _).symm
  rw [fsum_congr w _ _ hpull]
  rw [fsum_lsum_fubini]
  apply lsum_map_congr
  intro x _
  have hfun :
      (fun t : Fin w =>
        S.mul (S.mul (S.mul (W x) (P x)) (Q x t)) (N t t')) =
        (fun t : Fin w =>
          S.mul (S.mul (W x) (P x)) (S.mul (Q x t) (N t t'))) := by
    funext t
    exact S.mul_assoc (S.mul (W x) (P x)) (Q x t) (N t t')
  rw [hfun, fsum_mul_left]

theorem denseBranch_eq_appendBits {w : Nat} (s0 z s' t' : Fin w)
    (pref : List (Layer w R)) (L : Layer w R) (b : Bool) :
    denseBranch L b (denseSpec s0 pref) s' t' z =
      lsum ((bitStrings pref.length).map fun bits =>
        denseEntry s0 z s' t' (pref ++ [L]) (bits ++ [b])) := by
  have hfirst (t : Fin w) :
      fsum w (fun s => S.mul
        (lsum ((bitStrings pref.length).map (fun bits =>
          S.mul (S.mul (weightProd pref bits) (mProd pref bits s0 s))
            (nProd pref bits z t))))
        (L.bitM b s s')) =
      lsum ((bitStrings pref.length).map (fun bits =>
        S.mul (S.mul (weightProd pref bits)
          (fsum w (fun s => S.mul
            (mProd pref bits s0 s) (L.bitM b s s'))))
          (nProd pref bits z t))) :=
    contractFirst_of_lsum (bitStrings pref.length) (weightProd pref)
      (fun bits r s => mProd pref bits r s)
      (fun bits t => nProd pref bits z t)
      (L.bitM b) s0 s' t
  unfold denseBranch contractSecond contractFirst denseSpec denseEntry
  simp only [hfirst]
  change S.mul (L.bitWeight b)
      (fsum w (fun t => S.mul
        (lsum ((bitStrings pref.length).map (fun bits =>
          S.mul (S.mul (weightProd pref bits)
            (matMul (mProd pref bits) (L.bitM b) s0 s'))
            (nProd pref bits z t))))
        (L.bitN b t t'))) =
    lsum ((bitStrings pref.length).map fun bits =>
      denseEntry s0 z s' t' (pref ++ [L]) (bits ++ [b]))
  rw [contractSecond_of_lsum (bitStrings pref.length) (weightProd pref)
    (fun bits => matMul (mProd pref bits) (L.bitM b) s0 s')
    (fun bits t => nProd pref bits z t) (L.bitN b) t']
  rw [← lsum_map_mul_left (bitStrings pref.length) (L.bitWeight b)]
  apply lsum_map_congr
  intro bits hbits
  have hlen : bits.length = pref.length := mem_bitStrings_length hbits
  have hW : weightProd (pref ++ [L]) (bits ++ [b]) =
      S.mul (weightProd pref bits) (L.bitWeight b) :=
    weightProd_append_last pref L bits b hlen
  have hM : mProd (pref ++ [L]) (bits ++ [b]) =
      matMul (mProd pref bits) (L.bitM b) :=
    mProd_append_last pref L bits b hlen
  have hN : nProd (pref ++ [L]) (bits ++ [b]) =
      matMul (nProd pref bits) (L.bitN b) :=
    nProd_append_last pref L bits b hlen
  change S.mul (L.bitWeight b)
      (S.mul (S.mul (weightProd pref bits)
        (matMul (mProd pref bits) (L.bitM b) s0 s'))
        (matMul (nProd pref bits) (L.bitN b) z t')) =
    denseEntry s0 z s' t' (pref ++ [L]) (bits ++ [b])
  unfold denseEntry
  rw [hW, hM, hN]
  exact weight_contract_step (L.bitWeight b) (weightProd pref bits)
    (matMul (mProd pref bits) (L.bitM b) s0 s')
    (matMul (nProd pref bits) (L.bitN b) z t')

theorem denseSpec_append_last {w : Nat} (s0 : Fin w)
    (pref : List (Layer w R)) (L : Layer w R) (s' t' z : Fin w) :
    denseSpec s0 (pref ++ [L]) s' t' z =
      denseStep L (denseSpec s0 pref) s' t' z := by
  unfold denseSpec
  rw [List.length_append, List.length_singleton]
  change lsum (((bitStrings (pref.length + 1)).map
      (fun bits => denseEntry s0 z s' t' (pref ++ [L]) bits))) =
    S.add
      (denseBranch L false (denseSpec s0 pref) s' t' z)
      (denseBranch L true (denseSpec s0 pref) s' t' z)
  rw [bitStrings, List.map_append, lsum_append]
  simp only [List.map_map, Function.comp_def]
  rw [← denseBranch_eq_appendBits s0 z s' t' pref L false]
  rw [← denseBranch_eq_appendBits s0 z s' t' pref L true]

theorem denseRun_append_last {w : Nat}
    (D : TripleTable w R) (layers : List (Layer w R)) (L : Layer w R) :
    denseRun D (layers ++ [L]) = denseStep L (denseRun D layers) := by
  induction layers generalizing D with
  | nil => rfl
  | cons L0 rest ih =>
      simp only [List.cons_append, denseRun]
      exact ih (denseStep L0 D)

theorem denseDP_eq_pathSum {w : Nat} (s0 : Fin w)
    (layers : List (Layer w R)) :
    denseDP s0 layers = denseSpec s0 layers := by
  unfold denseDP
  have hrev : ∀ rev : List (Layer w R),
      denseRun (denseInit s0) rev.reverse = denseSpec s0 rev.reverse := by
    intro rev
    induction rev with
    | nil => exact denseInit_eq_spec_nil s0
    | cons L rev ih =>
        rw [List.reverse_cons, denseRun_append_last, ih]
        funext s' t' z
        exact (denseSpec_append_last s0 rev.reverse L s' t' z).symm
  simpa using hrev layers.reverse

theorem denseDP_entry {w : Nat} (s0 : Fin w)
    (layers : List (Layer w R)) (s t z : Fin w) :
    denseDP s0 layers s t z =
      lsum ((bitStrings layers.length).map fun bits =>
        S.mul
          (S.mul (weightProd layers bits)
            (mProd layers bits s0 s))
          (nProd layers bits z t)) := by
  exact congrFun (congrFun (congrFun (denseDP_eq_pathSum s0 layers) s) t) z

-- One axis contraction has `w^3` output entries with `w` terms each.
def contractionTerms (w : Nat) : Nat := w ^ 4

-- Each bit uses two axis contractions, followed by one weight multiplication.
def denseBranchOps (w : Nat) : Nat :=
  2 * contractionTerms w + w ^ 3

-- Two bit branches plus the final branch-add, conservatively counted per layer.
def denseLayerOps (w : Nat) : Nat :=
  2 * denseBranchOps w + w ^ 3

theorem denseLayerOps_eq (w : Nat) :
    denseLayerOps w = 4 * w ^ 4 + 3 * w ^ 3 := by
  simp only [denseLayerOps, denseBranchOps, contractionTerms]
  omega

theorem denseLayerOps_le_eight_mul_pow_four {w : Nat} (hw : 1 ≤ w) :
    denseLayerOps w ≤ 8 * w ^ 4 := by
  rw [denseLayerOps_eq]
  have hpow : w ^ 3 ≤ w ^ 4 := by
    rw [Nat.pow_succ]
    exact Nat.le_mul_of_pos_right _ hw
  omega

omit S in
def denseTotalOps (w : Nat) (layers : List (Layer w R)) : Nat :=
  layers.length * denseLayerOps w

omit S in
theorem denseTotalOps_le {w : Nat} (hw : 1 ≤ w)
    (layers : List (Layer w R)) :
    denseTotalOps w layers ≤ layers.length * (8 * w ^ 4) := by
  exact Nat.mul_le_mul_left layers.length
    (denseLayerOps_le_eight_mul_pow_four hw)

end DenseSemantics

instance natCommSemiring : CommSemiring Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  one_mul := Nat.one_mul
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.mul_add
  right_distrib := Nat.add_mul

example {w : Nat} (s0 : Fin w) (layers : List (Layer w Nat)) :
    denseDP s0 layers = denseSpec s0 layers :=
  denseDP_eq_pathSum s0 layers

#print axioms denseDP_eq_pathSum
#print axioms denseDP_entry
#print axioms denseLayerOps_le_eight_mul_pow_four
#print axioms denseTotalOps_le

end PNP.DenseSameOrder
