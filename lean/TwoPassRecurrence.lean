import Lean

namespace PNP.TwoPassRecurrence

class CSR (α : Type) where
  zero : α
  one : α
  add : α → α → α
  mul : α → α → α
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  mul_assoc : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  mul_comm : ∀ x y, mul x y = mul y x
  mul_one : ∀ x, mul x one = x
  zero_mul : ∀ x, mul zero x = zero
  mul_zero : ∀ x, mul x zero = zero
  left_distrib : ∀ x y z, mul x (add y z) = add (mul x y) (mul x z)

theorem add_zero_eq [S : CSR α] (x : α) : S.add x S.zero = x :=
  S.add_zero x

theorem zero_add [S : CSR α] (x : α) : S.add S.zero x = x := by
  rw [S.add_comm, S.add_zero]

theorem add_comm_eq [S : CSR α] (x y : α) : S.add x y = S.add y x :=
  S.add_comm x y

theorem add_assoc_eq [S : CSR α] (x y z : α) :
    S.add (S.add x y) z = S.add x (S.add y z) :=
  S.add_assoc x y z

theorem mul_assoc_eq [S : CSR α] (x y z : α) :
    S.mul (S.mul x y) z = S.mul x (S.mul y z) :=
  S.mul_assoc x y z

theorem mul_comm_eq [S : CSR α] (x y : α) : S.mul x y = S.mul y x :=
  S.mul_comm x y

theorem right_distrib [S : CSR α] (x y z : α) :
    S.mul (S.add x y) z = S.add (S.mul x z) (S.mul y z) := by
  rw [S.mul_comm, S.left_distrib, S.mul_comm z x, S.mul_comm z y]

theorem mul_one_eq [S : CSR α] (x : α) : S.mul x S.one = x :=
  S.mul_one x

def lsum [S : CSR α] : List α → α
  | [] => S.zero
  | x :: xs => S.add x (lsum xs)

def nscale [S : CSR α] : Nat → α → α
  | 0, _ => S.zero
  | n + 1, c => S.add c (nscale n c)

theorem lsum_append [S : CSR α] (xs ys : List α) :
    lsum (xs ++ ys) = S.add (lsum xs) (lsum ys) := by
  induction xs with
  | nil => simp [lsum, zero_add]
  | cons x xs ih =>
      simp only [List.cons_append, lsum]
      rw [ih, S.add_assoc]

theorem flatMap_congr_left {ι β : Type} {l : List ι}
    {f g : ι → List β} (h : ∀ x, x ∈ l → f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [h x (by simp)]
      have htail : ∀ y, y ∈ xs → f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      rw [ih htail]

theorem lsum_map_const [S : CSR α] (xs : List α) (c : α) :
    lsum (xs.map (fun _ => c)) = nscale xs.length c := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [lsum, nscale, ih]

theorem lsum_map_zero {ι : Type} [S : CSR α] (xs : List ι) :
    lsum (xs.map (fun _ => S.zero)) = S.zero := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change S.add S.zero (lsum (xs.map (fun _ => S.zero))) = S.zero
      rw [zero_add, ih]

theorem add_interchange [S : CSR α] (a b c d : α) :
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

theorem lsum_map_add {ι : Type} [S : CSR α] (xs : List ι)
    (f g : ι → α) :
    lsum (xs.map (fun i => S.add (f i) (g i))) =
      S.add (lsum (xs.map f)) (lsum (xs.map g)) := by
  induction xs with
  | nil => simp [lsum, zero_add]
  | cons x xs ih =>
      simp only [List.map_cons, lsum]
      rw [ih]
      exact add_interchange (S := S) (f x) (g x)
        (lsum (xs.map f)) (lsum (xs.map g))

theorem lsum_map_mul_left {ι : Type} [S : CSR α] (xs : List ι)
    (c : α) (f : ι → α) :
    lsum (xs.map (fun i => S.mul c (f i))) =
      S.mul c (lsum (xs.map f)) := by
  induction xs with
  | nil => simp [lsum, S.mul_zero]
  | cons x xs ih =>
      simp only [List.map_cons, lsum]
      rw [S.left_distrib, ih]

theorem lsum_map_mul_right {ι : Type} [S : CSR α] (xs : List ι)
    (f : ι → α) (c : α) :
    lsum (xs.map (fun i => S.mul (f i) c)) =
      S.mul (lsum (xs.map f)) c := by
  induction xs with
  | nil => simp [lsum, S.zero_mul]
  | cons x xs ih =>
      simp only [List.map_cons, lsum]
      rw [right_distrib, ih]

theorem lsum_fubini {ι κ : Type} [S : CSR α]
    (xs : List ι) (ys : List κ) (f : ι → κ → α) :
    lsum (xs.map (fun i => lsum (ys.map (fun j => f i j)))) =
      lsum (ys.map (fun j => lsum (xs.map (fun i => f i j)))) := by
  induction xs with
  | nil =>
      change S.zero = lsum (ys.map (fun _ => S.zero))
      have hz : ∀ (l : List κ),
          lsum (l.map (fun _ : κ => S.zero)) = S.zero := by
        intro l
        induction l with
        | nil => rfl
        | cons y l ih =>
            change S.add S.zero (lsum (l.map (fun _ : κ => S.zero))) = S.zero
            rw [zero_add, ih]
      exact (hz ys).symm
  | cons x rest ih =>
      change S.add (lsum (ys.map (fun j => f x j)))
          (lsum (rest.map (fun i => lsum (ys.map (fun j => f i j))))) =
        lsum (ys.map (fun j => S.add (f x j)
          (lsum (rest.map (fun i => f i j)))))
      rw [lsum_map_add, ih]

def sumFin [S : CSR α] (w : Nat) (f : Fin w → α) : α :=
  lsum ((List.finRange w).map f)

theorem sumFin_add [S : CSR α] (w : Nat) (f g : Fin w → α) :
    sumFin w (fun i => S.add (f i) (g i)) =
      S.add (sumFin w f) (sumFin w g) :=
  lsum_map_add (List.finRange w) f g

theorem sumFin_mul_left [S : CSR α] (w : Nat) (c : α) (f : Fin w → α) :
    sumFin w (fun i => S.mul c (f i)) =
      S.mul c (sumFin w f) :=
  lsum_map_mul_left (List.finRange w) c f

theorem sumFin_mul_right [S : CSR α] (w : Nat) (f : Fin w → α) (c : α) :
    sumFin w (fun i => S.mul (f i) c) =
      S.mul (sumFin w f) c :=
  lsum_map_mul_right (List.finRange w) f c

theorem sumFin_fubini [S : CSR α] (w : Nat) (f : Fin w → Fin w → α) :
    sumFin w (fun i => sumFin w (fun j => f i j)) =
      sumFin w (fun j => sumFin w (fun i => f i j)) :=
  lsum_fubini (List.finRange w) (List.finRange w) f

abbrev Mat (w : Nat) (α : Type) := Fin w → Fin w → α

def mZero [S : CSR α] (w : Nat) : Mat w α :=
  fun _ _ => S.zero

def mAdd [S : CSR α] {w : Nat} (A B : Mat w α) : Mat w α :=
  fun i j => S.add (A i j) (B i j)

def mMul [S : CSR α] {w : Nat} (A B : Mat w α) : Mat w α :=
  fun i j => sumFin w (fun k => S.mul (A i k) (B k j))

def mSmul [S : CSR α] {w : Nat} (c : α) (A : Mat w α) : Mat w α :=
  fun i j => S.mul c (A i j)

def msum [S : CSR α] {w : Nat} : List (Mat w α) → Mat w α
  | [] => mZero w
  | A :: As => mAdd A (msum As)

theorem mAdd_assoc [S : CSR α] {w : Nat} (A B C : Mat w α) :
    mAdd (mAdd A B) C = mAdd A (mAdd B C) := by
  funext i j
  exact S.add_assoc (A i j) (B i j) (C i j)

theorem mAdd_comm [S : CSR α] {w : Nat} (A B : Mat w α) :
    mAdd A B = mAdd B A := by
  funext i j
  exact S.add_comm (A i j) (B i j)

theorem mAdd_zero [S : CSR α] {w : Nat} (A : Mat w α) :
    mAdd A (mZero w) = A := by
  funext i j
  exact S.add_zero (A i j)

theorem mZero_add [S : CSR α] {w : Nat} (A : Mat w α) :
    mAdd (mZero w) A = A := by
  funext i j
  exact zero_add (S := S) (A i j)

theorem mSmul_add [S : CSR α] {w : Nat} (c : α) (A B : Mat w α) :
    mSmul c (mAdd A B) = mAdd (mSmul c A) (mSmul c B) := by
  funext i j
  exact S.left_distrib c (A i j) (B i j)

theorem mAdd_smul [S : CSR α] {w : Nat} (c d : α) (A : Mat w α) :
    mAdd (mSmul c A) (mSmul d A) = mSmul (S.add c d) A := by
  funext i j
  exact (right_distrib (S := S) c d (A i j)).symm

theorem mSmul_smul [S : CSR α] {w : Nat} (c d : α) (A : Mat w α) :
    mSmul c (mSmul d A) = mSmul (S.mul c d) A := by
  funext i j
  exact (S.mul_assoc c d (A i j)).symm

theorem mSmul_mZero [S : CSR α] {w : Nat} (c : α) :
    mSmul c (mZero w) = mZero w := by
  funext i j
  exact S.mul_zero c

theorem mMul_add_left [S : CSR α] {w : Nat} (A B C : Mat w α) :
    mMul (mAdd A B) C = mAdd (mMul A C) (mMul B C) := by
  funext i j
  unfold mMul mAdd
  rw [← sumFin_add]
  congr 1
  funext k
  exact right_distrib (S := S) (A i k) (B i k) (C k j)

theorem mMul_add_right [S : CSR α] {w : Nat} (A B C : Mat w α) :
    mMul A (mAdd B C) = mAdd (mMul A B) (mMul A C) := by
  funext i j
  unfold mMul mAdd
  rw [← sumFin_add]
  congr 1
  funext k
  exact S.left_distrib (A i k) (B k j) (C k j)

theorem mSmul_mMul [S : CSR α] {w : Nat} (c : α) (A B : Mat w α) :
    mMul (mSmul c A) B = mSmul c (mMul A B) := by
  funext i j
  unfold mMul mSmul
  have hfun :
      (fun k => S.mul (S.mul c (A i k)) (B k j)) =
        (fun k => S.mul c (S.mul (A i k) (B k j))) := by
    funext k
    exact S.mul_assoc c (A i k) (B k j)
  rw [hfun, sumFin_mul_left]

theorem mMul_mSmul [S : CSR α] {w : Nat} (c : α) (A B : Mat w α) :
    mMul A (mSmul c B) = mSmul c (mMul A B) := by
  funext i j
  unfold mMul mSmul
  have hfun :
      (fun k => S.mul (A i k) (S.mul c (B k j))) =
        (fun k => S.mul c (S.mul (A i k) (B k j))) := by
    funext k
    rw [← S.mul_assoc, S.mul_comm (A i k) c, S.mul_assoc]
  rw [hfun, sumFin_mul_left]

theorem mMul_assoc [S : CSR α] {w : Nat} (A B C : Mat w α) :
    mMul (mMul A B) C = mMul A (mMul B C) := by
  funext i j
  unfold mMul
  have hleft :
      sumFin w (fun k => S.mul
        (sumFin w (fun l => S.mul (A i l) (B l k))) (C k j)) =
      sumFin w (fun k => sumFin w (fun l =>
        S.mul (S.mul (A i l) (B l k)) (C k j))) := by
    congr 1
    funext k
    exact (sumFin_mul_right (S := S) w _ _).symm
  rw [hleft, sumFin_fubini]
  have hright :
      sumFin w (fun l => sumFin w (fun k => S.mul
        (S.mul (A i l) (B l k)) (C k j))) =
      sumFin w (fun l => S.mul (A i l)
        (sumFin w (fun k => S.mul (B l k) (C k j)))) := by
    congr 1
    funext l
    have hfun :
        (fun k => S.mul (S.mul (A i l) (B l k)) (C k j)) =
          (fun k => S.mul (A i l) (S.mul (B l k) (C k j))) := by
      funext k
      exact S.mul_assoc (A i l) (B l k) (C k j)
    rw [hfun, sumFin_mul_left]
  rw [hright]

theorem mMul_zero_left [S : CSR α] {w : Nat} (A : Mat w α) :
    mMul (mZero w) A = mZero w := by
  funext i j
  unfold mMul mZero
  have hfun :
      (fun k : Fin w => S.mul S.zero (A k j)) =
        (fun _ : Fin w => S.zero) := by
    funext k
    exact S.zero_mul (A k j)
  change lsum ((List.finRange w).map _) = S.zero
  rw [hfun]
  exact lsum_map_zero (List.finRange w)

theorem mMul_zero_right [S : CSR α] {w : Nat} (A : Mat w α) :
    mMul A (mZero w) = mZero w := by
  funext i j
  unfold mMul mZero
  have hfun :
      (fun k : Fin w => S.mul (A i k) S.zero) =
        (fun _ : Fin w => S.zero) := by
    funext k
    exact S.mul_zero (A i k)
  change lsum ((List.finRange w).map _) = S.zero
  rw [hfun]
  exact lsum_map_zero (List.finRange w)

theorem mMul_mMul_lsum [S : CSR α] {w : Nat} (M N : Mat w α)
    (xs : List (Mat w α)) :
    mMul (mMul M (msum xs)) N =
      msum (xs.map (fun X => mMul (mMul M X) N)) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, msum]
      rw [mMul_zero_right, mMul_zero_left]
  | cons X xs ih =>
      simp only [List.map_cons, msum]
      rw [mMul_add_right, mMul_add_left, ih]

theorem mSmul_lsum [S : CSR α] {w : Nat} (c : α)
    (xs : List (Mat w α)) :
    mSmul c (msum xs) =
      msum (xs.map (fun X => mSmul c X)) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, msum]
      exact mSmul_mZero c
  | cons X xs ih =>
      simp only [List.map_cons, msum]
      rw [mSmul_add, ih]

theorem msum_map_smul [S : CSR α] {w : Nat} (c : α) {β : Type}
    (xs : List β) (f : β → Mat w α) :
    msum (xs.map (fun x => mSmul c (f x))) =
      mSmul c (msum (xs.map f)) :=
  by
    simpa only [List.map_map] using
      (mSmul_lsum (S := S) c (xs.map f)).symm

theorem msum_map_congr {β : Type} [S : CSR α] {w : Nat}
    (xs : List β) (f g : β → Mat w α)
    (h : ∀ x, x ∈ xs → f x = g x) :
    msum (xs.map f) = msum (xs.map g) := by
  apply congrArg msum
  apply List.map_congr_left
  intro x hx
  exact h x hx

theorem msum_map_add [S : CSR α] {w : Nat} {β : Type}
    (xs : List β) (f g : β → Mat w α) :
    msum (xs.map (fun x => mAdd (f x) (g x))) =
      mAdd (msum (xs.map f)) (msum (xs.map g)) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, msum]
      exact (mZero_add (S := S) (mZero w)).symm
  | cons x xs ih =>
      simp only [List.map_cons, msum]
      rw [ih]
      funext i j
      exact add_interchange (S := S) (f x i j) (g x i j)
        (msum (xs.map f) i j) (msum (xs.map g) i j)

theorem msum_append [S : CSR α] {w : Nat}
    (xs ys : List (Mat w α)) :
    msum (xs ++ ys) = mAdd (msum xs) (msum ys) := by
  induction xs with
  | nil =>
      simp only [List.nil_append, msum]
      exact (mZero_add (S := S) (msum ys)).symm
  | cons X xs ih =>
      simp only [List.cons_append, msum]
      rw [ih, mAdd_assoc]

theorem msum_pair [S : CSR α] {w : Nat} (A B : Mat w α) :
    msum [A, B] = mAdd A B := by
  simp [msum, mAdd_zero]

theorem mSmul_one [S : CSR α] {w : Nat} (A : Mat w α) :
    mSmul S.one A = A := by
  funext i j
  unfold mSmul
  rw [S.mul_comm, S.mul_one]

theorem msum_map_flatMap [S : CSR α] {w : Nat} {ι β : Type}
    (f : β → Mat w α) (g : ι → List β) (xs : List ι) :
    msum ((xs.flatMap g).map f) =
      msum (xs.map (fun x => msum ((g x).map f))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [List.map_append, msum_append, ih]
      simp only [List.map_cons, msum]

theorem mSandwich_smul [S : CSR α] {w : Nat}
    (c : α) (M X N : Mat w α) :
    mMul (mMul M (mSmul c X)) N =
      mSmul c (mMul (mMul M X) N) := by
  rw [mMul_mSmul, mSmul_mMul]

def boolLists : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (boolLists n).flatMap fun bs => [false :: bs, true :: bs]

structure Layer (w : Nat) (α : Type) where
  weight0 : α
  weight1 : α
  mat0 : Mat w α
  mat1 : Mat w α
  sec0 : Mat w α
  sec1 : Mat w α

def layerWeight {w : Nat} (L : Layer w α) (b : Bool) : α :=
  if b then L.weight1 else L.weight0

def layerMat {w : Nat} (L : Layer w α) (b : Bool) : Mat w α :=
  if b then L.mat1 else L.mat0

def layerSec {w : Nat} (L : Layer w α) (b : Bool) : Mat w α :=
  if b then L.sec1 else L.sec0

def weightProd [S : CSR α] {w : Nat} :
    List (Layer w α) → List Bool → α
  | [], [] => S.one
  | L :: rest, b :: bs =>
      S.mul (layerWeight L b) (weightProd rest bs)
  | _, _ => S.one

def directRevFrom [S : CSR α] {w : Nat} (mid : Mat w α) :
    List (Layer w α) → List Bool → Mat w α
  | [], [] => mid
  | L :: rest, b :: bs =>
      mMul (mMul (layerMat L b) (directRevFrom mid rest bs)) (layerSec L b)
  | _, _ => mid

def directSum [S : CSR α] {w : Nat} (mid : Mat w α)
    (layers : List (Layer w α)) : Mat w α :=
  msum ((boolLists layers.length).map fun bs =>
    mSmul (weightProd layers bs) (directRevFrom mid layers bs))

def revDP [S : CSR α] {w : Nat} (mid : Mat w α) :
    List (Layer w α) → Mat w α
  | [] => mid
  | L :: rest =>
      let X := revDP mid rest
      mAdd
        (mSmul L.weight0 (mMul (mMul L.mat0 X) L.sec0))
        (mSmul L.weight1 (mMul (mMul L.mat1 X) L.sec1))

theorem lsum_map_flatMap {ι β : Type} [S : CSR α]
    (f : β → α) (g : ι → List β) (xs : List ι) :
    lsum ((xs.flatMap g).map f) =
      lsum (xs.map (fun x => lsum ((g x).map f))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.flatMap_cons]
      rw [List.map_append, lsum_append, ih]
      simp only [List.map_cons, lsum]

theorem directSum_step [S : CSR α] {w : Nat} (mid : Mat w α)
    (L : Layer w α) (rest : List (Layer w α)) :
    directSum mid (L :: rest) =
      mAdd
        (mSmul L.weight0
          (mMul (mMul L.mat0 (directSum mid rest)) L.sec0))
        (mSmul L.weight1
          (mMul (mMul L.mat1 (directSum mid rest)) L.sec1)) := by
  let tails := boolLists rest.length
  let W : List Bool → α := fun bs => weightProd rest bs
  let X : List Bool → Mat w α := fun bs => directRevFrom mid rest bs
  let row0 : List Bool → Mat w α := fun bs =>
    mSmul (S.mul L.weight0 (W bs))
      (mMul (mMul L.mat0 (X bs)) L.sec0)
  let row1 : List Bool → Mat w α := fun bs =>
    mSmul (S.mul L.weight1 (W bs))
      (mMul (mMul L.mat1 (X bs)) L.sec1)
  change msum ((boolLists (rest.length + 1)).map
    (fun bs => mSmul (weightProd (L :: rest) bs)
      (directRevFrom mid (L :: rest) bs))) =
    mAdd
      (mSmul L.weight0
        (mMul (mMul L.mat0 (directSum mid rest)) L.sec0))
      (mSmul L.weight1
        (mMul (mMul L.mat1 (directSum mid rest)) L.sec1))
  rw [boolLists]
  have hmap : ∀ bs : List Bool,
      (List.map (fun bs => mSmul (weightProd (L :: rest) bs)
          (directRevFrom mid (L :: rest) bs))
        ([false :: bs, true :: bs])) = [row0 bs, row1 bs] := by
    intro bs
    simp only [List.map_cons, List.map_nil]
    rfl
  rw [msum_map_flatMap]
  have hrows :
      msum ((boolLists rest.length).map
          (fun bs => msum
            (List.map (fun bs => mSmul (weightProd (L :: rest) bs)
              (directRevFrom mid (L :: rest) bs)) [false :: bs, true :: bs]))) =
        mAdd (msum (tails.map row0)) (msum (tails.map row1)) := by
    have h1 :
        (boolLists rest.length).map
            (fun bs => msum
              (List.map (fun bs => mSmul (weightProd (L :: rest) bs)
                (directRevFrom mid (L :: rest) bs)) [false :: bs, true :: bs])) =
          tails.map (fun bs => mAdd (row0 bs) (row1 bs)) := by
      apply List.map_congr_left
      intro bs hbs
      rw [hmap bs, msum_pair]
    rw [h1, msum_map_add]
  rw [hrows]
  have hrow0 :
      msum (tails.map row0) =
        mSmul L.weight0
          (mMul (mMul L.mat0 (directSum mid rest)) L.sec0) := by
    have hbody : ∀ bs, row0 bs =
        mSmul L.weight0
          (mMul (mMul L.mat0 (mSmul (W bs) (X bs))) L.sec0) := by
      intro bs
      unfold row0
      rw [← mSmul_smul, ← mSandwich_smul]
    have hmap' : tails.map row0 =
        tails.map (fun bs => mSmul L.weight0
          (mMul (mMul L.mat0 (mSmul (W bs) (X bs))) L.sec0)) := by
      apply List.map_congr_left
      intro bs hbs
      exact hbody bs
    rw [hmap', msum_map_smul]
    congr 1
    have h2 :
        tails.map (fun bs => mMul (mMul L.mat0 (mSmul (W bs) (X bs))) L.sec0) =
          (tails.map (fun bs => mSmul (W bs) (X bs))).map
            (fun Y => mMul (mMul L.mat0 Y) L.sec0) := by
      rw [List.map_map]
      rfl
    rw [h2, ← mMul_mMul_lsum]
    have hinner :
        msum (tails.map (fun bs => mSmul (W bs) (X bs))) =
          directSum mid rest := by
      rfl
    rw [hinner]
  have hrow1 :
      msum (tails.map row1) =
        mSmul L.weight1
          (mMul (mMul L.mat1 (directSum mid rest)) L.sec1) := by
    have hbody : ∀ bs, row1 bs =
        mSmul L.weight1
          (mMul (mMul L.mat1 (mSmul (W bs) (X bs))) L.sec1) := by
      intro bs
      unfold row1
      rw [← mSmul_smul, ← mSandwich_smul]
    have hmap' : tails.map row1 =
        tails.map (fun bs => mSmul L.weight1
          (mMul (mMul L.mat1 (mSmul (W bs) (X bs))) L.sec1)) := by
      apply List.map_congr_left
      intro bs hbs
      exact hbody bs
    rw [hmap', msum_map_smul]
    congr 1
    have h2 :
        tails.map (fun bs => mMul (mMul L.mat1 (mSmul (W bs) (X bs))) L.sec1) =
          (tails.map (fun bs => mSmul (W bs) (X bs))).map
            (fun Y => mMul (mMul L.mat1 Y) L.sec1) := by
      rw [List.map_map]
      rfl
    rw [h2, ← mMul_mMul_lsum]
    have hinner :
        msum (tails.map (fun bs => mSmul (W bs) (X bs))) =
          directSum mid rest := by
      rfl
    rw [hinner]
  rw [hrow0, hrow1]

theorem revDP_eq_directSum [S : CSR α] {w : Nat} (mid : Mat w α)
    (layers : List (Layer w α)) :
    revDP mid layers = directSum mid layers := by
  induction layers generalizing mid with
  | nil =>
      simp only [revDP, directSum, boolLists, weightProd, List.length_nil,
        List.map_cons, List.map_nil, msum, directRevFrom]
      rw [mSmul_one, mAdd_zero]
  | cons L rest ih =>
      simp only [revDP]
      rw [ih mid, ← directSum_step mid L rest]

instance natCSR : CSR Nat where
  zero := 0
  one := 1
  add := Nat.add
  mul := Nat.mul
  add_assoc := Nat.add_assoc
  add_comm := Nat.add_comm
  add_zero := Nat.add_zero
  mul_assoc := Nat.mul_assoc
  mul_comm := Nat.mul_comm
  mul_one := Nat.mul_one
  zero_mul := Nat.zero_mul
  mul_zero := Nat.mul_zero
  left_distrib := Nat.left_distrib

theorem nat_revDP_eq_directSum {w : Nat} (mid : Mat w Nat)
    (layers : List (Layer w Nat)) :
    revDP mid layers = directSum mid layers :=
  revDP_eq_directSum mid layers

#print axioms revDP_eq_directSum
#print axioms mMul_assoc
#print axioms nat_revDP_eq_directSum

end PNP.TwoPassRecurrence
