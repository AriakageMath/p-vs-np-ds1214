import Lean

namespace PNP.BooleanBridge

-- Shannon interpolation over the integers; no appeal to excluded middle.
def blend (x a b : Int) : Int := (1 - x) * a + x * b

theorem blend_zero (a b : Int) : blend 0 a b = a := by
  simp [blend]

theorem blend_one (a b : Int) : blend 1 a b = b := by
  simp [blend]

def bit (x : Bool) : Int := if x then 1 else 0

theorem blend_bit (x : Bool) (a b : Int) :
    blend (bit x) a b = (if x then b else a) := by
  cases x <;> simp [bit, blend_zero, blend_one]

-- A read-once decision tree expansion: each level consumes a separate
-- Boolean input; leaves may depend on other, disjoint variables.
def interpolate : (n : Nat) → (List Bool → Int) → List Bool → Int
  | 0, f, _ => f []
  | _ + 1, _, [] => 0
  | n + 1, f, x :: xs =>
      blend (bit x)
        (interpolate n (fun ys => f (false :: ys)) xs)
        (interpolate n (fun ys => f (true :: ys)) xs)

theorem interpolate_correct (n : Nat) (f : List Bool → Int) (xs : List Bool)
    (h : xs.length = n) : interpolate n f xs = f xs := by
  induction n generalizing f xs with
  | zero =>
      cases xs with
      | nil => rfl
      | cons x xs => simp at h
  | succ n ih =>
      cases xs with
      | nil => simp at h
      | cons x xs =>
          have hn : xs.length = n := by simpa using h
          rw [interpolate, blend_bit, ih _ _ hn, ih _ _ hn]
          cases x <;> rfl

#print axioms interpolate_correct
end PNP.BooleanBridge
