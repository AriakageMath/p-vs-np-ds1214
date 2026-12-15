import Lean
namespace PNP.PairedWeights
-- GF(4) represented by 0, 1, a, a+1; a² = a+1.
inductive K where | zero | one | a | b
  deriving DecidableEq
def add : K → K → K
  | .zero, x | x, .zero => x
  | .one, .one | .a, .a | .b, .b => .zero
  | .one, .a | .a, .one => .b
  | .one, .b | .b, .one => .a
  | .a, .b | .b, .a => .one
def mul : K → K → K
  | .zero, _ | _, .zero => .zero
  | .one, x | x, .one => x
  | .a, .a => .b
  | .b, .b => .a
  | .a, .b | .b, .a => .one
def inv : K → K
  | .zero => .zero
  | .one => .one
  | .a => .b
  | .b => .a
def comp (x : K) : K := add .one x
def weight (x : K) (bit : Bool) := if bit then x else comp x
theorem gf4_field_axioms :
    (∀ x y, add x y = add y x) ∧
    (∀ x y, mul x y = mul y x) ∧
    (∀ x y z, add (add x y) z = add x (add y z)) ∧
    (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧
    (∀ x, add x .zero = x) ∧
    (∀ x, mul x .one = x) ∧
    (∀ x, add x x = .zero) ∧
    (∀ x y z, mul x (add y z) = add (mul x y) (mul x z)) ∧
    (∀ x, x ≠ .zero → mul x (inv x) = .one) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try intro x) <;> (try intro y) <;> (try intro z) <;>
    (try cases x) <;> (try cases y) <;> (try cases z) <;>
    first | rfl | simp_all [add, mul, inv]
theorem pair_weight (bit : Bool) :
    mul (weight .a bit) (weight .b bit) = .one := by
  cases bit <;> rfl
#print axioms gf4_field_axioms
#print axioms pair_weight
end PNP.PairedWeights
