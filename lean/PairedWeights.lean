import Lean
namespace PNP.PairedWeights
-- GF(4) represented by 0, 1, a, a+1; a² = a+1.
inductive K where | zero | one | a | b
  deriving DecidableEq
def comp : K → K
  | .zero => .one | .one => .zero | .a => .b | .b => .a
def mul : K → K → K
  | .zero, _ | _, .zero => .zero
  | .one, x | x, .one => x
  | .a, .a => .b
  | .b, .b => .a
  | .a, .b | .b, .a => .one
def weight (x : K) (bit : Bool) := if bit then x else comp x
theorem pair_weight (bit : Bool) :
    mul (weight .a bit) (weight .b bit) = .one := by
  cases bit <;> rfl
#print axioms pair_weight
end PNP.PairedWeights
