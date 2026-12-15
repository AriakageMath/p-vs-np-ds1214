import Lean
namespace PNP.StructuralMerge

def xorBit (x y : Bool) : Bool := x != y

def xy (x y : Bool) : Bool := if x then !y else y
def yx (x y : Bool) : Bool := if y then !x else x

theorem swap_xor (x y : Bool) : xy x y = yx x y := by
  cases x <;> cases y <;> rfl

theorem both_tests_essential :
    xy false true ≠ xy true true ∧ yx true false ≠ yx true true := by
  decide

#print axioms swap_xor
#print axioms both_tests_essential
end PNP.StructuralMerge
