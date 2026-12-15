import Lean
namespace PNP.CloneBits

def consistent (b : Bool) (xs : List Bool) : Bool :=
  xs.all (fun v => v == b)

theorem consistent_iff (b : Bool) (xs : List Bool) :
    consistent b xs = true ↔ ∀ v ∈ xs, v = b := by
  induction xs with
  | nil => simp [consistent]
  | cons x xs ih =>
      simp [consistent, ← show xs.all (fun v => v == b) = consistent b xs from rfl,
        ih, List.forall_mem_cons]

end PNP.CloneBits
#print axioms PNP.CloneBits.consistent_iff
