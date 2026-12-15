import Lean

namespace PNP.Residual

def override {V : Type} [DecidableEq V] (a : V → Bool) (x : V) (b : Bool) :
    V → Bool := fun j => if j = x then b else a j

def Irrelevant {V : Type} [DecidableEq V] (f : (V → Bool) → Bool) (j : V) :
    Prop := ∀ a b, f (override a j b) = f a

theorem restrict_irrelevant {V : Type} [DecidableEq V]
    (f : (V → Bool) → Bool) (x j : V) (b : Bool)
    (h : Irrelevant f j) :
    Irrelevant (fun a => f (override a x b)) j := by
  intro a c
  change f (override (override a j c) x b) = f (override a x b)
  by_cases he : j = x
  · subst j
    apply congrArg f
    funext i
    by_cases hi : i = x <;> simp [override, hi]
  · rw [show override (override a j c) x b =
        override (override a x b) j c by
          funext i
          by_cases hx : i = x <;> by_cases hj : i = j <;>
            simp_all [override]]
    exact h _ _

theorem restricted_key_irrelevant {V : Type} [DecidableEq V]
    (f : (V → Bool) → Bool) (x : V) (b : Bool) :
    Irrelevant (fun a => f (override a x b)) x := by
  intro a c
  change f (override (override a x c) x b) = f (override a x b)
  apply congrArg f
  funext i
  by_cases hi : i = x <;> simp [override, hi]

#print axioms restrict_irrelevant
#print axioms restricted_key_irrelevant
end PNP.Residual
