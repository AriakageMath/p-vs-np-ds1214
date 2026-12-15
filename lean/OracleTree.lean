import Lean

namespace PNP.OracleTree

inductive DecisionTree (α : Type) where
  | leaf : α → DecisionTree α
  | ask : DecisionTree α → DecisionTree α → DecisionTree α

def depth {α : Type} : DecisionTree α → Nat
  | .leaf _ => 0
  | .ask left right => 1 + max (depth left) (depth right)

def leaves {α : Type} : DecisionTree α → List α
  | .leaf x => [x]
  | .ask left right => leaves left ++ leaves right

theorem leaves_length_le_pow_two {α : Type} (tree : DecisionTree α) :
    (leaves tree).length ≤ 2 ^ depth tree := by
  induction tree with
  | leaf x => simp [leaves, depth]
  | ask left right ihl ihr =>
      simp only [leaves, List.length_append, depth]
      have hmax : max (depth left) (depth right) ≤
          max (depth left) (depth right) := Nat.le_refl _
      have hl : depth left ≤ max (depth left) (depth right) := Nat.le_max_left _ _
      have hr : depth right ≤ max (depth left) (depth right) := Nat.le_max_right _ _
      have hpowl : 2 ^ depth left ≤ 2 ^ max (depth left) (depth right) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hl
      have hpows : 2 ^ depth right ≤ 2 ^ max (depth left) (depth right) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) hr
      have hsum : 2 ^ depth left + 2 ^ depth right ≤
          2 * 2 ^ max (depth left) (depth right) := by
        omega
      have hpow : 2 ^ (1 + max (depth left) (depth right)) =
          2 * 2 ^ max (depth left) (depth right) := by
        rw [Nat.add_comm 1 (max (depth left) (depth right)),
          Nat.pow_succ, Nat.mul_comm]
      omega

def runWithAnswers {α : Type} : DecisionTree α → List Bool → Option α
  | .leaf x, _ => some x
  | .ask _ _, [] => none
  | .ask left _, false :: rest => runWithAnswers left rest
  | .ask _ right, true :: rest => runWithAnswers right rest

theorem runWithAnswers_mem_leaves {α : Type} (tree : DecisionTree α)
    (answers : List Bool) (x : α)
    (h : runWithAnswers tree answers = some x) :
    x ∈ leaves tree := by
  induction tree generalizing answers with
  | leaf y =>
      simp only [runWithAnswers, Option.some.injEq] at h
      subst h
      simp [leaves]
  | ask left right ihl ihr =>
      cases answers with
      | nil => simp [runWithAnswers] at h
      | cons bit rest =>
          cases bit with
          | false =>
              have hx : x ∈ leaves left := ihl rest h
              simp [leaves, hx]
          | true =>
              have hx : x ∈ leaves right := ihr rest h
              simp [leaves, hx]

theorem candidate_list_bound {α : Type} (tree : DecisionTree α) :
    (leaves tree).length ≤ 2 ^ depth tree ∧
      ∀ answers x, runWithAnswers tree answers = some x →
        x ∈ leaves tree :=
  ⟨leaves_length_le_pow_two tree, fun _ _ => runWithAnswers_mem_leaves tree _ _⟩

#print axioms candidate_list_bound

end PNP.OracleTree
