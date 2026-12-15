import Lean

namespace PNP.Frontier

-- A fixed schedule; a step reads q and updates its finite-control state.
def run {V S : Type} (step : S → V → Bool → S)
    (input : V → Bool) (s : S) : List V → S
  | [] => s
  | q :: qs => run step input (step s q (input q)) qs

-- Reads for each layer can use a different view (e.g. a cache).
def runViews {V S : Type} (step : S → V → Bool → S) (s : S) :
    List (V × (V → Bool)) → S
  | [] => s
  | (q, view) :: qs => runViews step (step s q (view q)) qs

theorem cache_trace_correct {V S : Type} (step : S → V → Bool → S)
    (input : V → Bool) (schedule : List (V × (V → Bool))) (s : S)
    (h : ∀ p ∈ schedule, p.2 p.1 = input p.1) :
    runViews step s schedule = run step input s (schedule.map Prod.fst) := by
  induction schedule generalizing s with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨q, view⟩
      have hq : view q = input q := h (q, view) (by simp)
      have ht : ∀ p ∈ ps, p.2 p.1 = input p.1 := by
        intro p hp
        exact h p (by simp [hp])
      simp only [runViews, List.map_cons, run]
      rw [hq]
      exact ih _ ht

-- Live means the key occurred in the prefix and still occurs in the suffix.
def Live {V : Type} (past todo : List V) (x : V) : Prop :=
  x ∈ past ∧ x ∈ todo

theorem live_step_source {V : Type} {past todo : List V} {q x : V}
    (h : Live (q :: past) todo x) :
    x = q ∨ Live past (q :: todo) x := by
  rcases List.mem_cons.mp h.1 with hq | hp
  · exact Or.inl hq
  · exact Or.inr ⟨hp, List.mem_cons_of_mem _ h.2⟩

theorem live_hit {V : Type} {past todo : List V} {q : V}
    (h : q ∈ past) : Live past (q :: todo) q :=
  ⟨h, by simp⟩

#print axioms live_step_source
#print axioms cache_trace_correct
end PNP.Frontier
