import Lean

namespace PNP
def maj (x y z : Bool) : Bool := (x && y) || (x && z) || (y && z)

theorem maj_not (x y z : Bool) :
    maj (!x) (!y) (!z) = !(maj x y z) := by
  cases x <;> cases y <;> cases z <;> decide

theorem or_maj (a b c d e f : Bool)
    (h1 : (a || b) = true) (h2 : (c || d) = true)
    (h3 : (e || f) = true) :
    (maj a c e || maj b d f) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases e <;> cases f <;> simp_all [maj]

abbrev Assignment (ι : Type) := ι → Bool
def med {ι : Type} (a b c : Assignment ι) : Assignment ι :=
  fun i => maj (a i) (b i) (c i)

inductive Lit (ι : Type) where
  | pos : ι → Lit ι
  | neg : ι → Lit ι

def litVal {ι : Type} (v : Assignment ι) : Lit ι → Bool
  | .pos i => v i
  | .neg i => !(v i)

theorem lit_med {ι : Type} (a b c : Assignment ι) (l : Lit ι) :
    litVal (med a b c) l = maj (litVal a l) (litVal b l) (litVal c l) := by
  cases l with
  | pos i => rfl
  | neg i => exact (maj_not (a i) (b i) (c i)).symm

-- Unit clauses use the same literal twice. An empty clause, if present,
-- gives no models, so it is immaterial to closure.
def Models {ι : Type} (cs : List (Lit ι × Lit ι)) (v : Assignment ι) : Prop :=
  ∀ p ∈ cs, (litVal v p.1 || litVal v p.2) = true

theorem models_med {ι : Type} {cs : List (Lit ι × Lit ι)}
    {a b c : Assignment ι} (ha : Models cs a) (hb : Models cs b)
    (hc : Models cs c) : Models cs (med a b c) := by
  intro p hp
  rw [lit_med, lit_med]
  exact or_maj _ _ _ _ _ _ (ha p hp) (hb p hp) (hc p hp)

def Projected {ι κ : Type} (cs : List (Lit (Sum ι κ) × Lit (Sum ι κ)))
    (a : Assignment ι) : Prop :=
  ∃ v : Assignment (Sum ι κ), Models cs v ∧ ∀ i, v (.inl i) = a i

theorem projected_med {ι κ : Type} {cs : List (Lit (Sum ι κ) × Lit (Sum ι κ))}
    {a b c : Assignment ι} (ha : Projected cs a) (hb : Projected cs b)
    (hc : Projected cs c) : Projected cs (med a b c) := by
  obtain ⟨u, hu, u0⟩ := ha
  obtain ⟨v, hv, v0⟩ := hb
  obtain ⟨w, hw, w0⟩ := hc
  refine ⟨med u v w, models_med hu hv hw, ?_⟩
  intro i
  simp only [med, u0, v0, w0]

def orThree (a : Assignment (Fin 3)) : Prop :=
  ((a 0 || a 1) || a 2) = true

def single (j : Fin 3) : Assignment (Fin 3) :=
  fun i => decide (i = j)

theorem no_exact_projection {κ : Type}
    (cs : List (Lit (Sum (Fin 3) κ) × Lit (Sum (Fin 3) κ))) :
    ¬ (∀ a, Projected cs a ↔ orThree a) := by
  intro h
  have h0 : Projected cs (single 0) := (h _).2 (by unfold orThree; decide)
  have h1 : Projected cs (single 1) := (h _).2 (by unfold orThree; decide)
  have h2 : Projected cs (single 2) := (h _).2 (by unfold orThree; decide)
  have hbad : ¬ orThree (med (single 0) (single 1) (single 2)) := by unfold orThree; decide
  exact hbad ((h _).1 (projected_med h0 h1 h2))

#print axioms no_exact_projection
end PNP
