import QueryCompressionKernel
import QueryCompressionBridge

/-!
# Assembly of the query-compression bridge with the finite kernel

`QueryCompressionBridge` and `QueryCompressionKernel` intentionally live in
separate namespaces and define parallel copies of the finite GF(2) data.  This
file supplies the conversion layer between them, converts bounded binary
answer-tree leaf tables into a kernel `HullLister`, and derives the
end-to-end finite equivalence through `QueryCompressionKernel.search_iff`.
-/

namespace PNP.QueryCompressionAssembly

open PNP.QueryCompressionBridge
open PNP.QueryCompressionKernel

/-! ## Candidate and affine-space conversion -/

/-- Forget the producer namespace of a bridge candidate. -/
def toKernelCandidate
    (a : PNP.QueryCompressionBridge.Candidate) :
    PNP.QueryCompressionKernel.Candidate :=
  { base := a.base, pivots := a.pivots }

theorem bridge_add_eq (x y : List Bool) :
    PNP.QueryCompressionBridge.add x y =
      PNP.QueryCompressionKernel.add x y := by
  simp [PNP.QueryCompressionBridge.add, PNP.QueryCompressionKernel.add]

theorem bridge_dot_eq (x y : List Bool) :
    PNP.QueryCompressionBridge.dot x y =
      PNP.QueryCompressionKernel.dot x y := by
  induction x generalizing y with
  | nil =>
      cases y <;> rfl
  | cons a xs ih =>
      cases y with
      | nil => rfl
      | cons b ys =>
          simp only [PNP.QueryCompressionBridge.dot,
            PNP.QueryCompressionKernel.dot, ih]

theorem bridge_directions_eq (ps : List (Option (List Bool))) :
    PNP.QueryCompressionBridge.directions ps =
      PNP.QueryCompressionKernel.directions ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases p <;>
        simp [PNP.QueryCompressionBridge.directions,
          PNP.QueryCompressionKernel.directions, ih]

theorem bridge_affinePoints_eq (base : List Bool) (rows : List (List Bool)) :
    PNP.QueryCompressionBridge.affinePoints base rows =
      PNP.QueryCompressionKernel.affinePoints base rows := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      simp [PNP.QueryCompressionBridge.affinePoints,
        PNP.QueryCompressionKernel.affinePoints, ih, bridge_add_eq]

theorem bridge_shaped_toKernel {n : Nat}
    {ps : List (Option (List Bool))}
    (h : PNP.QueryCompressionBridge.Shaped n ps) :
    PNP.QueryCompressionKernel.Shaped n ps := by
  induction h with
  | nil => exact .nil
  | free _ ih => exact .free ih
  | pivot hlen _ ih => exact .pivot hlen ih

theorem kernel_shaped_toBridge {n : Nat}
    {ps : List (Option (List Bool))}
    (h : PNP.QueryCompressionKernel.Shaped n ps) :
    PNP.QueryCompressionBridge.Shaped n ps := by
  induction h with
  | nil => exact .nil
  | free _ ih => exact .free ih
  | pivot hlen _ ih => exact .pivot hlen ih

theorem candidate_points_eq
    (a : PNP.QueryCompressionBridge.Candidate) :
    a.points = (toKernelCandidate a).points := by
  simp [PNP.QueryCompressionBridge.Candidate.points,
    PNP.QueryCompressionKernel.Candidate.points,
    PNP.QueryCompressionBridge.Candidate.basis,
    PNP.QueryCompressionKernel.Candidate.basis,
    bridge_directions_eq, bridge_affinePoints_eq, toKernelCandidate]

theorem mem_candidate_points_iff
    (a : PNP.QueryCompressionBridge.Candidate) (x : List Bool) :
    x ∈ a.points ↔ x ∈ (toKernelCandidate a).points := by
  rw [candidate_points_eq a]

theorem candidate_wellFormed_iff (n : Nat)
    (a : PNP.QueryCompressionBridge.Candidate) :
    PNP.QueryCompressionBridge.Candidate.WellFormed n a ↔
      PNP.QueryCompressionKernel.Candidate.WellFormed n
        (toKernelCandidate a) := by
  constructor
  · rintro ⟨hlen, hshape⟩
    exact ⟨hlen, bridge_shaped_toKernel hshape⟩
  · rintro ⟨hlen, hshape⟩
    exact ⟨hlen, kernel_shaped_toBridge hshape⟩

/-- Converting a bridge parity-hull certificate to its kernel counterpart,
allowing a propositionally equivalent target predicate `T`. -/
theorem bridge_genuine_toKernel
    {S T : List Bool → Prop} (hST : ∀ w, S w ↔ T w)
    {a : PNP.QueryCompressionBridge.Candidate}
    (ha : PNP.QueryCompressionBridge.Genuine S a) :
    PNP.QueryCompressionKernel.Genuine T (toKernelCandidate a) := by
  constructor
  · intro w hTw
    exact (mem_candidate_points_iff a w).mp
      (ha.1 w ((hST w).mpr hTw))
  · intro x hx z b hconst
    have hxb : x ∈ a.points :=
      (mem_candidate_points_iff a x).mpr hx
    have hpar := ha.2 x hxb
    have hconstBridge : ∀ y, S y → PNP.QueryCompressionBridge.dot z y = b := by
      intro y hSy
      have hTy : T y := (hST y).mp hSy
      have hdot := hconst y hTy
      simpa [bridge_dot_eq] using hdot
    have hdotBridge := hpar z b hconstBridge
    simpa [bridge_dot_eq] using hdotBridge

/-- The explicit affine-space candidate converted to the kernel type. -/
def finiteAffineSpaceToKernelCandidate
    (A : PNP.QueryCompressionBridge.FiniteAffineSpace) :
    PNP.QueryCompressionKernel.Candidate :=
  toKernelCandidate (PNP.QueryCompressionBridge.FiniteAffineSpace.candidate A)

theorem finiteAffineSpace_toKernel_candidate_spec
    (A : PNP.QueryCompressionBridge.FiniteAffineSpace) :
    (finiteAffineSpaceToKernelCandidate A).WellFormed A.width ∧
      PNP.QueryCompressionKernel.Genuine A.carrier
        (finiteAffineSpaceToKernelCandidate A) := by
  have hspec := PNP.QueryCompressionBridge.FiniteAffineSpace.candidate_spec A
  constructor
  · exact (candidate_wellFormed_iff A.width _).mp hspec.1
  · exact bridge_genuine_toKernel
      (S := A.carrier) (T := A.carrier) (fun _ => Iff.rfl) hspec.2.2

/-! ## Answer-tree and merged-table conversion -/

/-- Map every answer-tree leaf through a candidate conversion. -/
def mapDecisionTree {α β : Type} (f : α → β) :
    PNP.QueryCompressionBridge.DecisionTree α →
      PNP.QueryCompressionBridge.DecisionTree β
  | .leaf value => .leaf (f value)
  | .ask left right =>
      .ask (mapDecisionTree f left) (mapDecisionTree f right)

def toKernelTree
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate)) :
    PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionKernel.Candidate) :=
  mapDecisionTree (List.map toKernelCandidate) tree

def toKernelAnswerTable
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate)) :
    List (List PNP.QueryCompressionKernel.Candidate) :=
  (PNP.QueryCompressionBridge.answerTable tree).map
    (List.map toKernelCandidate)

theorem leaves_mapDecisionTree {α β : Type} (f : α → β)
    (tree : PNP.QueryCompressionBridge.DecisionTree α) :
    (PNP.QueryCompressionBridge.leaves tree).map f =
      PNP.QueryCompressionBridge.leaves (mapDecisionTree f tree) := by
  induction tree with
  | leaf value =>
      simp [mapDecisionTree, PNP.QueryCompressionBridge.leaves]
  | ask left right ihLeft ihRight =>
      simp [mapDecisionTree, PNP.QueryCompressionBridge.leaves,
        ihLeft, ihRight]

theorem answerTable_mapDecisionTree {α β : Type} (f : α → β)
    (tree : PNP.QueryCompressionBridge.DecisionTree α) :
    (PNP.QueryCompressionBridge.answerTable tree).map f =
      PNP.QueryCompressionBridge.answerTable
        (mapDecisionTree f tree) :=
  leaves_mapDecisionTree f tree

theorem toKernelAnswerTable_eq_answerTable_toKernelTree
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate)) :
    toKernelAnswerTable tree =
      PNP.QueryCompressionBridge.answerTable (toKernelTree tree) := by
  exact answerTable_mapDecisionTree (List.map toKernelCandidate) tree

/-- Flatten per-leaf tables and convert every candidate to the kernel type. -/
def toKernelMergedTable
    (tables : List (List PNP.QueryCompressionBridge.Candidate)) :
    List PNP.QueryCompressionKernel.Candidate :=
  (PNP.QueryCompressionBridge.mergeTables tables).map toKernelCandidate

def toKernelMergedAnswerTable
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate)) :
    List PNP.QueryCompressionKernel.Candidate :=
  (PNP.QueryCompressionBridge.mergedAnswerTable tree).map toKernelCandidate

theorem toKernelMergedAnswerTable_eq_toKernelMergedTable
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate)) :
    toKernelMergedAnswerTable tree =
      toKernelMergedTable (PNP.QueryCompressionBridge.answerTable tree) := by
  rfl

theorem mem_toKernelMergedAnswerTable_iff
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate))
    (a : PNP.QueryCompressionKernel.Candidate) :
    a ∈ toKernelMergedAnswerTable tree ↔
      ∃ table, table ∈ PNP.QueryCompressionBridge.answerTable tree ∧
        ∃ b ∈ table, toKernelCandidate b = a := by
  simp only [toKernelMergedAnswerTable,
    PNP.QueryCompressionBridge.mergedAnswerTable,
    PNP.QueryCompressionBridge.mem_mergeTables_iff, List.mem_map]
  constructor
  · rintro ⟨b, ⟨table, htable, hbtable⟩, hba⟩
    exact ⟨table, htable, b, hbtable, hba⟩
  · rintro ⟨table, htable, b, hbtable, hba⟩
    exact ⟨b, ⟨table, htable, hbtable⟩, hba⟩

theorem mem_toKernelMergedAnswerTable_of_leaf_member
    (tree : PNP.QueryCompressionBridge.DecisionTree
      (List PNP.QueryCompressionBridge.Candidate))
    (answers : List Bool)
    (table : List PNP.QueryCompressionBridge.Candidate)
    {a : PNP.QueryCompressionBridge.Candidate}
    (hpath : PNP.QueryCompressionBridge.runWithAnswers tree answers =
      some table)
    (ha : a ∈ table) :
    toKernelCandidate a ∈ toKernelMergedAnswerTable tree := by
  have hmerged :=
    PNP.QueryCompressionBridge.mergedAnswerTable_contains_leaf_candidate
      tree answers table hpath ha
  exact List.mem_map.mpr ⟨a, hmerged, rfl⟩

/-- The bridge answer trees, after merging all leaf tables, as a kernel
`HullLister`. -/
def toKernelHullLister
    (treesFor : Nat → List (List Bool) →
      PNP.QueryCompressionBridge.DecisionTree
        (List PNP.QueryCompressionBridge.Candidate)) :
    PNP.QueryCompressionKernel.HullLister :=
  fun k hs => toKernelMergedAnswerTable (treesFor k hs)

/-! ## End-to-end finite correctness theorem -/

/-- If every leaf candidate is well formed and, at every satisfiable
restriction, the supplied true answer path reaches a leaf table containing a
genuine affine-hull candidate, then merging the converted trees yields exactly
the kernel's finite witness equivalence. -/
theorem mergedTree_search_iff_true_path
    (check : List Bool → Bool) {n : Nat}
    (treesFor : Nat → List (List Bool) →
      PNP.QueryCompressionBridge.DecisionTree
        (List PNP.QueryCompressionBridge.Candidate))
    (answersFor : ∀ (k : Nat) (hs : List (List Bool)),
      PNP.QueryCompressionKernel.History n k hs →
      (∃ w, PNP.QueryCompressionKernel.Models check k hs w) → List Bool)
    (hformed : ∀ (k : Nat) (hs : List (List Bool)),
      PNP.QueryCompressionKernel.History n k hs →
      ∀ table ∈ PNP.QueryCompressionBridge.answerTable (treesFor k hs),
        ∀ a ∈ table,
          PNP.QueryCompressionBridge.Candidate.WellFormed k a)
    (hpathGood : ∀ (k : Nat) (hs : List (List Bool))
      (hist : PNP.QueryCompressionKernel.History n k hs)
      (sat : ∃ w, PNP.QueryCompressionKernel.Models check k hs w),
      let tree := treesFor k hs
      let answers := answersFor k hs hist sat
      ∃ table, PNP.QueryCompressionBridge.runWithAnswers tree answers =
          some table ∧
        ∃ a ∈ table,
          PNP.QueryCompressionBridge.Genuine
            (PNP.QueryCompressionKernel.Models check k hs) a) :
    (∃ x, PNP.QueryCompressionKernel.search check
        (toKernelHullLister treesFor) n = some x) ↔
      ∃ x, x.length = n ∧ check x = true := by
  apply PNP.QueryCompressionKernel.search_iff check
    (toKernelHullLister treesFor)
  · intro k hs hist a ha
    obtain ⟨table, htable, b, hbTable, hba⟩ :=
      (mem_toKernelMergedAnswerTable_iff (treesFor k hs) a).mp ha
    subst hba
    have hwf : PNP.QueryCompressionKernel.Candidate.WellFormed k
        (toKernelCandidate b) :=
      (candidate_wellFormed_iff k b).mp
        (hformed k hs hist table htable b hbTable)
    exact ⟨hwf.2, hwf.1⟩
  · intro k hs hist sat
    let tree := treesFor k hs
    obtain ⟨table, hpath, a, ha, hgen⟩ :=
      hpathGood k hs hist sat
    refine ⟨toKernelCandidate a,
      mem_toKernelMergedAnswerTable_of_leaf_member tree
        (answersFor k hs hist sat) table hpath ha, ?_⟩
    exact bridge_genuine_toKernel
      (S := PNP.QueryCompressionKernel.Models check k hs)
      (T := PNP.QueryCompressionKernel.Models check k hs)
      (fun _ => Iff.rfl) hgen

/-! ## Finite union over sampled random seeds -/

def sampledHullLister (seeds : Nat)
    (treesForSeed : Nat → List (List Bool) → Nat →
      PNP.QueryCompressionBridge.DecisionTree
        (List PNP.QueryCompressionBridge.Candidate)) :
    PNP.QueryCompressionKernel.HullLister :=
  fun k hs =>
    (List.range seeds).flatMap fun seed =>
      toKernelMergedAnswerTable (treesForSeed k hs seed)

theorem mem_sampledHullLister_iff
    (seeds : Nat)
    (treesForSeed : Nat → List (List Bool) → Nat →
      PNP.QueryCompressionBridge.DecisionTree
        (List PNP.QueryCompressionBridge.Candidate))
    (k : Nat) (hs : List (List Bool))
    (a : PNP.QueryCompressionKernel.Candidate) :
    a ∈ sampledHullLister seeds treesForSeed k hs ↔
      ∃ seed, seed < seeds ∧ a ∈ toKernelMergedAnswerTable
        (treesForSeed k hs seed) := by
  simp only [sampledHullLister, List.mem_flatMap, List.mem_range]

/-- One-sided finite random-seed interface: every leaf of every sampled seed
tree is well formed, and whenever the restricted instance is satisfiable at
least one sampled seed reaches a genuine-hull candidate on its true answer
path.  No probability bound is asserted here. -/
theorem sampledTrees_search_iff_one_good_seed
    (check : List Bool → Bool) {n seeds : Nat}
    (treesForSeed : Nat → List (List Bool) → Nat →
      PNP.QueryCompressionBridge.DecisionTree
        (List PNP.QueryCompressionBridge.Candidate))
    (hformed : ∀ (k : Nat) (hs : List (List Bool))
      (_hist : PNP.QueryCompressionKernel.History n k hs)
      (seed : Nat), seed < seeds →
      ∀ table ∈ PNP.QueryCompressionBridge.answerTable
          (treesForSeed k hs seed),
        ∀ a ∈ table,
          PNP.QueryCompressionBridge.Candidate.WellFormed k a)
    (hgood : ∀ (k : Nat) (hs : List (List Bool))
      (_hist : PNP.QueryCompressionKernel.History n k hs),
      (∃ w, PNP.QueryCompressionKernel.Models check k hs w) →
      ∃ seed, seed < seeds ∧
        ∃ (answers : List Bool)
          (table : List PNP.QueryCompressionBridge.Candidate),
          PNP.QueryCompressionBridge.runWithAnswers
              (treesForSeed k hs seed) answers = some table ∧
            ∃ a ∈ table,
              PNP.QueryCompressionBridge.Genuine
                (PNP.QueryCompressionKernel.Models check k hs) a) :
    (∃ x, PNP.QueryCompressionKernel.search check
        (sampledHullLister seeds treesForSeed) n = some x) ↔
      ∃ x, x.length = n ∧ check x = true := by
  apply PNP.QueryCompressionKernel.search_iff check
    (sampledHullLister seeds treesForSeed)
  · intro k hs hist a ha
    obtain ⟨seed, hseed, haSeed⟩ :=
      (mem_sampledHullLister_iff seeds treesForSeed k hs a).mp ha
    obtain ⟨table, htable, b, hbTable, hba⟩ :=
      (mem_toKernelMergedAnswerTable_iff
        (treesForSeed k hs seed) a).mp haSeed
    subst hba
    have hbridge := (candidate_wellFormed_iff k b).mp
      (hformed k hs hist seed hseed table htable b hbTable)
    exact ⟨hbridge.2, hbridge.1⟩
  · intro k hs hist sat
    obtain ⟨seed, hseed, answers, table, hpath, a, ha, hgen⟩ :=
      hgood k hs hist sat
    refine ⟨toKernelCandidate a, ?_, ?_⟩
    · rw [mem_sampledHullLister_iff]
      refine ⟨seed, hseed, ?_⟩
      exact mem_toKernelMergedAnswerTable_of_leaf_member
        (treesForSeed k hs seed) answers table hpath ha
    · exact bridge_genuine_toKernel
        (S := PNP.QueryCompressionKernel.Models check k hs)
        (T := PNP.QueryCompressionKernel.Models check k hs)
        (fun _ => Iff.rfl) hgen

/-! ## Axiom audit -/

#print axioms finiteAffineSpace_toKernel_candidate_spec
#print axioms toKernelAnswerTable_eq_answerTable_toKernelTree
#print axioms mergedTree_search_iff_true_path
#print axioms sampledTrees_search_iff_one_good_seed

/-!
## Scope boundary

This file closes only the finite conversion and search-equivalence layer.  It
does not formalize a full NP oracle protocol, extraction of finite affine
presentations from an arbitrary NP verifier, oracle-machine or query-encoding
simulation, polynomial running time, or a complexity-class separation.
-/

end PNP.QueryCompressionAssembly
