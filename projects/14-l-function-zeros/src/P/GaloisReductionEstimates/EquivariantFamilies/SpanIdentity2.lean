module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
import P.Framework.PrimePowerFiltrations.EquivariantRules.Subgroup
import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.IInfCongrConeEq
import P.Framework.GaussianModelRealization.PartitionPaths.Renaming

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.FamilyOperations.CoeBiUnionDisjointBiUnionRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Φ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Φ α)]

private theorem indepGt_15 {Θ : σ → Type} [∀ α, Fintype (Θ α)] {V : MixedSampleSpace → ∀ α, Θ α} (hV : IsUniformLocal V) {b : σ}
    {s : Finset σ} (hb : b ∉ s) : Indep (fun ω => V ω b) (fun ω (β : s) => V ω β) := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := MutuallyIndependent.pairwiseGtDisjoint ((iffCardSubmoduleIndep (E := fun α ω => V ω α)).1 hV).2
  have h1 : DependsOn (moveVar g (fun ω => V ω b)) (I b : Set MixedAlphabetIndex) := hDepPos_3 b
  have h2 : DependsOn (moveVar g (fun ω (β : s) => V ω β)) ((s.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) := by
    intro ω ω' h
    funext β
    exact hDepPos_3 β fun n hn => h n (by simp only [Finset.coe_biUnion, Set.mem_iUnion]; exact ⟨β, β.2, hn⟩)
  have hdisj : Disjoint (I b) (s.biUnion I) := by
    rw [Finset.disjoint_biUnion_right]
    intro β hβ
    exact hd fun e => hb (e ▸ hβ)
  have hi := (indepInProof h1 h2 hdisj).locInProof g⁻¹
  rwa [← ExportDependsOnTheory.locIdentity_4, ← ExportDependsOnTheory.locIdentity_4, inv_mul_cancel] at hi

private theorem valueEqZero_1048 {Θ : Type} (Z : MixedSampleSpace → Θ) : projFixedByStabilizer Z (0 : w.A.M.F) = 0 :=
  DependsOnIndATheory.projEqU (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 (submoduleMatrixIsClosed Z).1.zero (fun v _ => le_rfl) (matrixEqPow _).ge

theorem spanIdentity_94 (y : σ → w.A.M.F) (X : MixedSampleSpace → ∀ α, Γ α) (U : MixedSampleSpace → ∀ α, Φ α)
    (evalInProof_31 : IsUniformLocal fun ω α => (X ω α, U ω α))
    (hy : ∀ α, (y α).firstMoment = 0 ∧ IsFixedByStabilizer (fun ω => (X ω α, U ω α)) (y α)) :
    projFixedByStabilizer X (boxSum Finset.univ y) = boxSum Finset.univ fun α => projFixedByStabilizer (fun ω => X ω α) (y α) := by
  classical
  have hV := (iffCardSubmoduleIndep (E := fun α ω => (X ω α, U ω α))).1 evalInProof_31
  set z : σ → w.A.M.F := fun α => projFixedByStabilizer (fun ω => X ω α) (y α) with hz
  have hfst : ∀ α, IsDeterminedBy (fun ω => X ω α) (fun ω => (X ω α, U ω α)) := fun α ω ω' e => congrArg Prod.fst e
  have minpolyInProof_4 : ∀ α, IsPolarToInvariants (y α) ∧ IsFixedByStabilizer (fun ω => (X ω α, U ω α)) (y α) := fun α =>
    ⟨matrixCondition_4 w.A.prod (hy α).1, (hy α).2⟩
  have integerInProof_16 : ∀ α, IsPolarToInvariants (z α) ∧ IsFixedByStabilizer (fun ω => (X ω α, U ω α)) (z α) := fun α =>
    ⟨matrixCondition_4 w.A.prod (MatrixTranslateIsSymmPhaseCases.valueEqZero_100 _ (hy α).1), (MatrixTranslateIsSymmPhaseCases.submoduleMatrix_11 _ (y α)).mono (hfst α)⟩
  obtain ⟨K, hK, hExpBound_11, -⟩ := matrixConditionMembership hV.2 minpolyInProof_4
  obtain ⟨K', hK', hHKInProof_5, hHKInProof_4⟩ := matrixConditionMembership hV.2 integerInProof_16
  have key : ∀ s : Finset σ, projFixedByStabilizer (fun ω (β : s) => X ω β) (boxSum s y) = boxSum s z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa [boxSum] using valueEqZero_1048 (w := w) (fun ω (β : (∅ : Finset σ)) => X ω β)
    | @insert b s hb ih =>
      rw [spanIdentity_4 hK hb (fun i _ => hExpBound_11 i), spanIdentity_4 hK' hb (fun i _ => hHKInProof_5 i)]
      have hc : projFixedByStabilizer (fun ω (β : ↥(insert b s : Finset σ)) => X ω β) (y b ⊞₂ boxSum s y) =
          projFixedByStabilizer (pairVariables (fun ω => X ω b) (fun ω (β : s) => X ω β)) (y b ⊞₂ boxSum s y) := by
        refine projMonoEq (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
        · have e1 := congrArg Prod.fst e
          have e2 := congrArg Prod.snd e
          simp only at e1 e2
          funext ⟨β, hβ⟩
          rcases Finset.mem_insert.1 hβ with h | h
          · subst h
            exact e1
          · exact congrFun e2 ⟨β, h⟩
        · refine Prod.ext ?_ ?_
          · exact congrFun e ⟨b, Finset.mem_insert_self b s⟩
          · funext β
            exact congrFun e ⟨β, Finset.mem_insert_of_mem β.2⟩
      rw [hc]
      have hind : Indep (fun ω => (X ω b, U ω b)) (fun ω (β : s) => (X ω β, U ω β)) :=
        indepGt_15 evalInProof_31 hb
      have hfix : IsFixedByStabilizer (fun ω (β : s) => (X ω β, U ω β)) (boxSum s y) := by
        intro g hg
        rw [spanIdentity_2]
        exact LevelLift.spanIdentity fun β hβ =>
          ((minpolyInProof_4 β).2.mono (fun ω ω' e => congrFun e ⟨β, hβ⟩)) g hg
      have hd := distBound_55 hind (Z := fun ω => X ω b) (Z' := fun ω (β : s) => X ω β) (hfst b)
        (fun ω ω' e => funext fun β => congrArg Prod.fst (congrFun e β)) (minpolyInProof_4 b).2 hfix (minpolyInProof_4 b).1 (integerInProof_16 b).1
      have hpr : polynomialIff (projFixedByStabilizer (fun ω (β : s) => X ω β) (boxSum s y)) = 0 := by
        rw [ih]
        exact (matrixConditionIffPolynomialIff _).1 (hHKInProof_4 _ ((IsDenseEqvTheory_2.smulBox hK').spanInProof fun i _ => hHKInProof_5 i))
      rw [hpr, show radius (0 : w.A.M.F) = 0 from dist_self 0, mul_zero] at hd
      have h2 := le_antisymm hd (sq_nonneg _)
      rw [dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h2), ih]
  have hu := key Finset.univ
  rw [← hu]
  refine projMonoEq (fun ω ω' e => ?_) (fun ω ω' e => ?_) _
  · funext β
    exact congrFun e ⟨β, Finset.mem_univ β⟩
  · funext β
    exact congrFun e β

end ArtinLSeries.FamilyOperations.CoeBiUnionDisjointBiUnionRightTheory
