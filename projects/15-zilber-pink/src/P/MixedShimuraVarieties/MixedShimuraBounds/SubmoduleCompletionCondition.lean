import P.PureShimuraBounds.AlgebraicPointConditions.ExplicitConstantsFormCondition
import P.SpecialClosureComplexity.HilbertFunctionBounds.TrueMinimal
import P.SiegelThetaBounds.ThetaMapImages.SubmoduleConditionTorsionPoints
import P.PureShimuraBounds.CanonicalModels.ValSpan
import P.PureShimuraVarieties.ShimuraDatumOperations.MkMulMkFromBlocksApply

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixNatCastNatAbsTheory
open PureShimura PureShimura.Dt Matrix ValInvImpTheory
open ReplaceNormAddLeOfLeTheory (MemPtsEvalGtCondition SubgroupZModMemPtsCondition submoduleInProof_154 submoduleSubmoduleCard)
open PureShimura.Top (KInProof)
open PureShimura.W (IsStarProjectionCondition)
open Module (finrank)
section
variable (S : EvenAevalIdentityValuationData) (D D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : MatrixMvPolynomialCondition D'.n ℝ)
def IntermediateFieldCountableCondition_3 (P P' : memPts D.n) (c : ℝ) := valuationLePow fun h : AdelicGaloisAction.SpanBoundArithmeticActionCondition ∧ 0 < c => h.1 D P P' c h.2
def subgroupZModTop := valuationLePow fun h : AdelicGaloisAction.PrimesSubCondition => h D
def topInProof_52 := valuationLePow fun h : Top.MatrixSubgroupCondition ∧ KInProof D D' α z => h.1 D D' α z h.2
def topInProof_62 := valuationLePow fun h : E.SubalgebraFinrankCondition_2 S ∧ D.Hom D' α => h.1 D D' α h.2
def topSubmoduleCondition (O : Set (MatrixMvPolynomialCondition D.n ℝ)) := valuationLePow fun h : Top.SubalgebraFinrankCondition_6 S D O => h
variable {D D'}
def topInProof_60 (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) := valuationLePow fun h : Top.SubalgebraFinrankCondition ∧ KInProof D D' α z => h.1 D D' C C' α z h.2
end

def ContainsSpecialLinearSubDepCondition : Prop := ∀ D R, ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → ∃ c ≤ A 30 R, submoduleMvPolynomial_6 D c
def ContainsSpecialLinearMinpoly : Prop := ∀ (D : Dt) R z, ContainsSpecialLinearImpl R → D.n ≤ R → MvPolynomialMatrixCondition ℝ R z → D.aevalEqPolynomial (D.subDep z) = ⊥ → AdelicGaloisAction.SubmoduleSpanCondition (D.subDep z) (A 9 R)
def SubgroupZModSubringCondition : Prop := ∀ D D' R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → mvPowerSeries_3 (RelAevalAllRelData.sumInProof D D') (A 1 R)
def KernelIsMarkovKernelCondition : Prop := ∀ (D : Dt) b B Γ, SubMembershipSubgroupCondition D 3 b → InvariantKernel.MatrixZModCondition D Γ B → ∀ γ ∈ D.subMembership 3, ∃ t ∈ D.subMembership 3, subringMvPolynomial ((D.n * b + 1) ^ B) t ∧ γ * t⁻¹ ∈ Γ
def ExtSubalgebraCondition : Prop := ∀ F, submoduleCompletion F → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → submoduleInProof_154 (casesZero F)
def SubmoduleCompletionContainsSpecial : Prop := ∀ F, submoduleCompletion F → SiegelSetBounds.IntermediateFieldCountableCondition F → submoduleSubmoduleCard (casesZero F)
def ContainsSpecialLinearCondition_10 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) R, ContainsSpecialLinearImpl R → ValInvImpTheory.TotalDegreeCondition D R → MemPtsEvalGtCondition D R → SubgroupZModMemPtsCondition D R → SubalgebraValuationPrimesCondition_2 C (A 99 R)
def ContainsSpecialLinearCondition_3 : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) b, ContainsSpecialLinearImpl b → D.n ≤ b → IsAlgebraicSubringCondition b (C.ζ 3) → SubalgebraSubIffCondition C b → SubalgebraSubIffCondition_2 C b → SubalgebraValuationPrimesCondition_2 C b → SubMembershipUnivCondition C (A 9 b)
def SubalgebraSumCondition : Prop := ∀ D D' α z R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → subalgebraInProof_3 R α → MvPolynomialMatrixCondition ℝ R z → KInProof D D' α z → MemPtsEvalGtCondition (RelAevalAllRelData.sumInProof D D') R →
  ∃ c ≤ A 99 R, topInProof_52 D D' α z c

def ContainsSpecialLinearCardCondition_45 : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] R (G : (κ → ℂ) × (κ' → ℂ) → Prop) p q k η, ContainsSpecialLinearImpl R → Fintype.card κ ≤ R →
  Fintype.card κ' ≤ R → ElimCardValuationSubringCondition R G → G (p, q) → {q' | G (p, q')}.Countable → HsImpl k η p →
    ∃ k', k ≤ k' ∧ finrank ℚ k' ≤ A 3 R * finrank ℚ k ∧ HsImpl k' (A 3 R * (η + 1)) q
def ContainsSpecialLinearCardCondition_17 : Prop := ∀ (D D' : Dt) (C : D.BaseBaseIsAlgebraicYData) (C' : D'.BaseBaseIsAlgebraicYData) α z R, ContainsSpecialLinearImpl R → C.r 3 ≤ R → C'.r 3 ≤ R → IsAlgebraicSubringCondition R (C'.ζ 3) →
  (∀ y ∈ D.X, matrixInProof_4 α *ᵥ y + z ∈ D'.X) → ElimCardValuationSubringCondition R (MatrixCardCondition D.X (C.θ 3) fun y => C'.θ 3 (matrixInProof_4 α *ᵥ y + z)) → topInProof_60 α z C C' (A 20 R)
def ContainsSpecialLinearSubalgebra : Prop := ∀ (D : Dt) (C : D.BaseBaseIsAlgebraicYData) R, ContainsSpecialLinearImpl R → C.r 3 ≤ R → ElimCardValuationSubringCondition R (MatrixCardCondition D.X (C.θ 3) (C.θ 3)) → IdealMvPolynomialCondition_6.MvPolynomialMatrixCondition_7 C (A 20 R)
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def ProjectiveVarietiesCondition_4 : Prop := ∀ D D' α R, mvPowerSeries_3 D R → mvPowerSeries_3 D' R → subalgebraInProof_3 R α → D.Hom D' α → ∃ c ≤ F R, topInProof_62 S D D' α c
def IsDomainHenselianLocalRingCondition : Prop := ∀ D R, mvPowerSeries_3 D R → IdealMvPolynomialCondition_6.MvPolynomialMatrixCondition_7 (S.C D) (F R)
def SubmoduleCondition_17 : Prop := ∀ D U₀ R, ComplexityBounds.SubmoduleForAllDataCondition R D U₀ → ∃ c ≤ F R, topSubmoduleCondition S D (submoduleInProof_2 U₀) c
def SubmoduleCompletionExplicitCondition_6 : Prop := ContainsSpecialLinearCardCondition_17 → ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → ProjectiveVarietiesCondition_4 (casesZero F) S
def LieCondition_4 : Prop := ContainsSpecialLinearSubalgebra → ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → IsDomainHenselianLocalRingCondition (casesZero F) S
def FullConditionSubmonoidCondition : Prop := SubgroupZModSubringCondition → SubalgebraSumCondition → ContainsSpecialLinearCardCondition_17 → ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → ComplexityBounds.MatrixSubmoduleCondition_3 F → submoduleInProof_154 F → SubmoduleCondition_17 F S → ContainsSpecialLinearCondition (casesZero F) S
def CanonicalHeightsModelCondition : Prop := ContainsSpecialLinearCondition_10 → ∀ F S, submoduleCompletion F → submoduleInProof_154 F → submoduleSubmoduleCard F → ContainsSpecialLinearPderivCondition (casesZero F) S
theorem isIntegralDistinct {F S} (n : ∀ D, SubfieldExplicitInequalities (S.C D)) (a : ContainsSpecialLinearCondition F S) (b : AffineHeightInlIdentityCondition F S) (c : ContainsSpecialLinearPderivCondition F S) : SubringCharZeroCondition_4 F := fun D C _ R s h _ => by
  obtain rfl : C = S.C D := h.choose_spec.trans (n D).choose_spec.symm
  exact ⟨a D R s, b D R s, c D R s⟩

def ContainsSpecialLinearSubmodule_5 : Prop := ∀ D R, mvPowerSeries_3 D R → IsStarProjectionCondition D → ∃ c ≤ F R, valuationLePow (fun h : InvariantKernel.LieCardCondition ∧ IsStarProjectionCondition D => h.1 D h.2 D.n) c
def ContainsSpecialLinearSubmodule_8 : Prop := ∀ n R, ContainsSpecialLinearImpl R → n ≤ R → ∃ c ≤ F R, valuationLePow (fun h : InvariantKernel.FlipConditionCondition_2 => h n) c
def SubmoduleCompletionCondition_2 : Prop := ∀ F, submoduleCompletion F → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → ComplexityBounds.SSImpl F → CanonicalModels.FiniteDimensionalSubringCondition (casesZero F)
def SubmoduleCompletionCondition_3 : Prop := KernelIsMarkovKernelCondition → ∀ F, submoduleCompletion F → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → CanonicalModels.FiniteDimensionalSubringCondition F → ContainsSpecialLinearSubmodule_5 F → ContainsSpecialLinearSubmodule_8 F → CanonicalModels.SubMembershipSubgroupEquivCondition (casesZero F)
end PureShimuraBounds.MatrixNatCastNatAbsTheory
