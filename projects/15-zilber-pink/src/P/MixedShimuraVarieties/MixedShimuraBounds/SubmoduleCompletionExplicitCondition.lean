import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.MixedShimuraVarieties.DatumProducts.FrameCondition
import P.PureShimuraVarieties.PolydiscPointCounting.MatrixCondition
import P.SiegelSubdomainBounds.MumfordTateBounds.SubmoduleCompletionCondition
import P.PureShimuraBounds.CanonicalModels.SubmoduleCompletionCondition
import P.PureShimuraBounds.EffectiveWitnesses.StarCondition

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.H
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion casesZero ElimCardValuationSubringCondition mvPowerSeries_3 subalgebraInProof_3 ExplicitInequalitiesImpl)
open SiegelModularVarieties (IdealIndRenameBindData spanBound pNeEval)
open SiegelModularVarieties.F (isHomogeneousIdentity)
def MatrixRankCondition : Prop := ∀ (D : Dt) U y, D.IntegralIdentityLogCondition U y → ∃ (H : Dt) (φ : Matrix (Fin D.n) (Fin H.n) ℚ), φ.rank = H.n ∧
  (∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) ∧ LinearMap.range φ.mulVecLin = D.aevalEqPolynomial U ∧ y - matrixInProof_4 φ *ᵥ H.y₀ ∈ submoduleInProof_2 (U ⊓ D.cenImpl U) ∧
  (fun x => matrixInProof_4 φ *ᵥ x + (y - matrixInProof_4 φ *ᵥ H.y₀)) '' H.X = D.submoduleSubmodule U y
def SubgroupZModContainsSpecialLinear : Prop := AdelicGaloisAction.DerivationSubringCondition fun g D _ π => ∀ M 𝒯 R, SiegelModularVarieties.MatrixZModCondition g M 𝒯 → 3 ∣ M → ContainsSpecialLinearImpl R → g ≤ R → M ≤ R → D.n ≤ R →
  ∃ (Λ : _) (k m : ℕ) (H : _ → ℂ) (t : _ → SiegelModularVarieties.Pt g), InvariantKernel.MatrixZModCondition D Λ (A 3 R) ∧ k + m ≤ A 3 R ∧ (∀ τ ∈ pNeEval g, t (π τ) = τ) ∧
    (∀ y ∈ D.X, H y ≠ 0) ∧ AdelicGaloisAction.SubgroupMemPtsMvPolynomialDerivData D M Λ k fun y (I : Fin m → SiegelModularVarieties.toLexInProof g M) => H y * ∏ l, spanBound M (t y) (I l)
def IntermediateFieldGeneralType : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 R Y Z, SiegelModularVarieties.F.ModelInProof X θ 𝒯 → ContainsSpecialLinearImpl R → Fintype.card κ ≤ R → SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Y →
  Maximal (fun W => SiegelModularVarieties.F.Subvariety X (isHomogeneousIdentity θ) W ∧ W ⊆ Y) Z → (ElimCardValuationSubringCondition R fun z => ∃ p ∈ Y, IdealIndRenameBindData (θ p) z) → ElimCardValuationSubringCondition (A 9 R) fun z => ∃ p ∈ Z, IdealIndRenameBindData (θ p) z
def UniformBoundsGeneralPosition : Prop := ∀ g M, MixedSiegelBounds.subringInProof 8 g M → ∀ r R, MixedSiegelBounds.repEqTop g r M R → ∀ (𝔥 : SiegelModularVarieties.Lie (g + r)) T, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T → OptimalSubvarieties.TotalDegreeCondition 𝔥 R →
  ElimCardValuationSubringCondition (A 30 R) fun z => ∃ T' ∈ SiegelModularVarieties.fixedFieldMemIcc (OptimalSubvarieties.subgroupInProof_5 g r M) (OptimalSubvarieties.submoduleSubmodule 𝔥 T), IdealIndRenameBindData (OptimalSubvarieties.co M T') z
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def PolynomialValuationCondition : Prop := ∀ D R, mvPowerSeries_3 D R → ∀ U y, D.IntegralIdentityLogCondition U y → (∃ n ≤ R, D.MatrixSubmoduleCondition U n) →
  ElimCardValuationSubringCondition (F R) fun z => ∃ x ∈ PureShimura.fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y), IdealIndRenameBindData ((S.C D).θ 3 x) z
def SubmoduleCompletionExplicitCondition_3 : Prop := MatrixRankCondition → ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → PureShimuraBounds.ComplexityBounds.MatrixSubmoduleCondition_4 F → PureShimuraBounds.SiegelSetBounds.IntermediateFieldCountableCondition F → PolynomialValuationCondition (casesZero F) S
def SubsemiringDepMatrixCondition : Prop := AdelicGaloisAction.DerivationSubringCondition fun g D ρ π => ∀ M R, MixedSiegelBounds.subringInProof 8 g M → SiegelOptimalBounds.E 95 M ≤ R → g ≤ R → mvPowerSeries_3 D R → (∀ i, subalgebraInProof_3 R (ρ (Pi.single i 1))) →
  ∃ G, ElimCardValuationSubringCondition (F R) G ∧ ∀ τ ∈ pNeEval g, ∀ y ∈ D.X, ∀ a b, IdealIndRenameBindData (spanBound M τ) a → IdealIndRenameBindData ((S.C D).θ M y) b → (G (a, b) ↔ y ∈ PureShimura.fixedFieldMemIcc (D.subMembership M) {π τ})
def InfDistCondition_2 : Prop := SubgroupZModContainsSpecialLinear → PureShimuraBounds.CanonicalModels.MatrixIsCompactCondition → PureShimuraBounds.CanonicalModels.ContainsSpecialLinearCardCondition_13 → PureShimuraBounds.MatrixNatCastNatAbsTheory.ContainsSpecialLinearMinpoly → PureShimuraBounds.MatrixNatCastNatAbsTheory.SubMembershipValuationCondition_2 → PureShimuraBounds.MatrixNatCastNatAbsTheory.ValuationConditionInrInlCondition → PureShimuraBounds.MatrixNatCastNatAbsTheory.IntermediateFieldContainsSpecial →
  ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → PureShimuraBounds.AppendBijTheory.ValCondition_3 F → PureShimuraBounds.AppendBijTheory.FiniteDimensionalFinrankCondition_2 F S → SubsemiringDepMatrixCondition (casesZero F) S
def SubmoduleSubmoduleBaseVarCondition : Prop := IsAlgClosedCharZeroCondition_5 fun g r B => ∀ R (l : B.L r) x, genSubgroupEquiv B R → g + r ≤ R → IntegralIdentityLogCondition l x → TotalDegreeCondition l R → ∃ U, IntegralIdentityLogCondition (l.1, U) x ∧ submoduleSubmodule (l.1, U) x = submoduleSubmodule l x ∧
  (∃ n ≤ F R, B.E.MatrixSubmoduleCondition U n) ∧ ∀ γ, OptimalSubvarieties.baseVarInProof γ → ∀ η ∈ B.E.subMembership 3, ∀ z ∈ B.X r, z.1 ∈ SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule l.1 x.1 →
    B.filterInProof_4 z ∈ arithmeticAction η '' B.E.submoduleSubmodule U (B.filterInProof_4 x) → ∃ k, SubSubmoduleCondition k z ∧ minpolyIdentity k z ≤ minpolyIdentity l x ∧
      submoduleSubmodule k z = {w ∈ B.X r | w.1 ∈ SiegelModularVarieties.arithmeticActionImpl γ.1 '' OptimalSubvarieties.submoduleSubmodule l.1 x.1 ∧ B.filterInProof_4 w ∈ arithmeticAction η '' B.E.submoduleSubmodule U (B.filterInProof_4 x)}
def SubmoduleCompletionExplicitCondition_7 : Prop := ∀ F, submoduleCompletion F → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → SubmoduleSubmoduleBaseVarCondition (casesZero F)
def SubmoduleCompletionExplicitCondition_10 : Prop := IntermediateFieldGeneralType → UniformBoundsGeneralPosition → SubringBaseCondition_2 → ModSpecTheory.InfinitePlaceSubgroupZModCondition 8 → ModSpecTheory.InfinitePlaceModelCondition 8 → ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → PolynomialValuationCondition F S → SubsemiringDepMatrixCondition F S → SubmoduleSubmoduleBaseVarCondition F → SubringSubmoduleSubmoduleCondition (casesZero F) S
end MixedShimuraBounds.H
