import P.PureShimuraBounds.EffectiveWitnesses.DynamicalSetting
import P.PureShimuraBounds.SpreadingOutSubrings.LiePlaceMaxCondition

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M
open PureShimura PureShimura.GradedRingModels PureShimura.HeckeFrobenius
open matrixInProof_3 (valuationSubringInProof DepTauCardDepData DomIsDomainIsUnitSubringData placeMax)
open MulSemiringActionCarrier (ProjectiveVarietiesCondition_3 SubalgebraStdCondition_2 SubgroupValuationSubringCoprimePhi)
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def SubringMatrixConditionCondition : Prop := ∀ (D : Dt) R, mvPowerSeries_3 D R → ∃ (s : DepTauCardDepData) (l : ℕ) (H : PureShimura.SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l), ∃ ν 𝒬 E₀, PureShimuraBounds.C.SubmoduleMvPolynomialOutRowData (F R) s H ν 𝒬 ∧ IntegralLieConnections.FInProof D s E₀
def MatrixCondition_3 : Prop := EvalElimCondition_2 S fun _ _ _ _ o m R => PureShimuraBounds.C.subringInProof_5 (F R) o m
def hcoordEachInl : Prop := submoduleDep_5 S fun D 𝔱 _ o m x R => ∀ ε, ProjectiveVarietiesCondition_3 (S.C D) o m ε → ∃ (s : DepTauCardDepData) (l : ℕ) (H : PureShimura.SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : dualNumber) (W : IntegralAffineCharts.DetIdentityAlgAlgebraicNumbersToData D (S.C D) s K), SubalgebraStdCondition_2 s H μ ∧ (MatrixDerivationCondition s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ existsSingle_2 (F R) ∧ PureShimuraBounds.C.SubgroupRangeCondition (F R) W) ∧ R.factorial ∣ N₀ ∧
    existsSingle_2 R ≤ K ∧ W.FinFiniteDimensionalAlgebraicData H N₀ ∧ W.PrimeValuationSubringCondition_4 N₀ ∧ W.SubmoduleParSubalgebraMatrixBindData o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : valuationSubringInProof p) r m₀ δ,
      SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ → W.PrimeSubgroupEquivEtaleLamToData N₀ v
def MvPolynomialSubgroupCondition_3 : Prop := submoduleDep_5 S fun D 𝔱 _ o m x R => ∀ ε, ProjectiveVarietiesCondition_3 (S.C D) o m ε → ∃ (s : DepTauCardDepData) (l : ℕ) (H : PureShimura.SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : dualNumber) (𝒢 : Set (DomIsDomainIsUnitSubringData (S.C D) s K N₀)), SubalgebraStdCondition_2 s H μ ∧ (MatrixDerivationCondition s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ existsSingle_2 (F R) ∧ ∀ g ∈ 𝒢, PureShimuraBounds.C.MatrixAttributeFromColsData (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ existsSingle_2 R ≤ K ∧ placeMax (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : valuationSubringInProof p) r m₀ δ,
      SubgroupValuationSubringCoprimePhi (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, matrixInProof_3.FamImpl v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end PureShimuraBounds.M
