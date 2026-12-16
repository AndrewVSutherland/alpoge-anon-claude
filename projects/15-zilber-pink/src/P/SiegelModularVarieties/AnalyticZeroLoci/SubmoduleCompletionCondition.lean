import P.SiegelModularVarieties.AnalyticZeroLoci.YUConditionMatrixConditionCondition
import P.PureShimuraVarieties.SiegelSets.BallAnalyticOnNhd

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.Z
open PureShimura PureShimura.Z PureShimura.H Matrix
open Module (finrank)
open Height (logHeight₁)
def ContainsSpecialLinearCardCondition_42 : Prop := ∀ (ι : Type) [Fintype ι] (x : ι → ℂ) (f : ℕ → ℕ) (s : ℕ), ContainsSpecialLinearImpl s → (∀ n, SiegelOptimalBounds.iteratedTower 3 n ≤ f n) →
  ∃ i ≤ 2 ^ Fintype.card ι, ∃ I p, MixedSiegelBounds.H.AlgebraicNumbersMatrixIntermediate x ∅ ∅ (SiegelOptimalBounds.iteratedTower 1 (f^[i] s)) (f^[i + 1] s) I p
def SubringValuationConditionCondition : Prop := ∀ (k : snocLast) [NumberField k] (s R : ℕ) (w : Fin s → k) (z : k), ContainsSpecialLinearImpl R → s ≤ R → rowInProof R w z →
  logHeight₁ z ≤ A 1 R * (∑ a, logHeight₁ (w a) + finrank ℚ k)
def SubMembershipSubalgebraCondition : Prop := MixedSiegelBounds.H.MvPolynomialContainsSpecialLinear_2 (SiegelOptimalBounds.iteratedTower 20) → SubringValuationConditionCondition → IndepCondition_2 → ProofCondition → NumberFieldSubmoduleCondition_6 → MvPolynomialCardCondition_35 → SubringPderivGtCondition → CharZeroDerivationCondition_26 → IdealIdentityAlgebraicNumbers
section
variable (D : Dt) (R b : ℕ)
def SubMembershipSubalgebraCondition_3 : Prop := ∀ q ≤ R, 0 < q → ∀ α, SubalgebraEndFilterRelData D q α → ∃ γ ∈ D.subMembership 3, subalgebraInProof_3 b (algebraMapIffMul γ * α)
def SubalgebraSubMembershipCondition_2 : Prop := ∀ q ≤ R, 0 < q → ∃ (M a : ℕ) (𝒜 : Fin (a + 1) → FlipCondition D.n ℚ), M + a ≤ b ∧ 𝒜 0 = 1 ∧ MatrixZModCondition M 𝒜 ∧ (∀ i, subalgebraInProof_3 b (𝒜 i)) ∧
  ∀ α, SubalgebraEndFilterRelData D q α → ∃ i, ∃ δ ∈ D.subMembership 3, α = algebraMapIffMul δ * 𝒜 i
variable {D}
def NumberFieldSubalgebraCondition_29 (C : D.BaseBaseIsAlgebraicYData) (c : ℕ) : Prop := ∀ y (k : snocLast) [NumberField k] (r : ℝ), C.subalgebraInProof k y → ToMultisetCondition C k y r →
  C.DerivationMvPolynomialCondition k y ((finrank ℚ k + 2) ^ c * (r + 1))
end
variable (F : ℕ → ℕ) (S : EvenAevalIdentityValuationData)
def AckFinrankCondition := SiegelSetBounds.ValuationSubringIsTranscendenc F SubMembershipSubalgebraCondition_3
def MvPolynomialEvalCondition_4 := SiegelSetBounds.ValuationSubringIsTranscendenc F SubalgebraSubMembershipCondition_2
def SubmoduleCompletionCondition : Prop := ∀ D R, mvPowerSeries_3 D R → ∃ c, ArithmeticAbelianHeightsDualData (S.C D) c F (F R)
def SubmoduleCompletionExplicitCondition : Prop := ∀ D R, mvPowerSeries_3 D R → NumberFieldSubalgebraCondition_29 (S.C D) (F R)
def SubmoduleCompletionExplicitCondition_8 : Prop := ∀ F, submoduleCompletion F → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → SiegelSetBounds.LieSubgroupCondition F → AckFinrankCondition (casesZero F)
def BindCondition : Prop := ∀ F, submoduleCompletion F → AckFinrankCondition F → MvPolynomialEvalCondition_4 (casesZero F)
def SubmoduleCompletionExplicitCondition_5 : Prop := ∀ F S, submoduleCompletion F → ExplicitInequalitiesImpl F S → PureShimuraBounds.SubmoduleIsHomogeneousCondition F → SiegelSetBounds.BasisAevalIdentityCondition F → SiegelSetBounds.BasisDifferentiableCondition F → SiegelSetBounds.supportMonomialSubalgebraCondition_2 F → SiegelSetBounds.ballInProof_2 F S → SiegelSetBounds.TotalDegreeIdealCondition F S → SiegelSetBounds.ballInProof_4 F S →
  MvPolynomialEvalCondition_4 F → SubmoduleCompletionCondition (casesZero F) S
def SubmoduleCompletionCondition_6 : Prop := NumberFieldSubalgebraCondition → ∀ F S, submoduleCompletion F → SubmoduleCompletionCondition F S → SubmoduleCompletionExplicitCondition (casesZero (mvPolynomialPolynomial (casesZero F))) S
end PureShimuraBounds.Z
