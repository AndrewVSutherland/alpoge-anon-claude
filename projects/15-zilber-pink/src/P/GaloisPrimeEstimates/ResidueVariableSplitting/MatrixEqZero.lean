module
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
public import P.GaloisReductionEstimates.PrimeDigitCones.LocLocGt
public import P.GaloisPrimeEstimates.ScaleParameters.Mono
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.IntegralSubmoduleSystems.PrimeIdealComponents.SupIdem
public import P.RationalPointApproximation.BoxShearEstimates.InjectiveGtMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem yIdentity_5 {A : ArithmeticGaussianGeometry} {y : A.M.F} (h : y.firstMoment = 0) : y.shiftByNegFirstMoment = y := by
  have h1 := ZeroFreeHalfPlane.distIdentity_34 y
  rw [h, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem valueEqZero_44 {K : Type} [Field K] (W : GaussianGeometry K) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    (entropyFiltration W Z).firstMoment = 0 :=
  (W.normIdentity (setoidKer h)).1

theorem valueEqZero_96 {A : ArithmeticGaussianGeometry} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, MixedSampleSpace → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (normLeBoundedContinuousFunction A.toGaussianGeometry Z t).firstMoment = 0 := by
  unfold normLeBoundedContinuousFunction
  rw [ZeroFreeHalfPlane.spanEqZero_2]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [L2Filtration.mulIdentity_2, valueEqZero_44 A.toGaussianGeometry (hL j), mul_zero]

theorem logIdentity_4 {Γ : Type} [Fintype Γ] {Z : MixedSampleSpace → Γ} (h : IsUniformLocal Z) : H Z = Real.log (Fintype.card Γ) := by
  unfold H
  rw [finsum_eq_sum_of_fintype]
  simp only [h.2]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | hpos
  · simp [h0]
  · have hc : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast hpos
    simp only [Real.negMulLog, one_div, Real.log_inv]
    field_simp

theorem matrixEqZero_55 {K : Type} [Field K] (W : GaussianGeometry K) {σ : Type} [Fintype σ] {Γ : σ → Type}
    {Z : ∀ α, MixedSampleSpace → Γ α} (hZImpl : MutuallyIndependent Z) {β α : σ} (hNeInProof : β ≠ α) {Δ : Type} (f : Γ β → Δ) :
    conePairing (entropyFiltration W (f ∘ Z β)) (entropyFiltration W (Z α)) = 0 := by
  obtain ⟨g, I, hd, hDepPos_3⟩ := hZImpl.pairwiseGtDisjoint
  have hL : Loc (f ∘ Z β) := (hZImpl.1 β).comp f
  rw [← matrixIdentity_11 g, locIdentity g hL, locIdentity g (hZImpl.1 α)]
  have h1 : DependsOn (moveVar g (f ∘ Z β)) (I β : Set MixedAlphabetIndex) := fun _ _ hxy => congrArg f (hDepPos_3 β hxy)
  exact (entropyFiltration_pair_and_orthogonal_of_indep (indepInProof h1 (hDepPos_3 α) (hd hNeInProof))).2

end ZeroFreeHalfPlane
