module
public import P.RationalPointApproximation.TruncationBounds.ToFLeStepRes
public import P.RationalPointApproximation.TruncationBounds.ResIdentity
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Data
import P.IntegralSubmoduleSystems.IntegralModelReduction.MulBound
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem valueNeZero_265 {K : Type} [Field K] {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) :
    onePointMatrix g ≠ 0 := by
  intro h0
  simp only [onePointMatrix, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h0
  exact hg (by rw [Matrix.det_fin_two, h0.1, h0.2]; ring)

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem distLeMul_25 {k : ℕ} (D : BinaryForms.Data M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x)
    (hoff : D.subalgebraMvPolynomial (onePointMatrix (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) :
    dist (Z.resInProof ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (onePointMatrix (toF g)))) ((k : ℝ≥0)⁻¹ • Z.resInProof_2 D.saturatedFiltration (onePointMatrix (toZeroMatrix x))) ^ 2 ≤
      2 * Z.ValuationLamCondition D.saturatedFiltration x q / k := by
  have : Infinite 𝔽 := Infinite.of_injective (Nat.cast : ℕ → 𝔽) Nat.cast_injective
  have hHcoordEachIdentity : (toF (𝔽 := 𝔽) g).det ≠ 0 := by
    have h := (algebraMap O 𝔽).map_det g
    rw [hg, map_one] at h
    rw [show toF (𝔽 := 𝔽) g = (algebraMap O 𝔽).mapMatrix g from rfl, ← h]
    exact one_ne_zero
  have hd : (toZeroMatrix x).det ≠ 0 := by rw [matrixEqOne_2]; exact one_ne_zero
  have hp0 : onePointMatrix (toF (𝔽 := 𝔽) g) ≠ 0 := valueNeZero_265 hHcoordEachIdentity
  have hq0Impl : onePointMatrix (toZeroMatrix x) ≠ 0 := valueNeZero_265 hd
  set H := D.saturatedFiltration.fiber (onePointMatrix (toF (𝔽 := 𝔽) g)) with hH
  set F := Z.resInProof_2 D.saturatedFiltration (onePointMatrix (toZeroMatrix x)) with hF
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk0Impl : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hInvNeZeroDistinct : (k : ℝ≥0)⁻¹ ≠ 0 := inv_ne_zero hk0Impl
  have h1 := geOfTendstoEventuallyGtAtTopLe D hk hHcoordEachIdentity hoff (k : ℝ≥0) (by push_cast; linarith) hk0Impl D.saturatedFiltration
  have hlab := D.onePointInfty hp0
  have hCardLeR : (D.sumR : ℝ) ≤ k * R₀ := by exact_mod_cast mulBoundInProof_11 D hR
  have hk2Impl : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : ∀ a : ℝ, ((k : ℝ≥0)⁻¹ • H).step a = H.step (a * k) := by
    intro a
    rw [L2Filtration.stepBoundInProof hInvNeZeroDistinct]
    congr 1
    simp [div_eq_mul_inv]
  have hlo : ((k : ℝ≥0)⁻¹ • H).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [hs]
    refine top_le_iff.1 ?_
    rw [← hlab.2.1]
    apply H.anti
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • H).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [hs]
    refine le_bot_iff.1 ?_
    rw [← hlab.2.2]
    apply H.anti
    push_cast
    nlinarith
  have h2 := Z.toFLeStepRes D.saturatedFiltration hg hgx hlo hhi (q := q) (by omega)
  have h3 := SaturatedFiltration.matrixBound_3 hd (Z.stepRes D.saturatedFiltration) (Z.resInProof ((k : ℝ≥0)⁻¹ • H))
  have hSubIdentity_3 : (Z.stepRes D.saturatedFiltration).fiber (onePointMatrix (toZeroMatrix x)) = F := rfl
  rw [hSubIdentity_3] at h3
  have hPowIdentityIdentity_2 : D.saturatedFiltration.limUnderCofinite D.saturatedFiltration = radius H ^ 2 := SaturatedFiltration.powIdentity_8 D.saturatedFiltration hp0
  have hAddBound_16 : radius F ^ 2 = radius H ^ 2 := by
    rw [L2Filtration.powEqIntegral, L2Filtration.powEqIntegral, hF, Z.resIdentity_16 D.saturatedFiltration hq0Impl hp0]
  have hny : radius (Z.resInProof ((k : ℝ≥0)⁻¹ • H)) = radius ((k : ℝ≥0)⁻¹ • H) := (Z.resIdentity_2 _).2
  rw [RadialMetricAction.integrableOnEqIoi, hny, valuationIdentity_3, valuationIdentity_3, matrixIdentity_2]
  rw [hPowIdentityIdentity_2] at h1
  set y := Z.resInProof ((k : ℝ≥0)⁻¹ • H)
  have realInProof_40 : (((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (k : ℝ)⁻¹ := by push_cast; rfl
  rw [realInProof_40]
  have hToF : (((k : ℝ≥0) : ℝ≥0) : ℝ) = (k : ℝ) := by push_cast; rfl
  rw [hToF] at h1
  have hip : radius H ^ 2 / k - Z.ValuationLamCondition D.saturatedFiltration x q ≤ conePairing y F := by linarith
  have hkkImpl : (k : ℝ)⁻¹ * k = 1 := inv_mul_cancel₀ hkInProof.ne'
  have key : ((k : ℝ)⁻¹ * radius H) ^ 2 + ((k : ℝ)⁻¹ * radius F) ^ 2 - 2 * ((k : ℝ)⁻¹ * conePairing y F) =
      (k : ℝ)⁻¹ * (2 * (radius H ^ 2 / k - conePairing y F)) := by
    rw [mul_pow, mul_pow, hAddBound_16]; field_simp; ring
  rw [key]
  have hki : 0 < (k : ℝ)⁻¹ := inv_pos.2 hkInProof
  calc (k : ℝ)⁻¹ * (2 * (radius H ^ 2 / k - conePairing y F)) ≤ (k : ℝ)⁻¹ * (2 * Z.ValuationLamCondition D.saturatedFiltration x q) := by
        apply mul_le_mul_of_nonneg_left _ hki.le; linarith
    _ = 2 * Z.ValuationLamCondition D.saturatedFiltration x q / k := by field_simp

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
