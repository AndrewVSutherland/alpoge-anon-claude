module
public import P.GaloisReductionEstimates.FiltrationReduction.MatrixBound
import P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.ValuationBound
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import P.Framework.BinaryFormFiltrations.SaturatedFamilies.ValueEqZero
import P.Framework.SubmoduleSystems.L2Filtrations.TopComapBoundConstData
import P.Framework.SubmoduleSystems.CAT0Geometry.PowEqMatrix

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

theorem submonoidEnd.distLeSubmonoidEnd_2 {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {N : FiniteMassSubmoduleSystem.{0} K} (ξ : submonoidEnd Λ N)
    (x : OnePoint K) (Φ : N.F) {a₀ : ℝ≥0} (ha : 0 < a₀) :
    dist (ξ.ringHomBound x) Φ ^ 2 ≤ radius Φ ^ 2 + radius ξ ^ 2 - 2 * submonoidEnd.isIntegralToSubring x (a₀ • Φ) ξ / a₀ := by
  have h1 := submonoidEnd.matrixBound_3 (ξ := ξ) (s := x) (z := a₀ • Φ)
  rw [RadialMetricAction.matrixIdentity_4] at h1
  have ha' : (0 : ℝ) < a₀ := ha
  have h2 : submonoidEnd.isIntegralToSubring x (a₀ • Φ) ξ / a₀ ≤ conePairing Φ (ξ.ringHomBound x) := by
    rw [div_le_iff₀ ha']; linarith
  rw [RadialMetricAction.integrableOnEqIoi, submonoidEnd.matrixIdentityMatrixEq, RadialMetricAction.matrixIdentity (ξ.ringHomBound x) Φ, mul_div_assoc]
  linarith

namespace DepSubalgebraEndDegreeDepData
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}
  (Z : DepSubalgebraEndDegreeDepData B ι R)

theorem toFLeSubmonoidEnd {k : ℕ} (D : BinaryForms.Data M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀) (a₀ : ℝ≥0)
    {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (AlgebraicClosureZMod P)} (hgx : g.map ι = toZeroMatrix x)
    (hoff : D.subalgebraMvPolynomial (onePointMatrix (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ} (hOr : Z.ValuationLamCondition D.saturatedFiltration x q ≤ Or)
    {Φ : R.F} {e₁ : ℝ} (he : dist (Z.resInProof ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (onePointMatrix (toF g)))) (a₀ • Φ) ≤ e₁)
    {t : ℝ≥0} (ht : t ≤ a₀) :
    t * (radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration)) / ((k : ℝ) * a₀ ^ 2) ≤
      submonoidEnd.isIntegralToSubring x (t • Φ) (Z.zModGtSub D.saturatedFiltration k a₀) := by
  have hk1Impl : 1 ≤ k := by omega
  have hk0Impl : (k : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hValueEqZero_15 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hdetImpl : (toF g : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    rw [show (toF g : Matrix (Fin 2) (Fin 2) 𝔽) = (algebraMap O 𝔽).mapMatrix g from rfl, ← RingHom.map_det, hg,
      map_one]
    exact one_ne_zero
  have hct := geOfTendstoEventuallyGtAtTopLe D hk hdetImpl hoff (k : ℝ≥0) (by push_cast; linarith) hk0Impl D.saturatedFiltration
  rw [SaturatedFiltration.powIdentity_8 (c := D.saturatedFiltration) hoff.1, NNReal.coe_natCast] at hct
  have hI := D.onePointInfty hoff.1
  have hCardLeR : (D.sumR : ℝ) ≤ k * R₀ := by
    have : D.sumR ≤ k * R₀ := by
      unfold BinaryForms.Data.sumR
      calc ∑ v, D.R v ≤ ∑ _v : Fin k, R₀ := Finset.sum_le_sum fun v _ => hR v
        _ = k * R₀ := by simp
    exact_mod_cast this
  have hinv : ((k : ℝ≥0)⁻¹ : ℝ≥0) ≠ 0 := inv_ne_zero hk0Impl
  have hlo : ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (onePointMatrix (toF g))).step (-((R₀ + 1 : ℕ) : ℝ)) = ⊤ := by
    rw [L2Filtration.stepBoundInProof hinv]
    apply top_unique
    rw [← hI.2.1]
    apply (D.saturatedFiltration.fiber (onePointMatrix (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    nlinarith
  have hhi : ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (onePointMatrix (toF g))).step ((R₀ + 1 : ℕ) : ℝ) = ⊥ := by
    rw [L2Filtration.stepBoundInProof hinv]
    apply bot_unique
    rw [← hI.2.2]
    apply (D.saturatedFiltration.fiber (onePointMatrix (toF g))).anti
    rw [NNReal.coe_inv, NNReal.coe_natCast, div_inv_eq_mul]
    push_cast
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
    nlinarith
  have hred := Z.toFLeSubmonoidEnd_5 D.saturatedFiltration hg hgx hlo hhi (q := q) (by omega)
  have hlip := submonoidEnd.subLeDist (ξ := Z.submonoidEndHaveIPrime D.saturatedFiltration) (s := x)
    (z := Z.resInProof ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (onePointMatrix (toF g)))) (z' := a₀ • Φ)
  have hn := RadialMetricAction.valueNonneg (Z.submonoidEndHaveIPrime D.saturatedFiltration)
  have h5 := mul_le_mul_of_nonneg_right he hn
  have hA : radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration) ≤
      submonoidEnd.isIntegralToSubring x (a₀ • Φ) (Z.submonoidEndHaveIPrime D.saturatedFiltration) := by linarith
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ a₀ by simp) with ha | ha
  · have ht0Impl : t = 0 := le_antisymm (by rw [ha]; exact ht) (by simp)
    subst ht0Impl
    rw [RadialMetricAction.valueEqZero_3, submonoidEnd.valueEqZero_29]
    simp
  · have ha' : (0 : ℝ) < a₀ := ha
    set s : ℝ≥0 := t / a₀ with hs
    have hs1 : s ≤ 1 := div_le_one_of_le₀ ht (by simp)
    have hExpIdentity_4 : IsCompleteCAT0.geodesicPoint (0 : R.F) (a₀ • Φ) (s : ℝ) = t • Φ := by
      rw [RadialMetricAction.ZeroSmulMetricSpaceTheory.zeroSmulOneSmulEq _ hs1, smul_smul, hs, div_mul_cancel₀ t ha.ne']
    have hDenIdentity_3 := submonoidEnd.leOfTendstoOfTendstoConstMul (ξ := Z.zModGtSub D.saturatedFiltration k a₀) (s := x) 0 (a₀ • Φ) (s : ℝ)
      ⟨s.2, by exact_mod_cast hs1⟩
    simp only at hDenIdentity_3
    rw [hExpIdentity_4, submonoidEnd.valueEqZero_29, mul_zero, zero_add, Z.submonoidEndIdentity_11] at hDenIdentity_3
    have hSMemR : (s : ℝ) = t / a₀ := by rw [hs, NNReal.coe_div]
    rw [hSMemR] at hDenIdentity_3
    have hka : (0 : ℝ) < k * a₀ := mul_pos hValueEqZero_15 ha'
    calc (t : ℝ) * (radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration)) / (k * a₀ ^ 2)
        = (t / a₀) * ((radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration)) /
            (k * a₀)) := by field_simp
      _ ≤ (t / a₀) * (submonoidEnd.isIntegralToSubring x (a₀ • Φ) (Z.submonoidEndHaveIPrime D.saturatedFiltration) / (k * a₀)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hA hka.le) (by positivity)
      _ ≤ submonoidEnd.isIntegralToSubring x (t • Φ) (Z.zModGtSub D.saturatedFiltration k a₀) := hDenIdentity_3

theorem distLeToF {k : ℕ} (D : BinaryForms.Data M k) (hk : 2 ≤ k) {R₀ : ℕ} (hR : ∀ v, D.R v ≤ R₀)
    {a₀ : ℝ≥0} (ha : 0 < a₀) {g : Matrix (Fin 2) (Fin 2) O} (hg : g.det = 1) {x : OnePoint (AlgebraicClosureZMod P)}
    (hgx : g.map ι = toZeroMatrix x) (hoff : D.subalgebraMvPolynomial (onePointMatrix (toF g))) {q : ℕ} (hq : 2 * (R₀ + 3) ≤ q) {Or : ℝ}
    (hOr : Z.ValuationLamCondition D.saturatedFiltration x q ≤ Or) {Φ : R.F} {e₁ : ℝ}
    (he : dist (Z.resInProof ((k : ℝ≥0)⁻¹ • D.saturatedFiltration.fiber (onePointMatrix (toF g)))) (a₀ • Φ) ≤ e₁) :
    dist ((Z.zModGtSub D.saturatedFiltration k a₀).ringHomBound x) Φ ^ 2 ≤ radius Φ ^ 2 + radius (Z.zModGtSub D.saturatedFiltration k a₀) ^ 2 -
      2 * ((radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration)) / ((k : ℝ) * a₀ ^ 2)) := by
  have h := Z.toFLeSubmonoidEnd D hk hR a₀ hg hgx hoff hq hOr he (le_refl a₀)
  have h2 := submonoidEnd.distLeSubmonoidEnd_2 (Z.zModGtSub D.saturatedFiltration k a₀) x Φ ha
  have ha' : (0 : ℝ) < a₀ := ha
  have h3 : (radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration)) / ((k : ℝ) * a₀ ^ 2) ≤
      submonoidEnd.isIntegralToSubring x (a₀ • Φ) (Z.zModGtSub D.saturatedFiltration k a₀) / a₀ := by
    rw [le_div_iff₀ ha']
    calc _ = (a₀ : ℝ) * (radius (D.saturatedFiltration.fiber (onePointMatrix (toF g))) ^ 2 / k - Or - e₁ * radius (Z.submonoidEndHaveIPrime D.saturatedFiltration)) /
          ((k : ℝ) * a₀ ^ 2) := by ring
      _ ≤ _ := h
  rw [mul_div_assoc] at h2
  linarith

end DepSubalgebraEndDegreeDepData

end ZeroFreeHalfPlane.Field
