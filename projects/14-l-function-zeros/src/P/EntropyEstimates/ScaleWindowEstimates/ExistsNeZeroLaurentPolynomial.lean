module

public import P.EntropyEstimates.ScaleWindowEstimates.RpowOneZMod
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.EntropyEstimates.ScaleWindowEstimates.ZModLeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.PolynomialNeNum2
public import P.EntropyEstimates.ScaleWindowEstimates.SqrtLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.InvAntiPowLeOfLeOneTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem existsNeZeroLaurentPolynomial (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ k : ℕ, c ≤ k →
      ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      UltrafilterTendstoTendstoCharZero c sc g q₀ l L m a q →
      ∀ (hG : 8 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹),
      UltrafilterTendstoTendstoCharZero k (laurentPolynomial_2 sc k hG he) g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 →
      ∀ (Q₀ : ℕ) [NeZero Q₀], (q : ℝ) * (laurentPolynomial_2 sc k hG he).T ^ 10 ≤ Q₀ →
        Real.log Q₀ ≤ (laurentPolynomial_2 sc k hG he).T / 2 →
      ∀ (J : w.AtTopMeasureCondition sc Q a) (J₀ : w.AtTopMeasureCondition (laurentPolynomial_2 sc k hG he) Q₀ a) (B : MixedSampleSpace → ZMod Q) (B₀ : MixedSampleSpace → ZMod Q₀)
        (X : MixedSampleSpace → ZMod q), IsUniformLocal (pairVariables B X) → IsUniformLocal (pairVariables B₀ X) →
        dist (projFixedByStabilizer X (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B))
          (projFixedByStabilizer X (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X)) ⊞₂ entropyFiltration w.A.toGaussianGeometry B₀)) ≤ 3 / (4 * sc.T) := by
  obtain ⟨cF, hF⟩ := ArtinLSeries.MatrixDimDimData.existsPrimeExp hS 6
  obtain ⟨mvPolynomialBound, hC⟩ := THxposTheory.polynomialNeNum hS
  refine ⟨cF + mvPolynomialBound, fun k hk w sc g q₀ l L m a q _ hsetImpl hG he hMonoInProof Q _ hQ hLogLePow_12 Q₀ _ inrInProof_38 hLogEqBy_21 J J₀ B B₀ X
    hBX hPowBound_119 => ?_⟩
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hcoordEach_2 : (laurentPolynomial_2 sc k hG he).T = 4 * sc.T := rfl
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hQPos : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hPosOfNeZeroIdentity_5 : (0 : ℝ) < Q₀ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₀)
  have hip : conePairing (J.Y (mvPolynomialPolynomial_2 B (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, hCoeffMemSubring, hq₀, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hL, hm, hst, hle, hon, hIcoInclusion, hq, -⟩ :=
      hsetImpl.mono (show cF ≤ cF + mvPolynomialBound by omega)
    exact hF w sc g hR hCoeffMemSubring q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q hq Q hQ hLogLePow_12 J B X hBX
  have hMatrixEqBy_55 : conePairing (J₀.Y (mvPolynomialPolynomial_2 B₀ (lieLeNorm X))) (entropyFiltration w.A.toGaussianGeometry B₀) ≤ (sc.T ^ 6)⁻¹ := by
    obtain ⟨hR, hCoeffMemSubring, hq₀, hMulLeMulOfNonnegLeftIdentity_3, hAlgebraMapEqLL, hL, hm, hst, hle, hon, hIcoInclusion, hq, -⟩ :=
      hMonoInProof.mono (show cF ≤ k by omega)
    refine (hF w _ g hR hCoeffMemSubring q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q hq Q₀ inrInProof_38 hLogEqBy_21 J₀ B₀ X
      hPowBound_119).trans ?_
    rw [hcoordEach_2]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hT0Impl.le (by linarith) 6)
  obtain ⟨S, Q₂, hHJ_4, hST, hSe, hSumMemUse, hLeTransIdentity_31, hSumPiEquivProdPi_4, hToBlocksIdentity_3, ⟨J₂⟩, ⟨J', hJ'⟩, ⟨J₀', hMatrixDistinct_3⟩⟩ :=
    hC k (by omega) w sc g q₀ l L m a q (hsetImpl.mono (by omega)) hG he hMonoInProof Q hLogLePow_12 Q₀ hLogEqBy_21 J J₀
  haveI := hHJ_4
  obtain ⟨D, hD, hDi⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (ZMod Q₂) hBX.1
  obtain ⟨D₀, hFactorialIdentity, hZMod_31⟩ := ArithmeticProofFramework.ResidueGeometry.isRatLeSqrt (ZMod Q₂) hPowBound_119.1
  have hExpBound_10 : sc.T ≤ sc.T ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
  have hQ' : (q : ℝ) * sc.T ^ 10 ≤ Q₀ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hT0Impl.le (by rw [hcoordEach_2]; linarith) 10) hq0Impl) inrInProof_38
  have hqQ : 4 * (q : ℝ) ≤ Q := by nlinarith
  have hLogLeIffLeExp : 4 * (q : ℝ) ≤ Q₀ := by nlinarith
  have hr : (q : ℝ) / Q ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hQPos, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ
  have hr₀ : (q : ℝ) / Q₀ ≤ (sc.T ^ 10)⁻¹ := by
    rw [div_le_iff₀ hPosOfNeZeroIdentity_5, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hQ'
  obtain ⟨hU, hCardBound_12⟩ := CoprimeOneLeftHneTheory.zModLeSqrt_2 J' J₂ hBX hD hDi hLeTransIdentity_31 hToBlocksIdentity_3 hqQ (o := (sc.T ^ 6)⁻¹)
    (by rw [hJ']; exact hip)
  obtain ⟨hU₀, hHJ_5⟩ := CoprimeOneLeftHneTheory.zModLeSqrt_2 J₀' J₂ hPowBound_119 hFactorialIdentity hZMod_31 hSumPiEquivProdPi_4 hToBlocksIdentity_3 hLogLeIffLeExp (o := (sc.T ^ 6)⁻¹)
    (by rw [hMatrixDistinct_3]; exact hMatrixEqBy_55)
  rw [hJ', hST] at hCardBound_12
  rw [hMatrixDistinct_3, hST] at hHJ_5
  have hn := BinEntropyEqNegMulLogAddNegMulLogTheory_2.sqrtLeMul_2 hT S.valuePos.le hSe S.valuePos_2.le hSumMemUse (div_nonneg hq0Impl hQPos.le) hr le_rfl
    (Real.log_natCast_nonneg Q) (by linarith)
  have hn₀ := BinEntropyEqNegMulLogAddNegMulLogTheory_2.sqrtLeMul_2 hT S.valuePos.le hSe S.valuePos_2.le hSumMemUse (div_nonneg hq0Impl hPosOfNeZeroIdentity_5.le) hr₀ le_rfl
    (Real.log_natCast_nonneg Q₀) (by rw [hcoordEach_2] at hLogEqBy_21; linarith)
  have e1 := FamImpl.submoduleIdentity_88 (famZMod_3 J₂ q) _ X hU
  have e2 := FamImpl.submoduleIdentity_88 (famZMod_3 J₂ q) _ X hU₀
  rw [famZModIdentity] at e1 e2
  have h1 := hCardBound_12.trans hn
  have h2 := hHJ_5.trans hn₀
  rw [← e1] at h1
  rw [← e2] at h2
  have h3 := (dist_triangle_right _ _ _).trans (add_le_add h1 h2)
  have h4 : 3 / (8 * sc.T) + 3 / (8 * sc.T) = 3 / (4 * sc.T) := by
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  linarith

end ArtinLSeries.InvAntiPowLeOfLeOneTheory
