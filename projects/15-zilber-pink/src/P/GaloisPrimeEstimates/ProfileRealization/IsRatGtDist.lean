module
public import P.RationalPointApproximation.RationalPointSteps.DistBound
public import P.GaloisPrimeEstimates.ProfileRealization.SrcCompatAevalIffTgtData
import P.RationalPointApproximation.RationalPointSteps.IsRatLeDist
import P.GaloisPrimeEstimates.ProfileRealization.IsRatLePrimes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace HundredDivInvEqMulTheory

theorem powBoundInProof_25 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (injRingHom : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel injRingHom]

end HundredDivInvEqMulTheory

open HundredDivInvEqMulTheory

theorem PairMemDomUpperData.isRatGtDist_3 (w : PairMemDomUpperData L) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : w.UltrafilterFilterAtTopUniformOnData ω S G) {k : ℕ}
    (hk : (k : ℝ) ≤ G) {σ : ℝ} (hσ : 1 ≤ σ) (ballInProof_13 : σ ≤ S) (π π' : Fin k → PartitionPath MixedAlphabetIndex)
    (hπ : ∀ v, (π v).IsFinitelySupportedFiltration ∧ (π' v).IsFinitelySupportedFiltration) (hn : ∀ v, radius (w.W.F (π v)) ≤ σ ∧ radius (w.W.F (π' v)) ≤ σ)
    {u : w.W.M.F} {R B : ℝ} (hu : w.IsRat u R B) (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.W.M.F,
      (∀ v, w.IsRat (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 2 * w.algebraMapInProof * (σ + 1) + 40 * w.algebraMapInProof * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) *
            Real.log G) ∧
        StepCondition_3 (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.EvalGtNcardCondition (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.polynomialIdentity P (y v)) ((w.polynomialIdentity P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩, hω, hC1Nonneg⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  have hcSImpl : w.algebraMapInProof ≤ S := by
    rcases le_or_gt w.algebraMapInProof 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans hC1Nonneg
  have hc0 : 0 ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hG1Impl : (1 : ℝ) ≤ G := le_trans (one_le_pow₀ hS1) hSLeSubmoduleCompletion
  have hG0Impl : (0 : ℝ) < G := by linarith
  have hG2Impl : G ≤ G ^ 2 := le_self_pow₀ hG1Impl (by norm_num)
  have hLogNonneg : 0 ≤ Real.log G := Real.log_nonneg hG1Impl
  have hLogBound_40 : Real.log S ≤ S := (Real.log_le_sub_one_of_pos hS0).trans (by linarith)
  have algebraMapInProof_146 : (0 : ℝ) < σ := by linarith
  have hbig : 10 ^ 7 * S ^ 6 ≤ G := (powBoundInProof_25 (C := 10 ^ 7) hS (k := 6) (m := 50) (by norm_num)
    (by norm_num)).trans hSLeSubmoduleCompletion
  have hS2 : (1 : ℝ) ≤ S ^ 2 := one_le_pow₀ hS1
  have frameInProof_2 : S ^ 2 ≤ S ^ 3 := pow_le_pow_right₀ hS1 (by norm_num)
  have mvPolynomialInProof_11 : S ^ 3 ≤ S ^ 4 := pow_le_pow_right₀ hS1 (by norm_num)
  have frameInProof_12 : S ^ 4 ≤ S ^ 6 := pow_le_pow_right₀ hS1 (by norm_num)
  have extInProof_4 : S ≤ S ^ 2 := le_self_pow₀ hS1 (by norm_num)
  set δ : ℝ := G⁻¹ ^ 2 with hAddIdentity_8
  have hValueNonneg : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (inv_nonneg.2 hG0Impl.le) (inv_le_one_of_one_le₀ hG1Impl)
  have hPowEqInvMulCancel : 1 / G ^ 2 ≤ δ := by rw [hAddIdentity_8, inv_pow, one_div]
  have hScEqLeTrans : 100 ≤ G ^ 2 := by nlinarith [hbig, hG2Impl]
  have hPowEqBy_36 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hΛ
  set Ls : ℝ := Real.log (σ * G ^ 2) with hBaseChangeIdentity_2
  have hLeq : Real.log (σ / δ) = Ls := by rw [hAddIdentity_8, inv_pow, div_inv_eq_mul]
  have hPowBound_95 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hG1Impl)
  have hL0Impl : 0 ≤ Ls := Real.log_nonneg hPowBound_95
  have hBallMembership : Ls ≤ 3 * S := by
    rw [hBaseChangeIdentity_2, Real.log_mul algebraMapInProof_146.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log algebraMapInProof_146 ballInProof_13
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + Ls) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + Ls) ≤ S * (1 + 3 * S) := mul_le_mul ballInProof_13 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + Ls)) := by rw [hr]; ring
    have heImpl : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have hLogIdentity_3 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => isRatLePrimes_2 w (hπ v).1 hσ hValueNonneg hδ1 (hn v).1
  choose p' hp' using fun v => isRatLePrimes_2 w (hπ v).2 hσ hValueNonneg hδ1 (hn v).2
  simp only [hLeq] at hp hp'
  have isOfFinAddOrderInProof_5 : R ≤ G ^ 2 := by linarith
  have hHsize : r ≤ G ^ 2 := by linarith
  have hbasisApply : B ≤ G ^ 2 := hB.trans hG2Impl
  have hCardIdentity_9 : w.algebraMapInProof * (σ + 1) ≤ G := by
    have h1 : w.algebraMapInProof * (σ + 1) ≤ S * (σ + 1) := mul_le_mul_of_nonneg_right hcSImpl (by linarith)
    have h2 : S * (σ + 1) ≤ 2 * S ^ 2 := by nlinarith
    linarith
  have hReindexEqIsLocalRing : w.algebraMapInProof * (σ + 1) ≤ G ^ 2 := hCardIdentity_9.trans hG2Impl
  have hAlgebraMapIdentity_106 : w.algebraMapInProof ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    isRatLeDist_3 w ω hω hScEqLeTrans hAlgebraMapIdentity_106 hPowEqInvMulCancel hδ1 isOfFinAddOrderInProof_5 hHsize hbasisApply hReindexEqIsLocalRing hPowEqBy_36 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + w.algebraMapInProof * (σ + 1) + 10 * w.algebraMapInProof * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [hLogIdentity_3]
    have hclImpl : 0 ≤ w.algebraMapInProof * Real.log G := mul_nonneg hc0 hLogNonneg
    have h0 : w.algebraMapInProof * Real.log G ≤ S * S := mul_le_mul hcSImpl hLogLeS_2 hLogNonneg hS0.le
    have h1 : w.algebraMapInProof * Real.log G * (R + r + 1) ≤ w.algebraMapInProof * Real.log G * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_left (by linarith) hclImpl
    have h1Impl : w.algebraMapInProof * Real.log G * (82 * S ^ 6) ≤ S * S * (82 * S ^ 6) :=
      mul_le_mul_of_nonneg_right h0 (by positivity)
    have h2 : 20 * (S * S * (82 * S ^ 6)) ≤ G := by
      have e : 20 * (S * S * (82 * S ^ 6)) = 1640 * S ^ 8 := by ring
      rw [e]
      exact (powBoundInProof_25 (C := 1640) hS (k := 8) (m := 50) (by norm_num) (by norm_num)).trans hSLeSubmoduleCompletion
    have e : 10 * w.algebraMapInProof * (R + r + 1) * (2 * Real.log G) = 20 * (w.algebraMapInProof * Real.log G * (R + r + 1)) := by ring
    have hG3 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    isRatLeDist_3 w ω hω hScEqLeTrans hAlgebraMapIdentity_106 hPowEqInvMulCancel hδ1 hR₁ hHsize hB₁ hReindexEqIsLocalRing hPowEqBy_36 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [hLogIdentity_3]
    have e : B + 2 * w.algebraMapInProof * (σ + 1) + 40 * w.algebraMapInProof * (R + (40 * σ * (1 + Ls) + 4) + 1) * Real.log G -
        (B + w.algebraMapInProof * (σ + 1) + 10 * w.algebraMapInProof * (R + r + 1) * (2 * Real.log G) + w.algebraMapInProof * (σ + 1) +
          10 * w.algebraMapInProof * (R + r + δ + r + 1) * (2 * Real.log G)) =
          20 * (w.algebraMapInProof * Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg (mul_nonneg hc0 hLogNonneg) (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have hvImpl : ∀ v, ω.EvalGtNcardCondition (δ + δ) fun P =>
        (dist (w.polynomialIdentity P (w₂ v)) (w.polynomialIdentity P (w₁ v) ⊞₂ w.polynomialIdentity P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.polynomialIdentity P (w₁ v)) (w.polynomialIdentity P (p' v)) + δ) ∧
        (dist (w.polynomialIdentity P (w₁ v)) (w.polynomialIdentity P u ⊞₂ w.polynomialIdentity P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.polynomialIdentity P u) (w.polynomialIdentity P (p v)) + δ) :=
      fun v => TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem ω Finset.univ (fun _ => δ + δ) _ fun v _ => hvImpl v
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hallImpl ?_ fun P errInProof_14 hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [hAddIdentity_8]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hPrimesEqMemCoe : P ∈ w.submoduleAddSubmonoid := hω (Finset.mem_coe.2 errInProof_14)
      have hpP := (hp v).2.2 P hPrimesEqMemCoe
      have hHpIdentity := (hp' v).2.2 P hPrimesEqMemCoe
      have hmid : dist (w.polynomialIdentity P u ⊞₂ w.polynomialIdentity P (p v)) (w.polynomialIdentity P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := RadialMetricAction.distBound (w.polynomialIdentity P u) (w.polynomialIdentity P (p v)) (w.polynomialIdentity P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.polynomialIdentity P (w₂ v)) ((w.polynomialIdentity P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.polynomialIdentity P (w₂ v)) (w.polynomialIdentity P (w₁ v) ⊞₂ w.polynomialIdentity P (p' v)) +
              dist (w.polynomialIdentity P (w₁ v) ⊞₂ w.polynomialIdentity P (p' v))
                ((w.polynomialIdentity P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.polynomialIdentity P (w₁ v)) (w.polynomialIdentity P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.polynomialIdentity P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (RadialMetricAction.distBound _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [hAddIdentity_8]; ring

end ZeroFreeHalfPlane.Field.QuantitativeImpl
