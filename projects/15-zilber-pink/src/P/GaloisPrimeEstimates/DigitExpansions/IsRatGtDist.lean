module
public import P.RationalPointApproximation.RationalPointSteps.LatStep
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist2
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace OnePointZModCondition

theorem powBoundInProof_25 {S C : ℝ} (hS : 100 ≤ S) {k m : ℕ} (injRingHom : k ≤ m) (hC : C ≤ 100 ^ (m - k)) :
    C * S ^ k ≤ S ^ m := by
  have hS0 : 0 ≤ S := by linarith
  calc C * S ^ k ≤ 100 ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right hC (pow_nonneg hS0 k)
    _ ≤ S ^ (m - k) * S ^ k := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hS _) (pow_nonneg hS0 k)
    _ = S ^ m := by rw [← pow_add, Nat.sub_add_cancel injRingHom]

end OnePointZModCondition

open OnePointZModCondition

theorem PairMemDomUpperData.isRatGtDist_3 (w : PairMemDomUpperData) {ω : TotalDegreeRegularCondition} {S G : ℝ} (hreg : UltrafilterFilterAtTopUniformOnData ω S G) {k : ℕ} (hk : (k : ℝ) ≤ G)
    {σ : ℝ} (hσ : 1 ≤ σ) (ballInProof_13 : σ ≤ S) (π π' : Fin k → PartitionPath MixedAlphabetIndex) (hπ : ∀ v, (π v).IsFinitelySupportedFiltration ∧ (π' v).IsFinitelySupportedFiltration)
    (hn : ∀ v, radius (w.A.F (π v)) ≤ σ ∧ radius (w.A.F (π' v)) ≤ σ) {u : w.A.M.F} {R B : ℝ} (hu : IsRat w.d u R B)
    (hR : R ≤ S ^ 3) (hB : B ≤ G) :
    ∃ y : Fin k → w.A.M.F,
      (∀ v, IsRat w.d (y v) (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4))
          (B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + Real.log (σ * G ^ 2)) + 4) + 1) * Real.log G) ∧
        StepCondition_3 (40 * σ * (1 + Real.log (σ * G ^ 2)) + 3) (y v) u) ∧
      ω.EvalGtNcardCondition (2 * k * G⁻¹ ^ 2) fun P => ∀ v,
        dist (w.A.reduceFiltration P (y v)) ((w.A.reduceFiltration P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) ≤ 4 * G⁻¹ ^ 2 := by
  obtain ⟨hS, hSLeSubmoduleCompletion, hLogLeS_2, hΛ⟩ := hreg
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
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
  have hPowIdentity_293 : 0 ≤ S ^ 6 := by positivity
  have hScEqLeTrans : 100 ≤ G ^ 2 := by nlinarith [hbig, hG2Impl]
  have hPowEqBy_36 : (G ^ 2) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hG1Impl (by norm_num)).trans hΛ
  set L : ℝ := Real.log (σ * G ^ 2) with hL
  have hLeq : Real.log (σ / δ) = L := by rw [hAddIdentity_8, inv_pow, div_inv_eq_mul]
  have hPowBound_95 : 1 ≤ σ * G ^ 2 := one_le_mul_of_one_le_of_one_le hσ (one_le_pow₀ hG1Impl)
  have hL0Impl : 0 ≤ L := Real.log_nonneg hPowBound_95
  have hBallMembership : L ≤ 3 * S := by
    rw [hL, Real.log_mul algebraMapInProof_146.ne' (by positivity), Real.log_pow]
    have : Real.log σ ≤ Real.log S := Real.log_le_log algebraMapInProof_146 ballInProof_13
    push_cast
    linarith
  set r : ℝ := 20 * σ * (1 + L) with hr
  have hr0 : 0 ≤ r := by positivity
  have hrS : r ≤ 80 * S ^ 2 := by
    have hm : σ * (1 + L) ≤ S * (1 + 3 * S) := mul_le_mul ballInProof_13 (by linarith) (by linarith) hS0.le
    have he : r = 20 * (σ * (1 + L)) := by rw [hr]; ring
    have heImpl : S * (1 + 3 * S) = S + 3 * S ^ 2 := by ring
    linarith
  have hLogIdentity_3 : Real.log (G ^ 2) = 2 * Real.log G := by rw [Real.log_pow]; push_cast; ring
  choose p hp using fun v => isRatLePrimes_2 w.bGt (hπ v).1 hσ hValueNonneg hδ1 (hn v).1
  choose p' hp' using fun v => isRatLePrimes_2 w.bGt (hπ v).2 hσ hValueNonneg hδ1 (hn v).2
  simp only [hLeq] at hp hp'
  have isOfFinAddOrderInProof_5 : R ≤ G ^ 2 := by linarith
  have hHsize : r ≤ G ^ 2 := by linarith
  have hbasisApply : B ≤ G ^ 2 := hB.trans hG2Impl
  have hAddIdentity_159 : 2000 * (σ + 1) ≤ G := by linarith
  have hReindexEqIsLocalRing : 2000 * (σ + 1) ≤ G ^ 2 := by linarith
  choose w₁ hw₁ using fun v =>
    isRatLeDist_3 w.bGt ω hScEqLeTrans hPowEqInvMulCancel hδ1 isOfFinAddOrderInProof_5 hHsize hbasisApply hReindexEqIsLocalRing hPowEqBy_36 hu (hp v).1
  have hR₁ : R + r + δ ≤ G ^ 2 := by linarith
  have hB₁ : B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * Real.log (G ^ 2) ≤ G ^ 2 := by
    rw [hLogIdentity_3]
    have h1 : 10 ^ 4 * (R + r + 1) * (2 * Real.log G) ≤ 10 ^ 4 * (82 * S ^ 6) * (2 * S) := by
      apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    have h2 : 10 ^ 4 * (82 * S ^ 6) * (2 * S) ≤ 2 * 10 ^ 6 * S ^ 7 := by
      have : 10 ^ 4 * (82 * S ^ 6) * (2 * S) = 1640000 * S ^ 7 := by ring
      have : 0 ≤ S ^ 7 := by positivity
      linarith
    have h3 : 2 * 10 ^ 6 * S ^ 7 ≤ G := (powBoundInProof_25 (C := 2 * 10 ^ 6) hS (k := 7) (m := 50) (by norm_num)
      (by norm_num)).trans hSLeSubmoduleCompletion
    have hG3 : 3 * G ≤ G ^ 2 := by nlinarith
    linarith
  choose w₂ hw₂ using fun v =>
    isRatLeDist_3 w.bGt ω hScEqLeTrans hPowEqInvMulCancel hδ1 hR₁ hHsize hB₁ hReindexEqIsLocalRing hPowEqBy_36 (hw₁ v).1 (hp' v).1
  refine ⟨w₂, fun v => ⟨(hw₂ v).1.mono ?_ ?_, ((hw₂ v).2.2.1.trans (hw₁ v).2.2.1).mono ?_⟩, ?_⟩
  · linarith
  · rw [hLogIdentity_3]
    have e : B + 4000 * (σ + 1) + 4 * 10 ^ 4 * (R + (40 * σ * (1 + L) + 4) + 1) * Real.log G -
        (B + 2000 * (σ + 1) + 10 ^ 4 * (R + r + 1) * (2 * Real.log G) + 2000 * (σ + 1) +
          10 ^ 4 * (R + r + δ + r + 1) * (2 * Real.log G)) = 2 * 10 ^ 4 * (Real.log G * (r + 8 - δ)) := by
      rw [hr]; ring
    have := mul_nonneg hLogNonneg (show 0 ≤ r + 8 - δ by linarith)
    linarith
  · linarith
  · have hvImpl : ∀ v, ω.EvalGtNcardCondition (δ + δ) fun P =>
        (dist (w.A.reduceFiltration P (w₂ v)) (w.A.reduceFiltration P (w₁ v) ⊞₂ w.A.reduceFiltration P (p' v)) ≤ δ ∧
          dist (w₁ v) (p' v) ≤ dist (w.A.reduceFiltration P (w₁ v)) (w.A.reduceFiltration P (p' v)) + δ) ∧
        (dist (w.A.reduceFiltration P (w₁ v)) (w.A.reduceFiltration P u ⊞₂ w.A.reduceFiltration P (p v)) ≤ δ ∧
          dist u (p v) ≤ dist (w.A.reduceFiltration P u) (w.A.reduceFiltration P (p v)) + δ) :=
      fun v => TotalDegreeRegularCondition.EvalGtNcardCondition.depGt ω (hw₂ v).2.2.2 (hw₁ v).2.2.2
    have hallImpl := TotalDegreeRegularCondition.inductionOnEmptyMem ω Finset.univ (fun _ => δ + δ) _ fun v _ => hvImpl v
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono ω hallImpl ?_ fun P _ hQ v => ?_
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact le_of_eq (by rw [hAddIdentity_8]; ring)
    · obtain ⟨⟨h₂, -⟩, ⟨h₁, -⟩⟩ := hQ v (Finset.mem_univ v)
      have hpP := (hp v).2.2 P
      have hHpIdentity := (hp' v).2.2 P
      have hmid : dist (w.A.reduceFiltration P u ⊞₂ w.A.reduceFiltration P (p v)) (w.A.reduceFiltration P u ⊞₂ (w.A.res P).F (π v)) ≤ δ := by
        have := RadialMetricAction.distBound (w.A.reduceFiltration P u) (w.A.reduceFiltration P (p v)) (w.A.reduceFiltration P u) ((w.A.res P).F (π v))
        rw [dist_self, zero_add] at this
        exact this.trans hpP
      calc dist (w.A.reduceFiltration P (w₂ v)) ((w.A.reduceFiltration P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v))
          ≤ dist (w.A.reduceFiltration P (w₂ v)) (w.A.reduceFiltration P (w₁ v) ⊞₂ w.A.reduceFiltration P (p' v)) +
              dist (w.A.reduceFiltration P (w₁ v) ⊞₂ w.A.reduceFiltration P (p' v))
                ((w.A.reduceFiltration P u ⊞₂ (w.A.res P).F (π v)) ⊞₂ (w.A.res P).F (π' v)) := dist_triangle _ _ _
        _ ≤ δ + (dist (w.A.reduceFiltration P (w₁ v)) (w.A.reduceFiltration P u ⊞₂ (w.A.res P).F (π v)) +
              dist (w.A.reduceFiltration P (p' v)) ((w.A.res P).F (π' v))) := add_le_add h₂ (RadialMetricAction.distBound _ _ _ _)
        _ ≤ δ + ((δ + δ) + δ) := by
            gcongr
            exact (dist_triangle _ _ _).trans (add_le_add h₁ hmid)
        _ = 4 * G⁻¹ ^ 2 := by rw [hAddIdentity_8]; ring

end ZeroFreeHalfPlane
