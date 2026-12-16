module

public import P.GaloisPrimeEstimates.ScaleParameters.TowerConstants
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
public import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.ResDistSmul
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono
public import P.ResidueGeometry.UnipotentAveraging.DistBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxTileEstimates.LeSqrtOfSqLeOneDivLeOneDivOfLeTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

set_option maxHeartbeats 800000 in
theorem spanGePow (w : ZeroFreeHalfPlane.PairMemDomUpperData) {ι : Type} [Fintype ι] (x : ι → w.A.M.F) {Γ Γ' : Type}
    (B' : MixedSampleSpace → Γ) (Z : MixedSampleSpace → Γ') (hB : Loc B') (hZImpl : Loc Z) {T G P e : ℝ} (hT : 100 ≤ T) (hP : 1 ≤ P)
    (hG : P ^ 3 * T ^ 30 ≤ G) (hK : (Fintype.card ι : ℝ) ≤ T) (hH : H B' ≤ T ^ 2) (he : e ≤ (P * T ^ 2)⁻¹)
    (hx0 : ∀ i, (x i).firstMoment = 0) (hx : ∀ i, w.IsHomogeneousSubalgebraCondition (x i) G G e) :
    w.IsHomogeneousSubalgebraCondition (projFixedByStabilizer Z (boxSum Finset.univ x ⊞₂ (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry B')) (G ^ 5) (G ^ 5) P⁻¹ := by
  classical
  have hT0Impl : 0 < T := by linarith
  have coefficientNormInProof : 1 ≤ T := by linarith
  have hP0 : 0 < P := by linarith
  have coefficientNormInProof_3 : (10 : ℝ) ^ 10 ≤ T ^ 5 := by
    calc (10 : ℝ) ^ 10 = 100 ^ 5 := by norm_num
      _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
  have hV1 : 1 ≤ P * T ^ 10 := one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ coefficientNormInProof)
  have hV3 : (P * T ^ 10) ^ 3 ≤ G := by
    calc (P * T ^ 10) ^ 3 = P ^ 3 * T ^ 30 := by ring
      _ ≤ G := hG
  have hV2 : (P * T ^ 10) ^ 2 ≤ G := by
    refine le_trans ?_ hV3
    exact pow_le_pow_right₀ hV1 (by norm_num)
  have hPolynomialNodeIdentity : P * T ^ 10 ≤ G := by
    refine le_trans ?_ hV3
    calc P * T ^ 10 = (P * T ^ 10) ^ 1 := (pow_one _).symm
      _ ≤ (P * T ^ 10) ^ 3 := pow_le_pow_right₀ hV1 (by norm_num)
  have hExpBound_10 : T ^ 5 * 10 ^ 10 ≤ T ^ 10 := by
    calc T ^ 5 * 10 ^ 10 ≤ T ^ 5 * T ^ 5 := by gcongr
      _ = T ^ 10 := by ring
  have inclInProof_2 : ∀ C : ℝ, 0 ≤ C → C ≤ 10 ^ 10 → C * P * T ^ 5 ≤ G := by
    intro C hC0Impl hC
    calc C * P * T ^ 5 ≤ 10 ^ 10 * P * T ^ 5 := by gcongr
      _ = P * (T ^ 5 * 10 ^ 10) := by ring
      _ ≤ P * T ^ 10 := by gcongr
      _ ≤ G := hPolynomialNodeIdentity
  have hPowEqBy_693 : T ≤ P * T ^ 5 := by
    calc T = 1 * T ^ 1 := by ring
      _ ≤ P * T ^ 5 := mul_le_mul hP (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity) hP0.le
  have hPowIdentity_782 : P * T ≤ P * T ^ 5 :=
    mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ coefficientNormInProof (show 1 ≤ 5 by norm_num)) hP0.le
  have hIndepGt : 4000 * T ≤ G := by
    have := inclInProof_2 4000 (by norm_num) (by norm_num)
    linarith
  have hMulEqBy_176 : 4 * P * T ≤ G := by
    have := inclInProof_2 4 (by norm_num) (by norm_num)
    linarith
  have hG0Impl : 0 < G := by linarith
  have hG1Impl : 1 ≤ G := by linarith
  have hScEqLeTrans : 100 ≤ G := by linarith
  have hEBound_2 : ∀ k : ℕ, 100 * G ^ k ≤ G ^ (k + 1) := fun k => by
    rw [pow_succ]; nlinarith [pow_pos hG0Impl k]
  have liftInProof_38 : ∀ k : ℕ, G ^ k ≤ G ^ (k + 1) := fun k => by
    have := hEBound_2 k; nlinarith [pow_pos hG0Impl k]
  have hPowEqBy_746 : T * G ≤ G ^ 2 := by
    rw [pow_two]; exact mul_le_mul_of_nonneg_right (by linarith) hG0Impl.le
  have hMulEqLeMulOfOneLeLeft_22 : G ≤ T * G := le_mul_of_one_le_left hG0Impl.le coefficientNormInProof
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : ℝ, e₀ = (P * T ^ 2)⁻¹ := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (4 * P * T)⁻¹ := ⟨_, rfl⟩
  have hValueNonneg_51 : 0 < e₀ := by rw [he₀]; positivity
  have hValueNonneg : 0 < δ := by rw [hδ]; positivity
  have hOneBound_35 : e₀ ≤ 1 := by
    rw [he₀]; refine inv_le_one_of_one_le₀ ?_
    exact one_le_mul_of_one_le_of_one_le hP (one_le_pow₀ coefficientNormInProof)
  have hδ1 : δ ≤ 1 := by
    rw [hδ]; refine inv_le_one_of_one_le₀ ?_
    nlinarith
  have hInvInvIdentity : e₀⁻¹ = P * T ^ 2 := by rw [he₀, inv_inv]
  obtain ⟨K, hLogIdentity_4⟩ : ∃ K : ℕ, K = Fintype.card ι + 1 := ⟨_, rfl⟩
  have hK1 : (1 : ℝ) ≤ K := by
    rw [hLogIdentity_4]; push_cast; linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hK2 : (K : ℝ) ≤ 2 * T := by rw [hLogIdentity_4]; push_cast; linarith
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : ℝ, S₁ = K * (G + 2) := ⟨_, rfl⟩
  have hMulNonnegIdentity : 0 < S₁ := by rw [hS₁]; positivity
  have hPowBoundIdentity_12 : S₁ ≤ 4 * T * G := by
    rw [hS₁]
    calc (K : ℝ) * (G + 2) ≤ (2 * T) * (2 * G) := by gcongr <;> linarith
      _ = 4 * T * G := by ring
  have hPowEqOneLePow_9 : 1 ≤ S₁ := by
    rw [hS₁]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * S₁ / e₀) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ hValueNonneg_51]
    linarith
  obtain ⟨hIh, hBy⟩ : ∃ hIh : ℝ, hIh = K * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀) := ⟨_, rfl⟩
  have logInProof_152 : Real.log (2 * S₁ / e₀) ≤ 2 * S₁ * (P * T ^ 2) := by
    have hq : 2 * S₁ / e₀ = 2 * S₁ * (P * T ^ 2) := by rw [div_eq_mul_inv, hInvInvIdentity]
    rw [hq]
    have := Real.log_le_sub_one_of_pos (show 0 < 2 * S₁ * (P * T ^ 2) by positivity)
    linarith
  have hAevalDistinct_12 : 0 ≤ hIh := by
    rw [hBy]
    positivity
  have hPowEqBy_728 : hIh ≤ 2 * G ^ 3 := by
    have h1 : (K : ℝ) * G ≤ G ^ 3 := by
      have hKG : (K : ℝ) ≤ G := by linarith
      calc (K : ℝ) * G ≤ G * G := by gcongr
        _ = G ^ 2 := by ring
        _ ≤ G ^ 3 := liftInProof_38 2
    have h2 : 2000 * K * S₁ * Real.log (2 * S₁ / e₀) ≤ G ^ 3 := by
      calc 2000 * K * S₁ * Real.log (2 * S₁ / e₀)
          ≤ 2000 * (2 * T) * (4 * T * G) * (2 * (4 * T * G) * (P * T ^ 2)) := by
            gcongr
            · exact logInProof_152.trans (by gcongr)
        _ = (128000 * P * T ^ 5) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by gcongr; exact inclInProof_2 128000 (by norm_num) (by norm_num)
        _ = G ^ 3 := by ring
    rw [hBy]; linarith
  obtain ⟨ω, -, -, hΛ, -⟩ := mulIff_8 (x := max (10 ^ 6) (max
      (8 * S₁ * (K : ℝ) ^ 3 * ((K : ℝ) * G + 2000 * K * S₁ * Real.log (2 * S₁ / e₀)) / (1 / 2 : ℝ) ^ 3)
      (max ((G ^ 4) ^ 10) ((G ^ 5) ^ 140)))) (le_max_left _ _)
  have cardInProof_133 := (le_max_left _ _).trans ((le_max_right _ _).trans hΛ)
  have cardInProof_135 := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hLeMaxRightIdentity_10 := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hsum := (w.spanGtDist Finset.univ (N := K) (by rw [hLogIdentity_4]; simp) (by rw [hLogIdentity_4]; omega) x
    (fun _ => 1) ω (R₀ := G) (B₀ := G) (e₀ := e₀) (e₁ := 1 / 2) (S := S₁) (fun i _ => hx0 i)
    (fun i _ => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono w (hx i) le_rfl le_rfl (he.trans he₀.symm.le)) (fun _ _ => le_rfl) hG1Impl hG0Impl.le hValueNonneg_51 hOneBound_35
    (by norm_num) hS₁ cardInProof_133).1
  simp only [one_smul] at hsum
  rw [← hBy] at hsum
  obtain ⟨y, hy, distInProof_13⟩ := hsum
  have hF := algebraMapInProof_9 w hB (N := T) (e := e₀) coefficientNormInProof hValueNonneg_51 hOneBound_35 hH
  obtain ⟨z, hz, distMvPolynomial⟩ := hF
  have toExtInProof_20 : 10 * T ^ 2 / e₀ = 10 * P * T ^ 4 := by rw [div_eq_mul_inv, hInvInvIdentity]; ring
  have hPowEqBy_546 : 10 * T ^ 2 / e₀ ≤ G := by
    rw [toExtInProof_20]
    calc 10 * P * T ^ 4 ≤ 10 * P * T ^ 5 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (by positivity)
      _ ≤ G := inclInProof_2 10 (by norm_num) (by norm_num)
  have hunitInProof_5 : 2000 * (T + 1) ≤ G := by linarith
  have subgroupInProof_13 : G ≤ G ^ 4 := le_self_pow₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_32 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hG3 : G ^ 3 ≤ G ^ 4 := liftInProof_38 3
  have hG2Impl : G ^ 2 ≤ G ^ 3 := liftInProof_38 2
  have hByIdentity_326 : G ≤ G ^ 2 := by simpa using liftInProof_38 1
  have hPowIdentity_446 : 100 * G ^ 3 ≤ G ^ 4 := hEBound_2 3
  have hPowIdentity_292 : 2 * S₁ ≤ G ^ 4 := by nlinarith
  obtain ⟨v, hvImpl, hValuationPolynomial, -⟩ := isRatLeDist w.bGt ω (S := G ^ 4) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := 2 * S₁) (R' := 10 * T ^ 2 / e₀) (B := hIh) (B' := 2000 * (T + 1)) hPowIdentity_292
    (by linarith)
    (by linarith) (by linarith) cardInProof_135 hy hz
  obtain ⟨ConstAlgebraMapMemCondition, hValueEqZero_16⟩ : ∃ ConstAlgebraMapMemCondition : ℝ, ConstAlgebraMapMemCondition = 2 * S₁ + 10 * T ^ 2 / e₀ + δ := ⟨_, rfl⟩
  obtain ⟨ElimInlCondition, hOneBound_30⟩ : ∃ ElimInlCondition : ℝ, ElimInlCondition = hIh + 2000 * (T + 1) + 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * Real.log (G ^ 4) :=
    ⟨_, rfl⟩
  rw [← hValueEqZero_16, ← hOneBound_30] at hvImpl
  have hSubringNonneg : 0 ≤ 10 * T ^ 2 / e₀ := by positivity
  have hMulInv : 0 < ConstAlgebraMapMemCondition := by rw [hValueEqZero_16]; linarith
  have hLeSelfPowIdentity_3 : 1 ≤ T * G := by nlinarith
  have hMulIdentity_231 : ConstAlgebraMapMemCondition ≤ 10 * T * G := by rw [hValueEqZero_16]; linarith
  have hAddIdentity_226 : ConstAlgebraMapMemCondition + 1 ≤ 11 * T * G := by linarith
  have hLogLeS_2 : Real.log G ≤ G := (Real.log_le_sub_one_of_pos hG0Impl).trans (by linarith)
  have hLogEqLogNonneg_23 : 0 ≤ Real.log G := Real.log_nonneg hG1Impl
  have hPowEqBy_646 : ElimInlCondition ≤ 4 * G ^ 3 := by
    rw [hOneBound_30, Real.log_pow]
    have h1 : 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G) ≤ G ^ 3 := by
      calc 10 ^ 4 * (2 * S₁ + 10 * T ^ 2 / e₀ + 1) * ((4 : ℕ) * Real.log G)
          ≤ 10 ^ 4 * (10 * T * G) * (4 * G) := by
            push_cast
            gcongr <;> linarith
        _ = (4 * 10 ^ 5 * T) * G ^ 2 := by ring
        _ ≤ G * G ^ 2 := by
            gcongr
            have := inclInProof_2 (4 * 10 ^ 5) (by norm_num) (by norm_num)
            linarith
        _ = G ^ 3 := by ring
    linarith
  obtain ⟨NE, intermediateFieldInProof_132⟩ : ∃ NE : ℕ, NE = ⌈(4 * ConstAlgebraMapMemCondition / δ) ^ 2⌉₊ := ⟨_, rfl⟩
  have hPowEqLeCeil_11 : (4 * ConstAlgebraMapMemCondition / δ) ^ 2 ≤ NE := by rw [intermediateFieldInProof_132]; exact Nat.le_ceil _
  have hByIdentity_788 : 0 < NE := by
    have : (0 : ℝ) < NE := lt_of_lt_of_le (by positivity) hPowEqLeCeil_11
    exact_mod_cast this
  have hq : 4 * ConstAlgebraMapMemCondition / δ = 16 * P * T * ConstAlgebraMapMemCondition := by rw [div_eq_mul_inv, hδ, inv_inv]; ring
  have hPowEqBy_397 : (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := by
    have h1 : (NE : ℝ) < (4 * ConstAlgebraMapMemCondition / δ) ^ 2 + 1 := by rw [intermediateFieldInProof_132]; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : (4 * ConstAlgebraMapMemCondition / δ) ^ 2 ≤ 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by
      rw [hq]
      calc (16 * P * T * ConstAlgebraMapMemCondition) ^ 2 ≤ (16 * P * T * (10 * T * G)) ^ 2 := by gcongr
        _ = 25600 * P ^ 2 * T ^ 4 * G ^ 2 := by ring
    have h3 : (1 : ℝ) ≤ P ^ 2 * T ^ 4 * G ^ 2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hP) (one_le_pow₀ coefficientNormInProof))
        (one_le_pow₀ hG1Impl)
    linarith
  have hPdimT : 25601 * P ^ 2 * T ^ 4 ≤ G := by
    refine le_trans ?_ hV2
    calc 25601 * P ^ 2 * T ^ 4 ≤ T ^ 16 * P ^ 2 * T ^ 4 := by
          gcongr
          calc (25601 : ℝ) ≤ 10 ^ 10 * 10 ^ 10 := by norm_num
            _ ≤ T ^ 5 * T ^ 5 := by gcongr
            _ ≤ T ^ 16 := by rw [← pow_add]; exact pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      _ = (P * T ^ 10) ^ 2 := by ring
  have hPowEqBy_785 : (NE : ℝ) ≤ G ^ 5 := by
    calc (NE : ℝ) ≤ 25601 * P ^ 2 * T ^ 4 * G ^ 2 := hPowEqBy_397
      _ ≤ G * G ^ 2 := by gcongr
      _ = G ^ 3 := by ring
      _ ≤ G ^ 5 := pow_le_pow_right₀ hG1Impl (by norm_num)
  have hPowEqPowLePowRight_60 : G ^ 4 ≤ G ^ 5 := liftInProof_38 4
  have hPowIdentity_791 : 100 * G ^ 4 ≤ G ^ 5 := hEBound_2 4
  obtain ⟨w', hw', hFinrankEqHgood_2, -⟩ := isRatLeSqrt_3 w.bGt ω (S := G ^ 5) (δ := δ) (by linarith)
    (by
      rw [hδ, one_div]
      refine inv_anti₀ (by positivity) ?_
      linarith)
    hδ1 (R := ConstAlgebraMapMemCondition) (B := ElimInlCondition) (by linarith) (by linarith) hZImpl hvImpl hByIdentity_788 hPowEqBy_785 one_pos le_rfl hLeMaxRightIdentity_10
  have hsq : 4 * ConstAlgebraMapMemCondition / δ ≤ Real.sqrt NE := Real.le_sqrt_of_sq_le hPowEqLeCeil_11
  have hSqrtEqMulNonneg : 0 < Real.sqrt NE := lt_of_lt_of_le (by positivity) hsq
  have hValuationIdentity : 2 * ConstAlgebraMapMemCondition / Real.sqrt NE ≤ δ / 2 := by
    rw [div_le_iff₀ hSqrtEqMulNonneg]
    have : 2 * ConstAlgebraMapMemCondition = δ / 2 * (4 * ConstAlgebraMapMemCondition / δ) := by field_simp; ring
    rw [this]
    gcongr
  refine ⟨w', hw'.mono ?_ ?_, ?_⟩
  · linarith
  · rw [Real.log_pow]
    have h1 : 4 * 10 ^ 5 * (NE : ℝ) * (ConstAlgebraMapMemCondition + 1) * ((5 : ℕ) * Real.log G) ≤ G ^ 5 / 2 := by
      calc 4 * 10 ^ 5 * (NE : ℝ) * (ConstAlgebraMapMemCondition + 1) * ((5 : ℕ) * Real.log G)
          ≤ 4 * 10 ^ 5 * (25601 * P ^ 2 * T ^ 4 * G ^ 2) * (11 * T * G) * (5 * G) := by
            push_cast
            apply mul_le_mul (mul_le_mul (by gcongr) hAddIdentity_226 (by linarith) (by positivity))
              (by linarith) (by positivity) (by positivity)
        _ = (563222 * 10 ^ 6 * T) * (P ^ 2 * T ^ 4) * G ^ 4 := by ring
        _ ≤ (T ^ 16 / 2) * (P ^ 2 * T ^ 4) * G ^ 4 := by
            gcongr
            have h5 : (563222 : ℝ) * 10 ^ 6 * 2 ≤ T ^ 15 := by
              calc (563222 : ℝ) * 10 ^ 6 * 2 ≤ 10 ^ 10 * 10 ^ 10 * 10 ^ 10 := by norm_num
                _ ≤ T ^ 5 * T ^ 5 * T ^ 5 := by gcongr
                _ = T ^ 15 := by ring
            rw [show T ^ 16 = T * T ^ 15 by ring]
            have := mul_le_mul_of_nonneg_left h5 hT0Impl.le
            linarith
        _ = (P * T ^ 10) ^ 2 * G ^ 4 / 2 := by ring
        _ ≤ G * G ^ 4 / 2 := by gcongr
        _ = G ^ 5 / 2 := by ring
    have h2 : ElimInlCondition ≤ G ^ 5 / 2 := by
      have : 4 * G ^ 3 ≤ G ^ 5 / 2 := by linarith
      linarith
    exact (add_le_add h2 h1).trans (le_of_eq (by ring))
  · rw [one_smul]
    have hDistIdentity_11 : dist y (boxSum Finset.univ x) ≤ 20 * (K : ℝ) * e₀ := distInProof_13
    have hDistEqBy_19 : dist z (entropyFiltration w.A.toGaussianGeometry B') ≤ e₀ := distMvPolynomial
    have hDistIdentity_16 : dist v (y ⊞₂ z) ≤ δ := hValuationPolynomial
    have hDistIdentity_23 : dist w' (projFixedByStabilizer Z v) ≤ δ + 2 * ConstAlgebraMapMemCondition / Real.sqrt NE := hFinrankEqHgood_2
    have hd1Impl : dist (projFixedByStabilizer Z v) (projFixedByStabilizer Z (boxSum Finset.univ x ⊞₂ entropyFiltration w.A.toGaussianGeometry B')) ≤
        dist v (boxSum Finset.univ x ⊞₂ entropyFiltration w.A.toGaussianGeometry B') := ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases.distBound_34 Z _ _
    have hd2Impl : dist (y ⊞₂ z) (boxSum Finset.univ x ⊞₂ entropyFiltration w.A.toGaussianGeometry B') ≤
        dist y (boxSum Finset.univ x) + dist z (entropyFiltration w.A.toGaussianGeometry B') := RadialMetricAction.distBound _ _ _ _
    have hD3EqAdd := dist_triangle v (y ⊞₂ z) (boxSum Finset.univ x ⊞₂ entropyFiltration w.A.toGaussianGeometry B')
    have distInProof_14 := dist_triangle w' (projFixedByStabilizer Z v) (projFixedByStabilizer Z (boxSum Finset.univ x ⊞₂ entropyFiltration w.A.toGaussianGeometry B'))
    have hzeroZMOD : 20 * (K : ℝ) * e₀ + e₀ ≤ 41 * (P * T)⁻¹ := by
      have hTe : T * e₀ = (P * T)⁻¹ := by
        rw [he₀, mul_inv, mul_inv, pow_two, mul_inv]
        field_simp
      have h3 : 20 * (K : ℝ) + 1 ≤ 41 * T := by linarith
      have h2 := mul_le_mul_of_nonneg_right h3 hValueNonneg_51.le
      have h4 : 41 * T * e₀ = 41 * (T * e₀) := by ring
      linarith only [h2, hTe, h4]
    have hInvAntiIdentity : δ = (P * T)⁻¹ / 4 := by rw [hδ]; field_simp
    have hfin : 41 * (P * T)⁻¹ + 5 / 2 * ((P * T)⁻¹ / 4) ≤ P⁻¹ := by
      have : (P * T)⁻¹ = P⁻¹ * T⁻¹ := mul_inv P T
      rw [this]
      have h1 : T⁻¹ ≤ 1 / 100 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hT
      have h0 : 0 < P⁻¹ := by positivity
      linarith only [mul_le_mul_of_nonneg_left h1 h0.le, h0]
    linarith only [hd1Impl, hd2Impl, hD3EqAdd, distInProof_14, hDistIdentity_11, hDistEqBy_19, hDistIdentity_16, hDistIdentity_23, hValuationIdentity, hzeroZMOD, hInvAntiIdentity, hfin]

end ArtinLSeries.BoxTileEstimates.LeSqrtOfSqLeOneDivLeOneDivOfLeTheory
