module
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ScaleParameters.TotalDegree
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt
public import P.GaloisPrimeEstimates.ScaleParameters.NegLeNegTransLt2
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.ExistsNeZeroMeasurableCondition
public import P.GaloisPrimeEstimates.ScaleParameters.InrInlLePow

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

private theorem measurableConditionCone {n j : ℕ} (hj : j ≤ n) {I : Set ℝ} (hI : MeasurableSet I) : MeasurableCondition n (elimEqMatrix j I) := by
  refine ⟨fun m => ?_, ⟨1, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · unfold elimEqMatrix; split_ifs
    · exact measurable_const.indicator hI
    · exact measurable_const
  · unfold elimEqMatrix; split_ifs
    · by_cases h : μ ∈ I <;> simp [Set.indicator, h]
    · exact zero_le_one
  · unfold elimEqMatrix
    by_cases h1 : m + 1 < j
    · have h2 : m < j := by omega
      simp [h1, h2]
    · by_cases h2 : m < j
      · simp [h1, h2]
      · simp [h1, h2]
  · unfold elimEqMatrix; funext μ; simp [show ¬ m < j by omega]

theorem coefficientNormInProof_9 (h : AlgebraMapLamCondition) : NeZeroMeasurableConditionCondition := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w sc g hW a q _ ha hg ha1Impl hq hLogLePow_13
  have realInProof_40 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, hLLeY, hLogBound_39⟩ := sc.logBound_36
  have J : ∀ p : Fin g.K × Fin sc.n, w.NeZeroSubmoduleZModDigitsData sc.ω q sc.n (elimEqMatrix (p.2 + 1) (g.tendstoGtElimDistinct p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (logBoundCoefficientNorm hC (c₁ + 3) _ (by omega) realInProof_40 w sc g hW q hq hLogLePow_13 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with hAlgebraMapEqEval
  set R₀ := X ^ C with hMatrixIdentity_8
  set inrInl := sc.T ^ c₁ with inrInl_56
  have hX : inrInl * sc.T ^ 3 = X := by rw [inrInl_56, hAlgebraMapEqEval, pow_add]
  have isPreconnectedInProof_12 : 1 ≤ inrInl := one_le_pow₀ coefficientNormInProof
  have hX1 : 1 ≤ X := one_le_pow₀ coefficientNormInProof
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨hK, -, hβ, -, hΛ, -, -, -⟩ := hW
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, s3Impl, s4Impl⟩ := addLeLog_8 hT hX isPreconnectedInProof_12 hR hAddBound_15 hK0 hK hn0Impl hLogBound_39
  have hMaxIdentity : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
    rw [hMatrixIdentity_8, hAlgebraMapEqEval, pow_add, pow_add, pow_mul, pow_mul, pow_mul]
  have logInProof_149 : sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) hAddBound_15) _
  have hCStrictBound : g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤
      (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ hAddBound_15 (by omega)) (by positivity)
  have hLeTransIdentity_43 : (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := le_rfl
  have hNBound_5 : ((g.K * sc.n + 1 : ℕ) : ℝ) = g.K * sc.n + 1 := by push_cast; ring
  have hN1 : (1 : ℝ) ≤ g.K * sc.n + 1 := le_add_of_nonneg_left (mul_nonneg hK0 hn0Impl)
  have hN2 : (g.K : ℝ) * sc.n + 1 ≤ 2 * sc.T ^ 2 := by nlinarith
  have hPowBound_77 : ((g.K : ℝ) * sc.n + 1) * (R₀ + 2) ≤ 6 * sc.T ^ 2 * R₀ := by nlinarith
  have hClosedBallMembership : 0 < X := by positivity
  have hLogNonneg : 0 ≤ Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) := by
    apply Real.log_nonneg
    rw [div_inv_eq_mul]
    have p2 : (1 : ℝ) ≤ 2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) :=
      le_trans (by norm_num) (mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hN1 (by linarith))
        (by norm_num : (0 : ℝ) ≤ 2))
    exact one_le_mul_of_one_le_of_one_le p2 hX1
  have hValueNonneg_27 : 8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + 2000 * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (inrInl⁻¹ / 10) ^ 3 ≤ sc.ω.Λ := by
    rw [hNBound_5]
    refine le_trans (inrInlLePow hT hX isPreconnectedInProof_12 hR hAddBound_15 hN1 hN2 (by positivity) hPowBound_77 ?_ s2) ?_
    · have : (0 : ℝ) ≤ g.β * sc.T * R₀ := by positivity
      positivity
    · refine le_trans ?_ (le_trans hCStrictBound (le_trans hLeTransIdentity_43 hΛ))
      rw [hMaxIdentity]
      have a1 : sc.T ^ 21 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
      have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
      have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
      have : sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
        calc sc.T ^ 21 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
          _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
      calc g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4 = g.β * (sc.T ^ 21 * R₀ ^ 3 * X ^ 4) := by ring
        _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := PairMemDomUpperData.logEqSpan w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => elimEqMatrix ((p.2 : ℕ) + 1) (g.tendstoGtElimDistinct p.1)) cf J (inv_pos.2 hClosedBallMembership).le
    (fun p _ => measurableConditionCone p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (ha1Impl _ _)) hR
    (by positivity) (inv_pos.2 hClosedBallMembership) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl hValueNonneg_27
  have hfunImpl : (fun m μ => ∑ p ∈ (Finset.univ : Finset (Fin g.K × Fin sc.n)),
      cf p * elimEqMatrix ((p.2 : ℕ) + 1) (g.tendstoGtElimDistinct p.1) m μ) = a := by
    funext m μ
    rw [hg.rangeIdentity_36 ha m μ, Finset.sum_product, Fintype.sum_prod_type]
    simp only [Finset.sum_range]
    rfl
  have J₂ := hfunImpl ▸ J₁
  have hMulLeMulLeftIdentity : X ^ 4 ≤ (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) := by
    refine le_trans ?_ logInProof_149
    rw [hMaxIdentity]
    calc X ^ 4 ≤ X ^ 8 * 1 * 1 := by rw [mul_one, mul_one]; exact pow_le_pow_right₀ hX1 (by norm_num)
      _ ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by gcongr <;> exact one_le_pow₀ (by assumption)
  have tendstoAtTop_25 : (sc.T ^ (4 * c₁ + 4))⁻¹ = (inrInl ^ 4 * sc.T ^ 4)⁻¹ := by rw [inrInl_56, ← pow_mul, ← pow_add]; ring_nf
  have hq' : ∀ P ∈ sc.ω.S, ((P : ℕ) : ℝ) ^ sc.n / q ≤ (X ^ 4)⁻¹ := by
    intro P hP
    have hq0Impl : (0 : ℝ) < q := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
    rw [div_le_iff₀ hq0Impl, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hPY : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (sc.existsComputableEffectiveCase P hP).2 _
    calc ((P : ℕ) : ℝ) ^ sc.n * X ^ 4 ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40) :=
          mul_le_mul hPY hMulLeMulLeftIdentity (by positivity) (by positivity)
      _ ≤ q := hq
  have hh : ∀ P ∈ sc.ω.S, (sc.n : ℝ) * Real.log P ≤ sc.T := by
    intro P hP
    have naturalInProof_35 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have hl : Real.log ((P : ℕ) : ℝ) ≤ Real.log sc.Y := Real.log_le_log (by linarith) (sc.existsComputableEffectiveCase P hP).2
    exact le_trans (mul_le_mul_of_nonneg_left hl hn0Impl) sc.hLogLeT
  have hτ1 : (X ^ 4)⁻¹ ≤ (sc.T ^ (4 * c₁ + 4))⁻¹ := by
    refine inv_anti₀ (by positivity) ?_
    rw [hAlgebraMapEqEval, ← pow_mul]; exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hτ2 : 2 * (sc.T ^ (4 * c₁ + 4))⁻¹ ≤ 1 := by
    have : (2 : ℝ) ≤ sc.T ^ (4 * c₁ + 4) := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
    rw [← div_eq_mul_inv, div_le_one (by positivity)]; exact this
  obtain ⟨submoduleMvPolynomial, -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w J₂ ha ha1Impl hτ1 hτ2 hq' hh
  have hk := inrInlBound hT isPreconnectedInProof_12
  rw [← tendstoAtTop_25] at hk
  rw [hNBound_5] at submoduleMvPolynomial
  refine Exists.elim (PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w submoduleMvPolynomial (R' := sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40))
    (B' := g.β * sc.T ^ ((c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40)) (e' := (sc.T ^ c₁)⁻¹) (ε' := (sc.T ^ c₁)⁻¹)
    ?_ ?_ ?_ le_rfl ?_) fun hGt_24 _ => ⟨hGt_24⟩
  · refine le_trans s1 ?_
    rw [hMaxIdentity]
    have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
    have h1 : sc.T ^ 3 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h2 : R₀ ≤ R₀ ^ 4 := by simpa using pow_le_pow_right₀ hR (show 1 ≤ 4 by norm_num)
    have h3 : (1 : ℝ) ≤ X ^ 8 := one_le_pow₀ hX1
    have h4 : R₀ ≤ R₀ ^ 4 * X ^ 8 := le_trans h2 (le_mul_of_one_le_right (by positivity) h3)
    calc sc.T ^ 3 * R₀ ≤ sc.T ^ 40 * (R₀ ^ 4 * X ^ 8) := mul_le_mul h1 h4 (by linarith) (pow_nonneg hT0Impl _)
      _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
  · refine le_trans s2 ?_
    rw [hMaxIdentity]
    have hT0Impl : (0 : ℝ) ≤ sc.T := by linarith
    have hβ : 0 ≤ g.β := g.hValuePos.le
    have h1 : sc.T ^ 10 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h2 : R₀ ^ 2 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have h3 : X ≤ X ^ 8 := by simpa using pow_le_pow_right₀ hX1 (show 1 ≤ 8 by norm_num)
    have hR2Impl : 0 ≤ R₀ ^ 2 := by positivity
    have hClosedBallMembership : 0 ≤ X := by linarith
    have hA : 0 ≤ g.β * sc.T ^ 40 := mul_nonneg hβ (pow_nonneg hT0Impl _)
    have hB : 0 ≤ g.β * sc.T ^ 40 * R₀ ^ 4 := mul_nonneg hA (by positivity)
    calc g.β * sc.T ^ 10 * R₀ ^ 2 * X ≤ g.β * sc.T ^ 40 * R₀ ^ 4 * X ^ 8 :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1 hβ) h2 hR2Impl hA) h3 hClosedBallMembership hB
      _ = g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by ring
  · linarith
  · linarith

theorem cardBound_6 (h : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → SubringOrderExponentTestData c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (q : ℝ) ≤ Real.exp sc.T → Nonempty (w.AtTopMeasureCondition sc q a) :=
  existsNeZeroMeasurableCondition_2 h

end ZeroFreeHalfPlane
