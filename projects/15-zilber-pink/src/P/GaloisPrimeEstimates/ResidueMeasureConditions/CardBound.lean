module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SumLeSumOfSubsetOfNonnegDist
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.NegLeNegTransLt
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.ExistsNeZeroMeasurableCondition
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIdentity
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.MeasurableConditionCone
public import P.GaloisPrimeEstimates.ModulusChanges.TotalDegree

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl.RpowLeRpowOfExponentGeNotNonemptyTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem logBoundCoefficientNorm {C : ℕ} (hC : ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (T : ℝ), 2 ≤ T → w.algebraMapInProof ≤ T →
    ∀ (n j : ℕ) (lam lo hi Y : ℝ) (Y₀ : ℕ) (ω : TotalDegreeRegularCondition) (q : ℕ) [NeZero q],
    (n : ℝ) ≤ T → j ≤ n → T ^ C ≤ lam → 0.96 * lam < lo → lo < hi → hi < 1.09 * lam →
    ω.LowStepFtopData (lam ^ C) Y → w.SubalgebraIdealCondition ω Y₀ (T ^ C)⁻¹ → Real.log Y ≤ T → lam ^ C ≤ ω.Λ → Y ^ n * lam ^ C ≤ q →
    (q : ℝ) ≤ Real.exp T →
    Nonempty (w.NeZeroSubmoduleZModDigitsData ω β q n (elimEqMatrix j (Set.Ioc lo hi)) (T ^ C) (lam * T ^ C) T⁻¹ (T ^ 4)⁻¹ T⁻¹))
    (k c : ℕ) (hk : 1 ≤ k) (hc : k * C + 1 ≤ c) (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition)
    (hW : w.AlgebraMapCondition_4 c sc g sc.T) (q : ℕ) [NeZero q] (hq : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q)
    (hLogLePow_13 : (q : ℝ) ≤ Real.exp sc.T) (i : Fin g.K) (j : Fin sc.n) :
    Nonempty (w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n (elimEqMatrix (j + 1) (g.tendstoGtElimDistinct i)) ((sc.T ^ k) ^ C) (g.β * sc.T * (sc.T ^ k) ^ C)
      (sc.T ^ k)⁻¹ ((sc.T ^ k) ^ 4)⁻¹ (sc.T ^ k)⁻¹) := by
  obtain ⟨⟨hK, expInProof_150, hβ, hlo, hΛ, -, -, -⟩, hPowIdentity_68, hAlgebraMapEqLogBound⟩ := hW
  obtain ⟨h7, hLLeY, hLogBound_39⟩ := logBound_88 sc
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have filterInProof_54 := g.hValuePos
  have hη := g.hValuePos_2
  have hcCImpl : C ≤ c := by nlinarith
  have hDetNeZero : k * C ≤ c := by omega
  have hAddBound_15 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := le_trans (by norm_num) w.algebraMapInProof_5.hundred
  have hcLT : w.algebraMapInProof ≤ sc.T := le_trans (le_self_pow₀ hOneLeC_2 (by norm_num)) hAlgebraMapEqLogBound
  set lam := g.β * Real.exp ((i : ℕ) * g.η) with hlam
  have hLamLeOne : g.β ≤ lam := le_mul_of_one_le_right filterInProof_54.le (Real.one_le_exp (by positivity))
  have hLamEqLeSelfPow : lam ≤ g.β * sc.T := by
    refine mul_le_mul_of_nonneg_left (le_trans (Real.exp_le_exp.2 ?_) expInProof_150) filterInProof_54.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast i.2.le) hη.le
  have hT2Impl : (2 : ℝ) ≤ sc.T ^ k := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by omega))
  have hLamEqBy_9 : (sc.T ^ k) ^ C ≤ lam := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ coefficientNormInProof hDetNeZero) (le_trans hβ hLamLeOne)
  have hNormNeNe : lam ^ C ≤ (g.β * sc.T) ^ c :=
    le_trans (pow_le_pow_left₀ (by linarith) hLamEqLeSelfPow C) (pow_le_pow_right₀ logInProof_149 hcCImpl)
  have hexpImpl : Real.exp g.η < 1.09 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := g.η) (by rw [abs_of_pos hη]; linarith [g.hLe_3])
    have h2 := g.hLe_3
    have h3 := (abs_le.1 h1).2
    nlinarith
  have hhi : g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η) = lam * Real.exp g.η := by
    rw [hlam, mul_assoc, ← Real.exp_add]; ring_nf
  have hLamNonneg_2 : 0 < lam := by positivity
  have hLogBound_37 : Real.log sc.Y ≤ sc.T := by
    have h1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.nBound
    nlinarith [sc.hLogLeT]
  have hinv : (sc.T ^ c)⁻¹ ≤ ((sc.T ^ k) ^ C)⁻¹ := by
    rw [← pow_mul]; exact inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hDetNeZero)
  have J := hC w β (sc.T ^ k) hT2Impl (le_trans hcLT (le_self_pow₀ coefficientNormInProof (by omega))) sc.n (j + 1) lam lam
    (g.β * Real.exp (((i : ℕ) + 1 : ℝ) * g.η)) sc.Y ⌊sc.lo⌋₊
    sc.ω q (le_trans hLogBound_39 (le_self_pow₀ coefficientNormInProof (by omega))) j.2 hLamEqBy_9 (by linarith)
    (by rw [hhi]; exact lt_mul_of_one_lt_right hLamNonneg_2 (Real.one_lt_exp_iff.2 hη))
    (by rw [hhi]; nlinarith)
    (fun P hP => ⟨le_trans (le_trans hNormNeNe hlo) (sc.existsComputableEffectiveCase P hP).1, (sc.existsComputableEffectiveCase P hP).2⟩)
    (PairMemDomUpperData.SubalgebraIdealCondition.mono w hinv hPowIdentity_68)
    (le_trans hLogBound_37 (le_self_pow₀ coefficientNormInProof (by omega)))
    (le_trans hNormNeNe hΛ)
    (le_trans (mul_le_mul_of_nonneg_left hNormNeNe (by positivity)) hq)
    (le_trans hLogLePow_13 (Real.exp_le_exp.2 (le_self_pow₀ coefficientNormInProof (by omega))))
  obtain ⟨J⟩ := J
  obtain ⟨J', -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.mono w J le_rfl (mul_le_mul_of_nonneg_right hLamEqLeSelfPow (by positivity)) le_rfl le_rfl
    le_rfl
  exact ⟨J'⟩

theorem coefficientNormInProof_9 (h : AlgebraMapLamCondition L) : NeZeroMeasurableConditionCondition L := by
  obtain ⟨C, hC⟩ := h
  intro c₁
  refine ⟨(c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40, ?_⟩
  intro w β sc g hW a q _ ha hg ha1Impl hq hLogLePow_13
  have realInProof_40 : (c₁ + 3) * C + 1 ≤ (c₁ + 3) * 8 + (c₁ + 3) * C * 4 + 40 := by nlinarith
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  obtain ⟨h7, hLLeY, hLogBound_39⟩ := logBound_88 sc
  have hω : w.subalgebraInProof sc.ω := hW.2.1.2.1
  have hOneLeC_2 : (1 : ℝ) ≤ w.algebraMapInProof := le_trans (by norm_num) w.algebraMapInProof_5.hundred
  have hcLT : w.algebraMapInProof ≤ sc.T := le_trans (le_self_pow₀ hOneLeC_2 (by norm_num)) hW.2.2
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := le_trans (w.cardLeAlgebraMap) hcLT
  have J : ∀ p : Fin g.K × Fin sc.n, w.NeZeroSubmoduleZModDigitsData sc.ω β q sc.n (elimEqMatrix (p.2 + 1) (g.tendstoGtElimDistinct p.1))
      ((sc.T ^ (c₁ + 3)) ^ C) (g.β * sc.T * (sc.T ^ (c₁ + 3)) ^ C) (sc.T ^ (c₁ + 3))⁻¹
      ((sc.T ^ (c₁ + 3)) ^ 4)⁻¹ (sc.T ^ (c₁ + 3))⁻¹ :=
    fun p => Classical.choice (logBoundCoefficientNorm hC (c₁ + 3) _ (by omega) realInProof_40 w β sc g hW q hq hLogLePow_13 p.1 p.2)
  set X := sc.T ^ (c₁ + 3) with hAlgebraMapEqEval
  set R₀ := X ^ C with hMatrixIdentity_8
  set inrInl := sc.T ^ c₁ with inrInl_56
  have hX : inrInl * sc.T ^ 3 = X := by rw [inrInl_56, hAlgebraMapEqEval, pow_add]
  have isPreconnectedInProof_12 : 1 ≤ inrInl := one_le_pow₀ coefficientNormInProof
  have hX1 : 1 ≤ X := one_le_pow₀ coefficientNormInProof
  have hR : 1 ≤ R₀ := one_le_pow₀ hX1
  obtain ⟨⟨hK, -, hβ, -, hΛ, -, -, -⟩, -, -⟩ := hW
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hβ
  have hK0 : (0 : ℝ) ≤ g.K := Nat.cast_nonneg _
  have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  obtain ⟨s1, s2, s3Impl, s4Impl⟩ := addLeLog_6 (K₀ := w.algebraMapInProof) hT hX isPreconnectedInProof_12 hR hAddBound_15 hK0 hK hn0Impl hLogBound_39 (by linarith) hcLT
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
  have hAlgebraMapNonneg : (0 : ℝ) ≤ w.algebraMapInProof := by linarith
  have hValueNonneg_27 : (Fintype.card w.D : ℝ) * (8 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) * ((g.K * sc.n + 1 : ℕ) : ℝ) ^ 3 *
      (((g.K * sc.n + 1 : ℕ) : ℝ) * (g.β * sc.T * R₀) + w.algebraMapInProof * ((g.K * sc.n + 1 : ℕ) : ℝ) *
        (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) *
        Real.log (2 * (((g.K * sc.n + 1 : ℕ) : ℝ) * (R₀ + 2)) / X⁻¹)) / (inrInl⁻¹ / 10) ^ 3) ≤ sc.ω.Λ := by
    rw [hNBound_5]
    have hB0 : (0 : ℝ) ≤ ((g.K : ℝ) * sc.n + 1) * (g.β * sc.T * R₀) + w.algebraMapInProof * ((g.K : ℝ) * sc.n + 1) *
        (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) * Real.log (2 * (((g.K : ℝ) * sc.n + 1) * (R₀ + 2)) / X⁻¹) :=
      add_nonneg (by positivity) (mul_nonneg (mul_nonneg (mul_nonneg hAlgebraMapNonneg (by positivity)) (by positivity)) hLogNonneg)
    have hM := inrInlLePow_2 hT hX isPreconnectedInProof_12 hR hAddBound_15 hN1 hN2 (by positivity) hPowBound_77 hB0 s2
    refine le_trans (mul_le_mul hdT hM (by positivity) (by linarith)) ?_
    refine le_trans ?_ (le_trans hCStrictBound (le_trans hLeTransIdentity_43 hΛ))
    rw [hMaxIdentity]
    have a1 : sc.T ^ 22 ≤ sc.T ^ 40 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have a2 : R₀ ^ 3 ≤ R₀ ^ 4 := pow_le_pow_right₀ hR (by norm_num)
    have a3 : X ^ 4 ≤ X ^ 8 := pow_le_pow_right₀ hX1 (by norm_num)
    have : sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by
      calc sc.T ^ 22 * R₀ ^ 3 * X ^ 4 ≤ sc.T ^ 40 * R₀ ^ 4 * X ^ 8 := by gcongr
        _ = X ^ 8 * R₀ ^ 4 * sc.T ^ 40 := by ring
    calc sc.T * (g.β * sc.T ^ 21 * R₀ ^ 3 * X ^ 4) = g.β * (sc.T ^ 22 * R₀ ^ 3 * X ^ 4) := by ring
      _ ≤ g.β * (X ^ 8 * R₀ ^ 4 * sc.T ^ 40) := by gcongr
  let cf : Fin g.K × Fin sc.n → ℝ≥0 := fun p =>
    a p.2 (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η)) - a ((p.2 : ℕ) + 1) (g.β * Real.exp ((((p.1 : ℕ) : ℝ) + 1) * g.η))
  obtain ⟨J₁, -⟩ := PairMemDomUpperData.logEqSpan w (Finset.univ : Finset (Fin g.K × Fin sc.n)) (N := g.K * sc.n + 1)
    (by simp) (by omega) (fun p => elimEqMatrix ((p.2 : ℕ) + 1) (g.tendstoGtElimDistinct p.1)) cf J hω (inv_pos.2 hClosedBallMembership).le
    (fun p _ => measurableConditionCone p.2.2 measurableSet_Ioc) (fun p _ => tsub_le_self.trans (ha1Impl _ _)) hR
    (by positivity) (inv_pos.2 hClosedBallMembership) (inv_le_one_of_one_le₀ hX1) (by positivity) rfl ((mul_div_assoc _ _ _).trans_le hValueNonneg_27)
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
  obtain ⟨submoduleMvPolynomial, -⟩ := PairMemDomUpperData.NeZeroSubmoduleZModDigitsData.negLeNegTransLt w hω J₂ ha ha1Impl hτ1 hτ2 hq' hh
  have hk := inrInlBound_2 hT isPreconnectedInProof_12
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

theorem cardBound_6 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (h : NeZeroMeasurableConditionCondition L) :
    ∃ c : ℕ, ∀ (w : PairMemDomUpperData L) (β : L ≃ₐ[ℚ] L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (T' : ℝ), sc.T ≤ T' →
    T'⁻¹ ≤ sc.e → w.AlgebraMapCondition_4 c sc g T' → (g.β * T') ^ c ≤ sc.G → sc.τ ≤ (T' ^ c)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q], MeasurableCondition sc.n a → g.LamCondition a → (∀ m μ, a m μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * T') ^ c ≤ q → (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T →
      Nonempty (w.AtTopMeasureCondition sc β q a) :=
  existsNeZeroMeasurableCondition_2 L h

end ZeroFreeHalfPlane.Field.QuantitativeImpl
