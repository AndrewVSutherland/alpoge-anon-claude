module
public import P.GaloisPrimeEstimates.TowerConstants.IoiTowerConstants

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal
noncomputable section
namespace ZeroFreeHalfPlane

open ZeroFreeHalfPlane.DepTauCardDepData

section
variable {κ : ℕ} {ω : TotalDegreeRegularCondition} {g : TendstoFinsetSumCondition} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ} {iA tA : ℕ → ℕ}

theorem valueNonneg_271 (A α : ℕ) (x : ℝ) : 0 ≤ matrixEqCard A α x ∧ matrixEqCard A α x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

theorem valueEqZero_615 (A α : ℕ) : matrixEqCard A α 0 = 0 := by
  unfold matrixEqCard
  have : (A : ℝ) * 0 - α ≤ 0 := by simp
  rw [max_eq_right this, min_eq_right zero_le_one]

theorem expPos_14 (g : TendstoFinsetSumCondition) (L : ℕ) : 0 < g.expInProof_8 L := by
  unfold TendstoFinsetSumCondition.expInProof_8 TendstoFinsetSumCondition.expInProof_11
  exact mul_pos g.hValuePos (Real.exp_pos _)

theorem ioiBound_9 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA)
    (α a : Fin (2 ^ h)) :
    ioiTowerConstants hT ℓ α a 0 ≤ ∫ μ in Set.Ioi (g.expInProof_8 L),
      (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd μ) -
        if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
  have hj := expPos_14 g L
  set Q : ℝ → ℝ := fun μ => (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd μ) -
      if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ with hQ
  set F : ℝ → ℝ := fun μ =>
    ((minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a 0 μ : ℝ) -
      ((towerConstants_2 hT α a α.isLt).rangeCardBound (iA α) 0 μ : ℝ)) ^ 2 / μ with hF
  have hm2Impl : 2 ≤ m := by
    have h6Impl := hR.m_ge
    have : (2 : ℝ) ≤ m := le_trans (by norm_num) h6Impl
    exact_mod_cast this
  have hℓ : 1 ≤ ℓ := le_trans (by norm_num) hR.hLe_8
  have hWLeD : 0 < wd := hT.valuePos_10
  have hlowImpl : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (g.expInProof_8 L), F μ := by
    have e1 : ∫ μ in Set.Ioi (0 : ℝ), F μ = ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioi (g.expInProof_8 L)).indicator F μ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro μ hμ
      by_cases hFinsuppIdentity : g.expInProof_8 L < μ
      · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hFinsuppIdentity)]
      · rw [Set.indicator_of_notMem (fun h' => hFinsuppIdentity (Set.mem_Ioi.1 h'))]
        simp only [hF]
        rw [logExpEqTowerConstants hR hT hE α a 0 hμ (not_lt.1 hFinsuppIdentity)]
        simp
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.2 (Set.Ioi_subset_Ioi hj.le)]
  set R : ℝ := max (2 * ((m : ℝ) * wd)) (g.β * Real.exp (iA α * g.η)) with hR'
  have hHasFDerivWithinAt : ∀ μ, R < μ → Q μ = 0 := by
    intro μ hμ
    have h1 : 2 * ((m : ℝ) * wd) < μ := lt_of_le_of_lt (le_max_left _ _) hμ
    have h2 : ¬ μ ≤ g.β * Real.exp (iA α * g.η) := not_le.2 (lt_of_le_of_lt (le_max_right _ _) hμ)
    simp only [hQ, logExpEqZero_2 hm2Impl hℓ hWLeD h1, valueEqZero_615, if_neg h2]
    simp
  have hMeasurableEqBy_3 : Measurable Q := by
    have hφ := measurableLogExp g L m ℓ wd
    have coreInProof_95 : Measurable fun μ => matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd μ) := by
      unfold matrixEqCard
      fun_prop
    have hind : Measurable fun μ : ℝ => if μ ≤ g.β * Real.exp (iA α * g.η) then (1 : ℝ) else 0 :=
      Measurable.ite measurableSet_Iic measurable_const measurable_const
    exact ((coreInProof_95.sub hind).pow_const 2).div measurable_id
  have hAevalEqHmono : IntegrableOn Q (Set.Ioi (g.expInProof_8 L)) := by
    have hHasFDerivAtIdentity : g.expInProof_8 L ≤ R := by
      have e1 : g.expInProof_8 L ≤ 2 * ((m : ℝ) * wd) := by
        have hw := hR.hLe_7
        have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hR.m_ge
        have hp : (1 : ℝ) ≤ (m : ℝ) ^ (40 * κ + 2) := one_le_pow₀ hm1
        have e0 : g.expInProof_8 L ≤ wd := le_trans (le_mul_of_one_le_right hj.le hp) hw
        nlinarith
      exact le_trans e1 (le_max_left _ _)
    rw [← Set.Ioc_union_Ioi_eq_Ioi hHasFDerivAtIdentity]
    refine IntegrableOn.union ?_ ?_
    · refine Measure.integrableOn_of_bounded (M := (g.expInProof_8 L)⁻¹) ?_ hMeasurableEqBy_3.aestronglyMeasurable ?_
      · rw [Real.volume_Ioc]
        exact ENNReal.ofReal_ne_top
      · refine (ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
        have hμ0 : 0 < μ := lt_trans hj hμ.1
        have hl := valueNonneg_271 (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd μ)
        have hsq : (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd μ) -
            if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 ≤ 1 := by
          split_ifs <;> nlinarith [hl.1, hl.2]
        have hNatDegreeEqLeAntisymm : 0 ≤ Q μ := div_nonneg (sq_nonneg _) hμ0.le
        rw [Real.norm_eq_abs, abs_of_nonneg hNatDegreeEqLeAntisymm]
        calc Q μ ≤ 1 / μ := div_le_div_of_nonneg_right hsq hμ0.le
          _ ≤ (g.expInProof_8 L)⁻¹ := by
            rw [one_div]
            exact inv_anti₀ hj hμ.1.le
    · refine (integrableOn_zero).congr_fun (fun μ hμ => (hHasFDerivWithinAt μ hμ).symm) measurableSet_Ioi
  rw [show ioiTowerConstants hT ℓ α a 0 = ∫ μ in Set.Ioi (0 : ℝ), F μ from rfl, hlowImpl]
  refine integral_mono_of_nonneg ?_ hAevalEqHmono ?_
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    exact div_nonneg (sq_nonneg _) (lt_trans hj hμ).le
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : 0 < μ := lt_trans hj hμ
    exact div_le_div_of_nonneg_right (logExpBound hR hT hE α a hμ) hμ0.le

theorem logLePow_76 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd) :
    (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) +
        (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.expInProof_8 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) hm
  have hA : (m : ℝ) ^ 6 ≤ 2 ^ h := hR.rBound_4
  have hA2 : (2 : ℝ) ^ h ≤ 2 * (m : ℝ) ^ 6 := hR.powBoundInProof_5
  have hη : g.η ≤ ((m : ℝ) ^ 40)⁻¹ := hR.hLe_3
  have hValueNonneg_21 : 0 < g.η := g.hValuePos_2
  have hX : Real.log ((m : ℝ) * wd / g.expInProof_8 L) ≤ (m : ℝ) / 24 := hR.logBound_145
  have ltTransPolynomialIdentityLt : (2 : ℝ) ≤ (m : ℝ) ^ 34 :=
    le_trans (le_trans (by norm_num) hm) (le_self_pow₀ (by linarith) (by norm_num))
  have hpowImpl : 2 * (m : ℝ) ^ 6 * ((m : ℝ) ^ 40)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    have e : (m : ℝ) ^ 40 = (m : ℝ) ^ 34 * (m : ℝ) ^ 6 := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right ltTransPolynomialIdentityLt (by positivity)
  have hm2Impl : (m : ℝ) ^ 2 ≤ (2 : ℝ) ^ h * ((m : ℝ) ^ 4)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (m : ℝ) ^ 2 * (m : ℝ) ^ 4 = (m : ℝ) ^ 6 := by ring
      _ ≤ 2 ^ h := hA
  generalize (2 : ℝ) ^ h = A at *
  generalize Real.log ((m : ℝ) * wd / g.expInProof_8 L) = X at *
  have hToRealEqENNReal : 0 < A := lt_of_lt_of_le (by positivity) hA
  have hPowEqFieldSimp : A * g.η ≤ 1 :=
    le_trans (mul_le_mul hA2 hη hValueNonneg_21.le (by positivity)) hpowImpl
  have hMulIdentity_176 : 0 ≤ A * g.η := by positivity
  have h1 : A * g.η * ((m : ℝ) / 8 + 3) ≤ (m : ℝ) / 8 + 3 := by
    have : 0 ≤ (m : ℝ) / 8 + 3 := by positivity
    nlinarith
  have hXm : (m : ℝ) * (X + 1) ≤ m * ((m : ℝ) / 24 + 1) := mul_le_mul_of_nonneg_left (by linarith) hm0.le
  have hinImpl : 2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3)) ≤ (m : ℝ) ^ 2 / 2 := by
    nlinarith
  calc A * (2 + 2 * A * g.η) + A * (m * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))
      = A * (2 + 2 * A * g.η + ((m : ℝ) * (X + 1) + A * g.η * ((m : ℝ) / 8 + 3))) := by ring
    _ ≤ A * ((m : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left hinImpl hToRealEqENNReal.le
    _ ≤ A * (A * ((m : ℝ) ^ 4)⁻¹ / 2) := by
        apply mul_le_mul_of_nonneg_left _ hToRealEqENNReal.le
        linarith
    _ = A ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by ring

theorem rangeLePow_4 (hR : MGeLogTopLeData κ ω g L m h k Y ℓ S G wd)
    (hT : MGeValuePosKPosMGeData g L m (2 ^ h) k wd r iA tA) (hE : ExpCondition_4 g L m h ℓ wd iA tA) :
    ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m),
        ∫ μ in Set.Ioi (0 : ℝ),
          ((minIccLog m (2 ^ h) k wd (r α) (logExp g L m ℓ wd) (towerConstants_2 hT α a α.isLt) α a d μ : ℝ) -
            ((towerConstants_2 hT α a α.isLt).rangeCardBound (iA α) d μ : ℝ)) ^ 2 / μ ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  change ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ioiTowerConstants hT ℓ α a d ≤ _
  have hm : 0 < 2 * m := by
    have h6Impl := hR.m_ge
    have : (0 : ℝ) < m := lt_of_lt_of_le (by norm_num) h6Impl
    exact Nat.mul_pos (by norm_num) (by exact_mod_cast this)
  have hsplit : ∀ α a, ∑ d ∈ Finset.range (2 * m), ioiTowerConstants hT ℓ α a d =
      ioiTowerConstants hT ℓ α a 0 + ∑ d ∈ Finset.Ico 1 (2 * m), ioiTowerConstants hT ℓ α a d := by
    intro α a
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h0 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ioiTowerConstants hT ℓ α a 0 ≤
      (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) := by
    have edgeInProof_7 := hE.2.2.2.1
    push_cast at edgeInProof_7
    calc ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ioiTowerConstants hT ℓ α a 0
        ≤ ∑ α : Fin (2 ^ h), ∑ _a : Fin (2 ^ h), ∫ μ in Set.Ioi (g.expInProof_8 L),
            (matrixEqCard (2 ^ h) (2 ^ h - 1 - (α : ℕ)) (logExp g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ :=
          Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun a _ => ioiBound_9 hR hT hE α a
      _ = (2 : ℝ) ^ h * ∑ α ∈ Finset.range (2 ^ h), ∫ μ in Set.Ioi (g.expInProof_8 L),
            (matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← Finset.mul_sum]
          push_cast
          congr 1
          exact Fin.sum_univ_eq_sum_range (fun α => ∫ μ in Set.Ioi (g.expInProof_8 L),
            (matrixEqCard (2 ^ h) (2 ^ h - 1 - α) (logExp g L m ℓ wd μ) -
              if μ ≤ g.β * Real.exp (iA α * g.η) then 1 else 0) ^ 2 / μ) (2 ^ h)
      _ ≤ (2 : ℝ) ^ h * (2 + 2 * (2 : ℝ) ^ h * g.η) :=
          mul_le_mul_of_nonneg_left edgeInProof_7 (by positivity)
  have h1 : ∑ α : Fin (2 ^ h), ∑ a : Fin (2 ^ h), ∑ d ∈ Finset.Ico 1 (2 * m), ioiTowerConstants hT ℓ α a d ≤
      (2 : ℝ) ^ h * (m * (Real.log ((m : ℝ) * wd / g.expInProof_8 L) + 1) +
        (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) := by
    calc _ ≤ ∑ _α : Fin (2 ^ h), (m * (Real.log ((m : ℝ) * wd / g.expInProof_8 L) + 1) +
          (2 : ℝ) ^ h * g.η * ((m : ℝ) / 8 + 3)) :=
          Finset.sum_le_sum fun α _ => icoLeLog hR hT hE α
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  exact (add_le_add h0 h1).trans (logLePow_76 hR)

end

end ZeroFreeHalfPlane
