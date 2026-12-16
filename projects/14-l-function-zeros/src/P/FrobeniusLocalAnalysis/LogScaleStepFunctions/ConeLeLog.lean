module

public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LocalResolutionData
public import P.FrobeniusLocalAnalysis.LogScaleStepFunctions.IntegrableOnGtLog

@[expose] public section

noncomputable section

open MeasureTheory
open scoped BigOperators NNReal

namespace ArtinLSeries.IoiMeasurableSetIoiTheory

open LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem coneLeLog (E : LocalResolutionData L) {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (ha : 0 < a₀) (hnn : ∀ k τ u, 0 ≤ S k τ u) (hnatImpl : ∀ k τ u, ∃ m : ℕ, S k τ u = m)
    (hSumLeN : ∀ τ u, ∑ k, S k τ u ≤ n)
    (hsupp : ∀ k τ u, S k τ u ≠ 0 →
      E.g.β < a₀ * Real.exp (-u) ∧ a₀ * Real.exp (-u) ≤ E.expInProof_12 (E.intermediateFieldAlgebraicClosure - E.m₁))
    (hMinStrictBound : ∀ τ, ∃ s : Finset ℝ, s.card ≤ J ∧
      ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u')
    (m : ℕ) :
    ∑ k, rangeIoi_12 m (fun τ => logInProof_117 a₀ (S k τ)) (E.idealInclusion (localResolutionData_6 E a₀ (S k))) ≤
      Fintype.card (L ≃ₐ[ℚ] L) * n * (E.intermediateFieldAlgebraicClosure * E.g.η + J * (E.localResolutionData_2 + 2 * E.g.η)) := by
  classical
  choose s hs hsbImpl using hMinStrictBound
  have hβ := E.g.hValuePos
  have hη := E.g.hValuePos_2
  have hMulNonnegIdentity_5 : 0 ≤ E.localResolutionData_2 := mul_nonneg (by
    have : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
    linarith) hη.le
  have hpos : ∀ j, 0 < E.expInProof_12 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hAs : ∀ k τ d μ, (logInProof_117 a₀ (S k τ) d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.expInProof_12 E.intermediateFieldAlgebraicClosure := by
    intro k τ d μ hNeInProof
    have hμ : 0 < μ := by
      by_contra hle
      apply hNeInProof
      unfold logInProof_117
      rw [if_neg (fun h' => hle h'.1)]
      simp
    rw [logIdentity_122 hμ] at hNeInProof
    have hS : S k τ (Real.log (a₀ / μ)) ≠ 0 := by
      intro h0
      apply hNeInProof
      rw [h0, if_neg (not_lt.2 (Nat.cast_nonneg d))]
    obtain ⟨h1, h2⟩ := hsupp k τ _ hS
    have hSingleEqFinsupp : a₀ * Real.exp (-Real.log (a₀ / μ)) = μ := by
      rw [Real.exp_neg, Real.exp_log (div_pos ha hμ), inv_div]
      field_simp
    rw [hSingleEqFinsupp] at h1 h2
    exact ⟨h1, h2.trans (IoiMeasurableSetIoiTheory.mulLeMulOfNonnegLeftExpLeExpLe E (Nat.sub_le _ _))⟩
  have hBs : ∀ k τ d μ, (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ) ≠ 0 → E.g.β < μ ∧ μ ≤ E.expInProof_12 E.intermediateFieldAlgebraicClosure := by
    intro k τ d μ hNeInProof
    by_cases hμ : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
    · obtain ⟨j, hj, hFinsuppIdentity⟩ := hμ
      exact IoiMeasurableSetIoiTheory.iocInclusion_2 E hj hFinsuppIdentity
    · push_neg at hμ
      exact absurd (IoiMeasurableSetIoiTheory.idealInclusionEqZero_3 E _ τ d hμ) hNeInProof
  have hCoeffEqHu_3 : ∀ k τ d μ, 0 ≤ (logInProof_117 a₀ (S k τ) d μ : ℝ) ∧ (logInProof_117 a₀ (S k τ) d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    unfold logInProof_117
    split_ifs <;> simp
  have hLeTransIdentity_44 : ∀ k τ d μ, 0 ≤ (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ) ∧
      (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ) ≤ 1 := by
    intro k τ d μ
    by_cases hμ : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
    · obtain ⟨j, hj, hFinsuppIdentity⟩ := hμ
      rw [IoiMeasurableSetIoiTheory.idealInclusionIdentity_29 E _ τ d hj hFinsuppIdentity]
      split_ifs <;> norm_num
    · push_neg at hμ
      rw [IoiMeasurableSetIoiTheory.idealInclusionEqZero_3 E _ τ d hμ]
      norm_num
  have habs : ∀ x : ℝ, 0 ≤ x ∧ x ≤ 1 → |x| ≤ 1 := fun x hx => by rw [abs_of_nonneg hx.1]; exact hx.2
  have isCoprimeAlgebraMap_2 : ∀ k τ d, AEStronglyMeasurable (fun μ => (logInProof_117 a₀ (S k τ) d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (aEStronglyMeasurableGtLog (b := 0) ha (hsbImpl τ k)
      (fun x => if (d : ℝ) < x then (1 : ℝ) else 0)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with μ hμ
    simp only [sub_zero]
    rw [logIdentity_122 hμ]
  have hMatrixBound_2 : ∀ k τ d, AEStronglyMeasurable (fun μ => (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ))
      (volume.restrict (Set.Ioi 0)) := by
    intro k τ d
    refine (Measurable.coe_nnreal_real ?_).aestronglyMeasurable
    show Measurable fun μ => ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure,
      (if d < localResolutionData_6 E a₀ (S k) τ j then (E.framePre_2 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hd : d < localResolutionData_6 E a₀ (S k) τ j
    · simp only [hd, if_true]
      exact measurable_one.indicator (IoiMeasurableSetIoiTheory.measurableSetInProof_5 E j)
    · simp only [hd, if_false]
      exact measurable_const
  have haaImpl : ∀ k τ d, IntegrableOn (fun μ => (logInProof_117 a₀ (S k τ) d μ : ℝ) * logInProof_117 a₀ (S k τ) d μ / μ)
      (Set.Ioi 0) := fun k τ d => integrableOnGtIoi_4 hβ (isCoprimeAlgebraMap_2 k τ d) (isCoprimeAlgebraMap_2 k τ d)
        (fun μ => habs _ (hCoeffEqHu_3 k τ d μ)) (fun μ => habs _ (hCoeffEqHu_3 k τ d μ)) (hAs k τ d)
  have hbbImpl : ∀ k τ d, IntegrableOn (fun μ => (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ) *
      E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrableOnGtIoi_4 hβ (hMatrixBound_2 k τ d)
        (hMatrixBound_2 k τ d) (fun μ => habs _ (hLeTransIdentity_44 k τ d μ)) (fun μ => habs _ (hLeTransIdentity_44 k τ d μ)) (hBs k τ d)
  have hab : ∀ k τ d, IntegrableOn (fun μ => (logInProof_117 a₀ (S k τ) d μ : ℝ) *
      E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ / μ) (Set.Ioi 0) := fun k τ d => integrableOnGtIoi_4 hβ (isCoprimeAlgebraMap_2 k τ d)
        (hMatrixBound_2 k τ d) (fun μ => habs _ (hCoeffEqHu_3 k τ d μ)) (fun μ => habs _ (hLeTransIdentity_44 k τ d μ)) (hAs k τ d)
  have hdd : ∀ k τ d, IntegrableOn (fun μ => ((logInProof_117 a₀ (S k τ) d μ : ℝ) -
      E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 / μ) (Set.Ioi 0) := by
    intro k τ d
    refine (((haaImpl k τ d).add (hbbImpl k τ d)).sub ((hab k τ d).const_mul 2)).congr (ae_of_all _ fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  set good : (L ≃ₐ[ℚ] L) → Finset ℕ := fun τ => (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j =>
    ∀ v ∈ s τ, v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 j) < v) with hgood
  set R : (L ≃ₐ[ℚ] L) → ℝ → ℝ := fun τ μ =>
    (n : ℝ) * ((Set.Ioc E.g.β (E.expInProof_12 E.intermediateFieldAlgebraicClosure)).indicator (1 : ℝ → ℝ) μ * 1 / μ) -
      ∑ j ∈ good τ, (n : ℝ) * ((Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
        (1 : ℝ → ℝ) μ * 1 / μ) with hR
  have hCastSuccIdentity_2 : ∀ τ, IntegrableOn (R τ) (Set.Ioi 0) := fun τ =>
    ((integrableOnIoc hβ).const_mul _).sub
      (integrable_finset_sum _ fun j _ => (integrableOnIoc (hpos j)).const_mul _)
  have hptImpl : ∀ τ, ∀ μ ∈ Set.Ioi (0 : ℝ), ∑ k, ∑ d ∈ Finset.range m,
      ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 / μ ≤ R τ μ := by
    intro τ μ hμ
    have hμ0 : (0 : ℝ) < μ := hμ
    have key : ∑ k, ∑ d ∈ Finset.range m,
        ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 ≤
        (n : ℝ) * (Set.Ioc E.g.β (E.expInProof_12 E.intermediateFieldAlgebraicClosure)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
            (1 : ℝ → ℝ) μ := by
      by_cases hg : ∃ j₀ ∈ good τ, μ ∈ E.framePre_2 j₀
      · obtain ⟨j₀, hMulLeAdd, hFinsuppIdentity⟩ := hg
        have hMemRangeIdentity_3 : j₀ < E.intermediateFieldAlgebraicClosure := Finset.mem_range.1 (Finset.mem_filter.1 hMulLeAdd).1
        have hvImpl := (Finset.mem_filter.1 hMulLeAdd).2
        have hzeroImpl : ∀ k d, ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) = 0 := by
          intro k d
          rw [logIdentity_122 hμ0, IoiMeasurableSetIoiTheory.idealInclusionIdentity_29 E _ τ d hMemRangeIdentity_3 hFinsuppIdentity]
          have hc := logIdentity_51 (a₀ := a₀) (hnatImpl k) hFinsuppIdentity (IoiMeasurableSetIoiTheory.logIdentity_45 E ha (hsbImpl τ k) hvImpl hFinsuppIdentity)
          rw [← hc]
          by_cases hd : d < localResolutionData_6 E a₀ (S k) τ j₀ <;> simp [hd]
        have hL : ∑ k, ∑ d ∈ Finset.range m,
            ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 = 0 :=
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => by rw [hzeroImpl k d]; norm_num
        have hmem : μ ∈ Set.Ioc E.g.β (E.expInProof_12 E.intermediateFieldAlgebraicClosure) := IoiMeasurableSetIoiTheory.iocInclusion_2 E hMemRangeIdentity_3 hFinsuppIdentity
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
            (1 : ℝ → ℝ) μ = n := by
          rw [Finset.sum_eq_single j₀]
          · rw [← IoiMeasurableSetIoiTheory.iocIdentity_4 E, Set.indicator_of_mem hFinsuppIdentity, Pi.one_apply, mul_one]
          · intro j _ hNeInProof
            rw [← IoiMeasurableSetIoiTheory.iocIdentity_4 E, Set.indicator_apply,
              if_neg (fun h' => hNeInProof (IoiMeasurableSetIoiTheory.jIdentity_6 E h' hFinsuppIdentity)), mul_zero]
          · intro h'
            exact absurd hMulLeAdd h'
        rw [hL, hsum, Set.indicator_of_mem hmem, Pi.one_apply, mul_one, sub_self]
      · push_neg at hg
        have hsum : ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
            (1 : ℝ → ℝ) μ = 0 :=
          Finset.sum_eq_zero fun j hj => by
            rw [← IoiMeasurableSetIoiTheory.iocIdentity_4 E, Set.indicator_apply, if_neg (hg j hj), mul_zero]
        rw [hsum, sub_zero]
        by_cases hmem : μ ∈ Set.Ioc E.g.β (E.expInProof_12 E.intermediateFieldAlgebraicClosure)
        · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have hle : ∀ k d, ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 ≤
              (logInProof_117 a₀ (S k τ) d μ : ℝ) := by
            intro k d
            have hBA : (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ) ≤ logInProof_117 a₀ (S k τ) d μ := by
              by_cases hp : ∃ j < E.intermediateFieldAlgebraicClosure, μ ∈ E.framePre_2 j
              · obtain ⟨j, hj, hFinsuppIdentity⟩ := hp
                rw [IoiMeasurableSetIoiTheory.idealInclusionIdentity_29 E _ τ d hj hFinsuppIdentity, logIdentity_122 hμ0]
                have hf := logBound_242 (a₀ := a₀) (hnn k) τ hFinsuppIdentity
                by_cases hd : d < localResolutionData_6 E a₀ (S k) τ j
                · have hd' : (d : ℝ) < S k τ (Real.log (a₀ / μ)) :=
                    lt_of_lt_of_le ((Nat.cast_lt (α := ℝ)).2 hd) hf
                  rw [if_pos hd, if_pos hd']
                · rw [if_neg hd]
                  split_ifs <;> norm_num
              · push_neg at hp
                rw [IoiMeasurableSetIoiTheory.idealInclusionEqZero_3 E _ τ d hp]
                exact (hCoeffEqHu_3 k τ d μ).1
            have hA := hCoeffEqHu_3 k τ d μ
            have hB := hLeTransIdentity_44 k τ d μ
            set A := (logInProof_117 a₀ (S k τ) d μ : ℝ)
            set B := (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ)
            nlinarith [mul_nonneg (sub_nonneg.2 hBA) (show (0 : ℝ) ≤ 1 - (A - B) by linarith [hA.2, hB.1])]
          calc ∑ k, ∑ d ∈ Finset.range m,
                ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2
              ≤ ∑ k, ∑ d ∈ Finset.range m, (logInProof_117 a₀ (S k τ) d μ : ℝ) :=
                Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun d _ => hle k d
            _ ≤ ∑ k, S k τ (Real.log (a₀ / μ)) := Finset.sum_le_sum fun k _ => by
                obtain ⟨M, hM⟩ := hnatImpl k τ (Real.log (a₀ / μ))
                simp only [logIdentity_122 hμ0, hM]
                exact rangeLeM m M
            _ ≤ n := hSumLeN τ _
        · rw [Set.indicator_apply, if_neg hmem, mul_zero]
          refine le_of_eq (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun d _ => ?_)
          have hA0Impl : (logInProof_117 a₀ (S k τ) d μ : ℝ) = 0 := by
            by_contra hNeInProof
            exact hmem (hAs k τ d μ hNeInProof)
          have hB0 : (E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ : ℝ) = 0 := by
            by_contra hNeInProof
            exact hmem (hBs k τ d μ hNeInProof)
          rw [hA0Impl, hB0]
          norm_num
    calc ∑ k, ∑ d ∈ Finset.range m,
          ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 / μ
        = (∑ k, ∑ d ∈ Finset.range m,
            ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2) * μ⁻¹ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun d _ => div_eq_mul_inv _ _
      _ ≤ ((n : ℝ) * (Set.Ioc E.g.β (E.expInProof_12 E.intermediateFieldAlgebraicClosure)).indicator (1 : ℝ → ℝ) μ -
          ∑ j ∈ good τ, (n : ℝ) * (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
            (1 : ℝ → ℝ) μ) * μ⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hμ0.le)
      _ = R τ μ := by
          simp only [hR]
          rw [sub_mul, Finset.sum_mul]
          congr 1
          · ring
          · exact Finset.sum_congr rfl fun j _ => by ring
  have hExpIdentity_98 : E.g.β ≤ E.expInProof_12 E.intermediateFieldAlgebraicClosure :=
    le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (Nat.cast_nonneg _)) hη.le))
  have hI1 : ∫ μ in Set.Ioi 0, (Set.Ioc E.g.β (E.expInProof_12 E.intermediateFieldAlgebraicClosure)).indicator (1 : ℝ → ℝ) μ * 1 / μ =
      E.intermediateFieldAlgebraicClosure * E.N₁ * E.g.η := by
    rw [mulEqLog_2 hβ hExpIdentity_98]
    simp only [expInProof_12]
    rw [mul_div_cancel_left₀ _ hβ.ne', Real.log_exp]
  have hI2 : ∀ j, ∫ μ in Set.Ioi 0, (Set.Ioc (E.expInProof_12 j) (E.expInProof_12 j * Real.exp E.localResolutionData_2)).indicator
      (1 : ℝ → ℝ) μ * 1 / μ = E.localResolutionData_2 := by
    intro j
    rw [mulEqLog_2 (hpos j) (le_mul_of_one_le_right (hpos j).le (Real.one_le_exp hMulNonnegIdentity_5)),
      mul_div_cancel_left₀ _ (hpos j).ne', Real.log_exp]
  have hint : ∀ τ, ∫ μ in Set.Ioi 0, R τ μ = n * (E.intermediateFieldAlgebraicClosure * E.N₁ * E.g.η) - (good τ).card * (n * E.localResolutionData_2) := by
    intro τ
    simp only [hR]
    rw [integral_sub ((integrableOnIoc hβ).const_mul _)
      (integrable_finset_sum _ fun j _ => (integrableOnIoc (hpos j)).const_mul _),
      integral_finset_sum _ fun j _ => (integrableOnIoc (hpos j)).const_mul _]
    simp only [integral_const_mul, hI1, hI2, Finset.sum_const, nsmul_eq_mul]
  have hcard : ∀ τ, (E.intermediateFieldAlgebraicClosure : ℝ) ≤ (good τ).card + J := by
    intro τ
    set supportLeLog := (Finset.range E.intermediateFieldAlgebraicClosure).filter (fun j => ¬ ∀ v ∈ s τ,
      v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 j) < v) with hUnivGtGood
    have hsub : Finset.range E.intermediateFieldAlgebraicClosure ⊆ good τ ∪ supportLeLog := by
      intro j hj
      by_cases hP : ∀ v ∈ s τ, v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨
          Real.log (a₀ / E.expInProof_12 j) < v
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj, hP⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hj, hP⟩)
    have hCardEqBy_181 : supportLeLog.card ≤ J := by
      refine le_trans ?_ (hs τ)
      have hex : ∀ j ∈ supportLeLog, ∃ v ∈ s τ, Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ≤ v ∧
          v ≤ Real.log (a₀ / E.expInProof_12 j) := by
        intro j hj
        have hj' := (Finset.mem_filter.1 hj).2
        push_neg at hj'
        exact hj'
      refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s τ,
          Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ≤ v ∧ v ≤ Real.log (a₀ / E.expInProof_12 j)
        then hj.choose else 0) ?_ ?_
      · intro j hj
        have he := hex j (Finset.mem_coe.1 hj)
        simp only [dif_pos he]
        exact Finset.mem_coe.2 he.choose_spec.1
      · intro j hj j' hj' heq
        have he := hex j (Finset.mem_coe.1 hj)
        have heImpl := hex j' (Finset.mem_coe.1 hj')
        simp only [dif_pos he, dif_pos heImpl] at heq
        have c1 := he.choose_spec.2
        have c2 := heImpl.choose_spec.2
        rw [← heq] at c2
        exact IoiMeasurableSetIoiTheory.jIdentity_7 E ha c1.1 c1.2 c2.1 c2.2
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h1
    have h2 : ((E.intermediateFieldAlgebraicClosure : ℕ) : ℝ) ≤ ((good τ).card + supportLeLog.card : ℕ) := by exact_mod_cast h1
    have h3 : (supportLeLog.card : ℝ) ≤ J := by exact_mod_cast hCardEqBy_181
    push_cast at h2
    linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc ∑ k, rangeIoi_12 m (fun τ => logInProof_117 a₀ (S k τ)) (E.idealInclusion (localResolutionData_6 E a₀ (S k)))
      = ∑ k, ∑ τ, ∑ d ∈ Finset.range m, ∫ μ in Set.Ioi 0,
          ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 / μ :=
        Finset.sum_congr rfl fun k _ => rangeIdentity_144 m _ _ (haaImpl k) (hbbImpl k) (hab k)
    _ = ∑ τ, ∫ μ in Set.Ioi 0, ∑ k, ∑ d ∈ Finset.range m,
          ((logInProof_117 a₀ (S k τ) d μ : ℝ) - E.idealInclusion (localResolutionData_6 E a₀ (S k)) τ d μ) ^ 2 / μ := by
        refine Finset.sum_comm.trans (Finset.sum_congr rfl fun τ _ => ?_)
        symm
        rw [integral_finset_sum]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_finset_sum]
          exact fun d _ => hdd k τ d
        · exact fun k _ => integrable_finset_sum _ fun d _ => hdd k τ d
    _ ≤ ∑ τ : L ≃ₐ[ℚ] L, ∫ μ in Set.Ioi 0, R τ μ := Finset.sum_le_sum fun τ _ =>
        setIntegral_mono_on (integrable_finset_sum _ fun k _ => integrable_finset_sum _ fun d _ => hdd k τ d)
          (hCastSuccIdentity_2 τ) measurableSet_Ioi (hptImpl τ)
    _ ≤ ∑ sumLeSum : L ≃ₐ[ℚ] L, (n : ℝ) * (E.intermediateFieldAlgebraicClosure * E.g.η + J * (E.localResolutionData_2 + 2 * E.g.η)) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        rw [hint τ]
        have hL : E.localResolutionData_2 = ((E.N₁ : ℝ) - 1) * E.g.η := rfl
        have hc := hcard τ
        have h1 : ((E.intermediateFieldAlgebraicClosure : ℝ) - (good τ).card) * E.localResolutionData_2 ≤ J * E.localResolutionData_2 :=
          mul_le_mul_of_nonneg_right (by linarith) hMulNonnegIdentity_5
        have h3 : (n : ℝ) * (E.intermediateFieldAlgebraicClosure * E.N₁ * E.g.η) - (good τ).card * (n * E.localResolutionData_2) =
            n * (E.intermediateFieldAlgebraicClosure * E.g.η) + n * (((E.intermediateFieldAlgebraicClosure : ℝ) - (good τ).card) * E.localResolutionData_2) := by
          rw [hL]; ring
        nlinarith [mul_le_mul_of_nonneg_left h1 hn, mul_nonneg (mul_nonneg hn (Nat.cast_nonneg J)) hη.le]
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ArtinLSeries.IoiMeasurableSetIoiTheory
