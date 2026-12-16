module
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.FlatBlock
public import P.FrobeniusLocalAnalysis.PrimeSupportAssembly.LocalResolutionData

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries.IntervalIntegrableIffIntegrableOnTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def icoLog (E : LocalResolutionData L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2))) (Real.log (a₀ / E.expInProof_12 j))

def icoLog_2 (E : LocalResolutionData L) (a₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Ico (Real.log (a₀ / E.expInProof_12 j) - (E.N₁ : ℝ) * E.g.η) (Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)))

open Classical in
def rangeFilter_38 (E : LocalResolutionData L) (a₀ : ℝ) (s : Finset ℝ) : Finset ℕ :=
  (Finset.range E.intermediateFieldAlgebraicClosure).filter fun j => ∃ v ∈ s,
    Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ≤ v ∧ v ≤ Real.log (a₀ / E.expInProof_12 j)

theorem rangeFilterLeCard (E : LocalResolutionData L) {a₀ : ℝ} (ha : 0 < a₀) (s : Finset ℝ) : (rangeFilter_38 E a₀ s).card ≤ s.card := by
  classical
  refine Finset.card_le_card_of_injOn (fun j => if hj : ∃ v ∈ s,
      Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ≤ v ∧ v ≤ Real.log (a₀ / E.expInProof_12 j) then hj.choose else 0)
    ?_ ?_
  · intro j hj
    have hj' := (Finset.mem_filter.1 hj).2
    simp only [dif_pos hj']
    exact hj'.choose_spec.1
  · intro j hj j' hj' he
    have h1 := (Finset.mem_filter.1 hj).2
    have h2 := (Finset.mem_filter.1 hj').2
    simp only [dif_pos h1, dif_pos h2] at he
    have s1 := h1.choose_spec.2
    have s2 := h2.choose_spec.2
    rw [he] at s1
    exact IoiMeasurableSetIoiTheory.jIdentity_7 E ha s1.1 s1.2 s2.1 s2.2

theorem intervalIntegrableVolume {F : ℝ → ℝ} {l M : ℝ} (hl : 0 ≤ l) (hF : Measurable F)
    (hM : ∀ u ∈ Set.Ioc 0 l, |F u| ≤ M) : IntervalIntegrable F MeasureTheory.volume 0 l := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl]
  refine MeasureTheory.Measure.integrableOn_of_bounded (M := M) measure_Ioc_lt_top.ne hF.aestronglyMeasurable ?_
  exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2
    (Filter.Eventually.of_forall fun u hu => by rw [Real.norm_eq_abs]; exact hM u hu)

theorem intervalIntegrableGtIndicator {ι : Type} (t : Finset ι) (A : ι → Set ℝ) (hA : ∀ i, MeasurableSet (A i))
    (c : ι → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    IntervalIntegrable (fun u => ∑ i ∈ t, (A i).indicator (fun _ => c i) u) MeasureTheory.volume 0 l := by
  refine intervalIntegrableVolume (M := ∑ i ∈ t, |c i|) hl
    (Finset.measurable_sum t fun i _ => measurable_const.indicator (hA i)) fun u _ => ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hu : u ∈ A i <;> simp [Set.indicator_apply, hu]

theorem icoLeMul_2 {a b c l : ℝ} (hl : 0 ≤ l) (hab : a ≤ b) (hc : 0 ≤ c) :
    ∫ u in (0 : ℝ)..l, (Set.Ico a b).indicator (fun _ => c) u ≤ c * (b - a) := by
  rw [intervalIntegral.integral_of_le hl, MeasureTheory.integral_indicator measurableSet_Ico,
    MeasureTheory.setIntegral_const]
  have hmeas : (MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b) ≤ ENNReal.ofReal (b - a) := by
    rw [MeasureTheory.Measure.restrict_apply measurableSet_Ico]
    exact (MeasureTheory.measure_mono Set.inter_subset_left).trans Real.volume_Ico.le
  have h1 := ENNReal.toReal_le_of_le_ofReal (sub_nonneg.2 hab) hmeas
  calc _ = ((MeasureTheory.volume.restrict (Set.Ioc 0 l)) (Set.Ico a b)).toReal * c := rfl
    _ ≤ (b - a) * c := mul_le_mul_of_nonneg_right h1 hc
    _ = c * (b - a) := mul_comm _ _

theorem icoLeSum {ι : Type} (t : Finset ι) (a b c : ι → ℝ) (hab : ∀ i, a i ≤ b i)
    (hc : ∀ i, 0 ≤ c i) {l : ℝ} (hl : 0 ≤ l) :
    ∫ u in (0 : ℝ)..l, ∑ i ∈ t, (Set.Ico (a i) (b i)).indicator (fun _ => c i) u ≤ ∑ i ∈ t, c i * (b i - a i) := by
  rw [intervalIntegral.integral_finset_sum fun i _ => intervalIntegrableVolume (M := |c i|) hl
    (measurable_const.indicator measurableSet_Ico) fun u _ => by
      by_cases hu : u ∈ Set.Ico (a i) (b i) <;> simp [Set.indicator_apply, hu]]
  exact Finset.sum_le_sum fun i _ => icoLeMul_2 hl (hab i) (hc i)

set_option maxHeartbeats 400000 in
theorem expLeRange_2 {E : LocalResolutionData L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.LocalResolutionDataNatSumLeFlatData a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r : ℝ} (hnr : (n : ℝ) ≤ r) {s : Finset ℝ}
    (hs : ∀ k u u', (∀ v ∈ s, v < min u u' ∨ max u u' < v) → S k τ u = S k τ u') {u : ℝ} (hu : 0 ≤ u) :
    a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ => E.expInProof_12 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog_2 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
  classical
  have ha := h.hValuePos_22
  have rEqZero : 0 ≤ S k τ u := h.nonneg k τ u
  have hfnImpl : S k τ u ≤ n :=
    le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := hn0Impl.trans hnr
  have hConstantCoeffEqZero : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
    have : S k τ u / 2 ≤ r := by linarith
    linarith [mul_nonneg rEqZero (sub_nonneg.2 this)]
  have hSSupIdentity : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
    linarith [mul_le_mul_of_nonneg_left hfnImpl hr0, sq_nonneg (S k τ u)]
  have he0 : 0 < Real.exp (-u) := Real.exp_pos _
  have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hη := E.g.hValuePos_2
  have hβ := E.g.hValuePos
  have hlam : 0 < (E.N₁ : ℝ) * E.g.η := mul_pos (by linarith) hη
  have hMulIdentity_339 : 0 ≤ r * n * a₀ := by positivity
  have hlowImpl : ∀ j, 0 < E.expInProof_12 j := fun j => mul_pos hβ (Real.exp_pos _)
  have hψ : ∀ j, 0 ≤ E.expInProof_12 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast LocalResolutionData.finsuppIdentity_11 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (hlowImpl j).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have T1 : 0 ≤ ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ => E.expInProof_12 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hψ j) _
  have T2Impl : 0 ≤ ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hMulIdentity_339) _
  have SpanBoundArithmeticActionCondition : 0 ≤ ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog_2 E a₀ j).indicator (fun _ => r * n * a₀) u :=
    Finset.sum_nonneg fun j _ => Set.indicator_nonneg (fun _ _ => hMulIdentity_339) _
  have ArithmeticActionSpanBoundCondition : 0 ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by positivity
  have hL : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ r * n * a₀ :=
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hSSupIdentity he1 he0.le (by positivity)) ha.le
      _ = r * n * a₀ := by ring
  by_cases h0 : S k τ u = 0
  · have : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) = 0 := by rw [h0]; ring
    linarith
  obtain ⟨hByIdentity_67, hSupp_14⟩ := h.supp k τ u h0
  have hμ0 : 0 < a₀ * Real.exp (-u) := mul_pos ha he0
  have hABound_4 : a₀ * Real.exp (-u) ≤ a₀ := mul_le_of_le_one_right ha.le he1
  have hLogIdentity_23 : Real.log (a₀ / (a₀ * Real.exp (-u))) = u := by
    rw [show a₀ / (a₀ * Real.exp (-u)) = Real.exp u by rw [Real.exp_neg]; field_simp, Real.log_exp]
  have hhi : ∀ j, Real.log (a₀ / E.expInProof_12 j) = Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η :=
    IoiMeasurableSetIoiTheory.logIdentity_80 E ha
  have hlo : ∀ j, Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) =
      Real.log a₀ - Real.log E.g.β - j * E.N₁ * E.g.η - E.localResolutionData_2 := IoiMeasurableSetIoiTheory.logIdentity_66 E ha
  have logInProof_153 : Real.log (a₀ * Real.exp (-u)) = Real.log a₀ - u := by
    rw [Real.log_mul ha.ne' he0.ne', Real.log_exp]; ring
  have h1 : Real.log E.g.β < Real.log a₀ - u := logInProof_153 ▸ Real.log_lt_log hβ hByIdentity_67
  have h3 : a₀ * Real.exp (-u) ≤ E.expInProof_12 E.intermediateFieldAlgebraicClosure := hSupp_14.trans (IoiMeasurableSetIoiTheory.mulLeMulOfNonnegLeftExpLeExpLe E (Nat.sub_le _ _))
  have h5 : Real.log (E.expInProof_12 E.intermediateFieldAlgebraicClosure) = Real.log E.g.β + E.intermediateFieldAlgebraicClosure * E.N₁ * E.g.η := by
    unfold LocalResolutionData.expInProof_12
    rw [Real.log_mul hβ.ne' (Real.exp_pos _).ne', Real.log_exp]
  have h4 : Real.log a₀ - u ≤ Real.log E.g.β + E.intermediateFieldAlgebraicClosure * E.N₁ * E.g.η := logInProof_153 ▸ h5 ▸ Real.log_le_log hμ0 h3
  have ht0Impl : 0 < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := div_pos (by linarith) hlam
  have htKImpl : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ E.intermediateFieldAlgebraicClosure := by
    rw [div_le_iff₀ hlam]; linarith
  have hc1 : 1 ≤ ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ :=
    Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 ht0Impl).ne'
  obtain ⟨j, hj⟩ : ∃ j, j = ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ - 1 := ⟨_, rfl⟩
  have hjtImpl : (j : ℝ) < (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) := by
    have := Nat.ceil_lt_add_one ht0Impl.le
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith
  have htjImpl : (Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η) ≤ (j : ℝ) + 1 := by
    rw [hj, Nat.cast_sub hc1]; push_cast; linarith [Nat.le_ceil ((Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η))]
  have hJLeK : j < E.intermediateFieldAlgebraicClosure := by
    have : ⌈(Real.log a₀ - Real.log E.g.β - u) / ((E.N₁ : ℝ) * E.g.η)⌉₊ ≤ E.intermediateFieldAlgebraicClosure := Nat.ceil_le.2 htKImpl
    omega
  have hu1 : u < Real.log (a₀ / E.expInProof_12 j) := by
    have := (lt_div_iff₀ hlam).1 hjtImpl
    rw [hhi]; linarith
  have hu2 : Real.log (a₀ / E.expInProof_12 j) - (E.N₁ : ℝ) * E.g.η ≤ u := by
    have := (div_le_iff₀ hlam).1 htjImpl
    rw [hhi]; linarith
  by_cases hlj : Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ≤ u
  · have hPc : u ∈ icoLog E a₀ j := ⟨hlj, hu1⟩
    have hle0 := hlowImpl j
    have hLowEqAdd : E.expInProof_12 j < a₀ * Real.exp (-u) := by
      have h6Impl := (Real.lt_log_iff_exp_lt (div_pos ha hle0)).1 hu1
      rw [lt_div_iff₀ hle0] at h6Impl
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos u)]
      linarith
    have hExpEqBy_67 : a₀ * Real.exp (-u) ≤ E.expInProof_12 j * Real.exp E.localResolutionData_2 := by
      have h6Impl := (Real.log_le_iff_le_exp (div_pos ha (by positivity))).1 hlj
      rw [div_le_iff₀ (by positivity)] at h6Impl
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
      linarith
    have hMIdentity : a₀ * Real.exp (-u) ∈ E.framePre_2 j := by
      rw [IoiMeasurableSetIoiTheory.iocIdentity_4 E j]
      exact ⟨hLowEqAdd, hExpEqBy_67⟩
    by_cases hb : j ∈ rangeFilter_38 E a₀ s
    · have h7 : r * n * a₀ ≤ ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u := by
        have := Finset.single_le_sum (f := fun j' => (icoLog E a₀ j').indicator (fun _ => r * n * a₀) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hMulIdentity_339) _) hb
        rwa [Set.indicator_of_mem hPc] at this
      linarith
    · have hvImpl : ∀ v ∈ s, v < Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) ∨ Real.log (a₀ / E.expInProof_12 j) < v := by
        intro v hvs
        by_contra hc
        push_neg at hc
        exact hb (Finset.mem_filter.2 ⟨Finset.mem_range.2 hJLeK, v, hvs, hc.1, hc.2⟩)
      have hconst := IoiMeasurableSetIoiTheory.logIdentity_45 E ha (hs k) hvImpl hMIdentity
      have hF : (E.flat a₀ (S k) τ j : ℝ) = S k τ (Real.log (a₀ / (a₀ * Real.exp (-u)))) :=
        IoiMeasurableSetIoiTheory.logIdentity_51 (fun τ' u' => h.nat k τ' u') hMIdentity hconst
      rw [hLogIdentity_23] at hF
      have hlen0 : 0 ≤ E.localResolutionData_2 := by unfold LocalResolutionData.localResolutionData_2; exact mul_nonneg (by linarith) hη.le
      have hMulEqUnfold_3 : E.localResolutionData_2 ≤ (E.N₁ : ℝ) * E.g.η := by unfold LocalResolutionData.localResolutionData_2; linarith
      have hMatrixBound : a₀ * Real.exp (-u) - E.expInProof_12 j ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := by
        have hq : 0 < a₀ * Real.exp (-u) / E.expInProof_12 j := div_pos hμ0 hle0
        have g1 := Real.one_sub_inv_le_log_of_pos hq
        have g2 : Real.log (a₀ * Real.exp (-u) / E.expInProof_12 j) ≤ E.localResolutionData_2 := by
          rw [Real.log_le_iff_le_exp hq, div_le_iff₀ hle0]
          linarith
        rw [inv_div] at g1
        have continuousLinearMapInProof : a₀ * Real.exp (-u) - E.expInProof_12 j = a₀ * Real.exp (-u) * (1 - E.expInProof_12 j / (a₀ * Real.exp (-u))) := by
          field_simp
        rw [continuousLinearMapInProof]
        calc a₀ * Real.exp (-u) * (1 - E.expInProof_12 j / (a₀ * Real.exp (-u))) ≤ a₀ * Real.exp (-u) * E.localResolutionData_2 :=
              mul_le_mul_of_nonneg_left (by linarith) hμ0.le
          _ ≤ a₀ * ((E.N₁ : ℝ) * E.g.η) := mul_le_mul hABound_4 hMulEqUnfold_3 hlen0 ha.le
      have h8Impl : E.expInProof_12 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
          ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) ≤ ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ =>
          E.expInProof_12 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
            ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u := by
        have := Finset.single_le_sum (f := fun j' => (icoLog E a₀ j').indicator (fun _ => E.expInProof_12 j' *
          (r * (E.flat a₀ (S k) τ j' : ℝ) - (E.flat a₀ (S k) τ j' : ℝ) * ((E.flat a₀ (S k) τ j' : ℝ) - 1) / 2)) u)
          (fun j' _ => Set.indicator_nonneg (fun _ _ => hψ j') _) (Finset.mem_range.2 hJLeK)
        rwa [Set.indicator_of_mem hPc] at this
      rw [hF] at h8Impl
      have h9Impl : a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) =
          E.expInProof_12 j * (r * S k τ u - S k τ u ^ 2 / 2) +
            (a₀ * Real.exp (-u) - E.expInProof_12 j) * (r * S k τ u - S k τ u ^ 2 / 2) := by ring
      have h10Impl : (a₀ * Real.exp (-u) - E.expInProof_12 j) * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) := mul_le_mul hMatrixBound hSSupIdentity hConstantCoeffEqZero (by positivity)
      have h11Impl : E.expInProof_12 j * (r * S k τ u - S k τ u ^ 2 / 2) ≤
          E.expInProof_12 j * (r * S k τ u - S k τ u * (S k τ u - 1) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hle0.le
      have h12 : a₀ * ((E.N₁ : ℝ) * E.g.η) * (r * n) ≤ r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η)) := by
        have : 0 ≤ r * n * a₀ * ((E.N₁ : ℝ) * E.g.η) := by positivity
        linarith
      linarith
  · have hG : u ∈ icoLog_2 E a₀ j := by
      simp only [icoLog_2, Set.mem_Ico]
      exact ⟨hu2, not_le.1 hlj⟩
    have h7 : r * n * a₀ ≤ ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog_2 E a₀ j).indicator (fun _ => r * n * a₀) u := by
      have := Finset.single_le_sum (f := fun j' => (icoLog_2 E a₀ j').indicator (fun _ => r * n * a₀) u)
        (fun j' _ => Set.indicator_nonneg (fun _ _ => hMulIdentity_339) _) (Finset.mem_range.2 hJLeK)
      rwa [Set.indicator_of_mem hG] at this
    linarith

theorem expLeRange {E : LocalResolutionData L} {κ : Type} [Fintype κ] {a₀ : ℝ} {S : κ → (L ≃ₐ[ℚ] L) → ℝ → ℝ} {n J : ℕ}
    (h : E.LocalResolutionDataNatSumLeFlatData a₀ S n J) (k : κ) (τ : L ≃ₐ[ℚ] L) {r l : ℝ} (hnr : (n : ℝ) ≤ r) (hl : 0 ≤ l)
    (hmeas : Measurable (S k τ)) :
    a₀ * ∫ u in (0 : ℝ)..l, (r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u) ≤
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, E.localResolutionData_2 * E.expInProof_12 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) +
        r * n * a₀ * (2 * (E.N₁ * E.g.η) * l + J * E.localResolutionData_2 + E.intermediateFieldAlgebraicClosure * E.g.η) := by
  classical
  obtain ⟨s, hsJImpl, hs⟩ := h.singleIdentity_5 τ
  have ha := h.hValuePos_22
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hr0 : 0 ≤ r := hn0Impl.trans hnr
  have hMulIdentity_339 : 0 ≤ r * n * a₀ := by positivity
  have hN : (2 : ℝ) ≤ E.N₁ := by exact_mod_cast E.hLe_11
  have hη := E.g.hValuePos_2
  have hlen0 : 0 ≤ E.localResolutionData_2 := by unfold LocalResolutionData.localResolutionData_2; exact mul_nonneg (by linarith) hη.le
  have hB : ((rangeFilter_38 E a₀ s).card : ℝ) ≤ J := by exact_mod_cast (rangeFilterLeCard E ha s).trans hsJImpl
  have hlo : ∀ j, Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) = Real.log (a₀ / E.expInProof_12 j) - E.localResolutionData_2 := by
    intro j
    rw [IoiMeasurableSetIoiTheory.logIdentity_66 E ha, IoiMeasurableSetIoiTheory.logIdentity_80 E ha]
  have hψ : ∀ j, 0 ≤ E.expInProof_12 j *
      (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    intro j
    have hF : (E.flat a₀ (S k) τ j : ℝ) ≤ n := by exact_mod_cast LocalResolutionData.finsuppIdentity_11 h k τ j
    have hF0 : (0 : ℝ) ≤ E.flat a₀ (S k) τ j := Nat.cast_nonneg _
    refine mul_nonneg (mul_pos E.g.hValuePos (Real.exp_pos _)).le ?_
    linarith [mul_nonneg hF0 (show (0 : ℝ) ≤ r - ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2 by linarith)]
  have hint : IntervalIntegrable (fun u => a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)))
      MeasureTheory.volume 0 l := by
    refine intervalIntegrableVolume (M := a₀ * (r * n)) hl (by fun_prop) fun u hu => ?_
    have rEqZero : 0 ≤ S k τ u := h.nonneg k τ u
    have hfnImpl : S k τ u ≤ n :=
      le_trans (Finset.single_le_sum (fun k' _ => h.nonneg k' τ u) (Finset.mem_univ k)) (h.sum_le τ u)
    have hConstantCoeffEqZero : 0 ≤ r * S k τ u - S k τ u ^ 2 / 2 := by
      have : S k τ u / 2 ≤ r := by linarith
      linarith [mul_nonneg rEqZero (sub_nonneg.2 this)]
    have hSSupIdentity : r * S k τ u - S k τ u ^ 2 / 2 ≤ r * n := by
      linarith [mul_le_mul_of_nonneg_left hfnImpl hr0, sq_nonneg (S k τ u)]
    have he1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hu.1])
    rw [abs_of_nonneg (by positivity)]
    calc a₀ * ((r * S k τ u - S k τ u ^ 2 / 2) * Real.exp (-u)) ≤ a₀ * ((r * n) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hSSupIdentity he1 (Real.exp_pos _).le (by positivity)) ha.le
      _ = a₀ * (r * n) := by ring
  have i1Impl := intervalIntegrableGtIndicator (Finset.range E.intermediateFieldAlgebraicClosure) (icoLog E a₀) (fun _ => measurableSet_Ico)
    (fun j => E.expInProof_12 j * (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) *
      ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) hl
  have i2Impl := intervalIntegrableGtIndicator (rangeFilter_38 E a₀ s) (icoLog E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have i3Impl := intervalIntegrableGtIndicator (Finset.range E.intermediateFieldAlgebraicClosure) (icoLog_2 E a₀) (fun _ => measurableSet_Ico)
    (fun _ => r * n * a₀) hl
  have i4Impl : IntervalIntegrable (fun _ : ℝ => r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l :=
    intervalIntegrable_const
  have oneBound_20 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ => E.expInProof_12 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l := i1Impl.add i2Impl
  have hIntervalIntegrableGt_2 : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ => E.expInProof_12 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog_2 E a₀ j).indicator (fun _ => r * n * a₀) u) MeasureTheory.volume 0 l :=
    oneBound_20.add i3Impl
  have hIntervalIntegrableGt : IntervalIntegrable (fun u =>
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ => E.expInProof_12 j *
          (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u +
        ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u +
        ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog_2 E a₀ j).indicator (fun _ => r * n * a₀) u +
        r * n * a₀ * (2 * ((E.N₁ : ℝ) * E.g.η))) MeasureTheory.volume 0 l := hIntervalIntegrableGt_2.add i4Impl
  have LamAlgebraicNumbersCondition : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog E a₀ j).indicator (fun _ => E.expInProof_12 j *
               (r * (E.flat a₀ (S k) τ j : ℝ) - (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2)) u ≤
      ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, E.localResolutionData_2 * E.expInProof_12 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2) := by
    refine (icoLeSum (Finset.range E.intermediateFieldAlgebraicClosure) (fun j => Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)))
      (fun j => Real.log (a₀ / E.expInProof_12 j)) (fun j => E.expInProof_12 j * (r * (E.flat a₀ (S k) τ j : ℝ) -
        (E.flat a₀ (S k) τ j : ℝ) * ((E.flat a₀ (S k) τ j : ℝ) - 1) / 2))
      (fun j => by simp only [hlo]; linarith) hψ hl).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hlo]
    ring
  have NumberFieldIsCMCondition : ∫ u in (0 : ℝ)..l, ∑ j ∈ rangeFilter_38 E a₀ s, (icoLog E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      J * (r * n * a₀ * E.localResolutionData_2) := by
    refine (icoLeSum (rangeFilter_38 E a₀ s) (fun j => Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)))
      (fun j => Real.log (a₀ / E.expInProof_12 j)) (fun _ => r * n * a₀) (fun j => by simp only [hlo]; linarith)
      (fun _ => hMulIdentity_339) hl).trans ?_
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / E.expInProof_12 j) -
      Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2))) = r * n * a₀ * E.localResolutionData_2 by rw [hlo]; ring,
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hB (by positivity)
  have IdealCondition : ∫ u in (0 : ℝ)..l, ∑ j ∈ Finset.range E.intermediateFieldAlgebraicClosure, (icoLog_2 E a₀ j).indicator (fun _ => r * n * a₀) u ≤
      E.intermediateFieldAlgebraicClosure * (r * n * a₀ * E.g.η) := by
    refine (icoLeSum (Finset.range E.intermediateFieldAlgebraicClosure) (fun j => Real.log (a₀ / E.expInProof_12 j) - (E.N₁ : ℝ) * E.g.η)
      (fun j => Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2))) (fun _ => r * n * a₀)
      (fun j => by simp only [hlo]; unfold LocalResolutionData.localResolutionData_2; linarith) (fun _ => hMulIdentity_339) hl).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl fun j _ => show r * n * a₀ * (Real.log (a₀ / (E.expInProof_12 j * Real.exp E.localResolutionData_2)) -
      (Real.log (a₀ / E.expInProof_12 j) - (E.N₁ : ℝ) * E.g.η)) = r * n * a₀ * E.g.η by
        rw [hlo]; unfold LocalResolutionData.localResolutionData_2; ring,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hmono := intervalIntegral.integral_mono_on hl hint hIntervalIntegrableGt fun u hu => expLeRange_2 h k τ hnr hs hu.1
  rw [intervalIntegral.integral_add hIntervalIntegrableGt_2 i4Impl, intervalIntegral.integral_add oneBound_20 i3Impl,
    intervalIntegral.integral_add i1Impl i2Impl, intervalIntegral.integral_const] at hmono
  rw [← intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul, sub_zero] at hmono
  linarith [hmono, LamAlgebraicNumbersCondition, NumberFieldIsCMCondition, IdealCondition]

end ArtinLSeries.IntervalIntegrableIffIntegrableOnTheory

end
