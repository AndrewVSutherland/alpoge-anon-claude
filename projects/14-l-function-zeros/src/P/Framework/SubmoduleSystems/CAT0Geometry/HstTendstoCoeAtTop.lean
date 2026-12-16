module

public import P.Framework.SubmoduleSystems.CAT0Geometry.PriorityNormedAddCommGroup

@[expose] public section

open Filter Topology Set
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework
namespace IsCompleteCAT0
variable {X : Type*} [MetricSpace X] {γ γ' : ℝ≥0 → X} {c c' : ℝ}

def distInProof_2 (γ : ℝ≥0 → X) (n : X) (t : ℝ≥0) : ℝ :=
  (dist (γ 0) (γ t) ^ 2 - dist n (γ t) ^ 2) / (2 * t)

theorem bIdentity_6 {n : X} {b : ℝ} (h : Tendsto (distInProof_2 γ n) atTop (𝓝 b)) : limUnderAtTop γ n = b :=
  h.limUnder_eq

theorem distEqGt {Y : Type*} [MetricSpace Y] {g : X → Y} (hg : Isometry g)
    (γ : ℝ≥0 → X) (n : X) :
    limUnderAtTop (fun t => g (γ t)) (g n) = limUnderAtTop γ n := by
  simp only [limUnderAtTop, hg.dist_eq]

theorem tendstoGeAtTop_2 (a : ℝ) :
    Tendsto (fun t : ℝ≥0 => a / (2 * (t : ℝ))) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop ((NNReal.tendsto_coe_atTop.2 tendsto_id).const_mul_atTop two_pos)

theorem lamEqZero (γ : ℝ≥0 → X) : limUnderAtTop γ (γ 0) = 0 := by
  apply bIdentity_6
  have e : distInProof_2 γ (γ 0) = fun _ => 0 := by funext t; simp [distInProof_2]
  rw [e]
  exact tendsto_const_nhds

theorem distSelfZeroMulGt (p : X) : DistLimUnderCondition (fun _ => p) 0 := by
  intro s t; simp

theorem valueEqZero_333 (p n : X) : limUnderAtTop (fun _ => p) n = 0 := by
  apply bIdentity_6
  convert tendstoGeAtTop_2 (-(dist n p ^ 2)) using 1
  funext t; simp [distInProof_2, neg_div]

theorem DistLimUnderCondition.distIdentity_46 (h : DistLimUnderCondition γ c) (t : ℝ≥0) : dist (γ 0) (γ t) = c * t := by
  simp [h 0 t]

private theorem DistLimUnderCondition.cNonneg_3 (h : DistLimUnderCondition γ c) : 0 ≤ c := by
  have h1 := h.distIdentity_46 1
  rw [NNReal.coe_one, mul_one] at h1
  rw [← h1]; exact dist_nonneg

variable [IsCompleteCAT0 X]

theorem DistLimUnderCondition.plusTransLeEq (h : DistLimUnderCondition γ c) {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < t) :
    γ s = geodesicPoint (γ 0) (γ t) (s / t) := by
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hs' : (0:ℝ) ≤ s := s.2
  have hd : dist (γ s) (γ t) = c * (t - s) := by
    rw [h s t, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst')]
  apply pIdentity ⟨div_nonneg hs' ht'.le, (div_le_one ht').2 hst'⟩
  · rw [h.distIdentity_46, h.distIdentity_46]; apply le_of_eq; field_simp
  · rw [hd, h.distIdentity_46]; apply le_of_eq; field_simp

theorem DistLimUnderCondition.antitoneOnGeDist (h : DistLimUnderCondition γ c) (n : X) :
    AntitoneOn (fun t : ℝ≥0 => distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t)) (Ioi 0) := by
  intro s hs t ht hst
  have hs' : (0:ℝ) < s := hs
  have ht' : (0:ℝ) < t := ht
  have hst' : (s:ℝ) ≤ t := hst
  have hcnImpl := dist_sq_geodesicPoint_le (γ 0) (γ t) n (t := (s:ℝ) / t)
    ⟨div_nonneg hs'.le ht'.le, (div_le_one ht').2 hst'⟩
  rw [← h.plusTransLeEq hst ht, h.distIdentity_46] at hcnImpl
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (s:ℝ) / t := ⟨_, rfl⟩
  rw [← hτ] at hcnImpl
  have hDivMulCancelIdentity : (s:ℝ) = τ * t := by rw [hτ, div_mul_cancel₀ _ ht'.ne']
  simp only [distInProof_2, h.distIdentity_46]
  rw [← add_div, ← add_div, div_le_div_iff₀ (by positivity) (by positivity), hDivMulCancelIdentity]
  nlinarith [mul_le_mul_of_nonneg_left hcnImpl ht'.le]

omit [IsCompleteCAT0 X] in
theorem DistLimUnderCondition.distBound_219 (h : DistLimUnderCondition γ c) (n : X) {t : ℝ≥0} (ht : 0 < t) :
    -(c * dist n (γ 0)) ≤ distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have ht' : (0:ℝ) < t := ht
  have hc := h.cNonneg_3
  have htriImpl : dist n (γ t) ≤ dist n (γ 0) + c * t :=
    (dist_triangle _ _ _).trans_eq (by rw [h.distIdentity_46])
  have h0 : 0 ≤ dist n (γ t) := dist_nonneg
  simp only [distInProof_2, h.distIdentity_46]
  rw [← add_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul htriImpl htriImpl h0 (by positivity)]

theorem DistLimUnderCondition.distBound_217 (h : DistLimUnderCondition γ c) (n : X) :
    Tendsto (distInProof_2 γ n) atTop (𝓝 (limUnderAtTop γ n)) ∧
    ∀ t, 0 < t → limUnderAtTop γ n ≤ distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t) := by
  have : Nonempty (Ioi (0:ℝ≥0)) := ⟨⟨1, one_pos⟩⟩
  have hbdd : BddBelow (range fun t : Ioi (0:ℝ≥0) =>
      distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0))) :=
    ⟨-(c * dist n (γ 0)), by rintro _ ⟨t, rfl⟩; exact h.distBound_219 n t.2⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ⨅ t : Ioi (0:ℝ≥0), distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * (t : ℝ≥0)) :=
    ⟨_, rfl⟩
  have hle : ∀ t : ℝ≥0, 0 < t → L ≤ distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t) := fun t ht =>
    hL ▸ ciInf_le hbdd ⟨t, ht⟩
  have hF : Tendsto (fun t : ℝ≥0 => distInProof_2 γ n t + dist n (γ 0) ^ 2 / (2 * t)) atTop (𝓝 L) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with t ht using ha.trans_le (hle t ht)
    · rw [hL] at hb
      obtain ⟨t₀, ht₀⟩ := exists_lt_of_ciInf_lt hb
      have h0 : (0:ℝ≥0) < t₀ := t₀.2
      filter_upwards [eventually_ge_atTop (t₀ : ℝ≥0)] with t ht
      exact (h.antitoneOnGeDist n h0 (show (0:ℝ≥0) < t from h0.trans_le ht) ht).trans_lt ht₀
  have hQ : Tendsto (distInProof_2 γ n) atTop (𝓝 L) := by
    have := hF.sub (tendstoGeAtTop_2 (dist n (γ 0) ^ 2))
    rw [sub_zero] at this
    exact this.congr fun t => add_sub_cancel_right _ _
  rw [bIdentity_6 hQ]
  exact ⟨hQ, hle⟩

theorem DistLimUnderCondition.tendstoDist (h : DistLimUnderCondition γ c) (n : X) : Tendsto (distInProof_2 γ n) atTop (𝓝 (limUnderAtTop γ n)) :=
  (h.distBound_217 n).1

theorem DistLimUnderCondition.distBound_127 (h : DistLimUnderCondition γ c) (n : X) :
    dist n (γ 1) ^ 2 ≤ dist n (γ 0) ^ 2 + c ^ 2 - 2 * limUnderAtTop γ n := by
  have := (h.distBound_217 n).2 1 one_pos
  simp only [distInProof_2, h.distIdentity_46, NNReal.coe_one, mul_one] at this
  linarith

theorem DistLimUnderCondition.subLeDist_30 (h : DistLimUnderCondition γ c) (h' : DistLimUnderCondition γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    (limUnderAtTop γ n - limUnderAtTop γ' n) - (limUnderAtTop γ n' - limUnderAtTop γ' n') ≤ D * dist n n' := by
  refine le_of_tendsto (((h.tendstoDist n).sub (h'.tendstoDist n)).sub
    ((h.tendstoDist n').sub (h'.tendstoDist n'))) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have ht' : (0:ℝ) < t := ht
  have hq := distBound_4 n n' (γ t) (γ' t)
  have hm := mul_le_mul_of_nonneg_left (hD t)
    (mul_nonneg zero_le_two (dist_nonneg (x := n) (y := n')))
  have e : ∀ a b d e : ℝ, a / (2 * t) - b / (2 * t) - (d / (2 * t) - e / (2 * t)) =
      (a - b - (d - e)) / (2 * t) := by intros; ring
  simp only [distInProof_2]
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

theorem DistLimUnderCondition.subLeDist_24 (h : DistLimUnderCondition γ c) (h' : DistLimUnderCondition γ' c') {D : ℝ}
    (hD : ∀ t, dist (γ t) (γ' t) ≤ D * t) (n n' : X) :
    |(limUnderAtTop γ n - limUnderAtTop γ' n) - (limUnderAtTop γ n' - limUnderAtTop γ' n')| ≤ D * dist n n' := by
  refine abs_sub_le_iff.2 ⟨h.subLeDist_30 h' hD n n', ?_⟩
  rw [dist_comm]; exact h.subLeDist_30 h' hD n' n

theorem DistLimUnderCondition.subLeDist_11 (h : DistLimUnderCondition γ c) (n n' : X) : |limUnderAtTop γ n - limUnderAtTop γ n'| ≤ c * dist n n' := by
  have := h.subLeDist_24 (distSelfZeroMulGt (γ 0)) (D := c)
    (fun t => (dist_comm _ _).trans_le (h.distIdentity_46 t).le) n n'
  simpa [valueEqZero_333] using this

theorem DistLimUnderCondition.continuousGt_3 (h : DistLimUnderCondition γ c) : Continuous (limUnderAtTop γ) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨c, h.cNonneg_3⟩) fun n n' => by
    rw [Real.dist_eq]; exact h.subLeDist_11 n n').continuous

theorem DistLimUnderCondition.mulIdentity_315 (h : DistLimUnderCondition γ c) (ξ : ℝ≥0) (n : X) :
    limUnderAtTop (fun t => γ (t * ξ)) n = ξ * limUnderAtTop γ n := by
  rcases eq_zero_or_pos ξ with hξ | hξ
  · subst hξ; simp [valueEqZero_333]
  · apply bIdentity_6
    have hAevalIffEval : (0:ℝ) < ξ := hξ
    refine (((h.tendstoDist n).comp (tendsto_id.atTop_mul_const hξ)).const_mul (ξ:ℝ)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have ht' : (0:ℝ) < t := ht
    simp only [Function.comp, id, distInProof_2, zero_mul, NNReal.coe_mul]
    field_simp

end IsCompleteCAT0
end ArithmeticProofFramework
