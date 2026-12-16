import P.ShafarevichVarieties.ModuliHyperbolicity.KahlerInnerProductSpace
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace SmoothHypersurfaces.Hodge

theorem subIff.proj {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] (h : ConeFintypeDecEqLabelData S) (z : S) : ‖h.H z‖ ≤ ‖z‖ := by
  have e : h.H * h.H = h.H := by
    have := congrArg (h.H * ·) h.split
    simpa only [mul_add, add_mul, ← mul_assoc, h.HD, h.hMulEqZero_3, zero_mul, add_zero, mul_one] using this
  have h1 : ‖h.H z‖ ^ 2 ≤ ‖z‖ * ‖h.H z‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.kahlerInProof z (h.H z), ← Module.End.mul_apply h.H h.H, e]
    exact re_inner_le_norm _ _
  rcases (norm_nonneg (h.H z)).eq_or_lt with z0 | p
  · rw [← z0]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by rwa [← sq]) p

theorem subIff.ackBound {B T s δ : ℝ} (constantZeroImpl : 0 ≤ B) (s0 : 0 ≤ s) (d0 : 0 ≤ δ) (d1 : δ ≤ 1 / 4) (hT : T ≤ 2 * δ * B)
    (hs : s ≤ 7 / 3 * δ ^ 2 * B) : (T + s) ^ 2 ≤ T ^ 2 + 20 * δ ^ 3 * B ^ 2 := by
  have p : 0 ≤ δ ^ 3 * B ^ 2 := by positivity
  have h1 : T * s ≤ 2 * δ * B * (7 / 3 * δ ^ 2 * B) := mul_le_mul hT hs s0 (by positivity)
  have h2 : s * s ≤ 7 / 3 * δ ^ 2 * B * (7 / 3 * δ ^ 2 * B) := mul_le_mul hs hs s0 (by positivity)
  have h3 := mul_le_mul_of_nonneg_right d1 p
  nlinarith

theorem smallConstantZeroMap : NormedAddCommGroupInnerProduct_4 → NormedAddCommGroupInnerProduct_13 := by
  intro powerSeriesEqTeichmuller S _ _ h h₁ P P' x x' A A' δ N β w hβ hw
  obtain ⟨s1, n1⟩ := powerSeriesEqTeichmuller S h h₁ P P' x x' A A' δ N β hβ
  obtain ⟨s2, n2Impl⟩ := powerSeriesEqTeichmuller S h.matrixGeneralLinearGroup h₁.matrixGeneralLinearGroup _ _ _ _ _ _ δ N.matrixGeneralLinearGroup β hβ
  have d0 := N.nonneg
  have d1 := N.small
  have constantZeroImpl := norm_nonneg β
  have t0 : ∀ (g : ConeFintypeDecEqLabelData S) B, g.term B 0 β = β := fun g B => by simp [ConeFintypeDecEqLabelData.term]
  have lv : ∀ (X Y : Module.End ℂ S) u, ‖u‖ ≤ valuationLeOne X Y u := fun X Y u => by
    unfold valuationLeOne
    linarith [norm_nonneg (X u), norm_nonneg (Y u)]
  obtain ⟨v, hvImpl⟩ : ∃ v, v = h.matrixGeneralLinearGroup.term A' 1 β := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = h.term A 1 β := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = h.G (A' β) := ⟨_, rfl⟩
  have a1 : h.D ν = -v := by
    rw [hvImpl, hν]
    simp [ConeFintypeDecEqLabelData.term, ConeFintypeDecEqLabelData.matrixGeneralLinearGroup]
  have a2 : A' β = -h.D' v := by
    have e : h.D' (h.matrixGeneralLinearGroup.term A' 1 β) = -A' (h.matrixGeneralLinearGroup.term A' 0 β) := (s2 0).1
    rw [hvImpl, e, t0, neg_neg]
  have a3 : h.H v = 0 := by
    rw [hvImpl]
    exact (s2 0).2.2.1
  have a4Impl : ‖v‖ ≤ δ * ‖β‖ := by
    rw [hvImpl]
    exact ((lv _ _ _).trans (s2 1).2.2.2).trans_eq (by rw [pow_one])
  have b3Impl : h.H u = 0 := by
    rw [hu]
    exact (s1 0).2.2.1
  have b4Impl : ‖u‖ ≤ δ * ‖β‖ := by
    rw [hu]
    exact ((lv _ _ _).trans (s1 1).2.2.2).trans_eq (by rw [pow_one])
  have ackBound_2 : h.D' ν = 0 := by
    have c : h.D' * (h.D * h.D' + h.D' * h.D) = (h.D * h.D' + h.D' * h.D) * h.D' := by
      rw [mul_add, add_mul, ← mul_assoc h.D' h.D' h.D, mul_assoc h.D h.D' h.D', h.sq', zero_mul, mul_zero, add_zero, zero_add, mul_assoc]
    rw [hν, ← Module.End.mul_apply h.D' h.G, (h.comm h.D' c).2.eq, Module.End.mul_apply, a2, map_neg, ← Module.End.mul_apply h.D' h.D', h.sq']
    simp
  have ackBound_3 : h.H ν = 0 := by
    rw [hν, ← Module.End.mul_apply h.H h.G, h.subgroupSubalgebra]
    rfl
  have a7 : ‖A ν‖ ≤ δ * ‖v‖ := by
    have g := h.completionIdentity ν
    have b := N.bound ν
    rw [ackBound_3, sub_zero, a1, ackBound_2, norm_neg, norm_zero, add_zero] at g
    rw [valuationLeOne, a1, ackBound_2, norm_neg, norm_zero, add_zero] at b
    have g' := mul_le_mul_of_nonneg_left g d0
    have : (h.γ + 1) * ‖A ν‖ ≤ (h.γ + 1) * (δ * ‖v‖) := by linarith
    exact le_of_mul_le_mul_left this (by linarith [h.hValueNonneg_12])
  have matrixInProof_78 : ∀ z, h.H z = 0 → ⟪β, z⟫_ℂ = 0 := fun z hz => by
    have := h.kahlerInProof β z
    rwa [hβ, hz, inner_zero_right] at this
  have ackBound_5 : ⟪β, A ν⟫_ℂ = ⟪v, v⟫_ℂ := by
    rw [← N.shift.kahlerInProof_3.symm β ν, a2, inner_neg_left, h.adj.symm v ν, a1, inner_neg_right, neg_neg]
  have valuationBoundContainsSpecialLe : ⟪u, v⟫_ℂ = 0 := by
    have e := h.adj.symm u ν
    rw [a1, inner_neg_right, show h.D' u = 0 by rw [hu]; exact (s1 1).2.1, inner_zero_left] at e
    exact neg_eq_zero.1 e.symm
  have casesZero : ‖x' β‖ ^ 2 = ‖x β‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) (x' β), ← inner_self_eq_norm_sq (𝕜 := ℂ) (x β), N.shift.adj β, N.shift.adj.symm β,
      ← Module.End.mul_apply x x', ← Module.End.mul_apply x' x, N.shift.normal.eq]
  have toNNRealSubmodule : ‖v‖ ^ 2 = ‖x' β‖ ^ 2 - ‖h.H (x' β)‖ ^ 2 := by
    rw [hvImpl, n2Impl]
    simp [ConeFintypeDecEqLabelData.matrixGeneralLinearGroup]
  rw [← hu] at n1
  have r : ∀ n, h.H (∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β) = 0 ∧
      ‖∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β‖ ≤ 4 / 3 * (δ ^ 2 * ‖β‖ - δ ^ (n + 1 + 1) * ‖β‖) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, map_add, ih.1, (s1 (n + 1)).2.2.1, add_zero]
      refine ⟨rfl, (norm_add_le _ _).trans ?_⟩
      have h1 := (lv _ _ _).trans (s1 (n + 1 + 1)).2.2.2
      have h2 := mul_le_mul_of_nonneg_right d1 (show 0 ≤ δ ^ (n + 1 + 1) * ‖β‖ by positivity)
      have h3 := ih.2
      rw [pow_succ' δ (n + 1 + 1), mul_assoc]
      linarith
  refine le_of_tendsto' (((tendsto_add_atTop_iff_nat 2).2 hw).norm.pow 2) fun n => ?_
  obtain ⟨tendstoGtAtTop, r1⟩ := r n
  have e : ∑ k ∈ Finset.range (n + 2), h.term A k β = β + (u + ∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', t0, zero_add, ← hu]
    abel
  show ‖h₁.H (∑ k ∈ Finset.range (n + 2), h.term A k β)‖ ^ 2 ≤ _
  rw [e]
  generalize ∑ k ∈ Finset.range n, h.term A (k + 1 + 1) β = R at tendstoGtAtTop r1
  have k : h₁.H (β + (u + R)) = h₁.H (β + (u + v + (R - A ν))) := by
    have z : h₁.H (h₁.D ν) = 0 := by
      rw [← Module.End.mul_apply h₁.H h₁.D, h₁.HD]
      rfl
    rw [N.algebraMapIdentity_36, LinearMap.add_apply, a1] at z
    rw [show β + (u + v + (R - A ν)) = β + (u + R) - (-v + A ν) by abel, map_sub, z, sub_zero]
  have c1 := pow_le_pow_left₀ (norm_nonneg _) (subIff.proj h₁ (β + (u + v + (R - A ν)))) 2
  have c2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (u + v) (R - A ν)) 2
  have c3Impl := norm_add_sq (𝕜 := ℂ) u v
  rw [valuationBoundContainsSpecialLe, map_zero] at c3Impl
  rw [norm_add_sq (𝕜 := ℂ) β, inner_add_right, inner_add_right, inner_sub_right, matrixInProof_78 u b3Impl, matrixInProof_78 v a3, matrixInProof_78 R tendstoGtAtTop, ackBound_5, zero_add, zero_add,
    zero_sub, map_neg, inner_self_eq_norm_sq] at c1
  have ofNatCond := subIff.ackBound (T := ‖u + v‖) constantZeroImpl (norm_nonneg (R - A ν)) d0 d1 (by linarith [norm_add_le u v]) (by
    have h1 := norm_sub_le R (A ν)
    have h2 := mul_le_mul_of_nonneg_left a4Impl d0
    have h3 : 0 ≤ δ ^ (n + 1 + 1) * ‖β‖ := by positivity
    linarith)
  rw [k]
  linarith

end SmoothHypersurfaces.Hodge
