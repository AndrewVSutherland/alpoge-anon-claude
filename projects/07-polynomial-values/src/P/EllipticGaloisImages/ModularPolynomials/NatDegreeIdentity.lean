module

public import P.EllipticGaloisImages.ModularPolynomials.HasSumIdentity
public import P.EllipticGaloisImages.ModularPolynomials.HasSumAlgebraMapCondition

@[expose] public section

open UpperHalfPlane Polynomial ModularForm Filter Topology Function.Periodic

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

private lemma tendstoAtImInfty_5 {c : ℕ → ℂ} {F : ℍ → ℂ}
    (h : ∀ τ : ℍ, HasSum (fun n ↦ c n * qParam 1 (τ : ℂ) ^ n) (F τ)) :
    Tendsto F atImInfty (𝓝 (c 0)) := by
  set r : ℝ := ‖qParam 1 ((UpperHalfPlane.I : ℍ) : ℂ)‖ with hr
  have hsum : Summable fun n ↦ ‖c n‖ * r ^ n := by
    simpa [norm_mul, norm_pow, hr] using summable_norm_iff.mpr (h UpperHalfPlane.I).summable
  have hlim : Tendsto (fun τ : ℍ ↦ ∑' n, c n * qParam 1 (τ : ℂ) ^ n) atImInfty
      (𝓝 (∑' n, c n * (0 : ℂ) ^ n)) := by
    refine tendsto_tsum_of_dominated_convergence hsum
      (fun n ↦ tendsto_const_nhds.mul ((qParam_tendsto_atImInfty one_pos).pow n)) ?_
    rw [eventually_iff, atImInfty_mem]
    refine ⟨1, fun τ hτ n ↦ ?_⟩
    rw [norm_mul, norm_pow]
    gcongr
    rw [hr, norm_qParam, norm_qParam, UpperHalfPlane.coe_I, Complex.I_im, UpperHalfPlane.coe_im,
      div_one, div_one]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have h0 : ∑' n, c n * (0 : ℂ) ^ n = c 0 := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
    simp
  rw [h0] at hlim
  exact hlim.congr fun τ ↦ (h τ).tsum_eq

private lemma tendstoQParam_2 :
    Tendsto (fun τ : ℍ ↦ qParam 1 (τ : ℂ) * discriminantInProof_2 τ) atImInfty (𝓝 1) := by
  obtain ⟨c, hc0, -, hc⟩ := hasSumIdentity
  simpa [hc0] using tendstoAtImInfty_5 (c := fun n ↦ (c n : ℂ)) hc

private lemma tendstoQParam {P : ℂ[X]} {m : ℕ} (hm : P.natDegree ≤ m) :
    Tendsto (fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ m * P.eval (discriminantInProof_2 τ)) atImInfty
      (𝓝 (P.coeff m)) := by
  have key : ∀ τ : ℍ, qParam 1 (τ : ℂ) ^ m * P.eval (discriminantInProof_2 τ) =
      ∑ k ∈ Finset.range (m + 1),
        P.coeff k * qParam 1 (τ : ℂ) ^ (m - k) * (qParam 1 (τ : ℂ) * discriminantInProof_2 τ) ^ k := by
    intro τ
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hm), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have injRingHom : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← pow_sub_mul_pow (qParam 1 (τ : ℂ)) injRingHom, mul_pow]
    ring
  have hlim : Tendsto (fun τ : ℍ ↦ ∑ k ∈ Finset.range (m + 1),
      P.coeff k * qParam 1 (τ : ℂ) ^ (m - k) * (qParam 1 (τ : ℂ) * discriminantInProof_2 τ) ^ k) atImInfty
      (𝓝 (∑ k ∈ Finset.range (m + 1), P.coeff k * (0 : ℂ) ^ (m - k) * 1 ^ k)) :=
    tendsto_finsetSum _ fun k _ ↦
      (tendsto_const_nhds.mul ((qParam_tendsto_atImInfty one_pos).pow _)).mul
        (tendstoQParam_2.pow k)
  have hvalImpl : ∑ k ∈ Finset.range (m + 1), P.coeff k * (0 : ℂ) ^ (m - k) * 1 ^ k = P.coeff m := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro k hk injRingHom
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [zero_pow (show m - k ≠ 0 by omega)]
    · simp
  rw [hvalImpl] at hlim
  exact hlim.congr fun τ ↦ (key τ).symm

theorem natDegreeIdentity_10 {P : ℂ[X]} {a : ℕ} {c : ℕ → ℂ} {f : ℍ → ℂ}
    (hP : ∀ τ, f τ = P.eval (discriminantInProof_2 τ)) (he : HasSumAlgebraMapCondition 1 a c f) :
    P.natDegree ≤ a ∧ P.coeff a = c 0 := by
  have hF : Tendsto (fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ a * P.eval (discriminantInProof_2 τ)) atImInfty
      (𝓝 (c 0)) :=
    tendstoAtImInfty_5 fun τ ↦ by simpa [hP] using he τ
  have hdegImpl : P.natDegree ≤ a := by
    by_contra hlt
    rw [not_le] at hlt
    have hP0 : P ≠ 0 := by
      rintro rfl
      simp at hlt
    have h3 := ((qParam_tendsto_atImInfty one_pos).pow (P.natDegree - a)).mul hF
    rw [zero_pow (by omega), zero_mul] at h3
    have h4 : (fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ (P.natDegree - a) *
        (qParam 1 (τ : ℂ) ^ a * P.eval (discriminantInProof_2 τ))) =
        fun τ : ℍ ↦ qParam 1 (τ : ℂ) ^ P.natDegree * P.eval (discriminantInProof_2 τ) := by
      funext τ
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hlt.le]
    rw [h4] at h3
    exact leadingCoeff_ne_zero.mpr hP0 (tendsto_nhds_unique (tendstoQParam le_rfl) h3)
  exact ⟨hdegImpl, tendsto_nhds_unique (tendstoQParam hdegImpl) hF⟩

end UpperHalfPlaneMatrixGroupsTheory_2
