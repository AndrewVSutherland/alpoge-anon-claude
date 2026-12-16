import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition

noncomputable section

open Metric Set Complex
open scoped ContDiff

namespace Arithmetic.Hyperbolic.DetUpdateRowSmulDetUpdateRowSumTheory

private lemma fderivIdentity_14 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ)
    (y v : E) (t : ℝ) : fderivInProof f y (t • v) = t ^ 2 * fderivInProof f y v := by
  unfold fderivInProof
  have h : (I • (t • v) : E) = t • (I • v) := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, mul_comm]
  rw [h]
  simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

private lemma fderivNonneg_5 {n : ℕ} {c : ℝ} (hc : 0 < c) {f : Space n → ℝ}
    {y : Space n} (hd : MatrixDetCondition_11 c f y) (v : Space n) : 0 ≤ fderivInProof f y v := by
  by_contra hneg
  push Not at hneg
  set L := fderivInProof f y v with hLdef
  have hvImpl : v ≠ 0 := by
    rintro rfl
    simp [L, fderivInProof] at hneg
  obtain ⟨j₀, hMulLeAdd⟩ : ∃ j, v j ≠ 0 := by
    by_contra h
    push Not at h
    exact hvImpl (funext h)
  set S₀ := ∑ j ∈ Finset.univ.erase j₀, fderivInProof f y ((1 : Matrix (Fin n) (Fin n) ℂ) j)
  set a := ‖v j₀‖ ^ 2 with mvPowerSeriesSlice
  have ha : 0 < a := by positivity
  have hL' : 0 < -L := by linarith
  set T : ℝ := 2 / (c * a) + (|S₀| + n + 1) / (-L) + 1 with hT
  have hA : 0 ≤ 2 / (c * a) := by positivity
  have hB : 0 ≤ (|S₀| + n + 1) / (-L) := by positivity
  have hT0Impl : 0 ≤ T := by linarith
  set t := Real.sqrt T
  have ht2Impl : t ^ 2 = T := Real.sq_sqrt hT0Impl
  set M : Matrix (Fin n) (Fin n) ℂ := (1 : Matrix (Fin n) (Fin n) ℂ).updateRow j₀ ((t : ℂ) • v)
  have hdetImpl : M.det = t * v j₀ := by
    have hv' : (∑ k, v k • (1 : Matrix (Fin n) (Fin n) ℂ) k) = v := by
      ext i
      simp [Matrix.one_apply, Finset.sum_apply]
    simp only [M]
    rw [Matrix.det_updateRow_smul]
    conv_lhs => rw [← hv']
    rw [Matrix.det_updateRow_sum]
    simp
  have hsum : ∑ j, fderivInProof f y (M j) = t ^ 2 * L + S₀ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have h1 : M j₀ = (t : ℂ) • v := by simp [M]
    have h2 : ∀ j ∈ Finset.univ.erase j₀, M j = (1 : Matrix (Fin n) (Fin n) ℂ) j := by
      intro j hj
      simp [M, Matrix.updateRow_ne (Finset.ne_of_mem_erase hj)]
    rw [Finset.sum_congr rfl (fun j hj => by rw [h2 j hj]), h1]
    have h3 : ((t : ℂ) • v) = t • v := by
      ext i
      simp
    rw [h3, fderivIdentity_14]
  have hbig : 1 < c * ‖M.det‖ ^ 2 := by
    rw [hdetImpl, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, ht2Impl, ← mvPowerSeriesSlice]
    have h2 : 2 / (c * a) * (c * a) = 2 := by field_simp
    have hca : 0 < c * a := by positivity
    have : 2 / (c * a) * (c * a) ≤ T * (c * a) := mul_le_mul_of_nonneg_right (by linarith) hca.le
    nlinarith
  have hgeImpl := hd M hbig
  rw [hsum, ht2Impl] at hgeImpl
  have hAddOrderOfEqN : T * L ≤ -(|S₀| + n + 1) := by
    have h4 := mul_le_mul_of_nonneg_right (show (|S₀| + n + 1) / (-L) ≤ T by linarith) hL'.le
    rw [div_mul_cancel₀ _ hL'.ne'] at h4
    linarith
  have := le_abs_self S₀
  linarith

theorem fderivNonneg_2 (hP : SpaceIsOpenCondition_4) {n : ℕ} {Ω : Set (Space n)} {w : Space n → ℝ} {c : ℝ}
    (mvPowerSeriesPderiv : IsOpen Ω) (hw : ExpCondition Ω w) (hc : 0 < c) (hd : SpaceContDiffCondition_2 Ω c w) : ExpConditionClosedBallCondition Ω w := by
  refine (hP n Ω w mvPowerSeriesPderiv hw).1 ?_
  intro y hy ψ hψ hmax v
  exact fderivNonneg_5 hc (hd y hy ψ hψ hmax) v

end Arithmetic.Hyperbolic.DetUpdateRowSmulDetUpdateRowSumTheory
