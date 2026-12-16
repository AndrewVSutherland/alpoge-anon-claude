import Mathlib
import P.EllipticTranscendence.PeriodLattices.Hyp
import P.EllipticTranscendence.PeriodLattices.EqZeroOrPosAbsurd
import P.EllipticTranscendence.PeriodLattices.OneMemStrictPeriodsSLDiscriminant
import P.EllipticTranscendence.PeriodLattices.ArithmeticAbelianHeights
import P.EllipticTranscendence.PeriodLattices.MatrixMvPolynomial
import P.EllipticTranscendence.PeriodLattices.SubgroupConditionSubgroup

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

theorem powEqMul_81 (a b c d x y u v : ℝ) (hreImpl : a * x + b = c * (u * x - v * y) + d * u)
    (himImpl : a * y = c * (u * y + v * x) + d * v) :
    v * ((c * x + d) ^ 2 + (c * y) ^ 2) = (a * d - b * c) * y := by
  linear_combination (-(c * x + d)) * himImpl + (c * y) * hreImpl

theorem oneBound_352 {c : ℝ} (h : ∃ m : ℤ, c = m) (hc : c ≠ 0) : 1 ≤ |c| := by
  obtain ⟨m, rfl⟩ := h
  have hm : m ≠ 0 := by exact_mod_cast hc
  have h1 : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
  have h2 : ((1 : ℤ) : ℝ) ≤ ((|m| : ℤ) : ℝ) := by exact_mod_cast h1
  simpa [Int.cast_abs] using h2

theorem measureMatrix (a b c d x y u v : ℝ) (ha : ∃ m : ℤ, a = m) (hb : ∃ m : ℤ, b = m)
    (hc : ∃ m : ℤ, c = m) (hd : ∃ m : ℤ, d = m) (hN : 0 < a * d - b * c)
    (hx : |x| ≤ 1 / 2) (hu : |u| ≤ 1 / 2) (hy : 4 / 5 ≤ y) (hvImpl : 4 / 5 ≤ v)
    (hreImpl : a * x + b = c * (u * x - v * y) + d * u)
    (himImpl : a * y = c * (u * y + v * x) + d * v) :
    |a| ≤ 10 * (a * d - b * c) ^ 2 ∧ |b| ≤ 10 * (a * d - b * c) ^ 2 ∧
      |c| ≤ 10 * (a * d - b * c) ^ 2 ∧ |d| ≤ 10 * (a * d - b * c) ^ 2 := by
  have hN1 : 1 ≤ a * d - b * c := by
    obtain ⟨measureInProof_2, rfl⟩ := ha
    obtain ⟨submoduleInProof_8, rfl⟩ := hb
    obtain ⟨matrixInProof_8, rfl⟩ := hc
    obtain ⟨minpolyIdentity, rfl⟩ := hd
    have e : (measureInProof_2 : ℝ) * minpolyIdentity - submoduleInProof_8 * matrixInProof_8 = ((measureInProof_2 * minpolyIdentity - submoduleInProof_8 * matrixInProof_8 : ℤ) : ℝ) := by push_cast; ring
    rw [e] at hN ⊢
    have h0 : (0 : ℤ) < measureInProof_2 * minpolyIdentity - submoduleInProof_8 * matrixInProof_8 := by exact_mod_cast hN
    have h1 : (1 : ℤ) ≤ measureInProof_2 * minpolyIdentity - submoduleInProof_8 * matrixInProof_8 := h0
    exact_mod_cast h1
  have hy0 : 0 < y := by linarith
  have hv0Impl : 0 < v := by linarith
  have K1 := powEqMul_81 a b c d x y u v hreImpl himImpl
  have K2 := powEqMul_81 d (-b) (-c) a u v x y (by linear_combination -hreImpl) (by linear_combination -himImpl)
  generalize hXIdentity_2 : a * d - b * c = N at *
  have hNN : N ≤ N ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hN1 hN.le
    rw [mul_one] at h; rw [sq]; exact h
  have IntermediateFieldIsAlgebraic_2 : y * ((a - c * u) ^ 2 + (c * v) ^ 2) = N * v := by
    have e : d * a - -b * -c = N := by rw [← hXIdentity_2]; ring
    rw [← e, ← K2]; ring
  by_cases hc0 : c = 0
  · subst hc0
    have hN' : N = a * d := by rw [← hXIdentity_2]; ring
    have ha0 : a ≠ 0 := by intro h; rw [h, zero_mul] at hN'; linarith
    have hd0Impl : d ≠ 0 := by intro h; rw [h, mul_zero] at hN'; linarith
    have ha1Impl := oneBound_352 ha ha0
    have hd1Impl := oneBound_352 hd hd0Impl
    have hMulEqAbsMul_2 : |a| * |d| = N := by rw [← abs_mul, ← hN']; exact abs_of_pos hN
    have haN : |a| ≤ N := by
      have := le_mul_of_one_le_right (abs_nonneg a) hd1Impl; linarith only [this, hMulEqAbsMul_2]
    have hDLeN : |d| ≤ N := by
      have := le_mul_of_one_le_left (abs_nonneg d) ha1Impl; linarith only [this, hMulEqAbsMul_2]
    have hb' : b = d * u - a * x := by linarith
    have isIntegralAdjoin_72 : |b| ≤ N := by
      rw [hb']
      calc |d * u - a * x| ≤ |d * u| + |a * x| := abs_sub _ _
        _ = |d| * |u| + |a| * |x| := by rw [abs_mul, abs_mul]
        _ ≤ |d| * (1 / 2) + |a| * (1 / 2) := by gcongr
        _ ≤ N := by linarith only [haN, hDLeN]
    refine ⟨by linarith only [haN, hNN, hN1], by linarith only [isIntegralAdjoin_72, hNN, hN1], ?_,
      by linarith only [hDLeN, hNN, hN1]⟩
    simp only [abs_zero]; positivity
  · have hc1 := oneBound_352 hc hc0
    have hc2Impl : 1 ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact one_le_mul_of_one_le_of_one_le hc1 hc1
    have hcc : |c| ≤ c ^ 2 := by
      rw [← sq_abs, sq]; exact le_mul_of_one_le_left (abs_nonneg c) hc1
    have A1 : v * c ^ 2 * y * y ≤ N * y := by
      have e : v * c ^ 2 * y * y = N * y - v * (c * x + d) ^ 2 := by rw [← K1]; ring
      have := mul_nonneg hv0Impl.le (sq_nonneg (c * x + d))
      linarith only [e, this]
    have A2 : v * c ^ 2 * y ≤ N := le_of_mul_le_mul_right A1 hy0
    have hyv : y * v ≤ N := by
      have h := mul_le_mul_of_nonneg_left hc2Impl (mul_pos hy0 hv0Impl).le
      have e : y * v * c ^ 2 = v * c ^ 2 * y := by ring
      linarith only [h, e, A2]
    have hMulEqBy_137 : 16 / 25 ≤ y * v := by
      have h := mul_le_mul hy hvImpl (by norm_num) hy0.le
      linarith only [h]
    have hPowEqBy_436 : c ^ 2 ≤ 2 * N := by
      have h1 := mul_le_mul_of_nonneg_left hMulEqBy_137 (sq_nonneg c)
      have e : c ^ 2 * (y * v) = v * c ^ 2 * y := by ring
      linarith
    have hNBound_4 : 0 ≤ N := by linarith
    have minpolyInProof_4 : y ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hvImpl hy0.le
      linarith
    have hNMembership : v ≤ 5 / 4 * N := by
      have h1 := mul_le_mul_of_nonneg_left hy hv0Impl.le
      linarith
    have e4 : (2 * N) ^ 2 = 4 * N ^ 2 := by ring
    have colIdentityMemValuationSubring : (c * x + d) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : v * (c * x + d) ^ 2 ≤ N * y := by
        have e : v * (c * x + d) ^ 2 = N * y - v * (c * y) ^ 2 := by rw [← K1]; ring
        have := mul_nonneg hv0Impl.le (sq_nonneg (c * y))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hvImpl (sq_nonneg (c * x + d))
      have h2 := mul_le_mul_of_nonneg_left minpolyInProof_4 hNBound_4
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [e4]; have := sq_nonneg N; linarith
    have BinaryPolynomialImpl : (a - c * u) ^ 2 ≤ (2 * N) ^ 2 := by
      have h0 : y * (a - c * u) ^ 2 ≤ N * v := by
        have e : y * (a - c * u) ^ 2 = N * v - y * (c * v) ^ 2 := by rw [← IntermediateFieldIsAlgebraic_2]; ring
        have := mul_nonneg hy0.le (sq_nonneg (c * v))
        linarith
      have h1 := mul_le_mul_of_nonneg_right hy (sq_nonneg (a - c * u))
      have h2 := mul_le_mul_of_nonneg_left hNMembership hNBound_4
      have e : N * (5 / 4 * N) = 5 / 4 * N ^ 2 := by ring
      rw [e4]; have := sq_nonneg N; linarith
    have inlInr : 0 ≤ 2 * N := by linarith
    have IsNoetherianRingIsAlgebraicCondition : |c * x + d| ≤ 2 * N := by
      have := sq_le_sq.mp colIdentityMemValuationSubring; rwa [abs_of_nonneg inlInr] at this
    have valuationSubringInProof_4 : |a - c * u| ≤ 2 * N := by
      have := sq_le_sq.mp BinaryPolynomialImpl; rwa [abs_of_nonneg inlInr] at this
    have hDLeN : |d| ≤ 3 * N := by
      have e : d = (c * x + d) - c * x := by ring
      calc |d| = |(c * x + d) - c * x| := by rw [← e]
        _ ≤ |c * x + d| + |c * x| := abs_sub _ _
        _ = |c * x + d| + |c| * |x| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hPowEqBy_436]
    have haN : |a| ≤ 3 * N := by
      have e : a = (a - c * u) + c * u := by ring
      calc |a| = |(a - c * u) + c * u| := by rw [← e]
        _ ≤ |a - c * u| + |c * u| := abs_add_le _ _
        _ = |a - c * u| + |c| * |u| := by rw [abs_mul]
        _ ≤ 2 * N + |c| * (1 / 2) := by gcongr
        _ ≤ 3 * N := by linarith only [hcc, hPowEqBy_436]
    have isIntegralAdjoin_72 : |b| ≤ 10 * N ^ 2 := by
      have e : b * c = a * d - N := by rw [← hXIdentity_2]; ring
      have h1 : |b| ≤ |b| * |c| := le_mul_of_one_le_right (abs_nonneg b) hc1
      have h2 : |b| * |c| = |a * d - N| := by rw [← abs_mul, e]
      have h3 : |a * d - N| ≤ |a| * |d| + N := by
        calc |a * d - N| ≤ |a * d| + |N| := abs_sub _ _
          _ = |a| * |d| + N := by rw [abs_mul, abs_of_pos hN]
      have h4 : |a| * |d| ≤ 3 * N * (3 * N) := by
        apply mul_le_mul haN hDLeN (abs_nonneg _); linarith only [hN1]
      have intermediateFieldIndepConditionMap : 3 * N * (3 * N) = 9 * N ^ 2 := by ring
      linarith only [h1, h2, h3, h4, intermediateFieldIndepConditionMap, hNN]
    refine ⟨by linarith only [haN, hNN, hN1], isIntegralAdjoin_72, by linarith only [hcc, hPowEqBy_436, hNN, hN1],
      by linarith only [hDLeN, hNN, hN1]⟩

theorem detBound_9 (g : Matrix (Fin 2) (Fin 2) ℝ) (z w : ℂ) (hint : ∀ r s : Fin 2, ∃ m : ℤ, g r s = m)
    (hdetImpl : 0 < g.det) (hzr : |z.re| ≤ 1 / 2) (hzi : Real.sqrt 3 / 2 ≤ z.im) (hwr : |w.re| ≤ 1 / 2)
    (hwi : Real.sqrt 3 / 2 ≤ w.im)
    (heq : ((g 0 0 : ℝ) : ℂ) * z + ((g 0 1 : ℝ) : ℂ) = w * (((g 1 0 : ℝ) : ℂ) * z + ((g 1 1 : ℝ) : ℂ)))
    (r s : Fin 2) : |g r s| ≤ 10 * g.det ^ 2 := by
  have hSqrtEqBy_10 : (8 / 5 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (8 / 5 : ℝ) = Real.sqrt ((8 / 5) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hy : 4 / 5 ≤ z.im := by linarith
  have hvImpl : 4 / 5 ≤ w.im := by linarith
  have hreImpl : g 0 0 * z.re + g 0 1 = g 1 0 * (w.re * z.re - w.im * z.im) + g 1 1 * w.re := by
    have := congrArg Complex.re heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have himImpl : g 0 0 * z.im = g 1 0 * (w.re * z.im + w.im * z.re) + g 1 1 * w.im := by
    have := congrArg Complex.im heq
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.add_im, Complex.mul_im] at this
    linear_combination this
  have hdet' : g.det = g 0 0 * g 1 1 - g 0 1 * g 1 0 := Matrix.det_fin_two g
  rw [hdet'] at hdetImpl ⊢
  obtain ⟨h1, h2, h3, h4⟩ := measureMatrix (g 0 0) (g 0 1) (g 1 0) (g 1 1) z.re z.im w.re w.im
    (hint 0 0) (hint 0 1) (hint 1 0) (hint 1 1) hdetImpl hzr hwr hy hvImpl hreImpl himImpl
  fin_cases r <;> fin_cases s
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem detBound_12 : UnlikelyIntersections.Z.ArithmeticActionSpanBoundCondition :=
  ⟨10, fun g z w hint hdetImpl hzr hzi hwr hwi heq r s => detBound_9 g z w hint hdetImpl hzr hzi hwr hwi heq r s⟩

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

open Filter

theorem existsFilterHyperfilter {β : Type} [Finite β] (P : ℕ → β → Prop) (h : ∀ᶠ m in hyp, ∃ b, P m b) :
    ∃ b, ∀ᶠ m in hyp, P m b := by
  have h' : ∀ᶠ m in ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      ∃ b ∈ (Set.univ : Set β), P m b := by
    filter_upwards [h] with m hm
    obtain ⟨b, hb⟩ := hm
    exact ⟨b, Set.mem_univ _, hb⟩
  obtain ⟨b, -, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (f := Filter.hyperfilter ℕ)
    (P := fun b m => P m b) Set.finite_univ).1 h'
  exact ⟨b, hb⟩

theorem discriminantInProof_4 (y : ℂ) : JInvariantUnlikelyIntersections.DiscriminantCondition 1 y y := by
  obtain ⟨τ, rfl⟩ := JInvariantUnlikelyIntersections.J.symOfApply y
  exact ⟨τ, τ, by simp, rfl, rfl⟩

theorem discriminantIdentity_6 (τ : UpperHalfPlane) : UnlikelyIntersections.upperHalfPlaneOfComplex (τ : ℂ) = JInvariantUnlikelyIntersections.discriminantInProof τ := by
  have h : 0 < (τ : ℂ).im := τ.im_pos
  unfold UnlikelyIntersections.upperHalfPlaneOfComplex
  rw [dif_pos h]

theorem discriminantIdentity_2 {z : ℂ} (hz : 0 < z.im) : UnlikelyIntersections.upperHalfPlaneOfComplex z = JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex z := by
  have e : z = ((UpperHalfPlane.mk z hz : UpperHalfPlane) : ℂ) := rfl
  rw [e, discriminantIdentity_6, JInvariantUnlikelyIntersections.unfoldUpperHalfPlaneEq]

theorem normEqY (y : ℂ) :
    ∃ z : ℂ, 0 < z.im ∧ |z.re| ≤ 1 / 2 ∧ 1 ≤ ‖z‖ ∧ UnlikelyIntersections.upperHalfPlaneOfComplex z = y := by
  obtain ⟨τ, rfl⟩ := JInvariantUnlikelyIntersections.J.symOfApply y
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  refine ⟨((γ • τ : UpperHalfPlane) : ℂ), (γ • τ).im_pos, hγ.2, ?_, ?_⟩
  · have h1 : 1 ≤ Complex.normSq ((γ • τ : UpperHalfPlane) : ℂ) := hγ.1
    have h2 := Complex.sq_norm ((γ • τ : UpperHalfPlane) : ℂ)
    by_contra hlt
    rw [not_le] at hlt
    have h3 := norm_nonneg ((γ • τ : UpperHalfPlane) : ℂ)
    nlinarith
  · rw [discriminantIdentity_6]
    exact (JInvariantUnlikelyIntersections.J.mulIdentityOfReal.2.1 γ τ).1

theorem sqrtBound_34 {z : ℂ} (hz : 0 < z.im) (hr : |z.re| ≤ 1 / 2) (hn : 1 ≤ ‖z‖) :
    Real.sqrt 3 / 2 ≤ z.im := by
  have h1 : 1 ≤ z.re ^ 2 + z.im ^ 2 := by
    have h := Complex.sq_norm z
    rw [Complex.normSq_apply] at h
    nlinarith [norm_nonneg z]
  have h2 : z.re ^ 2 ≤ 1 / 4 := by
    have h := sq_abs z.re
    nlinarith [abs_nonneg z.re]
  have h3 : (3 : ℝ) ≤ (2 * z.im) ^ 2 := by nlinarith
  have h4 : Real.sqrt 3 ≤ 2 * z.im := by
    calc Real.sqrt 3 ≤ Real.sqrt ((2 * z.im) ^ 2) := Real.sqrt_le_sqrt h3
      _ = 2 * z.im := Real.sqrt_sq (by linarith)
  linarith

theorem valueNeZero_311 (g : Matrix (Fin 2) (Fin 2) ℤ) (z : ℂ) (hz : 0 < z.im) (hp : JInvariantUnlikelyIntersections.J.SubgroupCondition g)
    (hm : JInvariantUnlikelyIntersections.DetCondition g z z) (h2 : 2 ≤ g.det) : g 1 0 ≠ 0 := by
  intro h0
  obtain ⟨-, heq⟩ := hm
  rw [h0] at heq
  have himImpl := congrArg Complex.im heq
  have hreImpl := congrArg Complex.re heq
  simp only [Int.cast_zero, zero_mul, zero_add, Complex.add_im, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im, Complex.add_re, Complex.mul_re] at himImpl hreImpl
  have sumBound : ((g 0 0 : ℤ) : ℝ) = ((g 1 1 : ℤ) : ℝ) := by
    have h : (((g 0 0 : ℤ) : ℝ) - ((g 1 1 : ℤ) : ℝ)) * z.im = 0 := by linarith
    rcases mul_eq_zero.1 h with h | h
    · linarith
    · exact absurd h hz.ne'
  have hHdet : g 0 0 = g 1 1 := by exact_mod_cast sumBound
  have hb : g 0 1 = 0 := by
    have h : ((g 0 1 : ℤ) : ℝ) = 0 := by rw [sumBound] at hreImpl; linarith
    exact_mod_cast h
  have hdetImpl : g.det = g 0 0 * g 0 0 := by rw [Matrix.det_fin_two, h0, hb, ← hHdet]; ring
  have hu := hp (g 0 0) (fun i j => by
    fin_cases i <;> fin_cases j <;> simp [h0, hb, hHdet])
  rcases Int.isUnit_iff.1 hu with h | h <;> rw [hdetImpl, h] at h2 <;> norm_num at h2

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

noncomputable section

def AlgebraicIndependentIsAlgebraic_5 (c κ : ℝ) : Prop :=
  ∀ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t → ∀ m : ℕ,
    (∀ (x y : ℂ) (N : ℕ), IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x → IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y →
        (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x).natDegree ≤ m → (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y).natDegree ≤ m →
          ¬ JInvariantUnlikelyIntersections.IsCMImpl x → JInvariantUnlikelyIntersections.DiscriminantCondition N x y → (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ)) ∧
      ∀ x : ℂ, IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x → (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) x).natDegree ≤ m →
        JInvariantUnlikelyIntersections.IsCMImpl x → ∃ N : ℕ, 2 ≤ N ∧ (N : ℝ) ≤ c * (m : ℝ) ^ (2 * κ) ∧ JInvariantUnlikelyIntersections.DiscriminantCondition N x x

theorem biUnionFiniteIcc (c κ : ℝ) (hb : IntermediateFieldFiniteDimensional_10 c κ) (m : ℕ) : (JInvariantUnlikelyIntersections.C.isCMAlgebraicClosure m).Finite := by
  obtain ⟨hκ, hc, hF⟩ := hb
  refine (Set.Finite.biUnion (Set.finite_Icc 2 ⌊c * (m : ℝ) ^ κ⌋₊)
    fun N hN => JInvariantUnlikelyIntersections.C.polynomialEval_7 N hN.1).subset ?_
  rintro x ⟨hcmImpl, hq, hdegImpl⟩
  have hint : IsIntegral ℚ x := (mem_algebraicClosure_iff.1 hq).isIntegral
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hint
  obtain ⟨N, hN2, hNle, hrel⟩ := (hF (IntermediateField.adjoin ℚ {x}) inferInstance).2 x
    (IntermediateField.mem_adjoin_simple_self ℚ x) hcmImpl
  rw [IntermediateField.adjoin.finrank hint] at hNle
  have hle : (N : ℝ) ≤ c * (m : ℝ) ^ κ := hNle.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hdegImpl)
      (by linarith)) (by linarith))
  exact Set.mem_biUnion ⟨hN2, Nat.le_floor hle⟩ hrel

open Polynomial IntermediateField in
theorem addGtHyNPos_2 (c κ : ℝ) (hb : IntermediateFieldFiniteDimensional_10 c κ) : AlgebraicIndependentIsAlgebraic_5 c κ := by
  have hG0Impl := JInvariantUnlikelyIntersections.C.arootsInProof
  have complexInProof_24 := JInvariantUnlikelyIntersections.G.addGt_6
  have hHyNPosIdentity := JInvariantUnlikelyIntersections.J.hyNPos
  have hC3 := JInvariantUnlikelyIntersections.C.addGt_8
  have submoduleMatrix_21 := JInvariantUnlikelyIntersections.C.mvPolynomialInProof_142
  have hOfFun := JInvariantUnlikelyIntersections.C.polynomialEvalAddGt
  obtain ⟨hκ, hc, hF⟩ := hb
  intro r t ht m
  refine ⟨?_, ?_⟩
  · intro x y N hxa hya hdx hdy isCM_5 hmodImpl
    classical
    have hfin := biUnionFiniteIcc c κ ⟨hκ, hc, hF⟩ m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact isCM_5 (JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.isCM hG0Impl complexInProof_24 hHyNPosIdentity c' x hc'.1
        (JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd hmodImpl (JInvariantUnlikelyIntersections.notImPosUpperHalfPlane _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := hC3 N hN
    have hxy := (hΨ x y).1 hmodImpl
    obtain ⟨a, x', y', hEvalNeAevalEqEval, hSubEqValuation, hValuationSubringEqLeOfLt, hP⟩ := submoduleMatrix_21 r t ht m x y hxa hya hdx hdy b hbx
    have discriminantInProof_6 : JInvariantUnlikelyIntersections.DiscriminantCondition N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.mvPolynomialInProof_209 (Ψ j)) (by
        rw [JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6]
        simpa using hxy j)
      rw [JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.mvPolynomialEqEval_6] at h1
      simpa using h1
    have hIsCMEqBy : ¬ JInvariantUnlikelyIntersections.IsCMImpl (x' : ℂ) := by
      intro hcmImpl
      apply hEvalNeAevalEqEval
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨hcmImpl, x'.2, hSubEqValuation⟩
    have hix := JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 (x' : ℂ) x'.2
    have hOneDivPosIdentity := JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional hOneDivPosIdentity
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) hIsCMEqBy discriminantInProof_6
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank hOneDivPosIdentity]
      exact Nat.mul_le_mul hSubEqValuation hValuationSubringEqLeOfLt
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.powIdentity_394]
    refine JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.powBoundInProof_624 hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx hcmImpl
    obtain ⟨inlInr_2, inlInr, hm0⟩ := (hHyNPosIdentity x).1 hcmImpl
    have hAlgebraicClosureEqInlInr : x ∈ algebraicClosure ℚ ℂ := hOfFun inlInr_2 inlInr x hm0
    have hDLtQ := JInvariantUnlikelyIntersections.C.isAlgebraicIntermediateField_4 submoduleMatrix_21 r t ht m x hAlgebraicClosureEqInlInr hdx
    have hix := JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.isIntegralInProof_37 x hAlgebraicClosureEqInlInr
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, hMulIdentityEqSqrt, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) hcmImpl
    refine ⟨N, hN2, hMulIdentityEqSqrt.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have hd1Impl : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hd1Impl.trans hDLtQ
    refine (JInvariantUnlikelyIntersections.C.MaxSynthPendingDepthToValuationTheory.powBoundInProof_624 (M := (m : ℝ)) hc hκ (by exact_mod_cast hd1Impl)
      (by exact_mod_cast hDLtQ)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith))
      (by linarith)

end

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

noncomputable section

theorem algebraicIndependentMemIsAlgebraic (S : Finset ℂ) : ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧
    (∀ i, t i ∈ S) ∧ ∀ s ∈ S, IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) s := by
  obtain ⟨u, -, hu⟩ := exists_maximal_algebraicIndependent (R := ℚ) (∅ : Set ℂ) (S : Set ℂ)
    (Set.empty_subset _) (by
      unfold AlgebraicIndepOn
      exact (algebraicIndependent_empty_iff ℚ ℂ).2 (algebraMap ℚ ℂ).injective)
  have hPMemS : u ⊆ S := hu.prop.2
  have hui : AlgebraicIndepOn ℚ id u := hu.prop.1
  have hfin : u.Finite := (S.finite_toSet).subset hPMemS
  obtain ⟨r, ⟨e⟩⟩ : ∃ r : ℕ, Nonempty (u ≃ Fin r) := by
    have := hfin.fintype
    exact ⟨_, ⟨Fintype.equivFin u⟩⟩
  let t : Fin r → ℂ := fun i => (e.symm i : ℂ)
  have hr : Set.range t = u := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (e.symm i).2
    · intro hy
      exact ⟨e ⟨y, hy⟩, by simp [t]⟩
  have hti : AlgebraicIndependent ℚ t := by
    have h1 : AlgebraicIndependent ℚ (fun i : u => (i : ℂ)) := hui
    exact h1.comp e.symm e.symm.injective
  refine ⟨r, t, hti, fun i => hPMemS (e.symm i).2, fun s hs => ?_⟩
  have elimInProof_170 : JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t = IntermediateField.adjoin ℚ u := by
    unfold JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8
    rw [hr]
  by_cases hsuImpl : s ∈ u
  · have hmem : s ∈ JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t := by
      rw [elimInProof_170]
      exact IntermediateField.subset_adjoin ℚ u hsuImpl
    exact isAlgebraic_algebraMap (⟨s, hmem⟩ : JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t)
  · by_contra hna
    have htrImpl : Transcendental (Algebra.adjoin ℚ (id '' u)) (id s) := by
      rw [Set.image_id]
      intro halg
      apply hna
      rw [elimInProof_170]
      exact (IntermediateField.isAlgebraic_adjoin_iff).2 halg
    have hinsImpl := hui.insert htrImpl
    have hle := hu.2 ⟨hinsImpl, Set.insert_subset (Finset.mem_coe.2 hs) hPMemS⟩ (Set.subset_insert s u)
    exact hsuImpl (hle (Set.mem_insert s u))

theorem isAlgebraicLeFinrank (K0 : IntermediateField ℚ ℂ) (hK0 : K0.FG) :
    ∃ (r : ℕ) (t : Fin r → ℂ), AlgebraicIndependent ℚ t ∧ ∃ e : ℕ, 1 ≤ e ∧
      ∀ (L : IntermediateField K0 ℂ), FiniteDimensional K0 L → ∀ y ∈ L,
        IsAlgebraic (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y ∧
          (minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y).natDegree ≤ e * Module.finrank K0 L := by
  obtain ⟨S, hS⟩ := hK0
  obtain ⟨r, t, ht, htS, halg⟩ := algebraicIndependentMemIsAlgebraic S
  subst hS
  refine ⟨r, t, ht, ?_⟩
  have tagInProof_11 : JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t ≤ IntermediateField.adjoin ℚ (S : Set ℂ) := by
    unfold JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin ℚ _ (htS i)
  have hFiniteDimensionalEqBy_3 : FiniteDimensional (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) (IntermediateField.extendScalars tagInProof_11) := by
    rw [IntermediateField.extendScalars_adjoin tagInProof_11]
    exact IntermediateField.finiteDimensional_adjoin (fun s hs => (halg s hs).isIntegral)
  set K0 := IntermediateField.adjoin ℚ (S : Set ℂ) with spaceDetIdentity
  refine ⟨IntermediateField.relfinrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K0, ?_, ?_⟩
  · rw [IntermediateField.relfinrank_eq_finrank_of_le tagInProof_11]
    exact Module.finrank_pos
  intro L hL y hy
  let L' : IntermediateField ℚ ℂ := L.restrictScalars ℚ
  have hKL : K0 ≤ L' := fun k hk => L.algebraMap_mem (⟨k, hk⟩ : K0)
  have fIdentity : IntermediateField.extendScalars hKL = L := by
    ext z; exact Iff.rfl
  have hIntermediateFieldEqFinrank : IntermediateField.relfinrank K0 L' = Module.finrank K0 L := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le hKL, fIdentity]
  have hmul := IntermediateField.relfinrank_mul_relfinrank tagInProof_11 hKL
  rw [hIntermediateFieldEqFinrank] at hmul
  have hSubmoduleLeM : JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t ≤ L' := tagInProof_11.trans hKL
  set B := IntermediateField.extendScalars hSubmoduleLeM with hBdefImpl
  have hB : Module.finrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) B =
      IntermediateField.relfinrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K0 * Module.finrank K0 L := by
    rw [hmul, IntermediateField.relfinrank_eq_finrank_of_le hSubmoduleLeM]
  have hNormEqLtOfLeOfLt_3 : 0 < IntermediateField.relfinrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) K0 := by
    rw [IntermediateField.relfinrank_eq_finrank_of_le tagInProof_11]
    exact Module.finrank_pos
  have hpos : 0 < Module.finrank (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) B := by
    rw [hB]; exact Nat.mul_pos hNormEqLtOfLeOfLt_3 Module.finrank_pos
  have hFiniteDimensionalEqFiniteOfFinrank : FiniteDimensional (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) B := Module.finite_of_finrank_pos hpos
  have hyBImpl : y ∈ B := hy
  let ofApplyExtIffEq : B := ⟨y, hyBImpl⟩
  have hint : IsIntegral (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ofApplyExtIffEq := IsIntegral.of_finite _ _
  have hminImpl : minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) y = minpoly (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) ofApplyExtIffEq :=
    minpoly.algebraMap_eq (algebraMap B ℂ).injective ofApplyExtIffEq
  refine ⟨?_, ?_⟩
  · have h2 : IsIntegral (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) (algebraMap B ℂ ofApplyExtIffEq) := hint.algebraMap
    exact h2.isAlgebraic
  · haveI : Module.Free (JInvariantUnlikelyIntersections.C.intermediateFieldInProof_8 t) B := Module.Free.of_divisionRing _ _
    rw [hminImpl, ← hB]
    exact minpoly.natDegree_le ofApplyExtIffEq

end

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

noncomputable section

theorem injectiveToRingHomEq {K E E' : Type} [Field K] [Field E] [Field E'] [Algebra K E] [Algebra K E']
    (f : E →ₐ[K] E') (s : Set E) : UnlikelyIntersections.setTrdeg K (f '' s) = UnlikelyIntersections.setTrdeg K s := by
  have hinj : Function.Injective f := f.toRingHom.injective
  apply le_antisymm
  · unfold UnlikelyIntersections.setTrdeg
    obtain ⟨I', hHI_2, hI', hSubIffMvPolynomial⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E').eRk (f '' s)))
    have heq : f '' (f ⁻¹' I' ∩ s) = I' := by
      apply le_antisymm
      · rintro _ ⟨x, ⟨hx, -⟩, rfl⟩; exact hx
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := hHI_2 hy
        exact ⟨x, ⟨hy, hx⟩, rfl⟩
    refine Matroid.le_eRk_iff.2 ⟨f ⁻¹' I' ∩ s, Set.inter_subset_right, ?_, ?_⟩
    · rw [AlgebraicIndependent.matroid_indep_iff] at hI' ⊢
      rw [← heq] at hI'
      have h1 := (algebraicIndependent_image hinj.injOn).2 hI'
      exact AlgebraicIndependent.of_comp f h1
    · rw [← hSubIffMvPolynomial]
      calc (f ⁻¹' I' ∩ s).encard = (f '' (f ⁻¹' I' ∩ s)).encard := (hinj.encard_image _).symm
        _ = I'.encard := by rw [heq]
  · unfold UnlikelyIntersections.setTrdeg
    obtain ⟨I, hIs, hI, hIc⟩ :=
      Matroid.le_eRk_iff.1 (le_refl ((AlgebraicIndependent.matroid K E).eRk s))
    refine Matroid.le_eRk_iff.2 ⟨f '' I, Set.image_mono hIs, ?_, by rw [hinj.encard_image, hIc]⟩
    rw [AlgebraicIndependent.matroid_indep_iff] at hI ⊢
    have h1 : AlgebraicIndependent K (fun x : I => f (x : E)) := hI.map' hinj
    exact (algebraicIndependent_image hinj.injOn).1 h1

def dualNumber_30 (σ : ℕ → ℂ →+* ℂ) : DualNumberInProof ℂ →+* DualNumberInProof ℂ where
  toFun := Filter.Germ.map' (fun f m => σ m (f m)) (by
    intro f g h
    filter_upwards [h] with m hm
    simp [hm])
  map_one' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_one)
  map_mul' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_mul (u m) (v m))
  map_zero' := congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_zero)
  map_add' := fun u v => Filter.Germ.inductionOn₂ u v fun u v =>
    congrArg Filter.Germ.ofFun (funext fun m => (σ m).map_add (u m) (v m))

theorem dualNumberEqFilter (σ : ℕ → ℂ →+* ℂ) (f : ℕ → ℂ) :
    dualNumber_30 σ (Filter.Germ.ofFun f : DualNumberInProof ℂ) = Filter.Germ.ofFun (fun m => σ m (f m)) := rfl

theorem dualNumberIdentity_11 (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ) (s : Set (DualNumberInProof ℂ)) :
    letIDualNumber K0 (dualNumber_30 (fun m => (σ m).toRingHom) '' s) = letIDualNumber K0 s := by
  letI : Algebra K0 (DualNumberInProof ℂ) := (dualNumber_6.comp (algebraMap K0 ℂ)).toAlgebra
  have hcomm : ∀ k : K0, dualNumber_30 (fun m => (σ m).toRingHom) (algebraMap K0 (DualNumberInProof ℂ) k) =
      algebraMap K0 (DualNumberInProof ℂ) k := by
    intro k
    show dualNumber_30 (fun m => (σ m).toRingHom) (Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)) =
      Filter.Germ.ofFun (fun _ => algebraMap K0 ℂ k)
    rw [dualNumberEqFilter]
    exact congrArg Filter.Germ.ofFun (funext fun m => (σ m).commutes k)
  let Ψ : DualNumberInProof ℂ →ₐ[K0] DualNumberInProof ℂ := { dualNumber_30 (fun m => (σ m).toRingHom) with commutes' := hcomm }
  exact injectiveToRingHomEq Ψ s

theorem rangeEqDualNumber {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    Set.range (dualNumber_8 (fun m i => σ m (x m i))) =
      dualNumber_30 (fun m => (σ m).toRingHom) '' Set.range (dualNumber_8 x) := by
  rw [← Set.range_comp]
  rfl

theorem rangeIdentity_208 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (σ : ℕ → ℂ →ₐ[K0] ℂ)
    (x : ℕ → Fin n → ℂ) :
    letIDualNumber K0 (Set.range (dualNumber_8 (fun m i => σ m (x m i)))) = letIDualNumber K0 (Set.range (dualNumber_8 x)) := by
  rw [rangeEqDualNumber, dualNumberIdentity_11]

end

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

noncomputable section

theorem cardBound_181 {n : ℕ} (y : Fin n → ℂ) (r : ℕ) (h : OfFunCondition_3 y r) :
    ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ DepTauCardDepData p.1 p.2.1 p.2.2 y := by
  classical
  unfold OfFunCondition_3 UnlikelyIntersections.CardIsCMCondition at h
  obtain ⟨T, hT, hi⟩ := h
  let subgroupEquiv_3 : Finset (Fin n) := Finset.univ.filter (fun i => JInvariantUnlikelyIntersections.IsCMImpl (y i))
  have hCm : ∀ i, i ∈ subgroupEquiv_3 ↔ JInvariantUnlikelyIntersections.IsCMImpl (y i) := fun i => by simp [subgroupEquiv_3]
  have hex : ∀ i, ∃ j, ((i ∈ subgroupEquiv_3 ∨ i ∈ T) → j = i) ∧
      (i ∉ subgroupEquiv_3 → j ∈ T ∧ j ∉ subgroupEquiv_3 ∧ ∃ N : ℕ, JInvariantUnlikelyIntersections.DiscriminantCondition N (y j) (y i)) := by
    intro i
    by_cases hc : i ∈ subgroupEquiv_3
    · exact ⟨i, fun _ => rfl, fun h => absurd hc h⟩
    by_cases hiTImpl : i ∈ T
    · exact ⟨i, fun _ => rfl, fun _ => ⟨hiTImpl, hc, 1, discriminantInProof_4 _⟩⟩
    rcases hi i with ⟨c, hcmImpl, hcvImpl⟩ | ⟨j, hj, N, hN⟩
    · exact absurd ((hCm i).2 (by rw [hcvImpl y (Set.mem_singleton y)]; exact hcmImpl)) hc
    · refine ⟨j, fun h => ?_, fun _ => ⟨hj, fun hjc => hc ((hCm i).2 ?_), N,
        hN y (Set.mem_singleton y)⟩⟩
      · rcases h with h | h
        · exact absurd h hc
        · exact absurd h hiTImpl
      · exact (JInvariantUnlikelyIntersections.J.hyNPos_4 N _ _ (hN y (Set.mem_singleton y))).1 ((hCm j).1 hjc)
  choose a ha using hex
  exact ⟨⟨T, subgroupEquiv_3, a⟩, hT, hCm, fun i hi => (ha i).1 (Or.inl hi), fun i hi => (ha i).1 (Or.inr hi),
    fun i hi => (ha i).2 hi⟩

theorem iMemSubgroupEquiv {n : ℕ} {T subgroupEquiv_3 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (h : DepTauCardDepData T subgroupEquiv_3 a y) : (∀ i, a (a i) = a i) ∧ (∀ i, a i ∈ subgroupEquiv_3 → i ∈ subgroupEquiv_3) := by
  obtain ⟨-, hCm, hT, hoff⟩ := h
  refine ⟨fun i => ?_, fun i hai => ?_⟩
  · by_cases hi : i ∈ subgroupEquiv_3
    · rw [hCm i hi, hCm i hi]
    · exact hT _ (hoff i hi).1
  · by_contra hi
    exact (hoff i hi).2.1 hai

theorem mapRingHomInProof {n : ℕ} {T subgroupEquiv_3 : Finset (Fin n)} {a : Fin n → Fin n} {y : Fin n → ℂ}
    (σ : ℂ →+* ℂ) (h : DepTauCardDepData T subgroupEquiv_3 a y) : DepTauCardDepData T subgroupEquiv_3 a (fun i => σ (y i)) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => (h1 i).trans ((UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.countableSubfieldAddGt σ).2 (y i)).symm, h2, h3, fun i hi => ?_⟩
  obtain ⟨ha, hac, N, hN⟩ := h4 i hi
  exact ⟨ha, hac, N, ((UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.countableSubfieldAddGt σ).1 N _ _).2 hN⟩

def idealMvPolynomial_60 {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    Ideal (MvPolynomial (Fin n) K0) where
  carrier := mvPolynomialInProof_339 K0 x
  add_mem' := fun {F G} hF hG => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    have hG' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) G = 0 := hG
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (F + G) = 0
    filter_upwards [hF', hG'] with m h1 h2
    rw [map_add, h1, h2, add_zero]
  zero_mem' := Filter.Eventually.of_forall fun m => map_zero _
  smul_mem' := fun c {F} hF => by
    have hF' : ∀ᶠ m in hyp, MvPolynomial.aeval (x m) F = 0 := hF
    show ∀ᶠ m in hyp, MvPolynomial.aeval (x m) (c * F) = 0
    filter_upwards [hF'] with m h
    rw [map_mul, h, mul_zero]

theorem exists_span_eq_maximalIdeal_card_eq_ringKrullDim {n : ℕ} (K0 : IntermediateField ℚ ℂ) (x : ℕ → Fin n → ℂ) :
    ∃ subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0),
      ∀ F, F ∈ mvPolynomialInProof_339 K0 x ↔ F ∈ Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0)) := by
  obtain ⟨subgroupInProof_8, hMvPolynomialEqZero⟩ := IsNoetherian.noetherian (idealMvPolynomial_60 K0 x)
  refine ⟨subgroupInProof_8, fun F => ?_⟩
  rw [show Ideal.span (subgroupInProof_8 : Set (MvPolynomial (Fin n) K0)) = idealMvPolynomial_60 K0 x from hMvPolynomialEqZero]
  exact Iff.rfl

theorem yMemSubgroup {n : ℕ} {K0 : IntermediateField ℚ ℂ}
    (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0)) (y : Fin n → ℂ)
    (h : ∀ F ∈ subgroupInProof_8, MvPolynomial.aeval y F = 0) : y ∈ UnlikelyIntersections.mvPolynomialEval_6 (mvPolynomialInProof_169 subgroupInProof_8) := by
  intro F hF
  unfold mvPolynomialInProof_169 at hF
  obtain ⟨G, hG, rfl⟩ := Finset.mem_image.1 hF
  rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def]
  exact h G hG

theorem mvPolynomialIdentity_85 {n : ℕ} {K0 : IntermediateField ℚ ℂ} (σ : ℂ →ₐ[K0] ℂ) (y : Fin n → ℂ)
    (F : MvPolynomial (Fin n) K0) :
    MvPolynomial.aeval (fun i => σ (y i)) F = σ (MvPolynomial.aeval y F) :=
  (MvPolynomial.comp_aeval_apply y σ F).symm

theorem sqrtLtD (A : ℝ) : ∃ D : ℝ, ∀ d : ℝ, D < d → A * Real.sqrt d < d := by
  refine ⟨A ^ 2 + 1, fun d hd => ?_⟩
  have hd0Impl : 0 < d := by nlinarith [sq_nonneg A]
  have hs : |A| < Real.sqrt d := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg A) (by linarith)
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0Impl
  calc A * Real.sqrt d ≤ |A| * Real.sqrt d := mul_le_mul_of_nonneg_right (le_abs_self A) hs0.le
    _ < Real.sqrt d * Real.sqrt d := mul_lt_mul_of_pos_right hs hs0
    _ = d := Real.mul_self_sqrt hd0Impl.le

theorem powEqSqrt_2 (c κ e d : ℝ) (_hc : 0 ≤ c) (hκ : 0 < κ) (he : 0 ≤ e) (hd : 0 ≤ d) :
    (10 * (c * (e * d) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) =
      ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e) * Real.sqrt d := by
  have hM : 0 ≤ e * d := mul_nonneg he hd
  have h1 : (c * (e * d) ^ (2 * κ)) ^ 2 = c ^ 2 * (e * d) ^ (4 * κ) := by
    rw [mul_pow, ← Real.rpow_natCast ((e * d) ^ (2 * κ)) 2, ← Real.rpow_mul hM,
      show (2 * κ * ((2 : ℕ) : ℝ)) = 4 * κ by push_cast; ring]
  rw [h1, ← mul_assoc, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _), ← Real.rpow_mul hM,
    show 4 * κ * (1 / (8 * κ)) = 1 / 2 by field_simp; ring, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul he]
  ring

theorem dStrictBound_2 {c κ e : ℝ} (hc : 1 ≤ c) (hκ : 0 < κ) (he : 1 ≤ e) (D : ℝ) :
    ∃ B : ℕ, ∀ d : ℝ, 0 ≤ d → (B : ℝ) < c * (e * d) ^ (2 * κ) → D < d := by
  refine ⟨⌈c * (e * max D 0) ^ (2 * κ)⌉₊, fun d hd h => ?_⟩
  have h1 : c * (e * max D 0) ^ (2 * κ) < c * (e * d) ^ (2 * κ) := lt_of_le_of_lt (Nat.le_ceil _) h
  have h2 : (e * max D 0) ^ (2 * κ) < (e * d) ^ (2 * κ) := lt_of_mul_lt_mul_left h1 (by linarith)
  have h3 : e * max D 0 < e * d :=
    (Real.rpow_lt_rpow_iff (by positivity) (by positivity) (by linarith)).1 h2
  have h4 : max D 0 < d := lt_of_mul_lt_mul_left h3 (by linarith)
  exact lt_of_le_of_lt (le_max_left _ _) h4

end

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

noncomputable section

theorem subgroupEqY {n : ℕ} (K0 : IntermediateField ℚ ℂ) (subgroupInProof_8 : Finset (MvPolynomial (Fin n) K0))
    (T subgroupEquiv_3 : Finset (Fin n)) (a : Fin n → Fin n) (ε subgroupEquiv_28 : ℝ)
    (realInProof_153 : ∀ T' : ℝ, 1 ≤ T' → ∀ (N : Fin n → ℕ) (subringMvPolynomial : Finset (Fin n → ℂ)),
      (∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
        (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ T') ∧
          (∀ i, (g i).det = N i) ∧ UnlikelyIntersections.SubgroupDetCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z) →
      subgroupEquiv_28 * T' ^ ε < (subringMvPolynomial.card : ℝ) →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ z 0 ∈ subringMvPolynomial)
    (y0Impl : Fin n → ℂ) (hfd : FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range y0Impl)))
    (hsh : DepTauCardDepData T subgroupEquiv_3 a y0Impl) (hMvPolynomialEqZero : ∀ F ∈ subgroupInProof_8, MvPolynomial.aeval y0Impl F = 0)
    (ValuationSubringRelativeInequality : Fin n → ℕ) (X : ℝ) (hX : 1 ≤ X)
    (hrel : ∀ i, JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (y0Impl (a i)) (y0Impl i)) (subgroupEquiv_25 : ∀ i ∈ subgroupEquiv_3, 2 ≤ ValuationSubringRelativeInequality i)
    (hNX : ∀ i, (ValuationSubringRelativeInequality i : ℝ) ≤ X)
    (hineq : subgroupEquiv_28 * (10 * X ^ 2) ^ ε <
      (Module.finrank K0 (IntermediateField.adjoin K0 (Set.range y0Impl)) : ℝ)) :
    ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (y0Impl i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = y := by
  classical
  set L := IntermediateField.adjoin K0 (Set.range y0Impl) with hLdef
  have hmemL : ∀ i, y0Impl i ∈ L := fun i => IntermediateField.subset_adjoin K0 _ ⟨i, rfl⟩
  let finSumFinEquivInProof_3 : (L →ₐ[K0] ℂ) → Fin n → ℂ := fun ι i => ι ⟨y0Impl i, hmemL i⟩
  have fIdentity : ∀ ι : L →ₐ[K0] ℂ, ∃ σ : ℂ →ₐ[K0] ℂ, finSumFinEquivInProof_3 ι = fun i => σ (y0Impl i) := by
    intro ι
    have : Algebra.IsAlgebraic K0 L := Algebra.IsAlgebraic.of_finite K0 L
    obtain ⟨σ, hσ⟩ := JInvariantUnlikelyIntersections.C.arootsInProof.1 K0 L (L.val) ι
    exact ⟨σ, funext fun i => (congrArg (fun f : L →ₐ[K0] ℂ => f ⟨y0Impl i, hmemL i⟩) hσ).symm⟩
  have hlift := fun (w : ℂ) => normEqY w
  choose isHomogeneousDvdCastRingHom hliftInProof_5 hliftInProof_6 hliftInProof_4 hliftInProof_2 using hlift
  let finSumFinEquivInProof : (Fin n → ℂ) → (Fin n → ℂ) := fun y i => isHomogeneousDvdCastRingHom (y i)
  have iooCarrier_5 : ∀ y, UnlikelyIntersections.ballInProof (finSumFinEquivInProof y) = y := fun y => funext fun i => hliftInProof_2 (y i)
  let subringMvPolynomial : Finset (Fin n → ℂ) := Finset.univ.image (fun ι => finSumFinEquivInProof (finSumFinEquivInProof_3 ι))
  have hinj : Function.Injective (fun ι : L →ₐ[K0] ℂ => finSumFinEquivInProof (finSumFinEquivInProof_3 ι)) := by
    intro ι ι' h
    have h1 : finSumFinEquivInProof_3 ι = finSumFinEquivInProof_3 ι' := by
      have h2 := congrArg UnlikelyIntersections.ballInProof h
      simp only [iooCarrier_5] at h2
      exact h2
    refine IntermediateField.algHom_ext_of_eq_adjoin (↥K0) hLdef ?_
    rintro _ ⟨i, rfl⟩
    exact congrFun h1 i
  have hcard : (subringMvPolynomial.card : ℝ) = Module.finrank K0 L := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, AlgHom.card]
  have hMatrix_3 : ∀ z ∈ subringMvPolynomial, ∃ g : Fin n → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ (i : Fin n) (r s : Fin 2), (∃ m : ℤ, g i r s = m) ∧ |g i r s| ≤ 10 * X ^ 2) ∧
        (∀ i, (g i).det = ValuationSubringRelativeInequality i) ∧ UnlikelyIntersections.SubgroupDetCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z := by
    intro z hz
    obtain ⟨ι, -, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨σ, hσ⟩ := fIdentity ι
    have hByIdentity_254 : ∀ i, JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (finSumFinEquivInProof_3 ι (a i)) (finSumFinEquivInProof_3 ι i) := by
      intro i
      rw [hσ]
      exact ((UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.countableSubfieldAddGt σ.toRingHom).1 _ _ _).2 (hrel i)
    have hg : ∀ i, ∃ g : Matrix (Fin 2) (Fin 2) ℤ, JInvariantUnlikelyIntersections.J.SubgroupCondition g ∧ g.det = (ValuationSubringRelativeInequality i : ℤ) ∧
        JInvariantUnlikelyIntersections.DetCondition g (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i)) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i) := by
      intro i
      have h1 : JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i))) (JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i)) := by
        rw [← discriminantIdentity_2 (hliftInProof_5 _), ← discriminantIdentity_2 (hliftInProof_5 _)]
        show JInvariantUnlikelyIntersections.DiscriminantCondition (ValuationSubringRelativeInequality i) (UnlikelyIntersections.upperHalfPlaneOfComplex (isHomogeneousDvdCastRingHom (finSumFinEquivInProof_3 ι (a i)))) (UnlikelyIntersections.upperHalfPlaneOfComplex (isHomogeneousDvdCastRingHom (finSumFinEquivInProof_3 ι i)))
        rw [hliftInProof_2, hliftInProof_2]
        exact hByIdentity_254 i
      exact JInvariantUnlikelyIntersections.J.nPosHyNPos (ValuationSubringRelativeInequality i) _ _ (hliftInProof_5 _) (hliftInProof_5 _) h1
    choose infinitePlaceInProof_43 hgPImpl hDiscrEqOne hGLeM using hg
    have hDetIdentity_5 : ∀ i, ((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)).det = (ValuationSubringRelativeInequality i : ℝ) := by
      intro i
      have h := hDiscrEqOne i
      rw [Matrix.det_fin_two] at h ⊢
      simp only [Matrix.map_apply]
      have h' : (((infinitePlaceInProof_43 i 0 0 * infinitePlaceInProof_43 i 1 1 - infinitePlaceInProof_43 i 0 1 * infinitePlaceInProof_43 i 1 0 : ℤ)) : ℝ) = ((ValuationSubringRelativeInequality i : ℤ) : ℝ) := by
        rw [h]
      push_cast at h'
      exact h'
    have heqR : ∀ i, ((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 0 0 : ℝ) : ℂ) * finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i) +
        ((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 0 1 : ℝ) : ℂ) =
        finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i * (((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 1 0 : ℝ) : ℂ) * finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i) +
          ((((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) 1 1 : ℝ) : ℂ)) := by
      intro i
      have h := (hGLeM i).2
      simp only [Matrix.map_apply, Complex.ofReal_intCast]
      exact h
    refine ⟨fun i => (infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ), fun i r s => ⟨⟨infinitePlaceInProof_43 i r s, rfl⟩, ?_⟩,
      hDetIdentity_5, ?_, fun i => ⟨hliftInProof_6 _, hliftInProof_4 _, hliftInProof_5 _, ?_, heqR i, fun hi => ⟨hsh.2.1 i hi, ?_⟩⟩⟩
    · have hb := detBound_9 ((infinitePlaceInProof_43 i).map (Int.cast : ℤ → ℝ)) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) (a i)) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i)
        (fun r s => ⟨infinitePlaceInProof_43 i r s, rfl⟩) (by rw [hDetIdentity_5]; exact_mod_cast (by
          have := (hGLeM i).1; rw [hDiscrEqOne i] at this; exact_mod_cast this))
        (hliftInProof_6 _) (sqrtBound_34 (hliftInProof_5 _) (hliftInProof_6 _) (hliftInProof_4 _)) (hliftInProof_6 _)
        (sqrtBound_34 (hliftInProof_5 _) (hliftInProof_6 _) (hliftInProof_4 _)) (heqR i) r s
      rw [hDetIdentity_5] at hb
      have inlInr : (0 : ℝ) ≤ ValuationSubringRelativeInequality i := Nat.cast_nonneg _
      have hsq : (ValuationSubringRelativeInequality i : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ inlInr (hNX i) 2
      linarith
    · exact yMemSubgroup subgroupInProof_8 _ (by
        rw [iooCarrier_5, hσ]
        intro F hF
        rw [mvPolynomialIdentity_85, hMvPolynomialEqZero F hF, map_zero])
    · rw [hDetIdentity_5]
      have := (hGLeM i).1
      rw [hDiscrEqOne i] at this
      exact_mod_cast this
    · have hai := hsh.2.1 i hi
      have hM := hGLeM i
      rw [hai] at hM
      have h2 : (2 : ℤ) ≤ (infinitePlaceInProof_43 i).det := by rw [hDiscrEqOne i]; exact_mod_cast subgroupEquiv_25 i hi
      have := valueNeZero_311 (infinitePlaceInProof_43 i) (finSumFinEquivInProof (finSumFinEquivInProof_3 ι) i) (hliftInProof_5 _) (hgPImpl i) hM h2
      simp only [Matrix.map_apply]
      exact_mod_cast this
  have coefficientNormInProof : (1 : ℝ) ≤ 10 * X ^ 2 := by nlinarith
  have hlt : subgroupEquiv_28 * (10 * X ^ 2) ^ ε < (subringMvPolynomial.card : ℝ) := by rw [hcard]; exact hineq
  obtain ⟨g, z, lmulCharpoly_4, hz0Impl⟩ := realInProof_153 _ coefficientNormInProof ValuationSubringRelativeInequality subringMvPolynomial hMatrix_3 hlt
  obtain ⟨ι, -, hι⟩ := Finset.mem_image.1 hz0Impl
  obtain ⟨σ, hσ⟩ := fIdentity ι
  refine ⟨finSumFinEquivInProof_3 ι, ⟨σ, hσ⟩, g, z, lmulCharpoly_4, ?_⟩
  rw [← hι, iooCarrier_5]

end

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

namespace UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory

noncomputable section

theorem subgroupExistsSpanEqMaximalIdeal : UnlikelyIntersections.Z.IntermediateFieldIsAlgebraic_2 := by
  intro c κ hb hPW n K0 hK0 x r hrn polynomialPadicAlgCl_2 halg
  classical
  have hκ : 1 ≤ κ := hb.1
  have hc : 1 ≤ c := hb.2.1
  have hL := addGtHyNPos_2 c κ hb
  obtain ⟨rtImpl, t, ht, e, he1, hdegImpl⟩ := isAlgebraicLeFinrank K0 hK0
  obtain ⟨subgroupInProof_8, hMvPolynomialEqZero⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim K0 x
  have hSubgroupIdentity_22 : ∀ᶠ m in hyp, ∀ F ∈ subgroupInProof_8, MvPolynomial.aeval (x m) F = 0 :=
    (Filter.eventually_all_finset subgroupInProof_8).2 fun F hF => (hMvPolynomialEqZero F).2 (Ideal.subset_span hF)
  have hAddNonneg : ∀ᶠ m in hyp, ∃ p : Finset (Fin n) × Finset (Fin n) × (Fin n → Fin n),
      p.1.card ≤ r ∧ DepTauCardDepData p.1 p.2.1 p.2.2 (x m) := by
    filter_upwards [polynomialPadicAlgCl_2.1] with m hm
    exact cardBound_181 (x m) r hm.1
  obtain ⟨⟨T, subgroupEquiv_3, a⟩, hSubgroupEquiv_3⟩ := existsFilterHyperfilter _ hAddNonneg
  obtain ⟨m0, hm0⟩ := hSubgroupEquiv_3.exists
  have hTr : T.card ≤ r := hm0.1
  obtain ⟨haaImpl, hOfFun_8⟩ := iMemSubgroupEquiv hm0.2
  let zilberPinkConjectureEqToL : ℕ → ℕ := fun m => Module.finrank K0 (IntermediateField.adjoin K0 (Set.range (x m)))
  let aInProof_2 : ℕ → ℕ := fun m => e * zilberPinkConjectureEqToL m
  have hOfFun_4 : ∀ᶠ m in hyp,
      FiniteDimensional K0 (IntermediateField.adjoin K0 (Set.range (x m))) := by
    filter_upwards [halg] with m hm
    refine IntermediateField.finiteDimensional_adjoin (fun y hy => ?_)
    obtain ⟨i, rfl⟩ := hy
    exact (hm i).isIntegral
  have hPolynomialEqAeval : ∀ᶠ m in hyp, ∀ i, ∃ N : ℕ, JInvariantUnlikelyIntersections.DiscriminantCondition N (x m (a i)) (x m i) ∧
      (i ∈ subgroupEquiv_3 → 2 ≤ N) ∧ (N : ℝ) ≤ c * (aInProof_2 m : ℝ) ^ (2 * κ) := by
    filter_upwards [hOfFun_4, hSubgroupEquiv_3] with m hfd hsh
    obtain ⟨-, hOfFun_6, hOfFun_7, -, hoff⟩ := hsh
    intro i
    have hd := fun j => hdegImpl _ hfd (x m j) (IntermediateField.subset_adjoin K0 _ ⟨j, rfl⟩)
    by_cases hi : i ∈ subgroupEquiv_3
    · have hai : a i = i := hOfFun_7 i hi
      obtain ⟨N, hN2, hMulIdentityEqSqrt, hMatrixBound_9⟩ :=
        (hL rtImpl t ht (aInProof_2 m)).2 (x m i) (hd i).1 (hd i).2 ((hOfFun_6 i).1 hi)
      exact ⟨N, by rw [hai]; exact hMatrixBound_9, fun _ => hN2, hMulIdentityEqSqrt⟩
    · obtain ⟨-, hac, N, hN⟩ := hoff i hi
      have isCM_5 : ¬ JInvariantUnlikelyIntersections.IsCMImpl (x m (a i)) := fun h => hac ((hOfFun_6 (a i)).2 h)
      exact ⟨N, hN, fun h => absurd h hi,
        (hL rtImpl t ht (aInProof_2 m)).1 _ _ N (hd (a i)).1 (hd i).1 (hd (a i)).2 (hd i).2 isCM_5 hN⟩
  obtain ⟨i0, -, hi0Impl⟩ : ∃ i ∈ (Finset.univ : Finset (Fin n)), i ∉ T :=
    Finset.exists_mem_notMem_of_card_lt_card (by rw [Finset.card_univ, Fintype.card_fin]; omega)
  have hPowEqBy_510 : ∀ B : ℕ, ∀ᶠ m in hyp, (B : ℝ) < c * (aInProof_2 m : ℝ) ^ (2 * κ) := by
    intro B
    by_contra hB
    have hB' : ∀ᶠ m in hyp, c * (aInProof_2 m : ℝ) ^ (2 * κ) ≤ B := by
      have h1 := (Ultrafilter.eventually_not (f := Filter.hyperfilter ℕ)).2 hB
      filter_upwards [h1] with m hm
      exact not_lt.1 hm
    have hfix : ∀ᶠ m in hyp, ∃ N : Fin (B + 1),
        JInvariantUnlikelyIntersections.DiscriminantCondition (N : ℕ) (x m (a i0)) (x m i0) ∧ (i0 ∈ subgroupEquiv_3 → 2 ≤ (N : ℕ)) := by
      filter_upwards [hPolynomialEqAeval, hB'] with m hN hb'
      obtain ⟨N, h1, h2, h3⟩ := hN i0
      have h4 : (N : ℝ) ≤ B := h3.trans hb'
      have h5 : N ≤ B := by exact_mod_cast h4
      exact ⟨⟨N, by omega⟩, h1, h2⟩
    obtain ⟨N, hN⟩ := existsFilterHyperfilter _ hfix
    have hcaseImpl : a i0 ≠ i0 ∨ 2 ≤ (N : ℕ) := by
      by_cases hi : i0 ∈ subgroupEquiv_3
      · obtain ⟨m1, hm1⟩ := hN.exists
        exact Or.inr (hm1.2 hi)
      · left
        intro h
        have h1 : a i0 ∈ T := (hm0.2.2.2.2 i0 hi).1
        rw [h] at h1
        exact hi0Impl h1
    have hno := polynomialPadicAlgCl_2.2 (N : ℕ) (a i0) i0 hcaseImpl
    obtain ⟨m1, hm1, hm2Impl⟩ := (hN.and hno).exists
    exact hm2Impl hm1.1
  have hValueNonneg_22 : 0 < κ := by linarith
  obtain ⟨subgroupEquiv_28, hMvPolynomialSubgroup⟩ := hPW n (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 haaImpl hOfFun_8 (1 / (8 * κ)) (by positivity)
  obtain ⟨D, hD⟩ := sqrtLtD (subgroupEquiv_28 * ((10 * c ^ 2) ^ (1 / (8 * κ)) * Real.sqrt e))
  obtain ⟨B, hB⟩ := dStrictBound_2 hc hValueNonneg_22 (show (1 : ℝ) ≤ e by exact_mod_cast he1) D
  have hOfFun_3 : ∀ᶠ m in hyp,
      subgroupEquiv_28 * (10 * (c * (aInProof_2 m : ℝ) ^ (2 * κ)) ^ 2) ^ (1 / (8 * κ)) < (zilberPinkConjectureEqToL m : ℝ) := by
    filter_upwards [hPowEqBy_510 B] with m hm
    have monicInProof_38 : (aInProof_2 m : ℝ) = (e : ℝ) * (zilberPinkConjectureEqToL m : ℝ) := by
      show ((e * zilberPinkConjectureEqToL m : ℕ) : ℝ) = _
      push_cast
      ring
    rw [monicInProof_38] at hm ⊢
    have hDd := hB (zilberPinkConjectureEqToL m) (Nat.cast_nonneg _) hm
    rw [powEqSqrt_2 c κ e (zilberPinkConjectureEqToL m) (by linarith) hValueNonneg_22 (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← mul_assoc]
    exact hD _ hDd
  have hP : ∀ᶠ m in hyp, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
        PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = y := by
    filter_upwards [hOfFun_4, hSubgroupEquiv_3, hSubgroupIdentity_22, hPolynomialEqAeval, hOfFun_3] with m hfd hsh hgs hN hinImpl
    choose ValuationSubringRelativeInequality ofFunInProof_16 ofFunInProof_17 ofFunInProof_15 using hN
    have hX : (1 : ℝ) ≤ c * (aInProof_2 m : ℝ) ^ (2 * κ) := by
      have hd1Impl : 0 < zilberPinkConjectureEqToL m := Module.finrank_pos
      have realInProof_76 : 0 < aInProof_2 m := Nat.mul_pos (by omega) hd1Impl
      have hM1 : (1 : ℝ) ≤ (aInProof_2 m : ℝ) := by exact_mod_cast realInProof_76
      have h1 := Real.one_le_rpow hM1 (by linarith : (0 : ℝ) ≤ 2 * κ)
      nlinarith
    exact subgroupEqY K0 subgroupInProof_8 T subgroupEquiv_3 a (1 / (8 * κ)) subgroupEquiv_28 hMvPolynomialSubgroup (x m) hfd hsh.2 hgs ValuationSubringRelativeInequality _ hX ofFunInProof_16
      (fun i hi => ofFunInProof_17 i hi) ofFunInProof_15 hinImpl
  have hex : ∀ m, ∃ y : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y = fun i => σ (x m i)) ∧
      ((∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = y') →
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = y) := by
    intro m
    by_cases h : ∃ y' : Fin n → ℂ, (∃ σ : ℂ →ₐ[K0] ℂ, y' = fun i => σ (x m i)) ∧
        ∃ (g : ℝ → Fin n → Matrix (Fin 2) (Fin 2) ℂ) (z : ℝ → Fin n → ℂ),
          PowerSeriesCoeffCondition (mvPolynomialInProof_169 subgroupInProof_8) a subgroupEquiv_3 g z ∧ UnlikelyIntersections.ballInProof (z 0) = y'
    · obtain ⟨y', hHy_7, hy'⟩ := h
      exact ⟨y', hHy_7, fun _ => hy'⟩
    · exact ⟨x m, ⟨AlgHom.id K0 ℂ, rfl⟩, fun h' => absurd h' h⟩
  choose x' ofFunInProof_18 ofFunInProof_19 using hex
  choose σ hσ using ofFunInProof_18
  have hWittVectorIdentity_4 : x' = fun m i => σ m (x m i) := funext fun m => hσ m
  refine ⟨x', T, subgroupEquiv_3, a, subgroupInProof_8, fun m => ⟨σ m, hσ m⟩, ?_, ?_, hTr, ?_, ?_⟩
  · rw [hWittVectorIdentity_4]
    exact (UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.injectiveToRingHom_2 n K0 x r 0 σ).1 polynomialPadicAlgCl_2
  · rw [hWittVectorIdentity_4]
    exact rangeIdentity_208 K0 σ x
  · intro F
    rw [hWittVectorIdentity_4, (UnlikelyIntersections.Z.InfiniteIffLeERkIffTheory.injectiveToRingHom_2 n K0 x r 0 σ).2]
    exact hMvPolynomialEqZero F
  · filter_upwards [hP, hSubgroupEquiv_3] with m hg hsh
    obtain ⟨g, z, lmulCharpoly_4, hz⟩ := ofFunInProof_19 m hg
    refine ⟨?_, g, z, lmulCharpoly_4, hz⟩
    rw [hσ m]
    exact mapRingHomInProof (σ m).toRingHom hsh.2

theorem ofFunInProof : UnlikelyIntersections.Z.ModelClosedConditionCondition_2 := UnlikelyIntersections.Z.ofFunInProof_3 JInvariantUnlikelyIntersections.G.subgroupConditionSubgroup subgroupExistsSpanEqMaximalIdeal

end

end UnlikelyIntersections.Z.RpowLtRpowIffAlgebraicIndependentTheory
