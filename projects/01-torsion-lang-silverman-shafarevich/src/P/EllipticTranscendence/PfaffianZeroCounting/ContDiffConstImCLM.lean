import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.NatDegreeNeEval
import P.EllipticTranscendence.PfaffianZeroCounting.GcdCondition

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K.SqLtOneIffAbsLtOneCompContDiffOnTheory

open Metric Set Module FderivProdMkDivImTheory ContDiffFstContinuousInvFunTheory OfIsUnitDetFinrankEqOneIffTheory CompContDiffOnImCLMTheory

theorem sqrtIdentity_11 (t : ℝ) : sqrtInProof_3 t ^ 2 < 1 ∧ t = sqrtInProof_3 t * (1 - sqrtInProof_3 t * sqrtInProof_3 t)⁻¹ ∧
    HasDerivAt sqrtInProof_3 ((1 - sqrtInProof_3 t * sqrtInProof_3 t) * (1 - sqrtInProof_3 t * sqrtInProof_3 t) * (1 + sqrtInProof_3 t * sqrtInProof_3 t)⁻¹) t := by
  have h0 : 0 < 1 + 4 * t ^ 2 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => 1 + 4 * t ^ 2) (8 * t) t :=
    (((hasDerivAt_pow 2 t).const_mul 4).const_add 1).congr_deriv (by simp; ring)
  have hderImpl := ((hasDerivAt_id t).const_mul 2).div ((hd.sqrt h0.ne').const_add 1) (by positivity)
  unfold sqrtInProof_3
  refine ⟨?_, ?_, hderImpl.congr_deriv ?_⟩ <;> generalize Real.sqrt (1 + 4 * t ^ 2) = s at *
  all_goals
    have e1 : 2 * t / (1 + s) * (2 * t / (1 + s)) = (s - 1) / (s + 1) := by
      rw [add_comm 1 s]; field_simp; linear_combination (-1 : ℝ) * hss
  · rw [sq, e1, div_lt_one (by positivity)]; linarith
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring]; field_simp; ring
  · rw [e1, show 1 - (s - 1) / (s + 1) = 2 / (s + 1) by field_simp; ring,
      show 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) by field_simp; ring, add_comm 1 s]
    simp only [id]
    field_simp
    linear_combination (2 : ℝ) * hss

theorem sqrtIdentity_10 (u : ℝ) : 0 < sqrtInProof_4 u ∧ u = sqrtInProof_4 u + (-1) * (sqrtInProof_4 u)⁻¹ ∧
    HasDerivAt sqrtInProof_4 (sqrtInProof_4 u * sqrtInProof_4 u * (1 + sqrtInProof_4 u * sqrtInProof_4 u)⁻¹) u := by
  have h0 : 0 < u ^ 2 + 4 := by positivity
  have hs := Real.sqrt_pos.2 h0
  have hss := Real.mul_self_sqrt h0.le
  have hd : HasDerivAt (fun t : ℝ => t ^ 2 + 4) (2 * u) u :=
    ((hasDerivAt_pow 2 u).add_const 4).congr_deriv (by simp)
  have hderImpl := ((hasDerivAt_id u).add (hd.sqrt h0.ne')).div_const 2
  unfold sqrtInProof_4
  refine ⟨?_, ?_, hderImpl.congr_deriv ?_⟩ <;> generalize Real.sqrt (u ^ 2 + 4) = s at *
  all_goals have hp : 0 < u + s := by nlinarith
  · positivity
  · field_simp; linear_combination (-1 : ℝ) * hss
  · rw [show 1 + (u + s) / 2 * ((u + s) / 2) = s * ((u + s) / 2) by linear_combination (-1 / 4 : ℝ) * hss]
    field_simp
    ring

theorem sqrtIdentity_8 (t u : ℝ) : (sqrtInProof_5 t u).re = sqrtInProof_3 t := by simp [sqrtInProof_5]
theorem sqrtIdentity_12 (t u : ℝ) : (sqrtInProof_5 t u).im = 3 / 4 + sqrtInProof_4 u := by simp [sqrtInProof_5]

theorem sqrtStrictBound_2 (t u : ℝ) : |(sqrtInProof_5 t u).re| < 1 ∧ 3 / 4 < (sqrtInProof_5 t u).im := by
  rw [sqrtIdentity_8, sqrtIdentity_12]
  exact ⟨(sq_lt_one_iff_abs_lt_one _).1 (sqrtIdentity_11 t).1, by linarith [(sqrtIdentity_10 u).1]⟩

theorem contDiffGtSqrt (k : ℕ) : ContDiff ℝ k (fun p : ℝ × ℝ => sqrtInProof_5 p.1 p.2) := by
  have h1 : ContDiff ℝ k sqrtInProof_3 := by
    unfold sqrtInProof_3
    exact ContDiff.div (by fun_prop) (contDiff_const.add (ContDiff.sqrt (by fun_prop)
      fun t => by positivity)) fun t => by positivity
  have h2 : ContDiff ℝ k sqrtInProof_4 := by
    unfold sqrtInProof_4
    exact (contDiff_id.add (ContDiff.sqrt (by fun_prop) fun t => by positivity)).div_const 2
  unfold sqrtInProof_5
  exact (Complex.ofRealCLM.contDiff.comp (h1.comp contDiff_fst)).add
    ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp (h2.comp contDiff_snd))).mul contDiff_const)

theorem rangeIdentity_153 : range (fun p : ℝ × ℝ => sqrtInProof_5 p.1 p.2) = {z | |z.re| < 1 ∧ 3 / 4 < z.im} := by
  ext z
  refine ⟨by rintro ⟨p, rfl⟩; exact sqrtStrictBound_2 _ _, fun ⟨h1, h2⟩ => ?_⟩
  have hx : 0 < 1 - z.re ^ 2 := by linarith [(sq_lt_one_iff_abs_lt_one _).2 h1]
  have hy : 0 < z.im - 3 / 4 := by linarith
  refine ⟨(z.re / (1 - z.re ^ 2), (z.im - 3 / 4) - 1 / (z.im - 3 / 4)), Complex.ext ?_ ?_⟩
  · show (sqrtInProof_5 _ _).re = _
    rw [sqrtIdentity_8, sqrtInProof_3, show 1 + 4 * (z.re / (1 - z.re ^ 2)) ^ 2 = ((1 + z.re ^ 2) / (1 - z.re ^ 2)) ^ 2 by
      field_simp; ring, Real.sqrt_sq (by positivity),
      show 1 + (1 + z.re ^ 2) / (1 - z.re ^ 2) = 2 / (1 - z.re ^ 2) by field_simp; ring]
    field_simp
  · show (sqrtInProof_5 _ _).im = _
    rw [sqrtIdentity_12, sqrtInProof_4]
    generalize hY : z.im - 3 / 4 = Y at hy
    rw [show (Y - 1 / Y) ^ 2 + 4 = (Y + 1 / Y) ^ 2 by field_simp; ring, Real.sqrt_sq (by positivity)]
    linarith

noncomputable def submoduleFrame : List (ℂ → ℂ) := [id, ePImpl, eQImpl, eRImpl, fun z => (modularFormDiscriminant_2 z)⁻¹]
noncomputable def affineHeightEqLogHeight (z : ℂ) : ℝ := (1 + z.re * z.re)⁻¹
noncomputable def evalIdentity_22 (z : ℂ) : ℝ := (1 + (z.im - 3 / 4) * (z.im - 3 / 4))⁻¹
noncomputable def subalgebraInProof_2 : List (ℂ → ℝ) :=
  affineHeightEqLogHeight :: evalIdentity_22 :: (submoduleFrame.map (fun f z => (f z).re) ++ submoduleFrame.map (fun f z => (f z).im))

theorem subalgebraIff_6 {h : ℂ → ℝ} : h ∈ subalgebraInProof_2 ↔ h = affineHeightEqLogHeight ∨ h = evalIdentity_22 ∨ (∃ f ∈ submoduleFrame, (fun z => (f z).re) = h) ∨
    ∃ f ∈ submoduleFrame, (fun z => (f z).im) = h := by
  simp only [subalgebraInProof_2, List.mem_cons, List.mem_append, List.mem_map]

theorem submoduleFrameIff {f : ℂ → ℂ} : f ∈ submoduleFrame ↔ f = id ∨ f = ePImpl ∨ f = eQImpl ∨ f = eRImpl ∨ f = fun z => (modularFormDiscriminant_2 z)⁻¹ := by
  simp only [submoduleFrame, List.mem_cons, List.not_mem_nil, or_false]

theorem isOpenInProof_2 : IsOpen JInvariantUnlikelyIntersections.HsInProof := isOpen_lt continuous_const Complex.continuous_im

theorem fderivIdentity_6 (j0Impl : J0Impl) {z : ℂ} (hz : z ∈ JInvariantUnlikelyIntersections.HsInProof) :
    HasDerivAt (fun z => (modularFormDiscriminant_2 z)⁻¹) (-continuousLinearMapUnivIdentity * (ePImpl z * (modularFormDiscriminant_2 z)⁻¹)) z := by
  obtain ⟨a1, a2, -, -, a3, -⟩ := j0Impl.1 z hz
  refine (((a3.fun_pow 6).fun_inv (pow_ne_zero _ a1)).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.mem_of_superset (isOpenInProof_2.mem_nhds hz) fun w hw => ?_)
  · rw [← a2, rangeInclusion]; push_cast; field_simp
  · show (modularFormDiscriminant_2 w)⁻¹ = (modularFormEta w ^ 6)⁻¹
    rw [(j0Impl.1 w hw).2.1]

theorem contDiffOnInProof_5 (j0Impl : J0Impl) {f : ℂ → ℂ} (hf : f ∈ submoduleFrame) (k : ℕ) : ContDiffOn ℝ k f JInvariantUnlikelyIntersections.HsInProof := by
  have : DifferentiableOn ℂ f JInvariantUnlikelyIntersections.HsInProof := fun z hz => by
    obtain ⟨-, -, -, -, -, -, -, -, a1, a2, a3⟩ := j0Impl.1 z hz
    rcases submoduleFrameIff.1 hf with rfl | rfl | rfl | rfl | rfl
    exacts [differentiableWithinAt_id, a1.differentiableAt.differentiableWithinAt,
      a2.differentiableAt.differentiableWithinAt, a3.differentiableAt.differentiableWithinAt,
      (fderivIdentity_6 j0Impl hz).differentiableAt.differentiableWithinAt]
  exact (this.contDiffOn isOpenInProof_2).restrict_scalars ℝ

theorem contDiffOnInProof_4 (j0Impl : J0Impl) {h : ℂ → ℝ} (hh : h ∈ subalgebraInProof_2) (k : ℕ) : ContDiffOn ℝ k h JInvariantUnlikelyIntersections.HsInProof := by
  have c1 : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have c2 : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rcases subalgebraIff_6.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact ((contDiff_const.add (c1.mul c1)).inv fun z => by
      have := mul_self_nonneg z.re; positivity).contDiffOn
  · exact ((contDiff_const.add ((c2.sub contDiff_const).mul (c2.sub contDiff_const))).inv fun z => by
      have := mul_self_nonneg (z.im - 3 / 4); positivity).contDiffOn
  · exact c1.comp_contDiffOn (contDiffOnInProof_5 j0Impl hf k)
  · exact c2.comp_contDiffOn (contDiffOnInProof_5 j0Impl hf k)

def oneBound_21 : HasDerivAtCondition ℂ := ⟨JInvariantUnlikelyIntersections.HsInProof, {h | h ∈ subalgebraInProof_2}⟩

theorem oneBound_142 {f : ℂ → ℂ} (hf : f ∈ submoduleFrame) : AddSubmonoidNormedAddCommGroup oneBound_21 1 f :=
  (addSubmonoidIff _ _).2 ⟨.gen (subalgebraIff_6.2 (Or.inr (Or.inr (Or.inl ⟨f, hf, rfl⟩)))),
    .gen (subalgebraIff_6.2 (Or.inr (Or.inr (Or.inr ⟨f, hf, rfl⟩))))⟩

theorem coeffMemW {d e : ℕ} {f g : ℂ → ℂ} (hf : AddSubmonoidNormedAddCommGroup oneBound_21 d f) (hg : AddSubmonoidNormedAddCommGroup oneBound_21 e g) :
    AddSubmonoidNormedAddCommGroup oneBound_21 (d + e) (fun z => f z * g z) := (submoduleMatrix_46 ℂ oneBound_21).2.2.2.2.2.2 d e f g hf hg

theorem castHomIdentity_3 {f g h : ℂ → ℂ} (hf : AddSubmonoidNormedAddCommGroup oneBound_21 2 f) (hg : AddSubmonoidNormedAddCommGroup oneBound_21 2 g) (a b : ℂ)
    (e : ∀ z ∈ JInvariantUnlikelyIntersections.HsInProof, h z = a * f z + b * g z) : AddSubmonoidNormedAddCommGroup oneBound_21 3 h := fun l =>
  .congr (fun z hz => by rw [e z hz, map_add]) (.mono (by omega)
    (.add (coeffMemW (d := 0) (f := fun _ => a) (fun _ => .const _) hf l)
      (coeffMemW (d := 0) (f := fun _ => b) (fun _ => .const _) hg l)))

theorem oneBoundGtFderiv (j0Impl : J0Impl) {f : ℂ → ℂ} (hf : f ∈ submoduleFrame) (e : ℂ) : AddSubmonoidNormedAddCommGroup oneBound_21 3 (fun z => fderiv ℝ f z e) := by
  have fd : ∀ {f : ℂ → ℂ} {w z : ℂ}, HasDerivAt f w z → fderiv ℝ f z e = e * w := fun h => by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]; simp
  have P := oneBound_142 (submoduleFrameIff.2 (Or.inr (Or.inl rfl)))
  have Q := oneBound_142 (submoduleFrameIff.2 (Or.inr (Or.inr (Or.inl rfl))))
  have R := oneBound_142 (submoduleFrameIff.2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have I := oneBound_142 (submoduleFrameIff.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  rcases submoduleFrameIff.1 hf with rfl | rfl | rfl | rfl | rfl
  · exact fun l => .congr (fun z _ => congrArg l (DFunLike.congr_fun fderiv_id e)) (.mono (Nat.zero_le _) (.const (l e)))
  · exact castHomIdentity_3 (coeffMemW P P) (monoInProof_2 Q (by omega)) (e * continuousLinearMapUnivIdentity / 12) (-(e * continuousLinearMapUnivIdentity / 12)) fun z hz => by
      rw [fd (j0Impl.1 z hz).2.2.2.2.2.2.2.2.1]; ring
  · exact castHomIdentity_3 (coeffMemW P Q) (monoInProof_2 R (by omega)) (e * continuousLinearMapUnivIdentity / 3) (-(e * continuousLinearMapUnivIdentity / 3)) fun z hz => by
      rw [fd (j0Impl.1 z hz).2.2.2.2.2.2.2.2.2.1]; ring
  · exact castHomIdentity_3 (coeffMemW P R) (coeffMemW Q Q) (e * continuousLinearMapUnivIdentity / 2) (-(e * continuousLinearMapUnivIdentity / 2)) fun z hz => by
      rw [fd (j0Impl.1 z hz).2.2.2.2.2.2.2.2.2.2]; ring
  · exact castHomIdentity_3 (coeffMemW P I) (coeffMemW P I) (-(e * continuousLinearMapUnivIdentity)) 0 fun z hz => by rw [fd (fderivIdentity_6 j0Impl hz)]; ring

theorem pre : addSubmonoidInProof oneBound_21 1 (fun z => z.re) := ((addSubmonoidIff _ _).1 (oneBound_142 (submoduleFrameIff.2 (Or.inl rfl)))).1
theorem addSubmonoidGtSub : addSubmonoidInProof oneBound_21 1 (fun z => z.im - 3 / 4) := .congr (fun z _ => sub_eq_add_neg _ _)
  (.add ((addSubmonoidIff _ _).1 (oneBound_142 (submoduleFrameIff.2 (Or.inl rfl)))).2 (.mono (by omega) (.const (-(3 / 4)))))
theorem succIdentity_5 : addSubmonoidInProof oneBound_21 1 affineHeightEqLogHeight := .gen (subalgebraIff_6.2 (Or.inl rfl))
theorem addSubmonoidOneBound : addSubmonoidInProof oneBound_21 1 evalIdentity_22 := .gen (subalgebraIff_6.2 (Or.inr (Or.inl rfl)))

theorem addSubmonoidGtFderiv_2 (j0Impl : J0Impl) {h : ℂ → ℝ} (hh : h ∈ subalgebraInProof_2) (e : ℂ) : addSubmonoidInProof oneBound_21 3 (fun z => fderiv ℝ h z e) := by
  have key : ∀ (a : ℂ → ℝ) (l : ℂ →L[ℝ] ℝ) (z : ℂ), HasFDerivAt a l z →
      fderiv ℝ (fun z => (1 + a z * a z)⁻¹) z e =
        (-2 * l e) * (a z * (1 + a z * a z)⁻¹ * (1 + a z * a z)⁻¹) := by
    intro a l z ha
    have hNeInProof : 1 + a z * a z ≠ 0 := by have := mul_self_nonneg (a z); positivity
    have := ((hasDerivAt_inv hNeInProof).comp_hasFDerivAt z ((ha.fun_mul ha).const_add 1)).fderiv
    show fderiv ℝ ((fun y => y⁻¹) ∘ fun z => 1 + a z * a z) z e = _
    rw [this]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply, smul_eq_mul, sq, mul_inv]
    ring
  have hl : ∀ f ∈ submoduleFrame, ∀ l : ℂ →L[ℝ] ℝ, addSubmonoidInProof oneBound_21 3 fun z => fderiv ℝ (fun z => l (f z)) z e :=
    fun f hf l => .congr (fun z hz => DFunLike.congr_fun (l.hasFDerivAt.comp z
      (((contDiffOnInProof_5 j0Impl hf 1).differentiableOn (by simp)).differentiableAt
        (isOpenInProof_2.mem_nhds hz)).hasFDerivAt).fderiv _) (oneBoundGtFderiv j0Impl hf e l)
  rcases subalgebraIff_6.1 hh with rfl | rfl | ⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩
  · exact .congr (fun z _ => key _ _ z Complex.reCLM.hasFDerivAt) (addSubmonoidGtMul (.mul (.mul pre succIdentity_5) succIdentity_5) _)
  · exact .congr (fun z _ => key _ _ z (Complex.imCLM.hasFDerivAt.sub_const (3 / 4)))
      (addSubmonoidGtMul (.mul (.mul addSubmonoidGtSub addSubmonoidOneBound) addSubmonoidOneBound) _)
  · exact hl f hf Complex.reCLM
  · exact hl f hf Complex.imCLM

theorem oneBound_208 (j0Impl : J0Impl) : AddSubmonoidNormedAddCommGroup oneBound_21 4 JInvariantUnlikelyIntersections.upperHalfPlaneOfComplex := by
  have Q := oneBound_142 (submoduleFrameIff.2 (Or.inr (Or.inr (Or.inl rfl))))
  have I := oneBound_142 (submoduleFrameIff.2 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine fun l => .congr (fun z hz => congrArg l ?_) (coeffMemW (coeffMemW (coeffMemW Q Q) Q) I l)
  obtain ⟨a1, a2, -, a4Impl, -⟩ := j0Impl.1 z hz
  rw [a4Impl, ← a2, univIdentity_2]; field_simp

end ModularRelationBounds.K.SqLtOneIffAbsLtOneCompContDiffOnTheory
