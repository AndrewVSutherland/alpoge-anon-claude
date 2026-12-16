import P.ShafarevichVarieties.LocalTrivialisations.SubmoduleSourceData
import P.ShafarevichVarieties.JacobianCriterion.EtaleCoordinates3

noncomputable section

open Matrix Topology SmoothHypersurfaces Filter MeasureTheory MvPolynomial

namespace ProjectiveVarieties.Hodge.hDataConditionGt_3

variable {n N r : ℕ}

theorem submoduleRefl (D : SubmonoidIsLocalizationCondition) (Z : submonoidInProof_2 n) (x : Z.M) : (∀ Ω : Z.M → ℂ, toPDet_2 Ω (chartAt (E n) x) (chartAt (E n) x x) = Ω x) ∧
    ∀ γ : Z.M → FlipCondition n, pullToP γ (chartAt (E n) x) (chartAt (E n) x x) = γ x := by
  have j : arithmeticEqMvPolynomial (.id ℝ (E n)) = 1 := by
    ext i j
    simp [arithmeticEqMvPolynomial, Pi.single_apply, one_apply]
  simp [toPDet_2, pullToP, pull, ((D n Z).2.1 x).1, j]

theorem mvPolynomialEqSubtype (L : MatrixConditionSubmonoidSingleData) {Z : submonoidInProof_2 n} {γ : Fin r → Z.M → FlipCondition n} {c : EtaleCoordinates n Z.M} {y : E n} (h : ∀ i, ∃ θ, ContDiffAtCondition (pullToP (γ i) c) θ y) :
    ContinuousAt (pullToP (fun x => ∑ i, γ i x) c) y := by
  obtain ⟨m, ⟨G⟩⟩ := L.submonoidInProof n
  have : pullToP (fun x => ∑ i, γ i x) c = fun y => ∑ i, pullToP (γ i) c y := by
    ext1 y
    simp [pullToP, pull, Finset.mul_sum, Finset.sum_mul]
  rw [this]
  refine tendsto_finsetSum _ fun i _ => ?_
  obtain ⟨θ, h⟩ := h i
  exact continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((L.E8 n _ G).1 _ θ y h).self_of_nhds.1 j k).continuousAt

theorem aevalEqPolynomial {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) (f : addSubmonoidInProof N) :
    ∃ A, HasFDerivAt (𝕜 := ℂ) (fun z => eval (q z) f) A y ∧ ∀ w, A w = ∑ i, eval (q y) (pderiv i f) * fderiv ℂ q y w i := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simpa using hasFDerivAt_const a y, by simp⟩
  | add f g a b =>
    obtain ⟨A, a, a'⟩ := a
    obtain ⟨B, b, b'⟩ := b
    exact ⟨A + B, by simpa using a.fun_add b, fun w => by simp [a', b', add_mul, Finset.sum_add_distrib]⟩
  | mul_X f i a =>
    obtain ⟨A, a, a'⟩ := a
    refine ⟨_, by simpa only [map_mul, eval_X] using a.fun_mul (hasFDerivAt_pi'.1 h.hasFDerivAt i), fun w => ?_⟩
    simp [a', add_mul, Finset.sum_add_distrib, Finset.mul_sum, pderiv_X, Pi.single_apply, apply_ite (eval (q y)), mul_assoc]

theorem aevalNeElim {q : E n → E N} {y : E n} (h : DifferentiableAt ℂ q y) {I : Ideal (addSubmonoidInProof N)} {l : Fin N}
    (e : ∀ᶠ z in 𝓝 y, subringInProof_3 I (RingHom.id ℂ) (q z) ∧ q z l = 1) (a : Fin n) : natAbsEqFactorial q y a ∈ ProjectiveVarieties.tangent I (RingHom.id ℂ) (q y) ∧ natAbsEqFactorial q y a l = 0 := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨A, b, c⟩ := aevalEqPolynomial h f
    have : A = 0 := b.unique ((hasFDerivAt_const (0 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.1.2 f hf))
    exact (c _).symm.trans (by rw [this]; rfl)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 h.hasFDerivAt l).unique ((hasFDerivAt_const (1 : ℂ) y).congr_of_eventuallyEq (e.mono fun z hz => hz.2))) _

theorem finrankIffProjectiveVarieties {a b e : ℕ} {I : Ideal (addSubmonoidInProof N)} {γ} (h : IsHomogeneousEvalCondition n a b e I γ) {x : E N} (hx : subringInProof_3 I (RingHom.id ℂ) x) :
    ∃ T : Submodule ℂ (E N), Module.finrank ℂ T = n + 1 ∧ ∀ w, w ∈ T ↔ w ∈ ProjectiveVarieties.tangent I (RingHom.id ℂ) x := by
  obtain ⟨w, c, p, q, -⟩ := h.2 ℂ (RingHom.id ℂ) x hx.1 hx.2
  exact ⟨_, (finrank_span_eq_card p).trans (Fintype.card_fin _), fun w => q ▸ Iff.rfl⟩

theorem int (L : DetPullCondition) {Z : submonoidInProof_2 n} {μ : Measure Z.M} (v : Z.IsFiniteMeasureIsOpenPosMeasure μ) {f g : Z.M → ℝ} {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (pairIdentity : ∀ x, 0 ≤ f x)
    (c : Continuous fun x => g x / (Z.g x).det.re) (h : ∀ x, f x ≤ b * s ^ 2 * g x) :
    ∫ x, f x / (Z.g x).det.re ∂μ ≤ (a + b * |∫ x, g x / (Z.g x).det.re ∂μ|) * s ^ 2 := by
  have := v.1
  have p := fun x => (((L n).2.1 _ (Z.pos x)).1).le
  calc _ ≤ ∫ x, b * s ^ 2 * (g x / (Z.g x).det.re) ∂μ := integral_mono_of_nonneg (.of_forall fun x => div_nonneg (pairIdentity x) (p x))
        ((c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)
        (.of_forall fun x => (div_le_div_of_nonneg_right (h x) (p x)).trans_eq (mul_div_assoc _ _ _))
    _ ≤ b * s ^ 2 * |∫ x, g x / (Z.g x).det.re ∂μ| := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    _ ≤ _ := by nlinarith [mul_nonneg ha (sq_nonneg s)]

end ProjectiveVarieties.Hodge.hDataConditionGt_3
