import P.ShafarevichVarieties.HarmonicForms.ContDiffAtPull

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Complex MeasureTheory
open scoped ContDiff
namespace ProjectiveVarieties.Hodge
namespace NumberFieldFullCondition
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K K₀ : Set (E n)} {f : E n → F} {κ : E n → ℝ} {ε : ℝ}

theorem integralBound (h : IsCompactContDiffCondition K f) : HasCompactSupport f := HasCompactSupport.intro h.1 h.2.2
theorem addBound_2 (h : IsCompactContDiffCondition K f) : Continuous f := h.2.1.continuous
theorem continuousFderiv_2 (h : IsCompactContDiffCondition K f) : Continuous (fderiv ℝ f) := h.2.1.continuous_fderiv (by simp)
theorem differentiableOnGtEval (h : IsCompactContDiffCondition K f) : Differentiable ℝ f := h.2.1.differentiable (by simp)
theorem mvPolynomialPolynomial_2 {X : Type} [TopologicalSpace X] {g : E n → X} (h : Continuous g) (ε : ℝ) (y : E n) : Continuous fun z => g (y - ε • z) := by
  fun_prop
theorem integrableGt {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) {g : E n → F} (hg : Continuous g) : Integrable fun z => m z • g z :=
  (c.smul hg).integrable_of_hasCompactSupport s.smul_right
theorem integrableGtNorm {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) (h : IsCompactContDiffCondition K f) (ε : ℝ) (y : E n) :
    Integrable fun z => m z * ‖f (y - ε • z)‖ := integrableGt c s (mvPolynomialPolynomial_2 (addBound_2 h) ε y).norm
theorem ikImpl (h : IsCompactContDiffCondition K κ) (X : E n) {g : E n → F} (hg : Continuous g) : Integrable fun z => fderiv ℝ κ z X • g z :=
  integrableGt ((continuousFderiv_2 h).clm_apply continuous_const) ((integralBound h).fderiv_apply ℝ X) hg
theorem evalEqOne (h : IsCompactContDiffCondition K f) : HasCompactSupport fun z => ‖fderiv ℝ f z‖ := ((integralBound h).fderiv ℝ).norm

theorem matrixIdentity_5 (hκ : ContDiffTsupportCondition κ) (h : IsCompactContDiffCondition K f) (y : E n) : ‖normedAddCommGroupNormedSpace κ ε f y‖ ≤ ∫ z, κ z * ‖f (y - ε • z)‖ :=
  norm_integral_le_of_norm_le (integrableGtNorm (addBound_2 hκ.test) (integralBound hκ.test) h ε y) (.of_forall fun z => by
    rw [norm_smul, Real.norm_of_nonneg (hκ.nonneg z)])

theorem submoduleEqTop {m : E n → ℝ} (c : Continuous m) (s : HasCompactSupport m) (p : ∀ z, 0 ≤ m z) (e0 : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Set (E n)) (f : E n → F), IsCompactContDiffCondition K f → ∀ y, ∫ z, m z * ‖f (y - ε • z)‖ ≤ C * l2Impl f := by
  refine ⟨(∫ z, m z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt |(ε ^ Module.finrank ℝ (E n))⁻¹|, fun K f h y => ?_⟩
  have s' : HasCompactSupport fun z => ‖f (y - ε • z)‖ :=
    ((integralBound h).comp_homeomorph ((Homeomorph.smulOfNeZero ε e0.ne').trans (Homeomorph.subLeft y))).norm
  refine (integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two (.of_forall p) (.of_forall fun z => norm_nonneg _)
    (c.memLp_of_hasCompactSupport s) ((mvPolynomialPolynomial_2 (addBound_2 h) ε y).norm.memLp_of_hasCompactSupport s')).trans_eq ?_
  have e := Measure.integral_comp_smul (volume : Measure (E n)) (fun w => ‖f (y - w)‖ ^ 2) ε
  rw [integral_sub_left_eq_self (fun w => ‖f w‖ ^ 2) volume y] at e
  rw [mul_assoc, l2Impl, ← Real.sqrt_mul (abs_nonneg _), Real.sqrt_eq_rpow, ← smul_eq_mul |_|, ← e]
  simp only [Real.rpow_two]

variable [FiniteDimensional ℝ F]
theorem zilberPinkConjectureEqToL (avImpl : NormedAddCommGroupNormedSpace_20) (hκ : ContDiffTsupportCondition κ) (e0 : 0 < ε) (h : IsCompactContDiffCondition K f) : IsCompactContDiffCondition (cthickening ε K) (normedAddCommGroupNormedSpace κ ε f) ∧
    ∀ y X, fderiv ℝ (normedAddCommGroupNormedSpace κ ε f) y X = ε⁻¹ • ∫ z, fderiv ℝ κ z X • f (y - ε • z) := by
  obtain ⟨a, b⟩ := (avImpl n F F (E n) volume (fun z => ε • z) K f (by fun_prop) h).2 (fun z => κ z • ContinuousLinearMap.id ℝ F) ε
    (integrableGt (addBound_2 hκ.test) (integralBound hκ.test) continuous_const) (.of_forall fun z hz => by
      have : z ∈ closedBall (0 : E n) 1 := by_contra fun m => hz (by rw [hκ.test.2.2 z m, zero_smul])
      rw [norm_smul, Real.norm_of_nonneg e0.le]
      exact mul_le_of_le_one_right e0.le (mem_closedBall_zero_iff.1 this))
  refine ⟨a, fun y X => (b y X).trans ?_⟩
  have d0 : ∀ z, HasFDerivAt (fun z => f (y - ε • z)) ((fderiv ℝ f (y - ε • z)).comp (-(ε • ContinuousLinearMap.id ℝ (E n)))) z := fun z =>
    (differentiableOnGtEval h (y - ε • z)).hasFDerivAt.comp z (((hasFDerivAt_id z).const_smul ε).const_sub y)
  have d : ∀ z, fderiv ℝ (fun z => f (y - ε • z)) z X = -ε • fderiv ℝ f (y - ε • z) X := fun z => by
    rw [(d0 z).fderiv]
    simp
  have e := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := (volume : Measure (E n))) (f := κ) (g := fun z => f (y - ε • z)) (v := X)
    (ikImpl hκ.test X (mvPolynomialPolynomial_2 (addBound_2 h) ε y)) (by
      simp only [d]
      exact integrableGt (addBound_2 hκ.test) (integralBound hκ.test) (((mvPolynomialPolynomial_2 (continuousFderiv_2 h) ε y).clm_apply continuous_const).const_smul _))
    (integrableGt (addBound_2 hκ.test) (integralBound hκ.test) (mvPolynomialPolynomial_2 (addBound_2 h) ε y))
    (by first | exact differentiableOnGtEval hκ.test | exact fun z _ => differentiableOnGtEval hκ.test z) (by first | exact fun z => (d0 z).differentiableAt | exact fun z _ => (d0 z).differentiableAt)
  rw [eq_inv_smul_iff₀ e0.ne', ← integral_smul, ← neg_inj, ← e, ← integral_neg]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only [d, ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, neg_smul, smul_neg, smul_comm ε]

theorem totalDegreeIffEval (avImpl : NormedAddCommGroupNormedSpace_20) (hκ : ContDiffTsupportCondition κ) (e0 : 0 < ε) (h : IsCompactContDiffCondition K f) (y : E n) :
    ‖fderiv ℝ (normedAddCommGroupNormedSpace κ ε f) y‖ ≤ ∫ z, (ε⁻¹ * ‖fderiv ℝ κ z‖) * ‖f (y - ε • z)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg fun z => by positivity) fun X => ?_
  rw [(zilberPinkConjectureEqToL avImpl hκ e0 h).2, ← integral_smul, ← integral_mul_const]
  refine norm_integral_le_of_norm_le ((integrableGtNorm (continuous_const.mul (continuousFderiv_2 hκ.test).norm) (evalEqOne hκ.test).mul_left h ε y).mul_const _)
    (.of_forall fun z => ?_)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 e0).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((fderiv ℝ κ z).le_opNorm X) (norm_nonneg _)) (inv_pos.2 e0).le).trans_eq ?_
  ring

theorem comapIffValuation_2 (avImpl : NormedAddCommGroupNormedSpace_20) (hκ : ContDiffTsupportCondition κ) (e0 : 0 < ε) (h : IsCompactContDiffCondition K f) {b : E n → F →L[ℝ] F} (hb : IsCompactContDiffCondition K₀ b) {B : ℝ}
    (hB : ∀ y, ‖fderiv ℝ b y‖ ≤ B) : ContDiff ℝ ∞ (fun y => b y (normedAddCommGroupNormedSpace κ ε f y) - normedAddCommGroupNormedSpace κ ε (fun z => b z (f z)) y) ∧
      ∀ y, ‖fderiv ℝ (fun y => b y (normedAddCommGroupNormedSpace κ ε f y) - normedAddCommGroupNormedSpace κ ε (fun z => b z (f z)) y) y‖ ≤
        ∫ z, (B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖)) * ‖f (y - ε • z)‖ := by
  have := FiniteDimensional.complete ℝ F
  have tb : IsCompactContDiffCondition K fun z => b z (f z) := ⟨h.1, hb.2.1.clm_apply h.2.1, fun y hy => by
    show b y (f y) = 0
    rw [h.2.2 y hy, map_zero]⟩
  obtain ⟨t1, d1⟩ := zilberPinkConjectureEqToL avImpl hκ e0 h
  obtain ⟨t2, d2⟩ := zilberPinkConjectureEqToL avImpl hκ e0 tb
  have constantZeroImpl : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨(hb.2.1.clm_apply t1.2.1).sub t2.2.1, fun y => ContinuousLinearMap.opNorm_le_bound _
    (integral_nonneg fun z => by have := hκ.nonneg z; positivity) fun X => ?_⟩
  have d : HasFDerivAt (fun y => b y (normedAddCommGroupNormedSpace κ ε f y) - normedAddCommGroupNormedSpace κ ε (fun z => b z (f z)) y) _ y :=
    ((differentiableOnGtEval hb y).hasFDerivAt.clm_apply (differentiableOnGtEval t1 y).hasFDerivAt).sub (differentiableOnGtEval t2 y).hasFDerivAt
  have i2Impl := integrableGtNorm (m := fun z => ‖fderiv ℝ κ z‖ * ‖z‖) ((continuousFderiv_2 hκ.test).norm.mul continuous_norm) (evalEqOne hκ.test).mul_right h ε y
  have u1 : ‖fderiv ℝ b y X (normedAddCommGroupNormedSpace κ ε f y)‖ ≤ B * ‖X‖ * ∫ z, κ z * ‖f (y - ε • z)‖ :=
    ((fderiv ℝ b y X).le_opNorm _).trans (mul_le_mul (((fderiv ℝ b y).le_opNorm X).trans (mul_le_mul_of_nonneg_right (hB y) (norm_nonneg _)))
      (matrixIdentity_5 hκ h y) (norm_nonneg _) (by positivity))
  have primrecGtUnpair : ‖b y (fderiv ℝ (normedAddCommGroupNormedSpace κ ε f) y X) - fderiv ℝ (normedAddCommGroupNormedSpace κ ε fun z => b z (f z)) y X‖ ≤
      B * ‖X‖ * ∫ z, (‖fderiv ℝ κ z‖ * ‖z‖) * ‖f (y - ε • z)‖ := by
    have i := ikImpl hκ.test X (mvPolynomialPolynomial_2 (addBound_2 h) ε y)
    rw [d1, d2, map_smul, ← (b y).integral_comp_comm i, ← smul_sub, ← integral_sub ((b y).integrable_comp i) (ikImpl hκ.test X (mvPolynomialPolynomial_2 (addBound_2 tb) ε y)),
      ← integral_smul, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (i2Impl.const_mul _) (.of_forall fun z => ?_)
    have l := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => differentiableOnGtEval hb x) (fun x _ => hB x) (Set.mem_univ (y - ε • z)) (Set.mem_univ y)
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg e0.le] at l
    rw [map_smul, ← smul_sub, ← ContinuousLinearMap.sub_apply, norm_smul, norm_smul, Real.norm_of_nonneg (inv_pos.2 e0).le]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul ((fderiv ℝ κ z).le_opNorm X) ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right l (norm_nonneg _))) (norm_nonneg _) (by positivity)) (inv_pos.2 e0).le).trans_eq ?_
    field_simp
  have e : ∫ z, (B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖)) * ‖f (y - ε • z)‖ =
      B * ((∫ z, κ z * ‖f (y - ε • z)‖) + ∫ z, (‖fderiv ℝ κ z‖ * ‖z‖) * ‖f (y - ε • z)‖) := by
    rw [← integral_add (integrableGtNorm (addBound_2 hκ.test) (integralBound hκ.test) h ε y) i2Impl, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z => by beta_reduce; ring)
  rw [d.fderiv, e]
  show ‖b y (fderiv ℝ (normedAddCommGroupNormedSpace κ ε f) y X) + fderiv ℝ b y X (normedAddCommGroupNormedSpace κ ε f y) - fderiv ℝ (normedAddCommGroupNormedSpace κ ε fun z => b z (f z)) y X‖ ≤ _
  rw [add_sub_right_comm]
  refine ((norm_add_le _ _).trans (add_le_add primrecGtUnpair u1)).trans_eq ?_
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : NormedAddCommGroupNormedSpaceCond n V)
theorem relIndexIdentity (D : E n →L[ℝ] V) (j : Fin n) : ‖(1 / 2 : ℂ) • (D (Pi.single j 1) - I • D (Pi.single j I))‖ ≤ ‖D‖ ∧
    ‖(1 / 2 : ℂ) • (D (Pi.single j 1) + I • D (Pi.single j I))‖ ≤ ‖D‖ := by
  have a : ‖D (Pi.single j 1)‖ ≤ ‖D‖ := by simpa [Pi.norm_single] using D.le_opNorm (Pi.single j 1)
  have b : ‖I • D (Pi.single j I)‖ ≤ ‖D‖ := by simpa [Pi.norm_single, norm_smul] using D.le_opNorm (Pi.single j I)
  have c : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [norm_smul, norm_smul, c]
  constructor
  · linarith [norm_sub_le (D (Pi.single j 1)) (I • D (Pi.single j I))]
  · linarith [norm_add_le (D (Pi.single j 1)) (I • D (Pi.single j I))]

theorem existsFderivContDiff : ∃ A : ℝ, 0 ≤ A ∧ ∀ u : E n → V, (∀ y, ‖G.contDiffAtInProof u y‖ ≤ A * ‖fderiv ℝ u y‖) ∧ (ContDiff ℝ ∞ u → Continuous (G.contDiffAtInProof u)) := by
  refine ⟨∑ j, ‖G.a j‖ + ∑ j, ‖G.b j‖, by positivity, fun u => ⟨fun y => ?_, fun h => ?_⟩⟩
  · rw [add_mul, Finset.sum_mul, Finset.sum_mul]
    exact (norm_add_le _ _).trans (add_le_add
      (norm_sum_le_of_le _ fun j _ => ((G.a j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (relIndexIdentity _ j).1 (norm_nonneg _)))
      (norm_sum_le_of_le _ fun j _ => ((G.b j).le_opNorm _).trans (mul_le_mul_of_nonneg_left (relIndexIdentity _ j).2 (norm_nonneg _))))
  · have c : ∀ X, Continuous fun y => fderiv ℝ u y X := fun X => (h.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_finset_sum _ fun j _ => (G.a j).continuous.comp (((c _).sub ((c _).const_smul I)).const_smul (1 / 2 : ℂ))).add
      (continuous_finset_sum _ fun j _ => (G.b j).continuous.comp (((c _).add ((c _).const_smul I)).const_smul (1 / 2 : ℂ)))
end NumberFieldFullCondition

open NumberFieldFullCondition in
theorem keyContinuousMap : NormedAddCommGroupNormedSpace_20 → ContDiffAtCondition_6 := by
  intro avImpl n V _ _ _ G κ hκ
  obtain ⟨A, A0Impl, hA⟩ := existsFderivContDiff G
  have key : ∀ {m : E n → ℝ}, Continuous m → HasCompactSupport m → (∀ z, 0 ≤ m z) → ∀ (ε : ℝ) (K : Set (E n)) (f u : E n → V), IsCompactContDiffCondition K f →
      ContDiff ℝ ∞ u → (∀ y, ‖fderiv ℝ u y‖ ≤ ∫ z, m z * ‖f (y - ε • z)‖) → l2Impl (G.contDiffAtInProof u) ≤ (∫ z, A * m z) * l2Impl f := fun {m} c s p ε K f u h hu l =>
    (avImpl n V V (E n) volume (fun z => ε • z) K f (by fun_prop) h).1 (fun z => A * m z) _ ((c.integrable_of_hasCompactSupport s).const_mul A)
      (fun z => mul_nonneg A0Impl (p z)) ((hA u).2 hu) fun y => ((hA u).1 y).trans ((mul_le_mul_of_nonneg_left (l y) A0Impl).trans_eq (by
        simp only [mul_assoc, integral_const_mul]))
  refine ⟨fun K₀ b hb => ?_, fun ε e0 => ?_⟩
  · have tb : IsCompactContDiffCondition K₀ fun y => ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (b y) :=
      ⟨hb.1, (ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ).contDiff.comp hb.2.1, fun y hy => by
        show ContinuousLinearMap.restrictScalarsL ℂ V V ℝ ℝ (b y) = 0
        rw [hb.2.2 y hy, map_zero]⟩
    obtain ⟨B, hB⟩ := (continuousFderiv_2 tb).bounded_above_of_compact_support ((integralBound tb).fderiv ℝ)
    have constantZeroImpl : 0 ≤ B := (norm_nonneg _).trans (hB 0)
    exact ⟨_, fun ε e0 K f h => key (m := fun z => B * (κ z + ‖fderiv ℝ κ z‖ * ‖z‖))
      (continuous_const.mul ((addBound_2 hκ.test).add ((continuousFderiv_2 hκ.test).norm.mul continuous_norm))) ((integralBound hκ.test).add (evalEqOne hκ.test).mul_right).mul_left
      (fun z => by have := hκ.nonneg z; positivity) ε K f _ h (comapIffValuation_2 avImpl hκ e0 h tb hB).1 (comapIffValuation_2 avImpl hκ e0 h tb hB).2⟩
  · have c : Continuous fun z => ε⁻¹ * ‖fderiv ℝ κ z‖ := continuous_const.mul (continuousFderiv_2 hκ.test).norm
    have s : HasCompactSupport fun z => ε⁻¹ * ‖fderiv ℝ κ z‖ := (evalEqOne hκ.test).mul_left
    have p : ∀ z, 0 ≤ ε⁻¹ * ‖fderiv ℝ κ z‖ := fun z => mul_nonneg (inv_pos.2 e0).le (norm_nonneg _)
    obtain ⟨C₁, h1⟩ := submoduleEqTop (F := V) (addBound_2 hκ.test) (integralBound hκ.test) hκ.nonneg e0
    obtain ⟨C₂, h2⟩ := submoduleEqTop (F := V) c s p e0
    refine ⟨max (∫ z, A * (ε⁻¹ * ‖fderiv ℝ κ z‖)) (max C₁ C₂), fun K f h => ?_⟩
    have analyticAtInProof : 0 ≤ l2Impl f := Real.sqrt_nonneg _
    exact ⟨(key c s p ε K f _ h (zilberPinkConjectureEqToL avImpl hκ e0 h).1.2.1 (totalDegreeIffEval avImpl hκ e0 h)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) analyticAtInProof), fun y =>
      ⟨((matrixIdentity_5 hκ h y).trans (h1 K f h y)).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) analyticAtInProof),
        ((totalDegreeIffEval avImpl hκ e0 h y).trans (h2 K f h y)).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) analyticAtInProof)⟩⟩
end ProjectiveVarieties.Hodge
