import P.ShafarevichVarieties.ProjectiveImmersions.SourceFderiv

set_option autoImplicit false
noncomputable section
open Filter Topology Complex
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace ProjectiveVarieties.Hodge.xNeZeroIsHomogeneousXNotMem
variable {n N : ℕ}
theorem matrixIdentity_173 (x u v : E N) : matrixInProof x (u + v) = matrixInProof x u + matrixInProof x v := dotProduct_add _ _ _
theorem matrixIdentity_9 (x : E N) (a : ℂ) (u : E N) : matrixInProof x (a • u) = a * matrixInProof x u := dotProduct_smul _ _ _
theorem starEqMatrix_4 (x y : E N) : star (matrixInProof x y) = matrixInProof y x := by simp [matrixInProof, dotProduct, mul_comm]
theorem matrixIdentity_878 (x u v : E N) : matrixInProof (u + v) x = matrixInProof u x + matrixInProof v x := by rw [← starEqMatrix_4, matrixIdentity_173, star_add, starEqMatrix_4, starEqMatrix_4]
theorem matrixEqStar_6 (x : E N) (a : ℂ) (u : E N) : matrixInProof (a • u) x = star a * matrixInProof u x := by rw [← starEqMatrix_4, matrixIdentity_9, star_mul', starEqMatrix_4]
theorem matrixPos_6 {x : E N} (h : x ≠ 0) : 0 < matrixInProof x x := dotProduct_star_self_pos_iff.2 h
def subringInProof_4 (x₀ x u' : E N) : E N →ₗ[ℂ] ℂ where
  toFun u := matrixInProof u' u / matrixInProof x₀ x - matrixInProof x₀ u * matrixInProof u' x / matrixInProof x₀ x ^ 2
  map_add' u v := by rw [matrixIdentity_173, matrixIdentity_173]; ring
  map_smul' a u := by rw [matrixIdentity_9, matrixIdentity_9, RingHom.id_apply, smul_eq_mul]; ring
theorem subringEqZero_4 {x₀ x : E N} (h : matrixInProof x₀ x ≠ 0) (u' : E N) : subringInProof_4 x₀ x u' x = 0 := by
  show matrixInProof u' x / matrixInProof x₀ x - matrixInProof x₀ x * matrixInProof u' x / matrixInProof x₀ x ^ 2 = 0
  field_simp
  ring
theorem subringIdentity_43 (x₀ x u' : E N) (D : E n →L[ℂ] E N) (w : E n) : subringInProof_4 x₀ x u' (D w) = ∑ j, w j * subringInProof_4 x₀ x u' (D (Pi.single j 1)) := by
  conv_lhs => rw [pi_eq_sum_univ' w]
  simp only [map_sum, map_smul, smul_eq_mul]
theorem subringIdentity_22 {x₀ x : E N} (h : matrixInProof x₀ x ≠ 0) (u' : E N) (D : E n →L[ℂ] E N) (a : ℂ) (w : E n) :
    subringInProof_4 x₀ x u' (a • x + D w) = ∑ j, w j * subringInProof_4 x₀ x u' (D (Pi.single j 1)) := by
  rw [map_add, map_smul, subringEqZero_4 h, smul_zero, zero_add, subringIdentity_43]
theorem starEqMatrix_3 (x u u' : E N) : star (matrixInProof_140 x u u') = matrixInProof_140 x u' u := by
  simp only [matrixInProof_140, star_sub, star_div₀, star_mul', star_pow, starEqMatrix_4]
  ring
theorem matrixIdentity_940 (x v : E N) (D : E n →L[ℂ] E N) (u : E n) : matrixInProof_140 x v (D u) = ∑ l, matrixInProof_140 x v (D (Pi.single l 1)) * star (u l) := by
  rw [← starEqMatrix_3, show matrixInProof_140 x (D u) v = _ from subringIdentity_43 x x v D u, star_sum]
  exact Finset.sum_congr rfl fun l _ => (star_mul _ _).trans (congrArg (· * star (u l)) (starEqMatrix_3 x _ v))
theorem centerInvariant (p : E n → E N) (y w u : E n) : matrixInProof_140 (p y) (fderiv ℂ p y w) (fderiv ℂ p y u) = w ⬝ᵥ finiteDimensionalAdjoin p y *ᵥ star u :=
  (subringIdentity_43 _ _ _ _ w).trans (Finset.sum_congr rfl fun j _ => congrArg (w j * ·) (matrixIdentity_940 (p y) _ _ u))
theorem fderivIdentity {s : ℂ} (s0 : s ≠ 0) {x : E N} (x0 : x ≠ 0) (u u' : E N) (a b : ℂ) : matrixInProof_140 (s • x) (s • u + a • x) (s • u' + b • x) = matrixInProof_140 x u u' := by
  have r := (matrixPos_6 x0).ne'
  have t : star s ≠ 0 := star_ne_zero.2 s0
  simp only [matrixInProof_140, matrixIdentity_173, matrixIdentity_878, matrixIdentity_9, matrixEqStar_6]
  generalize star s = s' at t
  field_simp
  ring
theorem aIdentity {x u : E N} (x0 : x ≠ 0) (h : ∀ a : ℂ, a • x + u ≠ 0) : 0 < matrixInProof_140 x u u := by
  have r := matrixPos_6 x0
  obtain ⟨a, z⟩ : ∃ a : ℂ, matrixInProof x (u + a • x) = 0 := ⟨-(matrixInProof x u / matrixInProof x x), by rw [matrixIdentity_173, matrixIdentity_9, neg_mul, div_mul_cancel₀ _ r.ne', add_neg_cancel]⟩
  have e := fderivIdentity one_ne_zero x0 u u a a
  rw [one_smul, one_smul] at e
  rw [← e, matrixInProof_140, z, zero_mul, zero_div, sub_zero, div_eq_mul_inv]
  exact mul_pos (matrixPos_6 ((add_comm _ _).trans_ne (h a))) (RCLike.inv_pos_of_pos r)
theorem zModMatrix {M : FlipCondition n} (h : M.det ≠ 0) (b w : E n) : b ᵥ* M⁻¹ = w ↔ b = w ᵥ* M :=
  ⟨fun e => by rw [← e, vecMul_vecMul, nonsing_inv_mul _ h.isUnit, vecMul_one], fun e => by rw [e, vecMul_vecMul, mul_nonsing_inv _ h.isUnit, vecMul_one]⟩

section
variable {𝕜 X : Type} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {k : WithTop ℕ∞} {y : X} {M : X → FlipCondition n}
theorem contDiffAtGtDet (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) : ContDiffAt 𝕜 k (fun z => (M z).det) y := by
  simp only [det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => h _ _)
theorem contDiffAtGt_5 (h : ∀ i j, ContDiffAt 𝕜 k (M · i j) y) (d : (M y).det ≠ 0) {b : X → E n} (hb : ∀ i, ContDiffAt 𝕜 k (b · i) y) (j : Fin n) :
    ContDiffAt 𝕜 k (fun z => (b z ᵥ* (M z)⁻¹) j) y := by
  show ContDiffAt 𝕜 k (fun z => ∑ i, b z i * (M z)⁻¹ i j) y
  refine ContDiffAt.sum fun i _ => (hb i).mul ?_
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, adjugate_apply]
  refine ((contDiffAtGtDet h).inv d).mul (contDiffAtGtDet fun i' j' => ?_)
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact h _ _
theorem contDiffAtGtSubring_2 {x₀ x u u' : X → E N} (h : ∀ a ∈ [x₀, u'], ∀ b ∈ [x, u], ContDiffAt 𝕜 k (fun z => matrixInProof (a z) (b z)) y) (r : matrixInProof (x₀ y) (x y) ≠ 0) :
    ContDiffAt 𝕜 k (fun z => subringInProof_4 (x₀ z) (x z) (u' z) (u z)) y := by
  have a := (h x₀ (by simp) x (by simp)).inv r
  have e : (fun z => subringInProof_4 (x₀ z) (x z) (u' z) (u z)) = fun z => matrixInProof (u' z) (u z) * (matrixInProof (x₀ z) (x z))⁻¹ - matrixInProof (x₀ z) (u z) * matrixInProof (u' z) (x z) * (matrixInProof (x₀ z) (x z))⁻¹ ^ 2 :=
    funext fun z => by rw [inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv]; rfl
  rw [e]
  exact ((h u' (by simp) u (by simp)).mul a).sub (((h x₀ (by simp) u (by simp)).mul (h u' (by simp) x (by simp))).mul (a.pow 2))
end

variable {p Y f g : E n → E N} {y : E n}
theorem contDiffAtGtMatrix_4 (hf : ContDiffAt ℝ ∞ f y) (hg : ContDiffAt ℝ ∞ g y) : ContDiffAt ℝ ∞ (fun z => matrixInProof (f z) (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => conjCLE (f z i) * g z i) fun i _ =>
    (conjCLE.contDiff.contDiffAt.comp y (contDiffAt_pi.1 hf i)).mul (contDiffAt_pi.1 hg i)
theorem contDiffAtGtMatrix_3 (x : E N) (hg : AnalyticAt ℂ g y) : ContDiffAt ℂ ω (fun z => matrixInProof x (g z)) y :=
  ContDiffAt.sum (s := Finset.univ) (f := fun i z => star (x i) * g z i) fun i _ => contDiffAt_const.mul (contDiffAt_pi.1 hg.contDiffAt i)
theorem contDiffAtInProof_7 (h : AnalyticAt ℂ f y) : ContDiffAt ℝ ∞ f y := h.contDiffAt.restrict_scalars ℝ
theorem analyticAtInProof_15 (h : AnalyticAt ℂ p y) (j : Fin n) : AnalyticAt ℂ (natAbsEqFactorial p · j) y :=
  ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).analyticAt _).comp h.fderiv
theorem contDiffAtGtMatrix_6 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : ContDiffAt ℝ ∞ f y) (l : Fin n) : ContDiffAt ℝ ∞ (fun z => matrixInProof_140 (p z) (f z) (natAbsEqFactorial p z l)) y := by
  have a := contDiffAtInProof_7 hp
  have b := contDiffAtInProof_7 (analyticAtInProof_15 hp l)
  refine contDiffAtGtSubring_2 (x₀ := p) (x := p) (u := f) (u' := (natAbsEqFactorial p · l)) ?_ (matrixPos_6 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨contDiffAtGtMatrix_4 a a, contDiffAtGtMatrix_4 a hf⟩, contDiffAtGtMatrix_4 b a, contDiffAtGtMatrix_4 b hf⟩
theorem contDiffAtGtSubring (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hf : AnalyticAt ℂ f y) (u' : E N) : ContDiffAt ℂ ω (fun z => subringInProof_4 (p y) (p z) u' (f z)) y := by
  refine contDiffAtGtSubring_2 (x₀ := fun _ => p y) (x := p) (u := f) (u' := fun _ => u') ?_ (matrixPos_6 p0).ne'
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨contDiffAtGtMatrix_3 _ hp, contDiffAtGtMatrix_3 _ hf⟩, contDiffAtGtMatrix_3 _ hp, contDiffAtGtMatrix_3 _ hf⟩
theorem hasFDerivAtEqMatrix (hf : AnalyticAt ℂ f y) (hg : AnalyticAt ℂ g y) : ∃ L : E n →L[ℝ] ℂ, HasFDerivAt (fun z => matrixInProof (f z) (g z)) L y ∧
    ∀ v, L v = matrixInProof (fderiv ℂ f y v) (g y) + matrixInProof (f y) (fderiv ℂ g y v) := by
  have a := hasFDerivAt_pi'.1 (hf.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  have b := hasFDerivAt_pi'.1 (hg.differentiableAt.hasFDerivAt.restrictScalars ℝ)
  refine ⟨_, HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => (conjCLE.hasFDerivAt.comp y (a i)).fun_mul (b i), fun v => ?_⟩
  rw [_root_.sum_apply, matrixInProof, matrixInProof, dotProduct, dotProduct, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  show star (f y i) * fderiv ℂ g y v i + g y i * star (fderiv ℂ f y v i) = star (fderiv ℂ f y v i) * g y i + star (f y i) * fderiv ℂ g y v i
  ring
theorem matrixIdentity_680 (hp : AnalyticAt ℂ p y) (p0 : p y ≠ 0) (hg : AnalyticAt ℂ g y) (l : Fin n) :
    isPullbackSpec l (fun z => matrixInProof (p z) (g z) / matrixInProof (p z) (p z)) y = matrixInProof_140 (p y) (g y) (natAbsEqFactorial p y l) ∧
    primrecGtEncode l (fun z => matrixInProof (p z) (g z) / matrixInProof (p z) (p z)) y = matrixInProof (p y) (natAbsEqFactorial g y l) / matrixInProof (p y) (p y) - matrixInProof (p y) (g y) * matrixInProof (p y) (natAbsEqFactorial p y l) / matrixInProof (p y) (p y) ^ 2 := by
  have r := (matrixPos_6 p0).ne'
  obtain ⟨A, hA, eA⟩ := hasFDerivAtEqMatrix hp hg
  obtain ⟨R, hR, eRImpl⟩ := hasFDerivAtEqMatrix hp hp
  have h := (hA.fun_mul ((hasDerivAt_inv r).comp_hasFDerivAt y hR)).fderiv
  have e : ∀ v, fderiv ℝ (fun z => matrixInProof (p z) (g z) / matrixInProof (p z) (p z)) y v = matrixInProof (p y) (g y) * (-(matrixInProof (p y) (p y) ^ 2)⁻¹ * R v) + (matrixInProof (p y) (p y))⁻¹ * A v := fun v => by
    simp only [div_eq_mul_inv]
    exact congrArg (· v) h
  have s : (Pi.single l I : E n) = I • (Pi.single l 1 : E n) := funext fun i => by simp [Pi.single_apply]
  have e1 := e (Pi.single l 1)
  have e2 := e (Pi.single l I)
  rw [eA, eRImpl] at e1 e2
  conv_rhs at e2 => rw [s, map_smul, map_smul, matrixEqStar_6, matrixEqStar_6, matrixIdentity_9, matrixIdentity_9, show star I = -I from conj_I]
  constructor
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a + I * b)) e1 e2).trans ?_
    simp only [matrixInProof_140, natAbsEqFactorial]
    linear_combination (matrixInProof (p y) (g y) * (matrixInProof (p y) (p y) ^ 2)⁻¹ * (matrixInProof (fderiv ℂ p y (Pi.single l 1)) (p y) - matrixInProof (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (matrixInProof (p y) (p y))⁻¹ * (matrixInProof (p y) (fderiv ℂ g y (Pi.single l 1)) - matrixInProof (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
  · refine (congrArg₂ (fun a b : ℂ => 1 / 2 * (a - I * b)) e1 e2).trans ?_
    simp only [natAbsEqFactorial]
    linear_combination -(matrixInProof (p y) (g y) * (matrixInProof (p y) (p y) ^ 2)⁻¹ * (matrixInProof (fderiv ℂ p y (Pi.single l 1)) (p y) - matrixInProof (p y) (fderiv ℂ p y (Pi.single l 1))) +
      (matrixInProof (p y) (p y))⁻¹ * (matrixInProof (p y) (fderiv ℂ g y (Pi.single l 1)) - matrixInProof (fderiv ℂ p y (Pi.single l 1)) (g y))) / 2 * I_mul_I
theorem ddImpl (hp : AnalyticAt ℂ p y) (j k : Fin n) : natAbsEqFactorial (natAbsEqFactorial p · j) y k = natAbsEqFactorial (natAbsEqFactorial p · k) y j := by
  have e : ∀ j k : Fin n, natAbsEqFactorial (natAbsEqFactorial p · j) y k = fderiv ℂ (fderiv ℂ p) y (Pi.single k 1) (Pi.single j 1) := fun j k =>
    congrArg (· (Pi.single k 1)) ((ContinuousLinearMap.apply ℂ (E N) (Pi.single j 1 : E n)).hasFDerivAt.comp y hp.fderiv.differentiableAt.hasFDerivAt).fderiv
  rw [e, e]
  exact hp.contDiffAt.isSymmSndFDerivAt_of_omega _ _

variable (h : AnalyticAtFderivCondition_2 p y)
include h
theorem nz : p y ≠ 0 := fun z => one_ne_zero (h.2 1 0 (by rw [z, smul_zero, map_zero, add_zero])).1
theorem pderivEqTotalDegree : (finiteDimensionalAdjoin p y).PosDef := by
  refine posDef_iff_dotProduct_mulVec.2 ⟨Matrix.ext fun i j => starEqMatrix_3 _ _ _, fun w finsuppStrictBound => ?_⟩
  have := aIdentity (nz h) (u := fderiv ℂ p y (star w)) fun a z => finsuppStrictBound (star_eq_zero.1 (h.2 a _ z).2)
  rwa [centerInvariant, star_star] at this
theorem vandermondeGtDet : (finiteDimensionalAdjoin p y).det ≠ 0 := ((isUnit_iff_isUnit_det _).1 (pderivEqTotalDegree h).isUnit).ne_zero
theorem contDiffAtInProof_15 (i j : Fin n) : ContDiffAt ℝ ∞ (finiteDimensionalAdjoin p · i j) y := contDiffAtGtMatrix_6 h.1 (nz h) (contDiffAtInProof_7 (analyticAtInProof_15 h.1 i)) j
theorem ev : ∀ᶠ z in 𝓝 y, AnalyticAtFderivCondition_2 p z := by
  filter_upwards [h.1.eventually_analyticAt, h.1.continuousAt.eventually_ne (nz h), (contDiffAtGtDet (contDiffAtInProof_15 h)).continuousAt.eventually_ne (vandermondeGtDet h)] with z a b c
  refine ⟨a, fun t w e => ?_⟩
  have : (0 : E n) = w ᵥ* finiteDimensionalAdjoin p z := funext fun l => (map_zero _).symm.trans ((congrArg (subringInProof_4 (p z) (p z) (natAbsEqFactorial p z l)) e).symm.trans (subringIdentity_22 (matrixPos_6 b).ne' _ _ t w))
  have finsuppStrictBound : w = 0 := ((zModMatrix c 0 w).2 this).symm.trans (zero_vecMul _)
  rw [finsuppStrictBound, map_zero, add_zero] at e
  exact ⟨(smul_eq_zero.1 e).resolve_right b, finsuppStrictBound⟩
theorem degreeEqValuation (Y : E n → E N) (w : E n) : evalEqZero_12 p Y y = w ↔ ∀ u, matrixInProof_140 (p y) (Y y - fderiv ℂ p y w) (fderiv ℂ p y u) = 0 := by
  have e : ∀ l, matrixInProof_140 (p y) (Y y - fderiv ℂ p y w) (natAbsEqFactorial p y l) = matrixInProof_140 (p y) (Y y) (natAbsEqFactorial p y l) - (w ᵥ* finiteDimensionalAdjoin p y) l := fun l =>
    (map_sub (subringInProof_4 (p y) (p y) (natAbsEqFactorial p y l)) _ _).trans (congrArg (matrixInProof_140 (p y) (Y y) (natAbsEqFactorial p y l) - ·) (subringIdentity_43 _ _ _ _ w))
  refine (zModMatrix (vandermondeGtDet h) _ w).trans ⟨fun a u => ?_, fun a => funext fun l => sub_eq_zero.1 ((e l).symm.trans (a _))⟩
  rw [matrixIdentity_940]
  exact Finset.sum_eq_zero fun l _ => mul_eq_zero_of_left ((e l).trans (sub_eq_zero.2 (congrFun a l))) _
theorem analyticAtInProof_56 (hY : AnalyticAt ℂ Y y) (t : ∀ᶠ z in 𝓝 y, ∃ (a : ℂ) (u : E n), Y z = a • p z + fderiv ℂ p z u) : AnalyticAt ℂ (evalEqZero_12 p Y) y := by
  let M : E n → FlipCondition n := fun z => Matrix.of fun j l => subringInProof_4 (p y) (p z) (natAbsEqFactorial p y l) (natAbsEqFactorial p z j)
  have hM : ∀ i j, ContDiffAt ℂ ω (M · i j) y := fun i j => contDiffAtGtSubring h.1 (nz h) (analyticAtInProof_15 h.1 i) _
  have d : (M y).det ≠ 0 := vandermondeGtDet h
  have a : ContDiffAt ℂ ω (fun z => (fun l => subringInProof_4 (p y) (p z) (natAbsEqFactorial p y l) (Y z)) ᵥ* (M z)⁻¹) y :=
    contDiffAt_pi.2 (contDiffAtGt_5 hM d (b := fun z l => subringInProof_4 (p y) (p z) (natAbsEqFactorial p y l) (Y z)) fun l => contDiffAtGtSubring h.1 (nz h) hY _)
  refine a.analyticAt.congr ?_
  filter_upwards [t, ev h, (contDiffAtGtDet hM).continuousAt.eventually_ne d, (contDiffAtGtMatrix_3 (p y) h.1).continuousAt.eventually_ne (matrixPos_6 (nz h)).ne'] with z ⟨c, u, e⟩ i d r
  refine ((zModMatrix d _ u).2 (funext fun l => ?_)).trans ((zModMatrix (vandermondeGtDet i) _ u).2 (funext fun l => ?_)).symm
  · rw [e]
    exact subringIdentity_22 r _ _ c u
  · rw [e]
    exact subringIdentity_22 (matrixPos_6 (nz i)).ne' _ _ c u
theorem algebraicIndependentEqZero (p' Y' : E n → E N) (τ : E n → E n) (s : E n → ℂ) (a : ℂ) (h' : AnalyticAtFderivCondition_2 p' (τ y)) (hτ : AnalyticAt ℂ τ y) (hs : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) : finiteDimensionalAdjoin p y = pull (fderiv ℝ τ y) (finiteDimensionalAdjoin p' (τ y)) ∧
      (Y' (τ y) = s y • Y y + a • p y → evalEqZero_12 p' Y' (τ y) = fderiv ℝ τ y (evalEqZero_12 p Y y)) := by
  have e0 := e.self_of_nhds
  have s0 : s y ≠ 0 := fun z => nz h' (by rw [e0, z, zero_smul])
  have d1 := h'.1.differentiableAt.hasFDerivAt.comp y hτ.differentiableAt.hasFDerivAt
  have d2 := hs.differentiableAt.hasFDerivAt.fun_smul h.1.differentiableAt.hasFDerivAt
  have d : ∀ w, fderiv ℂ p' (τ y) (fderiv ℂ τ y w) = s y • fderiv ℂ p y w + fderiv ℂ s y w • p y := fun w =>
    congrArg (· w) (d1.unique (d2.congr_of_eventuallyEq e))
  rw [(hτ.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
  refine ⟨Matrix.ext fun j l => ?_, fun mvPolynomialInProof_12 => (degreeEqValuation h' Y' (fderiv ℂ τ y (evalEqZero_12 p Y y))).2 fun u => ?_⟩
  · have := centerInvariant p' (τ y) (fderiv ℂ τ y (Pi.single j 1)) (fderiv ℂ τ y (Pi.single l 1))
    rw [d, d, e0, fderivIdentity s0 (nz h)] at this
    rw [pull, Matrix.mul_assoc]
    exact this
  · have i : Function.Injective (fderiv ℂ τ y : E n →ₗ[ℂ] E n) := (injective_iff_map_eq_zero _).2 fun w z => by
      have := d w
      rw [show fderiv ℂ τ y w = 0 from z, map_zero, ← map_smul, add_comm] at this
      exact (smul_eq_zero.1 (h.2 _ _ this.symm).2).resolve_left s0
    obtain ⟨u, rfl⟩ : ∃ v, fderiv ℂ τ y v = u := LinearMap.surjective_of_injective i u
    rw [d, d, e0, mvPolynomialInProof_12, add_sub_add_comm, ← smul_sub, ← sub_smul, fderivIdentity s0 (nz h)]
    exact (degreeEqValuation h Y _).1 rfl u
end ProjectiveVarieties.Hodge.xNeZeroIsHomogeneousXNotMem

namespace ProjectiveVarieties.Hodge
open xNeZeroIsHomogeneousXNotMem
theorem monoContDiffAtPi : PosDefMatrixCondition := by
  intro n N p Y y h
  refine ⟨xNeZeroIsHomogeneousXNotMem.ev h, pderivEqTotalDegree h, (xNeZeroIsHomogeneousXNotMem.ev h).mono fun z i => ⟨contDiffAt_pi.2 fun j => ?_, fun j k => ⟨(matrixIdentity_680 i.1 (nz i) (analyticAtInProof_15 i.1 j) k).1, ?_⟩⟩, fun w => congrArg re (centerInvariant p y w w).symm, degreeEqValuation h Y,
    fun hY => contDiffAt_pi.2 (contDiffAtGt_5 (contDiffAtInProof_15 h) (vandermondeGtDet h) (b := fun z l => matrixInProof_140 (p z) (Y z) (natAbsEqFactorial p z l)) (contDiffAtGtMatrix_6 h.1 (nz h) hY)),
    fun hY => ⟨fun l => (matrixIdentity_680 h.1 (nz h) hY l).1.trans (congrFun ((zModMatrix (vandermondeGtDet h) _ _).1 (rfl : evalEqZero_12 p Y y = _)) l), analyticAtInProof_56 h hY⟩, xNeZeroIsHomogeneousXNotMem.algebraicIndependentEqZero h⟩
  · simp only [contDiffAtIdentity, div_eq_mul_inv]
    exact (contDiffAtGtMatrix_4 (contDiffAtInProof_7 i.1) (contDiffAtInProof_7 (analyticAtInProof_15 i.1 j))).mul ((contDiffAtGtMatrix_4 (contDiffAtInProof_7 i.1) (contDiffAtInProof_7 i.1)).inv (matrixPos_6 (nz i)).ne')
  · refine (matrixIdentity_680 i.1 (nz i) (analyticAtInProof_15 i.1 j) k).2.trans (Eq.trans ?_ (matrixIdentity_680 i.1 (nz i) (analyticAtInProof_15 i.1 k) j).2.symm)
    rw [ddImpl i.1 j k, mul_comm]
end ProjectiveVarieties.Hodge
