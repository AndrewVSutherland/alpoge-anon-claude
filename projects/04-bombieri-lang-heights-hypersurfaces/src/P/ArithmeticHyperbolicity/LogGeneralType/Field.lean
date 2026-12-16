import P.ArithmeticHyperbolicity.PlurisubharmonicWeights.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.MatrixDependent
import P.ArithmeticHyperbolicity.LogGeneralType.DerivAnalyticAt
import P.ArithmeticHyperbolicity.LogGeneralType.Matrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic

open StepProofs.ConeConditionCondition.AnalyticAtIffEventuallyTheory StepProofs.ConeConditionCondition.DerivFunSmulContDiffAtLogTheory
  StepProofs.ConeConditionCondition.MatrixVecMulVecConjTransposeTheory MvPolynomial

variable {N n R : ℕ}

private def field (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : Space N) : Space N :=
  fun l => eval y (σ i l)

private def cardMvPolynomial_2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin N)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin N)).symm m b)).det

private lemma evalEqInl (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : Space N) : (fun m => eval y (cardMvPolynomial_2 σ μ m)) = inlInProof_3 (fun a => field σ (μ a) y) := by
  funext m
  simp only [cardMvPolynomial_2, inlInProof_3, adjugateEqPerm, field]
  rw [RingHom.map_det]
  rfl

private def inlSpace (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : Space N) : ℝ :=
  measurableEqCons (inlInProof_3 fun a => field σ (μ a) y) (matrixDependent (cardMvPolynomial_2 σ μ) y *ᵥ W)

private def matrixInProof_530 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y : Space N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (matrixDependent (cardMvPolynomial_2 σ μ) y * matrixInProof_437 (fun a => field σ (μ a) y))ᴴ *
    matrixInProof_504 (inlInProof_3 fun a => field σ (μ a) y) *
      (matrixDependent (cardMvPolynomial_2 σ μ) y * matrixInProof_437 (fun a => field σ (μ a) y))

private lemma starEqInlSpace (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y V : Space N) : star V ⬝ᵥ matrixInProof_530 σ μ y *ᵥ V =
      (inlSpace σ μ y (matrixInProof_437 (fun a => field σ (μ a) y) *ᵥ V) : ℂ) := by
  rw [matrixInProof_530, starIdentity_20, starIdentity_19, inlSpace,
    ← mulVec_mulVec]

private lemma normIdentity_11 (y V : Space N) (a : ℂ) : measurableEqCons y (a • V) = ‖a‖ ^ 2 * measurableEqCons y V := by
  simp only [measurableEqCons, detIdentity, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma inlSpaceIdentity (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : Space N) (a : ℂ) : inlSpace σ μ y (a • W) = ‖a‖ ^ 2 * inlSpace σ μ y W := by
  rw [inlSpace, mulVec_smul, normIdentity_11, inlSpace]

private lemma dotProductSmulSmulZero {C : Cone N n} {y V : Space N} (h : C.EqnCondition y V) (a : ℂ) :
    C.EqnCondition y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ ν : Fin (n + 1) → Fin R}

private lemma eqnConditionField (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space N} (hy : y ∈ C.pts) (i : Fin R) : C.EqnCondition y (field σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma submoduleIff_16 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (W : Space N) :
    W ∈ Submodule.span ℂ (Set.range fun a => field σ (μ a) y) ↔ C.EqnCondition y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => eqnConditionField hs hy _, hμ⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨μ a, rfl⟩

private lemma linearIndependentGtField_2 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space N} (hy : y ∈ C.pts) : ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := by
  obtain ⟨-, ⟨V, hV⟩, hValueEqBy, -⟩ := (hC N n C).2.2 y hy
  have hspImpl : Submodule.span ℂ (Set.range fun i => field σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact hValueEqBy _ hV _ (eqnConditionField hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, hExistsLinearIndependentSpace, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => field σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [hExistsLinearIndependentSpace, hspImpl, h2] at h1
    simpa using h1.symm
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  exact hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective

private lemma continuousGtInl_2 (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => inlInProof_3 fun a => field σ (μ a) y := by
  have : (fun y => inlInProof_3 fun a => field σ (μ a) y) = fun y m => eval y (cardMvPolynomial_2 σ μ m) :=
    funext fun y => (evalEqInl σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma linearIndependentGtField (hG : DepLamAllDepData) {y : Space N} (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => field σ (μ a) x :=
  ((continuousGtInl_2 σ μ).continuousAt.eventually_ne ((inlIffLinearIndependent hG _).2 hμ)).mono
    fun _ hx => (inlIffLinearIndependent hG _).1 hx

private lemma derivInProof_2 {X : ℂ → Space N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (hpts : ∀ᶠ t in 𝓝 z, X t ∈ C.pts) : C.EqnCondition (X z) (deriv X z) := by
  intro j
  have h1 := hasDerivAtGtMvPolynomial_2 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := hpts.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

private lemma fieldGt (hG : DepLamAllDepData)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → Space N} {z : ℂ} (hX : ContinuousAt X z) (hpts : ∀ᶠ t in 𝓝 z, X t ∈ C.pts)
    (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    ∀ᶠ t in 𝓝 z, C.OrthonormalCondition (X t) (fun a => field σ (μ a) (X t)) := by
  filter_upwards [hpts, hX.tendsto.eventually (linearIndependentGtField hG hμ)] with t ht hvImpl
  exact ⟨ht, fun a => eqnConditionField hs ht _, hvImpl⟩

private lemma fderivEqInlSpace (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {X : ℂ → Space N} {B : ℂ → Fin (n + 1) → Space N} {z : ℂ} (hX : AnalyticAt ℂ X z) (hB : AnalyticAt ℂ B z)
    (hF : ∀ᶠ t in 𝓝 z, C.OrthonormalCondition (X t) (B t)) (hμ : LinearIndependent ℂ fun a => field σ (μ a) (X z)) :
    fderivInProof (fun t => Real.log (cardEqT (B t))) z 1 = inlSpace σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => field σ (μ a) (X t)) z :=
    analyticAtGtEval_3 (fun a l => σ (μ a) l) hX
  have hspanImpl : ∀ᶠ t in 𝓝 z, ∀ a, field σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t)) :=
    hF.mono fun t ht a => ((hC N n C).2.2 (X t) ht.1).2.2.1 (B t) ht _ (eqnConditionField hs ht.1 _)
  rw [fderivEqInl hL hG hB hF.self_of_nhds.2.2,
    inlIdentity_43 hG hB hB' hF.self_of_nhds.2.2 hμ hspanImpl]
  have : (fun t => inlInProof_3 fun a => field σ (μ a) (X t)) = fun t m => eval (X t) (cardMvPolynomial_2 σ μ m) :=
    funext fun t => (evalEqInl σ μ (X t)).symm
  rw [this, (hasDerivAtGtEval_3 (cardMvPolynomial_2 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma isAdmissibleEqRange (hC : ConeIsCompactCondition) {y W : Space N} (hy : y ∈ C.pts) (hW : C.EqnCondition y W) :
    ∃ X : ℂ → Space N, AnalyticAt ℂ X 0 ∧ X 0 = y ∧ deriv X 0 = W ∧ ∀ᶠ t in 𝓝 0, X t ∈ C.pts := by
  obtain ⟨-, ⟨V, hV⟩, hValueEqBy, hCLeHi, -⟩ := (hC N n C).2.2 y hy
  obtain ⟨χ, hEvalSubringEqZero, matrixInProof_954, hValue_4⟩ := hCLeHi V hV
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (hValueEqBy _ hV W hW)
  set b : Space n := fun j => c j.succ
  have hValueEqZero_20 : χ 0 = y := by simpa [spaceInProof] using congrFun matrixInProof_954 0
  have hb : b = ∑ j, b j • tendstoGtAtTop_3 j := by
    ext i
    simp [tendstoGtAtTop_3, Pi.single_apply]
  have hderImpl : fderiv ℂ χ 0 b = ∑ j, c j.succ • V j := by
    conv_lhs => rw [hb]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    simpa [spaceInProof] using congrFun matrixInProof_954 j.succ
  have h1 : HasDerivAt (fun t : ℂ => 1 + t * c 0) (c 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (c 0)).const_add 1
  have h2 : HasDerivAt (fun t : ℂ => t • b) ((1 : ℂ) • b) 0 := (hasDerivAt_id (0 : ℂ)).smul_const b
  have h3 : HasDerivAt (fun t : ℂ => χ (t • b)) (fderiv ℂ χ 0 ((1 : ℂ) • b)) 0 :=
    hEvalSubringEqZero.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h2 (by simp)
  have ht : Tendsto (fun t : ℂ => t • b) (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun t : ℂ => t • b := by fun_prop
    simpa using hcont.tendsto 0
  have hNeInProof : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t * c 0 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp)
  refine ⟨fun t => (1 + t * c 0) • χ (t • b), ?_, by simp [hValueEqZero_20], ?_, ?_⟩
  · exact (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).smul
      (hEvalSubringEqZero.comp_of_eq (analyticAt_id.smul analyticAt_const) (by simp))
  · have h4 : HasDerivAt (fun t : ℂ => (1 + t * c 0) • χ (t • b)) _ 0 := h1.smul h3
    rw [h4.deriv, ← hc, Fin.sum_univ_succ]
    simp [hValueEqZero_20, hderImpl, b, add_comm]
  · filter_upwards [ht.eventually hValue_4, hNeInProof] with t h1 h2
    exact (((hC N n C).2.2 _ h1.1).1 _ h2).1

private lemma inlSpaceIdentity_2 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y) (hW : C.EqnCondition y W) :
    inlSpace σ μ y W = inlSpace σ ν y W := by
  obtain ⟨X, hX, hClosedBallMembership, hDerivativeIdentity_3, hUnderIdentity⟩ := isAdmissibleEqRange hC hy hW
  subst hClosedBallMembership hDerivativeIdentity_3
  have hF := fieldGt hG hs hX.continuousAt hUnderIdentity hμ
  rw [← fderivEqInlSpace hL hG hC hs hX (analyticAtGtEval_3 (fun a l => σ (μ a) l) hX) hF hμ,
    ← fderivEqInlSpace hL hG hC hs hX (analyticAtGtEval_3 (fun a l => σ (μ a) l) hX) hF hν]

private lemma inlSpaceIdentity_3 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space N} {c : ℂ} (hc : c ≠ 0) (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) (c • y)) (hW : C.EqnCondition y W) :
    inlSpace σ μ y W = inlSpace σ ν (c • y) (c • W) := by
  obtain ⟨X, hX, hClosedBallMembership, hDerivativeIdentity_3, hUnderIdentity⟩ := isAdmissibleEqRange hC hy hW
  subst hClosedBallMembership hDerivativeIdentity_3
  have hF := fieldGt hG hs hX.continuousAt hUnderIdentity hμ
  have hB := analyticAtGtEval_3 (fun a l => σ (μ a) l) hX
  have hF' : ∀ᶠ t in 𝓝 0, C.OrthonormalCondition (c • X t) (fun a => field σ (μ a) (X t)) := by
    filter_upwards [hF] with t ht
    have h := ((hC N n C).2.2 (X t) ht.1).1 c hc
    exact ⟨h.1, fun a => h.2 _ (ht.2.1 a), ht.2.2⟩
  have hcXImpl : AnalyticAt ℂ (fun t => c • X t) 0 := hX.const_smul (c := c)
  have e := fderivEqInlSpace (X := fun t => c • X t) (B := fun t a => field σ (μ a) (X t)) (μ := ν) hL hG hC hs
    hcXImpl hB hF' hν
  rw [← deriv_const_smul c hX.differentiableAt]
  exact (fderivEqInlSpace (B := fun t a => field σ (μ a) (X t)) hL hG hC hs hX hB hF hμ).symm.trans e

private lemma inlSpaceEqZero (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    inlSpace σ μ y y = 0 := by
  have hNeInProof : ∀ᶠ t in 𝓝 (0 : ℂ), 1 + t ≠ 0 := ContinuousAt.eventually_ne (by fun_prop) (by simp)
  have hF : ∀ᶠ t in 𝓝 (0 : ℂ), C.OrthonormalCondition ((1 + t) • y) (fun a => field σ (μ a) y) := by
    filter_upwards [hNeInProof] with t ht
    have h := ((hC N n C).2.2 y hy).1 _ ht
    exact ⟨h.1, fun a => h.2 _ (eqnConditionField hs hy _), hμ⟩
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have e := fderivEqInlSpace hL hG hC hs (X := fun t : ℂ => (1 + t) • y) (by fun_prop) analyticAt_const hF
    (by simpa using hμ)
  rw [hd.deriv] at e
  simpa [fderivInProof] using e.symm

private lemma fieldGt_2 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (V : Space N) :
    C.EqnCondition y (matrixInProof_437 (fun a => field σ (μ a) y) *ᵥ V) :=
  (submoduleIff_16 hC hs hy hμ _).1 (matrixMemSubmodule_4 _ V)

private lemma fieldEqW (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y W : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) (hW : C.EqnCondition y W) :
    matrixInProof_437 (fun a => field σ (μ a) y) *ᵥ W = W :=
  matrixEqW_2 hμ ((submoduleIff_16 hC hs hy hμ W).2 hW)

private lemma matrixIdentity_1267 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y y' : Space N} (hy : y ∈ C.pts) (hy' : y' ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y)
    (hν : LinearIndependent ℂ fun a => field σ (ν a) y') (h : ∀ W, C.EqnCondition y W ↔ C.EqnCondition y' W) :
    matrixInProof_437 (fun a => field σ (μ a) y) = matrixInProof_437 (fun a => field σ (ν a) y') :=
  matrixIdentity_505 hμ hν (Submodule.ext fun W => by rw [submoduleIff_16 hC hs hy hμ, submoduleIff_16 hC hs hy' hν, h])

end Cone

open Classical in
private def algebraicIndependentIdentity (C : Cone N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : Space N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.pts ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y then
    matrixInProof_530 σ h.2.choose y else 0

private lemma taylorIdentity {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin R}
    (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => field σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => field σ (μ a) y) :
    algebraicIndependentIdentity C σ y = matrixInProof_530 σ μ y := by
  have h : y ∈ C.pts ∧ ∃ μ : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => field σ (μ a) y := ⟨hy, μ, hμ⟩
  unfold algebraicIndependentIdentity
  split_ifs
  have hν := h.2.choose_spec
  apply aEqB_44
  intro V
  rw [starEqInlSpace, starEqInlSpace, matrixIdentity_1267 hC hs hy hy hν hμ fun _ => Iff.rfl,
    inlSpaceIdentity_2 hL hG hC hs hy hν hμ (fieldGt_2 hC hs hy hμ V)]

theorem toConeMatrix : ConeConditionCondition := by
  intro hL hG hC N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C
  have algebraMapAdjoinRoot : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨algebraicIndependentIdentity C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := linearIndependentGtField_2 hC hs hy₀
    have heq : algebraicIndependentIdentity C σ =ᶠ[𝓝[C.pts] y₀] matrixInProof_530 σ μ := by
      filter_upwards [self_mem_nhdsWithin, (linearIndependentGtField hG hμ).filter_mono nhdsWithin_le_nhds] with y hy hvImpl
      exact taylorIdentity hL hG hC hs hy hvImpl
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (taylorIdentity hL hG hC hs hy₀ hμ)
    have hF : Continuous fun y => fun a => field σ (μ a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuousAtGtMatrix hF.continuousAt hμ
    have hJImpl := (continuousMatrixDependent (cardMvPolynomial_2 σ μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => matrixInProof_504 (inlInProof_3 fun a => field σ (μ a) y)) y₀ :=
      (continuousAtMatrix ((inlIffLinearIndependent hG _).2 hμ)).comp
        (f := fun y => inlInProof_3 fun a => field σ (μ a) y) (continuousGtInl_2 σ μ).continuousAt
    unfold matrixInProof_530
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := linearIndependentGtField_2 hC hs hy
    have hK := taylorIdentity hL hG hC hs hy hμ
    have hMatrixIdentity_55 : (matrixInProof_530 σ μ y).PosSemidef :=
      (matrixPosSemidef hG ((inlIffLinearIndependent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨complexInProof_16, ⟨V, hV⟩, -⟩ := (hC N n C).2.2 y hy
    refine ⟨by rw [hK]; exact hMatrixIdentity_55, ?_, fun c hc => ?_⟩
    · have hyT : C.EqnCondition y y := by simpa using hV.2.1 0
      rw [hK, algebraMapAdjoinRoot, ← hMatrixIdentity_55.dotProduct_mulVec_zero_iff, starEqInlSpace,
        fieldEqW hC hs hy              hμ hyT]
      simpa using inlSpaceEqZero hL hG hC    hs hy hμ
    · obtain ⟨hcyImpl, htan⟩ := complexInProof_16 c hc
      obtain ⟨ν, hν⟩ := linearIndependentGtField_2 hC hs hcyImpl
      have hiff : ∀ W, C.EqnCondition (c • y) W ↔ C.EqnCondition y W := fun W =>
        ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using ((hC N n C).2.2 _ hcyImpl).1 c⁻¹ (inv_ne_zero hc) |>.2 W h,
          htan W⟩
      rw [hK, taylorIdentity hL hG hC hs hcyImpl hν]
      have hm : matrixInProof_530 σ μ y = (‖c‖ ^ 2 : ℝ) • matrixInProof_530 σ ν (c • y) := by
        apply aEqB_44
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, starEqInlSpace, starEqInlSpace,
          matrixIdentity_1267 hC hs hcyImpl hy hν hμ hiff]
        have hT := fieldGt_2 hC hs hy hμ W
        have key := inlSpaceIdentity_3 hL hG hC hs hc hy hμ hν (dotProductSmulSmulZero hT c⁻¹)
        rw [smul_inv_smul₀ hc, inlSpaceIdentity] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X B z hX hB hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := linearIndependentGtField_2 hC hs hy
    rw [distBound_4, taylorIdentity hL hG hC hs hy hμ, algebraMapAdjoinRoot, starEqInlSpace, Complex.ofReal_re,
      fieldEqW hC hs hy hμ (derivInProof_2 hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact fderivEqInlSpace hL hG hC hs hX hB hF hμ

end Arithmetic.Hyperbolic
