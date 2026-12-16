import P.ArithmeticHyperbolicity.LogGeneralType.ConeConditionPtsConditionCondition
import P.ArithmeticHyperbolicity.LogGeneralType.MatrixDependent
import P.ArithmeticHyperbolicity.LogGeneralType.DerivAnalyticAt
import P.ArithmeticHyperbolicity.LogGeneralType.Matrix

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex Matrix
open scoped ContDiff ComplexOrder

namespace Arithmetic.Hyperbolic.Log

open StepProofs.ConeConditionCondition.AnalyticAtIffEventuallyTheory StepProofs.ConeConditionCondition.DerivFunSmulContDiffAtLogTheory
  StepProofs.ConeConditionCondition.MatrixVecMulVecConjTransposeTheory MvPolynomial

variable {N n R M : ℕ}

private def spaceInProof_28 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (i : Fin R) (y : Space N) : Space M :=
  fun l => eval y (σ i l)

private def cardMvPolynomial_2 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Fin (Fintype.card (Fin (n + 1) → Fin M)) → MvPolynomial (Fin N) ℂ :=
  fun m => (Matrix.of fun a b => σ (μ a) ((Fintype.equivFin (Fin (n + 1) → Fin M)).symm m b)).det

private lemma evalEqInl (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y : Space N) : (fun m => eval y (cardMvPolynomial_2 σ μ m)) = inlInProof_3 (fun a => spaceInProof_28 σ (μ a) y) := by
  funext m
  simp only [cardMvPolynomial_2, inlInProof_3, adjugateEqPerm, spaceInProof_28]
  rw [RingHom.map_det]
  rfl

private lemma continuousGtInl_3 (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) :
    Continuous fun y => inlInProof_3 fun a => spaceInProof_28 σ (μ a) y := by
  have : (fun y => inlInProof_3 fun a => spaceInProof_28 σ (μ a) y) = fun y m => eval y (cardMvPolynomial_2 σ μ m) :=
    funext fun y => (evalEqInl σ μ y).symm
  rw [this]
  exact continuous_pi fun m => MvPolynomial.continuous_eval _

private lemma linearIndependentGtSpace_3 (hG : DepLamAllDepData) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {y : Space N} (hμ : LinearIndependent ℂ fun a => spaceInProof_28 σ (μ a) y) :
    ∀ᶠ x in 𝓝 y, LinearIndependent ℂ fun a => spaceInProof_28 σ (μ a) x :=
  ((continuousGtInl_3 σ μ).continuousAt.eventually_ne ((inlIffLinearIndependent hG _).2 hμ)).mono
    fun _ hx => (inlIffLinearIndependent hG _).1 hx

private lemma mvPolynomialIdentity_5 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d) (c : ℂ)
    (y : Space N) : eval (c • y) p = c ^ d * eval y p := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← hp.degree_eq_sum_deg_support hs]
  ring

private lemma spaceIdentity_11 {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ} {d : ℕ} (hσ : ∀ i l, (σ i l).IsHomogeneous d)
    (c : ℂ) (y : Space N) (i : Fin R) : spaceInProof_28 σ i (c • y) = c ^ d • spaceInProof_28 σ i y := by
  funext l
  simp [spaceInProof_28, mvPolynomialIdentity_5 (hσ i l)]

private def inlSpace (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) (y W : Space N) : ℝ :=
  measurableEqCons (inlInProof_3 fun a => spaceInProof_28 σ (μ a) y) (matrixDependent (cardMvPolynomial_2 σ μ) y *ᵥ W)

private def matrixInProof_530 (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R) {S : ℕ}
    (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y : Space N) :
    Matrix (Fin N) (Fin N) ℂ :=
  (matrixDependent (cardMvPolynomial_2 ρ μ) y * matrixInProof_437 (fun a => spaceInProof_28 σ (ν a) y))ᴴ *
    matrixInProof_504 (inlInProof_3 fun a => spaceInProof_28 ρ (μ a) y) *
      (matrixDependent (cardMvPolynomial_2 ρ μ) y * matrixInProof_437 (fun a => spaceInProof_28 σ (ν a) y))

private lemma starEqInlSpace (ρ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    {S : ℕ} (σ : Fin S → Fin N → MvPolynomial (Fin N) ℂ) (ν : Fin (n + 1) → Fin S) (y V : Space N) :
    star V ⬝ᵥ matrixInProof_530 ρ μ σ ν y *ᵥ V = (inlSpace ρ μ y (matrixInProof_437 (fun a => spaceInProof_28 σ (ν a) y) *ᵥ V) : ℂ) := by
  rw [matrixInProof_530, starIdentity_20, starIdentity_19, inlSpace,
    ← mulVec_mulVec]

private lemma normIdentity_11 (y V : Space N) (a : ℂ) : measurableEqCons y (a • V) = ‖a‖ ^ 2 * measurableEqCons y V := by
  simp only [measurableEqCons, detIdentity, dotProduct_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum]
  ring

private lemma inlSpaceIdentity (σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ) (μ : Fin (n + 1) → Fin R)
    (y W : Space N) (a : ℂ) : inlSpace σ μ y (a • W) = ‖a‖ ^ 2 * inlSpace σ μ y W := by
  rw [inlSpace, mulVec_smul, normIdentity_11, inlSpace]

private lemma fderivEqInlSpace (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) {σ : Fin R → Fin M → MvPolynomial (Fin N) ℂ}
    {μ : Fin (n + 1) → Fin R} {X : ℂ → Space N} {B : ℂ → Fin (n + 1) → Space M} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hB : AnalyticAt ℂ B z) (hli : LinearIndependent ℂ (B z))
    (hμ : LinearIndependent ℂ fun a => spaceInProof_28 σ (μ a) (X z))
    (hspanImpl : ∀ᶠ t in 𝓝 z, ∀ a, spaceInProof_28 σ (μ a) (X t) ∈ Submodule.span ℂ (Set.range (B t))) :
    fderivInProof (fun t => Real.log (cardEqT (B t))) z 1 = inlSpace σ μ (X z) (deriv X z) := by
  have hB' : AnalyticAt ℂ (fun t a => spaceInProof_28 σ (μ a) (X t)) z :=
    analyticAtGtEval_3 (fun a l => σ (μ a) l) hX
  rw [fderivEqInl hL hG hB hli, inlIdentity_43 hG hB hB' hli hμ hspanImpl]
  have : (fun t => inlInProof_3 fun a => spaceInProof_28 σ (μ a) (X t)) = fun t m => eval (X t) (cardMvPolynomial_2 σ μ m) :=
    funext fun t => (evalEqInl σ μ (X t)).symm
  rw [this, (hasDerivAtGtEval_3 (cardMvPolynomial_2 σ μ) hX.differentiableAt.hasDerivAt).deriv]
  rfl

private lemma dotProductSmulSmulZero {C : Cone N n} {y V : Space N} (h : C.EqnCondition y V) (a : ℂ) :
    C.EqnCondition y (a • V) := fun j => by rw [dotProduct_smul, h j, smul_zero]

section Cone

variable {C : Cone N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {ν : Fin (n + 1) → Fin R}

private lemma spaceInProof_22
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {y : Space N} (hy : y ∈ C.pts) (i : Fin R) : C.EqnCondition y (spaceInProof_28 σ i y) :=
  (hs y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)

private lemma submoduleIff_16 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hν : LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y) (W : Space N) :
    W ∈ Submodule.span ℂ (Set.range fun a => spaceInProof_28 σ (ν a) y) ↔ C.EqnCondition y W := by
  refine ⟨fun hW => (hs y hy W).2 (Submodule.span_mono ?_ hW), fun hW =>
    ((hC N n C).2.2 y hy).2.2.1 _ ⟨hy, fun a => spaceInProof_22 hs hy _, hν⟩ W hW⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨ν a, rfl⟩

private lemma linearIndependentGtSpace_2 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {y : Space N} (hy : y ∈ C.pts) : ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y := by
  obtain ⟨-, ⟨V, hV⟩, hValueEqBy, -⟩ := (hC N n C).2.2 y hy
  have hspImpl : Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y) =
      Submodule.span ℂ (Set.range (Fin.cons y V : Fin (n + 1) → Space N)) := by
    apply le_antisymm <;> rw [Submodule.span_le] <;> rintro _ ⟨i, rfl⟩
    · exact hValueEqBy _ hV _ (spaceInProof_22 hs hy i)
    · exact (hs y hy _).1 (hV.2.1 i)
  obtain ⟨κ, a, ha, hExistsLinearIndependentSpace, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => spaceInProof_28 σ i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    have h2 := finrank_span_eq_card hV.2.2
    rw [hExistsLinearIndependentSpace, hspImpl, h2] at h1
    simpa using h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma derivInProof_2 {X : ℂ → Space N} {z : ℂ} (hX : DifferentiableAt ℂ X z)
    (hpts : ∀ᶠ t in 𝓝 z, X t ∈ C.pts) : C.EqnCondition (X z) (deriv X z) := by
  intro j
  have h1 := hasDerivAtGtMvPolynomial_2 (C.eqn j) hX.hasDerivAt
  have h2 : (fun s => eval (X s) (C.eqn j)) =ᶠ[𝓝 z] fun _ => 0 := hpts.mono fun t ht => ht.2 j
  rw [← h1.deriv, h2.deriv_eq]
  simp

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

private lemma fieldGt_2 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hν : LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y) (V : Space N) :
    C.EqnCondition y (matrixInProof_437 (fun a => spaceInProof_28 σ (ν a) y) *ᵥ V) :=
  (submoduleIff_16 hC hs hy hν _).1 (matrixMemSubmodule_4 _ V)

private lemma fieldEqW (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {y W : Space N} (hy : y ∈ C.pts) (hν : LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y) (hW : C.EqnCondition y W) :
    matrixInProof_437 (fun a => spaceInProof_28 σ (ν a) y) *ᵥ W = W :=
  matrixEqW_2 hν ((submoduleIff_16 hC hs hy hν W).2 hW)

private lemma spaceIdentity_12 (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {ν' : Fin (n + 1) → Fin R} {y y' : Space N} (hy : y ∈ C.pts) (hy' : y' ∈ C.pts)
    (hν : LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y) (hν' : LinearIndependent ℂ fun a => spaceInProof_28 σ (ν' a) y')
    (h : ∀ W, C.EqnCondition y W ↔ C.EqnCondition y' W) :
    matrixInProof_437 (fun a => spaceInProof_28 σ (ν a) y) = matrixInProof_437 (fun a => spaceInProof_28 σ (ν' a) y') :=
  matrixIdentity_505 hν hν' (Submodule.ext fun W => by rw [submoduleIff_16 hC hs hy hν, submoduleIff_16 hC hs hy' hν', h])

end Cone

section Pair

variable {C : Pair N n}

private lemma finrankEqAdd_9 {y : Space N} (hy : y ∈ C.pts) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => spaceInProof_28 C.value i y)) = n + 1 := by
  have h := (C.fibre y hy).2.1
  rw [Matrix.rank_eq_finrank_span_row] at h
  exact h

private lemma linearIndependentGtSpace {y : Space N} (hy : y ∈ C.pts) :
    ∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y := by
  obtain ⟨κ, a, ha, hExistsLinearIndependentSpace, hli⟩ := exists_linearIndependent' (K := ℂ) (fun i => spaceInProof_28 C.value i y)
  have : Finite κ := Finite.of_injective a ha
  have := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n + 1 := by
    have h1 := finrank_span_eq_card hli
    rw [hExistsLinearIndependentSpace, finrankEqAdd_9 hy] at h1
    exact h1.symm
  exact ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, hli.comp _ (Fintype.equivFinOfCardEq hcard).symm.injective⟩

private lemma spaceMemSubmodule {y : Space N} {μ : Fin (n + 1) → Fin C.R} (hy : y ∈ C.pts)
    (hμ : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y) (i : Fin C.R) :
    spaceInProof_28 C.value i y ∈ Submodule.span ℂ (Set.range fun a => spaceInProof_28 C.value (μ a) y) := by
  have hle : Submodule.span ℂ (Set.range fun a => spaceInProof_28 C.value (μ a) y) ≤
      Submodule.span ℂ (Set.range fun i => spaceInProof_28 C.value i y) :=
    Submodule.span_mono (by rintro _ ⟨a, rfl⟩; exact ⟨μ a, rfl⟩)
  rw [Submodule.eq_of_le_of_finrank_eq hle (by
    rw [finrank_span_eq_card hμ, finrankEqAdd_9 hy, Fintype.card_fin])]
  exact Submodule.subset_span ⟨i, rfl⟩

private lemma spaceMemSubmodule_2 (hP : PairPtsCondition) {y : Space N} {c : Fin n → Space C.R}
    (hc : C.BijectiveOfRealCondition y c) (i : Fin C.R) : spaceInProof_28 C.value i y ∈ Submodule.span ℂ (Set.range (C.finrankEqLogHeight y c)) := by
  obtain ⟨a₀, a, h, -⟩ := ((hP N n C y hc.1).2.1 c hc).1 (Pi.single i 1)
  have mulLeAdd : sumEqRange C.value y (Pi.single i 1) = spaceInProof_28 C.value i y := by
    funext l
    simp [sumEqRange, spaceInProof_28, Pi.single_apply]
  rw [← mulLeAdd, h]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.succ, ?_⟩))
  simp [Pair.finrankEqLogHeight]

private lemma analyticAtGtMvPolynomial_4 (p : MvPolynomial (Fin N) ℂ) {X : ℂ → Space N} {z : ℂ}
    (hX : AnalyticAt ℂ X z) : AnalyticAt ℂ (fun t => eval (X t) p) z := by
  rw [analyticAt_iff_eventually_differentiableAt]
  filter_upwards [hX.eventually_analyticAt] with s hs
  exact (hasDerivAtGtMvPolynomial_2 p hs.differentiableAt.hasDerivAt).differentiableAt

private lemma analyticAtGt_5 {X : ℂ → Space N} {c : ℂ → Fin n → Space C.R} {z : ℂ} (hX : AnalyticAt ℂ X z)
    (hc : AnalyticAt ℂ c z) : AnalyticAt ℂ (fun t => C.finrankEqLogHeight (X t) (c t)) z := by
  rw [analyticAt_pi_iff]
  intro a
  rw [analyticAt_pi_iff]
  intro l
  cases a using Fin.cases with
  | zero => simpa [Pair.finrankEqLogHeight] using analyticAtGtMvPolynomial_4 (C.euler l) hX
  | succ j =>
    simp only [Pair.finrankEqLogHeight, Fin.cons_succ, sumEqRange]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hc j) i).mul (analyticAtGtMvPolynomial_4 _ hX)

private lemma inlSpaceIdentity_2 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) {μ μ' : Fin (n + 1) → Fin C.R}
    {y W : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y)
    (hμ' : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ' a) y) (hW : C.EqnCondition y W) :
    inlSpace C.value μ y W = inlSpace C.value μ' y W := by
  obtain ⟨X, hX, hClosedBallMembership, hDerivativeIdentity_3, hUnderIdentity⟩ := isAdmissibleEqRange hC hy hW
  subst hClosedBallMembership hDerivativeIdentity_3
  have hB : AnalyticAt ℂ (fun t a => spaceInProof_28 C.value (μ a) (X t)) 0 :=
    analyticAtGtEval_3 (fun a l => C.value (μ a) l) hX
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 0, X t ∈ C.pts ∧ LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) (X t) :=
    hUnderIdentity.and (hX.continuousAt.tendsto.eventually (linearIndependentGtSpace_3 hG hμ))
  rw [← fderivEqInlSpace hL hG hX hB hμ hμ (logHeightLeFinrank.mono fun t ht a => spaceMemSubmodule ht.1 ht.2 _),
    ← fderivEqInlSpace hL hG hX hB hμ hμ' (logHeightLeFinrank.mono fun t ht a => spaceMemSubmodule ht.1 ht.2 _)]

private lemma inlSpaceIdentity_3 (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition) {μ ν : Fin (n + 1) → Fin C.R}
    {y W : Space N} {c : ℂ} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => spaceInProof_28 C.value (ν a) (c • y)) (hW : C.EqnCondition y W) :
    inlSpace C.value μ y W = inlSpace C.value ν (c • y) (c • W) := by
  obtain ⟨X, hX, hClosedBallMembership, hDerivativeIdentity_3, hUnderIdentity⟩ := isAdmissibleEqRange hC hy hW
  subst hClosedBallMembership hDerivativeIdentity_3
  have hB : AnalyticAt ℂ (fun t a => spaceInProof_28 C.value (μ a) (X t)) 0 :=
    analyticAtGtEval_3 (fun a l => C.value (μ a) l) hX
  have logHeightLeFinrank : ∀ᶠ t in 𝓝 0, X t ∈ C.pts ∧ LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) (X t) :=
    hUnderIdentity.and (hX.continuousAt.tendsto.eventually (linearIndependentGtSpace_3 hG hμ))
  have e1 := fderivEqInlSpace hL hG hX hB hμ hμ (logHeightLeFinrank.mono fun t ht a => spaceMemSubmodule ht.1 ht.2 _)
  have e2 := fderivEqInlSpace (X := fun t => c • X t) (μ := ν) hL hG (hX.const_smul (c := c)) hB hμ hν
    (logHeightLeFinrank.mono fun t ht a => by
      rw [spaceIdentity_11 C.degrees.2.1]
      exact Submodule.smul_mem _ _ (spaceMemSubmodule ht.1 ht.2 _))
  rw [← deriv_const_smul c hX.differentiableAt]
  exact e1.symm.trans e2

private lemma inlSpaceEqZero (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) {μ : Fin (n + 1) → Fin C.R} {y : Space N}
    (hμ : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y) : inlSpace C.value μ y y = 0 := by
  have hd : HasDerivAt (fun t : ℂ => (1 + t) • y) ((1 : ℂ) • y) 0 :=
    ((hasDerivAt_id (0 : ℂ)).const_add 1).smul_const y
  have hX : AnalyticAt ℂ (fun t : ℂ => (1 + t) • y) 0 := (analyticAt_const.add analyticAt_id).smul analyticAt_const
  have hB : AnalyticAt ℂ (fun (_ : ℂ) a => spaceInProof_28 C.value (μ a) y) 0 := analyticAt_const
  have hμ0 : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) ((1 + (0 : ℂ)) • y) := by
    rw [add_zero, one_smul]
    exact hμ
  have hspanImpl : ∀ᶠ t in 𝓝 (0 : ℂ), ∀ a, spaceInProof_28 C.value (μ a) ((1 + t) • y) ∈
      Submodule.span ℂ (Set.range fun a => spaceInProof_28 C.value (μ a) y) := Eventually.of_forall fun t a => by
    rw [spaceIdentity_11 C.degrees.2.1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  have e := fderivEqInlSpace hL hG hX hB hμ hμ0 hspanImpl
  rw [hd.deriv] at e
  simpa [fderivInProof] using e.symm

end Pair

open Classical in
private def algebraicIndependentIdentity (C : Pair N n) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ) (y : Space N) :
    Matrix (Fin N) (Fin N) ℂ :=
  if h : y ∈ C.pts ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y then
    matrixInProof_530 C.value h.2.1.choose σ h.2.2.choose y else 0

private lemma taylorIdentity {C : Pair N n} {σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ} {μ : Fin (n + 1) → Fin C.R}
    {ν : Fin (n + 1) → Fin R} (hL : SpaceContDiffAtCondition) (hG : DepLamAllDepData) (hC : ConeIsCompactCondition)
    (hs : ∀ y ∈ C.pts, ∀ V, C.EqnCondition y V ↔ V ∈ Submodule.span ℂ (Set.range fun i => spaceInProof_28 σ i y))
    {y : Space N} (hy : y ∈ C.pts) (hμ : LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y)
    (hν : LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y) : algebraicIndependentIdentity C σ y = matrixInProof_530 C.value μ σ ν y := by
  have h : y ∈ C.pts ∧ (∃ μ : Fin (n + 1) → Fin C.R, LinearIndependent ℂ fun a => spaceInProof_28 C.value (μ a) y) ∧
      ∃ ν : Fin (n + 1) → Fin R, LinearIndependent ℂ fun a => spaceInProof_28 σ (ν a) y := ⟨hy, ⟨μ, hμ⟩, ν, hν⟩
  rw [algebraicIndependentIdentity, dite_eq_left h]
  apply aEqB_44
  intro V
  rw [starEqInlSpace, starEqInlSpace,
    spaceIdentity_12 hC hs hy hy h.2.2.choose_spec hν fun _ => Iff.rfl,
    inlSpaceIdentity_2 hL hG hC hy h.2.1.choose_spec hμ (fieldGt_2 hC hs hy hν V)]

theorem toConeMatrix : ConeConditionCondition := by
  intro hL hG hC hP N n C
  obtain ⟨-, ⟨R, e, σ, -, hs⟩, -⟩ := hC N n C.toCone
  have algebraMapAdjoinRoot : ∀ M : Matrix (Fin N) (Fin N) ℂ, Matrix.of (M : Fin N → Fin N → ℂ) = M := fun _ => rfl
  refine ⟨algebraicIndependentIdentity C σ, ?_, ?_, ?_⟩
  · intro y₀ hy₀
    obtain ⟨μ, hμ⟩ := linearIndependentGtSpace hy₀
    obtain ⟨ν, hν⟩ := linearIndependentGtSpace_2 hC hs hy₀
    have heq : algebraicIndependentIdentity C σ =ᶠ[𝓝[C.pts] y₀] matrixInProof_530 C.value μ σ ν := by
      filter_upwards [self_mem_nhdsWithin, (linearIndependentGtSpace_3 hG hμ).filter_mono nhdsWithin_le_nhds,
        (linearIndependentGtSpace_3 hG hν).filter_mono nhdsWithin_le_nhds] with y hy h1 h2
      exact taylorIdentity hL hG hC hs hy h1 h2
    refine (ContinuousAt.continuousWithinAt ?_).congr_of_eventuallyEq heq (taylorIdentity hL hG hC hs hy₀ hμ hν)
    have hF : Continuous fun y => fun a => spaceInProof_28 σ (ν a) y :=
      continuous_pi fun a => continuous_pi fun l => MvPolynomial.continuous_eval _
    have hP := continuousAtGtMatrix hF.continuousAt hν
    have hJImpl := (continuousMatrixDependent (cardMvPolynomial_2 C.value μ)).continuousAt (x := y₀)
    have hQ : ContinuousAt (fun y => matrixInProof_504 (inlInProof_3 fun a => spaceInProof_28 C.value (μ a) y)) y₀ :=
      (continuousAtMatrix ((inlIffLinearIndependent hG _).2 hμ)).comp
        (f := fun y => inlInProof_3 fun a => spaceInProof_28 C.value (μ a) y) (continuousGtInl_3 C.value μ).continuousAt
    unfold matrixInProof_530
    fun_prop
  · intro y hy
    obtain ⟨μ, hμ⟩ := linearIndependentGtSpace hy
    obtain ⟨ν, hν⟩ := linearIndependentGtSpace_2 hC hs hy
    have hK := taylorIdentity hL hG hC hs hy hμ hν
    have hMatrixIdentity_55 : (matrixInProof_530 C.value μ σ ν y).PosSemidef :=
      (matrixPosSemidef hG ((inlIffLinearIndependent hG _).2 hμ)).conjTranspose_mul_mul_same _
    obtain ⟨complexInProof_16, ⟨V, hV⟩, -⟩ := (hC N n C.toCone).2.2 y hy
    refine ⟨by rw [hK]; exact hMatrixIdentity_55, ?_, fun c hc => ?_⟩
    · have hyT : C.EqnCondition y y := by simpa using hV.2.1 0
      rw [hK, algebraMapAdjoinRoot, ← hMatrixIdentity_55.dotProduct_mulVec_zero_iff, starEqInlSpace,
        fieldEqW hC hs hy              hν hyT]
      simpa using inlSpaceEqZero hL hG hμ
    · obtain ⟨hcyImpl, htan⟩ := complexInProof_16 c hc
      obtain ⟨μ', hμ'⟩ := linearIndependentGtSpace hcyImpl
      obtain ⟨ν', hν'⟩ := linearIndependentGtSpace_2 hC hs hcyImpl
      have hiff : ∀ W, C.EqnCondition (c • y) W ↔ C.EqnCondition y W := by
        intro W
        refine ⟨fun h => ?_, htan W⟩
        have h' := (((hC N n C.toCone).2.2 _ hcyImpl).1 c⁻¹ (inv_ne_zero hc)).2 W h
        simpa [smul_smul, inv_mul_cancel₀ hc] using h'
      rw [hK, taylorIdentity hL hG hC hs hcyImpl hμ' hν']
      have hm : matrixInProof_530 C.value μ σ ν y = (‖c‖ ^ 2 : ℝ) • matrixInProof_530 C.value μ' σ ν' (c • y) := by
        apply aEqB_44
        intro W
        rw [Matrix.smul_mulVec, dotProduct_smul, starEqInlSpace, starEqInlSpace,
          spaceIdentity_12 hC hs hcyImpl hy hν' hν hiff]
        have hT := fieldGt_2 hC hs hy hν W
        have key := inlSpaceIdentity_3 hL hG hC hy hμ hμ' (dotProductSmulSmulZero hT c⁻¹)
        rw [smul_inv_smul₀ hc, inlSpaceIdentity] at key
        rw [← key, Complex.real_smul, ← Complex.ofReal_mul, norm_inv, ← mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (norm_ne_zero_iff.2 hc), one_pow, one_mul]
      exact hm
  · intro X c z hX hc hF
    have hy := hF.self_of_nhds.1
    obtain ⟨μ, hμ⟩ := linearIndependentGtSpace hy
    obtain ⟨ν, hν⟩ := linearIndependentGtSpace_2 hC hs hy
    rw [distBound_4, taylorIdentity hL hG hC hs hy hμ hν, algebraMapAdjoinRoot, starEqInlSpace, Complex.ofReal_re,
      fieldEqW hC hs hy hν (derivInProof_2 hX.differentiableAt (hF.mono fun _ ht => ht.1))]
    exact fderivEqInlSpace hL hG hX (analyticAtGt_5 hX hc) hF.self_of_nhds.2 hμ
      (hF.mono fun t ht _ => spaceMemSubmodule_2 hP ht _)

end Arithmetic.Hyperbolic.Log
