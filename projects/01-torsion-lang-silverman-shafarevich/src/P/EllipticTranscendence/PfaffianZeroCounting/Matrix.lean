import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.ImCLMReCLM

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace NumberFieldIsCMCondition

section smoothInProof_23
variable {C : HasDerivAtCondition ℂ}

theorem algebraMapLocalization (hC : SmoothImpl C) {d : ℕ} {f : ℂ → ℝ} (hf : addSubmonoidInProof C d f) : ContDiffOn ℝ 1 f C.U := by
  induction hf with
  | const c => exact contDiffOn_const
  | gen hg => exact hC.2 _ hg
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono _ _ ih => exact ih
  | congr h _ ih => exact ih.congr h

theorem differentiableAtInProof_27 (hC : SmoothImpl C) {d : ℕ} {f : ℂ → ℝ} (hf : addSubmonoidInProof C d f) {x : ℂ} (hx : x ∈ C.U) :
    DifferentiableAt ℝ f x :=
  ((algebraMapLocalization hC hf).contDiffAt (hC.1.mem_nhds hx)).differentiableAt one_ne_zero

theorem fieldIdentity {α : ℕ} (hC : SmoothImpl C)
    (hfr : ∀ g ∈ C.G, ∀ e : ℂ, addSubmonoidInProof C α (fun x => fderiv ℝ g x (continuousLinearMapUnivIdentity_2 x e))) {d : ℕ} {f : ℂ → ℝ}
    (hf : addSubmonoidInProof C d f) (e : ℂ) : addSubmonoidInProof C (d + α) (fun x => fderiv ℝ f x (continuousLinearMapUnivIdentity_2 x e)) := by
  induction hf with
  | const c => exact comapAlgebraMap_2 (fun x => by simp) (coeffEqSupport _ 0)
  | gen hg => exact (hfr _ hg e).mono (by omega)
  | add h1 h2 ih1 ih2 =>
    refine (ih1.add ih2).congr fun x hx => ?_
    rw [fderiv_fun_add (differentiableAtInProof_27 hC h1 hx) (differentiableAtInProof_27 hC h2 hx)]
    rfl
  | @mul d' e' f g h1 h2 ih1 ih2 =>
    have a1 := (h1.mul ih2).mono (show d' + (e' + α) ≤ d' + e' + α by omega)
    have a2 := (h2.mul ih1).mono (show e' + (d' + α) ≤ d' + e' + α by omega)
    refine (a1.add a2).congr fun x hx => ?_
    rw [fderiv_fun_mul (differentiableAtInProof_27 hC h1 hx) (differentiableAtInProof_27 hC h2 hx)]
    simp
  | mono h _ ih => exact ih.mono (by omega)
  | @congr d' f g h _ ih =>
    refine ih.congr fun x hx => ?_
    have : g =ᶠ[nhds x] f := Filter.eventually_of_mem (hC.1.mem_nhds hx) h
    rw [this.fderiv_eq]

end smoothInProof_23

def matrixInProof_7 (D : HasDerivAtCondition ℂ) : Prop :=
  ∃ (y0Impl lam mvPolynomialInProof_1020 : ℂ → ℂ) (a : ℂ) (g : Fin 3 → ℂ → ℝ), AddSubmonoidNormedAddCommGroup D 2 y0Impl ∧ AddSubmonoidNormedAddCommGroup D 2 lam ∧ AddSubmonoidNormedAddCommGroup D 2 mvPolynomialInProof_1020 ∧
    DifferentiableOn ℂ y0Impl D.U ∧ DifferentiableOn ℂ lam D.U ∧ (∀ i, addSubmonoidInProof D 2 (g i)) ∧
    ∀ z ∈ D.U, lam z * mvPolynomialInProof_1020 z = 1 ∧ ‖(rangeInclusion z - y0Impl z) * mvPolynomialInProof_1020 z‖ < 1 ∧ (∀ i, |g i z| ≤ 1) ∧
      ‖(z - a) * modularFormEta z * lam z‖ ≤ 1 / 4 ∧ ∀ e : ℂ, |(continuousLinearMapUnivIdentity * ePImpl z / 6 * e).im| +
        4 * (‖deriv (fun w => (w - a) * modularFormEta w * lam w) z‖ +
          ‖deriv (fun w => (w - a) * modularFormEta w * (rangeInclusion w - y0Impl w)) z‖) * ‖e‖ ≤ ∑ i, |fderiv ℝ (g i) z e|

theorem fderivDistinct_2 {f : ℂ → ℂ} {f' z ζ : ℂ} (h : HasDerivAt f f' z) (h1 : f' ≠ 0) (h2 : ζ ≠ 0) :
    fderiv ℝ (fun w => (f w).re) z ζ ≠ 0 ∨ fderiv ℝ (fun w => (f w).im) z ζ ≠ 0 := by
  rw [adjoinIffSubmodule h, fderivEqMul_2 h]
  by_contra k
  push Not at k
  exact mul_ne_zero h1 h2 (Complex.ext k.1 k.2)

theorem fderivEqMul (h0 : J0Impl) (hd : NormedAddCommGroupNormedSpace_14) {D : HasDerivAtCondition ℂ} {n : ℕ} (hD : submoduleInProof_22 D n) (hn : n ≤ 90) {h nn : ℂ → ℝ}
    (primrecGtUnpair_2 : addSubmonoidInProof D 2 h) (existsIsUnitFactorial_2 : addSubmonoidInProof D 2 nn) (pos : ∀ z ∈ D.U, 0 < h z) (isOfFinOrderLeSpan : ∀ z, 0 ≤ nn z)
    (existsValuationSubringAlgebraMap : ∀ R : ℝ, IsCompact {z | z ∈ D.U ∧ nn z + (h z)⁻¹ ≤ R}) (ex : matrixInProof_7 D) :
    ∃ D', idealInProof_3 D' ∧ D'.U = D.U := by
  let D' : HasDerivAtCondition ℂ := ⟨D.U, insert (fun z => (h z)⁻¹) D.G⟩
  have u : ∀ {d : ℕ} {f : ℂ → ℝ}, addSubmonoidInProof D d f → addSubmonoidInProof D' d f :=
    fun hf => up (C := D) (D := D') subset_rfl (subset_insert _ _) hf
  have u0 : ∀ {d : ℕ} {f : ℂ → ℝ}, addSubmonoidInProof (univIdentity_13 D.U) d f → addSubmonoidInProof D' d f :=
    fun hf => u (up (C := univIdentity_13 D.U) (D := D) subset_rfl hD.gen hf)
  have gi : addSubmonoidInProof D' 1 (fun z => (h z)⁻¹) := addSubmonoidInProof.gen (mem_insert _ _)
  have smImpl : SmoothImpl D' := by
    refine ⟨hD.smooth.1, ?_⟩
    rintro g (rfl | hg)
    · exact (algebraMapLocalization hD.smooth primrecGtUnpair_2).inv fun z hz => (pos z hz).ne'
    · exact hD.smooth.2 g hg
  have matrixInProof_26 := valueNeZero_290
  refine ⟨D', ⟨hD.sub, ?_, ⟨smImpl, ?_, ?_, ?_, ?_⟩, fun l => u0 (subInProof_7 _ l), fun l => u0 (p3Impl _ l), ?_⟩, rfl⟩
  · have b := (hd.2.2 D n 2 hD.smooth hD.base).2.2 h primrecGtUnpair_2 fun z hz => (pos z hz).ne'
    exact (hd.2.2 D' _ 0 smImpl b).1 100 (by omega)
  · intro z hz
    have : (continuousLinearMapUnivIdentity * modularFormEta z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero matrixInProof_26 (h0.1 z (hD.sub hz)).1)
    exact (Equiv.mulLeft₀ _ this).bijective
  · rintro g (rfl | hg) e
    · have a := u (fieldIdentity hD.smooth hD.fr primrecGtUnpair_2 e)
      refine (((coeffMemW (-1) (gi.mul gi)).mul a).mono (by norm_num)).congr fun z hz => ?_
      have k := (hasDerivAt_inv (pos z hz).ne').comp_hasFDerivAt z (differentiableAtInProof_27 hD.smooth primrecGtUnpair_2 hz).hasFDerivAt
      have k' : fderiv ℝ (fun z => (h z)⁻¹) z = _ := k.fderiv
      rw [k']
      simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
      ring
    · exact (u (hD.fr g hg e)).mono (by norm_num)
  · refine ⟨fun z => nn z + (h z)⁻¹, ((u existsIsUnitFactorial_2).add (gi.mono (by norm_num))).mono (by norm_num), ?_, existsValuationSubringAlgebraMap⟩
    exact fun z hz => add_nonneg (isOfFinOrderLeSpan z) (inv_pos.2 (pos z hz)).le
  · intro z hz ζ hζ
    obtain ⟨s0, -, unfoldTransposeMul, -, -, e2, e3Impl, -⟩ := h0.1 z (hD.sub hz)
    have mem : ∀ g ∈ (univIdentity_13 D.U).G, g ∈ D'.G := fun g hg => mem_insert_of_mem _ (hD.gen hg)
    by_cases k : continuousLinearMapInProof z = 0
    · have k2Impl : univIdentity_2 z ≠ 0 := by
        intro k2Impl
        rw [k, k2Impl] at unfoldTransposeMul
        norm_num at unfoldTransposeMul
      rcases fderivDistinct_2 e3Impl (by simp [matrixInProof_26, s0, k2Impl]) hζ with a | a
      exacts [⟨_, mem _ (by simp [univIdentity_13]), a⟩, ⟨_, mem _ (by simp [univIdentity_13]), a⟩]
    · rcases fderivDistinct_2 e2 (by simp [matrixInProof_26, s0, k]) hζ with a | a
      exacts [⟨_, mem _ (by simp [univIdentity_13]), a⟩, ⟨_, mem _ (by simp [univIdentity_13]), a⟩]
  · obtain ⟨y0Impl, lam, mvPolynomialInProof_1020, a, g, a1, a2, a3, a4Impl, ackBound_2, ackBound_3, a7⟩ := ex
    exact ⟨y0Impl, lam, mvPolynomialInProof_1020, a, g, fun l => u (a1 l), fun l => u (a2 l), fun l => u (a3 l), a4Impl, ackBound_2,
      fun i => u (ackBound_3 i), a7⟩

theorem existsValuationSubringAlgebraMap {O K : Set ℂ} {h nn : ℂ → ℝ} (hK : IsClosed K) (hOSubsetK : O ⊆ K) (hh : ContinuousOn h K)
    (hn : ContinuousOn nn K) (hb : ∀ z ∈ K, 0 < h z → z ∈ O)
    (valuationLePow : ∀ R : ℝ, Bornology.IsBounded {z | z ∈ K ∧ nn z ≤ R}) (R : ℝ) :
    IsCompact {z | z ∈ {z | z ∈ O ∧ 0 < h z} ∧ nn z + (h z)⁻¹ ≤ R} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ((valuationLePow R).subset ?_)
  · have c1 := hh.preimage_isClosed_of_isClosed hK (isClosed_Ici (a := (0 : ℝ)))
    have c2 := (((continuousOn_const (c := R)).sub hn).mul hh).preimage_isClosed_of_isClosed hK
      (isClosed_Ici (a := (1 : ℝ)))
    convert c1.inter c2 using 1
    ext z
    simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, Pi.mul_apply, Pi.sub_apply]
    constructor
    · rintro ⟨⟨a, b⟩, c⟩
      refine ⟨⟨hOSubsetK a, b.le⟩, hOSubsetK a, ?_⟩
      have := mul_le_mul_of_nonneg_right (show (h z)⁻¹ ≤ R - nn z by linarith) b.le
      rwa [inv_mul_cancel₀ b.ne'] at this
    · rintro ⟨⟨a, b⟩, -, c⟩
      have b' : 0 < h z := by
        rcases b.eq_or_lt with k | k
        · rw [← k] at c; norm_num at c
        · exact k
      refine ⟨⟨hb z a b', b'⟩, ?_⟩
      have : (h z)⁻¹ ≤ R - nn z := by
        rw [inv_eq_one_div, div_le_iff₀ b']; exact c
      linarith
  · rintro z ⟨⟨a, b⟩, c⟩
    exact ⟨hOSubsetK a, by linarith [inv_pos.2 b]⟩

theorem idealMembership_2 {O : Set ℂ} {h : ℂ → ℝ} (hO : IsOpen O) (hh : ContinuousOn h O) :
    IsOpen {z | z ∈ O ∧ 0 < h z} := hh.isOpen_inter_preimage hO isOpen_Ioi

theorem normEqExp (z : ℂ) : ‖JInvariantUnlikelyIntersections.eeImpl z‖ = Real.exp (-(2 * Real.pi * z.im)) := by
  rw [JInvariantUnlikelyIntersections.eeImpl, Complex.norm_exp]
  simp

theorem normLeMul_2 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b‖ ≤ A * B := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha)

theorem addLeMax_4 {a b : ℂ} {A B : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a + b‖ ≤ A + B :=
  (norm_add_le a b).trans (add_le_add ha hb)

theorem normLeAdd_2 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : ‖a‖ ≤ 1 + A := by
  have := norm_add_le (a - 1) 1
  simp only [sub_add_cancel, norm_one] at this
  linarith

theorem subLeNorm_2 {a : ℂ} {A : ℝ} (ha : ‖a - 1‖ ≤ A) : 1 - A ≤ ‖a‖ := by
  have := norm_sub_norm_le (1 : ℂ) a
  rw [norm_sub_rev, norm_one] at this
  linarith

end NumberFieldIsCMCondition

end

end ModularRelationBounds.K
