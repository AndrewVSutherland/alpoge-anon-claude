import Mathlib
import P.EllipticTranscendence.PfaffianZeroCounting.Smooth

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularRelationBounds.K

open Metric Set Module

noncomputable section

namespace NumberFieldIsCMCondition

section basic
variable {X : Type} {C : HasDerivAtCondition X}

theorem coeffEqSupport (d : ℕ) (c : ℝ) : addSubmonoidInProof C d (fun _ => c) := (addSubmonoidInProof.const c).mono (Nat.zero_le d)

theorem comapAlgebraMap_2 {d : ℕ} {f g : X → ℝ} (h : ∀ x, g x = f x) (hf : addSubmonoidInProof C d f) : addSubmonoidInProof C d g :=
  hf.congr (fun x _ => h x)

theorem coeffMemW {d : ℕ} {f : X → ℝ} (c : ℝ) (hf : addSubmonoidInProof C d f) : addSubmonoidInProof C d (fun x => c * f x) :=
  ((addSubmonoidInProof.const c).mul hf).mono (by omega)

theorem intermediateFieldGt {d : ℕ} {f g : X → ℝ} (hf : addSubmonoidInProof C d f) (hg : addSubmonoidInProof C d g) : addSubmonoidInProof C d (fun x => f x - g x) :=
  comapAlgebraMap_2 (fun x => by ring) (hf.add (coeffMemW (-1) hg))

theorem addSubmonoidIff_2 {d : ℕ} {f : X → ℂ} :
    AddSubmonoidNormedAddCommGroup C d f ↔ addSubmonoidInProof C d (fun x => (f x).re) ∧ addSubmonoidInProof C d (fun x => (f x).im) := by
  refine ⟨fun h => ⟨h Complex.reCLM, h Complex.imCLM⟩, fun h l => ?_⟩
  refine comapAlgebraMap_2 (fun x => ?_) ((coeffMemW (l 1) h.1).add (coeffMemW (l Complex.I) h.2))
  have e : f x = (f x).re • (1 : ℂ) + (f x).im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [e]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem algebraMapEqPolynomial {d e : ℕ} {f g : X → ℂ} (hf : AddSubmonoidNormedAddCommGroup C d f) (hg : AddSubmonoidNormedAddCommGroup C e g) :
    AddSubmonoidNormedAddCommGroup C (d + e) (fun x => f x * g x) := by
  rw [addSubmonoidIff_2] at *
  exact ⟨comapAlgebraMap_2 (fun x => Complex.mul_re _ _) (intermediateFieldGt (hf.1.mul hg.1) (hf.2.mul hg.2)),
    comapAlgebraMap_2 (fun x => Complex.mul_im _ _) ((hf.1.mul hg.2).add (hf.2.mul hg.1))⟩

theorem imCLMGt (d : ℕ) (c : ℂ) : AddSubmonoidNormedAddCommGroup C d (fun _ => c) := fun l => coeffEqSupport d (l c)

theorem subGt_15 {d : ℕ} {f g : X → ℂ} (hf : AddSubmonoidNormedAddCommGroup C d f) (hg : AddSubmonoidNormedAddCommGroup C d g) :
    AddSubmonoidNormedAddCommGroup C d (fun x => f x - g x) := fun l => comapAlgebraMap_2 (fun x => by simp) (intermediateFieldGt (hf l) (hg l))

theorem monoInProof_19 {d e : ℕ} {f : X → ℂ} (h : d ≤ e) (hf : AddSubmonoidNormedAddCommGroup C d f) : AddSubmonoidNormedAddCommGroup C e f :=
  fun l => (hf l).mono h

theorem imCLMInProof {d : ℕ} {f g : X → ℂ} (h : ∀ x, g x = f x) (hf : AddSubmonoidNormedAddCommGroup C d f) : AddSubmonoidNormedAddCommGroup C d g :=
  fun l => comapAlgebraMap_2 (fun x => by rw [h x]) (hf l)

theorem up {D : HasDerivAtCondition X} (hU : D.U ⊆ C.U) (hG : C.G ⊆ D.G) {d : ℕ} {f : X → ℝ} (hf : addSubmonoidInProof C d f) :
    addSubmonoidInProof D d f := by
  induction hf with
  | const c => exact addSubmonoidInProof.const c
  | gen hg => exact addSubmonoidInProof.gen (hG hg)
  | add _ _ ih1 ih2 => exact ih1.add ih2
  | mul _ _ ih1 ih2 => exact ih1.mul ih2
  | mono h _ ih => exact ih.mono h
  | congr h _ ih => exact ih.congr fun x hx => h x (hU hx)

theorem addSubmonoidGenGt_2 {f : X → ℂ} (h1 : (fun x => (f x).re) ∈ C.G) (h2 : (fun x => (f x).im) ∈ C.G) :
    AddSubmonoidNormedAddCommGroup (C.ext ℂ) 1 (fun p => f p.1) :=
  addSubmonoidIff_2.2 ⟨addSubmonoidInProof.gen (Or.inl ⟨_, h1, rfl⟩), addSubmonoidInProof.gen (Or.inl ⟨_, h2, rfl⟩)⟩

theorem addSubmonoidGenGt : AddSubmonoidNormedAddCommGroup (C.ext ℂ) 1 (fun p => p.2) := fun l => addSubmonoidInProof.gen (Or.inr ⟨l, rfl⟩)

end basic

theorem hreImpl {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).re) (Complex.reCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.reCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem himImpl {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) :
    HasFDerivAt (fun w => (f w).im) (Complex.imCLM.comp (f' • (1 : ℂ →L[ℝ] ℂ))) z :=
  Complex.imCLM.hasFDerivAt.comp z h.complexToReal_fderiv

theorem adjoinIffSubmodule {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).re) z e = (f' * e).re := by
  rw [(hreImpl h).fderiv]; rfl

theorem fderivEqMul_2 {f : ℂ → ℂ} {f' z : ℂ} (h : HasDerivAt f f' z) (e : ℂ) :
    fderiv ℝ (fun w => (f w).im) z e = (f' * e).im := by
  rw [(himImpl h).fderiv]; rfl

theorem normEqMul_5 : ‖continuousLinearMapUnivIdentity‖ = 2 * Real.pi := by
  simp [continuousLinearMapUnivIdentity, abs_of_pos Real.pi_pos]

theorem normBoundInProof_38 : 6 ≤ ‖continuousLinearMapUnivIdentity‖ := by rw [normEqMul_5]; linarith [Real.pi_gt_three]

theorem normBoundInProof_20 : ‖continuousLinearMapUnivIdentity‖ ≤ 7 := by rw [normEqMul_5]; linarith [Real.pi_lt_d2]

theorem valueNeZero_290 : continuousLinearMapUnivIdentity ≠ 0 := norm_pos_iff.1 (by linarith [normBoundInProof_38])

theorem contDiffOnInProof_7 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 f U := (hf.contDiffOn hU).restrict_scalars ℝ

theorem contDiffOnGt_2 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).re) U := Complex.reCLM.contDiff.comp_contDiffOn (contDiffOnInProof_7 hU hf)

theorem contDiffOnGt_3 {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℝ 1 (fun z => (f z).im) U := Complex.imCLM.contDiff.comp_contDiffOn (contDiffOnInProof_7 hU hf)

theorem addSubmonoidGtFderiv_3 {D : HasDerivAtCondition ℂ} {α : ℕ} {f F : ℂ → ℂ}
    (hs : ∀ z ∈ D.U, modularFormEta z ≠ 0 ∧ HasDerivAt f (continuousLinearMapUnivIdentity * modularFormEta z * F z) z) (hF : AddSubmonoidNormedAddCommGroup D α F) (e : ℂ) :
    addSubmonoidInProof D α (fun z => fderiv ℝ (fun w => (f w).re) z (continuousLinearMapUnivIdentity_2 z e)) ∧
      addSubmonoidInProof D α (fun z => fderiv ℝ (fun w => (f w).im) z (continuousLinearMapUnivIdentity_2 z e)) := by
  have h := addSubmonoidIff_2.1 (algebraMapEqPolynomial hF (imCLMGt 0 e))
  have k : ∀ z ∈ D.U, continuousLinearMapUnivIdentity * modularFormEta z * F z * continuousLinearMapUnivIdentity_2 z e = F z * e := by
    intro z hz
    have := (hs z hz).1
    have := valueNeZero_290
    simp only [continuousLinearMapUnivIdentity_2, ContinuousLinearMap.mul_apply']
    field_simp
  exact ⟨h.1.congr fun z hz => by rw [adjoinIffSubmodule (hs z hz).2, k z hz],
    h.2.congr fun z hz => by rw [fderivEqMul_2 (hs z hz).2, k z hz]⟩

def univIdentity_13 (U : Set ℂ) : HasDerivAtCondition ℂ :=
  ⟨U, {fun z => (continuousLinearMapInProof z).re, fun z => (continuousLinearMapInProof z).im, fun z => (univIdentity_2 z).re, fun z => (univIdentity_2 z).im}⟩

structure submoduleInProof_22 (D : HasDerivAtCondition ℂ) (n : ℕ) : Prop where
  sub : D.U ⊆ JInvariantUnlikelyIntersections.HsInProof
  smooth : SmoothImpl D
  base : Base D n
  fr : ∀ g ∈ D.G, ∀ e, addSubmonoidInProof D 3 (fun z => fderiv ℝ g z (continuousLinearMapUnivIdentity_2 z e))
  gen : (univIdentity_13 D.U).G ⊆ D.G

theorem subInProof_7 (U : Set ℂ) : AddSubmonoidNormedAddCommGroup (univIdentity_13 U) 1 univIdentity_2 :=
  addSubmonoidIff_2.2 ⟨addSubmonoidInProof.gen (by simp [univIdentity_13]), addSubmonoidInProof.gen (by simp [univIdentity_13])⟩

theorem p3Impl (U : Set ℂ) : AddSubmonoidNormedAddCommGroup (univIdentity_13 U) 1 continuousLinearMapInProof :=
  addSubmonoidIff_2.2 ⟨addSubmonoidInProof.gen (by simp [univIdentity_13]), addSubmonoidInProof.gen (by simp [univIdentity_13])⟩

theorem submoduleInProof_300 (h0 : J0Impl) (hd : NormedAddCommGroupNormedSpace_14) {U : Set ℂ} (hU : IsOpen U) (hs : U ⊆ JInvariantUnlikelyIntersections.HsInProof)
    (h : (InjOn univIdentity_2 U ∧ ∀ z ∈ U, continuousLinearMapInProof z ≠ 0) ∨ (InjOn continuousLinearMapInProof U ∧ ∀ z ∈ U, univIdentity_2 z ≠ 0)) : submoduleInProof_22 (univIdentity_13 U) 5 := by
  have s0 : ∀ z ∈ U, modularFormEta z ≠ 0 := fun z hz => (h0.1 z (hs hz)).1
  have unfoldTransposeMul : ∀ z ∈ U, univIdentity_2 z ^ 3 - continuousLinearMapInProof z ^ 2 = 1728 := fun z hz => (h0.1 z (hs hz)).2.2.1
  have e2 : ∀ z ∈ U, HasDerivAt univIdentity_2 (continuousLinearMapUnivIdentity * modularFormEta z * (-continuousLinearMapInProof z / 3)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.1
  have e3Impl : ∀ z ∈ U, HasDerivAt continuousLinearMapInProof (continuousLinearMapUnivIdentity * modularFormEta z * (-univIdentity_2 z ^ 2 / 2)) z :=
    fun z hz => (h0.1 z (hs hz)).2.2.2.2.2.2.1
  have d2 : DifferentiableOn ℂ univIdentity_2 U := fun z hz => (e2 z hz).differentiableAt.differentiableWithinAt
  have d3 : DifferentiableOn ℂ continuousLinearMapInProof U := fun z hz => (e3Impl z hz).differentiableAt.differentiableWithinAt
  have matrixInProof_26 := valueNeZero_290
  refine ⟨hs, ⟨hU, ?_⟩, ?_, ?_, subset_rfl⟩
  · rintro g (rfl | rfl | rfl | rfl)
    exacts [contDiffOnGt_2 hU d3, contDiffOnGt_3 hU d3, contDiffOnGt_2 hU d2, contDiffOnGt_3 hU d2]
  · rcases h with ⟨hi, hn⟩ | ⟨hi, hn⟩
    · have b0Impl := hd.2.1 U univIdentity_2 hU d2 hi fun z hz => by
        rw [(e2 z hz).deriv]; simp [matrixInProof_26, s0 z hz, hn z hz]
      have smImpl : SmoothImpl (⟨U, {fun z => (univIdentity_2 z).re, fun z => (univIdentity_2 z).im}⟩ : HasDerivAtCondition ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [contDiffOnGt_2 hU d2, contDiffOnGt_3 hU d2]⟩
      have x1 := addSubmonoidGenGt_2 (C := ⟨U, {fun z => (univIdentity_2 z).re, fun z => (univIdentity_2 z).im}⟩) (f := univIdentity_2) (by simp) (by simp)
      exact (hd.2.2 _ 0 3 smImpl b0Impl).2.1 continuousLinearMapInProof (fun p => univIdentity_2 p.1 * univIdentity_2 p.1 * univIdentity_2 p.1 - p.2 * p.2 - 1728) (contDiffOnInProof_7 hU d3)
        (subGt_15 (subGt_15 (algebraMapEqPolynomial (algebraMapEqPolynomial x1 x1) x1) (monoInProof_19 (by norm_num) (algebraMapEqPolynomial addSubmonoidGenGt addSubmonoidGenGt))) (imCLMGt 3 _))
        fun z hz => ⟨by linear_combination unfoldTransposeMul z hz, -(1 * continuousLinearMapInProof z + continuousLinearMapInProof z * 1),
          by simpa [← two_mul] using hn z hz,
          (((hasDerivAt_id' (continuousLinearMapInProof z)).fun_mul (hasDerivAt_id' (continuousLinearMapInProof z))).const_sub
            (univIdentity_2 z * univIdentity_2 z * univIdentity_2 z)).sub_const 1728⟩
    · have b0Impl := hd.2.1 U continuousLinearMapInProof hU d3 hi fun z hz => by
        rw [(e3Impl z hz).deriv]; simp [matrixInProof_26, s0 z hz, hn z hz]
      have smImpl : SmoothImpl (⟨U, {fun z => (continuousLinearMapInProof z).re, fun z => (continuousLinearMapInProof z).im}⟩ : HasDerivAtCondition ℂ) :=
        ⟨hU, by rintro g (rfl | rfl); exacts [contDiffOnGt_2 hU d3, contDiffOnGt_3 hU d3]⟩
      have x1 := addSubmonoidGenGt_2 (C := ⟨U, {fun z => (continuousLinearMapInProof z).re, fun z => (continuousLinearMapInProof z).im}⟩) (f := continuousLinearMapInProof) (by simp) (by simp)
      have b1Impl := (hd.2.2 _ 0 3 smImpl b0Impl).2.1 univIdentity_2 (fun p => p.2 ^ 3 - continuousLinearMapInProof p.1 * continuousLinearMapInProof p.1 - 1728) (contDiffOnInProof_7 hU d2)
        (subGt_15 (subGt_15 (imCLMInProof (fun p => by ring) (algebraMapEqPolynomial (algebraMapEqPolynomial addSubmonoidGenGt addSubmonoidGenGt) addSubmonoidGenGt))
          (monoInProof_19 (by norm_num) (algebraMapEqPolynomial x1 x1))) (imCLMGt 3 _))
        fun z hz => ⟨by linear_combination unfoldTransposeMul z hz, ((3 : ℕ) : ℂ) * univIdentity_2 z ^ (3 - 1),
          by simpa using hn z hz, ((hasDerivAt_pow 3 (univIdentity_2 z)).sub_const (continuousLinearMapInProof z * continuousLinearMapInProof z)).sub_const 1728⟩
      have : univIdentity_13 U = (⟨U, {fun z => (continuousLinearMapInProof z).re, fun z => (continuousLinearMapInProof z).im}⟩ : HasDerivAtCondition ℂ).countableLeIntermediateField univIdentity_2 := by
        simp only [univIdentity_13, HasDerivAtCondition.countableLeIntermediateField]
        congr 1
        ext g
        simp only [mem_insert_iff, mem_singleton_iff]
        tauto
      rw [this]
      exact b1Impl
  · have a2 := addSubmonoidGtFderiv_3 (D := univIdentity_13 U) (α := 3) (fun z hz => ⟨s0 z hz, e2 z hz⟩)
      (imCLMInProof (fun z => by ring) (monoInProof_19 (by norm_num) (algebraMapEqPolynomial (p3Impl U) (imCLMGt 0 (-1 / 3)))))
    have a3 := addSubmonoidGtFderiv_3 (D := univIdentity_13 U) (α := 3) (fun z hz => ⟨s0 z hz, e3Impl z hz⟩)
      (imCLMInProof (fun z => by ring) (monoInProof_19 (by norm_num) (algebraMapEqPolynomial (algebraMapEqPolynomial (subInProof_7 U) (subInProof_7 U)) (imCLMGt 0 (-1 / 2)))))
    rintro g (rfl | rfl | rfl | rfl) e
    exacts [(a3 e).1, (a3 e).2, (a2 e).1, (a2 e).2]

end NumberFieldIsCMCondition

end

end ModularRelationBounds.K
