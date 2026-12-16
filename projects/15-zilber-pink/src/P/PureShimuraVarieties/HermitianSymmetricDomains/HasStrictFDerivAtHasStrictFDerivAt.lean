import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpIsCompact
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
set_option pp.maxSteps 120
noncomputable section
namespace PureShimura.N.HasStrictFDerivAtExpZeroMapExpTheory
open Matrix Filter Topology PureShimura.Dt NormedSpace PureShimura.L
open Complex hiding exp

theorem centerInvariant {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (c : 𝔸 →ₗ[ℝ] F) :
    HasStrictFDerivAt (fun z => c (exp (a z))) (c ∘ₗ a).toContinuousLinearMap 0 := by
  have h : HasStrictFDerivAt exp (1 : 𝔸 →L[ℝ] 𝔸) (a.toContinuousLinearMap 0) := by
    rw [map_zero]; exact hasStrictFDerivAt_exp_zero
  exact c.toContinuousLinearMap.hasStrictFDerivAt.comp 0 (h.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)
def polynomialInProof_5 (n : ℕ) : FlipCondition n ℝ →ₗ[ℝ] submoduleInProof_4 n where
  toFun A := A.map ofReal
  map_add' _ _ := funext₂ fun _ _ => ofReal_add _ _
  map_smul' _ _ := funext₂ fun _ _ => ofReal_mul _ _
section
open scoped Matrix.Norms.Operator
theorem keyImpl {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] FlipCondition n ℝ) :
    HasStrictFDerivAt (fun z => polynomialInProof_5 n (exp (a z))) (polynomialInProof_5 n ∘ₗ a).toContinuousLinearMap 0 := centerInvariant a (polynomialInProof_5 n)
theorem expIdentity_26 {n : ℕ} (A : FlipCondition n ℝ) : (exp A).map ofReal = exp (A.map ofReal) :=
  map_exp (ofRealHom.mapMatrix (m := Fin n)) (continuous_id.matrix_map continuous_ofReal) A
end

theorem idealMembership_2 {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] FlipCondition n ℝ)
    (b : E →ₗ[ℝ] MatrixMvPolynomialCondition n ℂ) {Φ : submoduleInProof_4 n → MatrixMvPolynomialCondition n ℂ} {g : submoduleInProof_4 n} (e1 : polynomialInProof_5 n (exp (a 0)) = g) (analyticAtGtPolynomial : AnalyticAt ℂ Φ g)
    (s : ∀ ξ, ∃ p, fderiv ℂ Φ g (polynomialInProof_5 n (a p)) + b p = ξ) : Tendsto (fun p => polynomialInProof_5 n (exp (a p))) (𝓝 0) (𝓝 g) ∧
      ∀ U ∈ 𝓝 (0 : E), (fun p => Φ (polynomialInProof_5 n (exp (a p))) + b p) '' U ∈ 𝓝 (Φ g) := by
  subst e1
  have k := keyImpl a
  have := FiniteDimensional.complete ℝ E
  have d : HasStrictFDerivAt (fun p => Φ (polynomialInProof_5 n (exp (a p))) + b p) _ 0 :=
    ((analyticAtGtPolynomial.hasStrictFDerivAt.restrictScalars ℝ).comp 0 k).add b.toContinuousLinearMap.hasStrictFDerivAt
  refine ⟨k.continuousAt.tendsto, fun U u => ?_⟩
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 s)
  rw [b.map_zero, add_zero] at e
  rw [← e]
  exact image_mem_map u

section
variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X)
include hy
theorem valuationEqOne_3 : D.pm y * D.ofRealIdentity_2 y = -I • D.pm y := by
  have c3Impl : D.ofRealIdentity_2 y ^ 3 = -D.ofRealIdentity_2 y := comapIdentityIdentity (connectedComponentIn_subset _ _ hy)
  rw [pm, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, c3Impl, ← pow_two, smul_comm (-I), smul_sub (-I), smul_smul,
    neg_mul, I_mul_I, neg_neg, one_smul, neg_smul, sub_neg_eq_add, sub_neg_eq_add, add_comm]
theorem subInProof_7 : D.pm y * (1 - D.pm y) = 0 := by
  nth_rw 2 [pm]
  rw [mul_sub, mul_one, mul_smul_comm, mul_sub, mul_smul_comm, pow_two, ← mul_assoc, valuationEqOne_3 hy, smul_mul_assoc, valuationEqOne_3 hy, smul_smul,
    smul_smul, ← sub_smul, smul_smul, neg_mul_neg, mul_neg, I_mul_I]
  norm_num
theorem p3Impl {s : MatrixMvPolynomialCondition D.n ℝ} {ξ : MatrixMvPolynomialCondition D.n ℂ} (e : colIdentity D ℝ y (((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im) - s) = 0) :
    D.pm y *ᵥ ξ = D.pm y *ᵥ comapIdentity s := by
  have constantCoeffEqAdd : ∀ u v : MatrixMvPolynomialCondition D.n ℝ, comapIdentity (u - v) = comapIdentity u - comapIdentity v := fun u v => funext fun _ => ofReal_sub _ _
  have e2 := congrArg (fun v => D.pm y *ᵥ comapIdentity v) e
  have e3Impl : comapIdentity (fun i => (ξ i).re) = ξ - I • comapIdentity fun i => (ξ i).im := funext fun i =>
    eq_sub_of_add_eq ((congrArg (_ + ·) (mul_comm _ _)).trans (re_add_im (ξ i)))
  have e4 : ∀ v, D.pm y *ᵥ comapIdentity (ad D.L ℝ y *ᵥ v) = -I • D.pm y *ᵥ comapIdentity v := fun v => by
    rw [comapIdentityEqOfReal, ← comapIdentityEqOfRealHom, mulVec_mulVec, ← smul_mulVec, ← valuationEqOne_3 hy, ofRealIdentity_2]
  simp only [colIdentity] at e2
  rwa [e4, show comapIdentity (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 from rfl, mulVec_zero, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero), constantCoeffEqAdd, constantCoeffEqAdd,
    mulVec_sub, mulVec_sub, e4, e3Impl, mulVec_sub, mulVec_smul, neg_smul, sub_neg_eq_add, sub_add_cancel, sub_eq_zero] at e2
theorem inj (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) {x x' : MatrixMvPolynomialCondition D.n ℝ} (hx : x ∈ D.X) (hx' : x' ∈ D.X) {η : MatrixMvPolynomialCondition D.n ℂ}
    (e : D.co y x' + (1 - D.pm y) *ᵥ η = D.co y x) : x = x' := by
  have c2 := ((ch D).1 y hy).2
  obtain ⟨-, a1, -, a2⟩ := (auImpl D).2.2 y hy
  have powBoundInProof_8 := congrArg (D.pm y *ᵥ ·) e
  simp only [mulVec_add, (c2 _ hx').1, (c2 x hx).1, mulVec_mulVec, subInProof_7 hy, zero_mulVec, add_zero] at powBoundInProof_8
  have t : D.subringInProof_7 (D.co y x') y x := by rw [powBoundInProof_8]; exact (c2 x hx).2.1
  exact (a2 _ _ ((auImpl D).1 _ (a1 _ (c2 _ hx').1)) (c2 _ hx').2.1).1 x t
theorem matrixEqExp (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (Z : MatrixMvPolynomialCondition D.n ℝ) {ξ : MatrixMvPolynomialCondition D.n ℂ} (h : IsUnitCondition D ((exp (ad D.L ℝ Z)).map ofReal) →
    ∃ y' ∈ Set.univ, ComapIdentitySubmoduleCondition D ((exp (ad D.L ℝ Z)).map ofReal) y y' ∧ D.co y y' = ξ) : D.co y (exp (ad D.L ℝ Z) *ᵥ y) = ξ := by
  have A : IsUnitCondition D ((exp (ad D.L ℝ Z)).map ofReal) := by
    rw [expIdentity_26, ← comapIdentityEqOfRealHom]; exact ⟨isUnit_det_of_right_inverse (expEqOne_2 _), rangeEqExp _⟩
  obtain ⟨y', -, t1, t2⟩ := h A
  rw [(((auImpl D).2.2 y hy).2.2.2 _ y' A t1).1 _ ⟨((ch D).2 Z).2 y hy, by rw [comapIdentityEqOfReal, sub_self, mulVec_zero]⟩, t2]
end

theorem detLog (ch : EqvSymCondition) (auImpl : SubfieldCountableCondition) (fixedFieldMemIcc : NumberFieldSubmoduleCondition) (D : Dt) (S : Submodule ℝ (MatrixMvPolynomialCondition D.n ℝ)) {y} (hy : y ∈ D.X)
    (h : ∀ v, ∃ s ∈ S, colIdentity D ℝ y (v - s) = 0) {ε : ℝ} (ε0 : 0 < ε) :
    ∀ᶠ x in 𝓝[D.X] y, ∃ Z ∈ S, ‖Z‖ < ε ∧ x = exp (ad D.L ℝ Z) *ᵥ y := by
  obtain ⟨Φ, analyticAtGtPolynomial, fderivInProof_4, o⟩ := fixedFieldMemIcc D y hy y hy
  obtain ⟨a, ha⟩ : ∃ a : S × MatrixMvPolynomialCondition D.n ℂ →ₗ[ℝ] FlipCondition D.n ℝ, ∀ p, a p = ad D.L ℝ p.1 :=
    ⟨matrixInProof_14 D.L ℝ ∘ₗ S.subtype ∘ₗ LinearMap.fst ℝ _ _, fun _ => rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : S × MatrixMvPolynomialCondition D.n ℂ →ₗ[ℝ] MatrixMvPolynomialCondition D.n ℂ, ∀ p, b p = (1 - D.pm y) *ᵥ p.2 :=
    ⟨(1 - D.pm y).mulVecLin.restrictScalars ℝ ∘ₗ LinearMap.snd ℝ _ _, fun _ => rfl⟩
  have e1 : polynomialInProof_5 D.n (exp (a 0)) = (1 : FlipCondition D.n ℂ) := by
    rw [map_zero, NormedSpace.exp_zero]; exact Matrix.map_one _ ofReal_zero ofReal_one
  obtain ⟨t, u⟩ := idealMembership_2 a b e1 analyticAtGtPolynomial fun ξ => by
    obtain ⟨s, hs, e⟩ := h ((fun i => (ξ i).re) - ad D.L ℝ y *ᵥ fun i => (ξ i).im)
    refine ⟨(⟨s, hs⟩, ξ), ?_⟩
    rw [ha, hb, show polynomialInProof_5 D.n (ad D.L ℝ s) = ad D.L ℂ (comapIdentity s) from (comapIdentityEqOfRealHom s).symm, fderivInProof_4 _ rfl, ← p3Impl hy e, sub_mulVec, one_mulVec,
      add_sub_cancel]
  have q : ∀ᶠ p in 𝓝 (0 : S × MatrixMvPolynomialCondition D.n ℂ), D.co y (exp (ad D.L ℝ p.1) *ᵥ y) = Φ (polynomialInProof_5 D.n (exp (a p))) :=
    (t.eventually (o _ univ_mem)).mono fun p hp => by
      rw [ha] at hp ⊢
      exact matrixEqExp hy ch auImpl _ hp
  have z : Φ (1 : FlipCondition D.n ℂ) = D.co y y := by
    rw [← e1, ← q.self_of_nhds, Prod.fst_zero, ZeroMemClass.coe_zero, valueEqZero, NormedSpace.exp_zero, one_mulVec]
  replace u := u _ (q.and (continuous_fst.norm.continuousAt.eventually_lt continuousAt_const
    (show ‖(0 : S)‖ < ε by simpa using ε0)))
  rw [z] at u
  filter_upwards [((ch D).1 y hy).1 y hy u, self_mem_nhdsWithin] with x hx minInProof
  obtain ⟨p, ⟨x1, x2Impl⟩, powBoundInProof_2⟩ := hx
  exact ⟨p.1, p.1.2, x2Impl, inj hy ch auImpl minInProof (((ch D).2 p.1).2 y hy) (η := p.2) (by rw [x1, ← hb]; exact powBoundInProof_2)⟩

theorem valuationLtOne_13 : IsCompactMonotoneCondition := by
  intro ch auImpl fixedFieldMemIcc _ D S h
  refine ⟨fun y hy ε => detLog ch auImpl fixedFieldMemIcc D S hy (h y hy), fun p hp x hx y hy =>
    isPreconnected_connectedComponentIn.induction₂' (fun x y => p x → p y) (fun x hx => ?_)
      (fun _ _ _ _ _ _ a b => b ∘ a) hx hy⟩
  filter_upwards [detLog ch auImpl fixedFieldMemIcc D S hx (h x hx) one_pos, self_mem_nhdsWithin] with y ⟨Z, z, _, e⟩ mLeN
  refine ⟨fun a => e ▸ hp x hx Z z a, fun a => ?_⟩
  have := hp y mLeN _ (neg_mem z) a
  rwa [e, mulVec_mulVec, matrixMapNegEq, mul_eq_one_comm.1 (expEqOne_2 _), one_mulVec] at this

end PureShimura.N.HasStrictFDerivAtExpZeroMapExpTheory
