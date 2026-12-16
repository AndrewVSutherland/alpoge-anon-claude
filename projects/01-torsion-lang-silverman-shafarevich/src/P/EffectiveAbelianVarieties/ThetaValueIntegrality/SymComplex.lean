import P.EffectiveAbelianVarieties.ThetaValueIntegrality.MvPolynomialIsHomogeneousCondition
import P.EffectiveAbelianVarieties.ThetaValueIntegrality.QuotientAddGroupSym

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ThetaCharacteristics.K.SpanBoundArithmeticActionCondition ChartsAndUniformization Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
  {x z : V (Fin h)} {B B' : V (Fin h) → V (Fin h) → ℝ} {F G : V (Fin h) → ℂ} {v w : V (Fin h) →ₗ[ℝ] V (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {N Q' : V (Fin g) →ₗ[ℝ] V (Fin h)} {Q : V (Fin h) →ₗ[ℝ] V (Fin g)}
  {q : ℕ}

private theorem symEqZ (φ : V (Fin h) →ₗ[ℝ] ℝ) : ∃ x, ∀ c, sym x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : V (Fin h)) + ∑ i, c.1 i • (Pi.single i 1, 0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [sym, dotProduct, mul_comm]

private theorem aEqZero_20 (hW : subringMvPolynomial W) : ∃ J : V (Fin h) → V (Fin h),
    (∀ a, mapsToIdentity W (J a) = Complex.I • mapsToIdentity W a) ∧ (∀ a b, sym (J a) b = sym (J b) a) ∧
      ∀ a, sym (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.algebraMapEqAeval
  obtain ⟨J, hJImpl⟩ : ∃ J : V (Fin h) → V (Fin h), ∀ a, mapsToIdentity W (J a) = Complex.I • mapsToIdentity W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (mapsToIdentity W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← mulVecDotProductGt_2]
    funext i
    simp [mapsToIdentity, ofRealIdentity]
  have re : ∀ a, (fun i => (mapsToIdentity W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, hJImpl]
    funext i
    simp
  have valuationDistinct_2 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, hJImpl, hJImpl, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, sym a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (dotProductMulVecMulVecTransposeEq hW.1 (ofRealIdentity a.1) (ofRealIdentity b.1))
    rw [← re, ← re]
    simp only [mapsToIdentity, ofRealIdentity, dotProduct, Complex.re_sum, Complex.re_ofReal_mul, Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, sym] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x := fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, sym (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, valuationDistinct_2, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, hJImpl, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem injectiveHJEq (hW : subringMvPolynomial W) {J : V (Fin g) → V (Fin g)} {J' : V (Fin h) → V (Fin h)}
    (hJImpl : ∀ a, mapsToIdentity Ω (J a) = Complex.I • mapsToIdentity Ω a) (hJ' : ∀ a, mapsToIdentity W (J' a) = Complex.I • mapsToIdentity W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, mapsToIdentity W (N a) = M *ᵥ mapsToIdentity Ω a) (a : V (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.algebraMapEqAeval
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, hJImpl, hJ', hM, mulVec_smul])

theorem xEqZ_2 (e : ∀ a, sym x a = sym z a) : x = z := by
  ext i
  · simpa [sym, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [sym, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem mulVecDotProduct_3 : ComplexMatrixIntegralComplexData W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, valueEqZero_40.symm⟩⟩
  funext i
  simp [mapsToIdentity, ofRealIdentity, mulVec, dotProduct]

theorem ComplexMatrixIntegralComplexData.comp (hvImpl : ComplexMatrixIntegralComplexData W v) (hw : ComplexMatrixIntegralComplexData W w) : ComplexMatrixIntegralComplexData W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := hvImpl.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact hvImpl.integral m

theorem ComplexMatrixIntegralComplexData.symIdentity_15 (hvImpl : ComplexMatrixIntegralComplexData W v) (hW : subringMvPolynomial W) :
    ∃ w, ComplexMatrixIntegralComplexData W w ∧ ∀ a c, sym (w a) c = sym a (v c) := by
  choose u hu using fun a : V (Fin h) => symEqZ
    { toFun c := sym a (v c)
      map_add' c d := by rw [map_add, symIdentity_7]
      map_smul' t c := by rw [map_smul, symIdentity_3]; rfl }
  replace hu : ∀ a c, sym (u a) c = sym a (v c) := hu
  let w : V (Fin h) →ₗ[ℝ] V (Fin h) :=
    { toFun := u
      map_add' a b := xEqZ_2 fun c => by rw [symIdentity_8, hu, hu, hu, symIdentity_8]
      map_smul' t a := xEqZ_2 fun c => by rw [symIdentity, hu, hu, symIdentity]; rfl }
  refine ⟨w, ⟨?_, fun l => xIdentity_35 fun m => ?_⟩, hu⟩
  · obtain ⟨J, hJImpl, symm, -⟩ := aEqZero_20 hW
    obtain ⟨P, hP⟩ := hW.algebraMapEqAeval
    have comm : ∀ a, w (J a) = J (w a) := fun a => xEqZ_2 fun c => by
      change sym (u _) _ = sym (J (u a)) c
      rw [hu, symm, ← injectiveHJEq hW hJImpl hJImpl hvImpl.complex, symIdentity_4, ← hu, ← symIdentity_4, symm]
    have unit : ∀ y, P (w (P.symm (Complex.I • y))) = Complex.I • P (w (P.symm y)) := fun y => by
      have : P.symm (Complex.I • y) = J (P.symm y) := P.injective (by
        rw [P.apply_symm_apply, hP, hJImpl, ← hP, P.apply_symm_apply])
      rw [this, comm, hP, hJImpl]
    let T : (Fin h → ℂ) →ₗ[ℂ] (Fin h → ℂ) :=
      { toFun y := P (w (P.symm y))
        map_add' y y' := by simp only [map_add]
        map_smul' t y := by
          have e : ∀ y : Fin h → ℂ, t • y = t.re • y + t.im • Complex.I • y := fun y => by
            rw [← Complex.coe_smul, ← Complex.coe_smul, smul_smul, ← add_smul, Complex.re_add_im]
          simp only [RingHom.id_apply, e, map_add, map_smul, unit] }
    refine ⟨LinearMap.toMatrix' T, fun a => ?_⟩
    rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [T]
  · obtain ⟨m', e⟩ := hvImpl.integral m
    exact ⟨_, by rw [symIdentity_4]; change -sym (u _) _ = _; rw [hu, e, ← symIdentity_4, symEqSub]⟩

theorem SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction.symIdentity_15 (r : X.MatrixMatrixConditionRetractAction W N Q' Q q n) : ComplexMatrixIntegralComplexData W (N ∘ₗ Q) ∧
    ∃ w, ComplexMatrixIntegralComplexData W w ∧ (∀ a c, sym (w a) c = sym a (N (Q c))) ∧ ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have subringMatrix_4 : ComplexMatrixIntegralComplexData W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.mvPolynomialDistinct.1.1
    obtain ⟨M', hM'⟩ := r.mvPolynomialDistinct.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.gEqInl l
    rw [LinearMap.comp_apply, e]
    exact r.finrankBound_4 m hm
  obtain ⟨w, hw, adj⟩ := subringMatrix_4.symIdentity_15 r.pNeEval
  have e : ∀ a, w (N a) = Q' a := fun a => xEqZ_2 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨subringMatrix_4, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, hJImpl, -⟩ := aEqZero_20 X.pNeEval
    obtain ⟨J', hJ', -, pos⟩ := aEqZero_20 r.pNeEval
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← injectiveHJEq r.pNeEval hJImpl hJ' r.mvPolynomialDistinct.2.1.1, r.adjoint, r.square]
      simp [sym])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := xEqZ_2 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [sym, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end ExplicitAbelianVarieties
