import P.ExplicitAbelianVarieties.ThetaHeightBounds.QuotientAddGroupAddCircle
import P.ExplicitAbelianVarieties.GoodReduction.IntegralAt
import P.ExplicitAbelianVarieties.ThetaHeightBounds.Tangent

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {h : ℕ} (W : Matrix (Fin h) (Fin h) ℂ)

noncomputable def intermediateFieldInProof_18 (κ : ℂ) (k : ℕ) (z : FinInProof (Fin h)) (l : (Fin h →
    ℤ) × (Fin h → ℤ)) : ℂ :=
  κ * expDifferentiable 1 (nNeValuation k l) (expInProof_6 W) z

structure ComplexMatrixIntegralComplexData (v : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h)) : Prop where
  complex : ∃ M : Matrix _ _ ℂ, ∀ a, explicitBounds_3 W (v a) = M *ᵥ explicitBounds_3 W a
  integral : ∀ l, ∃ m, v (explicitBounds_2 l) = explicitBounds_2 m

structure MvPolynomialIsHomogeneousCondition_5 (R : Subring ℂ) (r t : ℕ) (B : FinInProof (Fin h) → FinInProof (Fin h) →
    ℝ) (F : FinInProof (Fin h) → ℂ) : Prop where
  differentiableAtGtTop : ∃ (v : FinInProof (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ), Differentiable ℂ f ∧
    (∀ a, F a = expInProof_3 (v a ⬝ᵥ explicitBounds_3 W a) * f (explicitBounds_3 W a)) ∧ ∀ a b,
      v a ⬝ᵥ explicitBounds_3 W b = v b ⬝ᵥ explicitBounds_3 W a + B a b
  period : ∀ l x, expInProof_3 (B (r ^ 2 • explicitBounds_2 l) x) * F (x + r ^ 2 • explicitBounds_2 l) =
    ((-1) ^ (l.1 ⬝ᵥ l.2)) ^ t * F x
  value : ∀ (i : ℕ) l, F (nNeValuation (r ^ i) l) ∈ R

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k j n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ}
    {R : Subring ℂ}
  {x z : FinInProof (Fin h)} {B B' : FinInProof (Fin h) → FinInProof (Fin h) →
    ℝ} {F G : FinInProof (Fin h) → ℂ} {v w : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {N Q' : FinInProof (Fin g) →ₗ[ℝ] FinInProof
    (Fin h)} {Q : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin g)}
  {q : ℕ}

private theorem existsSingleFstSum (φ : FinInProof (Fin h) →ₗ[ℝ] ℝ) :
    ∃ x, ∀ c, explicitBounds x c = φ c := by
  refine ⟨(fun i => φ (0, Pi.single i 1), fun i => -φ (Pi.single i 1, 0)), fun c => ?_⟩
  have e : c = ∑ i, c.2 i • ((0, Pi.single i 1) : FinInProof (Fin h)) + ∑ i, c.1 i • (Pi.single i 1,
    0) := by
    ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
  conv_rhs => rw [e]
  simp only [map_add, map_sum, map_smul]
  simp [explicitBounds, dotProduct, mul_comm]

private theorem aEqZero_20 (hW : IsSymmPosDefCondition W) :
    ∃ J : FinInProof (Fin h) → FinInProof (Fin h),
    (∀ a, explicitBounds_3 W (J a) = Complex.I • explicitBounds_3 W a) ∧
      (∀ a b, explicitBounds (J a) b = explicitBounds (J b) a) ∧
      ∀ a, explicitBounds (J a) a = 0 → a = 0 := by
  obtain ⟨P, hP⟩ := hW.existsToFunMapAdd
  obtain ⟨J, hJImpl⟩ : ∃ J : FinInProof (Fin h) → FinInProof (Fin h), ∀ a,
    explicitBounds_3 W (J a) = Complex.I • explicitBounds_3 W a :=
    ⟨fun a => P.symm (Complex.I • P a), fun a => by rw [← hP, P.apply_symm_apply]⟩
  have im : ∀ a, (fun i => (explicitBounds_3 W a i).im) = W.map Complex.im *ᵥ a.1 := fun a => by
    rw [← mulVecDotProductGt]
    funext i
    simp [explicitBounds_3, explicitBounds_5]
  have re : ∀ a, (fun i => (explicitBounds_3 W a i).re) = W.map Complex.im *ᵥ (J a).1 := fun a => by
    rw [← im, hJImpl]
    funext i
    simp
  have valuationDistinct_2 : ∀ a, J (J a) = -a := fun a => P.injective (by
    rw [map_neg, hP, hJImpl, hJImpl, smul_smul, Complex.I_mul_I, neg_one_smul])
  have form : ∀ a b, explicitBounds a b = a.1 ⬝ᵥ W.map Complex.im *ᵥ
    (J b).1 - b.1 ⬝ᵥ W.map Complex.im *ᵥ (J a).1 := by
    intro a b
    have e := congrArg Complex.re (dotProductMulVecDotProductCommEq hW.1 (explicitBounds_5 a.1)
      (explicitBounds_5 b.1))
    rw [← re, ← re]
    simp only [explicitBounds_3, explicitBounds_5, dotProduct, Complex.re_sum, Complex.re_ofReal_mul,
      Pi.add_apply, Complex.add_re,
      Complex.ofReal_re, mul_add, Finset.sum_add_distrib, explicitBounds] at e ⊢
    rw [e, Finset.sum_congr rfl fun i _ => mul_comm (a.2 i) (b.1 i)]
    ring
  have swap : ∀ x y : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ y = y ⬝ᵥ W.map Complex.im *ᵥ x :=
    fun x y => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (hW.1.map _).eq, dotProduct_comm]
  have value : ∀ a b, explicitBounds (J a) b =
      (J a).1 ⬝ᵥ W.map Complex.im *ᵥ (J b).1 + b.1 ⬝ᵥ W.map Complex.im *ᵥ a.1 := fun a b => by
    rw [form, valuationDistinct_2, Prod.fst_neg, mulVec_neg, dotProduct_neg, sub_neg_eq_add]
  refine ⟨J, hJImpl, fun a b => by rw [value, value, swap, swap b.1], fun a e => ?_⟩
  rw [value, add_eq_zero_iff_of_nonneg (by
    simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg (J a).1)
    (by simpa using hW.2.posSemidef.dotProduct_mulVec_nonneg a.1)] at e
  have zero : ∀ x : Fin h → ℝ, x ⬝ᵥ W.map Complex.im *ᵥ x = 0 → x = 0 := fun x k => by
    by_contra ne
    exact (hW.2.dotProduct_mulVec_pos ne).ne' (by simpa using k)
  refine P.map_eq_zero_iff.1 (funext fun i => Complex.ext ?_ ?_)
  · simpa [hP, zero _ e.1] using congrFun (re a) i
  · simpa [hP, zero _ e.2] using congrFun (im a) i

private theorem injectiveHJEq (hW : IsSymmPosDefCondition W) {J : FinInProof (Fin g) →
    FinInProof (Fin g)} {J' : FinInProof (Fin h) → FinInProof (Fin h)}
    (hJImpl : ∀ a, explicitBounds_3 Ω (J a) = Complex.I • explicitBounds_3 Ω a) (hJ' : ∀ a,
      explicitBounds_3 W (J' a) = Complex.I • explicitBounds_3 W a)
    (hN : ∃ M : Matrix _ _ ℂ, ∀ a, explicitBounds_3 W (N a) = M *ᵥ explicitBounds_3 Ω a)
      (a : FinInProof (Fin g)) : N (J a) = J' (N a) := by
  obtain ⟨P, hP⟩ := hW.existsToFunMapAdd
  obtain ⟨M, hM⟩ := hN
  exact P.injective (by rw [hP, hM, hJImpl, hJ', hM, mulVec_smul])

theorem xEqZ_3 (e : ∀ a, explicitBounds x a = explicitBounds z a) : x = z := by
  ext i
  · simpa [explicitBounds, dotProduct, Pi.single_apply] using e (0, Pi.single i 1)
  · simpa [explicitBounds, dotProduct, Pi.single_apply] using e (Pi.single i 1, 0)

theorem mulVecDotProduct_3 : ComplexMatrixIntegralComplexData W 0 := by
  refine ⟨⟨0, fun a => ?_⟩, fun _ => ⟨0, valueEqZero_64.symm⟩⟩
  funext i
  simp [explicitBounds_3, explicitBounds_5, mulVec, dotProduct]

theorem ComplexMatrixIntegralComplexData.comp (hvImpl : ComplexMatrixIntegralComplexData W v) (hw : ComplexMatrixIntegralComplexData W w) :
    ComplexMatrixIntegralComplexData W (v ∘ₗ w) := by
  obtain ⟨M, hM⟩ := hvImpl.complex
  obtain ⟨M', hM'⟩ := hw.complex
  refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
  obtain ⟨m, e⟩ := hw.integral l
  rw [LinearMap.comp_apply, e]
  exact hvImpl.integral m

theorem ComplexMatrixIntegralComplexData.symIdentity_15 (hvImpl : ComplexMatrixIntegralComplexData W v) (hW : IsSymmPosDefCondition W) :
    ∃ w, ComplexMatrixIntegralComplexData W w ∧ ∀ a c, explicitBounds (w a) c = explicitBounds a (v c) := by
  choose u hu using fun a : FinInProof (Fin h) => existsSingleFstSum
    { toFun c := explicitBounds a (v c)
      map_add' c d := by rw [map_add, explicitBoundsIdentity_5]
      map_smul' t c := by rw [map_smul, explicitBoundsIdentity_2]; rfl }
  replace hu : ∀ a c, explicitBounds (u a) c = explicitBounds a (v c) := hu
  let w : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h) :=
    { toFun := u
      map_add' a b := xEqZ_3 fun c => by
        rw [explicitBoundsIdentity_3, hu, hu, hu, explicitBoundsIdentity_3]
      map_smul' t a := xEqZ_3 fun c => by
        rw [explicitBoundsIdentity, hu, hu, explicitBoundsIdentity]; rfl }
  refine ⟨w, ⟨?_, fun l => xIdentity_33 fun m => ?_⟩, hu⟩
  · obtain ⟨J, hJImpl, symm, -⟩ := aEqZero_20 hW
    obtain ⟨P, hP⟩ := hW.existsToFunMapAdd
    have comm : ∀ a, w (J a) = J (w a) := fun a => xEqZ_3 fun c => by
      change explicitBounds (u _) _ = explicitBounds (J (u a)) c
      rw [hu, symm, ← injectiveHJEq hW hJImpl hJImpl hvImpl.complex, dotProductCommEq, ← hu,
        ← dotProductCommEq, symm]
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
    exact ⟨_, by rw [dotProductCommEq]; change -explicitBounds (u _) _ = _; rw [hu, e,
      ← dotProductCommEq,  subIdentity_5]⟩

theorem SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction.symIdentity_15 (r : X.MatrixMatrixConditionRetractAction W N Q' Q q n) :
    ComplexMatrixIntegralComplexData W (N ∘ₗ Q) ∧
    ∃ w, ComplexMatrixIntegralComplexData W w ∧ (∀ a c, explicitBounds (w a) c = explicitBounds a (N (Q c))) ∧
      ∃ m : ℕ, m ≠ 0 ∧ ∀ a, N (Q (w (N a))) = m • N a := by
  have subringMatrix_4 : ComplexMatrixIntegralComplexData W (N ∘ₗ Q) := by
    obtain ⟨M, hM⟩ := r.mvPolynomialDistinct.1.1
    obtain ⟨M', hM'⟩ := r.mvPolynomialDistinct.2.2.1
    refine ⟨⟨M * M', fun a => by rw [LinearMap.comp_apply, hM, hM', mulVec_mulVec]⟩, fun l => ?_⟩
    obtain ⟨m, hm, e⟩ := r.gEqInl l
    rw [LinearMap.comp_apply, e]
    exact r.finrankBound_4 m hm
  obtain ⟨w, hw, adj⟩ := subringMatrix_4.symIdentity_15 r.pNeEval
  have e : ∀ a, w (N a) = Q' a := fun a => xEqZ_3 fun c => by
    rw [adj, LinearMap.comp_apply, r.pullback, r.adjoint]
  refine ⟨subringMatrix_4, w, hw, adj, ?_⟩
  obtain rfl | n₀ := eq_or_ne n 0
  · obtain ⟨J, hJImpl, -⟩ := aEqZero_20 X.pNeEval
    obtain ⟨J', hJ', -, pos⟩ := aEqZero_20 r.pNeEval
    have zero : ∀ a, Q' a = 0 := fun a => pos _ (by
      rw [← injectiveHJEq r.pNeEval hJImpl hJ' r.mvPolynomialDistinct.2.1.1, r.adjoint, r.square]
      simp [explicitBounds])
    refine ⟨1, one_ne_zero, fun a => ?_⟩
    obtain rfl : a = 0 := xEqZ_3 fun c => by
      have := r.adjoint a (N c)
      rw [zero, r.retract] at this
      simpa [explicitBounds, r.ne_zero] using this.symm
    simp
  · exact ⟨n, n₀, fun a => by rw [e, r.square, map_nsmul]⟩

end ExplicitAbelianVarieties

end
