import P.ExplicitAbelianVarieties.ThetaHeightBounds.ActionVector
import P.ExplicitAbelianVarieties.ThetaHeightBounds.PMembership
import P.ExplicitAbelianVarieties.ThetaHeightBounds.ComplexAdjoint

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : FinInProof (Fin h)}
  {B B' : FinInProof (Fin h) → FinInProof (Fin h) → ℝ} {F G : FinInProof (Fin h) →
    ℂ} {v w : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h)}

namespace GeneratesIntermediateFieldCondition

theorem mono {R' : Subring ℂ} (b : GeneratesIntermediateFieldCondition r W κ R) (le : R ≤ R') : GeneratesIntermediateFieldCondition r W κ R' :=
  ⟨le b.1, fun t => le (b.2.1 t), fun a => have ⟨h₀, h₁, j, h₂, h₃⟩ := b.2.2 a
    ⟨h₀, fun i => le (h₁ i), j, h₂, le h₃⟩⟩

theorem expMemR (b : GeneratesIntermediateFieldCondition r W κ R) (hx : ExplicitBoundsCondition_3 x)
    (hz : ExplicitBoundsCondition_3 z) (t : ℤ) : expInProof_3 (t * explicitBounds x z) ∈ R := by
  obtain ⟨q, e⟩ := qIdentity_17 hx hz
  simpa [e] using b.2.1 (t * q)

theorem isRightMembership (b : GeneratesIntermediateFieldCondition r W κ R) (hx : ExplicitBoundsCondition_3 x) : κ * expInProof_6 W x ∈ R := by
  obtain ⟨a, rfl⟩ := xIdentity_21 hx
  obtain ⟨-, -, c, -⟩ := b.2.2 a
  simpa using (b.2.2 (a - explicitBounds_9 c)).2.1 c

theorem specMapIdentity_3 (b : GeneratesIntermediateFieldCondition r W κ R) (hx : ExplicitBoundsCondition_3 x) :
    ∃ l, ∃ u ∈ R, u * (κ * expInProof_6 W (x + nNeValuation r l)) = 1 := by
  obtain ⟨a, rfl⟩ := xIdentity_21 hx
  obtain ⟨-, -, c, h₀, h₁⟩ := b.2.2 a
  refine ⟨valuationInteger c, _, h₁, ?_⟩
  rw [nNeValuation, ← valuationIntegerIdentity, ← explicitBoundsIdentity_14,
    ← addIdentity_32]
  exact div_mul_cancel₀ _ h₀

theorem rMembership_2 (b : GeneratesIntermediateFieldCondition r W κ R) (k₀ : k ≠ 0) (hx : ExplicitBoundsCondition_3 x) (l) :
    intermediateFieldInProof_18 W κ k x l ∈ R := by
  have u : ExplicitBoundsCondition_3 (nNeValuation k l) := isRatInProof_6 (oneNeZeroInProof l) k₀
  rw [intermediateFieldInProof_18, expDifferentiable, mul_left_comm]
  exact R.mul_mem (by
    simpa using b.expMemR u hx 1) (b.isRightMembership (mulNeZero hx u))

theorem dEqNatDegree (b : GeneratesIntermediateFieldCondition r W κ R) (hW : IsSymmPosDefCondition W) (k₀ : k ≠ 0) (l) :
    ∃ u ∈ R, ∃ c : FactorialCarrier (Fin h) k,
    ∀ z, intermediateFieldInProof_18 W κ k z l = u * intermediateFieldInProof_18 W κ k z (valuationInteger c) := by
  have := NeZero.mk k₀
  obtain ⟨c, hc⟩ := valuationIntegerIdentity_2 (m := k) l
  obtain ⟨m, hm⟩ := hc 0
  rw [show valuationInteger (0 : FactorialCarrier (Fin h) k) = 0 by
    ext <;> simp [valuationInteger], zero_add, zero_add] at hm
  have e₁ : nNeValuation k l = explicitBounds_4 c + explicitBounds_2 m := by
    rw [nNeValuation, hm, addIdentity_14, explicitBoundsEq, smul_add,
      valuationIntegerIdentity, Int.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 k₀)]
  have e₂ := expIdentity_14 1 (explicitBounds_4 c) (explicitBounds_2 m) (expInProof_6 W)
  rw [hW.expDifferentiableEqPow, expDifferentiableIdentity, ← expEqPow,
    ← inv_smul_eq_iff₀ (expNeZero _)] at e₂
  refine ⟨_, R.mul_mem (b.expMemR (oneNeZeroInProof m)
    (oneNeZeroElim c) (-1)) (b.2.1 (m.1 ⬝ᵥ m.2 : ℤ)), c, fun z => ?_⟩
  rw [intermediateFieldInProof_18, intermediateFieldInProof_18, e₁, ← e₂, nNeValuation,
    ← valuationIntegerIdentity]
  simp only [Pi.smul_apply, smul_eq_mul, expInProof_3, ← Complex.exp_neg]
  push_cast
  ring_nf

end GeneratesIntermediateFieldCondition

end ExplicitAbelianVarieties

end

section

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : FinInProof (Fin h)}
  {B B' : FinInProof (Fin h) → FinInProof (Fin h) → ℝ} {F G : FinInProof (Fin h) →
    ℂ} {v w : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h)}
  {Γ : Subgroup (RingAut ℂ)} {X : SubgroupRingAutMatrixActionData g k Γ} {N Q' : FinInProof (Fin g) →ₗ[ℝ] FinInProof
    (Fin h)} {Q : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin g)}
  {q : ℕ}

private theorem expIdentity_179 (n : ℕ) (s : ℂ) : expInProof_3 (n * s) = expInProof_3 s ^ n := by
  rw [expInProof_3, mul_left_comm, Complex.exp_nat_mul, expInProof_3]

private theorem castSmulEqNsmulEq (k : ℕ) (m : (Fin h → ℤ) × (Fin h → ℤ)) :
    explicitBounds_2 (k • m) = k • explicitBounds_2 m := by
  ext <;> simp [explicitBounds_2]

private theorem hfMulApply {d d' : ℝ} (hF : DifferentiableExpCondition W d F)
    (hG : DifferentiableExpCondition W d' G) : DifferentiableExpCondition W (d + d') (F * G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨f', hf', e'⟩ := hG
  refine ⟨f * f', hf.mul hf', fun a => ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, e, e', Complex.ofReal_add, add_mul, expIdentity_4]
  ring

private theorem powApplyMulPow (hF : DifferentiableExpCondition W 1 F) (n : ℕ) :
    DifferentiableExpCondition W n (F ^ n) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨f ^ n, hf.pow n, fun a => ?_⟩
  rw [Pi.pow_apply, Pi.pow_apply, e, mul_pow, Complex.ofReal_natCast, expIdentity_179,
    Complex.ofReal_one, one_mul]

private theorem smulInProof_3 (hW : IsSymmPosDefCondition W) (κ : ℂ) (k : ℕ) (l) :
    DifferentiableExpCondition W 1 (intermediateFieldInProof_18 W κ k · l) :=
  (hW.isOpenUnivDifferentiableOnConst.expDifferentiable hW _).smul κ

private theorem evalIdentity_68 {Ω : Matrix (Fin g) (Fin g) ℂ} (mvPowerSeriesPderiv : IsSymmPosDefCondition Ω) {d : ℝ}
    {H : FinInProof (Fin g) → ℂ} (hH : DifferentiableExpCondition Ω d H)
    {T : FinInProof (Fin h) → FinInProof (Fin g)} {M : Matrix (Fin g) (Fin h) ℂ} (hM : ∀ a,
      explicitBounds_3 Ω (T a) = M *ᵥ explicitBounds_3 W a)
    (hB : ∀ a b, B a b = d * explicitBounds (T a) (T b)) :
      ∃ (v : FinInProof (Fin h) → Fin h → ℂ) (f : (Fin h → ℂ) → ℂ),
      Differentiable ℂ f ∧ (∀ a, H (T a) = expInProof_3 (v a ⬝ᵥ explicitBounds_3 W a) * f (explicitBounds_3 W a)) ∧
        ∀ a b, v a ⬝ᵥ explicitBounds_3 W b = v b ⬝ᵥ explicitBounds_3 W a + B a b := by
  obtain ⟨f, hf, e⟩ := hH
  refine ⟨fun a => (d : ℂ) • (explicitBounds_5 (T a).1 ᵥ* M), fun z => f (M *ᵥ z),
    hf.comp (differentiable_pi.2 fun j => ?_),
    fun a => ?_, fun a b => ?_⟩
  · simp only [mulVec, dotProduct]
    fun_prop
  · simp only [e, smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul]
  · simp only [smul_dotProduct, ← dotProduct_mulVec, ← hM, smul_eq_mul, hB]
    rw [addIdentity_156 mvPowerSeriesPderiv.1 (T a), Complex.ofReal_mul, mul_add]

private theorem symEqPow (hW : IsSymmPosDefCondition W) (k₀ : k ≠ 0) (z : FinInProof (Fin h))
    (l m) :
    expInProof_3 (explicitBounds (k • explicitBounds_2 m) z) * intermediateFieldInProof_18 W κ k
      (z + k • explicitBounds_2 m) l =
      (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * intermediateFieldInProof_18 W κ k z l := by
  have e₁ : expInProof_3 ((2 * explicitBounds (nNeValuation k l) (explicitBounds_2 (k • m)) : ℝ) : ℂ) = 1 := by
    rw [nNeValuation, castSmulEqNsmulEq, ← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity,
      explicitBoundsIdentity_2,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 k₀), subIdentity_5,
        ← expEqOne_3 (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1)]
    norm_cast
  have e₂ : (k • m).1 ⬝ᵥ (k • m).2 = k ^ 2 * (m.1 ⬝ᵥ m.2) := by
    rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
      sq, mul_assoc]
  have e₃ : expInProof_3 (explicitBounds (explicitBounds_2 (k • m)) z) * expInProof_3
    (-(explicitBounds (explicitBounds_2 (k • m)) z : ℝ)) = 1 := by
      rw [← expIdentity_4, add_neg_cancel, expEqOne]
  rw [← castSmulEqNsmulEq, intermediateFieldInProof_18, intermediateFieldInProof_18, expDifferentiableEqExp hW,
    e₁, e₂]
  linear_combination (κ * (-1) ^ (k ^ 2 * (m.1 ⬝ᵥ m.2) : ℤ) * expDifferentiable 1 (nNeValuation k l)
    (expInProof_6 W) z) * e₃

private theorem ComplexMatrixIntegralComplexData.isRatInProof_11 (hvImpl : ComplexMatrixIntegralComplexData W v) (k₀ : k ≠ 0) (l) :
    ExplicitBoundsCondition_3 (v (nNeValuation k l)) := by
  obtain ⟨m, hm⟩ := hvImpl.integral l
  exact ⟨k, m, k₀, by rw [← map_smul, nNeValuation, smul_inv_smul₀ (Nat.cast_ne_zero.2 k₀), hm]⟩

theorem MvPolynomialIsHomogeneousCondition_5.mul (hF : MvPolynomialIsHomogeneousCondition_5 W R r t B F) (hG : MvPolynomialIsHomogeneousCondition_5 W R r t' B' G) :
    MvPolynomialIsHomogeneousCondition_5 W R r (t + t') (B + B') (F * G) := by
  obtain ⟨v, f, hf, e, s⟩ := hF.differentiableAtGtTop
  obtain ⟨v', f', hf', e', s'⟩ := hG.differentiableAtGtTop
  refine ⟨⟨v + v', f * f', hf.mul hf', fun a => ?_, fun a b => ?_⟩, fun l x => ?_,
    fun i l => R.mul_mem (hF.value i l) (hG.value i l)⟩
  · rw [Pi.mul_apply, Pi.mul_apply, Pi.add_apply, add_dotProduct, expIdentity_4, e, e']
    ring
  · simp only [Pi.add_apply, add_dotProduct, s a b, s' a b, Complex.ofReal_add]
    ring
  · simp only [Pi.add_apply, Pi.mul_apply, Complex.ofReal_add, expIdentity_4, pow_add]
    rw [mul_mul_mul_comm, hF.period, hG.period, mul_mul_mul_comm]

theorem MvPolynomialIsHomogeneousCondition_5.pow (hF : MvPolynomialIsHomogeneousCondition_5 W R r t B F) (n : ℕ) : MvPolynomialIsHomogeneousCondition_5 W R r (n * t) (n • B) (F ^ n) := by
  induction n with
  | zero =>
    exact ⟨⟨0, 1, differentiable_const _, by simp [expEqOne], by simp⟩, by
      simp [expEqOne], by simp⟩
  | succ n ih =>
    rw [Nat.succ_mul, succ_nsmul, pow_succ]
    exact ih.mul hF

theorem MvPolynomialIsHomogeneousCondition_5.subDotProductSmulDotProduct (hF : MvPolynomialIsHomogeneousCondition_5 W R r t B F) (hW : IsSymmPosDefCondition W) (hB : ∀ a b,
    B a b = n * explicitBounds a b) : DifferentiableExpCondition W n F := by
  obtain ⟨v, f, hf, e, s⟩ := hF.differentiableAtGtTop
  obtain ⟨P, hP⟩ := hW.existsToFunMapAdd
  let u : FinInProof (Fin h) → Fin h → ℂ := fun a => v a - (n : ℂ) • explicitBounds_5 a.1
  have symm (a b) : u a ⬝ᵥ explicitBounds_3 W b = u b ⬝ᵥ explicitBounds_3 W a := by
    simp only [u, sub_dotProduct, smul_dotProduct, smul_eq_mul]
    rw [s a b, hB, addIdentity_156 hW.1 a b]
    push_cast
    ring
  let c : (Fin h → ℂ) → ℂ := fun z => ∑ j, (u (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hc (a) : c (explicitBounds_3 W a) = u a ⬝ᵥ explicitBounds_3 W a := Finset.sum_congr rfl fun j _ => by
    rw [← symm, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => expInProof_3 (c z) * f z, (differentiableExp.comp ?_).mul hf, fun a => ?_⟩
  · simp only [c, dotProduct]
    fun_prop
  · rw [e, ← mul_assoc, ← expIdentity_4, hc, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      Complex.ofReal_natCast,
      add_sub_cancel]

theorem ComplexMatrixIntegralComplexData.symGtPow_3 (hvImpl : ComplexMatrixIntegralComplexData W v) (hW : IsSymmPosDefCondition W)
    (b : GeneratesIntermediateFieldCondition r W κ R) (r₀ : r ≠ 0) (n : ℕ)
    (l) : MvPolynomialIsHomogeneousCondition_5 W R r (r * n) (fun a c => explicitBounds (n • a - 2 • v a) (n • c - 2 • v c))
      fun a => intermediateFieldInProof_18 W κ (r ^ 2) (n • a - 2 • v a) l := by
  obtain ⟨M, hM⟩ := hvImpl.complex
  let u : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h) := n • LinearMap.id - 2 • v
  have lin (m m') (e : v (explicitBounds_2 m) = explicitBounds_2 m') :
    u (explicitBounds_2 m) = explicitBounds_2 (n • m - 2 • m') := by
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, e]
    ext <;> simp [explicitBounds_2]
  have hu : ComplexMatrixIntegralComplexData W u := by
    refine ⟨⟨n • 1 - 2 • M, fun a => ?_⟩, fun m => (hvImpl.integral m).elim fun m' e => ⟨_, lin m m' e⟩⟩
    rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, sub_mulVec, smul_mulVec,
      smul_mulVec,
      one_mulVec, ← hM, sub_eq_add_neg, addIdentity_79, fstNegSndNegEq_2, ← Nat.cast_smul_eq_nsmul ℝ,
      ← Nat.cast_smul_eq_nsmul ℝ, smulFstSmulSndEq_2, smulFstSmulSndEq_2, Complex.ofReal_natCast,
        Complex.ofReal_natCast,
      Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, ← sub_eq_add_neg, LinearMap.id_apply]
  change MvPolynomialIsHomogeneousCondition_5 W R r (r * n) (fun a c => explicitBounds (u a) (u c)) fun a =>
    intermediateFieldInProof_18 W κ (r ^ 2) (u a) l
  clear_value u
  obtain ⟨M', hM'⟩ := hu.complex
  refine ⟨evalIdentity_68 hW (smulInProof_3 hW κ _ l) hM' fun a c => (one_mul _).symm,
    fun m x => ?_,
    fun i m => b.rMembership_2 (pow_ne_zero 2 r₀) (hu.isRatInProof_11 (pow_ne_zero i r₀) m) l⟩
  obtain ⟨m', e⟩ := hvImpl.integral m
  obtain ⟨c, hc⟩ : Even ((r : ℤ) ^ 4 * n ^ 2 - r * n) := by
    simp only [Int.even_sub, Int.even_mul, Int.even_pow]
    tauto
  rw [map_add, map_nsmul, lin m m' e, symEqPow hW (pow_ne_zero 2 r₀), ← zpow_natCast,
    ← _root_.zpow_mul,
    ← expEqPow, ← expEqPow]
  congr 1
  refine expIdentity_9 (c * (m.1 ⬝ᵥ m.2) + r ^ 4 * (2 * (m'.1 ⬝ᵥ m'.2) - n *
    (m.1 ⬝ᵥ m'.2 + m'.1 ⬝ᵥ m.2))) ?_
  norm_cast
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, sub_dotProduct,
    dotProduct_sub,
    smul_dotProduct, dotProduct_smul]
  simp only [nsmul_eq_mul]
  push_cast
  linear_combination (m.1 ⬝ᵥ m.2) * hc

theorem ComplexMatrixIntegralComplexData.symGtPow (hvImpl : ComplexMatrixIntegralComplexData W v) (hW : IsSymmPosDefCondition W)
    (b : GeneratesIntermediateFieldCondition r W κ R) (r₀ : r ≠ 0) (l) :
    MvPolynomialIsHomogeneousCondition_5 W R r 0 (fun a c => 2 * explicitBounds (v a) (v c)) fun a =>
      intermediateFieldInProof_18 W κ (r ^ 2) (v a) l ^ 2 := by
  obtain ⟨M, hM⟩ := hvImpl.complex
  refine ⟨evalIdentity_68 hW (powApplyMulPow (smulInProof_3 hW κ _ l) 2) hM fun a c => by
    norm_num, fun m x => ?_,
    fun i m => R.pow_mem (b.rMembership_2 (pow_ne_zero 2 r₀) (hvImpl.isRatInProof_11 (pow_ne_zero i r₀) m)
      l) 2⟩
  obtain ⟨m', e⟩ := hvImpl.integral m
  rw [map_add, map_nsmul, e, Complex.ofReal_mul, Complex.ofReal_ofNat, ← Nat.cast_ofNat (R := ℂ),
    expIdentity_179, ← mul_pow,
    symEqPow hW (pow_ne_zero 2 r₀), mul_pow, ← zpow_natCast, ← _root_.zpow_mul,
      mul_comm _ ((2 : ℕ) : ℤ),
    _root_.zpow_mul]
  simp

theorem SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction.symGtPow_2 (e : X.MatrixMatrixConditionRetractAction W N Q' Q q n) (r₀ : r ≠ 0) {d : ℕ}
    {F : FinInProof (Fin g) → ℂ}
    (hF : ActionCondition X.Ω X.lattice (r ^ 4 * q * d) F) (int : X.IntegralAtImpl r R F) :
    MvPolynomialIsHomogeneousCondition_5 W R r 0 (fun a c => d * explicitBounds (N (Q a)) (N (Q c))) fun a =>
      F (((r ^ 2 : ℕ) : ℝ)⁻¹ • Q a) := by
  obtain ⟨M, hM⟩ := e.mvPolynomialDistinct.2.2.1
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨evalIdentity_68 X.pNeEval hF.1 (M := (((r ^ 2 : ℕ) : ℝ)⁻¹ : ℝ) • M) (fun a =>
    ?_) fun a c => ?_,
    fun m x => ?_, fun i m => ?_⟩
  · rw [smulFstSmulSndEq_2, hM, smul_mulVec, Complex.coe_smul]
  · rw [e.pullback, explicitBoundsIdentity, explicitBoundsIdentity_2]
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.gEqInl m
    rw [pow_zero, one_mul, ← congrFun (hF.2 l hl) (_ • Q x), expDifferentiable, e.pullback, map_add,
      map_nsmul, el, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero 2 r₀)),
        explicitBoundsIdentity,
      explicitBoundsIdentity_2]
    congr 2
    norm_cast
    push_cast
    field_simp
  · obtain ⟨l, hl, el⟩ := e.gEqInl m
    have r₂ : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 r₀
    have := int (2 + i) (((r ^ (2 + i) : ℕ) : ℚ)⁻¹ • l) (by
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 (pow_ne_zero _ r₀))])
    rw [actionEq_2, ← el, pow_add, Rat.cast_inv, Rat.cast_natCast, Nat.cast_mul, mul_inv,
      mul_smul] at this
    rwa [nNeValuation, map_smul]

theorem SubgroupRingAutMatrixActionData.MatrixMatrixConditionRetractAction.kerGt (e : X.MatrixMatrixConditionRetractAction W N Q' Q q n) (b : GeneratesIntermediateFieldCondition r W κ R)
    (r₀ : r ≠ 0) (l l')
    {d : ℕ} (odd : Odd d) {F : FinInProof (Fin g) → ℂ} (hF : F = fun a =>
      intermediateFieldInProof_18 W κ (r ^ 2) (N (r ^ 2 • a)) l * intermediateFieldInProof_18 W κ (r ^ 2)
        (N (r ^ 2 • a)) l' ^ d) :
    ActionCondition X.Ω X.lattice (r ^ 4 * q * (d + 1)) F ∧ X.IntegralAtImpl r R F := by
  obtain ⟨M, hM⟩ := e.mvPolynomialDistinct.1.1
  have k₀ := pow_ne_zero 2 r₀
  have form (a c) :
    explicitBounds (r ^ 2 • N a) (N (r ^ 2 • c)) = (r ^ 4 * q : ℕ) * explicitBounds a c := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity,
      explicitBoundsIdentity_2, e.pullback]
    push_cast
    ring
  subst hF
  refine ⟨⟨?_, fun m hm => funext fun a => ?_⟩, fun i a ha => ?_⟩
  · have := DifferentiableExpCondition.inlMemInr (k := (r ^ 4 * q * (d + 1) : ℕ)) X.pNeEval (α := Unit)
      (fun _ => e.pNeEval)
      (fun _ => hfMulApply (smulInProof_3 e.pNeEval κ (r ^ 2) l)
        (powApplyMulPow (smulInProof_3 e.pNeEval κ (r ^ 2) l') d))
      (fun _ => r ^ 2 • N) (fun _ => r ^ 2 • M) (fun _ a => by
        rw [LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℝ, smulFstSmulSndEq_2, hM,
          Complex.ofReal_natCast,
          Nat.cast_smul_eq_nsmul, smul_mulVec]) fun a c => by
        rw [Fintype.sum_unique, LinearMap.smul_apply, LinearMap.smul_apply, ← map_nsmul N _ c, form]
        push_cast
        ring
    simpa only [Fintype.prod_unique, Pi.mul_apply, Pi.pow_apply, LinearMap.smul_apply,
      map_nsmul] using this
  · obtain ⟨u, hu⟩ := e.finrankBound_4 m hm
    have s : ((r ^ 4 * q * (d + 1) : ℕ) : ℝ) * (explicitBounds (explicitBounds_6 m) a : ℂ) =
        explicitBounds (r ^ 2 • explicitBounds_2 u) (N (r ^ 2 • a)) + d * explicitBounds
          (r ^ 2 • explicitBounds_2 u) (N (r ^ 2 • a)) := by
      rw [← hu, form]
      push_cast
      ring
    have sign : ((-1 : ℂ) ^ ((r ^ 2 : ℕ) ^ 2 * (u.1 ⬝ᵥ u.2) : ℤ)) ^ (d + 1) = 1 := by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
        odd.add_one.neg_one_pow,
        _root_.one_zpow]
    rw [expDifferentiable, s, expIdentity_4, expIdentity_179, smul_add, map_add,
      map_nsmul N _ (explicitBounds_6 m), hu, mul_mul_mul_comm, ← mul_pow,
      symEqPow e.pNeEval k₀, symEqPow e.pNeEval k₀, mul_pow, mul_mul_mul_comm,
        ← pow_succ', sign,
      one_mul]
  · obtain ⟨u, hu⟩ := e.finrankBound_4 _ ha
    have rat : ExplicitBoundsCondition_3 (N (r ^ 2 • explicitBounds_6 a)) :=
      ⟨r ^ i, r ^ 2 • u, pow_ne_zero i r₀, by
      rw [castSmulEqNsmulEq, ← hu, ← Nat.cast_smul_eq_nsmul ℚ _ a, actionEq_2, Rat.cast_natCast,
        map_nsmul, map_smul, smul_comm]⟩
    exact R.mul_mem (b.rMembership_2 k₀ rat l) (R.pow_mem (b.rMembership_2 k₀ rat l') d)

end ExplicitAbelianVarieties

end
