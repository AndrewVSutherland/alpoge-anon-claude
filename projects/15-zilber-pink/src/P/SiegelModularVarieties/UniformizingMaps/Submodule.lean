import P.SiegelModularVarieties.UniformizingMaps.ClosedBallClosedBallSubsetClosedBall
import P.SiegelModularVarieties.UniformizingMaps.AkMulFromCols
import P.SiegelModularVarieties.UniformizingMaps.PowApplyBij

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolydiscPointCounting.subringInProof_4
open PureShimura PureShimura.L Matrix Complex Filter Topology
open PureShimura.MonodromyFramework (arithmeticEqMvPolynomial fderivIdentity_11)
open PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory (mulVecMulVecCoeffGtEq aevalEqZero_2)
variable {D : Dt} (K : GaloisActionOnPoints.HasDerivAtCondition D) (t : Fin K.N → (Fin K.N → ℂ) → ℂ) (e Ψ : FlipCondition D.n ℂ) (v : Fin K.N → ℂ)

def comapIffValuation : Fin K.N → ℂ := ∑ i, matrixInProof_35 (arithmeticEqMvPolynomial t) v ((arithmeticEqMvPolynomial t v)⁻¹ᵀ i) i
def etaleLam : MatrixMvPolynomialCondition D.n ℂ := epImpl K *ᵥ (2 : ℂ) • comapIffValuation K t v
def inrLeValuation : FlipCondition D.n ℂ := D.e2 (K.B *ᵥ v) * D.e2 (etaleLam K t v)
def etaleLamMvPolynomial_2 : FlipCondition D.n ℂ := D.e2 (-etaleLam K t v) * D.e2 (-(K.B *ᵥ v))
def mvPolynomialInProof_9 : IntermediateFieldBaseSubmoduleSum D (Fin K.N) := D.e2 (K.B *ᵥ v) * (epImpl K * (arithmeticEqMvPolynomial t v)ᵀ)
def SubringSubtypeCondition := subgroupEquiv K e (inrLeValuation K t v) (arithmeticEqMvPolynomial t v) (arithmeticEqMvPolynomial t v)⁻¹
def matrixSubmodule_10 := matrixInProof_466 K e Ψ (inrLeValuation K t v) (etaleLamMvPolynomial_2 K t v) (arithmeticEqMvPolynomial t v) (arithmeticEqMvPolynomial t v)⁻¹
def submoduleInProof (r : Fin K.N) := matrixSubmodule_10 K t e Ψ v * matrixInProof_35 (SubringSubtypeCondition K t e) v ((arithmeticEqMvPolynomial t v)⁻¹ᵀ r)
variable {t e Ψ v} {d : Fin K.N → ℂ}
omit K in
theorem mulEqOne_11 {x : MatrixMvPolynomialCondition D.n ℂ} (h : ad D.L ℂ x ^ 3 = 0) : D.e2 x * D.e2 (-x) = 1 := by
  rw [pow_three] at h
  simp only [Dt.e2, matrixMapNegEq, pow_two, add_mul, mul_add, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc, h, mul_zero]
  module
theorem isNilpotentEqZero (u : Fin K.N → ℂ) : ad D.L ℂ (epImpl K *ᵥ u) ^ 3 = 0 := mvPolynomialIdentity_4 fun a b => by
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
  exact congrArg _ (MonodromyFramework.AlgImpl.submoduleExpSym (E := (D.ofRealIdentity_2 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (MonodromyFramework.AlgImpl.expIdentity D.mem)
    (MonodromyFramework.AlgImpl.shift (mulIdentityMulVecMulVecEq K u)) b)
theorem mulIdentity_965 (u : Fin K.N → ℂ) : ad D.L ℂ (epImpl K *ᵥ u) * epImpl K = 0 ∧ K.A * ad D.L ℂ (epImpl K *ᵥ u) = 0 := by
  have a : ad D.L ℂ (epImpl K *ᵥ u) * epImpl K = 0 := by
    have := mulIdentity_62 (AutomorphicForms.P.differentiableOnIdentity AutomorphicForms.P.mvPolynomialEqSum (mulIdentityMulVecMulVecEq K u)) (epImpl K)
    rwa [mulIdentity_431, Matrix.zero_mul] at this
  refine ⟨a, ?_⟩
  rw [← mulIdentity_503, Matrix.mul_assoc, ← neg_neg (isKillingDistinct D.L ℂ * _), ← mulIdentity_13, Matrix.mul_neg, ← Matrix.mul_assoc, ← transpose_mul, a]
  simp
theorem mulIdentity_777 : inrLeValuation K t v * epImpl K = D.e2 (K.B *ᵥ v) * epImpl K ∧ K.A * etaleLamMvPolynomial_2 K t v = K.A * D.e2 (-(K.B *ᵥ v)) := by
  obtain ⟨a, b⟩ := mulIdentity_965 K ((2 : ℂ) • comapIffValuation K t v)
  refine ⟨?_, ?_⟩
  · rw [inrLeValuation, Matrix.mul_assoc]; congr 1
    simp only [Dt.e2, etaleLam, sq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc, a, Matrix.mul_zero, smul_zero, add_zero]
  · rw [etaleLamMvPolynomial_2, ← Matrix.mul_assoc]; congr 1
    simp only [Dt.e2, etaleLam, sq, matrixMapNegEq, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, neg_mul_neg, Matrix.mul_neg, mulIdentity_62 b, b,
      Matrix.zero_mul, smul_zero, add_zero, neg_zero]
theorem matrixSumIdentityEq : DifferentiableAtMatrixCondition (fun w => ad D.L ℂ (K.B *ᵥ w)) v ∧ matrixInProof_35 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d = ad D.L ℂ (K.B *ᵥ d) := by
  have h := fun i j => (LinearMap.toContinuousLinearMap ((entryLinearMap ℂ ℂ i j).comp ((matrixInProof_14 D.L ℂ).comp K.B.mulVecLin))).hasFDerivAt
    (x := v)
  exact ⟨fun i j => (h i j).differentiableAt, Matrix.ext fun i j => congrArg (· d) (h i j).fderiv⟩
theorem matrixIdentity_10 {f : (Fin K.N → ℂ) → Fin K.N → ℂ} (differentiableOnGtEval : DifferentiableAt ℂ f v) (dt : ∀ b, DifferentiableAt ℂ (t b) (f v))
    (i : ∀ᶠ w in 𝓝 v, ∀ b, t b (f w) = t b w) (n : (arithmeticEqMvPolynomial t v).det ≠ 0) (n' : (arithmeticEqMvPolynomial t (f v)).det ≠ 0) {ι : Type} {z : FlipCondition D.n ℂ}
    {A : (Fin K.N → ℂ) → IntermediateFieldBaseSubmoduleSum D ι} (a : DifferentiableAtMatrixCondition A v) (a' : DifferentiableAtMatrixCondition A (f v)) (h : ∀ᶠ w in 𝓝 v, A (f w) = z * A w) (r : Fin K.N) :
    matrixInProof_35 A (f v) ((arithmeticEqMvPolynomial t (f v))⁻¹ᵀ r) = z * matrixInProof_35 A v ((arithmeticEqMvPolynomial t v)⁻¹ᵀ r) := by
  have c : arithmeticEqMvPolynomial t (f v) *ᵥ fderiv ℂ f v ((arithmeticEqMvPolynomial t v)⁻¹ᵀ r) = arithmeticEqMvPolynomial t v *ᵥ (arithmeticEqMvPolynomial t v)⁻¹ᵀ r := funext fun b => by
    rw [← fderivIdentity_11, ← fderivIdentity_11, ← EventuallyEq.fderiv_eq (f₁ := fun w => t b (f w)) (i.mono fun w k => k b), fderiv_fun_comp v (dt b) differentiableOnGtEval]
    rfl
  have c' := congrArg ((arithmeticEqMvPolynomial t (f v))⁻¹ *ᵥ ·) c
  simp only [← scalarColumnImage, mul_nonsing_inv _ n.isUnit, mul_one] at c'
  rw [mulVec_mulVec, nonsing_inv_mul _ n'.isUnit, one_mulVec] at c'
  rw [← c', ← matrixIdentity_78 a' differentiableOnGtEval, matrixIdentity_84 h, ((DifferentiableAtMatrixCondition.const z).mul a).2, matrixEqZero_21, Matrix.zero_mul, zero_add]
variable (auImpl : N.SubfieldCountableCondition)
include auImpl
theorem canonicalHeightsIdentity_2 : MvPolynomialIsHomogeneousCondition D.L (D.e2 (K.B *ᵥ v)) ∧ D.e2 (K.B *ᵥ v) * D.e2 (-(K.B *ᵥ v)) = 1 :=
  ⟨((auImpl D).1 _ (aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K v))).2, mulEqOne_11 (aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K v))⟩
theorem mvPolynomialEqAeval (m : SubmoduleSubmoduleConditionCondition e Ψ) (n : (arithmeticEqMvPolynomial t v).det ≠ 0) : Pt e (inrLeValuation K t v) (etaleLamMvPolynomial_2 K t v) (arithmeticEqMvPolynomial t v) (arithmeticEqMvPolynomial t v)⁻¹ := by
  have a := m.e2 (x := K.B *ᵥ v) (by rw [mulVec_mulVec, (m.epImpl K).2.1, zero_mulVec])
  have b := m.e2 (x := etaleLam K t v) (by rw [etaleLam, mulVec_mulVec, (m.epImpl K).1, zero_mulVec])
  exact ⟨(canonicalHeightsIdentity_2 K auImpl).1.mul ((auImpl D).1 _ (isNilpotentEqZero K _)).2, by
    rw [inrLeValuation, etaleLamMvPolynomial_2, mul_assoc, mulIdentity_62 (mulEqOne_11 (x := etaleLam K t v) (isNilpotentEqZero K _)), one_mul, (canonicalHeightsIdentity_2 K auImpl).2], nonsing_inv_mul _ n.isUnit,
    by rw [inrLeValuation, mulIdentity_62 a.1, b.1], by rw [inrLeValuation, mul_assoc, b.2, a.2]⟩
theorem contDiffAtInProof : DifferentiableAtMatrixCondition (fun w => D.e2 (K.B *ᵥ w)) v ∧ matrixInProof_35 (fun w => D.e2 (K.B *ᵥ w)) v d = D.e2 (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
  have c : ad D.L ℂ (K.B *ᵥ d) * ad D.L ℂ (K.B *ᵥ v) = ad D.L ℂ (K.B *ᵥ v) * ad D.L ℂ (K.B *ᵥ d) := by
    rw [← sub_eq_zero, ← mulIdentity_3, GaloisActionOnPoints.UnivMemAnalyticAtTheory.isDiscreteValuationRingIdentity (mulVecMulVecCoeffGtEq K _) (mulVecMulVecCoeffGtEq K _), valueEqZero]
  have z := GaloisActionOnPoints.UnivMemAnalyticAtTheory.triImpl c (aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)) (by rw [← addIdentity_2, ← mulVec_add, aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)])
    (by rw [← subIdentity, ← mulVec_sub, aevalEqZero_2 auImpl (mulVecMulVecCoeffGtEq K _)])
  obtain ⟨a, a'⟩ := matrixSumIdentityEq K (v := v) (d := d)
  obtain ⟨b, b'⟩ := a.mul a (d := d)
  have h := fun i j => (((a i j).hasFDerivAt.const_add ((1 : FlipCondition D.n ℂ) i j)).fun_add ((b i j).hasFDerivAt.const_mul (2 : ℂ)⁻¹))
  simp only [Dt.e2, sq]
  refine ⟨fun i j => (h i j).differentiableAt, Eq.trans (b := matrixInProof_35 (fun w => ad D.L ℂ (K.B *ᵥ w)) v d + (2 : ℂ)⁻¹ •
    matrixInProof_35 (fun w => ad D.L ℂ (K.B *ᵥ w) * ad D.L ℂ (K.B *ᵥ w)) v d) (Matrix.ext fun i j => congrArg (· d) (h i j).fderiv) ?_⟩
  rw [b', a', c, add_mul, add_mul, one_mul, smul_mul_assoc, mul_assoc, z]
  module
theorem morSubalgebraEndGt (a : DifferentiableAtMatrixCondition (arithmeticEqMvPolynomial t) v) : DifferentiableAtMatrixCondition (mvPolynomialInProof_9 K t) v ∧ matrixInProof_35 (mvPolynomialInProof_9 K t) v d =
    D.e2 (K.B *ᵥ v) * (ad D.L ℂ (K.B *ᵥ d) * (epImpl K * (arithmeticEqMvPolynomial t v)ᵀ) + epImpl K * (matrixInProof_35 (arithmeticEqMvPolynomial t) v d)ᵀ) := by
  obtain ⟨b, b'⟩ := (DifferentiableAtMatrixCondition.const (epImpl K)).mul (B := fun w => (arithmeticEqMvPolynomial t w)ᵀ) (d := d) fun i j => a j i
  obtain ⟨c, c'⟩ := (contDiffAtInProof K auImpl (d := d)).1.mul b (d := d)
  refine ⟨c, c'.trans ?_⟩
  rw [b', (contDiffAtInProof K auImpl).2, matrixEqZero_21, Matrix.zero_mul, zero_add, Matrix.mul_add, Matrix.mul_assoc]; rfl
theorem rangeIdentity_8 (a : DifferentiableAtMatrixCondition (arithmeticEqMvPolynomial t) v) (n : (arithmeticEqMvPolynomial t v).det ≠ 0) :
    inrLeValuation K t v *ᵥ comapIdentity D.y₀ = (-2 * I) • ∑ i, (matrixInProof_35 (mvPolynomialInProof_9 K t) v ((arithmeticEqMvPolynomial t v)⁻¹ᵀ i))ᵀ i := by
  have b : ∑ i, (matrixInProof_35 (mvPolynomialInProof_9 K t) v ((arithmeticEqMvPolynomial t v)⁻¹ᵀ i))ᵀ i = D.e2 (K.B *ᵥ v) *ᵥ ((I / 2) • comapIdentity D.y₀ + epImpl K *ᵥ comapIffValuation K t v) := by
    rw [← sumEqComapIdentity K (nonsing_inv_mul _ n.isUnit), comapIffValuation, mulVec_sum, ← Finset.sum_add_distrib, mulVec_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(morSubalgebraEndGt K auImpl a).2]; rfl
  have c : ad D.L ℂ (etaleLam K t v) *ᵥ comapIdentity D.y₀ = -I • etaleLam K t v := by rw [mulVecDotProductEq, neg_smul]; exact congrArg _ (mulIdentityMulVecMulVecEq K _)
  rw [b, inrLeValuation, ← mulVec_mulVec, ← mulVec_smul]
  congr 1
  rw [Dt.e2, sq, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, c, mulVec_smul, valueEqZero_5, etaleLam, mulVec_smul]
  match_scalars
  · linear_combination I_mul_I
  · ring
theorem mvPolynomialEqMul_16 : (mvPolynomialInProof_9 K t v)ᵀ * isKillingDistinct D.L ℂ = arithmeticEqMvPolynomial t v * (K.A * D.e2 (-(K.B *ᵥ v))) := by
  have := congrArg (· * D.e2 (-(K.B *ᵥ v))) ((canonicalHeightsIdentity_2 K auImpl (v := v)).1.isKillingDistinct (canonicalHeightsIdentity_2 K auImpl).2)
  simp only [mul_assoc, (canonicalHeightsIdentity_2 K auImpl).2, mul_one] at this
  simp only [mvPolynomialInProof_9, transpose_mul, transpose_transpose, Matrix.mul_assoc, this, mulIdentity_62 (mulIdentity_503 K)]
variable (ch : N.EqvSymCondition)
include ch
theorem linearMapIff {y : MatrixMvPolynomialCondition D.n ℝ} (hy : y ∈ D.X) (x : MatrixMvPolynomialCondition D.n ℂ) : (D.natDegreeNeEval_2 y *ᵥ x = x ↔ ∃ u, inrLeValuation K t (K.cd y) *ᵥ epImpl K *ᵥ u = x) ∧
    (D.pm y *ᵥ x = 0 ↔ K.A *ᵥ etaleLamMvPolynomial_2 K t (K.cd y) *ᵥ x = 0) := by
  have i := (canonicalHeightsIdentity_2 K auImpl (v := K.cd y)).2
  have m := AutomorphicForms.P.chartMulIdentity ch auImpl hy
  have c := (GaloisActionOnPoints.UnivMemAnalyticAtTheory.sMemEval (RingHom.id ℂ) AutomorphicForms.P.mvPolynomialEqSum (AutomorphicForms.P.chartImpl ch auImpl hy).1 m (D.e2 (-D.co D.y₀ y) *ᵥ x)).1
  simp only [mulVec_mulVec _ (inrLeValuation K t _), mulVec_mulVec _ K.A, mulIdentity_777 K]
  rw [(K.bij.2 y hy).2.2] at i ⊢
  refine ⟨⟨fun h => ⟨(K.Bᵀ * isKillingDistinct D.L ℂ) *ᵥ ((AutomorphicForms.P.E D y)⁻¹ * D.natDegreeNeEval_2 y) *ᵥ x, ?_⟩, fun ⟨u, h⟩ => ?_⟩, ?_⟩
  · rw [mulVec_mulVec, Matrix.mul_assoc, mulIdentity_542, mulVec_mulVec, mul_assoc, m.b, mulIdentity_62 (mul_nonsing_inv _ m.u), one_mul, h]
  · rw [← h, ← mulIdentity_431, ← Matrix.mul_assoc, mulVec_mulVec, mulIdentity_62 m.a]
  · rw [RingHom.coe_id, Function.id_comp, mulVec_mulVec x (AutomorphicForms.P.E D y), i, one_mulVec] at c
    rw [← c, ← mulVec_mulVec]
    exact ⟨fun h => by rw [← mulIdentity_485, ← mulVec_mulVec, h, mulVec_zero], fun h => by rw [← K.differentiableOnIdentity.2, ← mulVec_mulVec, h, mulVec_zero]⟩
omit ch in
theorem mvPolynomialEqSubring_2 (ofRealIdentity : GaloisActionOnPoints.ToRCondition) {τ : Fin K.N → MatrixMvPolynomialCondition D.n ℝ → ℂ} {γ : memPts D.n} (g : ArithmeticActionCondition_2 D.L D.y₀ γ) (i : ∀ b, ∀ x ∈ D.X, τ b (arithmeticAction γ x) = τ b x)
    (hvImpl : v ∈ K.Ω) (a : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) v)
    (a' : ∀ b, AnalyticAt ℂ (fun w => τ b (K.pt w)) (K.cd (arithmeticAction γ (K.pt v)))) :
    mvPolynomialInProof_9 K (fun b w => τ b (K.pt w)) (K.cd (arithmeticAction γ (K.pt v))) = AutomorphicForms.adjoinEqA D γ * mvPolynomialInProof_9 K (fun b w => τ b (K.pt w)) v := by
  obtain ⟨z1Impl, -, powMemAddSubmonoid⟩ := AutomorphicForms.P.mulEqArithmeticAction g
  obtain ⟨hy, ev⟩ := K.bij.1 v hvImpl
  have hy' := (powMemAddSubmonoid _ hy).1
  have u := mul_nonsing_inv _ z1Impl.1
  have k : (mvPolynomialInProof_9 K (fun b w => τ b (K.pt w)) (K.cd (arithmeticAction γ (K.pt v))))ᵀ * isKillingDistinct D.L ℂ * AutomorphicForms.adjoinEqA D γ =
      (mvPolynomialInProof_9 K (fun b w => τ b (K.pt w)) v)ᵀ * isKillingDistinct D.L ℂ := by
    rw [mvPolynomialEqMul_16 K auImpl, mvPolynomialEqMul_16 K auImpl]
    refine Matrix.ext_iff_mulVec.2 fun x => funext fun b => ?_
    have c := ((ofRealIdentity D K _ z1Impl _ hy _ (powMemAddSubmonoid _ hy)).2.2.2 0 (τ b) ((GaloisActionOnPoints.UnivMemAnalyticAtTheory.analyticAtIff_2 K hy').2 (a' b))).2 x
    have q : (fun w => GaloisActionOnPoints.isHomogeneousEqEval_3 D (AutomorphicForms.adjoinEqA D γ) 0 (τ b) (K.pt w)) =ᶠ[𝓝 v] fun w => τ b (K.pt w) := by
      filter_upwards [K.op.1.mem_nhds hvImpl] with w hw
      have hx := (K.bij.1 w hw).1
      rw [GaloisActionOnPoints.isHomogeneousEqEval_3, (ofRealIdentity D K _ z1Impl _ hx _ (powMemAddSubmonoid _ hx)).1, i b _ hx, pow_zero, div_one]
    rw [GaloisActionOnPoints.UnivMemAnalyticAtTheory.fderivIdentity_17 K hy (by rw [ev]; exact ((a b).congr q.symm).differentiableAt), ev, q.fderiv_eq, Nat.cast_zero, zero_mul, zero_mul, sub_zero, GaloisActionOnPoints.isHomogeneousEqEval_3,
      (ofRealIdentity D K _ z1Impl _ hy _ (powMemAddSubmonoid _ hy)).1, GaloisActionOnPoints.UnivMemAnalyticAtTheory.fderivIdentity_17 K hy' (a' b).differentiableAt] at c
    simp only [← mulVec_mulVec, ← fderivIdentity_11]
    simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, div_one] at c
    exact c.symm
  replace k := k.trans (congrArg (_ * ·) (MvPolynomialIsHomogeneousCondition.isKillingDistinct z1Impl.2 u).symm)
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul] at k
  have := congrArg (fun X : Matrix (Fin K.N) (Fin D.n) ℂ => X * ((AutomorphicForms.adjoinEqA D γ)⁻¹ * (isKillingDistinct D.L ℂ)⁻¹)) k
  simp only [Matrix.mul_assoc, mulIdentity_62 u, one_mul, k1Impl, Matrix.mul_one] at this
  exact transpose_injective this

end PureShimuraBounds.PolydiscPointCounting.subringInProof_4
