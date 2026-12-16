import P.PureShimuraVarieties.GaloisActionOnPoints.FContractibleSpace
import P.PureShimuraVarieties.GaloisActionOnPoints.Chart
import P.PureShimuraVarieties.GaloisActionOnPoints.LieFderiv
import P.PureShimuraVarieties.GaloisActionOnPoints.GrindMatchScalars
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
open Matrix Complex Filter Topology NormedSpace
open PureShimura.N (IsUnitCondition ComapIdentitySubmoduleCondition SubfieldCountableCondition EqvSymCondition)
open PureShimura.N.AddEqOfEqSubTransposePowTheory (submonoidInProof_3 ElimSubmonoidCondition subalgebraInProof_14 subalgebraIffAnalyticAt mulAssocMulNonsingInvCancelLeft mulEqLie)
open PureShimura.AutomorphicForms.P (mvPolynomialEqSum chartImpl E castGtIdentity)
open PureShimura.MonodromyFramework.IsBoundedPreimageDifferentiableAtTheory (AnalyticAtAnalyticAtFunSumCondition)
variable {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {ξ η Z Z' : MatrixMvPolynomialCondition D.n ℂ} {f f' g : DerivationMatrixCondition D} {φ ψ : MatrixMvPolynomialCondition D.n ℂ → ℂ} {k l : ℕ}

section
variable {R S : Type} [CommRing R] [CommRing S] (τ : R →+* S)
theorem linearIndependentMemSubmodule (v : MatrixMvPolynomialCondition D.n R) : v = ∑ i, v i • Pi.single i (1 : R) := by ext j; simp [Pi.single_apply]
theorem algebraMapIdentity_2 (v : MatrixMvPolynomialCondition D.n R) : ad D.L S (τ ∘ v) = (ad D.L R v).map τ := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem ringHomMapMulVecEq (G : FlipCondition D.n R) (v : MatrixMvPolynomialCondition D.n R) : G.map τ *ᵥ (τ ∘ v) = τ ∘ (G *ᵥ v) :=
  funext fun j => (RingHom.map_mulVec τ G v j).symm
theorem mapMatrixInProof_2 {G : FlipCondition D.n R} (h : IsUnitCondition D G) : IsUnitCondition D (G.map τ) := ⟨by
    have := h.1.map τ
    rwa [RingHom.map_det] at this, fun v => by
  have k : ∀ i, G.map τ * ad D.L S (Pi.single i 1) = ad D.L S (G.map τ *ᵥ Pi.single i 1) * G.map τ := fun i => by
    rw [show (Pi.single i 1 : MatrixMvPolynomialCondition D.n S) = τ ∘ Pi.single i 1 from funext fun j => by simp [Pi.single_apply, apply_ite τ],
      ringHomMapMulVecEq, algebraMapIdentity_2, algebraMapIdentity_2, ← Matrix.map_mul, ← Matrix.map_mul, h.2]
  rw [linearIndependentMemSubmodule v]
  simp only [mulVec_sum, mulVec_smul, L.sumIdentity_2, L.matrixMapSmulEq, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
    smul_mul_assoc, k]⟩
end
theorem ofRealInProof_4 {G : FlipCondition D.n ℝ} (h : IsUnitCondition D G) : IsUnitCondition D (G.map ofReal) := mapMatrixInProof_2 ofRealHom h
theorem ofRealInProof_5 {G : FlipCondition D.n ℝ} (h : G *ᵥ x ∈ D.X) : ComapIdentitySubmoduleCondition D (G.map ofReal) x (G *ᵥ x) :=
  ⟨h, by rw [← L.comapIdentityEqOfReal, sub_self, mulVec_zero]⟩

theorem mulVecMulVecExpIdentityEq (h : D.pm D.y₀ *ᵥ ξ = ξ) (k : D.pm D.y₀ *ᵥ η = η) : D.e2 ξ *ᵥ η = η := by
  have : ad D.L ℂ ξ *ᵥ η = 0 := by
    rw [← k, mulVec_mulVec]
    exact (congrArg (· *ᵥ η) (N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity mvPolynomialEqSum) h)).trans (zero_mulVec _)
  simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_zero, smul_zero, add_zero]
theorem comapIdentityIdentity_40 (h : D.pm D.y₀ *ᵥ ξ = ξ) : D.e2 ξ *ᵥ comapIdentity D.y₀ = comapIdentity D.y₀ + I • ξ := by
  have : ad D.L ℂ ξ *ᵥ comapIdentity D.y₀ = I • ξ := by rw [L.mulVecDotProductEq, N.AddEqOfEqSubTransposePowTheory.mulVecMulVecSmulMulVecEq_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity mvPolynomialEqSum) h, neg_smul, neg_neg]
  simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, this, mulVec_smul, N.AddEqOfEqSubTransposePowTheory.valueEqZero_5,
    smul_zero, add_zero]
theorem mulEqZero_22 (k : D.pm D.y₀ *ᵥ η = η) : D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ η = 0 := by
  have a := AutomorphicForms.P.boundedDegreePolynomial mvPolynomialEqSum k
  have b := AutomorphicForms.P.boundedDegreePolynomial mvPolynomialEqSum (w := -η) (by rw [mulVec_neg, k])
  rw [Dt.e2, L.matrixMapNegEq, neg_sq, mul_add, mul_add, mul_neg] at b
  rw [Dt.e2, mul_add, mul_add] at a
  linear_combination (norm := module) (2 : ℂ)⁻¹ • a - (2 : ℂ)⁻¹ • b
theorem totalDegreeEqAeval_4 (A B : FlipCondition D.n ℂ) {G : ℝ → FlipCondition D.n ℂ} {G' : FlipCondition D.n ℂ} (h : ∀ i j, HasDerivAt (fun t => G t i j) (G' i j) 0)
    (C : FlipCondition D.n ℂ) : HasDerivAt (F := N.submoduleInProof_4 D.n) (fun t => (A * G t * B + C : FlipCondition D.n ℂ)) (A * G' * B : FlipCondition D.n ℂ) 0 :=
  hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun j => by
    simp only [Matrix.add_apply, Matrix.mul_apply]
    exact (HasDerivAt.fun_sum fun p _ => (HasDerivAt.fun_sum fun q _ => (h q p).const_mul _).mul_const _).add_const _
section
open scoped Matrix.Norms.Operator
theorem hasDerivAtGtExp_5 {n : ℕ} (A : FlipCondition n ℝ) (i j : Fin n) : HasDerivAt (fun t : ℝ => exp (t • A) i j) (A i j) 0 := by
  have := (LinearMap.toContinuousLinearMap (entryLinearMap ℝ ℝ i j)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_exp_smul_const A (0 : ℝ))
  rw [zero_smul, NormedSpace.exp_zero, one_mul] at this
  exact this
end
variable (D) in
abbrev filterInProof_4 (v : MatrixMvPolynomialCondition D.n ℝ) (t : ℝ) : FlipCondition D.n ℝ := exp (ad D.L ℝ (t • v))
theorem filterEqOne_2 (v : MatrixMvPolynomialCondition D.n ℝ) : filterInProof_4 D v 0 = 1 := by rw [filterInProof_4, zero_smul, L.valueEqZero, NormedSpace.exp_zero]
theorem hasDerivAtGtFilter (v : MatrixMvPolynomialCondition D.n ℝ) (i j) : HasDerivAt (fun t => (filterInProof_4 D v t).map ofReal i j) (ad D.L ℂ (comapIdentity v) i j) 0 := by
  simp only [filterInProof_4, L.matrixMapSmulEq, L.comapIdentityEqOfRealHom]
  exact (hasDerivAtGtExp_5 _ i j).ofReal_comp
theorem subringFilter (v : MatrixMvPolynomialCondition D.n ℝ) (t : ℝ) : AutomorphicForms.StarCastGtCondition D (filterInProof_4 D v t) := L.expMembership_2 D _
theorem tendstoGtFilter_10 (v : MatrixMvPolynomialCondition D.n ℝ) (hx : x ∈ D.X) : Tendsto (fun t => filterInProof_4 D v t *ᵥ x) (𝓝 0) (𝓝[D.X] x) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun t => (subringFilter v t).2 x hx⟩
  refine Continuous.tendsto' ?_ _ _ (by rw [filterEqOne_2, one_mulVec])
  simp only [filterInProof_4, L.matrixMapSmulEq]
  exact (L.continuousGtExp _).matrix_mulVec continuous_const
theorem hasDerivAtGtDet_2 {n : ℕ} : ∃ T : (Fin n → Fin n → ℂ) →L[ℂ] ℂ, HasFDerivAt (fun M : Fin n → Fin n → ℂ => det M) T (1 : FlipCondition n ℂ) ∧
    ∀ V : FlipCondition n ℂ, T V = V.trace := by
  have a : DifferentiableAt ℂ (fun M : Fin n → Fin n → ℂ => det M) (1 : FlipCondition n ℂ) :=
    (AnalyticAtAnalyticAtFunSumCondition.det (𝕜 := ℂ) (F := fun M : Fin n → Fin n → ℂ => M) fun i j =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) j).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → ℂ) i)).analyticAt _).differentiableAt
  refine ⟨_, a.hasFDerivAt, fun V => ?_⟩
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℂ, ∀ t : ℂ, det (1 + t • V) = 1 + trace V * t + p.eval t * t ^ 2 :=
    ⟨_, fun t => det_one_add_smul t V⟩
  refine (N.AddEqOfEqSubTransposePowTheory.fderivIdentity_3 (ψ := fun t => trace V + p.eval t * t) (c := 1) a
    ((p.differentiableAt.mul differentiableAt_id).const_add _) fun t => (hp t).trans ?_).trans (by simp)
  rw [smul_eq_mul]
  ring

variable (D) in
def V (Z ξ : MatrixMvPolynomialCondition D.n ℂ) : MatrixMvPolynomialCondition D.n ℂ := D.pm D.y₀ *ᵥ D.e2 (-ξ) *ᵥ Z
variable (D) in
def la (Z ξ : MatrixMvPolynomialCondition D.n ℂ) : ℂ := (D.natDegreeNeEval_2 D.y₀ * ad D.L ℂ Z * (D.e2 ξ * D.natDegreeNeEval_2 D.y₀)).trace
variable (D) in
def T (k : ℕ) (Z : MatrixMvPolynomialCondition D.n ℂ) (φ : MatrixMvPolynomialCondition D.n ℂ → ℂ) (ξ : MatrixMvPolynomialCondition D.n ℂ) : ℂ := fderiv ℂ φ ξ (V D Z ξ) - k * la D Z ξ * φ ξ
variable (D) in
def DDImpl (k : ℕ) (Z : MatrixMvPolynomialCondition D.n ℂ) (f : DerivationMatrixCondition D) : DerivationMatrixCondition D := fun y => inrGt D k (re ∘ Z) f y + I * inrGt D k (im ∘ Z) f y
def InlCondition (φ : MatrixMvPolynomialCondition D.n ℂ → ℂ) (f : DerivationMatrixCondition D) (y : MatrixMvPolynomialCondition D.n ℝ) : Prop :=
  AnalyticAt ℂ φ (D.co D.y₀ y) ∧ ∀ᶠ x in 𝓝[D.X] y, f x = φ (D.co D.y₀ x)
theorem foldrAppendMulVecAddEq_2 (w : List (MatrixMvPolynomialCondition D.n ℂ)) : supportMemIdeal D k (Z :: w) f = DDImpl D k Z (supportMemIdeal D k w f) := rfl
theorem foldrAppendMulVecAddEq (w : List (MatrixMvPolynomialCondition D.n ℂ)) : supportMemIdeal D k (w ++ [Z]) f = supportMemIdeal D k w (DDImpl D k Z f) := List.foldr_append
theorem xLeSubring_3 (a : ℂ) : T D k (a • Z + Z') φ ξ = a * T D k Z φ ξ + T D k Z' φ ξ := by
  simp only [T, V, la, mulVec_add, mulVec_smul, L.addIdentity_2, L.matrixMapSmulEq, mul_add, add_mul, map_add, map_smul, trace_add,
    mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
  ring
theorem fderivIdentity_67 (h : D.pm D.y₀ *ᵥ ξ = ξ) (e : D.pm D.y₀ *ᵥ η = η) : T D k η φ ξ = fderiv ℂ φ ξ η := by
  rw [T, V, la, mulEqZero_22 e, mulVecMulVecExpIdentityEq (by rw [mulVec_neg, h]) e, e, zero_mul, trace_zero, mul_zero, zero_mul, sub_zero]
theorem analyticAtGtFderiv_3 {v : MatrixMvPolynomialCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ} (h : AnalyticAt ℂ φ ξ) (a : AnalyticAt ℂ v ξ) :
    AnalyticAt ℂ (fun ξ => fderiv ℂ φ ξ (v ξ)) ξ :=
  ((ContinuousLinearMap.id ℂ (MatrixMvPolynomialCondition D.n ℂ →L[ℂ] ℂ)).analyticAt_bilinear _).comp₂ h.fderiv a
theorem analyticAtInProof_63 (h : AnalyticAt ℂ φ ξ) : AnalyticAt ℂ (T D k Z φ) ξ :=
  have i : ElimSubmonoidCondition (subalgebraInProof_14 ξ) fun v : MatrixMvPolynomialCondition D.n ℂ => v := subalgebraIffAnalyticAt.2 analyticAt_id
  (analyticAtGtFderiv_3 h (subalgebraIffAnalyticAt.1 ((submonoidInProof_3.const _).valuationStrictBound ((ElimSubmonoidCondition.e2 i.existsCharZeroIsAlgClosed).valuationStrictBound (ElimSubmonoidCondition.const Z))))).sub ((analyticAt_const.mul
    (Finset.analyticAt_fun_sum _ fun j _ => ((submonoidInProof_3.const _).mul ((ElimSubmonoidCondition.e2 i).mul (submonoidInProof_3.const _))) j j)).mul h)
theorem InlCondition.self (h : InlCondition φ f y) (hy : y ∈ D.X) : f y = φ (D.co D.y₀ y) := h.2.self_of_nhdsWithin hy
theorem InlCondition.congr (h : InlCondition φ f y) (e : f =ᶠ[𝓝[D.X] y] g) : InlCondition φ g y :=
  ⟨h.1, (h.2.and e).mono fun _ a => a.2.symm.trans a.1⟩

variable (ch : EqvSymCondition)
include ch
theorem isRelPrimeBind (hx : x ∈ D.X) : D.pm D.y₀ *ᵥ D.co D.y₀ x = D.co D.y₀ x := (((ch D).1 _ mvPolynomialEqSum).2 x hx).1
theorem mulIdentity_133 {G : FlipCondition D.n ℂ} (t : ComapIdentitySubmoduleCondition D G D.y₀ y) (e : G *ᵥ comapIdentity D.y₀ = comapIdentity D.y₀ + I • η) (k : D.pm D.y₀ *ᵥ η = η) :
    D.co D.y₀ y = η := by
  have d := (((ch D).1 _ mvPolynomialEqSum).2 y t.1).2.2.1
  have z : D.pm y * D.natDegreeNeEval_2 y = 0 := (N.AddEqOfEqSubTransposePowTheory.idealSpanEqMul (N.AddEqOfEqSubTransposePowTheory.idealSpanIdentity (N.AddEqOfEqSubTransposePowTheory.expIdentity t.1))).2
  have h : D.pm y *ᵥ D.natDegreeNeEval_2 y *ᵥ _ = D.pm y *ᵥ _ := congrArg (D.pm y *ᵥ ·) t.2
  rw [mulVec_mulVec, z, zero_mulVec, e, mulVec_sub, show D.pm y *ᵥ comapIdentity y = 0 from N.AddEqOfEqSubTransposePowTheory.idealSpanEqZero (N.AddEqOfEqSubTransposePowTheory.valueEqZero_5 _),
    mulVec_add, mulVec_smul, zero_sub] at h
  have a : (D.pm y * D.pm D.y₀ + (1 - D.pm y) * (1 - D.pm D.y₀)) *ᵥ η = I • D.pm y *ᵥ comapIdentity D.y₀ := by
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, k, sub_mulVec 1 (D.pm D.y₀), one_mulVec, k, sub_self, mulVec_zero,
      add_zero, eq_neg_of_add_eq_zero_left (neg_eq_zero.1 h.symm), smul_neg, smul_smul, I_mul_I, neg_smul, neg_neg, one_smul]
  rw [Dt.co, ← mulVec_smul, ← a, mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec]
theorem tendstoInProof_7 (hy : y ∈ D.X) : Tendsto (D.co D.y₀) (𝓝[D.X] y) (𝓝 (D.co D.y₀ y)) := ((ch D).1 _ mvPolynomialEqSum).1 y hy
theorem InlCondition.isOpenMemTarget (h : InlCondition φ f y) (hy : y ∈ D.X) : ∀ᶠ x in 𝓝[D.X] y, x ∈ D.X ∧ InlCondition φ f x :=
  (eventually_mem_nhdsWithin).and
    (((tendstoInProof_7 ch hy).eventually h.1.eventually_analyticAt).and (eventually_eventually_nhdsWithin.2 h.2))
theorem subIdentity_67 (hx : x ∈ D.X) : D.e2 (-D.co D.y₀ x) * E D x = 1 :=
  MonodromyFramework.AlgImpl.mulEqOne_11 D.mem (N.AddEqOfEqSubTransposePowTheory.mulVecMulVecSmulMulVecEq_2 (N.AddEqOfEqSubTransposePowTheory.expIdentity mvPolynomialEqSum) (isRelPrimeBind ch hx))

variable (auImpl : SubfieldCountableCondition)
include auImpl
theorem castGtEqOne (hx : x ∈ D.X) : D.castGt 1 x = 1 := by
  rw [AutomorphicForms.P.castGtEqDet, AutomorphicForms.P.oneIdentity_57 (by rw [one_mul, (chartImpl ch auImpl hx).2.2, AutomorphicForms.P.interIdentity mvPolynomialEqSum]), det_one]
theorem castGtNeZero_2 {G : FlipCondition D.n ℂ} (hx : x ∈ D.X) (a : IsUnitCondition D G) (t : ComapIdentitySubmoduleCondition D G x y) : D.castGt G x ≠ 0 :=
  right_ne_zero_of_mul_eq_one ((castGtIdentity ch auImpl hx a t G⁻¹).symm.trans (by rw [nonsing_inv_mul _ a.1, castGtEqOne ch auImpl hx]))
theorem hasDerivAtGtCastGt_2 (v : MatrixMvPolynomialCondition D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.castGt ((filterInProof_4 D v t).map ofReal) x) (la D (comapIdentity v) (D.co D.y₀ x)) 0 := by
  obtain ⟨A, a, b⟩ := hasDerivAtGtDet_2 (n := D.n)
  have := (a.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (totalDegreeEqAeval_4 (D.natDegreeNeEval_2 D.y₀) (E D x * D.natDegreeNeEval_2 D.y₀) (hasDerivAtGtFilter v) (1 - D.natDegreeNeEval_2 D.y₀)) (by
    rw [filterEqOne_2, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, ← mul_assoc, (chartImpl ch auImpl hx).2.2, AutomorphicForms.P.interIdentity mvPolynomialEqSum,
      add_sub_cancel])
  simp only [Dt.castGt, mul_assoc _ (D.e2 _)]
  exact this.congr_deriv (b _)

variable (rangeLeStar : N.NumberFieldSubmoduleCondition)
include rangeLeStar
theorem hasDerivAtGtFilter_2 (v : MatrixMvPolynomialCondition D.n ℝ) (hx : x ∈ D.X) :
    HasDerivAt (fun t => D.co D.y₀ (filterInProof_4 D v t *ᵥ x)) (V D (comapIdentity v) (D.co D.y₀ x)) 0 := by
  obtain ⟨Φ, a, b, h⟩ := rangeLeStar D _ mvPolynomialEqSum _ mvPolynomialEqSum
  have i := subIdentity_67 ch hx
  have i' := mul_eq_one_comm.1 i
  obtain ⟨c1, c2, -⟩ := chartImpl ch auImpl hx
  have c3Impl := mulEqLie c1 i'
  have d := totalDegreeEqAeval_4 (D.e2 (-D.co D.y₀ x)) (E D x) (hasDerivAtGtFilter v) 0
  have e : (1 : FlipCondition D.n ℂ) = D.e2 (-D.co D.y₀ x) * (filterInProof_4 D v 0).map ofReal * E D x + 0 := by
    rw [filterEqOne_2, Matrix.map_one _ ofReal_zero ofReal_one, mul_one, i, add_zero]
  have t : Tendsto (fun t => D.e2 (-D.co D.y₀ x) * (filterInProof_4 D v t).map ofReal * E D x + 0) (𝓝 0) (𝓝 (1 : FlipCondition D.n ℂ)) :=
    e ▸ d.continuousAt.tendsto
  have m := fun x hx G y a t => (((auImpl D).2.2 x hx).2.2.2 G y a t).2.1
  refine ((((a.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 d e).const_add
    (D.co D.y₀ x)).congr_deriv ?_).congr_of_eventuallyEq ((t.eventually (h _ univ_mem)).mono fun s hs => ?_)
  · rw [c3Impl.2, mul_assoc, i, mul_one]
    exact b _ rfl
  · have r := subringFilter v s
    have a1 : IsUnitCondition D (D.e2 (-D.co D.y₀ x) * (filterInProof_4 D v s).map ofReal * E D x + 0) := by
      rw [add_zero]; exact mulAssocMulNonsingInvCancelLeft (mulAssocMulNonsingInvCancelLeft c3Impl (ofRealInProof_4 r.1)) c1
    obtain ⟨y, -, y1Impl, y2⟩ := hs a1
    obtain ⟨b1Impl, b2Impl, -⟩ := chartImpl ch auImpl y1Impl.1
    refine (mulIdentity_133 ch ((m _ mvPolynomialEqSum _ _ b1Impl b2Impl _ _ c1).1 ((m _ mvPolynomialEqSum _ _ a1 y1Impl _ _ c1).2 ?_)) ?_ ?_).trans (congrArg (_ + ·) y2)
    · rw [add_zero, ← mul_assoc, ← mul_assoc, i', one_mul]
      exact (m _ mvPolynomialEqSum _ _ c1 c2 _ _ (ofRealInProof_4 r.1)).1 (ofRealInProof_5 (r.2 x hx))
    · rw [← mulVec_mulVec, comapIdentityIdentity_40 (isRelPrimeBind ch y1Impl.1), mulVec_add, mulVec_smul, comapIdentityIdentity_40 (isRelPrimeBind ch hx), mulVecMulVecExpIdentityEq (isRelPrimeBind ch hx) (isRelPrimeBind ch y1Impl.1),
        smul_add, add_assoc]
    · rw [mulVec_add, isRelPrimeBind ch hx, isRelPrimeBind ch y1Impl.1]
theorem inrGtEqComapIdentity (v : MatrixMvPolynomialCondition D.n ℝ) (hx : x ∈ D.X) (h : InlCondition φ f x) : inrGt D k v f x = T D k (comapIdentity v) φ (D.co D.y₀ x) := by
  have e : D.co D.y₀ x = D.co D.y₀ (filterInProof_4 D v 0 *ᵥ x) := by rw [filterEqOne_2, one_mulVec]
  have j : D.castGt ((filterInProof_4 D v 0).map ofReal) x = 1 := by rw [filterEqOne_2, Matrix.map_one _ ofReal_zero ofReal_one, castGtEqOne ch auImpl hx]
  refine (((((h.1.differentiableAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq 0 (hasDerivAtGtFilter_2 ch auImpl rangeLeStar v hx) e).fun_div
    ((hasDerivAtGtCastGt_2 ch auImpl v hx).fun_pow k) (by rw [j, one_pow]; exact one_ne_zero)).congr_deriv ?_).congr_of_eventuallyEq
      (((tendstoGtFilter_10 v hx).eventually h.2).mono fun t ht => congrArg (· / _) ht)).deriv
  simp only [j, one_pow, Function.comp, ← e, T, div_one, mul_one, ContinuousLinearMap.coe_restrictScalars']
  ring
theorem addCommAlgEq (hx : x ∈ D.X) (h : InlCondition φ f x) : DDImpl D k Z f x = T D k Z φ (D.co D.y₀ x) := by
  rw [DDImpl, inrGtEqComapIdentity ch auImpl rangeLeStar _ hx h, inrGtEqComapIdentity ch auImpl rangeLeStar _ hx h, add_comm, ← xLeSubring_3]
  exact congrArg (T D k · φ _) ((add_comm _ _).trans (MonodromyFramework.AlgImpl.xEqComapIdentity Z).symm)
theorem InlCondition.ddImpl (h : InlCondition φ f y) (hy : y ∈ D.X) : InlCondition (T D k Z φ) (DDImpl D k Z f) y :=
  ⟨analyticAtInProof_63 h.1, (h.isOpenMemTarget ch hy).mono fun _ a => addCommAlgEq ch auImpl rangeLeStar a.1 a.2⟩
theorem arithmeticActionEqEvalIff {G : FlipCondition D.n ℝ} (r : AutomorphicForms.StarCastGtCondition D G) (hy : y ∈ D.X) : ∃ Ψ : MatrixMvPolynomialCondition D.n ℂ → MatrixMvPolynomialCondition D.n ℂ, AnalyticAt ℂ Ψ (D.co D.y₀ y) ∧
    ∀ᶠ x in 𝓝[D.X] y, D.co D.y₀ (G *ᵥ x) = Ψ (D.co D.y₀ x) := by
  obtain ⟨Φ, a, -, h⟩ := rangeLeStar D _ mvPolynomialEqSum _ (r.2 y hy)
  have m := fun G y a t => ((auImpl D).2.2 _ mvPolynomialEqSum).2.2.2 G y a t
  have c := fun x (hx : x ∈ D.X) => mulAssocMulNonsingInvCancelLeft (ofRealInProof_4 r.1) (chartImpl ch auImpl hx).1
  have t := fun x (hx : x ∈ D.X) =>
    ((m _ _ (chartImpl ch auImpl hx).1 (chartImpl ch auImpl hx).2.1).2.1 _ _ (ofRealInProof_4 r.1)).1 (ofRealInProof_5 (r.2 x hx))
  have u := mul_nonsing_inv _ (c y hy).1
  have a1 : AnalyticAt ℂ (F := N.submoduleInProof_4 D.n) (fun q => (G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹ : FlipCondition D.n ℂ))
    (D.co D.y₀ y) := (((submonoidInProof_3.const _).mul (ElimSubmonoidCondition.e2 (subalgebraIffAnalyticAt.2 analyticAt_id))).mul (submonoidInProof_3.const _)).analyticAtGtPolynomial
  have t1 : Tendsto (fun q => G.map ofReal * D.e2 q * (G.map ofReal * E D y)⁻¹) (𝓝 (D.co D.y₀ y)) (𝓝 1) :=
    u ▸ a1.continuousAt.tendsto
  refine ⟨_, a.comp_of_eq a1 u, ?_⟩
  filter_upwards [(t1.comp (tendstoInProof_7 ch hy)).eventually (h _ univ_mem), self_mem_nhdsWithin] with x q hx
  have a2 := mulAssocMulNonsingInvCancelLeft (c x hx) (mulEqLie (c y hy) u)
  obtain ⟨y', -, b2Impl, b3Impl⟩ := q a2
  have b4Impl := ((m _ _ (c y hy) (t y hy)).2.1 _ _ a2).1 b2Impl
  rw [nonsing_inv_mul_cancel_right _ _ (c y hy).1] at b4Impl
  exact (m _ _ (c x hx) (t x hx)).1 _ b4Impl ▸ b3Impl

end PureShimura.GaloisActionOnPoints.UnivMemAnalyticAtTheory
