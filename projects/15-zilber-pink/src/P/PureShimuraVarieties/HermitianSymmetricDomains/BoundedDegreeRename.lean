import P.PureShimuraVarieties.HermitianSymmetricDomains.EigenspaceFlat
import P.SiegelThetaBounds.WronskianDivisibility.ProdApplyPderiv
import P.PureShimuraVarieties.DerivativeEstimates.BijMulVecMulVec
import P.PureShimuraVarieties.DerivativeEstimates.MapDomainEqDegree
import P.PureShimuraVarieties.ShimuraDatumOperations.MulIdentityAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeWronskians.P
open Matrix Complex Filter Topology SymplecticEmbeddingZilberPink.B PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P PureShimura.AdelicGaloisAction.Ab PureShimura.H
open PureShimura.AdelicGaloisAction (pderivDivisibility SL)
open PureShimura.AdelicGaloisAction.EvalZeroDenseComplSingletonTheory (jt)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.MonodromyFramework.ExistsGtDetOneAddMulCommTheory (detEqFromCols lamNeZero_2 detEqMatrix_3 mapSmulMapSubEq mulIdentityOneMulVecEq mulIdentity_136 mulVecMulVecMemEq)
variable {D : Dt} (c : MatrixIsOpenConvexIsConnectedData D) (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) {x y : MatrixMvPolynomialCondition D.n ℝ} {g : FlipCondition D.n ℝ} {α β : FlipCondition D.n ℚ} {k : ℕ}
  {f f' : MatrixMvPolynomialCondition D.n ℝ → ℂ} {F F' : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ}

theorem nilConsEq_2 (e : ∀ x ∈ D.X, f x = f' x) (hy : y ∈ D.X) : jt c f y = jt c f' y := by
  have : (fun v => f (c.pt v)) =ᶠ[𝓝 (c.cd y)] fun v => f' (c.pt v) :=
    (c.op.1.eventually_mem (c.bij.2 y hy).1).mono fun v h => e _ (c.bij.1 v h).1
  rw [jt, jt, e y hy, this.fderiv_eq]
theorem elimEqCard (F : Fin (c.N + 1) → MatrixMvPolynomialCondition D.n ℝ → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : pderivDivisibility c F y = (of fun i => jt c (F i) y).det := rfl
theorem pderivDivisibilityIdentity (e : ∀ i, ∀ x ∈ D.X, F i x = F' i x) (hy : y ∈ D.X) : pderivDivisibility c F y = pderivDivisibility c F' y :=
  congrArg det (congrArg of (funext fun i => nilConsEq_2 c (e i) hy))
theorem aevalMemSubmodule (h : D.subsemiringDep D α) : StarCastGtCondition D (matrixInProof_4 α) :=
  ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijectiveSubsetMatrix h).1.1), L.matrixIdentity_14 h.2.2⟩, h.2.2.2⟩
theorem matrixIdentity_303 (α : FlipCondition D.n ℚ) : (matrixInProof_4 α).map ofReal = idealEqFinrank α := Matrix.ext fun _ _ => ofReal_ratCast _
theorem shiftBoundSubtype (h : D.subsemiringDep D α) (hx : x ∈ D.X) : valuationStrictBound D α x ∈ D.X := h.2.2.2 x hx
theorem mulIdentity_18 (α β : FlipCondition D.n ℚ) (x : MatrixMvPolynomialCondition D.n ℝ) : valuationStrictBound D (α * β) x = valuationStrictBound D α (valuationStrictBound D β x) :=
  (congrArg (· *ᵥ x) (Matrix.map_mul (f := Rat.castHom ℝ))).trans (mulVec_mulVec _ _ _).symm
theorem castEqMatrix (α β : FlipCondition D.n ℚ) : idealEqFinrank (α * β) = idealEqFinrank α * idealEqFinrank β := Matrix.map_mul (f := Rat.castHom ℂ)
theorem subringIdentity_13 (γ : memPts D.n) : sNeMass (algebraMapIffMul γ) k f = AutomorphicForms.idealInProof D γ k f := funext fun x =>
  congrArg₂ (fun a b => f a / D.castGt b x ^ k) (congrFun (TorCondition.matrixEqArithmeticAction γ) x) (Matrix.ext fun _ _ => Rat.cast_intCast _)
theorem subringGt {M : ℕ} {κ : Type} {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} (w : mvPolynomialInProof_2.submoduleInProof_3 D M θ k) (i : κ) : D.subringInProof_4 M k fun x => θ x i :=
  mul_one k ▸ (w.2 1 _).2 ⟨.X i, MvPolynomial.isHomogeneous_X ℂ i, fun _ _ => (MvPolynomial.eval_X _).symm⟩
theorem subringGtPow_2 {M : ℕ} (h : D.subringInProof_4 M k f) (n : ℕ) : D.subringInProof_4 M (n * k) fun x => f x ^ n :=
  ⟨(subalgebraInProof_6 D).pow_mem h.1 n, fun γ i y hy => by simp only [h.2 γ i y hy]; ring⟩
theorem valuationEqOne_6 {ι β : Type} [DecidableEq ι] (P : β → Prop) {F : ι → β} {f : β} (h : ∀ i, P (F i)) (h' : P f) (j i : ι) :
    P (Function.update F j f i) := (Function.forall_update_iff _ fun _ f => P f).2 ⟨h', fun _ _ => h _⟩ i
theorem mulEqAdd {k j : ℕ} (h : 0 < k) : k * j = j + (k - 1) * j := by
  rw [← one_add_mul, Nat.add_sub_cancel' (show 1 ≤ k from h)]
theorem subringPderivDivisibility (wo : MonodromyFramework.SubringMatrixCondition) {M : ℕ} (h : ∀ i, D.subringInProof_4 M k (F i)) : D.subringInProof_4 M ((c.N + 1) * k + 1) (pderivDivisibility c F) := wo D c M k F h

section
include cn
theorem castGtDistinct (a : StarCastGtCondition D g) (hy : y ∈ D.X) : D.castGt (g.map ofReal) y ≠ 0 ∧
    ∀ g', D.castGt (g' * g.map ofReal) y = D.castGt g' (g *ᵥ y) * D.castGt (g.map ofReal) y :=
  ((cn D).1 _ (ofRealInProof_3 a.1) y hy _ (((cn D).2.1 _ a).2 y hy)).imp_right And.left
theorem matrixSubmodule_3 (h : D.subsemiringDep D α) (hy : y ∈ D.X) : D.castGt (idealEqFinrank α) y ≠ 0 := matrixIdentity_303 α ▸ (castGtDistinct cn (aevalMemSubmodule h) hy).1
theorem powIdentity_96 (h : D.subsemiringDep D β) (hx : x ∈ D.X) : sNeMass (α * β) k f x = sNeMass β k (sNeMass α k f) x := by
  have := (castGtDistinct cn (aevalMemSubmodule h) hx).2 (idealEqFinrank α)
  rw [matrixIdentity_303] at this
  rw [sNeMass, sNeMass, sNeMass, mulIdentity_18, castEqMatrix, this, mul_pow, div_div]; rfl
theorem subringIdentity_5 {M : ℕ} {γ : memPts D.n} (h : D.subringInProof_4 M k f) (i : γ ∈ D.subMembership M) (hx : x ∈ D.X) : AutomorphicForms.idealInProof D γ k f x = f x := by
  rw [AutomorphicForms.idealInProof, h.2 γ i x hx]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ (valuationSubringValuation cn (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i) hx).1)
end

include hc ce
theorem arithmeticEqMvPolynomial (a : StarCastGtCondition D g) (hy : y ∈ D.X) {A : FlipCondition c.N ℂ} (e : D.pm (g *ᵥ y) * c.B * A = g.map ofReal * (D.pm y * c.B)) :
    D.castGt (g.map ofReal) y * A.det = 1 := by
  obtain ⟨v, h, rfl⟩ : ∃ v ∈ c.Ω, c.pt v = y := ⟨_, (c.bij.2 y hy).1, (c.bij.2 y hy).2.1⟩
  have u := ofRealInProof_3 a.1
  have ga := ofRealIdentity_22 a.1 (c.pt v)
  generalize g.map ofReal = g' at *
  have e3Impl : ∀ η w, D.ofRealIdentity_2 D.y₀ *ᵥ η = I • η →
      lamNeZero_2 D (g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η) (c.B *ᵥ A *ᵥ w) = lamNeZero_2 D η (c.B *ᵥ w) := fun η w e0 => by
    have f := MonodromyFramework.ExistsGtDetOneAddMulCommTheory.fieldIdentity c hc ce h e0
    have f' : D.ofRealIdentity_2 (g *ᵥ c.pt v) *ᵥ g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η = I • g' *ᵥ D.e2 (c.B *ᵥ v) *ᵥ η := by
      rw [mulVec_mulVec, ← ga, ← mulVec_mulVec, f, mulVec_smul]
    have z : ad D.L ℂ (c.B *ᵥ v) *ᵥ c.B *ᵥ w = 0 := MonodromyFramework.AlgImpl.finsuppStrictBound (E := (D.ofRealIdentity_2 D.y₀).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) MonodromyFramework.AlgImpl.memOfValuationLeOne_2
      (MonodromyFramework.AlgImpl.expIdentity D.mem) (MonodromyFramework.AlgImpl.shift (mulVecMulVecMemEq c v)) (mulVecMulVecMemEq c w)
    have z' : ∀ x, lamNeZero_2 D (ad D.L ℂ (c.B *ᵥ v) *ᵥ x) (c.B *ᵥ w) = 0 := fun x => by
      rw [← neg_eq_zero, ← mulIdentityOneMulVecEq, z, map_zero]
    have h1 : D.pm (g *ᵥ c.pt v) *ᵥ c.B *ᵥ A *ᵥ w = g' *ᵥ D.pm (c.pt v) *ᵥ c.B *ᵥ w := by
      rw [mulVec_mulVec, mulVec_mulVec, e]; simp only [← mulVec_mulVec]
    have h2 : ∀ s t, lamNeZero_2 D (g' *ᵥ s) (g' *ᵥ t) = lamNeZero_2 D s t := fun s t => by
      rw [mulIdentity_136, L.MvPolynomialIsHomogeneousCondition.isKillingDistinct u.2 (mul_nonsing_inv _ u.1)]; exact (toBilin'_apply' _ _ _).symm
    rw [← MonodromyFramework.AlgImpl.vIdentity_6 f', ← mapSmulMapSubEq, h1, h2, mapSmulMapSubEq, MonodromyFramework.AlgImpl.vIdentity_6 f]
    simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, z', smul_zero, add_zero]
  obtain ⟨G, g2, g1⟩ := finrankIdentity c hc ce mvPolynomialEqSum
  rw [c.op.2.2.2.2] at g1 g2
  have d : (1 + c.B * ((A - 1) * G)).det = A.det := by
    rw [det_one_add_mul_comm, Matrix.mul_assoc, g2, mul_one, add_sub_cancel]
  have k : (D.natDegreeNeEval_2 D.y₀ * g' * D.e2 (c.B *ᵥ v) * D.natDegreeNeEval_2 D.y₀ + (1 - D.natDegreeNeEval_2 D.y₀))ᵀ * isKillingDistinct D.L ℂ *
      (1 + c.B * ((A - 1) * G)) = isKillingDistinct D.L ℂ := mvPolynomialIdentity_4 fun u x => by
    have b : ∀ s w, lamNeZero_2 D (D.natDegreeNeEval_2 D.y₀ *ᵥ s) (c.B *ᵥ w) = lamNeZero_2 D s (c.B *ᵥ w) := fun s w => by
      rw [← mapSmulMapSubEq, MonodromyFramework.AlgImpl.xIdentity_16 (mulVecMulVecMemEq c w)]
    have a := e3Impl _ (G *ᵥ x) (MonodromyFramework.AlgImpl.addIdentityMulVecNegEq D.mem u)
    rw [mulVec_mulVec x c.B, g1] at a
    rw [← mulIdentity_136, ← toBilin'_apply', Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, g1]
    change _ = lamNeZero_2 D u x
    simp only [add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, b, a, mapSmulMapSubEq, MonodromyFramework.AlgImpl.vIdentity_6 (MonodromyFramework.AlgImpl.addIdentityMulVecNegEq D.mem _)]
    ring
  have := congrArg det k
  rw [det_mul, det_mul, det_transpose, d, mul_right_comm] at this
  rw [Dt.castGt, MonodromyFramework.AnalyticOnNhdCongrExistsGtTheory.submatrixEqMatrix c h]
  exact mul_right_cancel₀ (detNeZero D.mem) (this.trans (one_mul _).symm)

theorem mulIdentity_760 (a : StarCastGtCondition D g) (hy : y ∈ D.X) : ∃ T : FlipCondition c.N ℂ, D.castGt (g.map ofReal) y * T.det = 1 ∧
    D.pm (g *ᵥ y) * c.B * T = g.map ofReal * (D.pm y * c.B) ∧ ∀ h, D.OpensDifferentiableAtToMulData h → ∃ r, ∀ f, D.OpensDifferentiableAtToMulData f →
      jt c (fun x => h x * f (g *ᵥ x)) y = jt c f (g *ᵥ y) ᵥ* detEqFromCols (h y) r (h y • T) := by
  obtain ⟨G, g1, g2⟩ := finrankIdentity c hc ce (a.2 y hy)
  obtain ⟨m1, prodEqMul, -⟩ := c.bij.2 y hy
  have natDegreeLeIffCoeffEqZeroCoeffEq := aevalEqPolynomial c hc ce a m1 (G := G) (by rw [prodEqMul]; exact g1)
  rw [prodEqMul] at natDegreeLeIffCoeffEqZeroCoeffEq
  have e : D.pm (g *ᵥ y) * c.B * (G * (g.map ofReal * (D.pm y * c.B))) = g.map ofReal * (D.pm y * c.B) := by
    rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← ofRealIdentity_15 a.1]
    exact ext_iff_mulVec.2 fun w => by simp only [← mulVec_mulVec, algOfRealEq hy]
  generalize G * (g.map ofReal * (D.pm y * c.B)) = T at natDegreeLeIffCoeffEqZeroCoeffEq e
  have d := fun f (a : D.OpensDifferentiableAtToMulData f) y hy => (((pullIff c).1 a).differentiableAt (c.op.1.mem_nhds (c.bij.2 y hy).1)).hasFDerivAt
  refine ⟨T, arithmeticEqMvPolynomial c hc ce a hy e, e, fun h o => ⟨fun q => fderiv ℂ (fun v => h (c.pt v)) (c.cd y) (Pi.single q 1), fun f o' => ?_⟩⟩
  refine Eq.trans ?_ (congrFun (MonodromyFramework.ExistsGtDetOneAddMulCommTheory.pderivDivisibilityEqCons (fun _ => f (g *ᵥ y))
    (fun _ => fderiv ℂ (fun v => f (c.pt v)) (c.cd (g *ᵥ y))) _ _ _) 0).symm
  have b := (d h o y hy).mul (HasFDerivAt.comp (g := fun v => f (c.pt v)) (c.cd y)
    (by rw [prodEqMul]; exact d f o' _ (a.2 y hy)) natDegreeLeIffCoeffEqZeroCoeffEq)
  rw [jt, (b.congr_of_eventuallyEq (f₁ := fun v => h (c.pt v) * f (g *ᵥ c.pt v)) ((c.op.1.eventually_mem m1).mono fun v hvImpl => by
    simp only [Pi.mul_apply, Function.comp, (c.bij.2 _ (a.2 _ (c.bij.1 v hvImpl).1)).2.1])).fderiv, mul_comm]
  refine congrArg (Fin.cons _) (funext fun q => ?_)
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    Function.comp, prodEqMul, (c.bij.2 _ (a.2 y hy)).2.1, smul_mulVec, map_smul]
  exact add_comm _ _

theorem pderivDivisibilityIdentity_5 (a : StarCastGtCondition D g) (hy : y ∈ D.X) (o : D.OpensDifferentiableAtToMulData f) (o' : ∀ i, D.OpensDifferentiableAtToMulData (F i)) :
    pderivDivisibility c (fun i x => f x * F i (g *ᵥ x)) y * D.castGt (g.map ofReal) y = f y ^ (c.N + 1) * pderivDivisibility c F (g *ᵥ y) := by
  obtain ⟨T, j, -, h⟩ := mulIdentity_760 c hc ce a hy
  obtain ⟨r, h⟩ := h f o
  rw [elimEqCard, elimEqCard, show (of fun i => jt c (fun x => f x * F i (g *ᵥ x)) y) =
    (of fun i => jt c (F i) (g *ᵥ y)) * detEqFromCols (f y) r (f y • T) from funext fun i => h _ (o' i), det_mul, detEqMatrix_3, det_smul,
    Fintype.card_fin]
  linear_combination f y ^ (c.N + 1) * (of fun i => jt c (F i) (g *ᵥ y)).det * j

include cn
theorem matrixEqCard_2 (hy : y ∈ D.X) (o : D.OpensDifferentiableAtToMulData f) (o' : ∀ i, D.OpensDifferentiableAtToMulData (F i)) :
    pderivDivisibility c (fun i x => f x * F i x) y = f y ^ (c.N + 1) * pderivDivisibility c F y := by
  have := pderivDivisibilityIdentity_5 c hc ce (g := 1) ⟨⟨by simp, by simp⟩, by simp⟩ hy o o'
  rw [Matrix.map_one _ ofReal_zero ofReal_one, castGtEqOne cn hy, mul_one] at this
  simpa only [one_mulVec] using this
omit hc ce in
theorem castGtGt_2 (h : D.subsemiringDep D α) (k : ℕ) : D.OpensDifferentiableAtToMulData fun x => 1 / D.castGt (idealEqFinrank α) x ^ k :=
  powGt (f := fun _ => 1) ((subalgebraInProof_6 D).one_mem).1 (castGtMembership cn _).1 (fun _ => matrixSubmodule_3 cn h) k
theorem pderivDivisibilityIdentity_2 (h : D.subsemiringDep D α) (hy : y ∈ D.X) (o : ∀ i, D.OpensDifferentiableAtToMulData (F i)) :
    pderivDivisibility c (fun i => sNeMass α k (F i)) y = sNeMass α ((c.N + 1) * k + 1) (pderivDivisibility c F) y := by
  have := pderivDivisibilityIdentity_5 c hc ce (aevalMemSubmodule h) hy (castGtGt_2 cn h k) o
  have j := matrixSubmodule_3 cn h hy
  rw [matrixIdentity_303] at this
  rw [pderivDivisibilityIdentity c (F := fun i => sNeMass α k (F i)) (F' := fun i x => 1 / D.castGt (idealEqFinrank α) x ^ k * F i (matrixInProof_4 α *ᵥ x))
    (fun i x _ => (one_div_mul_eq_div _ _).symm) hy,
    eq_div_of_mul_eq j this, sNeMass, pow_succ _ (_ * k), pow_mul', _root_.one_div_pow, one_div_mul_eq_div, div_div]
  rfl

omit hc ce cn in
theorem subringPos (lv : PureShimura.F.CanonicalHeightsImpl) (wo : MonodromyFramework.SubringMatrixCondition) (sl : SL) {C : D.BaseBaseIsAlgebraicYData} (w : mvPolynomialInProof_2.submoduleInProof_3 D 3 (C.θ 3) k) (h : D.subsemiringDep D α) : ∃ M, 0 < M ∧ 3 ∣ M ∧
    (∀ i, D.subringInProof_4 M k (sNeMass α k (polynomialMvPolynomial C i))) ∧ ∀ a, D.subringInProof_4 M (k * ((c.N + 1) * k + 1)) (bbImpl C c k α a) := by
  obtain ⟨M, p, s⟩ := (sl D α h).1 3 three_pos
  have a1 : ∀ i, D.subringInProof_4 (3 * M) k (polynomialMvPolynomial C i) := fun i => subringInProof_77 lv (dvd_mul_right _ _) (subringGt w i)
  have a2 : ∀ i, D.subringInProof_4 (3 * M) k (sNeMass α k (polynomialMvPolynomial C i)) := fun i => subringInProof_77 lv (dvd_mul_left _ _) (s k (polynomialMvPolynomial C i) (subringGt w i))
  refine ⟨3 * M, by positivity, dvd_mul_right _ _, a2, fun a => ?_⟩
  have a3 : ∀ i, D.subringInProof_4 (3 * M) k ((polynomialMvPolynomial C ∘ a.1) i) := fun i => a1 (a.1 i)
  have := subringGtMul (subringPderivDivisibility c wo (valuationEqOne_6 _ a3 (a2 a.2.2) a.2.1)) (subringGtPow_2 (subringPderivDivisibility c wo a3) (k - 1))
  rw [mulEqAdd w.1]
  unfold bbImpl
  exact this

omit c in
theorem boundedDegreeRename_2 (lv : PureShimura.F.CanonicalHeightsImpl) (wo : MonodromyFramework.SubringMatrixCondition) (sl : SL) : MeasurableCondition_2 := fun D C c k w α h a => by
  obtain ⟨M, -, -, a1, a2⟩ := subringPos c lv wo sl w h
  refine ⟨(a2 a).1, fun γ i x hx => ⟨?_, ?_⟩⟩
  · refine congrArg (· * _) (pderivDivisibilityIdentity c (fun j y hy => ?_) hx)
    rcases eq_or_ne j a.2.1 with rfl | n
    · rw [Function.update_self, Function.update_self, powIdentity_96 cn h hy, subringIdentity_13, sNeMass, sNeMass, 
        subringIdentity_5 cn (f := polynomialMvPolynomial C a.2.2) (subringGt w _) i (shiftBoundSubtype h hy)]
    · rw [Function.update_of_ne n, Function.update_of_ne n]
  have g := (lv D 3).2 γ (MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg i)
  have t : ∀ i, ∀ y ∈ D.X, polynomialMvPolynomial C i y = sNeMass (algebraMapIffMul γ) k (polynomialMvPolynomial C i) y := fun j y hy => by
    rw [subringIdentity_13]; exact (subringIdentity_5 cn (subringGt w j) i hy).symm
  have e1 := pderivDivisibilityIdentity_2 c hc ce cn (k := k) (F := polynomialMvPolynomial C ∘ a.1) g hx fun _ => (subringGt w _).1.1
  have e2 := pderivDivisibilityIdentity_2 c hc ce cn (k := k) (F := Function.update (polynomialMvPolynomial C ∘ a.1) a.2.1 (sNeMass α k (polynomialMvPolynomial C a.2.2))) g hx
    ((Function.forall_update_iff _ fun _ f => D.OpensDifferentiableAtToMulData f).2 ⟨(a1 _).1.1, fun _ _ => (subringGt w _).1.1⟩)
  rw [bbImpl, (pderivDivisibilityIdentity c (F := polynomialMvPolynomial C ∘ a.1) (fun j => t (a.1 j)) hx).trans e1, (pderivDivisibilityIdentity c (F := Function.update (polynomialMvPolynomial C ∘ a.1) a.2.1
    (sNeMass (α * algebraMapIffMul γ) k (polynomialMvPolynomial C a.2.2))) (fun j y hy => ?_) hx).trans e2, subringIdentity_13, subringIdentity_13, AutomorphicForms.idealInProof, AutomorphicForms.idealInProof,
    AutomorphicForms.idealInProof, bbImpl, div_pow, div_mul_div_comm, ← pow_mul, ← pow_add, ← mul_one_add, Nat.add_sub_cancel' (show 1 ≤ k from w.1), mul_comm k]
  rcases eq_or_ne j a.2.1 with rfl | n
  · rw [Function.update_self, Function.update_self, powIdentity_96 cn g hy]
  · rw [Function.update_of_ne n, Function.update_of_ne n]; exact t _ y hy

end PureShimura.HeckeWronskians.P
