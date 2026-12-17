import P.IntegralShimuraModels.AutomorphicGradedModel.BijC
import P.PureShimuraVarieties.HermitianSymmetricDomains.EvaluatedMatrixDeterminant
import P.IntegralShimuraModels.AutomorphicGradedModel.SpecIdentity
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.AutomorphicModel.G
open Matrix Complex Filter Topology PureShimura.AutomorphicForms PureShimura.AutomorphicForms.P
open scoped Classical
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank isAlgebraicIff)
variable {D D' : Dt} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {β : Matrix (Fin D.n) (Fin D'.n) ℚ} {y : MatrixMvPolynomialCondition D.n ℝ} {M N : ℕ}

structure filterInProof_5 : Prop where
  (hc : Lie.PtsBijOnCondition) (ce : Lie.TailGtPolynomialCondition) (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (minpolyIdentity : MonodromyFramework.CharZeroCardCondition) (addBound_3 : F.LieSubmoduleCondition) (mulVecLinArithmeticAction : F.SymplecticGroupSubDepCondition) (lieClosure : F.LieClosureCondition) (mkHu : F.CardMvPolynomialCondition)
  (adjoinIffSubmodule : ∀ (D : Dt), ∀ γ ∈ D.subMembership 3, ∀ y ∈ D.X, arithmeticAction γ y = y → γ = 1) (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (wo : MonodromyFramework.SubringMatrixCondition) (wz : AdelicGaloisAction.MinpolyIdentityPderivDivisibility) (disjointCen : AdelicGaloisAction.SubringPderivDivisibilityCondition)
  (sl : SubalgebraCastGtCondition) (du : F.SubringLinearIndependentCondition) (ixImpl : mvPolynomialInProof_2.OneCardCondition) (psImpl : mvPolynomialInProof_2.SubMembershipClosedCondition) (pc : AdelicGaloisAction.submoduleInProof_14) (hk : AdelicGaloisAction.YPairCondition)
def submonoidInProof_6 (D D' : Dt) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (β : Matrix (Fin D.n) (Fin D'.n) ℚ) : Prop :=
  D.Hom D' α ∧ D'.Hom D β ∧ β * α = 1 ∧ α * β = 1
theorem submonoidInProof_6.symm (h : submonoidInProof_6 D D' α β) : submonoidInProof_6 D' D β α := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem submonoidInProof_6.topEqAlg (h : submonoidInProof_6 D D' α β) : D.subsemiringDep D' α := by
  have e := rank_mul_le_right β α
  have e' := rank_mul_le_left α β
  rw [h.2.2.1, rank_one, Fintype.card_fin] at e
  rw [h.2.2.2, rank_one, Fintype.card_fin] at e'
  exact ⟨α.rank_le_width.antisymm e, (e.trans α.rank_le_height).antisymm (e'.trans α.rank_le_width), h.1⟩
theorem submonoidInProof_6.existsDetNatAbs (h : submonoidInProof_6 D D' α β) : ∃ d, DenEqvCondition D D' d α :=
  let ⟨d, A, B, p, e, e'⟩ := AdelicGaloisAction.existsElimInl_2 α βᵀ
  ⟨d, p, h.1, β, h.2.1, h.2.2.1, h.2.2.2, fun i j => ⟨by rw [show d * α i j = A i j from (congrFun₂ e i j).symm, Rat.den_intCast],
    by rw [show d * β j i = B i j from (congrFun₂ e' i j).symm, Rat.den_intCast]⟩⟩
theorem submonoidInProof_6.bkImpl (h : submonoidInProof_6 D D' α β) (y) : algebraicIndependentEqZero β (algebraicIndependentEqZero α y) = y := by rw [← mulIdentity_6, h.2.2.1, adjoinIff]
theorem mulEqAntidiagonal {E : Dt} {β : Matrix (Fin E.n) (Fin D'.n) ℚ} (h : D.Hom D' α) (h' : D'.Hom E β) : D.Hom E (β * α) :=
  ⟨AdelicGaloisAction.ShimuraDatumOperations.mulLeAdd_4 h.1 h'.1, fun y m => (mulIdentity_6 (y := y) β).symm.subst (motive := (· ∈ E.X)) (h'.2 _ (h.2 y m))⟩
theorem addBoundLieClosure_4 (Y : filterInProof_5) (h : D.subsemiringDep D' α) (c : D.FiniteDimensionalStarCondition y) : D'.FiniteDimensionalStarCondition (algebraicIndependentEqZero α y) := by
  obtain ⟨-, -, a, b, -⟩ := Y.mulVecLinArithmeticAction D D' α _ y h (L.submoduleSpanInduction (Y.addBound_3 D ⊤ y ⟨c.1, fun _ _ _ _ => trivial, fun _ _ => L.yMemSubmodule⟩).2.2.2.2.1)
  exact ((Y.lieClosure D').2.1 _ (h.2.2.2 y c.1)).2 ((congrArg (D'.minpolyIdentity · _) b).trans (a.trans (((Y.lieClosure D).2.1 y c.1).1 c)))
variable (D) in
def subgroupEquiv : Subgroup (FlipCondition D.n ℚ)ˣ := ⟨⟨⟨{u | D.Hom D u.1 ∧ D.Hom D u.2}, fun a b => ⟨mulEqAntidiagonal b.1 a.1, mulEqAntidiagonal a.2 b.2⟩⟩, mvPowerSeriesIdentity_3, mvPowerSeriesIdentity_3⟩,
  And.symm⟩
theorem submonoidInProof_21 (g : subgroupEquiv D) : submonoidInProof_6 D D g.1.1 g⁻¹.1.1 := ⟨g.2.1, g.2.2, g.1.4, g.1.3⟩
instance : MulAction (subgroupEquiv D) D.X where
  smul g y := ⟨algebraicIndependentEqZero g.1.1 y.1, g.2.1.2 _ y.2⟩
  one_smul _ := Subtype.ext adjoinIff
  mul_smul _ _ _ := Subtype.ext (mulIdentity_6 _)
theorem mulIdentity_7 {n : ℕ} (γ δ : memPts n) : isAlgebraicIff (γ * δ).1 = isAlgebraicIff γ.1 * isAlgebraicIff δ.1 := L.idealIdentityIdentity_2 γ δ
theorem subsemiringDep_4 {γ : memPts D.n} (h : γ ∈ D.subMembership M) : D.subsemiringDep D (isAlgebraicIff γ.1) := (L.canonicalHeights D M).2 γ (((L.canonicalHeights D M).1 γ).1 h).1
theorem cjImpl (h : α * β = 1) (γ δ : memPts D'.n) : β * (isAlgebraicIff γ.1 * α) * (β * (isAlgebraicIff δ.1 * α)) = β * (isAlgebraicIff (γ * δ).1 * α) := by
  rw [mulIdentity_7, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc α, h, Matrix.one_mul]
theorem mulOneInvMul (h : β * α = 1) : β * (isAlgebraicIff (1 : memPts D'.n).1 * α) = 1 := by rw [show isAlgebraicIff (1 : memPts D'.n).1 = 1 from L.idealIdentityEqOne, Matrix.one_mul, h]
def submonoidInProof_6.lam (h : submonoidInProof_6 D D' α β) : D'.subMembership 1 →* subgroupEquiv D := .mk' (fun γ => ⟨⟨β * (isAlgebraicIff γ.1.1 * α), β * (isAlgebraicIff γ.1⁻¹.1 * α), by
  rw [cjImpl h.2.2.2, mul_inv_cancel, mulOneInvMul h.2.2.1], by rw [cjImpl h.2.2.2, inv_mul_cancel, mulOneInvMul h.2.2.1]⟩, mulEqAntidiagonal (mulEqAntidiagonal h.1 (subsemiringDep_4 γ.2).2.2)
    h.2.1, mulEqAntidiagonal (mulEqAntidiagonal h.1 (subsemiringDep_4 γ⁻¹.2).2.2) h.2.1⟩) fun _ _ => Subtype.ext (Units.ext (cjImpl h.2.2.2 _ _).symm)
theorem submonoidInProof_6.lamIffMul (h : submonoidInProof_6 D D' α β) {γ g} : h.lam γ = g ↔ α * g.1.1 = isAlgebraicIff γ.1.1 * α :=
  ⟨fun e => e ▸ (Matrix.mul_assoc _ _ _).symm.trans (by rw [h.2.2.2, Matrix.one_mul]), fun e => Subtype.ext (Units.ext
    ((congrArg (β * ·) e.symm).trans (by rw [← Matrix.mul_assoc, h.2.2.1, Matrix.one_mul])))⟩
theorem submonoidInProof_6.lamEqArithmeticAction (h : submonoidInProof_6 D D' α β) (γ) (y : D.X) : algebraicIndependentEqZero α (h.lam γ • y).1 = arithmeticAction γ.1 (algebraicIndependentEqZero α y.1) :=
  (mulIdentity_6 α).symm.trans ((congrArg (algebraicIndependentEqZero · y.1) (h.lamIffMul.1 rfl)).trans ((mulIdentity_6 _).trans (congrFun (TorCondition.matrixEqArithmeticAction γ.1) _)))
def submonoidInProof_6.subringInProof (h : submonoidInProof_6 D D' α β) (N : ℕ) : Subgroup (subgroupEquiv D) := ((D'.subMembership N).subgroupOf (D'.subMembership 1)).map h.lam
theorem submonoidInProof_6.zModIff (h : submonoidInProof_6 D D' α β) {g} : g ∈ h.subringInProof N ↔ ∃ γ ∈ D'.subMembership N, α * g.1.1 = isAlgebraicIff γ.1 * α :=
  ⟨fun ⟨γ, a, b⟩ => ⟨γ, a, h.lamIffMul.1 b⟩, fun ⟨γ, a, b⟩ => ⟨⟨γ, AdelicGaloisAction.subMembershipLePow (one_dvd N) a⟩, a, h.lamIffMul.2 b⟩⟩
theorem submonoidInProof_6.le (h : submonoidInProof_6 D D' α β) (d : M ∣ N) : h.subringInProof N ≤ h.subringInProof M := Subgroup.map_mono (Subgroup.comap_mono (AdelicGaloisAction.subMembershipLePow d))
theorem submonoidInProof_18 : submonoidInProof_6 D D 1 1 := submonoidInProof_21 1
theorem submonoidInProof_6.rNeAlgebraMap {E : Dt} {α' β'} (h : submonoidInProof_6 D D' α β) (h' : submonoidInProof_6 D E α' β') (p : 0 < M) : ∃ N, 0 < N ∧ h.subringInProof N ≤ h'.subringInProof M := by
  obtain ⟨N, q, -, k⟩ := (AdelicGaloisAction.ShimuraDatumOperations.specIdentity_2 D' E (α' * β) (submonoidInProof_6.topEqAlg (β := α * β') ⟨mulEqAntidiagonal h.2.1 h'.1, mulEqAntidiagonal h'.2.1 h.1, by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β', h'.2.2.1, Matrix.one_mul, h.2.2.2], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc β, h.2.2.1, Matrix.one_mul, h'.2.2.2]⟩)).2 M p
  refine ⟨N, q, ?_⟩
  rintro _ ⟨γ, a, rfl⟩
  refine h'.zModIff.2 ((k γ a).imp fun δ b => ⟨b.1, ?_⟩)
  have := congrArg (· * α) b.2
  simp only [Matrix.mul_assoc, h.2.2.1, Matrix.mul_one] at this
  exact this.symm

def matrixInProof_30 (f : D.X → ℂ) (y : MatrixMvPolynomialCondition D.n ℝ) : ℂ := if h : y ∈ D.X then f ⟨y, h⟩ else 0
theorem matrixIdentity_261 (f : D.X → ℂ) (h : y ∈ D.X) : matrixInProof_30 f y = f ⟨y, h⟩ := dif_pos h
variable (D) in
def submoduleInProof_44 : Subalgebra ℂ (D.X → ℂ) := (subalgebraInProof_6 D).map (Pi.algHom _ _ fun y : D.X => Pi.evalAlgHom ℂ (fun _ => ℂ) y.1)
def mk {f : MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : f ∈ D.castGtDet) : submoduleInProof_44 D := ⟨fun y => f y, f, h, rfl⟩
theorem mulMembership_5 (F : submoduleInProof_44 D) : matrixInProof_30 F.1 ∈ D.castGtDet := F.2.elim fun _ h => powGtMem h.1 fun _ m => (matrixIdentity_261 _ m).trans (congrFun h.2 _).symm
def ev (y : D.X) : submoduleInProof_44 D →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ (fun _ => ℂ) y).comp (submoduleInProof_44 D).val
variable (c : MatrixIsOpenConvexIsConnectedData D) (Y : filterInProof_5)
theorem differentiableAtGtMatrix_2 (F : submoduleInProof_44 D) (y : D.X) : DifferentiableAt ℂ (fun v => matrixInProof_30 F.1 (c.pt v)) (c.cd y) :=
  ((pullIff c).1 (mulMembership_5 F).1).differentiableAt (c.op.1.mem_nhds (c.bij.2 _ y.2).1)
theorem fderivIdentity_119 {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} (e : ∀ x ∈ D.X, f x = g x) (y : D.X) :
    fderiv ℂ (fun v => f (c.pt v)) (c.cd y) = fderiv ℂ (fun v => g (c.pt v)) (c.cd y) :=
  EventuallyEq.fderiv_eq ((c.op.1.eventually_mem (c.bij.2 _ y.2).1).mono fun v m => e _ (c.bij.1 v m).1)
theorem pNeNatDegree {P : Polynomial ℂ} (m : P.Monic) {a b : ℂ} (h : (P.scaleRoots b).eval a = 0) :
    ‖a‖ ≤ (∑ i ∈ Finset.range P.natDegree, ‖P.coeff i‖ + 1) * ‖b‖ := by
  rcases eq_or_ne b 0 with rfl | n
  · rw [Polynomial.scaleRoots_zero, m.leadingCoeff, one_smul, Polynomial.eval_pow, Polynomial.eval_X] at h
    simp [eq_zero_of_pow_eq_zero h]
  obtain ⟨r, rfl⟩ := mul_left_surjective₀ n a
  have := Polynomial.IsRoot.norm_lt_cauchyBound m.ne_zero ((mul_eq_zero_iff_left (pow_ne_zero _ n)).1
    ((P.scaleRoots_eval_mul r b).symm.trans h))
  rw [Polynomial.cauchyBound, m.leadingCoeff, nnnorm_one, div_one] at this
  rw [norm_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  simpa using NNReal.coe_le_coe.2 (this.le.trans (add_le_add (Finset.sup_le fun i k => Finset.single_le_sum
    (f := fun i => ‖P.coeff i‖₊) (fun _ _ => zero_le) k) le_rfl))
include Y
theorem mvPolynomialEqAdjoin : IsDomain (submoduleInProof_44 D) :=
  have : Nontrivial (submoduleInProof_44 D) := (ev ⟨_, mvPolynomialEqSum⟩).toRingHom.domain_nontrivial
  have : NoZeroDivisors (submoduleInProof_44 D) := ⟨fun {F G} e => (HeckeWronskians.P.vanishingIdealEqIdeal Y.addBound_3 _ (mulMembership_5 F) _ (mulMembership_5 G) fun x m => by
    rw [matrixIdentity_261 _ m, matrixIdentity_261 _ m]; exact congrFun (congrArg Subtype.val e) _).imp (fun z => Subtype.ext (funext fun y =>
      (matrixIdentity_261 _ y.2).symm.trans (z _ y.2))) fun z => Subtype.ext (funext fun y => (matrixIdentity_261 _ y.2).symm.trans (z _ y.2))⟩
  NoZeroDivisors.to_isDomain _
include c in
theorem idealEqLog (relIndexNeZero : IsOpenIsPreconnectedCondition) : IsIntegrallyClosed (submoduleInProof_44 D) := by
  have := mvPolynomialEqAdjoin Y (D := D)
  refine (isIntegrallyClosed_iff (FractionRing (submoduleInProof_44 D))).2 fun {x} ⟨P, m, e⟩ => ?_
  obtain ⟨a, b, n, rfl⟩ := IsFractionRing.div_surjective (A := submoduleInProof_44 D) x
  have e := Polynomial.scaleRoots_aeval_eq_zero_of_aeval_div_eq_zero (IsFractionRing.injective _ _) e n
  rw [Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval, IsFractionRing.to_map_eq_zero_iff] at e
  have analyticAtGtPolynomial := fun F : submoduleInProof_44 D => ((Y.minpolyIdentity D c).choose_spec.2.2.2 _).1 (mulMembership_5 F).1
  obtain ⟨K, k1Impl, k2Impl, k3⟩ : ∃ K : MatrixMvPolynomialCondition D.n ℝ → ℝ, (∀ v ∈ c.Ω, ContinuousAt (fun v => K (c.pt v)) v) ∧
      (∀ y ∈ D.X, ‖matrixInProof_30 a.1 y‖ ≤ K y * ‖matrixInProof_30 b.1 y‖) ∧ ∃ (C : ℝ) (k : ℕ), ∀ y ∈ D.X, K y ≤ C * (1 + ‖y‖) ^ k := by
    choose C k h using fun i => (mulMembership_5 (P.coeff i)).2
    refine ⟨fun y => ∑ i ∈ Finset.range P.natDegree, ‖matrixInProof_30 (P.coeff i).1 y‖ + 1, fun v u => (tendsto_finsetSum _ fun i _ =>
      (analyticAtGtPolynomial _ v u).continuousAt.norm).add_const 1, fun y u => ?_, ∑ i ∈ Finset.range P.natDegree, |C i| + 1,
        ∑ i ∈ Finset.range P.natDegree, k i, fun y u => ?_⟩
    · have := pNeNatDegree (m.map (ev ⟨y, u⟩).toRingHom) (a := (ev ⟨y, u⟩).toRingHom a) (b := (ev ⟨y, u⟩).toRingHom b) (by
        rw [← Polynomial.map_scaleRoots _ _ _ (by simp [m.leadingCoeff]), Polynomial.eval_map_apply, e, map_zero])
      simp only [m.natDegree_map, Polynomial.coeff_map] at this
      simp only [matrixIdentity_261 _ u]
      exact this
    rw [add_mul, Finset.sum_mul, one_mul]
    exact add_le_add (Finset.sum_le_sum fun i l => (h i y u).trans (mul_le_mul (le_abs_self _) (pow_le_pow_right₀ (logBound_2 y)
      (Finset.single_le_sum (fun _ _ => zero_le) l)) (by positivity) (abs_nonneg _))) (one_le_pow₀ (logBound_2 y))
  obtain ⟨z, hz⟩ := Function.ne_iff.1 (Subtype.coe_ne_coe.2 (nonZeroDivisors.ne_zero n))
  rw [← matrixIdentity_261 b.1 z.2, ← (c.bij.2 _ z.2).2.1] at hz
  obtain ⟨h, h1, h2⟩ := relIndexNeZero _ c.Ω _ _ c.op.1 c.op.2.1.isPreconnected (analyticAtGtPolynomial a) (analyticAtGtPolynomial b) ⟨_, (c.bij.2 _ z.2).1, hz⟩ fun v u => ⟨K (c.pt v) + 1,
    (((k1Impl v u).eventually_lt_const (lt_add_one _)).and (c.op.1.eventually_mem u)).mono fun w l => (k2Impl _ (c.bij.1 w l.2).1).trans
      (mul_le_mul_of_nonneg_right l.1.le (norm_nonneg _))⟩
  have l : ∀ v ∈ c.Ω, ‖h v‖ ≤ K (c.pt v) := fun v u => le_of_tendsto_of_tendsto_of_frequently (h1 v u).continuousAt.norm (k1Impl v u)
    (((not_eventually.1 fun z' => hz ((analyticAtGtPolynomial b).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected u z'
      (c.bij.2 _ z.2).1)).and_eventually (c.op.1.eventually_mem u)).mono fun w q => le_of_mul_le_mul_right (by
        rw [← norm_mul, mul_comm, ← h2 w q.2]; exact k2Impl _ (c.bij.1 w q.2).1) (norm_pos_iff.2 q.1))
  refine ⟨mk (f := fun y => h (c.cd y)) ⟨(pullIff c).2 (h1.differentiableOn.congr fun v u => congrArg h (c.bij.1 v u).2), k3.imp fun C =>
    .imp fun k q y u => ((l _ (c.bij.2 y u).1).trans_eq (congrArg K (c.bij.2 y u).2.1)).trans (q y u)⟩, eq_div_of_mul_eq
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors n) ((map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext (funext fun y => ?_))))⟩
  have := h2 _ (c.bij.2 _ y.2).1
  simp only [(c.bij.2 _ y.2).2.1, matrixIdentity_261 _ y.2] at this
  exact (mul_comm _ _).trans this.symm
theorem fderivMembership_2 (F : submoduleInProof_44 D) (w) : (fun y => fderiv ℂ (fun v => matrixInProof_30 F.1 (c.pt v)) (c.cd y) w) ∈ D.castGtDet :=
  let ⟨_, h1, h2, _⟩ := Y.minpolyIdentity D c
  (h1 _).1 (h2 (fun v => matrixInProof_30 F.1 (c.pt v)) ((h1 _).2 (powGtMem (mulMembership_5 F) fun y h => by rw [(c.bij.2 y h).2.1])) w)
def natDegreeBound (p : Fin c.N) : Derivation ℂ (submoduleInProof_44 D) (submoduleInProof_44 D) := .mk' ⟨⟨fun F => mk (fderivMembership_2 c Y F (Pi.single p 1)), fun F G => Subtype.ext
  (funext fun y => DFunLike.congr_fun ((fderivIdentity_119 c (g := fun x => matrixInProof_30 F.1 x + matrixInProof_30 G.1 x) (fun x m => by simp only [matrixIdentity_261 _ m]; rfl)
    y).trans (fderiv_fun_add (differentiableAtGtMatrix_2 c F y) (differentiableAtGtMatrix_2 c G y))) _)⟩, fun a F => Subtype.ext (funext fun y => DFunLike.congr_fun
      ((fderivIdentity_119 c (g := fun x => a * matrixInProof_30 F.1 x) (fun x m => by simp only [matrixIdentity_261 _ m]; rfl) y).trans (fderiv_const_mul (differentiableAtGtMatrix_2 c F y) a)) _)⟩
  fun F G => Subtype.ext (funext fun y => (DFunLike.congr_fun ((fderivIdentity_119 c (g := fun x => matrixInProof_30 F.1 x * matrixInProof_30 G.1 x) (fun x m => by
    simp only [matrixIdentity_261 _ m]; rfl) y).trans (fderiv_fun_mul (differentiableAtGtMatrix_2 c F y) (differentiableAtGtMatrix_2 c G y))) _).trans (by
      rw [(c.bij.2 _ y.2).2.1, matrixIdentity_261 _ y.2, matrixIdentity_261 _ y.2]; rfl))
def isPullbackSpec (g : subgroupEquiv D) : submoduleInProof_44 D →ₐ[ℂ] submoduleInProof_44 D := (Pi.algHom _ _ fun y => ev (g • y)).codRestrict _ fun F =>
  ⟨_, bijMatrixMem c c Y.hc Y.ce g.2.1 (mulMembership_5 F), funext fun y => matrixIdentity_261 _ (g • y).2⟩
def matrixMvPolynomial (g : subgroupEquiv D) : Matrix (Fin c.N) (Fin c.N) (submoduleInProof_44 D) := of fun p q => mk (subalgebraMembership_20 c c Y.hc Y.ce Y.minpolyIdentity g⁻¹.2.1 q p)
theorem detEqCastGt (g : subgroupEquiv D) (y : D.X) : ev (g • y) (matrixMvPolynomial c Y g).det = D.castGt (idealEqFinrank g.1.1) y := by
  have := cIdentity_22 c c Y.hc Y.ce c g.2.1 g⁻¹.2.1 y.2
  rw [(submonoidInProof_21 g).2.2.1, oneIdentity_167 c y.2] at this
  rw [eq_inv_of_mul_eq_one_left (castGtEqOne_5 c Y.hc Y.ce (submonoidInProof_21 g).topEqAlg y.2), detIdentity_31, AlgHom.map_det, ← det_transpose]
  exact eq_inv_of_mul_eq_one_left ((det_mul _ _).symm.trans ((congrArg det this.symm).trans det_one))
def existsMvPolynomialIdeal (relIndexNeZero : IsOpenIsPreconnectedCondition) : MvPolynomialTotalDegreeCondition_5 where
  Y := D.X
  H := submoduleInProof_44 D
  dom := mvPolynomialEqAdjoin Y
  idealEqLog := idealEqLog c Y relIndexNeZero
  ev := ev
  cm := {y | D.FiniteDimensionalStarCondition y.1}
  den F h := Subtype.ext (funext fun y => (matrixIdentity_261 _ y.2).symm.trans (HeckeWronskians.P.den c Y.addBound_3 Y.lieClosure (mulMembership_5 F) (one_mem _) mvPolynomialEqSum one_ne_zero
    (fun p q _ => (matrixIdentity_261 _ q.1).trans (h ⟨p, q.1⟩ q)) _ y.2))
  n := c.N
  d := natDegreeBound c Y
  G := subgroupEquiv D
  π := .mk' (fun g => .ofAlgHom (isPullbackSpec c Y g⁻¹) (isPullbackSpec c Y g) (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (smul_inv_smul g y)))
    (AlgHom.ext fun F => Subtype.ext (funext fun y => congrArg F.1 (inv_smul_smul g y)))) fun g h => AlgEquiv.ext fun F =>
      Subtype.ext (funext fun y => congrArg F.1 ((congrArg (· • y) (_root_.mul_inv_rev g h)).trans (mul_smul _ _ y)))
  hEqInProof_14 g F y := congrArg F.1 (inv_smul_smul g y)
  hMem_13 g _ := addBoundLieClosure_4 Y (submonoidInProof_21 g).topEqAlg
  j g := (matrixMvPolynomial c Y g).det
  ch g := ⟨_, rfl, fun F p => Subtype.ext (funext fun y => by
    refine (DFunLike.congr_fun ((fderivIdentity_119 c (g := fun x => matrixInProof_30 F.1 (algebraicIndependentEqZero g⁻¹.1.1 x)) (fun x m => (matrixIdentity_261 _ m).trans
      (matrixIdentity_261 _ (g⁻¹ • (⟨x, m⟩ : D.X)).2).symm) y).trans (differentialEqAevalAeval c c Y.hc Y.ce g⁻¹.2.1 y.2 (differentiableAtGtMatrix_2 c F (g⁻¹ • y)))) _).trans
        (.trans ?_ (map_sum (ev y) _ _).symm)
    rw [ContinuousLinearMap.comp_apply, pi_eq_sum_univ' (fderiv ℂ _ (c.cd y) _), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _)⟩
  Op := {A | ∃ M, 0 < M ∧ submonoidInProof_18.subringInProof M ≤ A}
  up := fun A ⟨M, p, l⟩ => ⟨fun B k => ⟨M, p, l.trans k⟩, fun B ⟨N, q, k⟩ => ⟨M * N, mul_pos p q, le_inf ((submonoidInProof_18.le
    (dvd_mul_right M N)).trans l) ((submonoidInProof_18.le (dvd_mul_left N M)).trans k)⟩, fun g => (submonoidInProof_18.rNeAlgebraMap (submonoidInProof_21 g).symm p).imp fun N k =>
      ⟨k.1, fun h m => Subgroup.mem_map_equiv.2 (l (submonoidInProof_18.zModIff.2 (((submonoidInProof_21 g).symm.zModIff.1 (k.2 m)).imp fun γ e => ⟨e.1, (one_mul _).trans
        ((congrArg (· * g.1.1) e.2).trans ((mul_assoc _ _ _).trans (congrArg _ (submonoidInProof_21 g).2.2.1)))⟩)))⟩⟩

end PureShimura.AutomorphicModel.G
