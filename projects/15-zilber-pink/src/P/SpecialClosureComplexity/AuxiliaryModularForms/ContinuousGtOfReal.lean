import P.SpecialClosureComplexity.AlgebraicDependenceBounds.SubringMvPolynomial2
import P.SpecialClosureComplexity.AuxiliaryModularForms.ContinuousAtPiBij
import P.PureShimuraVarieties.SiegelSets.MvPolynomial
set_option autoImplicit false
noncomputable section

namespace PureShimura.IsAlgebraicSubringCondition_2.Q
open Matrix Complex Filter Topology Asymptotics MvPolynomial
open SubgroupZModCondition (ValuationLamCondition)
open W (SubmoduleMvPolynomialCondition Le)
open PureShimura.MonodromyFramework (MatrixIsOpenConvexIsConnectedData)
open PureShimura.AutomorphicForms (idealInProof adjoinEqA BasisAevalIdentityCondition)
open PureShimura.AutomorphicForms.P (subalgebraInProof_6 arithmeticActionIdentity arithmeticActionEqEval arithmeticActionMembership valuationSubringValuation mulIdentity_14 pullIff continuousOnGtFderiv castGtMembership)
open Z.idealMvPolynomial_2 (subgroupEquiv_2 intermediateFieldInProof_30 arithmeticActionDistinct)
open HeckeWronskians.P (subringGt)
variable {D : Dt} {f g : MatrixMvPolynomialCondition D.n ℝ → ℂ} {x : MatrixMvPolynomialCondition D.n ℝ} {m m' : ℕ} {ι κ : Type}

theorem orderIdentity_2 (a : ValuationLamCondition D f x m) (b : ValuationLamCondition D g x m') : ValuationLamCondition D (fun y => f y * g y) x (m + m') :=
  (IsBigO.mul a b).congr_right fun _ => (pow_add _ _ _).symm
theorem valuationEqWithZero (a : ContinuousWithinAt f D.X x) : ValuationLamCondition D f x 0 := (a.tendsto.isBigO_one ℝ).congr_right fun _ => (pow_zero _).symm
theorem cardGt_6 (t : Finset ι) {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i ∈ t, ValuationLamCondition D (F i) x m) :
    ValuationLamCondition D (fun y => ∏ i ∈ t, F i y) x (t.card * m) :=
  (IsBigO.finsetProd h).congr_right fun _ => by rw [Finset.prod_const, ← pow_mul, mul_comm]
theorem orderIdentity_3 (a : ValuationLamCondition D f x m) (r : ℕ) : ValuationLamCondition D (fun y => f y ^ r) x (r * m) :=
  (IsBigO.pow a r).congr_right fun _ => by rw [← pow_mul, mul_comm]
theorem valuationIdentityIffExp (t : Finset ι) {F : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (h : ∀ i ∈ t, ContinuousWithinAt (F i) D.X x) {i : ι} (q : i ∈ t)
    (a : ValuationLamCondition D (F i) x m) : ValuationLamCondition D (fun y => ∏ i ∈ t, F i y) x m := by
  classical
  exact (orderIdentity_2 a (cardGt_6 (t.erase i) fun j e => valuationEqWithZero (h j (Finset.mem_of_mem_erase e)))).congr_left
    fun y => Finset.mul_prod_erase t (F · y) q
theorem isBigOCompTendstoGt {D₀ : Dt} (A : Matrix (Fin D.n) (Fin D₀.n) ℝ) (h : ∀ y ∈ D₀.X, A *ᵥ y ∈ D.X) {x : MatrixMvPolynomialCondition D₀.n ℝ}
    (a : ValuationLamCondition D f (A *ᵥ x) m) : ValuationLamCondition D₀ (fun y => f (A *ᵥ y)) x m :=
  (IsBigO.comp_tendsto a (A.mulVecLin.toContinuousLinearMap.continuous.continuousWithinAt.tendsto_nhdsWithin h)).trans
    ((A.mulVecLin.toContinuousLinearMap.differentiableAt.isBigO_sub.mono nhdsWithin_le_nhds).norm_norm.pow m)
theorem topLeAevalIdentity (c : MatrixIsOpenConvexIsConnectedData D) {a b : ι → MatrixMvPolynomialCondition D.n ℝ → ℂ} (ha : ∀ i, D.OpensDifferentiableAtToMulData (a i)) (hb : ∀ i, D.OpensDifferentiableAtToMulData (b i))
    (n : ∀ x ∈ D.X, ∃ i, b i x ≠ 0) (e : ∀ x ∈ D.X, ∀ i, f x * b i x = a i x) : D.OpensDifferentiableAtToMulData f := (pullIff c).2 fun v h => by
  obtain ⟨i, z⟩ := n _ (c.bij.1 v h).1
  have d : DifferentiableWithinAt ℂ (fun v => a i (c.pt v) / b i (c.pt v)) c.Ω v := by
    simp only [div_eq_mul_inv]
    exact ((pullIff c).1 (ha i) v h).mul (((pullIff c).1 (hb i) v h).inv z)
  exact d.congr_of_eventuallyEq
    (((((pullIff c).1 (hb i) v h).continuousWithinAt.tendsto.eventually_ne z).and eventually_mem_nhdsWithin).mono
      fun w q => eq_div_of_mul_eq q.1 (e _ (c.bij.1 w q.2).1 i)) (eq_div_of_mul_eq z (e _ (c.bij.1 v h).1 i))
variable [Fintype κ] {θ : MatrixMvPolynomialCondition D.n ℝ → κ → ℂ} {B : ℝ} {w : ℕ}
theorem fMembership_49 (t : ∀ i, (fun y => θ y i) ∈ D.castGtDet) (h : D.OpensDifferentiableAtToMulData f) (l : ∀ x ∈ D.X, Le B w (f x) (θ x)) : f ∈ D.castGtDet := by
  obtain ⟨A, e, -, b⟩ := intermediateFieldInProof_30 t
  refine ⟨h, Real.exp B * A ^ w, e * w, fun y hy => ((l y hy).2 (.refl ℂ)).trans ?_⟩
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (b y hy) w) (Real.exp_pos _).le
theorem aevalIdentity_13 (addBound_3 : F.LieSubmoduleCondition) (t : ∀ i, (fun y => θ y i) ∈ D.castGtDet) {P : Polynomial (MvPolynomial κ ℂ)} (h : P.Monic) :
    {φ : D.X → ℂ | (∃ f ∈ D.castGtDet, (fun x : D.X => f x) = φ) ∧ ∀ x : D.X, P.eval₂ (eval (θ x)) (φ x) = 0}.Finite := by
  let T : Subalgebra ℂ (D.X → ℂ) := (subalgebraInProof_6 D).map (Pi.algHom ℂ _ fun x : D.X => Pi.evalAlgHom ℂ _ x.1)
  haveI : Nonempty D.X := ⟨⟨_, mem_connectedComponentIn D.mem⟩⟩
  haveI : NoZeroDivisors T := ⟨by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩ e
    exact (HeckeWronskians.P.vanishingIdealEqIdeal addBound_3 a ha b hb fun x q => congrFun (congrArg Subtype.val e) ⟨x, q⟩).imp
      (fun z => Subtype.ext (funext fun x => z x.1 x.2)) fun z => Subtype.ext (funext fun x => z x.1 x.2)⟩
  haveI := NoZeroDivisors.to_isDomain T
  let j : MvPolynomial κ ℂ →+* T := (aeval fun i => (⟨_, _, t i, rfl⟩ : T)).toRingHom
  refine ((Polynomial.finite_setOf_isRoot (h.map j).ne_zero).image Subtype.val).subset ?_
  rintro _ ⟨⟨f, a, rfl⟩, e⟩
  refine ⟨⟨_, f, a, rfl⟩, (Polynomial.eval_map _ _).trans (Subtype.ext (funext fun x => ?_)), rfl⟩
  refine (Polynomial.hom_eval₂ P j ((Pi.evalRingHom _ x).comp T.val.toRingHom) _).trans (Eq.trans ?_ (e x))
  congr 1
  exact ringHom_ext (fun r => by simp [j]) fun i => by simp [j]

theorem detNeDiagonal (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (addBound_3 : F.LieSubmoduleCondition) : ValuationSubringIsHomogeneous_2 := by
  intro D κ _ θ N k w n B ψ t h r tendstoGtAtTop
  classical
  obtain ⟨c, -⟩ := addBound_2 D
  have m := fun i => fMembership_49 (fun i => (t i).1) (h i).1 fun _ => valueNonposIsIntegral (h i).2
  have ms := fun γ (q : γ ∈ D.subMembership N) i => ((mulBoundInProof D).2.2 γ (k * w) _ (subgroupEquiv_2 q)).1 (m i)
  have e0 : ∀ γ ∈ D.subMembership N, ∀ x ∈ D.X, (D.castGt (adjoinEqA D γ) x ^ k)⁻¹ • θ (arithmeticAction γ x) = θ x ∧
      ∀ i, (D.castGt (adjoinEqA D γ) x ^ k)⁻¹ ^ w * ψ i (arithmeticAction γ x) = idealInProof D γ (k * w) (ψ i) x := fun γ q x hx =>
    ⟨by rw [arithmeticActionDistinct t q hx, inv_smul_smul₀ (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 q) hx).1)],
      fun i => by rw [idealInProof, inv_pow, ← pow_mul, inv_mul_eq_div]⟩
  let F : memPts D.n → Fin n → D.X → ℂ := fun γ i x => idealInProof D γ (k * w) (ψ i) x
  have fin : (F '' D.subMembership N).Finite := by
    choose P p1 p2 p3Impl _ using fun i => (h i).2
    refine (Set.Finite.pi' fun i => aevalIdentity_13 addBound_3 (fun i => (t i).1) (p1 i)).subset ?_
    rintro _ ⟨γ, q, rfl⟩ i
    refine ⟨⟨_, ms γ q i, rfl⟩, fun x => ?_⟩
    have := (W.MonicScaleRootsIffCoeffScaleRootsTheory.evalEqNatDegree (RingHom.id ℂ) (fun n => (p2 i n).1) (D.castGt (adjoinEqA D γ) x ^ k)⁻¹ _ _).trans
      (mul_eq_zero_of_right _ (p3Impl i _ (arithmeticActionMembership (subgroupEquiv_2 q) x.2)))
    rw [(e0 γ q x x.2).2] at this
    rw [← (e0 γ q x x.2).1]
    exact this
  choose! g g1 g2 using fun φ (q : φ ∈ fin.toFinset) => fin.mem_toFinset.1 q
  have cc : ∀ γ, ∀ δ ∈ D.subMembership N, ∀ i, ∀ x ∈ D.X, idealInProof D γ (k * w) (ψ i) (arithmeticAction δ x) =
      D.castGt (adjoinEqA D δ) x ^ (k * w) * idealInProof D (γ * δ) (k * w) (ψ i) x := fun γ δ q i x hx => by
    rw [idealInProof, idealInProof, arithmeticActionIdentity, mulIdentity_14, (valuationSubringValuation cn (subgroupEquiv_2 q) hx).2.1, mul_pow, ← div_div,
      mul_div_cancel₀ _ (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 q) hx).1)]
  have c1 : ∀ γ γ', F γ = F γ' → ∀ δ ∈ D.subMembership N, F (γ * δ) = F (γ' * δ) := fun γ γ' e δ q => funext fun i => funext fun x =>
    mul_left_cancel₀ (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 q) x.2).1) ((cc γ δ q i x x.2).symm.trans
      ((congrFun (congrFun e i) ⟨_, arithmeticActionMembership (subgroupEquiv_2 q) x.2⟩).trans (cc γ' δ q i x x.2)))
  have c2 : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.subMembership N, F (g φ * δ) ∈ fin.toFinset := fun φ a δ q =>
    fin.mem_toFinset.2 ⟨_, mul_mem (g1 φ a) q, rfl⟩
  have c3Impl : ∀ φ ∈ fin.toFinset, ∀ δ ∈ D.subMembership N, F (g (F (g φ * δ)) * δ⁻¹) = φ := fun φ a δ q => by
    rw [c1 _ _ (g2 _ (c2 φ a δ q)) _ (inv_mem q), mul_inv_cancel_right, g2 φ a]
  refine ⟨fin.toFinset.card, fun x => (∏ φ ∈ fin.toFinset, ∏ i, idealInProof D (g φ) (k * w) (ψ i) x) ^ r,
    Finset.card_pos.2 ⟨_, fin.mem_toFinset.2 ⟨1, one_mem _, rfl⟩⟩, ⟨?_, fun δ q x hx => ?_⟩, fun x hx => ⟨?_, fun z => ?_,
      fun m o => orderIdentity_3 (cardGt_6 _ fun φ a => ?_) r⟩⟩
  · exact AutomorphicForms.P.powGtMem ((subalgebraInProof_6 D).pow_mem ((subalgebraInProof_6 D).prod_mem fun φ a => (subalgebraInProof_6 D).prod_mem (t := Finset.univ) fun i _ =>
      ms _ (g1 φ a) i) r) fun y _ => by simp only [Pi.pow_apply, Finset.prod_apply]
  · simp only [cc _ δ q _ x hx, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_pow, ← pow_mul]
    refine congrArg₂ (· * ·) (congrArg _ (by ring)) (congrArg (· ^ r) (Finset.prod_nbij' (fun φ => F (g φ * δ))
      (fun φ => F (g φ * δ⁻¹)) (fun φ a => c2 φ a δ q) (fun φ a => c2 φ a _ (inv_mem q)) (fun φ a => c3Impl φ a δ q)
      (fun φ a => by simpa only [inv_inv] using c3Impl φ a _ (inv_mem q)) fun φ a => Finset.prod_congr rfl fun i _ => ?_))
    exact (congrFun (congrFun (g2 _ (c2 φ a δ q)) i) ⟨x, hx⟩).symm
  · have := powBoundInProof_45 (cardMembership_5 fin.toFinset fun φ a => cardMembership_5 Finset.univ fun i _ => (congrArg₂ (Le B w) ((e0 _ (g1 φ a) x hx).2 i)
      (e0 _ (g1 φ a) x hx).1).mp (actSmul (valueNonposIsIntegral (h i).2 (arithmeticActionMembership (subgroupEquiv_2 (g1 φ a)) hx)) _)) r
    rwa [Finset.card_fin, ← mul_assoc _ (n : ℝ), ← mul_assoc _ n] at this
  · obtain ⟨φ, a, z⟩ := Finset.prod_eq_zero_iff.1 (eq_zero_of_pow_eq_zero z)
    obtain ⟨i, -, z⟩ := Finset.prod_eq_zero_iff.1 z
    exact ⟨_, g1 φ a, i, (div_eq_zero_iff.1 z).resolve_right (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 (g1 φ a)) hx).1)⟩
  · obtain ⟨i, o⟩ := o _ (g1 φ a)
    exact valuationIdentityIffExp _ (fun i _ => continuousOnGtFderiv c (ms _ (g1 φ a) i).1 x hx) (Finset.mem_univ i) ((orderIdentity_2 (isBigOCompTendstoGt _
      (fun y => arithmeticActionMembership (subgroupEquiv_2 (g1 φ a))) o) (valuationEqWithZero (((continuousOnGtFderiv c (castGtMembership cn _).1 x hx).pow _).inv₀
        (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 (g1 φ a)) hx).1)))).congr_left fun y => (div_eq_mul_inv _ _).symm)

theorem gEqInl (C : D.BaseBaseIsAlgebraicYData) {σ y y' u N} (p : 0 < N) (d : 3 ∣ N) (h : C.SrcTgtCoreConditionToRData σ y y' u) : ∀ x' ∈ D.X, ∃ x, C.CoreConditionGeneralPosition σ u N x x' := by
  obtain ⟨u', -, a, b⟩ := (AdelicGaloisAction.matrixEqZero_4 D (AdelicGaloisAction.linExpSym C) σ y y' u h).1
  exact fun x' q => ((C.lin N _ _ _ _ p d a).choose_spec.2 x' q).1.imp fun x e => (b N p x x').2 e

theorem mNePolynomial {j : ℕ} (A : Matrix κ κ ℂ) (σ : ℂ ≃+* ℂ) {P : MvPolynomial κ ℂ} (h : P.IsHomogeneous j) :
    ∃ P' : MvPolynomial κ ℂ, P'.IsHomogeneous j ∧ ∀ (z z' : κ → ℂ) (a : ℂ), A *ᵥ z' = a • (fun i => σ (z i)) →
      eval z' P' = a ^ j * σ (eval z P) := by
  refine ⟨aeval A.toMvPolynomial (map (σ : ℂ →+* ℂ) P), one_mul j ▸ (h.map _).aeval _ A.toMvPolynomial_isHomogeneous,
    fun z z' a b => ?_⟩
  have g : ∀ p : MvPolynomial κ ℂ, aeval z' p = eval z' p := fun _ => rfl
  rw [AdelicGaloisAction.EvalZeroDenseComplSingletonTheory.aevalIdentity_11, ← Z.subringInProof.mvPolynomialIdentity_11 (h.map _), ← b]
  exact (comp_aeval_apply _ (aeval z') _).trans (congrArg (fun y : κ → ℂ => eval y (map (σ : ℂ →+* ℂ) P))
    (funext fun i => (g _).trans (by rw [toMvPolynomial_eval_eq_apply])))

theorem continuousGtOfReal (cn : BasisAevalIdentityCondition) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) : MvPolynomialSubmoduleCondition_3 := by
  intro D C N k p d wt
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨r, tendstoGtAtTop, full⟩ := (C.base N p d).1.full
  have MatrixDetCondition := (C.base 3 three_pos dvd_rfl).1
  refine ⟨r, tendstoGtAtTop, fun σ y y' u κ B f powMemAddSubmonoid mk isHomogeneousIdentity le => ?_⟩
  obtain ⟨A, -, hA⟩ := C.lin N σ y y' u p d mk
  have aevalMemSubmodule_2 : ∀ i, D.subringInProof_4 N (k * (r * κ)) fun x => C.θ 3 x i ^ (r * κ) := fun i =>
    Z.subringInProof.subringGtPow ⟨MatrixDetCondition.differentiableAtGtTop i, fun γ g => (subringGt wt i).2 γ (AdelicGaloisAction.subMembershipLePow d g)⟩ _
  have T : ∀ f, D.subringInProof_4 N (k * (r * κ)) f → ∃ f', D.subringInProof_4 N (k * (r * κ)) f' ∧ ∀ x ∈ D.X, ∀ x' (a : ℂ),
      A *ᵥ C.θ N x' = a • (fun i => σ (C.θ N x i)) → f' x' = a ^ (k * κ) * σ (f x) := fun f q => by
    rw [mul_left_comm] at q ⊢
    obtain ⟨P, h, e⟩ := (full _ _).1 q
    obtain ⟨P', h', e'⟩ := mNePolynomial A σ h
    exact ⟨_, (full _ _).2 ⟨P', h', fun _ _ => rfl⟩, fun x hx x' a b => (e' _ _ a b).trans (by rw [e x hx])⟩
  obtain ⟨F, hF, iooCarrier⟩ := T f isHomogeneousIdentity
  choose G hG hDLeG using fun i => T _ (aevalMemSubmodule_2 i)
  have key : ∀ x x', C.CoreConditionGeneralPosition σ u N x x' → ∃ s : ℂ, s ≠ 0 ∧ C.θ 3 x' = s • σ ∘ C.θ 3 x ∧ (∃ i, G i x' ≠ 0) ∧ x ∈ D.X ∧
      ∀ i, s ^ (r * κ) * σ (f x) * G i x' = F x' * C.θ 3 x' i ^ (r * κ) := fun x x' ⟨v, a, b⟩ => by
    obtain ⟨hx, -, s, s0, e⟩ := (C.ex 3 σ three_pos dvd_rfl powMemAddSubmonoid).2 x x' v a (C.wf _ _ _ _ a).2.2.1
    obtain ⟨t, t0, e'⟩ := (hA x hx).2 x' v a b
    obtain ⟨i, n⟩ := Function.ne_iff.1 (MatrixDetCondition.model.ne x hx)
    refine ⟨s, s0, e, ⟨i, (hDLeG i x hx x' t e').trans_ne (mul_ne_zero (pow_ne_zero _ t0)
      ((map_ne_zero σ).2 (pow_ne_zero _ n)))⟩, hx, fun i => ?_⟩
    rw [hDLeG i x hx x' t e', iooCarrier x hx x' t e', e, Pi.smul_apply, smul_eq_mul, map_pow, mul_pow]
    ring
  choose! b hb using gEqInl C p d mk
  choose! s s0 s1 s2 s3Impl s4Impl using fun x' q => key _ x' (hb x' q)
  refine ⟨fun x' => s x' ^ (r * κ) * σ (f (b x')), ⟨fMembership_49 MatrixDetCondition.differentiableAtGtTop (topLeAevalIdentity c (fun i => (Z.subringInProof.subringGtMul hF (aevalMemSubmodule_2 i)).1.1)
    (fun i => (hG i).1.1) s2 s4Impl) fun x q => (congrArg (Le B _ _) (s1 x q)).mpr (actSmul (comapToRingHom (le _ (s3Impl x q)) σ) _),
      fun γ g x q => ?_⟩, fun x x' h => ?_⟩
  · obtain ⟨i, n⟩ := s2 x q
    have := s4Impl _ (arithmeticActionMembership (subgroupEquiv_2 g) q) i
    rw [(hG i).2 γ g x q, hF.2 γ g x q, show C.θ 3 (arithmeticAction γ x) i ^ (r * κ) = _ from (aevalMemSubmodule_2 i).2 γ g x q,
      mul_mul_mul_comm _ (F x), ← s4Impl x q i] at this
    exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (valuationSubringValuation cn (subgroupEquiv_2 g) q).1) n) (this.trans (mul_mul_mul_comm _ _ _ _))
  · obtain ⟨t, t0, t1, ⟨i, n⟩, -, univPiFinset⟩ := key x x' h
    exact ⟨t, t0, t1, mul_right_cancel₀ n ((s4Impl x' (C.wf _ _ _ _ h.choose_spec.1).2.1 i).trans (univPiFinset i).symm)⟩

end PureShimura.IsAlgebraicSubringCondition_2.Q
