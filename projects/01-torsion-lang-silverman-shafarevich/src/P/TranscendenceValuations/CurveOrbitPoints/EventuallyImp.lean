import P.TranscendenceValuations.CurveOrbitPoints.CutOutInWeight
import P.TranscendenceValuations.CurveOrbitPoints.TransitionMap2

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct
open ProjectiveDynamics.K ProjectiveDynamics.T
open FunctionFieldHeights (AlgebraicClosureCarrier SubfieldWittVectorCondition)
open MvPolynomial hiding funext
open Matrix hiding map
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul

theorem inlIdentityIdentity_16 (g : ℕ → GL (Fin 3) AlgebraicClosureCarrier) :
    ∃ G : GL (Fin 3) Q, ∀ y, ∀ᶠ n in filterInProof_6, inlIdentity n (G.1 *ᵥ y) = (g n).1 *ᵥ inlIdentity n y := by
  obtain ⟨G, e⟩ : ∃ G : Matrix (Fin 3) (Fin 3) Q, ∀ y, ∀ᶠ n in filterInProof_6, inlIdentity n (G *ᵥ y) = (g n).1 *ᵥ inlIdentity n y :=
    ⟨of fun i j => idealIdentity AlgebraicClosureCarrier fun n => (g n).1 i j, fun y => (eventually_all.2 fun i => filterInProof_27
      (f := ∑ j, (fun n => (g n).1 i j) * residueEqZero (y j)) (Eq.trans (Finset.sum_congr rfl fun j _ => by
        rw [map_mul, show idealIdentity AlgebraicClosureCarrier (residueEqZero (y j)) = y j from germEqA _]; rfl) (map_sum (idealIdentity AlgebraicClosureCarrier) _ _).symm)).mono
      fun n h => funext fun i => (h i).trans (Finset.sum_apply _ _ _)⟩
  obtain ⟨G, rfl⟩ : IsUnit G := mulVec_injective_iff_isUnit.1 fun y y' h => funext fun i => filterIff_5.2
    (((e y).and (e y')).mono fun n a => congrFun (mulVec_injective_iff_isUnit.2 (g n).isUnit
      (a.1.symm.trans ((congrArg (inlIdentity n) h).trans a.2))) i)
  exact ⟨G, e⟩

theorem hzOfForall (den : FramePlaceDimDimData.IsAlgClosedMvPolynomialCondition_2) (mapsToIdentity : FramePlaceDimDimData.AnalyticOnNhdMapsToCondition) (aevalMemSubmodule_2 : AddSubmonoidTotalDegreeCondition_2) : SubmoduleSubfieldCondition := fun δ S f fractionRingMvPolynomial_13 A B hA hB dg z hz z' hz' => by
  obtain ⟨g, hg⟩ := inlIdentityIdentity_16 fun n => (S.d n).g
  have p : ElimInrCondition_2 (fun n => (S.d n).D) fun n => (S.d n).U := .of_forall fun n => ⟨(S.d n).logBound_2, (S.d n).one.2⟩
  have ap : ∀ a (y : Fin 3 → Q), ∀ᶠ n in filterInProof_6, inlIdentity n (f.eNNRealIdentity^[a] y) = ((S.d n).f.up (S.d n).σ)^[a] (inlIdentity n y) := fun a y => by
    filter_upwards [fractionRingMvPolynomial_13.pow a, eventually_all.2 fun i => S.aevalEqEval_9 y ((f.pow a).F i)] with n u v
    rw [← f.powIdentity_22, ← u]
    exact funext v
  obtain ⟨G, subgroupInProof_16, hProdMemIdentity, p1, p2⟩ : ∃ G : ModelEmbZetaZetaData Q 2, SubfieldWittVectorCondition G ∧ FramePlaceDimDimData.subalgebraInProof (relIndexIdentity (fun n => (S.d n).D) fun n => (S.d n).U) G ∧
      (∀ y, eval (g.1 *ᵥ y) G = 0 → eval (g.1 *ᵥ f.eNNRealIdentity y) G = 0) ∧ ∀ y, aeval y (A * B) = 0 → eval (g.1 *ᵥ y) G = 0 := by
    obtain ⟨_, ⟨G, submonoidInProof, G2⟩, p1, p2⟩ := existsCutOutInWeightAeval (g := g) den mapsToIdentity (isIntegralRange p) f (S.two.trans_eq fractionRingMvPolynomial_13.1.symm)
      (fun y a b differentiableOnIdentity e i j => (iffSubfieldSubsetClosure p).2 (AffineHeightInlIdentityCondition.evalLePow p ⟨1, by
        filter_upwards [hg y, ap a y, ap b y] with n u v w
        rw [u]
        exact ((S.d n).flat _ ⟨b, a, 1, differentiableOnIdentity, by rw [← v, ← w, e, one_smul]⟩).trans (le_mul_of_one_le_left
          (zero_le_one.trans (S.d n).one.2) (by simpa using (S.d n).logBound_2))⟩ i j)) (A * B)
      (mul_ne_zero hA.1.1 hB.1.1) fun E a b => (a.dvd_or_dvd b).elim (hA.2 E a) (hB.2 E a)
    exact ⟨_, (SubfieldWittVectorCondition.totalDegreeEqM (submonoidInProof.2.map _) ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 submonoidInProof.1)).1,
      fun α => by rw [coeff_map]; exact Subtype.prop _, fun y a => (G2 _).2 (p1 y ((G2 y).1 a)), fun y a => (G2 y).2 (p2 y a)⟩
  obtain ⟨c', hc'⟩ := univImage_14 p (z := fun α : G.support => G.coeff α) fun α => hProdMemIdentity α
  have key : ∀ y, eval (g.1 *ᵥ y) G = 0 ↔ ∀ᶠ n in filterInProof_6, eval ((S.d n).g.1 *ᵥ inlIdentity n y) (aevalIdentity_5 n G) = 0 := fun y =>
    evalEqZero_9.trans (eventually_congr ((hg y).mono fun n h => by rw [h]))
  have inv := filterInProof_18 (p := fun n y => eval ((S.d n).g.1 *ᵥ y) (aevalIdentity_5 n G) = 0 →
      eval ((S.d n).g.1 *ᵥ (S.d n).f.up (S.d n).σ y) (aevalIdentity_5 n G) = 0) fun y => Ultrafilter.eventually_imp.2 fun h =>
    (((key _).1 (p1 y ((key y).2 h))).and (ap 1 y)).mono fun n a =>
      (congrArg (fun x => eval ((S.d n).g.1 *ᵥ x) (aevalIdentity_5 n G)) a.2).symm.trans a.1
  have sub := filterInProof_18 (p := fun n y => eval y (S.comapIffValuation_2 n (A * B)) = 0 → eval ((S.d n).g.1 *ᵥ y) (aevalIdentity_5 n G) = 0) fun y =>
    Ultrafilter.eventually_imp.2 fun h => (key y).1 (p2 y (S.aevalIffEval.2 h))
  have ev : ∀ z ∈ S.Y 0, ∀ᶠ n in filterInProof_6, ∃ t : MvPolynomialCarrier AlgebraicClosureCarrier 1, t ≠ 0 ∧ aevalIdentity_28 t ≤ (S.d n).τ ∧
      residueEqZero (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval (z ∘ .inl) A)) n = eval t (bind₁ (S.ι n 0) (S.comapIffValuation_2 n A)) ∧
      residueEqZero (algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval (z ∘ .inl) B)) n = eval t (bind₁ (S.ι n 0) (S.comapIffValuation_2 n B)) := fun z hz => by
    filter_upwards [hz, S.aevalEqEval_9 (fun i => (z (.inl i) : Q)) A, S.aevalEqEval_9 (fun i => (z (.inl i) : Q)) B, S.subMembershipIdentity_8 0 0]
      with n u a b l
    obtain ⟨t, x, e⟩ := u
    obtain ⟨t0, t1⟩ := (S.d n).low _ (by omega) t x
    rw [show inlIdentity n (fun i => (z (.inl i) : Q)) = fun i => eval ((S.d n).σ ∘ t) (S.ι n 0 i) from
      funext fun i => congrFun e (.inl i), ← evalIdentity_8] at a b
    exact ⟨_, fun w => t0 (funext fun i => (map_eq_zero _).1 (congrFun w i)), (ProjectiveDynamics.X.aevalIdentityEqLogHeight _ _).trans_le t1,
      (congrArg (residueEqZero · n) (S.evalEqPolynomial _ A)).trans a, (congrArg (residueEqZero · n) (S.evalEqPolynomial _ B)).trans b⟩
  obtain ⟨c, hc⟩ := aevalMemSubmodule_2 δ G.totalDegree S.two
  have i := PbImpl.idImpl
  have k := PbImpl.const
  obtain ⟨C, hC⟩ := ((i.mul (k A.totalDegree)).mul ((k 2).add ((k 4).mul ((k 1).add (((k c).mul (i.pow c)).mul
    ((k 1).add ((k c').mul (i.pow c')))))))).evalIdentity_12
  refine Subfield.mem_comap.2 ((iffSubfieldSubsetClosure S.powGt_23).2 ⟨C, ?_⟩)
  rw [map_div₀, map_mul, map_mul]
  have e1 := ev z hz
  have e2 := ev z' hz'
  generalize algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval (z ∘ .inl) A) = x1 at e1 ⊢
  generalize algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval (z ∘ .inl) B) = x2Impl at e1 ⊢
  generalize algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval (z' ∘ .inl) A) = powBoundInProof_2 at e2 ⊢
  generalize algebraMap S.AlgebraicClosureMvPolynomialCarrier Q (eval (z' ∘ .inl) B) = powBoundInProof_8 at e2 ⊢
  filter_upwards [e1, e2, filterInProof_25 (x1 * powBoundInProof_8) (x2Impl * powBoundInProof_2), mulIdentity_94 x1 powBoundInProof_8, mulIdentity_94 x2Impl powBoundInProof_2, inv, sub, hc',
    mvPolynomialEqCoeff_9 (τ := Fin 3) (K := AlgebraicClosureCarrier), filterAevalIdentity subgroupInProof_16, aevalIdentityEqTotalDegree G, cLeI c, S.subMembershipIdentity_8 0 G.totalDegree, S.mulEqVecMulVec A B]
    with n e1 e2 r1 r2 addBound inv sub hc' co algebraMapIdentity_5 dq cn lv differentiableOnIdentity
  obtain ⟨t, t0, t1, a1, a2⟩ := e1
  obtain ⟨t', s0, s1, a3, a4Impl⟩ := e2
  obtain ⟨hOneBound_28, U1Impl⟩ := (S.d n).one
  rw [r1, r2, addBound, a1, a2, a3, a4Impl]
  refine (aevalIdentityLeAdd_2 (H := (S.d n).τ + c * ((S.d n).D : ℝ) ^ c * ((S.d n).τ + ((S.d n).U + c' * ((S.d n).D : ℝ) ^ c' *
    (S.d n).U) / (δ : ℝ) ^ (S.d n).J)) ((S.isHomogeneousInProof_8 hA.1.2 n).aeval _ (S.degreeOfEqMinpoly n 0).hom.1)
    ((S.isHomogeneousInProof_8 (dg ▸ hB.1.2) n).aeval _ (S.degreeOfEqMinpoly n 0).hom.1) (fun r w => (hc n _ cn _ _ (S.subMembership n 0) 0 r algebraMapIdentity_5 dq.le inv
      (le_trans (le_of_eq_of_le (congrArg aevalIdentity_28 (funext fun α => co G α)) (ProjectiveDynamics.X.aevalIdentityBound_9 (fun α : (aevalIdentity_5 n G).support =>
        (⟨α, mem_support_iff.2 (coeffNeZero_7 (mem_support_iff.1 α.2))⟩ : G.support)) (inlIdentity n fun α => G.coeff α))) hc') (Nat.zero_le _) lv.2.2
      (sub _ ?_)).trans (le_add_of_nonneg_left (by positivity))) t0 s0 (t1.trans (le_add_of_nonneg_right (by positivity)))
    (s1.trans (le_add_of_nonneg_right (by positivity)))).trans ?_
  · rw [differentiableOnIdentity, map_mul, Function.iterate_zero_apply, ← evalIdentity_135, ← evalIdentity_135]
    exact w
  replace hC : ((S.d n).D * A.totalDegree * (2 + 4 * (1 + c * (S.d n).D ^ c * (1 + c' * (S.d n).D ^ c'))) : ℝ) ≤
      C * (S.d n).D ^ C := by exact_mod_cast hC _ (S.d n).logBound_2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (by positivity))
  rw [mul_assoc (_ * _ : ℝ) (2 + _), Nat.cast_mul, add_div, mul_div_assoc]
  have submoduleInProof_24 : 0 ≤ (S.d n).U / (δ : ℝ) ^ (S.d n).J := by positivity
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ c * ((S.d n).D : ℝ) ^ c * (c' * ((S.d n).D : ℝ) ^ c') * (S.d n).τ := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((S.d n).C.le _ (by omega))) (Nat.cast_nonneg _))
    (by nlinarith) (by positivity) (by positivity)
theorem eventuallyImp : AevalConditionCondition_2 := fun _ => hzOfForall

end ProjectiveDynamics.CurveOrbitUltraproduct
