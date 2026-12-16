import P.TranscendenceValuations.CurveOrbitPoints.MatrixDep
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ProjectiveDynamics.CurveOrbitUltraproduct.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open FunctionFieldHeights (AlgebraicClosureCarrier addSubmonoidInProof SubfieldWittVectorCondition)
open ProjectiveDynamics.FramePlaceDimDimData (subalgebraInProof IsAlgebraicSubfieldCondition MvPolynomialAevalCondition)
open scoped Classical
theorem aevalDistinctTwo : AevalConditionCondition_9 := fun isRelPrimeBind aevalDistinct_2 inrLeValuation δ S f hf u => by
  have two := S.two
  have st := polynomialIdentity_2 S hf
  have factorialBoundIdentity := factorialBound S hf u
  choose e e1 e2 using fun j => constEqC ((st j).mono fun _ h => h.2.1)
  have : ∀ j, ∃ (addSubgroupInProof_2 : ℕ → Finset colIdentityMemValuationSubring) (repEqZero : ℕ → colIdentityMemValuationSubring → Finset colIdentityMemValuationSubring), ∀ᶠ n in filterInProof_6, addSubgroupInProof (aevalEquivEqMinpoly (matrixDep_2 S n j)) (padicIntIffValuation S n j) (addSubgroupInProof_2 n) (repEqZero n) ∧
      ∀ (G : addSubmonoidInProof AlgebraicClosureCarrier 1) d, G.IsHomogeneous d → ∀ a, (EvalPderivCondition_2 G (aevalEquivEqMinpoly (matrixDep_2 S n j) a).rep → EvalPderivCondition_2 (bind₁ (matrixDep_2 S n j).F G) a.rep) ∧
        (a ∉ addSubgroupInProof_2 n → EvalPderivCondition_2 (bind₁ (matrixDep_2 S n j).F G) a.rep → EvalPderivCondition_2 G (aevalEquivEqMinpoly (matrixDep_2 S n j) a).rep) := fun j =>
    ((st j).mono fun n h => aevalNeIdeal (matrixDep_2 S n j) h.1).choice.imp fun _ h => h.choice
  choose addSubgroupInProof_2 repEqZero ln using this
  have smImpl : ∀ j (T : ℕ → Finset colIdentityMemValuationSubring), (∀ᶠ n in filterInProof_6, (T n).card ≤ 2 * δ ^ 2) → S.N j {a | ∀ᶠ n in filterInProof_6, a.at n ∈ T n} :=
    fun j T h c => ⟨T, (h.and (factorialBoundIdentity j (c * (2 * δ ^ 2)))).mono fun _ a => (Nat.mul_le_mul_left _ a.1).trans a.2, fun _ a => a⟩
  have cr : ∀ j, ∀ᶠ n in filterInProof_6, (addSubgroupInProof_2 j n).card ≤ 2 * δ ^ 2 := fun j => ((ln j).and (st j)).mono fun _ a =>
    a.1.1.cr.trans (Nat.mul_le_mul_left _ a.2.2.1)
  have mono : ∀ j s s', s ⊆ s' → S.N j s' → S.N j s := fun j s s' l h c => (h c).imp fun _ a => ⟨a.1, fun x y => a.2 x (l y)⟩
  have evalDistinct : ∀ j s, S.N j s → S.N (j + 1) (S.φ j '' s) := fun j s h c => by
    obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).image (aevalEquivEqMinpoly (matrixDep_2 S n j)), (a.and (st j)).mono fun n ⟨x, _, y, z, _⟩ => (Nat.mul_le_mul_left _
      Finset.card_image_le).trans (Nat.le_of_mul_le_mul_left (c := δ ^ 2) ?_ (by positivity)), ?_⟩
    · nlinarith [Nat.mul_le_mul_right (S.m n (j + 1)) y, Nat.mul_le_mul_left δ x]
    · rintro _ ⟨x, y, rfl⟩
      exact ((b x y).and (matrixDepIdentity_4 S j x)).mono fun n z => z.2 ▸ Finset.mem_image_of_mem _ z.1
  have hom : ∀ {A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2}, SubfieldWittVectorCondition A → ∀ n j, (bind₁ (S.ι n j) (S.comapIffValuation_2 n A)).IsHomogeneous (S.m n j * A.totalDegree) :=
    fun h n j => (S.isHomogeneousInProof_8 h.2 n).aeval _ (S.degreeOfEqMinpoly n j).hom.1
  have dbImpl : ∀ j A, SubfieldWittVectorCondition A → ∀ᶠ n in filterInProof_6, ∀ a, (EvalPderivCondition_2 (bind₁ (S.ι n (j + 1)) (S.comapIffValuation_2 n A)) (aevalEquivEqMinpoly (matrixDep_2 S n j) a).rep →
      EvalPderivCondition_2 (bind₁ (S.ι n j) (S.comapIffValuation_2 n (f.pull A))) a.rep) ∧ (a ∉ addSubgroupInProof_2 j n → EvalPderivCondition_2 (bind₁ (S.ι n j) (S.comapIffValuation_2 n (f.pull A))) a.rep →
        EvalPderivCondition_2 (bind₁ (S.ι n (j + 1)) (S.comapIffValuation_2 n A)) (aevalEquivEqMinpoly (matrixDep_2 S n j) a).rep) := fun j A h => by
    filter_upwards [ln j, bindDistinct S hf j h.2] with n l ⟨c, c0, k⟩ a
    have := l.2 _ _ (hom h n (j + 1)) a
    rwa [k, mulIff_26 c0] at this
  have ez : ∀ j A, SubfieldWittVectorCondition A → ∀ᶠ n in filterInProof_6, ∀ a, eval (mvPolynomialEqAeval (S.ι n (j + 1)) (aevalEquivEqMinpoly (matrixDep_2 S n j) a).rep) (S.comapIffValuation_2 n A) = 0 →
      eval (mvPolynomialEqAeval (S.ι n j) a.rep) (S.comapIffValuation_2 n (f.pull A)) = 0 := fun j A h => by
    filter_upwards [bindDistinct S hf j h.2] with n ⟨c, c0, k⟩ a z
    obtain ⟨c', c1, y⟩ := cNeRep (matrixDep_2 S n j) a
    have z := (evalIdentity_8 _ _ _).trans z
    rw [y, mvPolynomialIdentity_13 (hom h n (j + 1)), ← ProjectiveDynamics.EncPrimrecCondition.evalIdentity_56, k, map_mul, eval_C] at z
    exact (evalIdentity_8 _ _ _).symm.trans (by simpa [c0, c1] using z)
  have isHomogeneousIdentity : ∀ v {A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2}, SubfieldWittVectorCondition A → SubfieldWittVectorCondition (f.pull^[v] A) := fun v _ h =>
    Function.Iterate.rec SubfieldWittVectorCondition h (fun _ h => (f.pullEqTotalDegree h).1) v
  have aevalLeMul : ∀ j, Tendsto (fun n => S.m n j) filterInProof_6 atTop := fun j => tendsto_atTop.2 (factorialBoundIdentity j)
  refine ⟨e, fun j a z => ?_, fun j a => inlIdentityIff.2 ?_, ⟨fun j => ⟨((e2 j).and (st j)).exists.elim fun _ a => a.1 ▸ a.2.1,
    (e1 j).trans_eq (by rw [hf.1])⟩, fun i => ?_⟩, mono, fun j s s' h h' c => ?_, fun j s => ⟨fun h c => ?_, fun h => mono _ _ _
      (fun b x => ?_) (evalDistinct j _ h)⟩, evalDistinct, fun j => mono _ _ _ (fun a x => by_contra fun y => x ?_)
      (smImpl _ (fun n => (addSubgroupInProof_2 j n).image (aevalEquivEqMinpoly (matrixDep_2 S n j))) ((cr j).mono fun _ => Finset.card_image_le.trans)),
    fun j a a' x y z => filterIff_5.2 ?_, fun j A a x => (primrecGtEncode S).2 (x.mono fun _ => And.left), fun j A B a _ _ => ?_,
    fun j => ⟨_, smImpl j (addSubgroupInProof_2 j) (cr j), fun A h a x => eventually_congr ?_⟩, fun j A B a b r => ?_, fun j H h q => ?_⟩
  · obtain ⟨n, x, y⟩ := ((valuationLePow_4 S j a).and (cardInProof_23 (K := AlgebraicClosureCarrier))).exists
    rw [z] at x
    exact (a.at n).rep_nonzero ((S.degreeOfEqMinpoly n j).nz _ fun i => (congrFun x i).symm.trans y)
  · filter_upwards [valuationLePow_4 S (j + 1) (S.φ j a), matrixDepIdentity_4 S j a, valuationLePow_4 S j a, st j,
      eventually_all.2 fun i => S.aevalEqEval_9 (S.p j a) (f.F i)] with n x y z ⟨_, _, _, c, _, k⟩ w
    obtain ⟨c', -, v⟩ := cNeRep (matrixDep_2 S n j) (a.at n)
    refine ⟨c' ^ S.m n (j + 1) * c, funext fun i => ?_⟩
    rw [x, y, v, Pi.smul_apply, show inlIdentity n (f.eNNRealIdentity (S.p j a)) i = _ from w i, z]
    refine (mvPolynomialIdentity_13 ((S.degreeOfEqMinpoly n (j + 1)).hom.1 i) _ _).trans ?_
    rw [← ProjectiveDynamics.EncPrimrecCondition.evalIdentity_56, k, map_mul, eval_C, evalIdentity_8, ← mul_assoc]; rfl
  · have : ∀ᶠ n in filterInProof_6, δ ^ i * S.m n 0 = (∏ l ∈ Finset.range i, e l) * S.m n i := by
      induction i with
      | zero => exact .of_forall fun _ => rfl
      | succ i ih =>
        filter_upwards [ih, st i, e2 i] with n a b c
        rw [Finset.prod_range_succ, Nat.cast_succ, mul_assoc, ← c, b.2.2.1, mul_left_comm, ← a]; ring
    obtain ⟨n, a, -, -, b⟩ := (this.and (S.subInProof i)).exists
    rw [hf.1]
    exact Nat.le_of_mul_le_mul_right (a.trans_le ((Nat.mul_le_mul_left _ (show S.m n i ≤ δ * S.m n 0 from b)).trans_eq
      (by ring))) (S.degreeOfEqMinpoly n 0).aIdentity
  · obtain ⟨T, a, b⟩ := h (2 * c)
    obtain ⟨T', a', b'⟩ := h' (2 * c)
    exact ⟨fun n => T n ∪ T' n, (a.and a').mono fun n x => (Nat.mul_le_mul_left _ (Finset.card_union_le _ _)).trans
      (by nlinarith [x.1, x.2]), fun x y => y.elim (fun y => (b x y).mono fun _ => Finset.mem_union_left _)
        fun y => (b' x y).mono fun _ => Finset.mem_union_right _⟩
  · obtain ⟨T, a, b⟩ := h (c * δ)
    refine ⟨fun n => (T n).biUnion (repEqZero j n), ?_, fun x y => ?_⟩
    · filter_upwards [a, st j, ln j] with n x ⟨_, _, z, _⟩ l
      refine (Nat.mul_le_mul_left _ (Finset.card_biUnion_le_card_mul _ _ _ fun b _ => l.1.le b)).trans
        (Nat.le_of_mul_le_mul_left (c := δ) ?_ (by omega))
      nlinarith [Nat.mul_le_mul_left (padicIntIffValuation S n j) x]
    · filter_upwards [b _ y, matrixDepIdentity_4 S j x, ln j] with n p q l
      exact Finset.mem_biUnion.2 ⟨_, p, (l.1.mem _ _).2 q.symm⟩
  · obtain ⟨g, hg⟩ := ((ln j).mono fun n l => (l.1.ne (b.at n)).imp fun _ => (l.1.mem _ _).1).choice
    have : S.φ j (g : Germ filterInProof_6 colIdentityMemValuationSubring) = b := (commRingCatIdentity S).2 ((hg.and (germIdentity_2 g)).mono fun n y => (congrArg _ y.2).trans y.1)
    exact ⟨_, Set.mem_preimage.2 (this ▸ x), this⟩
  · rw [← germEqE (T := fun n => repEqZero j n (a.at n)) (((filterInProof_14 y).and ((ln j).and (e2 j))).mono fun n w =>
      (w.2.1.1.eq _ w.1).trans w.2.2)]
    exact congrArg _ (Set.ext fun b => (commRingCatIdentity S).trans (eventually_congr ((ln j).mono fun n l => (l.1.mem _ _).symm)))
  · filter_upwards [(commRingCatIdentity S).1 x, matrixDepIdentity_4 S j a', inlIdentityIff.1 y, valuationLePow_4 S j a, valuationLePow_4 S j a', filterInProof_14 (mt S.aevalIffEval.2 z), pderivIdentity_24 S f,
      st j, hf.2] with n x1 x2Impl ⟨c', y⟩ p p' z evalInProof ⟨e0, _, _, c, c0, k⟩ F
    obtain ⟨b, hb⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 (x1.trans x2Impl).symm
    rw [p, p'] at y
    rw [p, evalInProof] at z
    simp only [F] at z k
    obtain ⟨w, hw⟩ := (aevalDistinct_2 AlgebraicClosureCarrier _ _ _ (S.degreeOfEqMinpoly n j)).2.2.2.2 (toD ((S.d n).f.xIdentity_2.map (S.d n).σ) (by omega)) (toD (matrixDep_2 S n j) e0) _ _ c
      (S.degreeOfEqMinpoly n (j + 1)).hom.1 c0 k _ _ b c' hb.symm y z
    exact (a.at n).mk_rep.symm.trans (((Projectivization.mk_eq_mk_iff' _ _ _ _ _).2 ⟨w, hw.symm⟩).symm.trans (a'.at n).mk_rep)
  · refine (eventually_congr ((S.mulEqVecMulVec A B).mono fun n x => by rw [x, map_mul, mulIffEval])).trans ?_
    rw [Ultrafilter.eventually_or, Ultrafilter.eventually_or, eventually_and, ← primrecGtEncode, ← primrecGtEncode]; rfl
  · filter_upwards [dbImpl j A h, matrixDepIdentity_4 S j a, filterInProof_14 x] with n p q w
    rw [q]; exact ⟨(p _).2 w, (p _).1⟩
  · obtain ⟨s, hs⟩ := existsSubalgebraSubfield S f A B
    obtain ⟨c₀, inrLeValuation⟩ := inrLeValuation s
    have residueEqZero : ∀ v, IsRelPrime (f.pull^[v] A) (f.pull^[v] B) := fun v => by
      induction v with
      | zero => exact r
      | succ v ih => simp only [Function.iterate_succ_apply']; exact (isRelPrimeBind.1 _ _ f).2 _ _ ih
    refine mono _ _ _ (fun x y => (((S.aevalIffEval.1 y.1).and (S.aevalIffEval.1 y.2)).and (valuationLePow_4 S j x)).mono fun n w =>
      w.2 ▸ w.1) (bMembership S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => eval (mvPolynomialEqAeval (S.ι n j) x.rep)
        (S.comapIffValuation_2 n (f.pull^[v] A)) = 0 ∧ eval (mvPolynomialEqAeval (S.ι n j) x.rep) (S.comapIffValuation_2 n (f.pull^[v] B)) = 0) c₀ (fun v j =>
        ((inrLeValuation _ _ _ (fun n => S.degreeOfEqMinpoly n j) (aevalLeMul j) _ (algebraMapIdentity_11 (isHomogeneousIdentity v a)) (hs v).1).1 _ (algebraMapIdentity_11 (isHomogeneousIdentity v b)) (hs v).2
          (isRelPrimeAlgebraMap (residueEqZero v))).mono fun n w => w.imp fun T y => ⟨y.1, fun x z => y.2 x z.1 z.2⟩) (fun v j => ?_) j)
    simp only [Function.iterate_succ_apply']
    exact ((ez j _ (isHomogeneousIdentity v a)).and (ez j _ (isHomogeneousIdentity v b))).mono fun n w x => And.imp (w.1 x) (w.2 x)
  · obtain ⟨s, hs⟩ := existsSubalgebraSubfield S f H H
    obtain ⟨c₀, inrLeValuation⟩ := inrLeValuation s
    have finrankEqSubmodule : ∀ v (A : addSubmonoidInProof S.AlgebraicClosureMvPolynomialCarrier 2), (f.pow v).pull A = f.pull^[v] A := fun v => by
      induction v with
      | zero => exact f.pullEqA
      | succ v ih => exact fun A => (FunctionFieldHeights.EncPrimrecCondition.pullDPosEqPull _ _ A).trans (ih _)
    refine bMembership S hf u (fun j => (ln j).mono fun _ => And.left) (fun v j n x => EvalPderivCondition_2 (bind₁ (S.ι n j)
      (S.comapIffValuation_2 n (f.pull^[v] H))) x.rep) c₀ (fun v j => (inrLeValuation _ _ _ (fun n => S.degreeOfEqMinpoly n j) (aevalLeMul j) _ (algebraMapIdentity_11 (isHomogeneousIdentity v h)) (hs v).1).2
        (squarefreeAlgebraMap (finrankEqSubmodule v H ▸ q v))) (fun v j => ?_) j
    simp only [Function.iterate_succ_apply']
    exact (dbImpl j _ (isHomogeneousIdentity v h)).mono fun n w x => (w x).1

end ProjectiveDynamics.CurveOrbitUltraproduct.U
