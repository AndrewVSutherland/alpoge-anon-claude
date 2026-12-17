import P.PadicFrobeniusMethod.WeightSupportedMatrices.ConnectedComponentInSubsetMulVecSub
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesTop
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MtPass

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix Complex PureShimura.PadicFrobenius PureShimura.PadicFrobenius.FrobeniusMatrices PureShimura.PadicFrobenius.K PureShimura.L Filter Topology
variable {D : Dt} {s : submoduleInProof_7} {E : frameInProof s D} {S : Matrix (Fin D.n) (Fin s.s.N) ℂ} {q : FlipCondition s.s.N ℂ} {x y : MatrixMvPolynomialCondition D.n ℝ}
  {Z Z' a : MatrixMvPolynomialCondition s.s.N ℂ} {Λ : ChevalleyGroups.LtImpl s.l} {U : CoeffConstantZeroCondition D.n} {t : MatrixMvPolynomialCondition D.n ℤ}

theorem negNeZeroLowIdentity (h : SubmoduleCondition s.H s.μ Λ Z) : SubmoduleCondition s.H s.μ Λ (-Z) := fun i e => h i (neg_ne_zero.1 e)
theorem lowIdentity_11 (h : SubmoduleCondition s.H s.μ Λ Z) (k : SubmoduleCondition s.H s.μ Λ Z') : SubmoduleCondition s.H s.μ Λ (Z + Z') :=
  submoduleInProof_32.add (H := s.H) (S := {v | v ⬝ᵥ s.μ = -1 ∧ v ∈ Λ}) h k
theorem submoduleAddMemMem (h : submoduleAddSubmonoid s.H Λ q) (k : a ∈ continuousLinearMapProj_3 s Λ) : q *ᵥ a ∈ continuousLinearMapProj_3 s Λ := 
  show submoduleInProof_32 s.H Λ (q *ᵥ a) from h.valuationStrictBound (show submoduleInProof_32 s.H Λ a from k) fun _ b _ c => Λ.add_mem b c
theorem matrixInProof_890 (k : a ∈ continuousLinearMapProj_3 s Λ) : SubmoduleCondition s.H s.μ Λ (matrixInProof_40 s.H s.μ ℂ *ᵥ a) :=
  matrixMulVecDiagonal (by rw [mulVec_mulVec, weightProjectionIdempotent]) (submoduleAddMemMem (diagonalInProof_2 Λ.zero_mem _) k)
theorem matrixMembership_21 : Tn s Λ a ↔ ∀ Z, SubmoduleCondition s.H s.μ Λ Z → matrixInProof_40 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ a ∈ continuousLinearMapProj_3 s Λ :=
  forall₂_congr fun Z _ => forall_congr' fun i => by
    rw [matrixInProof_40, mulVec_diagonal]; split_ifs with h <;> simp [h]
theorem matrixMembershipSmul (h : DerivationSubmoduleDiagonalCondition s.H Λ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) (k : Tn s Λ a) : Tn s Λ (q *ᵥ a) := matrixMembership_21.2 fun Z l i n => by
  by_contra c
  obtain ⟨P, e⟩ := (((AddSubmonoidSubmoduleCarrier.idImpl.smul (-1)).ex (.const (q *ᵥ a))).natDegreeNeEval (matrixInProof_40 s.H s.μ ℂ)).ev i
  simp only [neg_one_smul] at e
  refine n ((e Z).symm.trans (one_smul ℂ Z ▸ congrFun ((AnalyticOnNhd.eval_linearMap (LinearMap.toSpanSingleton ℂ _ Z)
    P).eq_of_eventuallyEq analyticOnNhd_const (Eventually.mono (nhdsWithin_univ (0 : ℂ) ▸ isUnitInProof_45
      (g := fun z : ℂ => ex s.H (-(z • Z)) * q) ((continuousInProof_26.comp (by fun_prop)).mul continuous_const).continuousWithinAt (by
        simpa only [zero_smul, neg_zero, valueNeZero_15, one_mul] using (valuationLtOne s).isUnitInProof_14 h f)) fun z u => (e (z • Z)).trans ?_)) 1))
  have b := addMemIsUnitNonsingInvIff ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity (rightNeZeroOfMulMatrixIff l z))) h
  obtain ⟨W, ⟨w, g⟩, -⟩ := (valuationLtOne s).factorialBound b u
  have := matrixInProof_890 (submoduleAddMemMem (addMemIsUnitNonsingInvIff b ((valuationLtOne s).submoduleIsUnitIffIsUnitDet w)).2 (matrixMembership_21.1 k W w))
  rw [mulVec_mulVec, mulVec_mulVec, ((valuationLtOne s).matrixIff_14.1 g).1, mulVec_mulVec, mul_assoc, mul_assoc, (mulEqOne_44 (powEqZero_12 w)).2, mul_one,
    ← mulVec_mulVec, ← mulVec_mulVec] at this
  exact by_contra fun n => c (this i n).2
theorem zIdentity_61 (p : matrixInProof_9 s E Z x) (p' : matrixInProof_9 s E Z' x) (l : SubmoduleCondition s.H s.μ ⊤ Z) (l' : SubmoduleCondition s.H s.μ ⊤ Z') : Z = Z' := by
  obtain ⟨q, -, f, e⟩ := lieEqMul (matrixIff_9.2 p) (matrixIff_9.2 p')
  obtain ⟨-, ⟨S, h⟩, -⟩ := matrixMvPolynomial_5.1 (matrixIff_9.2 p)
  have := (valuationLtOne s).matrixEqZero_33 f
  have k : (q * (ex s.H (-Z) * E) : Matrix _ _ ℂ) = ex s.H (-Z' + Z) * (ex s.H (-Z) * E) := e.symm.trans (by
    rw [← Matrix.mul_assoc, ← (valuationLtOne s).addEqMul (lowIdentity_11 (negNeZeroLowIdentity l') l) (negNeZeroLowIdentity l), add_neg_cancel_right])
  rwa [← h.mvPolynomialSubring (valuationLtOne s).h, mulVec_mulVec _ q, k, ← mulVec_mulVec, h.mvPolynomialSubring, (valuationLtOne s).addIdentity_65 (lowIdentity_11 (negNeZeroLowIdentity l') l), mulVec_add, (valuationLtOne s).matrixEqZero_42, zero_add, matrixEqZ (lowIdentity_11 (negNeZeroLowIdentity l') l),
    neg_add_eq_zero, eq_comm] at this
theorem submoduleEqIntegralBound : Submodule.span ℂ (comapIdentity '' (submoduleInProof_2 U : Set (MatrixMvPolynomialCondition D.n ℝ))) = integralBound U := le_antisymm (Submodule.span_le.2
  (Set.image_subset_iff.2 fun _ a => toCMemIntegralBound.2 fun φ => toRMemSubmodule.1 a (φ ∘ₗ ofRealAm.toLinearMap.restrictScalars ℚ)))
  (Submodule.span_mono (Set.image_subset_iff.2 fun _ a => ⟨_, submoduleMembership a, rfl⟩))
theorem vMembership_17 (G : GeneralPositionImpl D U t y) {v : MatrixMvPolynomialCondition D.n ℂ} (m : v ∈ integralBound U) : v ∈ subInProof_11 D U t y := by
  have k : ∀ (b : MatrixMvPolynomialCondition D.n ℝ) (W : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ)), (∀ u ∈ U, comapIdentity (ad D.L ℝ b *ᵥ isAdicCompleteIdeal u) ∈ W) → ∀ v ∈ integralBound U,
      ad D.L ℂ (comapIdentity b) *ᵥ v ∈ W := fun b W h v m => (Submodule.span_le (p := W.comap (ad D.L ℂ (comapIdentity b)).mulVecLin)).2
    (Set.image_subset_iff.2 fun u a => by
      rw [Set.mem_preimage, SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, comapIdentityEqOfRealHom, ← comapIdentityEqOfReal]; exact h u a) m
  refine ⟨(congrArg (ad D.L ℂ · *ᵥ v) (funext fun i => by simp [comapIdentity, isAdicCompleteIdeal, zeroLocusGt])).trans (k (isAdicCompleteIdeal (zeroLocusGt t)) ⊥ (fun u a => by
    rw [matrixIdentityMapNegEq_2, G.2.2.1 u a]; exact funext fun i => by simp [comapIdentity, isAdicCompleteIdeal]) v m), fun x n => ?_⟩
  have := k x _ fun u a => submoduleEqIntegralBound.le (Submodule.subset_span ⟨_, (subAddCancelAddMulVec (submoduleSpanInduction G.1) n).2.2 u a, rfl⟩)
  rw [submoduleEqIntegralBound, MonodromyFramework.AlgImpl.ofRealIdentity_9]
  exact Submodule.smul_mem _ _ (sub_mem (Submodule.smul_mem _ _ (this v m)) (this _ (this v m)))
theorem iffLinearMapRange (p : matrixInProof_9 s E 0 x) (v : MatrixMvPolynomialCondition D.n ℂ) : matrixInProof_40 s.H s.μ ℂ *ᵥ E *ᵥ D.pm x *ᵥ v = matrixInProof_40 s.H s.μ ℂ *ᵥ E *ᵥ v ∧
    (matrixInProof_40 s.H s.μ ℂ *ᵥ E *ᵥ v = 0 → D.pm x *ᵥ v = 0) := by
  obtain ⟨m, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  obtain ⟨a, b⟩ := (lamIff (h.cbImpl m)).1 u
  rw [← matrixIdentity_497.2.1, mulIff_30, matrixIdentity_497.2.2] at a
  refine ⟨by rw [comapIdentityIdentity_5, (h.ofRealIdentity_18 _ _).2, mulVec_mulVec, b], fun e => (smul_eq_zero.1 ((MonodromyFramework.AlgImpl.mulVecSmulMulVecSubEq
    (connectedComponentIn_subset _ _ m) v).symm.trans ((h.ker _).1 ?_ x m))).resolve_left (neg_ne_zero.2 I_ne_zero)⟩
  rw [comapIdentityIdentity_5, (h.ofRealIdentity_18 _ _).2, ← a, ← mulVec_mulVec, e, mulVec_zero]
theorem aevalNeElim (A : GeneralPositionMatrixCondition_2 s U t y Λ E) (l : SubmoduleCondition s.H s.μ Λ Z) (p : matrixInProof_9 s E Z x) (n : x ∈ D.submoduleSubmodule U y) (b : MatrixMvPolynomialCondition D.n ℂ) :
    D.pm x *ᵥ b ∈ integralBound U ↔ matrixInProof_40 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ E *ᵥ b ∈ continuousLinearMapProj_3 s Λ := by
  have k := iffLinearMapRange (matrixIff_9.2 p)
  simp only [← mulVec_mulVec] at k
  refine ⟨fun c i e => (matrixInProof_890 (submoduleAddMemMem ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity l)).2 (A.2.2.le ⟨_, vMembership_17 A.1 c, rfl⟩)) i (by
    rwa [(k b).1])).2, fun c => ?_⟩
  obtain ⟨b', g, e⟩ := A.2.2.ge (submoduleAddMemMem ((valuationLtOne s).submoduleIsUnitIffIsUnitDet l).2 c)
  rw [sub_eq_zero.1 ((mulVec_sub _ _ _).symm.trans ((k (b - b')).2 (by
    rw [mulVec_sub, mulVec_sub, mulVec_sub, e, mulVec_mulVec _ (ex s.H (-Z)) (ex s.H Z), (valuationLtOne s).unfoldExpNegEq l, one_mulVec,
      mulVec_mulVec _ (matrixInProof_40 _ _ _) (matrixInProof_40 _ _ _), weightProjectionIdempotent, sub_self])))]
  exact submoduleEqIntegralBound.le (g.2 x n)
theorem matrixSubset (A : GeneralPositionMatrixCondition_2 s U t y Λ E) (h : DerivationSubmoduleDiagonalCondition s.H Λ q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) : GeneralPositionMatrixCondition_2 s U t y Λ (q * E) :=
  ⟨A.1, matrixInProof_249 A.2.1 h.1 f, Set.Subset.antisymm (Set.forall_mem_image.2 fun b m => mulVec_mulVec b q E ▸
    submoduleAddMemMem h.2 (A.2.2.le ⟨b, m, rfl⟩)) fun a m => (A.2.2.ge (submoduleAddMemMem (isAlgebraicValuation h).2 m)).imp fun b e => ⟨e.1, by
      rw [← mulVec_mulVec, e.2, mulVec_mulVec, mul_nonsing_inv _ (analyticAtGtDet h), one_mulVec]⟩⟩
theorem oneLtLog (p : matrixInProof_9 s E 0 y) : ∃ n, SubmoduleCondition s.H (-s.μ) ⊤ n ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ (ex s.H n) ∧ ex s.H n *ᵥ coeffEqF s = E *ᵥ comapIdentity y ∧
    n = -I • (coeffEqF s - E *ᵥ comapIdentity y) := by
  have u := (matrixMvPolynomial_5.1 p).2.2
  have l : SubmoduleCondition s.H (-s.μ) ⊤ (-I • (coeffEqF s - E *ᵥ comapIdentity y)) := fun i e => matrixMulVecDiagonal (Λ := ⊤) (cardLeMinpoly.1 u) (fun _ _ => trivial) i
    (right_ne_zero_of_mul e)
  have e : ex s.H (-I • (coeffEqF s - E *ᵥ comapIdentity y)) *ᵥ coeffEqF s = E *ᵥ comapIdentity y := by
    have w := u.wt matrixIdentity_497.1
    generalize coeffEqF s = c at w ⊢
    rw [homogeneousComponentEqBind, smul_mulVec] at w
    have w' : ad s.H.L ℂ (-I • (c - E *ᵥ comapIdentity y)) *ᵥ c = -(c - E *ᵥ comapIdentity y) := by
      rw [mulVecDotProductEq, mulVec_smul, neg_smul, neg_neg, w]
    rw [ex, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, w', mulVec_neg, matrixMapSmulEq, smul_mulVec,
      valueEqZero_5, smul_zero, neg_zero, smul_zero, add_zero, neg_sub, add_sub_cancel]
  have a := (valuationLtOne s).existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet l
  exact ⟨_, l, (mvPolynomialIff_10 a.1.2 (mul_nonsing_inv _ (analyticAtGtDet a))).2 (e.symm ▸ u), e, rfl⟩
theorem chartImpl (ch : N.EqvSymCondition) (p : matrixInProof_9 s E 0 y) (e : E *ᵥ comapIdentity y = coeffEqF s) (m : x ∈ D.X) :
    SubmoduleCondition s.H s.μ ⊤ (E *ᵥ D.co y x) ∧ matrixInProof_9 s E (E *ᵥ D.co y x) x := by
  obtain ⟨k, ⟨S, h⟩, u⟩ := matrixMvPolynomial_5.1 p
  obtain ⟨c1, c2, -⟩ := ((ch D).1 y k).2 x m
  have l : SubmoduleCondition s.H s.μ ⊤ (E *ᵥ D.co y x) := matrixMulVecDiagonal (by
    rw [← matrixIdentity_497.2.2, ← e, ← (h.ofRealIdentity_18 _ _).2, ← comapIdentityIdentity_5, c1]) fun _ _ => trivial
  refine ⟨l, (h.expOfReal u k (mulEqOne_44 (powEqZero_12 l)).1 (mulEqOne_44 (powEqZero_12 l)).2).2 ?_⟩
  rw [N.ComapIdentitySubmoduleCondition, mvPolynomialEqF, h.starIdentity_2 k, sub_self, add_zero, show S *ᵥ _ = D.e2 (D.co y x) *ᵥ S *ᵥ E *ᵥ comapIdentity y by
    simp only [ex, Dt.e2, Ring.inverse_eq_inv', add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h.as,
      mulVec_add, mulVec_smul], h.starIdentity_2 k]
  exact c2
theorem existsNumberFieldFinrank (ch : N.EqvSymCondition) (addBound_3 : F.LieSubmoduleCondition) (A : GeneralPositionMatrixCondition_2 s U t y Λ E) : ∃ k, DerivationSubmoduleDiagonalCondition s.H Λ k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ k ∧ (k * E) *ᵥ comapIdentity y = coeffEqF s ∧
    ∀ x ∈ D.X, x ∈ D.submoduleSubmodule U y ↔ SubmoduleCondition s.H s.μ Λ ((k * E) *ᵥ D.co y x) := by
  obtain ⟨n, l, f, e, d⟩ := oneLtLog A.2.1
  have n1 : submoduleInProof_32 s.H Λ (valuationLtOne s).h := fun i b => (show s.H.wt i = 0 from (valuationLtOne s).submoduleInProof_174 i b) ▸ Λ.zero_mem
  have n2Impl : submoduleInProof_32 s.H Λ (E *ᵥ comapIdentity y) := A.2.2.le ⟨_, vMembership_17 A.1 (submoduleEqIntegralBound.le (Submodule.subset_span ⟨y, A.1.1.2.2, rfl⟩)), rfl⟩
  have toNNRealSubmodule : submoduleInProof_32 s.H Λ n := by rw [d, sub_eq_add_neg]; exact ((n1.smul I).add n2Impl.existsCharZeroIsAlgClosed).smul _
  have a := (valuationLtOne s).existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet (Λ := Λ) fun i b => ⟨(l i b).1, toNNRealSubmodule i b⟩
  have B := matrixSubset A (isAlgebraicValuation a) (insertDistinct f (analyticAtGtDet a))
  have c : ((ex s.H n)⁻¹ * E) *ᵥ comapIdentity y = coeffEqF s := by
    rw [← mulVec_mulVec, ← e, mulVec_mulVec, nonsing_inv_mul _ (analyticAtGtDet a), one_mulVec]
  refine ⟨_, isAlgebraicValuation a, insertDistinct f (analyticAtGtDet a), c, fun x m => ?_⟩
  have c1 := (((ch D).1 y B.2.1.1).2 x m).1
  have w := aevalNeElim B (Z := 0) (fun _ e => (e rfl).elim) B.2.1 ⟨B.2.1.1, by simp⟩ (D.co y x)
  rw [c1, neg_zero, valueNeZero_15, one_mulVec, matrixEqZ (chartImpl ch B.2.1 c m).1] at w
  rw [(addBound_3 D U y (submoduleSpanInduction A.1.1)).2.2.2.2.2.1 x m]
  exact ⟨fun b i e => ⟨((chartImpl ch B.2.1 c m).1 i e).1, w.1 b.1 i e⟩, fun b => ⟨w.2 fun i e => (b i e).2, _, c1⟩⟩
variable (s Λ) in
def sublatticeSub_2 : Submodule ℂ (MatrixMvPolynomialCondition s.s.N ℂ) := Pi.spanSubset ℂ {i | s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ}
theorem sublatticeSubIff : Z ∈ sublatticeSub_2 s Λ ↔ SubmoduleCondition s.H s.μ Λ Z := Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)

theorem addBoundMatrixSubset (ch : N.EqvSymCondition) (addBound_3 : F.LieSubmoduleCondition) (colIdentity : PolynomialMvPowerSeriesCondition) : FrameSubmoduleSubmoduleCondition := fun D s U t y Λ E A => by
  obtain ⟨k, a, f, c, w⟩ := existsNumberFieldFinrank ch addBound_3 A
  have B := matrixSubset A a f
  have o := submoduleSpanInduction A.1.1
  have m := A.2.1.1
  refine ⟨?_, ?_, ((isUnitInProof_45 (g := fun x => ex s.H (-((k * E) *ᵥ D.co y x)) * k) ((((continuousInProof_26.comp (continuous_const.matrix_mulVec
    continuous_id).neg).mul continuous_const).continuousAt.comp_continuousWithinAt ((((ch D).1 y m).1 y m).mono
      fun _ h => h.1))) ?_).and self_mem_nhdsWithin).mono fun x b => oneLeValuation (addMemIsUnitNonsingInvIff ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity ((w x b.2.1).1 b.2))) a)
        b.1 (by rw [Matrix.mul_assoc]; exact matrixIff_9.2 (chartImpl ch B.2.1 c b.2.1).2)⟩
  · obtain ⟨γ, g, h⟩ := colIdentity D s E y A.2.1 Λ 0 U y o fun Z v l b => (subalgebraInProof_154 (E := k * E) (isAlgebraicValuation a) (insertDistinct f (analyticAtGtDet a)) Z v l (by
      rwa [nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet a)])).mono fun z ⟨W, d, e⟩ => ⟨1, one_mem _, _, (w _ e.1).2
        (zIdentity_61 e (chartImpl ch B.2.1 c e.1).2 (matrixIffMatrix d) (chartImpl ch B.2.1 c e.1).1 ▸ d), (AutomorphicForms.P.arithmeticActionEqEval _).symm⟩
    obtain rfl : γ = 1 := Units.ext (Matrix.ext fun i j => sub_eq_zero.1 (zero_dvd_iff.1 ((subMembershipIff.1 g).2 i j)))
    simpa only [AutomorphicForms.P.arithmeticActionEqEval, Set.image_id'] using h
  · have z := aevalNeElim A (Z := 0) (fun _ e => (e rfl).elim) A.2.1 ⟨m, by simp⟩
    simp only [neg_zero, valueNeZero_15, one_mulVec] at z
    rw [← (addBound_3 D U y o).2.2.2.2.2.2.1, show matrixIdentity_10 s Λ = Module.finrank ℂ (sublatticeSub_2 s Λ) from Pi.dim_spanSubset.symm]
    refine (LinearEquiv.ofBijective (((matrixInProof_40 s.H s.μ ℂ).mulVecLin ∘ₗ E.mulVecLin).restrict (p := D.slice U y) (q := sublatticeSub_2 s Λ)
      fun v b => sublatticeSubIff.2 (matrixInProof_890 (A.2.2.le ⟨v, vMembership_17 A.1 b.1, rfl⟩))) ⟨(injective_iff_map_eq_zero _).2 ?_,
        fun ⟨Z, l⟩ => ?_⟩).finrank_eq.symm
    · rintro ⟨_, b, v, rfl⟩ e
      exact Subtype.ext ((iffLinearMapRange A.2.1 v).2 ((iffLinearMapRange A.2.1 v).1.symm.trans (congrArg Subtype.val e)))
    obtain ⟨b, g, rfl⟩ := A.2.2.ge fun i e => (sublatticeSubIff.1 l i e).2
    exact ⟨⟨_, submoduleEqIntegralBound.le (g.2 y ⟨m, by simp⟩), b, rfl⟩, Subtype.ext ((iffLinearMapRange A.2.1 b).1.trans (matrixEqZ (sublatticeSubIff.1 l)))⟩
  simpa only [zIdentity_61 (chartImpl ch B.2.1 c m).2 B.2.1 (chartImpl ch B.2.1 c m).1 fun _ e => (e rfl).elim, neg_zero, valueNeZero_15, one_mul]
    using (valuationLtOne s).isUnitInProof_14 a f

theorem addBoundMatrixSubset_2 (ch : N.EqvSymCondition) (addBound_3 : F.LieSubmoduleCondition) : FrameSubmoduleCondition_2 := fun D s U t y Λ E A a => by
  obtain ⟨k, b, f, c, w⟩ := existsNumberFieldFinrank ch addBound_3 A
  have B := matrixSubset A b f
  obtain ⟨-, ⟨S, h⟩, -⟩ := matrixMvPolynomial_5.1 A.2.1
  refine ⟨fun m => ⟨?_, fun Z l i _ => submoduleAddMemMem ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity l)).2 m i⟩, fun ⟨e, n⟩ => A.2.2.le
    ⟨S *ᵥ a, ⟨by rw [h.as, e, mulVec_zero], fun x m => submoduleEqIntegralBound.ge ((aevalNeElim B ((w x m.1).1 m) (chartImpl ch B.2.1 c m.1).2 m _).2 ?_)⟩,
      h.mvPolynomialSubring a⟩⟩
  · obtain ⟨v, g, rfl⟩ := A.2.2.ge m
    rw [← h.singleIdentity, g.1, mulVec_zero]
  rw [← mulVec_mulVec (S *ᵥ a), h.mvPolynomialSubring]
  exact matrixMembership_21.1 (matrixMembershipSmul b f n) _ ((w x m.1).1 m)
theorem AddSubmonoidSubmoduleCarrier.det {N n : ℕ} {ι : Type} {M : MatrixMvPolynomialCondition N ℂ → ι → FlipCondition n ℂ} (h : ∀ i a, AddSubmonoidSubmoduleCarrier (M · i a)) : AddSubmonoidSubmoduleCarrier fun Z i => (M Z i).det := fun i =>
  (congrArg (· ∈ _) (funext fun Z => by simp only [det_apply', Finset.sum_apply, Pi.mul_apply, Finset.prod_apply]; rfl)).mp
    (sum_mem fun (σ : Equiv.Perm (Fin n)) (_ : σ ∈ Finset.univ) => mul_mem (intCast_mem _ (Equiv.Perm.sign σ))
      (prod_mem fun a (_ : a ∈ Finset.univ) => h i (σ a) a))
theorem adjugateIdentity_2 (l : SubmoduleCondition s.H s.μ Λ Z) : (renameEqCoeff s.H s.μ (q * ex s.H (-Z))).adjugate *ᵥ matrixInProof_40 s.H s.μ ℂ *ᵥ (q * ex s.H (-Z)) *ᵥ (valuationLtOne s).h =
    (renameEqCoeff s.H s.μ q).adjugate *ᵥ matrixInProof_40 s.H s.μ ℂ *ᵥ q *ᵥ (valuationLtOne s).h + (renameEqCoeff s.H s.μ q).det • -Z := by
  rw [renameEqCoeff, mul_assoc, mul_assoc, (valuationLtOne s).coeffMembershipIdentity_5 (negNeZeroLowIdentity l), ← mul_assoc, ← renameEqCoeff, ← mulVec_mulVec, (valuationLtOne s).addIdentity_65 (negNeZeroLowIdentity l),
    mulVec_add, mulVec_add, mulVec_add, ← congrArg (q *ᵥ ·) (matrixEqZ (negNeZeroLowIdentity l)), mulVec_mulVec (-Z), mulVec_mulVec (-Z),
    ← mul_assoc, ← matrixIdentity_465.1, ← mulVec_mulVec (-Z), matrixEqZ (negNeZeroLowIdentity l), mulVec_mulVec (-Z), adjugate_mul, smul_mulVec, one_mulVec]
theorem submoduleSpanSubset : SubmoduleLieCondition := by
  intro s Λ q T a hT totalDegreeIffEval b m
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℂ (MatrixMvPolynomialCondition s.s.N ℂ), ∀ z, z ∈ continuousLinearMapProj_3 s Λ ↔ z ∈ W := ⟨Pi.spanSubset ℂ {i | s.H.wt i ∈ Λ}, fun _ =>
    (Pi.mem_spanSubset_iff.trans (forall_congr' fun _ => not_imp_comm)).symm⟩
  have lw : ∀ Z, SubmoduleCondition s.H s.μ Λ Z → Z ∈ W := fun Z l => (hW Z).1 fun i e => (l i e).2
  have morSubalgebraEndGt : ∀ F, AddSubmonoidSubmoduleCarrier F → (∀ Z ∈ T, F Z ∈ W) → ∀ Z, SubmoduleCondition s.H s.μ Λ Z → F Z ∈ W := fun F f k Z l => (hW _).1 fun i n => by
    obtain ⟨P, e⟩ := f.ev i
    exact by_contra fun c => n ((e Z).symm.trans (totalDegreeIffEval P (fun Z t => (e Z).trans (by_contra fun n =>
      c ((hW _).2 (k Z t) i n))) Z l))
  have A : DerivationSubmoduleDiagonalCondition s.H ⊤ q := ⟨a, fun _ _ _ => trivial⟩
  have evalIdentity_4 : ∀ v, AddSubmonoidSubmoduleCarrier fun Z => matrixInProof_40 s.H s.μ ℂ *ᵥ ex s.H (-Z) *ᵥ v := fun v => by
    simpa only [neg_one_smul] using ((AddSubmonoidSubmoduleCarrier.idImpl.smul (-1)).ex (.const v)).natDegreeNeEval (matrixInProof_40 s.H s.μ ℂ)
  replace hT : ∀ Z ∈ T, SubmoduleCondition s.H s.μ Λ Z ∧ ∃ Z' F, SubmoduleCondition s.H s.μ Λ Z' ∧ DerivationSubmoduleDiagonalCondition s.H ⊤ F ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ F ∧
      ex s.H (-Z) * q⁻¹ = F * ex s.H (-Z') := fun Z t => by
    obtain ⟨l, Z', l', f⟩ := hT Z t
    have c := addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (matrixIffMatrix (negNeZeroLowIdentity l'))) A) ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (matrixIffMatrix l))
    exact ⟨l, Z', _, l', isAlgebraicValuation c, insertDistinct f (analyticAtGtDet c), by
      rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv (mulEqOne_44 (powEqZero_12 l)).2, mul_assoc,
        nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity l')))]⟩
  have s1 := morSubalgebraEndGt (fun Z => (renameEqCoeff s.H s.μ (ex s.H (-Z) * q⁻¹)).adjugate *ᵥ matrixInProof_40 s.H s.μ ℂ *ᵥ (ex s.H (-Z) * q⁻¹) *ᵥ (valuationLtOne s).h) (by
    simp only [← cramer_eq_adjugate_mulVec, ← mulVec_mulVec]
    refine AddSubmonoidSubmoduleCarrier.det (M := fun Z i => updateCol _ i _) fun i c j => ?_
    simp only [updateCol_apply]
    split_ifs
    · exact evalIdentity_4 _ c
    · refine (congrArg (· ∈ _) (funext fun Z => ?_)).mp (((evalIdentity_4 (q⁻¹ *ᵥ matrixInProof_40 s.H s.μ ℂ *ᵥ Pi.single j 1)).add
        (.const ((1 - matrixInProof_40 s.H s.μ ℂ) *ᵥ Pi.single j 1))) c)
      simp only [mulVec_mulVec, ← add_mulVec]
      simp only [mulVec_single_one, renameEqCoeff, mul_assoc, col_apply]) fun Z t => by
    obtain ⟨-, Z', F, l, -, f, e⟩ := hT Z t
    simp only [e, adjugateIdentity_2 l, (valuationLtOne s).matrixEqZero_33 f, mulVec_zero, zero_add]
    exact W.smul_mem _ (neg_mem (lw _ l))
  refine matrixMembership_21.2 fun Z l => (hW _).2 (morSubalgebraEndGt _ (evalIdentity_4 b) (fun Z t => ?_) Z l)
  obtain ⟨l, Z', F, l', c, f, e⟩ := hT Z t
  have u := (isUnit_iff_isUnit_det _).1 ((valuationLtOne s).isUnitInProof_14 c f)
  have fpImpl : ∀ v, matrixInProof_40 s.H s.μ ℂ *ᵥ F *ᵥ matrixInProof_40 s.H s.μ ℂ *ᵥ v = matrixInProof_40 s.H s.μ ℂ *ᵥ F *ᵥ v := fun v => by
    rw [mulVec_mulVec, mulVec_mulVec, ((valuationLtOne s).matrixIff_14.1 f).1, mulVec_mulVec]
  have s2 : ∀ V, SubmoduleCondition s.H s.μ Λ V → (renameEqCoeff s.H s.μ F).adjugate *ᵥ V ∈ W := fun V k => by
    have d : matrixInProof_40 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V *ᵥ F *ᵥ (valuationLtOne s).h = V := by
      obtain ⟨X, rfl⟩ := mulVec_surjective_iff_isUnit.2 c.1.1 V
      rw [← MvPolynomialIsHomogeneousCondition.colIdentity c.1.2, ← fpImpl, mulVecDotProductEq, TwoFamGenSymData.submoduleMvPolynomialEq, show matrixInProof_40 s.H s.μ ℂ *ᵥ -(arithmeticInProof_3 s.H s.μ ℂ *ᵥ X) = matrixInProof_40 s.H s.μ ℂ *ᵥ X from
        funext fun i => by
        simp only [matrixInProof_40, arithmeticInProof_3, mulVec_diagonal, Pi.neg_apply]; split_ifs with h <;> simp [h], fpImpl, matrixEqZ k]
    have := W.closed_of_finiteDimensional.mem_of_tendsto (b := 𝓝[≠] (0 : ℂ)) ((show Continuous fun z : ℂ =>
      (renameEqCoeff s.H s.μ (ex s.H (z • V) * F)).adjugate *ᵥ (V + z • (2 : ℂ)⁻¹ • matrixInProof_40 s.H s.μ ℂ *ᵥ ad s.H.L ℂ V ^ 2 *ᵥ F *ᵥ (valuationLtOne s).h) by
        have := continuousInProof_26 (s := s)
        unfold renameEqCoeff; fun_prop).continuousWithinAt (x := 0)) (eventually_nhdsWithin_of_forall fun z n => by
      have := s1 _ (negNeZeroLowIdentity (lowIdentity_11 (rightNeZeroOfMulMatrixIff k z) (negNeZeroLowIdentity l)))
      simp only [neg_neg, (valuationLtOne s).addEqMul (rightNeZeroOfMulMatrixIff k z) (negNeZeroLowIdentity l), mul_assoc, e] at this
      rw [← mul_assoc, adjugateIdentity_2 l', W.add_mem_iff_left (W.smul_mem _ (neg_mem (lw _ l')))] at this
      refine (W.smul_mem_iff n).1 ((congrArg (· ∈ W) ((congrArg _ ?_).trans (mulVec_smul _ _ _))).mp this)
      simp only [← mulVec_mulVec, ex, Ring.inverse_eq_inv', matrixMapSmulEq, smul_pow, add_mulVec, one_mulVec, smul_mulVec,
        mulVec_add, mulVec_smul, (valuationLtOne s).matrixEqZero_33 f, d]
      module)
    simpa only [zero_smul, valueNeZero_15, one_mul, add_zero, SetLike.mem_coe] using this
  obtain ⟨v, n, k⟩ := (Submodule.eq_of_le_of_finrank_eq (Submodule.map_le_iff_le_comap.2 fun v n => by
      have g := matrixInProof_890 ((hW v).2 n)
      rw [Submodule.mem_comap, mulVecLin_apply, ← add_sub_cancel (matrixInProof_40 s.H s.μ ℂ *ᵥ v) v, mulVec_add, ← show renameEqCoeff s.H s.μ F *ᵥ
        (v - matrixInProof_40 s.H s.μ ℂ *ᵥ v) = v - matrixInProof_40 s.H s.μ ℂ *ᵥ v by
          simp only [renameEqCoeff, add_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_sub, matrixEqZ g]; abel,
        mulVec_mulVec (_ - _), adjugate_mul, smul_mulVec, one_mulVec]
      exact add_mem (s2 _ g) (W.smul_mem _ (sub_mem n (lw _ g))))
    (Submodule.equivMapOfInjective (renameEqCoeff s.H s.μ F).adjugate.mulVecLin (mulVec_injective_iff_isUnit.2
      ((isUnit_iff_isUnit_det _).2 (by rw [det_adjugate]; exact u.pow _))) W).finrank_eq.symm).ge
    ((hW _).1 (submoduleAddMemMem ((valuationLtOne s).submoduleIsUnitIffIsUnitDet (negNeZeroLowIdentity l')).2 m))
  rw [← nonsing_inv_mul_cancel_right q (ex s.H (-Z)) (analyticAtGtDet A), e, ← mulVec_mulVec, ← mulVec_mulVec, ← k, ← fpImpl, mulVec_mulVec,
    mulVec_mulVec, ← matrixIdentity_465.2, mulVecLin_apply, mulVec_mulVec, mul_assoc, mul_adjugate, mul_smul_comm, mul_one, smul_mulVec]
  exact W.smul_mem _ (lw _ (matrixInProof_890 ((hW v).2 n)))

variable {C : D.BaseBaseIsAlgebraicYData} {p : ℕ} [Fact p.Prime] {e : padicAlgCl D C p} {P : Pt e}
theorem matrixEqMul_66 {c x h} (a : PresentedInChartBy P c x h) : ∃ E, matrixInProof_9 e.tosubmoduleInProof_7 E 0 P.y ∧ P.E = h * E := by
  obtain ⟨-, -, Q, ⟨d, -, α, k, b, -, g⟩, -, E, o, f⟩ := a
  obtain ⟨⟨i, m, -⟩, r, -⟩ := c.fr _ _ _ o
  have := matrixInProof_273 (s := e.tosubmoduleInProof_7) (E' := E * matrixInProof_3.idealEqFinrank α) ⟨m, by rwa [neg_zero, valueNeZero_15, Matrix.one_mul]⟩ (addIff k) (by
    rw [Matrix.mul_assoc, ← K.castEqMatrix, mulEqOne_3 k, K.singleIdentity_4, Matrix.mul_one])
  rw [b, ← mulIdentity_6, mulEqOne_2 k, adjoinIff] at this
  exact ⟨_, this, by rw [← g, f, Matrix.mul_assoc]⟩
theorem matrixAevalIdentity {b γ} {Λ : ChevalleyGroups.LtImpl e.l} (B : BsImpl P b γ) (G : GeneralPositionImpl D U t P.y) (A : MvPolynomialTotalDegreeCondition_22 U t Λ P) : GeneralPositionMatrixCondition_2 e.tosubmoduleInProof_7 U t P.y Λ P.E := by
  obtain ⟨h, -, -, f, m, c, x, a, -⟩ := B.2.1
  obtain ⟨E, o, r⟩ := matrixEqMul_66 a
  exact ⟨G, r ▸ matrixInProof_249 o (aevalIdentity_7 (Λ := ⊤) ⟨(intermediateFieldIff e.hH.1 _).lieInProof_4 m, fun _ _ _ => trivial⟩ _).1 (kerRange f _), A⟩
theorem addBoundSel : SubalgebraFConditionCondition := fun _ _ gt addBound_2 matrixIdentityEqToP oneLtValuation D C g selImpl => by
  obtain ⟨c₁, h, h₁⟩ := addBound_2 D C g selImpl
  obtain ⟨c₂, -, h₂⟩ := matrixIdentityEqToP D C g selImpl
  obtain ⟨c₃, -, h₃⟩ := oneLtValuation g.tosubmoduleInProof_7
  refine ⟨c₁ + c₂ + c₃, by omega, fun p _ e o c U t Λ P b γ η j ϱ G A B r a a' t1 t2 t3Impl univPiFinset => ?_⟩
  obtain ⟨n, n0, k⟩ := h₂ p e o (by omega) U t Λ P b γ η j G A B r a a'
  have u := h₁ p e o (by omega) P b γ η j t B r (mulIdentity_32 G.1.2.2 fun z m => by rw [mulVecDotProductEq, G.2.2.1 z m, neg_zero]) a
  have w := gt D _ U t _ Λ _ (matrixAevalIdentity B G A)
  refine h₃ p e.toLoc (congrArg subgroupInProof_12.tosubmoduleInProof_7 o) (by omega) Λ b j ϱ n n0 B.2.2.2.2.2 t1 t2 t3Impl univPiFinset r.2.2 fun z m =>
    (w z).2 ⟨?_, k z m⟩
  replace m := ((w _).1 m).1
  clear k n0
  induction n with
  | zero => rwa [pow_zero, one_mulVec] at m
  | succ n ih => exact ih ((u _).2 (by rwa [mulVec_mulVec z, ← pow_succ']))

end PureShimura.PowerSeriesExpansions.Q
