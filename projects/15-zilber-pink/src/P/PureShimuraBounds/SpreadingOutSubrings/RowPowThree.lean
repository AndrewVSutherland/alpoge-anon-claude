import P.IntegralShimuraModels.IntegralLieConnections.MatNegSmulNeg

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open MonodromyFramework.AlgImpl (yMemPts_2)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n : ℕ} (c : LstSubgroupCondition μ n) {y : MatrixMvPolynomialCondition D.n ℝ} {ι : Type}

theorem mulIdentity_621 (D : Dt) : ∃ e : FlipCondition D.n ℂ, ∀ x, (CutOutInWeightContainsSpecial D x ↔ e *ᵥ x = 0) ∧ e * ad D.L ℂ x = ad D.L ℂ (e *ᵥ x) ∧
    ad D.L ℂ x * e = ad D.L ℂ (e *ᵥ x) := by
  obtain ⟨e, subIdentity_4⟩ := GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ex D
  refine ⟨_, fun x => ⟨⟨fun h => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.colLeSpan subIdentity_4 AutomorphicForms.P.mvPolynomialEqSum (neg_ne_zero.2 I_ne_zero) GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.comapIdentityMembership_2
    (fun w m => m.self_of_nhdsWithin AutomorphicForms.P.mvPolynomialEqSum) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (comapIdentity z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩, (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec D e subIdentity_4).2.1 x⟩⟩
  rw [Dt.ofRealIdentity_2, ← GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.ofRealEqComapIdentity_2 subIdentity_4 hy, ← ((GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.epsilonMulVecMulVec D e subIdentity_4).2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]
theorem uIdentity_31 [Fintype ι] (a : ι → μ.M) {u u' : μ.M} (h : ∀ y, c.CoeffEvalCondition y → (∀ i, a i ∈ μ.O y) → ∃ z, subringInProof_10 μ y u z ∧ subringInProof_10 μ y u' z) :
    u = u' := by
  obtain ⟨y, m, p⟩ := valueEqZero_99 (Sum.elim a (Sum.elim c.t fun q : Fin n × Fin K.N => c.δ q.1 (μ.v q.2)))
  exact fEqG_4 m (((filterUpwardsSelfMemNhdsWithin (c := c) ⟨m, fun b => ⟨p (.inr (.inl b)), fun z o => c.sp b z ▸ sum_mem fun q _ =>
    mul_mem (p (.inr (.inr (b, q)))) (subringMatrixMem m o _)⟩⟩).and (eventuallyAllSubringMem m fun i => p (.inl i))).mono fun x q => h x q.1 q.2)
variable {c} in
theorem rowEqZero_2 (jt : MvPolynomialSpanBoundCondition) (r : c.CoeffEvalCondition y) {x : MatrixMvPolynomialCondition D.n ℂ} (h : CutOutInWeightContainsSpecial D x) (w : List (Fin n)) (b : Fin n) :
    (μ.val y ∘ c.row w b) ⬝ᵥ x = 0 := (subringFoldr r w b _).2.symm.trans
  ((congrArg _ ((rowEqCoeff c _ _ _).symm.trans ((jt D K μ n c).1 _ h _ _))).trans (subringInProof_10.aevalIff r.1).2)
theorem SubringMatrixCondition_7.ad (hy : y ∈ D.X) {ζ : MatrixMvPolynomialCondition D.n μ.M} {z} (h : ∀ i, subringInProof_10 μ y (ζ i) (z i)) : SubringMatrixCondition_7 μ y (ad D.L μ.M ζ) (ad D.L ℂ z) :=
  SubringMatrixCondition_7.continuousInProof_2 hy (fun _ _ _ => subringInProof_10.int hy _) h
theorem toSubmoduleMemMatrix (hy : y ∈ D.X) {p : MatrixMvPolynomialCondition D.n ℂ} (e : D.ofRealIdentity_2 y *ᵥ p = I • p) (z : MatrixMvPolynomialCondition D.n ℂ) :
    D.pm y *ᵥ (ad D.L ℂ (-I • comapIdentity y + p) *ᵥ z + z) = 0 := by
  have a : D.pm y *ᵥ ad D.L ℂ p *ᵥ z = 0 := eq_zero_of_mulVec_eq_zero (detNeZero D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D _ _ = 0
      rw [MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulIdentityOneMulVecEq, mulVec_mulVec, AutomorphicForms.P.differentiableOnIdentity hy e, zero_mulVec]
      simp)))
  rw [addIdentity_2, add_mulVec, add_right_comm, mulVec_add, a, add_zero, matrixMapSmulEq, smul_mulVec, MonodromyFramework.AlgImpl.ofRealIdentity_9]
  simp only [Dt.ofRealIdentity_2, mulVec_add, mulVec_smul, MonodromyFramework.AlgImpl.expIdentity (yMemPts_2 hy)]
  match_scalars <;> ring_nf <;> simp

theorem rowIdentity (auImpl : N.SubfieldCountableCondition) (jt : MvPolynomialSpanBoundCondition) {ζ : MatrixMvPolynomialCondition D.n μ.M} (h0 : ∀ b, c.row [] b ⬝ᵥ ζ = 0)
    (h1 : ∀ i b, c.row [i] b ⬝ᵥ ζ = if i = b then -1 else 0) :
    (∀ u e, c.row u e ᵥ* ad D.L μ.M ζ ^ 3 = c.row u e ᵥ* ad D.L μ.M ζ) ∧ (∀ e, c.row [] e ᵥ* ad D.L μ.M ζ = -c.row [] e) ∧
      ∀ v, (∀ u e, u.length ≤ 1 → c.row u e ⬝ᵥ v = 0) → ∀ u e, c.row u e ⬝ᵥ ad D.L μ.M ζ *ᵥ v = c.row u e ⬝ᵥ v := by
  obtain ⟨ε, hε⟩ := mulIdentity_621 D
  have toPArithmeticAction := fun y (r : c.CoeffEvalCondition y) u e k => (⟨monomialMemK r u e k, rfl⟩ : subringInProof_10 μ y _ ((μ.val y ∘ c.row u e) k))
  have pt : ∀ y, c.CoeffEvalCondition y → (∀ i, ζ i ∈ μ.O y) → SubringMatrixCondition_7 μ y (ad D.L μ.M ζ) (ad D.L ℂ (μ.val y ∘ ζ)) ∧ ∃ p, D.ofRealIdentity_2 y *ᵥ p = I • p ∧
      ad D.L ℂ (-I • comapIdentity y + p) ^ 3 = ad D.L ℂ (-I • comapIdentity y + p) ∧ ε * ad D.L ℂ (μ.val y ∘ ζ) = ε * ad D.L ℂ (-I • comapIdentity y + p) :=
    fun y r o => by
      have d := fun u e => (subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r u e) fun i => ⟨o i, rfl⟩).2.symm
      obtain ⟨p, p1, -, p3Impl, primrecGtPair, primrecGt⟩ := hptImpl auImpl jt r (fun b => (d _ b).trans (h0 b ▸ (subringInProof_10.aevalIff r.1).2)) fun i b => (d _ b).trans (by
        rw [h1]; split_ifs; exacts [((subringInProof_10.ackMembership r.1).existsCharZeroIsAlgClosed r.1).2, (subringInProof_10.aevalIff r.1).2])
      refine ⟨SubringMatrixCondition_7.ad r.1 fun i => ⟨o i, rfl⟩, p, p1, ((isUnit_iff_isUnit_det _).2 p3Impl.1).mul_right_cancel ?_, ?_⟩
      · rw [← primrecGtPair, ← (SemiconjBy.pow_right (p3Impl.2 _) 3).eq, ← p3Impl.2, matrixMapSmulEq, _root_.smul_pow, comapIdentityIdentity (yMemPts_2 r.1), smul_neg, ← neg_smul]
        congr 2
        rw [pow_three, MonodromyFramework.AlgImpl.memOfValuationLeOne_2]; ring
      · rw [(hε _).1, mulVec_sub, sub_eq_zero] at primrecGt
        rw [(hε _).2.1, (hε _).2.1]; exact congrArg _ primrecGt
  have kl : ∀ y, c.CoeffEvalCondition y → ∀ u e x x', ε *ᵥ x = ε *ᵥ x' → (μ.val y ∘ c.row u e) ⬝ᵥ x = (μ.val y ∘ c.row u e) ⬝ᵥ x' :=
    fun y r u e x x' h => sub_eq_zero.1 ((dotProduct_sub _ _ _).symm.trans (rowEqZero_2 jt r ((hε _).1.2 (by
      rw [mulVec_sub, h, sub_self])) u e))
  have cm := fun x => (hε x).2.1.trans (hε x).2.2.symm
  refine ⟨fun u e => funext fun j => uIdentity_31 c ζ fun y r o => ?_, fun e => funext fun j => uIdentity_31 c ζ fun y r o => ?_,
    fun v h u e => uIdentity_31 c (Sum.elim ζ v) fun y r o => ?_⟩
  · obtain ⟨a, p, -, p2, p3Impl⟩ := pt y r o
    refine ⟨_, pow_three (ad D.L μ.M ζ) ▸ subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r u e) fun k => a.mul r.1 (a.mul r.1 a) k j,
      (congrArg (subringInProof_10 μ y _) (kl y r u e _ _ (funext fun k => congrFun (congrFun (?_ : ε * _ = ε * _) k) j))).mp
        (subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r u e) fun k => a k j)⟩
    rw [← mul_assoc, p3Impl, cm, mul_assoc, ← mul_assoc ε, p3Impl, cm, mul_assoc, p3Impl, cm, ← mul_assoc, ← mul_assoc, ← pow_three', p2]
  · obtain ⟨a, p, p1, -, p3Impl⟩ := pt y r o
    refine ⟨_, subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r [] e) fun k => a k j, (congrArg (subringInProof_10 μ y _) ?_).mp (subringInProof_10.existsCharZeroIsAlgClosed r.1 (toPArithmeticAction y r [] e j))⟩
    have := (((jt D K μ n c).2 y r).1 _).1.2 (toSubmoduleMemMatrix r.1 p1 (Pi.single j 1)) [] e le_rfl
    rw [dotProduct_add, dotProduct_single_one, mulVec_single_one] at this
    exact (eq_neg_of_add_eq_zero_left this).symm.trans (kl y r [] e _ _ (funext fun k => congrFun (congrFun p3Impl.symm k) j))
  · obtain ⟨a, p, p1, -, p3Impl⟩ := pt y r fun i => o (.inl i)
    have pMemIdeal := fun i => (⟨o (.inr i), rfl⟩ : subringInProof_10 μ y (v i) ((μ.val y ∘ v) i))
    refine ⟨_, subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r u e) fun k => subringInProof_10.inlIdentity_2 r.1 (a k) pMemIdeal, (congrArg (subringInProof_10 μ y _) (kl y r u e _ _ ?_)).mp
      (subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r u e) pMemIdeal)⟩
    have := (hε _).1.1 ((((jt D K μ n c).2 y r).1 (μ.val y ∘ v)).2.1.1 fun u e l =>
      (subringInProof_10.inlIdentity_2 r.1 (toPArithmeticAction y r u e) pMemIdeal).2.symm.trans (h u e l ▸ (subringInProof_10.aevalIff r.1).2))
    rw [mulVec_sub, sub_eq_zero] at this
    change _ = ε *ᵥ ad D.L ℂ _ *ᵥ _
    rw [mulVec_mulVec, p3Impl, cm, ← mulVec_mulVec, this, mulVec_mulVec _ (ad _ _ _) ε, ← cm, ← mulVec_mulVec, addIdentity_2, add_mulVec,
      mulVec_mulVec _ (ad _ _ p), AutomorphicForms.P.differentiableOnIdentity r.1 p1, zero_mulVec, add_zero, matrixMapSmulEq, smul_mulVec,
      show ad D.L ℂ (comapIdentity y) *ᵥ _ = _ from MonodromyFramework.AlgImpl.addIdentityMulVecNegEq (yMemPts_2 r.1) _, smul_smul]
    simp

end PureShimura.IntegralLieConnections.P
