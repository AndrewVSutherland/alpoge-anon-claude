import P.PadicFrobeniusMethod.FrobeniusEigenvalues.RedMulDvdMulRight
import P.PadicFrobeniusMethod.EffectiveSizeLevels.AnalyticAtFderivCondition
import P.PadicFrobeniusMethod.FrobeniusProofAssembly.MvPolynomialTopCondition2
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.EffectiveWitnesses.MvPolynomialCarrier_2]
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.B
open Matrix Dt K
open SubgroupZModCondition (subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
open SiegelModularVarieties (IdealIndRenameBindData)
variable {D : Dt} {p N : ℕ} {a b t t' κ γ : FlipCondition D.n (expAevalIdentity p)} [Fact p.Prime] {C : D.BaseBaseIsAlgebraicYData}
variable {e : padicAlgCl D C p} {P Q P' Q' : Pt e}
namespace submoduleSubmonoidEnd
variable (k : submoduleSubmonoidEnd e)
include k
end submoduleSubmonoidEnd
variable (matrixMvPolynomial : ChevalleyGroups.MorGtSubringCondition) (arithmeticActionIdentity_3 : DetMatrixCondition_3) (topEquivFin : SubalgebraStdCondition) (derivationEqTop : AlgebraicNumbersIsAlgebraicCondition) (red : MvPolynomialTopCondition_5) (selGrp : MvPolynomialTopCondition_18)
include matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp
abbrev morGt_2 (r n N₀ n₀ : ℕ) : ℕ := r + ((3 * n₀ ^ 2) ^ (n * n)).factorial * r + ((2 + n₀ ^ 2) * n * n + (3 * n₀ ^ 2 * n * n + (2 * n * n + N₀)))
theorem matrixSubring_33 (D : Dt) (C : D.BaseBaseIsAlgebraicYData) (g : subgroupInProof_12 D C) (s : Top.CastAddCondition D) : PureShimuraBounds.Y.matrixInProof_7 ((PureShimuraBounds.Y.subringInProof_5 D).depGt ((PureShimuraBounds.Y.subringInProof_5 C).depGt (PureShimuraBounds.Y.subringInProof_5 g))) (PureShimuraBounds.Y.mvPolynomialInProof_3 12) PureShimuraBounds.Y.subringInProof_5 fun (c : ℕ) => ∃ F ≤ c, ∀ (p : ℕ) [Fact p.Prime] (e : padicAlgCl D C p),
    e.tosubgroupInProof_12 = g → c < p → ∀ n₀ M N, LtPowSelfCondition e n₀ M N ((M * N * p) ^ morGt_2 (C.r 3) D.n F n₀) := by
  classical
  obtain ⟨c₁, -, red⟩ := red D C g s
  obtain ⟨c₂, -, selGrp⟩ := selGrp D C g s
  obtain ⟨N₀, -, ixImpl⟩ := mulMemSubmonoid_3 arithmeticActionIdentity_3 topEquivFin g
  refine ⟨c₁ + c₂ + 3 + N₀, N₀, by omega, fun p _ e eg l n₀ M N γ θ ι S P a lv card toNNRealAlgebraMap h => ?_⟩
  obtain ⟨f, hf⟩ : ∃ f, f = ((3 * n₀ ^ 2) ^ (D.n * D.n)).factorial := ⟨_, rfl⟩
  unfold morGt_2 at card
  rw [← hf] at card
  have h3 : 3 < p := by omega
  obtain ⟨r1, r2, addBound⟩ := red p e eg (by omega)
  replace selGrp := selGrp p e eg (by omega) 1
  rw [pow_one] at selGrp
  have k : submoduleSubmonoidEnd e := ⟨h3, fun o => (r1 _ o).1, fun o => (r1 _ o).2.1, fun o => (r1 _ o).2.2.2, fun r => ((r2 _ _).2 r).1,
    fun r r' => ((r2 _ _).2 r).2.1 _ (.inl r'), fun m r => ((r2 _ _).2 r).2.2 _ m, fun a => (addBound _ _ _ _ a).2.2.1,
    fun a => (selGrp _).1 _ _ _ a, fun a b => (((selGrp _).2 _ a).1 _ _ b).2.1⟩
  obtain ⟨q⟩ := mvPolynomialEqMul p
  obtain ⟨-, cl, hclImpl⟩ := ixImpl p q
  obtain ⟨i₀, m₀⟩ := Finset.card_pos.1 card.pos
  haveI : Nonempty S := ⟨⟨i₀, m₀⟩⟩
  have inlInr_2 := (h i₀ m₀).2.2.2.2.1
  have hSubgroupEqGrp := (h i₀ m₀).1.1
  have ga : ∀ i : S, a i ∈ subgroupZMod D p := fun i => (h i i.2).2.2.1
  have gc : ∀ (i : S), ∀ t ∈ subgroupZMod D p, (a i)⁻¹ * t * a i ∈ subgroupZMod D p := fun i t m => mulMemSubgroupZMod (mulMemSubgroupZMod (mulEqSubgroupZMod h3 (ga i)).2 m) (ga i)
  choose Q q1Impl q2Impl q3Impl q4Impl q5 using fun i : S => k.norm (ga i) toNNRealAlgebraMap (h i i.2).1 (h i i.2).2.1
  choose x0 x x1 x2Impl powBoundInProof_2 using fun i : S => k.isLocalRingIdentity (q2Impl i) (q3Impl i) (gc i _ hSubgroupEqGrp) (q4Impl i) (factorialMemExistsSingle h3 (gc i _ hSubgroupEqGrp) fun j => by
    rw [powIdentity_30 (mulEqOne_4 h3 (ga i))]; exact (h i i.2).2.2.2.1 j)
  rw [← hf] at powBoundInProof_2
  obtain ⟨R, R1Impl, R2Impl⟩ : ∃ R : Finset (IsLocalRing.ResidueField e.w.V), R.card ≤ p ^ f ∧ ∀ z, z ^ p ^ f = z → z ∈ R := by
    have pairIdentity : f ≠ 0 := hf ▸ Nat.factorial_ne_zero _
    exact ⟨_, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq
      (FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ pairIdentity (by omega))), fun z e => Multiset.mem_toFinset.2
      ((Polynomial.mem_roots (FiniteField.X_pow_card_pow_sub_X_ne_zero _ pairIdentity (by omega))).2 (by simp [e]))⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : S → Fin (C.r 3) × (Fin (C.r 3) → R), ∀ i j, Φ i = Φ j → ∃ κ ∈ existsSingle D p 3, KillingFormToSubmoduleCondition (Q i) ((Q j).existsDetNatAbs κ) :=
    ⟨fun i => (x0 i, fun j => ⟨_, R2Impl _ (powBoundInProof_2 i j)⟩), fun i j c => k.existsExistsSingle_3 (q3Impl i) (q3Impl j) ((e.oneLtLog.red _ _).2 (by
      obtain ⟨c, c'⟩ := Prod.ext_iff.1 c
      have y := fun l => (isLocalRingIffValuation_2 _ _).1 (congrArg Subtype.val (congrFun c' l))
      simp only [x2Impl] at c y
      rw [← c] at y
      exact ⟨x0 i, x1 i, c ▸ x1 j, y⟩))⟩
  choose κ k1Impl k2Impl using fun i => hΦ _ i (Function.invFun_eq ⟨i, rfl⟩)
  have n0 := ((h i₀ m₀).2.2.2.1 0).1
  haveI : NeZero (M * N ^ 2 * n₀ ^ 2) := ⟨(mul_pos (mul_pos lv.1 (pow_pos inlInr_2 2)) (pow_pos n0 2)).ne'⟩
  haveI : NeZero (3 * n₀ ^ 2) := ⟨by positivity⟩
  haveI : NeZero (3 * N ^ 2) := ⟨by positivity⟩
  obtain ⟨hCardLeR_2, hκ⟩ := idealInclusion D p (NeZero.ne (M * N ^ 2 * n₀ ^ 2))
  obtain ⟨hCommuteEqUnits, hγ⟩ := idealInclusion D p (NeZero.ne (3 * n₀ ^ 2))
  obtain ⟨hCoeffIdentity_6, hθ⟩ := idealInclusion D p (NeZero.ne (3 * N ^ 2))
  obtain ⟨i, j, ne, E⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : S => (Φ i, hCardLeR_2 (κ i),
      hCommuteEqUnits ((n₀ : expAevalIdentity p) • ((a i)⁻¹ * γ * a i)), hCoeffIdentity_6 ((N : expAevalIdentity p) • ((a i)⁻¹ * θ * a i)), cl (a i * κ i))) (by
    have M3Impl := Nat.le_of_dvd lv.1 lv.2.1
    have w1Impl : p ≤ M * N * p := Nat.le_mul_of_pos_left _ (mul_pos lv.1 inlInr_2)
    have w2Impl : M * N ^ 2 ≤ (M * N * p) ^ 2 := (Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero M)).trans ((mul_pow M N 2).ge.trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ (by omega)) 2))
    have submoduleExpSym := (Nat.mul_le_mul_right (N ^ 2) M3Impl).trans w2Impl
    have submoduleInProof_20 := R1Impl.trans (Nat.pow_le_pow_left w1Impl f)
    simp only [Fintype.card_prod, Matrix, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, ZMod.card]
    generalize M * N * p = W at card w1Impl w2Impl submoduleExpSym submoduleInProof_20
    refine lt_of_le_of_lt ?_ card
    have hValuationEqMax : ∀ n, n ≤ W ^ n := fun n => (Nat.lt_pow_self (by omega)).le
    have mvPolynomialEval := (Nat.mul_le_mul w2Impl (hValuationEqMax (n₀ ^ 2))).trans_eq (pow_add _ _ _).symm
    have valuationMapAddEqOfLtLeftEq := fun a b (l : a ≤ W ^ b) => (Nat.pow_le_pow_left (Nat.pow_le_pow_left l D.n) D.n).trans_eq
      (show _ = W ^ (b * D.n * D.n) by rw [pow_mul, pow_mul])
    rw [pow_add, pow_add, pow_add, pow_add, pow_add, pow_mul W f]
    exact Nat.mul_le_mul (Nat.mul_le_mul (hValuationEqMax _) (Nat.pow_le_pow_left submoduleInProof_20 _)) (Nat.mul_le_mul (valuationMapAddEqOfLtLeftEq _ _ mvPolynomialEval) (Nat.mul_le_mul
      (valuationMapAddEqOfLtLeftEq _ _ (hValuationEqMax _)) (Nat.mul_le_mul (valuationMapAddEqOfLtLeftEq _ _ submoduleExpSym) (hValuationEqMax _)))))
  simp only [Prod.mk.injEq] at E
  obtain ⟨e1, e2, e3Impl, e4, e5⟩ := E
  have v := adjugateMatrix_2 h3 (kMemExistsSingle_2 (one_dvd _) (k1Impl i)) (kMemExistsSingle_2 (one_dvd _) (k1Impl j)) (hκ _ _ (iffSubZeroCastOne.2 fun _ => existsSingleNormNonneg (k1Impl i))
    (iffSubZeroCastOne.2 fun _ => existsSingleNormNonneg (k1Impl j)) e2)
  have r := k.hk (mulEqSubgroupZMod h3 (k1Impl j).1).2 (k.trans (k.symm (k2Impl i)) (e1 ▸ k2Impl j))
  rw [mulIdentity_54, mulIdentity_54, mulEqOne_4 h3 (k1Impl j).1, pIdentity_4] at r
  have v' := kMemExistsSingle_2 ((Nat.mul_dvd_mul_right lv.2.1 _).mul_right _) v
  obtain ⟨A, fa, -⟩ := existsMatrixFrame h3 (q2Impl i)
  obtain ⟨B, fb, -⟩ := existsMatrixFrame h3 (q2Impl j)
  obtain ⟨-, -, -, d1, d2⟩ := h i i.2
  obtain ⟨-, -, -, d3, mulLePow⟩ := h j j.2
  replace d1 := d1 1
  replace d3 := d3 1
  rw [pow_one] at d1 d3
  refine ⟨i, i.2, j, j.2, fun c => ne (Subtype.ext c), _, kMemExistsSingle_2 ((dvd_mul_right _ _).mul_right _) v, ?_, k.pNeNatDegree_2 (ga i) (ga j) (k.specIdentity_2 (gc i _ hSubgroupEqGrp)
    (gc j _ hSubgroupEqGrp) d1 d3 (hγ _ _ d3.2.2.1 d1.2.2.1 e3Impl.symm) (kMemExistsSingle_2 (Nat.mul_dvd_mul_right (lv.2.1.mul_right _) _) v) r (q4Impl i _ fa) (q4Impl j _ fb)
    (k.frameInProof_72 r (fa.existsDetNatAbs _) fb)), k.pNeNatDegree_2 (ga i) (ga j) (k.specIdentity_2 (gc i _ toNNRealAlgebraMap) (gc j _ toNNRealAlgebraMap) d2 mulLePow (hθ _ _ mulLePow.2.2.1 d2.2.2.1 e4.symm) v' r
    (q5 i) (q5 j) r), ?_⟩
  · have := hclImpl _ _ (mapMatrixSubringMonomial h3 (mulMemSubgroupZMod (ga i) (k1Impl i).1)) (mapMatrixSubringMonomial h3 (mulMemSubgroupZMod (ga j) (k1Impl j).1)) e5
    rw [Matrix.mul_inv_rev, ← mul_assoc, mul_assoc (a i)] at this
    exact (subgroupZModIff_5 h3 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin (derivationEqTop D _ s g.factorialBound).1 e q).2 ⟨mulMemSubgroupZMod (mulMemSubgroupZMod (ga i) v.1) (mulEqSubgroupZMod h3 (ga j)).2, this⟩
  · have := k.hk (mulEqSubgroupZMod h3 (ga j)).2 (polynomialIdentityIffValuation ((q1Impl i).existsDetNatAbs _) (q1Impl j) r)
    rwa [mulIdentity_54 (P j), mulEqOne_4 h3 (ga j), pIdentity_4, mulIdentity_54 (P i), mulIdentity_54] at this
theorem matrixSubringRed : MvPolynomialTopCondition_86 := fun D C g s => let (.intro (b := _) c ⟨_, _, h⟩) := matrixSubring_33 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp D C g s
  ⟨c + 1, c.succ_pos, fun p _ e a b n₀ M N => ⟨_, h p e a (Nat.lt_of_succ_lt b) n₀ M N⟩⟩
theorem mvPolynomialSubring_6 (n₀ : ℕ) : SubgroupTopCondition (naturalInProof_36 := (PureShimuraBounds.Y.mvPolynomialInProof_3 13)) (Sₜ := PureShimuraBounds.Y.subringInProof_5 n₀) fun {_ _ p _} e c => ∀ M N, LtPowSelfCondition e n₀ M N ((M * N * p) ^ c) := fun D C g s =>
  let (.intro (b := _) c ⟨F, hF, h⟩) := matrixSubring_33 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp D C g s
  have := PureShimuraBounds.Y.RelativeInequalityAt.differentiableOnGtEval hF
  ⟨c + 1 + morGt_2 (C.r 3) D.n F n₀, by positivity, fun p _ e a b M N γ θ ι S P t l k u v => let ⟨i, m⟩ := Finset.card_pos.1 k.pos
    h p e a (by omega) n₀ M N γ θ ι S P t l ((Nat.pow_le_pow_right (mul_pos (mul_pos l.1 (v i m).2.2.2.2.1) mvPolynomialIsHomogeneous.pos)
      (Nat.le_add_left _ _)).trans_lt k) u v⟩
theorem redSelGrp_2 : MvPolynomialTopCondition_37 := fun D C g s => (mvPolynomialSubring_6 matrixMvPolynomial arithmeticActionIdentity_3 topEquivFin derivationEqTop red selGrp 1 D C g s).instMaxInProof fun _ h => ⟨h.1, fun p _ e a b M N γ θ ι S P t l c u k =>
  h.2 p e a b M N γ θ ι S P t l c u fun i m => let ⟨x, y, z, v, w⟩ := k i m; ⟨x, y, z, powIdentityMulNonsingInv v, w⟩⟩
end PureShimura.PadicFrobenius.B
