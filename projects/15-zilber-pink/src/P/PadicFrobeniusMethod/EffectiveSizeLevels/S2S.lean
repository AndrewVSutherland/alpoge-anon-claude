import P.PadicFrobeniusMethod.WeightSupportedMatrices.P1W
import P.PureShimuraVarieties.ShimuraDatumOperations.ResidualByPow

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.Q
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.K PureShimura.L Filter Topology PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.ShimuraDatumOperations
open SubgroupZModCondition (SubfieldWittVectorCondition dNotMemAdjoin subringInProof isAlgebraicIff)
open matrixInProof_3 (DenEqvCondition algebraicIndependentEqZero idealEqFinrank)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {p : ℕ}

section
variable {s : submoduleInProof_7} {E E' : frameInProof s D} {q : FlipCondition s.s.N ℂ} {Z : MatrixMvPolynomialCondition s.s.N ℂ} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem lieInProof_22 (a : matrixInProof_9 s E 0 y) (b : matrixInProof_9 s (q * E) 0 y) : Lie.IsUnitCondition s.H.L q ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q := by
  obtain ⟨q', c, d, e⟩ := lieEqMul a b
  obtain ⟨-, ⟨S, h⟩, -⟩ := matrixMvPolynomial_5.1 a
  obtain rfl : q = q' := ext_iff_mulVec.2 fun z => by
    rw [← h.mvPolynomialSubring z, mulVec_mulVec (S *ᵥ z), mulVec_mulVec (S *ᵥ z)]; exact congrArg (· *ᵥ _) e
  exact ⟨c, d⟩
theorem matrixInProof_411 {d α} (a : matrixInProof_9 s E Z y) (k : DenEqvCondition D D d α) (e : E' * idealEqFinrank α = E) : matrixInProof_9 s E' Z (algebraicIndependentEqZero α y) :=
  matrixIff_9.1 (matrixInProof_273 (matrixIff_9.2 a) k ((Matrix.mul_assoc _ _ _).trans (congrArg _ e)))
theorem matrixInProof_594 (a : matrixInProof_9 s E Z y) (b : Lie.IsUnitCondition s.H.L q) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf s.H s.μ q) : matrixInProof_9 s (q * E) (q *ᵥ Z) y := by
  have := matrixInProof_249 (matrixIff_9.2 a) b f
  rwa [← Matrix.mul_assoc, show q * ex s.H (-Z) = ex s.H (q *ᵥ -Z) * q by
    simp only [ex, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, b.2, (SemiconjBy.pow_right (b.2 (-Z)) 2).eq, mul_one,
      one_mul], mulVec_neg, Matrix.mul_assoc, matrixIff_9] at this
end

theorem subMembershipEqArithmeticAction (pd : divisorsImageImage) (grImpl : TypCondition) (lp : SubMembershipMemPtsCondition) (natDegreeEqQ : PtsFullCondition) (dimInProof_2 : F.LieValuationPrimesCondition) {d M α x x'} (b : DenEqvCondition D D d α) (m : 0 < M) (h3 : 3 ∣ M)
    (valuationBound : x ∈ D.X) (hMem_32 : x' ∈ D.X) (h : ∀ j (P : MvPolynomial (Fin (C.r M) × Fin (C.r M)) ℂ), P.IsHomogeneous j →
      (∀ z ∈ D.X, MvPolynomial.eval (fun a => C.θ M z a.1 * C.θ M (algebraicIndependentEqZero α z) a.2) P = 0) →
      MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P = 0) :
    ∃ γ ∈ D.subMembership M, ∃ γ' ∈ D.subMembership M, x' = arithmeticAction γ' (algebraicIndependentEqZero α (arithmeticAction γ x)) := by
  obtain ⟨D₂, ι, pderivCMul⟩ := pd D D
  obtain ⟨V, -, v1, v2⟩ := (dimInProof_2 D ⊤ x).1 ⟨valuationBound, fun _ _ _ _ => trivial, fun _ _ => PadicFrobenius.yMemSubmodule _⟩
  obtain ⟨G, hG⟩ := (grImpl D D D₂ ι pderivCMul).1 V α
  have idealIdentity := ((grImpl D D D₂ ι pderivCMul).2.2 V α G hG).2.1
  obtain ⟨T, t1, t2⟩ := (natDegreeEqQ D D D₂ ι pderivCMul C C M V α G x (matrixInProof_4 α *ᵥ x) m h3 ⟨v1, b.2.1.2 x valuationBound, fun a _ => ⟨fun a' _ =>
    (mulVecMulVecSubmoduleIdentityEq b.2.1 a a').symm, by rw [← matrixIdentity_8]; exact (MvPolynomialIsHomogeneousCondition.colIdentity (matrixIdentity_14 b.2.1) _ _).symm⟩⟩ hG).1.1
  have sg : ∀ x x', intermediateFieldIdentity ι (C.θ M) (C.θ M) (degreeOfEqMinpoly ι x x') = fun a => C.θ M x a.1 * C.θ M x' a.2 := fun x x' =>
    funext fun a => by simp only [intermediateFieldIdentity, inlIdentity_8, inrIdentity_3]
  obtain ⟨γ, g1, z, z1Impl, z2Impl⟩ := t2.ge (show degreeOfEqMinpoly ι x x' ∈ _ from ⟨(pderivCMul.2.1 x x').2 ⟨valuationBound, hMem_32⟩, fun _ u => by
    obtain ⟨j, P, j1Impl, -, rfl⟩ := t1 u
    simp only [sg]
    refine h j P j1Impl fun z c => ?_
    rw [← sg]
    exact (t2.le ⟨1, one_mem _, _, ⟨(pderivCMul.2.1 _ _).2 ⟨c, b.2.1.2 _ c⟩, by
      rw [submoduleLePow, idealIdentity]; exact ⟨(v2.ge ⟨c, PadicFrobenius.yMemSubmodule _⟩).2, (mulVec_sub _ _ _).symm⟩⟩, (AutomorphicForms.P.arithmeticActionEqEval _).symm⟩).2 _ u⟩)
  obtain ⟨γ₁, a1, γ₂, a2, a3⟩ := ((lp D D D₂ ι pderivCMul).1 M γ h3).1 g1
  obtain ⟨z₁, z₂, rfl⟩ := uIdentity_2 (e := ι) z
  rw [arithmeticAction, a3, castIdentity_5 _ Int.cast_zero, surjectiveMulVecEq, injectiveGt_5] at z2Impl
  have powMemAddSubmonoid := z1Impl.2
  rw [submoduleLePow, idealIdentity, mulVec_sub, sub_left_inj] at powMemAddSubmonoid
  refine ⟨_, inv_mem a1, γ₂, a2, z2Impl.2.trans (congrArg (arithmeticAction γ₂) ?_)⟩
  rw [show x = arithmeticAction γ₁ z₁ from z2Impl.1, ← AutomorphicForms.P.arithmeticActionIdentity, inv_mul_cancel, AutomorphicForms.P.arithmeticActionEqEval]
  exact powMemAddSubmonoid.2
theorem hknImpl (pd : divisorsImageImage) (grImpl : TypCondition) (lp : SubMembershipMemPtsCondition) (natDegreeEqQ : PtsFullCondition) (dimInProof_2 : F.LieValuationPrimesCondition) : SubringCondition_19 := fun ln finrankEqProd mvPolynomialMonomial pos li D C g selImpl => by
  obtain ⟨c₁, h, pos⟩ := pos D C g selImpl
  obtain ⟨c₂, -, li⟩ := li D C g selImpl
  refine ⟨c₁ + c₂, by omega, fun p _ e o c M k k' U U' Q Q' h h' y E y' E' d α Z x F x' F' m l l' a a' b e1 e2 s s' t t' r r' => ?_⟩
  obtain ⟨-, -, p2⟩ := pos p e o (by omega)
  replace li := li p e o (by omega) M
  have valuationBound := ((p2 _ _ (((p2 U h l).2 _ (hyperfilterInProof (j := 1) s)).2 Q t).1).1 M _ _ _ r).1
  have hMem_32 := ((p2 _ _ (((p2 U' h' l').2 _ (hyperfilterInProof (j := 1) s')).2 Q' t').1).1 M _ _ _ r').1
  obtain ⟨Z, s₀, rfl⟩ := subringEqPow_2 (j := 1) s
  obtain ⟨Z', s', z⟩ := subringEqPow_2 (j := 1) s'
  rw [mulVec_smul] at z t'
  obtain rfl := smul_right_injective _ (pow_ne_zero 1 (Nat.cast_ne_zero.2 mvPolynomialIsHomogeneous.ne_zero)) z
  subst e1
  have psImpl := (p2 U h l).1 M k y E a
  have e3Impl : h⁻¹ * E' * idealEqFinrank α = h⁻¹ * E := (Matrix.mul_assoc _ _ _).trans (congrArg _ e2)
  have e4 : h'⁻¹ * h * (h⁻¹ * E') = h'⁻¹ * E' := by
    rw [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 l.1)]
  have q := lieInProof_22 (q := h'⁻¹ * h) (matrixInProof_273 psImpl b e3Impl) (by rw [e4]; exact (p2 U' h' l').1 M k' _ E' a')
  obtain ⟨w, n⟩ := existsAddSubgroup_2 ln psImpl s₀.1
  obtain ⟨i, -, hS⟩ := li k U h y E Z w m l a s₀ n
  have n' : addSubgroupInProof e.tosubmoduleInProof_7 (h'⁻¹ * E') ((h'⁻¹ * h) *ᵥ Z) fun z => algebraicIndependentEqZero α (w z) := ⟨s'.1, n.2.mono fun z u =>
    (congrArg₂ (matrixInProof_9 e.tosubmoduleInProof_7 · · (algebraicIndependentEqZero α (w z))) e4 (mulVec_smul _ z Z)).mp (matrixInProof_594 (matrixInProof_411 u b e3Impl) q.1 q.2)⟩
  obtain ⟨i', -, hS'⟩ := li k' U' h' _ E' _ _ m l' a' s' n'
  obtain ⟨k₀, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨κ, f, pairIdentity, f1⟩ := (finrankEqProd D C p e.v k₀ M wt m.1 m.2.1).2.1 x valuationBound
  obtain ⟨κ', f', hValueEqZero_32, hLogEqLogNatCastNonneg_3⟩ := (finrankEqProd D C p e.v k₀ M wt m.1 m.2.1).2.1 x' hMem_32
  choose S s1 s2 using fun a => hS κ _ (f1 a)
  choose S' s1' s2' using fun a => hS' κ' _ (hLogEqLogNatCastNonneg_3 a)
  obtain ⟨v, hvImpl⟩ := powIdentity_47 mvPolynomialMonomial e.toLoc 0
  replace s2 := fun a => s2 a v Q x F (by rwa [hvImpl]) r
  replace s2' := fun a => s2' a v Q' x' F' (by rwa [hvImpl]) r'
  refine subMembershipEqArithmeticAction (C := C) pd grImpl lp natDegreeEqQ dimInProof_2 b m.1 m.2.1 valuationBound hMem_32 fun j P j1Impl u => ?_
  have sc : ∀ x x', MvPolynomial.eval (fun a : _ × _ => f x * C.θ M x a.1 / C.θ 3 x i ^ κ *
      (f' x' * C.θ M x' a.2 / C.θ 3 x' i' ^ κ')) P = (f x / C.θ 3 x i ^ κ * (f' x' / C.θ 3 x' i' ^ κ')) ^ j *
        MvPolynomial.eval (fun a => C.θ M x a.1 * C.θ M x' a.2) P := fun x x' => by
    rw [← mvPolynomialIdentity_38 j1Impl]
    exact congrArg (MvPolynomial.eval · P) (funext fun a => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
  have := rel v (f := fun a z => f (w z) * C.θ M (w z) a.1 / C.θ 3 (w z) i ^ κ * (f' (algebraicIndependentEqZero α (w z)) * C.θ M (algebraicIndependentEqZero α (w z)) a.2 /
    C.θ 3 (algebraicIndependentEqZero α (w z)) i' ^ κ')) (S := fun a => S a.1 * S' a.2) (fun a => by
      rw [map_mul]; exact coeffMulSumAntidiagonalEqSumRange (s1 a.1) (s1' a.2)) P (n.2.mono fun z c => by rw [sc, u _ c.1, mul_zero])
  simp only [map_mul, MulMemClass.coe_mul, ← fun a => (s2 a).2, ← fun a => (s2' a).2, sc] at this
  obtain ⟨a, -⟩ := Function.ne_iff.1 ((C.base M m.1 m.2.1).1.model.ne x valuationBound)
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (mul_ne_zero (div_ne_zero pairIdentity (pow_ne_zero _ (s2 a).1.2.1))
    (div_ne_zero hValueEqZero_32 (pow_ne_zero _ (s2' a).1.2.1))))

theorem adjoinLeSubmodule (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) {U y} (o : D.SubSubmoduleCondition U y) {γ} (g : γ ∈ D.subMembership 3)
    (e : arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule U y) : (∀ z ∈ D.cenImpl U, algebraMapIffMul γ *ᵥ z = z) ∧ ∀ a ∈ U, algebraMapIffMul γ *ᵥ a ∈ U := by
  obtain ⟨V, l, t, w⟩ := (dimInProof_2 D U y).1 o
  obtain ⟨k1Impl, k2Impl⟩ := c2 D V y γ g t (w.symm ▸ e)
  refine ⟨fun z m => k2Impl z (cenIff.2 fun x a => cenIff.1 m x (l a)), fun z k => ?_⟩
  have q : submoduleInProof_2 V ⊓ D.pp y = submoduleInProof_2 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (submoduleIff_2.2 l)) (by
    rw [finrankEqMinpolyIdentity o, finrankEqMinpolyIdentity t.1]; exact Nat.mul_le_mul_left 2 ((dimInProof_3 D U y o).2.1 V t.1 w.ge).1)
  obtain ⟨b, b1Impl, b2Impl⟩ := subEqZero_6 V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
    (congrFun (wEqZero_2 t.1 _ (submoduleMembership a) (valueEqZero_60 k)) j)) z
  have c := sub_mem k (l b1Impl)
  rw [← add_sub_cancel b z, mulVec_add]
  generalize z - b = u at b2Impl c
  have n : ∀ x, (∀ r ∈ submoduleInProof_2 V, ad D.L ℝ x *ᵥ r ∈ submoduleInProof_2 V) → ad D.L ℝ x *ᵥ isAdicCompleteIdeal u ∈ submoduleInProof_2 U ⊓ D.pp y → ad D.L ℝ x *ᵥ isAdicCompleteIdeal u = 0 :=
    fun x a m => wEqZero_2 t.1 _ (q.ge m).1 fun r d => by rw [vecMulTransposeDotProductMulVecEq, valueEqZero_60 b2Impl _ (a r d), neg_zero]
  have h := n y (wMembership t.1.2.2) ⟨o.2.2 _ c, _, rfl⟩
  rw [k2Impl u (cenIff.2 fun x a => (mulVecDotProductEq _ _).trans (neg_eq_zero.2 (t.2 ((⊥ : CoeffConstantZeroCondition D.n).comap (ad D.L ℚ u).mulVecLin)
    (fun a (m : _ = 0) b (m' : _ = 0) => (arithmeticEqMvPolynomial u a b).trans (by
      rw [show ad D.L ℚ u *ᵥ a = 0 from m, show ad D.L ℚ u *ᵥ b = 0 from m', valueEqZero]; simp)) (fun x ⟨a, v, e⟩ =>
        submoduleIffMatrix.2 (by
          rw [← matrixIdentity_12, mulVecDotProductEq, n x (lieSub_2 t.1.2.1 x a) ⟨lieSub_2 o.2.1 x (submoduleIff_2.2 l a) _ (submoduleMembership c), ad D.L ℝ v *ᵥ isAdicCompleteIdeal u, by
            rw [← e, mulVecLin_apply, mulVecLin_apply, arithmeticEqMvPolynomial, h, mulVec_zero, add_zero]⟩, neg_zero]
          exact zero_mem _)) a)))]
  exact add_mem (l (k1Impl.le ⟨b, b1Impl, rfl⟩)) c
theorem rNeAlgebraMap {α : Type} {T : Set α} (f : T.Finite) (R : ℕ → α → Prop) (h3 : subringInProof p 3) (h : ∀ M, subringInProof p M → ∃ a ∈ T, R M a) :
    ∃ a, ∀ M, subringInProof p M → ∃ M', subringInProof p M' ∧ M ∣ M' ∧ R M' a := by
  by_contra! c
  choose M m k using c
  have l : subringInProof p (3 * ∏ a ∈ f.toFinset, M a) := ⟨mul_pos three_pos (Finset.prod_pos fun a _ => (m a).1), dvd_mul_right _ _,
    h3.2.2.mul_left (Nat.Coprime.prod_left fun a _ => (m a).2.2)⟩
  obtain ⟨a, t, r⟩ := h _ l
  exact k a _ l ((Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 t)).mul_left _) r
theorem heightBound_8 {j M M' : ℕ} {k : FlipCondition D.n (expAevalIdentity p)} (h : M ∣ M') : HsImpl D j M' k ⊆ HsImpl D j M k := fun _ a =>
  ⟨a.1, normIff_2.2 fun q => (normIff_2.1 a.2 q).mono (oneDivisibility q h)⟩
theorem subringThreePos_2 (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (c2 : F.C2Impl) (fkImpl : F.IsCompactRelBoundCondition) : PrimeExistsSingleCondition := by
  intro D p _ U t y j z k hk h3 G h
  have o := submoduleSpanInduction G.1
  have expLeNorm : subringInProof p 3 := ⟨three_pos, dvd_rfl, c3Impl h3⟩
  obtain ⟨T, hT⟩ := (addIffEqZeroOrPo D (p ^ j) 3 three_pos).1
  obtain ⟨⟨β, Y⟩, r⟩ := rNeAlgebraMap ((T.finite_toSet.sep fun β => algebraicIndependentEqZero β z ∈ D.X).biUnion fun β b => ((fkImpl D U y o).1 {algebraicIndependentEqZero β z}
    (Set.singleton_subset_iff.2 b.2) isCompact_singleton).image (Prod.mk β)) (fun M a => ∃ x ∈ D.submoduleSubmodule U y, ∃ β ∈ HsImpl D j M k,
      z = algebraicIndependentEqZero β x ∧ ∃ δ ∈ D.subMembership 3, β * (algebraMapIffMul δ * a.1) = 1 ∧ arithmeticAction δ⁻¹ '' D.submoduleSubmodule U y = a.2) expLeNorm fun M m => by
    obtain ⟨x, a, β, b, rfl⟩ := h M m
    obtain ⟨β', b', δ, d, e⟩ := hT _ (addIff b.1)
    have u : arithmeticAction δ⁻¹ x = algebraicIndependentEqZero β' (algebraicIndependentEqZero β x) := by
      rw [← AutomorphicForms.P.arithmeticActionEqEval (algebraicIndependentEqZero β' _), ← inv_mul_cancel δ, AutomorphicForms.P.arithmeticActionIdentity, ← arithmeticActionMulIdentity δ, ← mulIdentity_6, ← e, ← mulIdentity_6, mulEqOne_2 b.1, adjoinIff]
    have i := (subMembershipIff.1 (inv_mem d)).1
    exact ⟨(β', _), Set.mem_biUnion (x := β') ⟨b', u ▸ AutomorphicForms.P.arithmeticActionMembership i a.1⟩ ⟨_, ⟨⟨_, i, rfl⟩, _, ⟨x, a, u⟩, rfl⟩, rfl⟩,
      x, a, β, b, rfl, δ, d, e ▸ mulEqOne_3 b.1, rfl⟩
  obtain ⟨M₀, -, m0, x, a, β₀, b, e, δ₀, d, u, v⟩ := r 3 expLeNorm
  have : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ w ∈ D.subMembership 3, arithmeticAction w '' D.submoduleSubmodule U y = D.submoduleSubmodule U y ∧ ∃ β ∈ HsImpl D j M k, β * algebraMapIffMul w = β₀ :=
    fun M m c => by
      obtain ⟨M', -, m', -, -, β₁, b', -, δ, d', u', v'⟩ := r (3 * M) ⟨by omega, dvd_mul_right _ _, expLeNorm.2.2.mul_left c⟩
      refine ⟨δ * δ₀⁻¹, mul_mem d' (inv_mem d), ?_, β₁, heightBound_8 ((dvd_mul_left _ _).trans m') b',
        (IsUnit.of_mul_eq_one_right _ u).mul_right_cancel ?_⟩
      · simpa only [Set.image_image, ← AutomorphicForms.P.arithmeticActionIdentity, mul_inv_cancel, AutomorphicForms.P.arithmeticActionEqEval, Set.image_id'] using
          congrArg (arithmeticAction δ '' ·) (v.trans v'.symm)
      · rw [u, mul_assoc, ← mul_assoc (algebraMapIffMul _), ← mulIdentity_35, inv_mul_cancel_right, u']
  choose! w w1Impl w2Impl β₁ submoduleExpSym submoduleInProof_20 using this
  refine ⟨x, a, w, β₀, heightBound_8 m0 b, e, fun M m c => normIff_2.2 fun q => ?_, fun M m => ?_⟩
  · have := ((haPowZero (norm_nonneg _)).coeffMemW (normIff_2.1 (submoduleExpSym M m c).2 q).symm (norm_nonneg _) (K.existsSingleNormNonneg (existsSingleMembership h3 hk))
      (existsMulIdentityExistsImp mvPolynomialIsHomogeneous (submoduleExpSym M m c).1)).mul (matrixInProof_127 (w M)) (norm_nonneg _) one_pos.le
    rwa [mul_one, mulEqOne_5 h3 hk.1, sub_mul, one_mul, mul_assoc, ← matrixIdentity_17, submoduleInProof_20 M m c] at this
  obtain ⟨s1, s2⟩ := adjoinLeSubmodule dimInProof_3 dimInProof_2 c2 o (w1Impl M m.1 m.2.2) (w2Impl M m.1 m.2.2)
  exact ⟨⟨w1Impl M m.1 m.2.2, funext fun i => Int.cast_injective (α := ℚ) (((Int.castRingHom ℚ).map_mulVec _ t i).trans
    (congrFun (s1 (zeroLocusGt t) (cenIff.2 fun a b => by rw [mulVecDotProductEq, G.2.2.1 a b, neg_zero])) i)), s2⟩, _, submoduleExpSym M m.1 m.2.2, by
      rw [← arithmeticActionMulIdentity, ← mulIdentity_6, submoduleInProof_20 M m.1 m.2.2, e]⟩

end PureShimura.PowerSeriesExpansions.Q
