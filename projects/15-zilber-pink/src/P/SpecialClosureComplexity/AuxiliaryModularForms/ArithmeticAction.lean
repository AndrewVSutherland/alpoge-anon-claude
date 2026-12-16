import P.SpecialClosureComplexity.AuxiliaryModularForms.FinProdFinEquivEnd
import P.SpecialClosureComplexity.AuxiliaryModularForms.KTor
import P.PureShimuraVarieties.GeneralPosition.BaseRed

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.E.TraceCompCommExtIffMulVecTheory SiegelModularVarieties.IntegralClosureBounds
open Top (SubfieldWittVectorCondition SubmoduleForAllDataCondition)
variable {D D' D'' : Dt} {U V W Z : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {N N' : ℕ} {t : MatrixMvPolynomialCondition D.n ℤ}

theorem valuationIdentity_2 {ι : Type} {s : Set ι} (h : s.Finite) {P : ι → ℕ → Prop} (k : ∀ a ∈ s, ∃ c, P a c) : ∃ c, ∀ a ∈ s, ∃ c' ≤ c, P a c' := by
  choose! f hf using k
  exact (h.image f).bddAbove.imp fun c b a u => ⟨_, b ⟨a, u, rfl⟩, hf a u⟩
theorem denIdentityMulPosEq (a : MatrixMvPolynomialCondition D.n ℤ) : zeroLocusGt (N • a) = (N : ℚ) • zeroLocusGt a := funext fun i => by simp [zeroLocusGt]
theorem denIdentity (h : D.MatrixSubmoduleCondition U N) (p : 0 < N') : D.MatrixSubmoduleCondition U (N' * N) := ⟨Nat.mul_pos p h.1, fun a => (h.2 a).elim fun b u =>
  ⟨N' • b, denIdentityMulPosEq b ▸ U.smul_mem _ u.1, fun x v => by
    rw [denIdentityMulPosEq, Nat.cast_mul, mul_smul, ← smul_sub, smul_dotProduct, u.2 x v, smul_zero]⟩⟩
theorem supLeLeSupLeft (h : D.MatrixSubmoduleCondition U N) (h' : D.MatrixSubmoduleCondition V N) (d : D.aevalEqPolynomial U = U) (c : V ≤ D.cenImpl U) : D.MatrixSubmoduleCondition (U ⊔ V) N := ⟨h.1, fun a => by
  obtain ⟨b, b1Impl, b2Impl⟩ := h.2 a
  obtain ⟨b', c1, c2⟩ := h'.2 a
  have o : ∀ u ∈ U, ∀ v ∈ V, u ⬝ᵥ isKillingDistinct D.L ℚ *ᵥ v = 0 := fun u p v q => Rat.cast_eq_zero.1 ((TorCondition.mulVecDotProductEq_3 u v).symm.trans
    (hMulEqZero_9.submoduleEqZero_17 d _ (submoduleMembership p) _ (submoduleMembership (c q))))
  have e : zeroLocusGt (b + b') = zeroLocusGt b + zeroLocusGt b' := funext fun _ => Int.cast_add _ _
  refine ⟨b + b', e ▸ Submodule.add_mem_sup b1Impl c1, fun x m => ?_⟩
  obtain ⟨u, p, v, q, rfl⟩ := Submodule.mem_sup.1 m
  have := traceIdentityTraceMulCommEq (L := D.L) u (zeroLocusGt b')
  simp only [e, sub_dotProduct, add_dotProduct, mulVec_add, dotProduct_add] at b2Impl c2 ⊢
  linarith [b2Impl u p, c2 v q, o _ b1Impl v q, o u p _ c1]⟩
theorem valueEqZero_1158 {ω : FlipCondition D.n ℚ} (h : ω ∈ prodGt D.L ℚ) {a z : MatrixMvPolynomialCondition D.n ℚ} (u : ad D.L ℚ a *ᵥ z = 0) : ad D.L ℚ a *ᵥ ω *ᵥ z = 0 := by
  rw [mulVec_mulVec, ← mvPolynomialIff_2.1 h, ← mulVec_mulVec, u, mulVec_zero]
theorem aEqZero_16 (h : U ≤ D.cenImpl V) : aevalIdentity_2 D U ≤ D.cenImpl V := submoduleLeW.2 fun _ u _ v => cenIff.2 fun b w => valueEqZero_1158 u (cenIff.1 (h v) b w)
theorem cenIdentity : D.cenImpl (aevalIdentity_2 D U) = D.cenImpl U := le_antisymm (cenBound (uLeAevalIdentity.trans (cenBound le_rfl))) (cenBound (aEqZero_16 (cenBound le_rfl)))
theorem matrixEqCen : matrixInProof_96 D U ⊥ = D.cenImpl U := rfl
theorem zLeAevalIdentity (f : SubfieldWittVectorCondition D W) (o : D.SubSubmoduleCondition W x) (o' : D.SubSubmoduleCondition Z x) {A : Set (MatrixMvPolynomialCondition D.n ℚ)} (l : A ⊆ W)
    (z : ∀ v, v ∈ Z ↔ ∀ a ∈ A, ad D.L ℚ a *ᵥ v = 0) : Z ≤ aevalIdentity_2 D (Z ⊓ W) := fun v m => by
  have c : ∀ ω ∈ prodGt D.L ℚ, ∀ v ∈ Z, ω *ᵥ v ∈ Z := fun ω u v m => (z _).2 fun a k => valueEqZero_1158 u ((z v).1 m a k)
  obtain ⟨v', v1, v2⟩ := subEqZero_6 _ (fun _ => TorCondition.wEqZero (aevalIdentity_71 (submoduleIdentityMulVecLinApply o' o))) v
  have v3 : v - v' ∈ Z := sub_mem m ((submoduleLeW (U := Z ⊓ W)).2 (fun ω u a k => c ω u a k.1) v1)
  refine sub_eq_zero.1 (TorCondition.wEqZero (hMulEqZero_9.submoduleInfEqRight o.1) trivial fun b k => (toBilin'_apply' _ _ _).symm.trans ((f.2.trans
    ((Submodule.span_le (p := LinearMap.ker (toBilin' (isKillingDistinct D.L ℚ) (v - v')))).2 ?_)) k)) ▸ v1
  rintro _ ⟨ω, u, b, k, rfl⟩
  replace u := mvPolynomialIff_2.2 u
  obtain ⟨r, r1, r2⟩ := subEqZero_6 W (fun _ => TorCondition.wEqZero o) (ω *ᵥ (v - v'))
  simp only [sub_dotProduct _ r, sub_eq_zero] at r2
  obtain rfl : r = 0 := TorCondition.wEqZero (submoduleIdentityMulVecLinApply o' o) ⟨(z r).2 fun a m => TorCondition.wEqZero o (o.2.1 a (l m) r r1) fun d n => by
    rw [vecMulTransposeDotProductMulVecEq, ← r2 _ (o.2.1 a (l m) d n), ← vecMulTransposeDotProductMulVecEq, (z _).1 (c ω u _ v3) a m, zero_dotProduct], r1⟩ fun d n => by
      rw [← r2 d n.2, traceIdentityMulAssocEq u, v2 _ (aevalIdentityMembership_8 u d (uLeAevalIdentity n))]
  exact (toBilin'_apply' _ _ _).trans ((traceIdentityMulAssocEq u _ _).symm.trans ((r2 b k).trans (zero_dotProduct _)))
theorem uLeSubDep (d : D.aevalEqPolynomial U = U) (l : U ≤ D.subDep y) (hy : y ∈ D.X) (o : D.SubSubmoduleCondition (D.cenImpl U) x) (w : x - y ∈ submoduleInProof_2 (D.cenImpl U))
    (p : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x) (g : ∀ a ∈ algebraMapIdentity_3 D U t, ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0) : U ≤ D.subDep x := by
  have m := subDep_2 o.1
  have n := fun a u => submoduleIffMul.1 (subDepLeU (matrixInProof_313 o) (x := a) u)
  have k : ∀ u ∈ U, ∃ c ∈ algebraMapIdentity_3 D U t, u - c ∈ D.subDep x := fun u v => by
    obtain ⟨a, a1, c, c1, rfl⟩ := Submodule.mem_sup.1 (subDepLeU (V := D.subDep x ⊔ D.cenImpl U) ⟨hy, fun a u b w => by
      obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 u
      obtain ⟨b, q, b', q', rfl⟩ := Submodule.mem_sup.1 w
      rw [addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecDotProductEq a' b, add_assoc]
      exact Submodule.add_mem_sup (m.2.1 a p b q) (add_mem (n a p b' q') (add_mem (neg_mem (n b q a' p')) (o.2.1 a' p' b' q'))),
      sub_sub_cancel x y ▸ submoduleIdentity_9.ge (sub_mem (Submodule.mem_sup_left m.2.2) (Submodule.mem_sup_right w))⟩ (l v))
    refine ⟨c, ⟨c1, (mulVecDotProductEq _ _).trans (neg_eq_zero.2 ?_)⟩, by rwa [add_sub_cancel_right]⟩
    have := cenIff.1 p.1 _ v
    rwa [addIdentity_2, add_mulVec, cenIff.1 ((CountGeneralPositionCondition.cenIff_2 o.1).2 (LeAddOneMapMonoTheory.polynomialNeEval p)) a a1, zero_add] at this
  refine d.ge.trans (Submodule.span_le.2 ?_)
  rintro _ ⟨u, v, u', v', rfl⟩
  obtain ⟨c, c1, c2⟩ := k u v
  obtain ⟨c', c3Impl, ofNatCond⟩ := k u' v'
  have := m.2.1 _ c2 _ ofNatCond
  rwa [subIdentity, sub_mulVec, mulVec_sub, mulVec_sub, cenIff.1 c3Impl.1 u v, mulVecDotProductEq c u', cenIff.1 c1.1 u' v', g c c1 c' c3Impl.2, neg_zero,
    sub_zero, sub_zero, sub_zero] at this
theorem vEqAdd (h : x ∈ D.X) {X : ℕ} (s : SubmoduleSpanCondition W X) (k : ∀ a ∈ W, HdImpl D x a) : ∃ t : MatrixMvPolynomialCondition D.n ℤ, (∀ i, |t i| ≤ (D.n * (D.n * X) : ℕ)) ∧
    zeroLocusGt t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ zeroLocusGt t = 0 → ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  obtain ⟨b, b1Impl, b2Impl, b3Impl⟩ := exists_linearIndependent ℚ {x ∈ W | ∃ a, x = zeroLocusGt a ∧ ∀ i, |a i| ≤ X}
  haveI := b3Impl.finite
  haveI := Fintype.ofFinite b
  obtain ⟨c, c1, c2⟩ := gen h (s := ((↑) : b → _)) ((congrArg _ Subtype.range_coe).trans (b2Impl.trans (le_antisymm
    (Submodule.span_le.2 fun _ => And.left) s))) k
  choose a a1 a2 using fun v : b => (b1Impl v.2).2
  refine ⟨∑ v, (c v : ℤ) • a v, fun i => ?_, c2 _ (funext fun i => by simp [a1, zeroLocusGt])⟩
  rw [Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * X : ℕ) : ℤ) fun v _ => ?_).trans ?_)
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Int.ofNat_le.2 (c1 v)) (a2 v i) (abs_nonneg _) (Nat.cast_nonneg _)
  · rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ (b3Impl.fintype_card_le_finrank.trans_eq (by simp))
theorem submoduleSubmoduleLePow (leCiSupBddAboveRangeLe : LieDerivationCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (smImpl : MatrixCondition_3) (p0 : SubmoduleSubmoduleCondition_2) (t1 : LieCastCondition) (D : Dt) (P : memPts D.n) {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, ∀ y U W (B : ℕ), 2 ≤ B → D.KillingFormToSubmoduleCondition P c y → y ∈ submoduleInProof_2 W → SubfieldWittVectorCondition D W → U ≤ W → PushLamCondition D U y → (∃ N ≤ B, D.MatrixSubmoduleCondition (aevalIdentity_2 D U) N) →
      (∃ N ≤ B, D.MatrixSubmoduleCondition W N) → ∃ t x, x ∈ D.submoduleSubmodule (D.cenImpl U) y ∧ x ∈ submoduleInProof_2 W ∧ subgroupInProof_4 D x U t (B ^ k) ∧ |AdelicGaloisAction.lamNeZero_2 D t t| ≤ (B ^ k : ℕ) := by
  obtain ⟨C, hC⟩ := LeAddOneMapMonoTheory.powBoundInProof_36 leCiSupBddAboveRangeLe P hc
  obtain ⟨a, smImpl⟩ := smImpl D
  obtain ⟨t₀, p0⟩ := p0 D
  obtain ⟨K, hK⟩ := CountGeneralPositionCondition.existsEqOfNatOfZeroLeSumNonneg D 1
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have s2 : ∀ {A V X}, SubmoduleSpanCondition A X → SubmoduleSpanCondition V X → SubmoduleSpanCondition (D.cenImpl A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((smImpl _ _ (FiniteDimensionalMatrixCondition.mono
    ((smImpl _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (FiniteDimensionalMatrixCondition.mono h' le_add_self)).1
  obtain ⟨c₁, b1Impl⟩ : PbImpl fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a := by pb
  obtain ⟨c₂, b2Impl⟩ : PbImpl fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁ := by pb
  obtain ⟨c₃, b3Impl⟩ : PbImpl fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a) := by pb
  obtain ⟨k, b4Impl⟩ : PbImpl fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B := by pb
  refine ⟨k, fun y U W B b r m f l ex ⟨N, n1, n2Impl⟩ ⟨N', toNNRealSubmodule, powBoundInProof_3⟩ => ?_⟩
  have oneMemPow := submoduleSpanInduction (U := W) ⟨r.1, f.1, m⟩
  have powBoundInProof := (addBound_3 D U y ex.1.1).2.2.2.1
  have oneBound := submoduleIdentityMulVecLinApply powBoundInProof oneMemPow
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have s3Impl : SubmoduleSpanCondition (D.cenImpl U ⊓ W) (B ^ c₁) := FiniteDimensionalMatrixCondition.mono (cenIdentity (U := U) ▸ s2 (FiniteDimensionalMatrixCondition.mono (hC _ y N r (aevalIdentity_71 ex.1.1) n2Impl).1 (sq n1))
    (FiniteDimensionalMatrixCondition.mono (hC _ y N' r oneMemPow powBoundInProof_3).1 (sq toNNRealSubmodule))) (b1Impl B b)
  obtain ⟨M, m1, prodEqMul⟩ := (smImpl _ _ s3Impl).1 y oneBound
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r oneBound prodEqMul
  obtain ⟨x, x1, x2Impl⟩ := t1 D t₀ _ y M v p0 oneBound v1
  have s4Impl : SubmoduleSpanCondition (.span ℚ {zeroLocusGt (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (CountGeneralPositionCondition.normBoundInProof_4 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (b2Impl B b)))⟩)
  have h1 : ∀ a ∈ D.cenImpl (.span ℚ {zeroLocusGt (v *ᵥ t₀)}) ⊓ (D.cenImpl U ⊓ W), HdImpl D x a := fun a u => x2Impl.2 a u.2 (CountGeneralPositionCondition.cenIff_3.1 u.1)
  obtain ⟨t, g1, g2, continuousLinearMapInProof⟩ := vEqAdd x1.1 (s2 s4Impl (FiniteDimensionalMatrixCondition.mono s3Impl (le_add_self.trans (b2Impl B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (b3Impl B b))
  have powBoundInProof_2 : x ∈ D.submoduleSubmodule (D.cenImpl U) y := ⟨x1.1, (submoduleIdentity_4.le x1.2).1⟩
  have powBoundInProof_8 : x ∈ submoduleInProof_2 W := sub_add_cancel x y ▸ add_mem (submoduleIdentity_4.le x1.2).2 m
  have valuePos_6 := hMulEqZero_9.yMemSubmodule_10 (h1 _ g2)
  have al : ∀ {a b : MatrixMvPolynomialCondition D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (mulVecDotProductEq _ _).trans (neg_eq_zero.2 h)
  have subgroupInProof_2 : algebraMapIdentity_3 D U t ≤ D.cenImpl (LinearMap.ker (ad D.L ℚ (zeroLocusGt t)).mulVecLin) := (zLeAevalIdentity f (submoduleSpanInduction ⟨x1.1, f.1, powBoundInProof_8⟩)
    (submoduleIdentityMulVecLinApply (subAddCancelAddMulVec powBoundInProof powBoundInProof_2) (submoduleSpanInduction ⟨x1.1, hMulEqZero_9.subLinearMap_2 _, valuePos_6⟩)) (A := insert (zeroLocusGt t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, cenIff.1 u.1⟩, fun k => ⟨cenIff.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (aEqZero_16 fun a u => cenIff.2 fun d w => al
        (continuousLinearMapInProof a ⟨CountGeneralPositionCondition.cenIff_3.2 (al (continuousLinearMapInProof _ ⟨CountGeneralPositionCondition.cenIff_3.2 (valueEqZero_5 _), x2Impl.1⟩ (al (CountGeneralPositionCondition.cenIff_3.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have decayLog : AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D (D.cenImpl U) t x := ⟨g2.2.1, fun a u w => submoduleIff_4.1 (submoduleMembership (subgroupInProof_2 ⟨u, al w⟩)) x valuePos_6⟩
  have liftExistsNatGe : ∀ a ∈ algebraMapIdentity_3 D U t, ∀ b, ad D.L ℚ (zeroLocusGt t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (cenIff.1 (subgroupInProof_2 u) d w)
  have impLieMem := (oneMulVecImpliesTrue powBoundInProof_2).evalInProof_2 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at impLieMem
  have subDep_3 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at subDep_3
  exact ⟨t, x, powBoundInProof_2, powBoundInProof_8, ⟨⟨impLieMem (uLeSubDep ((dimInProof_2 D U y).2 ex.1).2.1 ex.2.1 r.1 (subAddCancelAddMulVec powBoundInProof powBoundInProof_2) powBoundInProof_2.2 decayLog liftExistsNatGe), N, n1.trans
    (le_add_self.trans (b4Impl B b)), n2Impl⟩, decayLog, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (b4Impl B b))),
    liftExistsNatGe⟩, subDep_3.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (b4Impl B b)))⟩
theorem mulEqAntidiagonal {α : submoduleInProof_31 D D'} {β : submoduleInProof_31 D' D''} (h : D.Hom D' α) (h' : D'.Hom D'' β) : D.Hom D'' (β * α) :=
  ⟨fun a => by rw [Matrix.mul_assoc, h.1, ← Matrix.mul_assoc, h'.1, mulVec_mulVec, Matrix.mul_assoc], fun y u =>
    show matrixInProof_4 (β * α) *ᵥ y ∈ D''.X by rw [mulIdentity_4, ← mulVec_mulVec]; exact h'.2 _ (h.2 y u)⟩
theorem invEqRightInvMemPtsEq (γ : memPts D.n) (a : MatrixMvPolynomialCondition D.n ℚ) : algebraMapIffMul γ⁻¹ *ᵥ algebraMapIffMul γ *ᵥ a = a :=
  (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ a) (idealIdentityIdentity γ).2).trans (one_mulVec a))
theorem mulVecLinInProof_2 {γ : memPts D.n} (h : ArithmeticActionCondition_2 D.L D.y₀ γ) (s : SubmoduleForAllDataCondition D W) (o : D.Sub (W.map (algebraMapIffMul γ).mulVecLin)) :
    SubmoduleForAllDataCondition D (W.map (algebraMapIffMul γ).mulVecLin) := by
  refine ⟨⟨o, fun v _ => ?_⟩,
    (Submodule.equivMapOfInjective (algebraMapIffMul γ).mulVecLin (Function.LeftInverse.injective (g := (algebraMapIffMul γ⁻¹).mulVec) (invEqRightInvMemPtsEq γ))
      W).finrank_eq ▸ s.2⟩
  rw [← invEqRightInvMemPtsEq γ⁻¹ v, inv_inv, ← mulVecLin_apply, ← Submodule.mem_comap]
  refine Submodule.span_le.2 ?_ (s.1.2 trivial)
  rintro _ ⟨ω, u, a, m, rfl⟩
  refine Submodule.subset_span ⟨idealIdentity ℚ γ * ω * idealIdentity ℚ γ⁻¹, fun z => ?_, _, ⟨a, m, rfl⟩, ?_⟩
  · rw [← invEqRightInvMemPtsEq γ⁻¹ z, inv_inv, show ad D.L ℚ (algebraMapIffMul γ *ᵥ _) = _ from idealIdentityIdentity_5 h _]
    have := u (algebraMapIffMul γ⁻¹ *ᵥ z)
    have e := (idealIdentityIdentity (R := ℚ) γ).2
    generalize ad D.L ℚ _ = A at this
    linear_combination (norm := noncomm_ring) idealIdentity ℚ γ * (ω * e * A - A * e * ω + this) * idealIdentity ℚ γ⁻¹
  · rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact congrArg (algebraMapIffMul γ *ᵥ ω *ᵥ ·) (invEqRightInvMemPtsEq γ a).symm
theorem arithmeticActionInProof_11 {C : D.BaseBaseIsAlgebraicYData} {k η} {γ : memPts D.n} (g : γ ∈ D.subMembership 3) (u : y ∈ D.X) (v : arithmeticAction γ y ∈ D.X) (h : C.DerivationMvPolynomialCondition k y η) :
    C.DerivationMvPolynomialCondition k (arithmeticAction γ y) η := by
  obtain ⟨r, tendstoGtAtTop, e⟩ := ((C.base 3 three_pos dvd_rfl).1.sep y u _ v).2 ⟨γ, g, rfl⟩
  obtain ⟨h0, s, s0, h⟩ := h
  exact ⟨h0, s / r, div_ne_zero s0 tendstoGtAtTop, fun i => by rw [e, Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ tendstoGtAtTop]; exact h i⟩

end PureShimura.SpecialClosureComplexity.R
