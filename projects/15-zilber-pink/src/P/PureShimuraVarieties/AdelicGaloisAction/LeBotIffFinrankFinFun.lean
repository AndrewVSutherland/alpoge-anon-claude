import P.PureShimuraVarieties.LieLattices.Ext
import P.IntegralShimuraModels.AutomorphicGradedModel.RingHomEqSupport
import P.PureShimuraVarieties.AdelicGaloisAction.ValueEqZero
import P.PureShimuraVarieties.AdelicGaloisAction.FractionRingAlgebraMap
import P.PureShimuraBounds.AlgebraicPointConditions.InfinitePlace

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.MulVecNegTopTheory
open Module Matrix PureShimura.L PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.CountGeneralPositionCondition

theorem hmapImpl (fib : IdealMvPolynomialCondition_3) (lieClosure : F.LieClosureCondition) (pd : divisorsImageImage) (lp : SubMembershipMemPtsCondition) (canonicalHeights_4 : TypCondition) (sp : MvPolynomialSubgroupCondition) (natDegreeEqQ : PtsFullCondition) (S : EvenAevalIdentityValuationData) : E.SubalgebraFinrankCondition_2 S := by
  intro D D' α h
  have l : D'.subDep 0 ≤ ⊥ := sInf_le ⟨(TorCondition.submoduleMemBot (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := LieFibTheory.kLeFinrank (z := 0) fib lieClosure pd lp canonicalHeights_4 sp natDegreeEqQ (S.C D) (S.C D') h.1 ⟨by rw [valueEqZero, Matrix.zero_mul],
    iffSubmoduleMemBot.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, c3Impl, -, s, s0, ofNatCond⟩ := hc y k η a b
  rw [add_zero] at c3Impl ofNatCond
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), c3Impl, by positivity, s, s0, fun i => ⟨(ofNatCond i).1, (ofNatCond i).2.1,
    fun σ => ((ofNatCond i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : Dt} {U : CoeffConstantZeroCondition D.n} {y : MatrixMvPolynomialCondition D.n ℝ}
theorem uEqBot (t : D.valuationPrimes U y) (k : ∀ w ∈ submoduleInProof_2 U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (TorCondition.submoduleMemBot t.1.1).2.1 fun w hw => by
    have := mulVecLinApplyMulVecMulVecEq t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem idealIdentity_3 (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (sp : MvPolynomialSubgroupCondition) (h : Minimal (fun V => D.valuationPrimes V y ∧ V ≠ ⊥) U) {V : CoeffConstantZeroCondition D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := submoduleMembership_3 (L := D.L) (W := submoduleInProof_2 V) fun x a v b => submoduleMembership (id x a v b)
  have n : D.SubSubmoduleCondition V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (addBound_3 D U y t.1).2.2.1
    have := submoduleIff_4.1 a2 _ (submoduleMembership (le b))
    rw [mulVecDotProductEq, neg_eq_zero, subIdentity, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (submoduleMembership b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (dimInProof_2 D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((dimInProof_3 D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : submoduleInProof_2 V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := finrankEqMinpolyIdentity a2.1
    rw [show submoduleInProof_2 (⊥ : CoeffConstantZeroCondition D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => SubmoduleCondition_4.xEqZero_3 a.1, finrank_bot] at this
    rw [finrankEqMinpolyIdentity n]
    omega)
  have k : ∀ v ∈ submoduleInProof_2 V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨wMembership n.2.2 v a, v, rfl⟩
  have c : U ≤ D.cenImpl V := t.2 _ (addBound_3 D V y n).2.2.2.1.2.1 fun w a => submoduleIff_4.2 fun v b => by
    have j := arithmeticEqMvPolynomial (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [mulVecLinApplyMulVecMulVecEq t.1.1 a.2, k v b, valueEqZero, zero_mulVec, zero_add, mulVecDotProductEq v, mulVec_neg, k _ (ir _ (wMembership t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := xEqZero_13 sp t.1 ((dimInProof_2 D U y).2 t).2.1 (submoduleMembership (le a)) (submoduleMembership (cenIff.2 fun x b => by
    rw [mulVecDotProductEq, cenIff.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem logLeFinrank : {x | ∃ β : PrimrecConstCondition D.n D₁.n ℚ, β.rank = D₁.n ∧ subalgebraInProof_9 D₁ D ⊤ β x y}.Countable := by
  have : Countable (PrimrecConstCondition D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (xEqZero_2 D₁.mem (ext_iff_mulVec.2 fun v => (wMembership (W := ⊥) (fun z _ => ?_) v yMemSubmodule).trans
    (zero_mulVec v).symm))
  rw [subIdentity, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact injectiveMatrix_8 r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem specIdentity_2 (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (m0 : modelInProof_2) (k : K) (addBound_2 : TorsionValuationSubringCondition) (canonicalHeights_4 : TypCondition) {T₁ : ExpSymYData D₁} {T : ExpSymYData D} (p : Pair T₁ T)
    {φ : PrimrecConstCondition D.n D₁.n ℤ} {y₁ σ u u₁} (pderivGt : subalgebraInProof_9 D₁ D ⊤ (isAlgebraicIff φ) y₁ y) (m₁ : T₁.SrcTgtCoreConditionToRData σ y₁ y₁ u₁) (m : T.SrcTgtCoreConditionToRData σ y y u) (N : ℕ)
    (hN : 0 < N) : expSym N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, valuationLtOne_3, matrixInProof, co⟩ := p
  obtain ⟨G, grImpl⟩ := (canonicalHeights_4 D₁ D E e valuationLtOne_3).1 ⊤ (isAlgebraicIff φ)
  obtain ⟨b, b1Impl, b2Impl⟩ := valuationPrimesExpSym f3Impl addBound_3 m0 k addBound_2 co ((matrixInProof σ _ _ fun N => fromBlocksIdentity e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => expSym_3⟩) ((((canonicalHeights_4 D₁ D E e valuationLtOne_3).2.2 _ _ G grImpl).2.2 _ _).2 pderivGt) N hN (degreeOfEqMinpoly e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((grImpl _).2 ⟨zeroLocusGt (Pi.single j 1), trivial, by
      rw [← castInProof]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [degreeOfEqMinpoly, zeroLocusGt]⟩)
  obtain ⟨x, -, hx⟩ := (grImpl _).1 b1Impl
  obtain rfl : zeroLocusGt (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [degreeOfEqMinpoly])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← castInProof]; simp [degreeOfEqMinpoly, zeroLocusGt]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [fromBlocksIdentity, degreeOfEqMinpoly, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using b2Impl (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [fromBlocksIdentity, degreeOfEqMinpoly, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using b2Impl (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem injAddBound (auImpl : SiegelModularVarieties.F.SubfieldCountableCondition_2) (f3Impl : hscalarImpl) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (sp : MvPolynomialSubgroupCondition) (m0 : modelInProof_2) (k : K) (prodEqZero : RankMulVecLinCondition)
    (addBound_2 : TorsionValuationSubringCondition) (pc : submoduleInProof_14) (canonicalHeights_4 : TypCondition) (grImpl : PairSubalgebraCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (S : EvenAevalIdentityValuationData) : E.MinimalValuationPrimesCondition S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := valueEqZero_126 addBound_3 sp t.1 ((dimInProof_2 D U y).2 t).2.1
  have iq := linearMapEqBot inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have colIdentity : ∀ x x', isAlgebraicIff φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (isAlgebraicIff φ *ᵥ x) *ᵥ isAlgebraicIff φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, castInProof_8 hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ matrixInProof_4 (isAlgebraicIff φ) *ᵥ v = matrixInProof_4 (isAlgebraicIff φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [subIdentity, Matrix.sub_mul, sub_eq_zero, ← castInProof_8 hom] at z
    rw [matrixEqCast_2, mulVec_mulVec, z, mulVec_mulVec]
  have auxTerm := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have toFunFinsupp := uEqSubmodule la
  have pderivGt : subalgebraInProof_9 D₁ D ⊤ (isAlgebraicIff φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => yMemSubmodule⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => colIdentity x x', by
      rw [← matrixIdentity_8, e]⟩⟩
    refine (auxTerm ((toFunFinsupp.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, colIdentity x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [toFunFinsupp, submoduleIdentity_3] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← mulVecLinApplyMulVecMulVecEq t.1.1 d, mulVecLin_apply, e, e, submoduleIdentity_3]
      exact ⟨_, b ⟨yMemSubmodule, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (uEqBot t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [toFunFinsupp, submoduleIdentity_3] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, valueEqZero, zero_mulVec, mulVec_zero]
  · refine (idealIdentity_3 addBound_3 dimInProof_3 dimInProof_2 sp h (V := V.map (isAlgebraicIff φ).mulVecLin) ((Submodule.map_mono le_top).trans toFunFinsupp.ge) ?_).imp
      (fun b => auxTerm (b.trans (Submodule.map_bot _).symm)) fun b => auxTerm (b.trans toFunFinsupp)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := toFunFinsupp.le c
    exact ⟨_, a x v d, colIdentity x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have fkImpl := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => algebraicNumbersIffIsAlgebraic.1 (isAlgebraicAlgebraMap ((auImpl _ algebraicNumbersCountable).2.1 _
      (((logLeFinrank (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (univPiFinset D C k₀ y hk).2.1 σ fun a b => s a (algebraicNumbersIffIsAlgebraic.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (algebraicNumbersIffIsAlgebraic.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, b1Impl, -, b2Impl, ⟨d, A, B, d0, b3Impl, b4Impl, pointSubmoduleLePow⟩, -⟩ := grImpl D₁ D (linExpSym C₁) (linExpSym C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) pderivGt m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (b2Impl.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (linExpSym C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (linExpSym C) σ y y u m).1
    refine ⟨x, ⟨β, ((prodEqZero D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, b3Impl, b4Impl, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), b1Impl⟩,
      (mulDivMulLeftMulNeZeroIffLeftEq (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := pointSubmoduleLePow N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => specIdentity_2 f3Impl addBound_3 m0 k addBound_2 canonicalHeights_4 (pc _ _ C₁ C) pderivGt m₁ m⟩

end PureShimura.Top.MulVecNegTopTheory
