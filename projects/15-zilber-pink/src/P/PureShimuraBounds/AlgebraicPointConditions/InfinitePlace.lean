import P.SpecialClosureComplexity.AuxiliaryModularForms.SpanIff
import P.PureShimuraBounds.AlgebraicPointConditions.Restrict
import P.PureShimuraVarieties.HermitianSymmetricDomains.CanonicalHeights
import P.PureShimuraVarieties.HermitianSymmetricDomains.InjMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
open Matrix Module PureShimura.L PureShimura.Dt
open SiegelModularVarieties (IdealIndRenameBindData)

variable {D : Dt} {y : MatrixMvPolynomialCondition D.n ℝ}

theorem isoIdentity {α : FlipCondition D.n ℚ} (h : D.subsemiringDep D α) (m : ℕ) : D.subsemiringDep D (α ^ m) := by
  have u : IsUnit α := mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
    (h.1.trans (finrank_fin_fun ℚ).symm)))
  refine ⟨(rank_of_isUnit _ (u.pow m)).trans (Fintype.card_fin _), rfl, ?_⟩
  induction m with
  | zero => exact ⟨fun x => by simp, fun x hx => by
      rw [pow_zero, show (1 : FlipCondition D.n ℚ).map _ = 1 from matrixEqOne, one_mulVec]; exact hx⟩
  | succ m ih =>
    rw [pow_succ']
    refine ⟨MvPolynomialIsHomogeneousCondition.mul h.2.2.1 ih.1, fun x hx => ?_⟩
    rw [show (α * α ^ m).map _ = _ from mulIdentity_4 α _, ← mulVec_mulVec]
    exact h.2.2.2 _ (ih.2 x hx)

theorem powIdentity_42 {α : FlipCondition D.n ℚ} (h : matrixInProof_4 α *ᵥ y = y) (m : ℕ) : matrixInProof_4 (α ^ m) *ᵥ y = y := by
  induction m with
  | zero => rw [pow_zero, matrixEqOne, one_mulVec]
  | succ m ih => rw [pow_succ', mulIdentity_4, ← mulVec_mulVec, ih, h]

theorem powZeroOneMulVec {T : ExpSymYData D} {σ u} {α β : FlipCondition D.n ℚ} (h : IooCarrierCondition T T σ u u α β) (m : ℕ) : IooCarrierCondition T T σ u u (α ^ m) (β ^ m) := by
  induction m with
  | zero => exact fun M a => ⟨M, a, fun x x' b => by rwa [pow_zero, pow_zero, matrixEqOne, one_mulVec, one_mulVec]⟩
  | succ m ih =>
    intro M a
    obtain ⟨M', b, c⟩ := h M a
    obtain ⟨M'', d, e⟩ := ih M' b
    refine ⟨M'', d, fun x x' f => ?_⟩
    rw [pow_succ', pow_succ', mulIdentity_4, mulIdentity_4, ← mulVec_mulVec, ← mulVec_mulVec]
    exact c _ _ (e x x' f)

open Complex in
theorem traceEqMul_4 (y : MatrixMvPolynomialCondition D.n ℝ) (a : MatrixMvPolynomialCondition D.n ℚ) :
    ((ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) * D.pm y).trace = 2⁻¹ * (I * (lamNeZero_2 D y (isAdicCompleteIdeal a) : ℝ)) := by
  have e1 : (ad D.L ℚ a).map (Rat.cast : ℚ → ℂ) = ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) := Matrix.ext fun i j => by
    simp [ad, comapIdentity, isAdicCompleteIdeal, Matrix.sum_apply]
  have e2 : ((lamNeZero_2 D y (isAdicCompleteIdeal a) : ℝ) : ℂ) = (ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) * D.ofRealIdentity_2 y).trace := by
    rw [ofRealIdentity_2, trace_mul_comm, ← traceIdentity]
    simp [lamNeZero_2, comapIdentity, isKillingDistinct, mulVec, dotProduct]
  have e3Impl : (ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) * D.ofRealIdentity_2 y ^ 2).trace = 0 := by
    obtain ⟨K', k⟩ : ∃ K', isKillingDistinct D.L ℂ * K' = 1 := ⟨_, mul_nonsing_inv _ (detNeZero (R := ℂ) D.mem).isUnit⟩
    have a1 := mulIdentity_13 (L := D.L) (comapIdentity (isAdicCompleteIdeal a))
    have a2 := mulIdentity_13 (L := D.L) (comapIdentity y)
    rw [ofRealIdentity_2, sq]
    generalize ad D.L ℂ (comapIdentity (isAdicCompleteIdeal a)) = A, ad D.L ℂ (comapIdentity y) = Y, isKillingDistinct D.L ℂ = K at *
    have : (A * (Y * Y))ᵀ = -(K * (Y * Y * A) * K') := by
      rw [← mul_one _ᵀ, ← k, transpose_mul, transpose_mul, mul_assoc, ← mul_assoc Aᵀ, a1, mul_assoc, neg_mul, mul_neg,
        mul_assoc K, ← mul_assoc Yᵀ K, a2, neg_mul, neg_neg, mul_assoc K, ← mul_assoc Yᵀ K, a2]
      simp only [neg_mul, mul_assoc]
    refine self_eq_neg.1 ((trace_transpose _).symm.trans ?_)
    rw [this, trace_neg, trace_mul_comm, ← mul_assoc, mul_eq_one_comm.1 k, one_mul, trace_mul_comm]
  rw [e1, e2, pm, mul_smul_comm, mul_sub, mul_smul_comm, trace_smul, trace_sub, trace_smul, e3Impl, sub_zero]
  rfl

theorem matrixIdentityOneLeMulOfOneLeOfOne (m0 : modelInProof_2) (prodEqZero : SubgroupZModCondition) (pc : submoduleInProof_14) (hk : YPairCondition) (el : NumberFieldSubfieldCondition_2) (ta : UltrafilterDerivationCondition) : MeasurableSpaceMeasureCondition_2 := by
  intro D C σ y y' u a a' m h l
  obtain ⟨u', w, -⟩ := (m0 D (linExpSym C) σ y y' u m).1
  obtain ⟨α, Q, a1, a2, -, a4Impl⟩ := el D y (C.wf _ _ _ _ m).1 a h
  obtain ⟨β, b1Impl, b2Impl, b3Impl, b4Impl⟩ := hk D D _ _ σ α y y' y' u u (pc D D C C) a1 m (a2.symm ▸ m)
  obtain ⟨a'', c1, c2⟩ := (prodEqZero D u u' w).2.2.1 a _ (a4Impl ▸ (prodEqZero D u u' w).2.2.2 α β Q b2Impl)
  obtain rfl := (((prodEqZero D u u' w).1 _ _ l).2.2.1 _ _ c1).2.2.2 rfl
  have key : ∀ Q : Polynomial ℚ, σ ((Polynomial.aeval α Q).map (Rat.cast : ℚ → ℂ) * D.pm y).trace =
      ((Polynomial.aeval β Q).map (Rat.cast : ℚ → ℂ) * D.pm y').trace := fun Q => by
    have ad : ∀ A B : FlipCondition D.n ℚ, (A + B).map (Rat.cast : ℚ → ℂ) = A.map Rat.cast + B.map Rat.cast := fun A B =>
      Matrix.ext fun i j => Rat.cast_add _ _
    have smImpl : ∀ (c : ℚ) (A : FlipCondition D.n ℚ), (c • A).map (Rat.cast : ℚ → ℂ) = (c : ℂ) • A.map Rat.cast := fun c A =>
      Matrix.ext fun i j => Rat.cast_mul _ _
    induction Q using Polynomial.induction_on' with
    | add P Q p q => simp only [map_add, ad, add_mul, trace_add, p, q]
    | monomial k c =>
      simp only [Polynomial.aeval_monomial, ← Algebra.smul_def, smImpl, smul_mul_assoc, trace_smul, smul_eq_mul, map_mul,
        map_ratCast]
      rw [ta D C σ _ _ y y' u (isoIdentity a1 k) (isoIdentity b1Impl k) (powIdentity_42 a2 k) (powIdentity_42 b3Impl.symm k) m (powZeroOneMulVec b4Impl k)]
  have := key Q
  rwa [← a4Impl, c2, traceEqMul_4, traceEqMul_4, map_mul, map_inv₀, map_ofNat, mul_right_inj' (inv_ne_zero two_ne_zero)] at this

theorem evalIdentity_174 {u v : ℕ → FlipCondition D.n ℤ} {U U' : CoeffConstantZeroCondition D.n} (c : SupportMonomialCondition u U U') (h : ∀ N, 0 < N → ∃ γ : memPts D.n,
    U'.map (algebraMapIffMul γ).mulVecLin ≤ U' ∧ expSym N (v N) (γ.1 * u N)) : SupportMonomialCondition v U U' := fun N hN a ha => by
  obtain ⟨γ, e1, e2⟩ := h N hN
  obtain ⟨b, hb, e3Impl⟩ := c N hN a ha
  refine ⟨γ.1 *ᵥ b, e1 ⟨_, hb, (TorCondition.castInProof _ _).symm⟩, fun i => ?_⟩
  rw [show v N *ᵥ a - γ.1 *ᵥ b = (v N - γ.1 * u N) *ᵥ a + γ.1 *ᵥ (u N *ᵥ a - b) by
    rw [sub_mulVec, mulVec_sub, mulVec_mulVec, sub_add_sub_cancel]]
  refine dvd_add ?_ ?_ <;> rw [mulVec, dotProduct]
  · exact Finset.dvd_sum fun j _ => (e2 i j).mul_right _
  · exact Finset.dvd_sum fun j _ => (e3Impl j).mul_left _

theorem addBoundLieClosure_3 : CountableConditionCondition := by
  intro addBound_3 dimInProof_3 dimInProof_2 dimInProof_5 lieClosure c2 m0 k c1 addBound_2 mkHu S D
  generalize S.C D = C
  have key : ∀ σ y y' u, C.SrcTgtCoreConditionToRData σ y y' u → finrank ℚ (D.subDep y') ≤ finrank ℚ (D.subDep y) ∧ D.sd y' ≤ D.sd y ∧
      (finrank ℚ (D.subDep y) ≤ finrank ℚ (D.subDep y') → SupportMonomialCondition u (D.subDep y) (D.subDep y')) := fun σ y y' u m => by
    have A := subDep_2 (C.wf _ _ _ _ m).1
    obtain ⟨U, le, tiImpl, e⟩ := (dimInProof_2 D _ y).1 (submoduleSpanInduction A)
    obtain ⟨x, hx, cm⟩ := closure_nonempty_iff.1 ⟨y, (lieClosure D).2.2 _ y A⟩
    have x1 : D.subDep x ≤ D.subDep y := sInf_le (((dimInProof_5 D _ y).1 A).1 x hx).2
    rw [← e] at hx
    obtain ⟨U', hIsIntegralEqMapOfCompEq, a1, a2, a3, a4Impl⟩ := addBound_2 D (linExpSym C) σ y y' u U (c1 D C) m tiImpl
    obtain ⟨x', hx', v, mv, ackBound_2⟩ := a4Impl x hx
    obtain ⟨v', w, hCardEqBy_5, -⟩ := (m0 D (linExpSym C) σ x x' v mv).1
    obtain ⟨valuationBound_23, b1Impl⟩ := mkHu D C σ x x' v mv cm
    have b2Impl := (mkHu D C _ x' x v' hCardEqBy_5 valuationBound_23).2
    have b3Impl : SupportMonomialCondition v U U' := evalIdentity_174 a1 fun N hN => (ackBound_2 N hN).imp fun γ h => ⟨(c2 D U' y' γ h.1 hIsIntegralEqMapOfCompEq h.2.1).1.le, h.2.2⟩
    have up : ∀ {U y x}, D.SubSubmoduleCondition U y → x ∈ D.submoduleSubmodule U y → y ∈ D.submoduleSubmodule (U ⊔ D.subDep x) x := fun n h =>
      ⟨n.1, submoduleIff_2.2 le_sup_left (sub_mem_comm_iff.1 h.2)⟩
    have e1 : D.subDep y = U ⊔ D.subDep x := le_antisymm (sInf_le (((dimInProof_5 D _ x).1 ((dimInProof_5 D U x).2 ((dimInProof_3 D U y tiImpl.1).1 x hx).1).1).1 y
      (up tiImpl.1 hx)).2) (sup_le le x1)
    obtain ⟨n', d1⟩ := (dimInProof_3 D U' y' hIsIntegralEqMapOfCompEq.1).1 x' hx'
    obtain ⟨V, d2⟩ := (dimInProof_5 D U' x').2 n'
    have V' := ((dimInProof_5 D _ x').1 V).1 y' (up hIsIntegralEqMapOfCompEq.1 hx')
    have l' : D.subDep y' ≤ U' ⊔ D.subDep x' := sInf_le V'.2
    have r := (k D v' v (colIdentity_5 w) _ _ ((k D v' v (colIdentity_5 w) _ _ ((k D v v' w _ _ b3Impl).2.2.2.2 a2.le).1).2.1 _ _ b2Impl).2).1
    have b4Impl := ((k D v v' w _ _ b3Impl).2.1 _ _ b1Impl).2
    rw [← e1] at r b4Impl
    refine ⟨(Submodule.finrank_mono l').trans r, ?_, fun h => ?_⟩
    · have d3 := ((dimInProof_5 D _ y').1 V').2.1
      have mulLePow := ((dimInProof_3 D _ x' (submoduleSpanInduction V)).1 y' (up hIsIntegralEqMapOfCompEq.1 hx')).2
      have valuationIdentity_8 := ((lieClosure D).2.1 x' hx'.1).1 valuationBound_23
      have valueEqZero_18 : D.minpolyIdentity U y ≤ D.sd y := ((dimInProof_3 D U y tiImpl.1).2.1 _ (submoduleSpanInduction A) e.le).1
      omega
    · have e2 := Submodule.eq_of_le_of_finrank_le l' (r.trans h)
      rw [← e2] at b4Impl
      refine evalIdentity_174 b4Impl fun N hN => ?_
      obtain ⟨γ, g1, g2, continuousLinearMapInProof⟩ := ackBound_2 N hN
      obtain ⟨z, hz, subgroupInProof_2⟩ := g2.ge (TorCondition.yMemSubmoduleSubmodule V'.1)
      have decayLog := (injMatrix D D _ _ y' ((canonicalHeights D 3).2 _ (((canonicalHeights D 3).1 _).1 (inv_mem g1)).1) hIsIntegralEqMapOfCompEq.1).2.2.2.1
      rw [TorCondition.matrixEqArithmeticAction, show arithmeticAction γ⁻¹ y' = z by rw [← subgroupInProof_2, ← TorCondition.arithmeticActionIdentity, inv_mul_cancel, TorCondition.arithmeticActionEqEval]] at decayLog
      refine ⟨γ⁻¹, decayLog.ge.trans (sInf_le ⟨(subDep_2 V'.1).2.1, ?_⟩), fun i j => ?_⟩
      · exact sub_add_cancel z y' ▸ add_mem (submoduleIff_2.2 (le_sup_left.trans e2.ge) hz.2) (subDep_2 V'.1).2.2
      · have := expSym_8 γ⁻¹.1 continuousLinearMapInProof i j
        rw [← mul_assoc, Units.inv_mul, one_mul] at this
        exact dvd_sub_comm.1 this
  intro σ y y' u m
  obtain ⟨u', -, m', -⟩ := (m0 D (linExpSym C) σ y y' u m).1
  obtain ⟨-, a2, a3⟩ := key σ y y' u m
  obtain ⟨b1Impl, b2Impl, -⟩ := key _ y' y u' m'
  exact ⟨a2.antisymm b2Impl, a3 b1Impl, fun U t => addBound_2 D (linExpSym C) σ y y' u U (c1 D C) m t⟩

theorem algebraicNumbersIffIsAlgebraic {x : ℂ} : x ∈ SiegelModularVarieties.F.AlgebraicNumbersImpl ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
theorem isAlgebraicInProof_25 {F E : Type} [Field F] [Field E] [Algebra F E] {x : E} (h : IsAlgebraic (algebraicClosure F E) x) :
    IsAlgebraic F x := h.restrictScalars F
theorem isAlgebraicAlgebraMap {x : ℂ} (h : IsAlgebraic SiegelModularVarieties.F.AlgebraicNumbersImpl x) : x ∈ SiegelModularVarieties.F.AlgebraicNumbersImpl := algebraicNumbersIffIsAlgebraic.2 (isAlgebraicInProof_25 h)
theorem algebraicNumbersCountable : Countable SiegelModularVarieties.F.AlgebraicNumbersImpl := ((Algebraic.countable ℚ ℂ).mono fun _ => algebraicNumbersIffIsAlgebraic.1).to_subtype

theorem infinitePlaceInProof_6 : SubgroupCanonicalHeightsCondition := by
  intro auImpl k3 lv dimInProof_5 mulVecLinArithmeticAction lieClosure fd t0 ho re al cjImpl S D
  replace cjImpl := cjImpl S D
  generalize S.C D = C at cjImpl ⊢
  obtain ⟨B, hζ⟩ := C.base 3 three_pos dvd_rfl
  replace t0 := t0 D 3 _ _ _ three_pos dvd_rfl B rfl
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have hImageMonoIdentity : ∀ U y, fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U y) ⊆ D.X := by
    rintro U y _ ⟨γ, a, x, b, rfl⟩
    exact TorCondition.aevalMemO (((lv D 3).1 γ).1 a).1 b.1
  have overSpec : ∀ σ : ℂ ≃+* ℂ, σ (C.ζ 3) = C.ζ 3 → ∀ p ∈ D.X, ∃ p', SiegelModularVarieties.F.ClosedConditionDimCondition_2 D.X (C.θ 3) σ p p' ∧ D.sd p' = D.sd p :=
    fun σ h p hp => by
      obtain ⟨p', u, m, c⟩ := (C.ex 3 σ three_pos dvd_rfl h).1 p hp
      exact ⟨p', (C.ex 3 σ three_pos dvd_rfl h).2 p p' u m c, (cjImpl σ p p' u m).1⟩
  refine ⟨(t0.1 _).2 ⟨⊤, D.y₀, ⟨x0, fun _ _ _ _ => trivial, yMemSubmodule⟩, Set.Subset.antisymm
    (fun x h => TorCondition.xInclusion _ _ ⟨h, yMemSubmodule⟩) (hImageMonoIdentity _ _)⟩, fun W h => ?_, fun p h => (t0.2 p h).1,
    fun σ h p hp => (overSpec σ h p hp).imp fun p' e => ⟨e.1, by rw [(t0.2 p' e.1.2.1).2.1, (t0.2 p hp).2.1, e.2]⟩, fun N => ?_⟩
  · obtain ⟨U, y, a, rfl⟩ := (t0.1 W).1 h
    refine ⟨(al D 3 _ _ _ three_pos dvd_rfl B U y (submoduleSpanInduction a)).1, (k3 _ _ D.X (C.θ 3)).2 SiegelModularVarieties.F.AlgebraicNumbersImpl _ {x ∈ D.submoduleSubmodule U y | D.FiniteDimensionalStarCondition x}
      (fun x h => TorCondition.xInclusion _ _ h.1) (fun x h => ⟨B.model.ne x h.1.1, fun i j => isAlgebraicAlgebraMap ((auImpl _ algebraicNumbersCountable).2.1 _
        (((lieClosure D).1.image fun z => C.θ 3 z j / C.θ 3 z i).mono ?_))⟩) fun f hf z => ?_⟩
    · rintro _ ⟨σ, s, rfl⟩
      obtain ⟨x', c, e⟩ := overSpec σ (s _ (algebraicNumbersIffIsAlgebraic.2 hζ)) x h.1.1
      exact ⟨x', ((lieClosure D).2.1 x' c.2.1).2 (e.trans (((lieClosure D).2.1 x h.1.1).1 h.2)),
        (mulDivMulLeftMulNeZeroIffLeftEq c.2.2 j i).trans (map_div₀ σ _ _).symm⟩
    · have c : ContinuousOn f (D.submoduleSubmodule U y) := by
        obtain ⟨_, P, -, -, rfl⟩ := hf
        exact (MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 fun i =>
          ((ho D).2.1 _ (B.differentiableAtGtTop i).1).1.mono fun x h => h.1)
      have z' : Set.EqOn f (fun _ => 0) (D.submoduleSubmodule U y) := Set.EqOn.of_subset_closure z c continuousOn_const (fun x h => h.1)
        fun x h => TorCondition.matrixIdentity_28 h.2 ▸ (lieClosure D).2.2 U x (((dimInProof_5 D U y).1 a).1 x h)
      intro p hp
      have hX := hImageMonoIdentity U y hp
      obtain ⟨γ, g, x, b, e⟩ := hp
      exact (SubmoduleCondition_4.ackMembershipMembership (D := D) ⟨{f}, Set.singleton_subset_iff.2 hf, rfl⟩ ⟨b.1, fun _ e => e ▸ z' b⟩ hX
        ((B.sep x b.1 p hX).2 ⟨γ, g, e⟩)).2 f rfl
  · obtain ⟨c, PP, c0, re⟩ := re D
    refine ((PP.finite_toSet.biUnion fun P _ => fd D P c N c0).image fun U => fixedFieldMemIcc (D.subMembership 3) (D.submoduleSubmodule U 0)).subset ?_
    rintro _ ⟨-, U, y, a, d, rfl⟩
    obtain ⟨γ, g, P, hP, r⟩ := re y a.1
    have u := (((lv D 3).1 γ).1 g).1
    obtain ⟨n, e, -⟩ := TorCondition.algebraicIndependentEqZero lv mulVecLinArithmeticAction u (submoduleSpanInduction a)
    refine ⟨_, Set.mem_biUnion hP ⟨TorCondition.mulVecLinInProof u d, _, r, n⟩, ?_⟩
    rw [TorCondition.matrixIdentity_28 (x := arithmeticAction γ y) (y := 0) (by rw [sub_zero]; exact TorCondition.arithmeticActionMemSubmodule a.2.2)] at e
    simp only [← e]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨δ, h, _, ⟨x, b, rfl⟩, rfl⟩
      exact ⟨δ * γ, mul_mem h g, x, b, (TorCondition.arithmeticActionIdentity _ _ _).symm⟩
    · rintro _ ⟨δ, h, x, b, rfl⟩
      exact ⟨δ * γ⁻¹, mul_mem h (inv_mem g), _, ⟨x, b, rfl⟩, by rw [← TorCondition.arithmeticActionIdentity, inv_mul_cancel_right]⟩

end PureShimura.AdelicGaloisAction.CountGeneralPositionCondition
