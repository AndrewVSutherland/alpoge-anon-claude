import P.ArithmeticMiyaokaYau.BranchFrames.Isomorphic

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition DefsEquivFunOnFiniteSymmApplyApplyTheory Parshin.SlopeInequality.MatrixAddRightEmbeddingData
open Parshin.SpecialisationHeights (avImpl)
open scoped Classical

namespace LamNumberFieldCondition

def ModelInlCondition (π : IdealIndRenameBindData) (y : elimInr π → ℂ) : Prop :=
  ∃ C : FieldAlgTopParData, C.TotalDegreeTopCondition (2 * π.n) ∧ ModelInProof (fun t => y (.inl (.inl t))) C.z ∧ ChainLiftValidData π y C

theorem affineHeightLeAdd (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) {g s M : ℕ} (z : MatrixInProof AlgebraicClosureCarrier g s M) : (∃ Z V, StabTraceCondition Z (fun v => z.logInProof_16 v) V) ∧
    (∃ Z V, StabTraceCondition Z (fun v => z.logSubmatrixDet v) V) ∧ ∃ Z V, StabTraceCondition Z (fun v => z.comapDistinct v) V := by
  obtain ⟨t₁, t₂, t₃⟩ := z.logGtComapDistinct mapMulMulNeZeroEq (algMon mapMulMulNeZeroEq (algMon_2 mapMulMulNeZeroEq))
  have h {f} (hf : SpecialisationHeights.EvenEvenData ⊤ f) := (filterUpwardsTotalsGt mapMulMulNeZeroEq (U := pure ()) (φ := fun _ => RingHom.id AlgebraicClosureCarrier) (a := Empty.elim)
    (FilterNatCastData.ofForallMapAddGt _ (B := fun _ => AlgebraicClosureCarrier) fun _ => RingHom.id AlgebraicClosureCarrier)
    (have := AlgebraicClosure.isAlgebraic ℚ; Algebra.IsAlgebraic.tower_top (K := ℚ) _) hf).exists.choose_spec
  exact ⟨h t₁, h t₂, h t₃⟩

theorem le (primrecSucc : CramerGeneratesSolutionsGlobalData) (minAnalyticAt : roleInProof) (wl : SubCondition_3) (relIndexNeZero : CoeffFrameCondition) (tt : MatrixLamCondition_3) (evalIdentity_4 : PointsImpl) (n₁ n₂ n₃ : ℕ → ℤ)
    (t₁ : lamInProof fun g => (n₁ g : ℝ)) (t₂ : lamInProof fun g => (n₂ g : ℝ)) (t₃ : lamInProof fun g => (n₃ g : ℝ))
    (h : ∀ (L : Subfield ℂ) (t : ℂ), ElimInrCondition L t → ∀ (g s M N : ℕ) (C : FieldAlgTopParData) (D : FramePlaceDimDimData ℂ C.K g s M), D.InjOnSubmoduleCondition N →
      SubmoduleColIdentityCondition (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.comapDistinct (avImpl β.1)) → 0 ≤ n₁ g * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logInProof_16 (avImpl β.1)) +
        n₂ g * eNNRealLeBall (fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.logSubmatrixDet (avImpl β.1)) + n₃ g * eNNRealLeBall fun β : FieldPointAbsoluteValueStrictData L t => D.matrixEqAeval.comapDistinct (avImpl β.1)) :
    ∃ C : IdealIndRenameBindData → ℝ, lamInProof C ∧ ∀ π, 0 < π.ε → ∀ (σ : AlgebraicClosureCarrier →+* ℂ) (y : elimInr π → AlgebraicClosureCarrier), ModelInlCondition π (σ ∘ y) →
      ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, StabTraceCondition Z₁ (fun v => ((cardLeMul π).map y).logInProof_16 v) V₁ →
        StabTraceCondition Z₂ (fun v => ((cardLeMul π).map y).logSubmatrixDet v) V₂ → StabTraceCondition Z₃ (fun v => ((cardLeMul π).map y).comapDistinct v) V₃ →
          -(π.ε * ht (y ∘ .inl) + C π) ≤ n₁ π.g * V₁ + n₂ π.g * V₂ + n₃ π.g * V₃ := by
  obtain ⟨k, -, polynomialMvPolynomial_3, hp, mapMulMulNeZeroEq, -⟩ := primrecSucc
  obtain ⟨tg, matrixInProof_26, -, existsSubalgebraIsAlgebraic, lamGt_4, gamSubring⟩ := powDvdIdeal (P := IdealIndRenameBindData) .id'
  obtain ⟨d, polynomialMvPolynomial⟩ := totalDegreeEqZero minAnalyticAt wl (V := elimInr) matrixInProof_26 (fun _ => .inl) (fun _ => .inl) ChainLiftValidData (submoduleGt_37 minAnalyticAt wl) (inlGt_4 evalIdentity_4 relIndexNeZero)
  obtain ⟨u₁, lamSubmodule, u₃⟩ := tt IdealIndRenameBindData elimInr _ _ _ cardLeMul tg existsSubalgebraIsAlgebraic lamGt_4
  have smImpl {f} (hf : EvenEvenData elimInr f) {n : ℕ → ℤ} (t : lamInProof fun g => (n g : ℝ)) : EvenEvenData elimInr fun π τ => n π.g * f π τ :=
    minAnalyticAt.trop.smul (fun _ => 1) hf (t.comp tg) (.const 1) fun π => ⟨one_ne_zero, n π.g, by simp⟩
  obtain ⟨C, submoduleMembership_4, hC⟩ := minAnalyticAt.transfer IdealIndRenameBindData elimInr _ _ _ ((boxGt_4 matrixInProof_26).mprInProof (.fin existsSubalgebraIsAlgebraic)) d polynomialMvPolynomial _ IdealIndRenameBindData.ε
    (minAnalyticAt.trop.add (minAnalyticAt.trop.add (smImpl u₁ t₁) (smImpl lamSubmodule t₂)) (smImpl u₃ t₃)) gamSubring
  refine ⟨C, submoduleMembership_4, fun π hε σ y hy Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, hZImpl⟩ := algebraMapEqZero_2 hp (Finset.univ.image y ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := disjointUnionUnion polynomialMvPolynomial_3.valuationInProof_4 hp E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => hZImpl x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => hZImpl x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => hZImpl x (by simp [hx])
  have h1 := (hC π hε (fun L t hB x ⟨C, _, _, X, e, hf, Q, hQ⟩ => by
    obtain ⟨D, ok, e, -⟩ := hQ.distIdentity_6 hf
    obtain ⟨h₁, h₂, h₃⟩ := D.matrixEqAeval.logGtComapDistinct mapMulMulNeZeroEq (algMon mapMulMulNeZeroEq (algMon_2 mapMulMulNeZeroEq))
    have tr := mapMulMulNeZeroEq.trop ℂ ⊤
    have m := (k.spanRange_3.mean L ℂ t hB).vInProof
    have siImpl := (mapMulMulNeZeroEq.meanInProof ℂ L ℂ t hB (RingHom.id ℂ)).1 ⊤
    have e1 := m.add _ _ (siImpl _ (tr.add _ _ (tr.int _ (n₁ π.g) h₁) (tr.int _ (n₂ π.g) h₂))) (siImpl _ (tr.int _ (n₃ π.g) h₃))
    have e2 := m.add _ _ (siImpl _ (tr.int _ (n₁ π.g) h₁)) (siImpl _ (tr.int _ (n₂ π.g) h₂))
    simp only [e]
    exact (h L t hB _ _ _ _ C D ok (siImpl _ h₃)).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _
      (m.smul (n₁ π.g) _ (siImpl _ h₁)) (m.smul (n₂ π.g) _ (siImpl _ h₂)))) (m.smul (n₃ π.g) _ (siImpl _ h₃)))).symm) σ y hy E T
    fun c => hZImpl _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ c)))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ (n₁ π.g) b₁).1 (s2 _ (n₂ π.g) b₂).1
  rw [(s1 _ _ d1 (s2 _ (n₃ π.g) b₃).1).2.1, d2, (s2 _ (n₁ π.g) b₁).2, (s2 _ (n₂ π.g) b₂).2, (s2 _ (n₃ π.g) b₃).2,
    c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

theorem matrixAckMembership (primrecSucc : CramerGeneratesSolutionsGlobalData) (minAnalyticAt : roleInProof) (branchInProof_27 : GenusConditionMatrixCondition) (xiImpl : SlopeInequality.GenusCondition_3) (valuationSubringInProof_3 : SlopeInequality.FrameGenusCondition) (ixImpl : SlopeInequality.CardCarrier) (wl : SubCondition_3)
    (relIndexNeZero : CoeffFrameCondition) (en : ValFrameConditionCondition_2) (li : Lift) (tt : MatrixLamCondition_3) : ∃ B : ℕ → ℕ, lamInProof B ∧ ∀ (g n N s : ℕ) (A₀ ε : ℝ), 0 < ε →
      ∀ c : FrameDimFixedBranchData g n N s A₀, PostCarrier g (33 * N ^ 2) c.X c.b
        (ε * ht c.a + B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹)) := by
  have ⟨k, no, polynomialMvPolynomial_3, hp, mapMulMulNeZeroEq, sp⟩ := primrecSucc
  have re := hcardHunit k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity
  have evalIdentity_4 := idealBoundTwo k.aevalEqAlgebraMap polynomialMvPolynomial_3.valuationInProof_4 re (powBoundEvalDistinct k.aevalEqAlgebraMap polynomialMvPolynomial_3 re)
    (twoFin k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 (evalIdentityValuation polynomialMvPolynomial_3.poly) re)
  have injectiveIdentity := disjointUnionUnion polynomialMvPolynomial_3.valuationInProof_4 hp
  have inrLeValuation := powNonnegIInfNonneg k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity mapMulMulNeZeroEq.mvPolynomialIffEval
  obtain ⟨C₁, t₁, h₁⟩ := le primrecSucc minAnalyticAt wl relIndexNeZero tt evalIdentity_4 (fun g => 4 - 5 * g) (fun g => g) (fun _ => 0)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (.const _) fun L t hB g s M N C D ok siImpl =>
      (aMemIntermediateField k branchInProof_27 mapMulMulNeZeroEq sp re evalIdentity_4 ixImpl hB ok no (evalIdentityMatrixIdentity k.spanRange_3 branchInProof_27 mapMulMulNeZeroEq evalIdentity_4) xiImpl siImpl).1
  obtain ⟨C₂, t₂, h₂⟩ := le primrecSucc minAnalyticAt wl relIndexNeZero tt evalIdentity_4 (fun g => -(2 * g + 1)) (fun g => 2 * g + 1) (fun g => 1 - g)
    (by push_cast; fun_prop) (by push_cast; fun_prop) (by push_cast; fun_prop) fun L t hB g s M N C D ok siImpl =>
      (aMemIntermediateField k branchInProof_27 mapMulMulNeZeroEq sp re evalIdentity_4 ixImpl hB ok no (evalIdentityMatrixIdentity k.spanRange_3 branchInProof_27 mapMulMulNeZeroEq evalIdentity_4) xiImpl siImpl).2
  obtain ⟨B, tB, mBImpl, hB⟩ := (t₁.lamGtMax t₂).bound
  refine ⟨B, tB, fun g n N s A₀ ε hε c => ?_⟩
  have hf := c.fixed
  have singleMembership := valuationBound_2 hf.card
  obtain ⟨M, hM, Q, hQ⟩ := en AlgebraicClosureCarrier c.K c.X s c.b hf.branch (33 * N ^ 2)
  obtain ⟨⟨_, b₁⟩, hw⟩ := submoduleEqLinearMap sp c.X hf.genusImpl hf.low.1
  have nm := hruleMatrix mapMulMulNeZeroEq.mvPolynomialIffEval evalIdentity_4
  obtain ⟨σ₁, A₁, f₁, d₁⟩ := isIntegralDistinct_2 hf.branch one_pos (singleMembership.mono (by omega)) hQ nm b₁
  obtain ⟨σ₂, A₂, f₂, d₂⟩ := isIntegralDistinct_2 hf.branch two_pos (singleMembership.mono (by omega)) hQ nm (hw 2 le_rfl).choose_spec
  obtain ⟨σ₃, A₃, f₃, d₃⟩ := isIntegralDistinct_2 hf.branch (by omega) (singleMembership.mono (by omega)) hQ nm (hw 7 (by omega)).choose_spec
  obtain ⟨σ₄, A₄, f₄, rationalInProof_4⟩ := isIntegralDistinct_2 hf.branch (by omega) (singleMembership.mono (by omega)) hQ nm (hw 17 (by omega)).choose_spec
  let π : IdealIndRenameBindData := ⟨g, n, N, s, M, ε, σ₁, σ₂, σ₃, σ₄⟩
  let y : elimInr π → AlgebraicClosureCarrier :=
    Sum.elim c.a (Sum.elim (fun j => (Q j).val c.X.x) (Sum.elim (Sum.elim A₁ A₂) (Sum.elim A₃ A₄)))
  obtain ⟨σ, C', j, X', hEqInProof_40, hz, hx, hl, hσ, hm, -⟩ := li c.K c.C.z c.X c.C.finsuppEqAdd.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j c.X.x := .of_forall fun _ => hx
  obtain ⟨_, e1, e2, e3Impl⟩ := ((dimRange sp _ _ _ _ _ _ _ _ hl c.X (fun _ => X') _ hX hσ g 2 2 N N c.C.z s c.b c.e hf).and
    ((rangeIdentity_33 sp hl hσ (X := fun _ => X') hX hQ).and (filterUpwardsEventuallyAllGt hσ (X := fun _ => X') hX Q))).exists
  have hg : 2 ≤ genusImpl AlgebraicClosureCarrier c.K := hf.low.1.trans_eq hf.genusImpl.symm
  have hR : ModelInlCondition π (σ ∘ y) := ⟨C', (hm n _ (cardIdentity c.C.finsuppEqAdd)).2, (hm n _ (cardIdentity c.C.finsuppEqAdd)).1, X',
    fun w i => j (c.e w i), hz ▸ e1, fun i => hEqInProof_40 (Q i), ⟨e2, fun i => (congrFun e3Impl i).symm⟩,
    ⟨_, d₁.lift one_pos sp hx hl hσ hg⟩, ⟨_, d₂.lift two_pos sp hx hl hσ hg⟩, ⟨_, d₃.lift (by omega) sp hx hl hσ hg⟩,
    _, rationalInProof_4.lift (by omega) sp hx hl hσ hg⟩
  obtain ⟨D, ok, e, eXImpl⟩ := LimTendstoAtTopAntiData.distIdentity_6 (π := π) (y := y) hf ⟨⟨hQ, fun _ => rfl⟩, ⟨_, d₁⟩, ⟨_, d₂⟩, ⟨_, d₃⟩, _, rationalInProof_4⟩
  obtain ⟨⟨Z₁, V₁, a₁⟩, ⟨Z₂, V₂, a₂⟩, Z₃, V₃, a₃⟩ := affineHeightLeAdd mapMulMulNeZeroEq ((cardLeMul π).map y)
  have c1 : -(ε * ht c.a + C₁ π) ≤ (4 - 5 * g : ℤ) * V₁ + (g : ℤ) * V₂ + (0 : ℤ) * V₃ :=
    h₁ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  have c2 : -(ε * ht c.a + C₂ π) ≤ (-(2 * g + 1) : ℤ) * V₁ + (2 * g + 1 : ℤ) * V₂ + (1 - g : ℤ) * V₃ :=
    h₂ π hε σ y hR _ _ _ _ _ _ a₁ a₂ a₃
  push_cast at c1 c2
  have hA : max (C₁ π) (C₂ π) ≤ B (g + n + N + N + N * N * (33 * N ^ 2 + 1) * N + sz ε⁻¹) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (mBImpl ?_)))
    have hc := hf.card
    have : s * s * (33 * N ^ 2 + 1) * asIdealEqP c.X ≤ N * N * (33 * N ^ 2 + 1) * N := by gcongr <;> omega
    show g + n + N + s + M + sz ε⁻¹ ≤ _
    omega
  rw [e] at a₁ a₂ a₃
  rw [← eXImpl, show c.b = D.b from congrArg MatrixInProof.b e]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T hZImpl => ?_⟩,
    ⟨_, _, Z₂, ok.distBound_4.1, ok.distBound_4.2, fun E _ _ _ T hZImpl => ?_⟩, by linarith [le_max_left (C₁ π) (C₂ π)],
    by linarith [le_max_right (C₁ π) (C₂ π)], fun E _ _ _ T S y hZImpl hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (inrLeValuation AlgebraicClosureCarrier _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.valuationBound_2.mono (by omega)) ok.normLePow (BijectiveOfRealCondition.zModIff ok.one) v))) (a₁ E T hZImpl).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (inrLeValuation AlgebraicClosureCarrier _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.valuationBound_2.mono (by omega)) ok.normLePow (BijectiveOfRealCondition.zModIff ok.distBound_4) v))) (a₂ E T hZImpl).2
  · exact (Finset.sum_le_sum fun v hvImpl => yLeComapDistinct k.aevalEqAlgebraMap re evalIdentity_4 mapMulMulNeZeroEq.mvPolynomialIffEval inrLeValuation sp valuationSubringInProof_3 ok _ ((injectiveIdentity E T).1 v) (hy v hvImpl)).trans
      ((finLeDisjointUnion T (a₃ E T hZImpl).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T hZImpl).2)

end LamNumberFieldCondition

theorem primrecSuccValuationSubring : GenusConditionCardCarrierCondition := by
  intro primrecSucc minAnalyticAt branchInProof_27 xiImpl valuationSubringInProof_3 ixImpl wl relIndexNeZero en li tt ⟨c, c₀, algebraMapIdentity_3, t₀, hS⟩
  obtain ⟨B, tB, hB⟩ := LamNumberFieldCondition.matrixAckMembership primrecSucc minAnalyticAt branchInProof_27 xiImpl valuationSubringInProof_3 ixImpl wl relIndexNeZero en li tt
  have hp := primrecSucc.place
  have tiImpl : lamInProof fun p : ℕ × ℕ × AbsInvData => p.2.2.val⁻¹ := .lamGt_9 (by fun_prop)
  refine ⟨fun p => c (p.1, p.2, 2, 2), fun p => c₀ (p.1, p.2, 2, 2), fun p => p.2.2.val + B (p.1 + p.2.1 +
    c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) + c (p.1, p.2.1, 2, 2) * c (p.1, p.2.1, 2, 2) *
      (33 * c (p.1, p.2.1, 2, 2) ^ 2 + 1) * c (p.1, p.2.1, 2, 2) + sz (((((p.2.1 + 1) * (p.2.1 + 1) +
        c (p.1, p.2.1, 2, 2) : ℕ) : ℝ) * (c₀ (p.1, p.2.1, 2, 2) + 1) + 1) * p.2.2.val⁻¹)), by fun_prop, by fun_prop,
    lamInProof.lamGtAdd (by fun_prop) (tB.comp (lamInProof.add (by fun_prop) (lamInProof.lamGtMul (by fun_prop) tiImpl).size)).ofRealIdentity_3,
    fun g n hg => ?_⟩
  obtain ⟨N, A₀, hN, h₀, hA, hS⟩ := hS g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, hN, h₀, fun ε hε => ⟨_, rfl, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  simp only [← hN, ← h₀]
  obtain ⟨L, X, s, b, e, hf, smImpl⟩ := hS F K C hK
  set κ : ℝ := (((n + 1) * (n + 1) + N : ℕ) : ℝ) * (A₀ + 1) with hκ
  have hValueNonneg_22 : 0 ≤ κ := by positivity
  let z : FrameDimFixedBranchData g n N s A₀ := ⟨F, K, C, X, b, e, hf.top, smImpl.height⟩
  have h1 := hB g n N s A₀ (ε / (κ + 1)) (by positivity) z
  rw [inv_div, div_eq_mul_inv (κ + 1)] at h1
  have h3 : 0 ≤ C.H := valueNonneg_2 hp _
  have h4 := submoduleSpanInProof hp (disjointUnionUnion primrecSucc.val.valuationInProof_4 hp) _ z.a ((A₀ + 1) * (C.H + 1)) (by
    rintro (t | t)
    · exact ((singleIdentity_7 hp (fun t => C.G.coeff (box t)) t).trans (coeffNonneg hp C box).2).trans (by nlinarith)
    · exact ((singleIdentity_7 hp b t).trans smImpl.height).trans (by nlinarith))
  replace h4 : ht z.a ≤ κ * (C.H + 1) := by
    rw [hκ, mul_assoc]
    refine h4.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
    simpa using le_of_add_le_right smImpl.card
  have h5 : ε / (κ + 1) * ht z.a ≤ ε * (C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h1.mono (add_le_add_left h5 _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨smImpl.branch, ⟨smImpl.branch.inj, smImpl.ne, smImpl.intermediateFieldAlgebraicNumbers⟩, smImpl.rat.1, smImpl.card⟩, smImpl.height, h1, h2,
    by linarith, fun E _ _ _ T S y hZImpl hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y hZImpl hy) (by linarith)).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end Arithmetic.EffectiveFormImpl
