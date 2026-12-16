import P.ArithmeticMiyaokaYau.BranchFrames.Box2
import P.ArithmeticMiyaokaYau.BranchFrames.Done

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open Module FunctionFieldCurves IntermediateField DynamicalSetting Parshin Parshin.DataImpl Parshin.UnivFilterCondition DefsEquivFunOnFiniteSymmApplyApplyTheory
open Parshin.SpecialisationHeights (maxTop)
open scoped Classical

namespace LamGenusCondition

structure IdealIndRenameBindData where
  (g n n₀ n₁ N s M : ℕ)

instance : CardNatAbsCondition IdealIndRenameBindData := ⟨fun π => π.g + π.n + π.n₀ + π.n₁ + π.N + π.s + π.M⟩

theorem powDvdIdeal {P : Type} [CardNatAbsCondition P] {ρ : P → IdealIndRenameBindData} (h : lamInProof ρ) : (lamInProof fun π => (ρ π).g) ∧ (lamInProof fun π => (ρ π).n) ∧
    (lamInProof fun π => (ρ π).n₀) ∧ (lamInProof fun π => (ρ π).n₁) ∧ (lamInProof fun π => (ρ π).N) ∧ (lamInProof fun π => (ρ π).s) ∧
    lamInProof fun π => (ρ π).M := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h.lamInProof_14 fun π => by simp only [sz, id]; omega

theorem addBound_565 {n₀ n₁ : ℕ} (w : toNNRealIdentity n₀ n₁) : w.1 ≤ 2 * n₀ + n₁ + 2 := by
  have := w.2
  simp only [toNNRealIdentity, Finset.mem_insert, Finset.mem_singleton] at this
  omega

theorem lamConstGt {P : Type} [CardNatAbsCondition P] (n₀ n₁ : P → ℕ) : FormsNcardCondition fun π => toNNRealIdentity (n₀ π) (n₁ π) :=
  ⟨fun _ => inferInstance, (lamInProof.const 5).lamInProof_2 fun π => by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]; exact Finset.card_le_five⟩

theorem lamInProof_41 {P : Type} [CardNatAbsCondition P] {n₀ n₁ : P → ℕ} (h₀ : lamInProof n₀) (h₁ : lamInProof n₁)
    (w : ∀ π, toNNRealIdentity (n₀ π) (n₁ π)) : lamInProof fun π => (w π).1 :=
  lamInProof.lamInProof_2 (g := fun π => 2 * n₀ π + n₁ π + 2) (by fun_prop) fun π => addBound_565 (w π)

theorem matrixGtFinGt {P : Type} [CardNatAbsCondition P] {g n₀ n₁ : P → ℕ} (hg : lamInProof g) (h₀ : lamInProof n₀) (h₁ : lamInProof n₁) :
    FormsNcardCondition fun π => IntermediateFieldAlgebraicClosure (g π) (n₀ π) (n₁ π) := by
  refine (lamConstGt n₀ n₁).matrixGt_2 (.fin ?_)
  have := lamInProof_41 (P := Σ π, toNNRealIdentity (n₀ π) (n₁ π)) (h₀.comp (.matrixGt_2 .id')) (h₁.comp (.matrixGt_2 .id')) fun p => p.2
  exact ((lamInProof.const 2).mul this).intermediateFieldGt.mul (hg.comp (.matrixGt_2 .id')).intermediateFieldGt

abbrev elimInr (π : IdealIndRenameBindData) : Type := Box π.n ⊕ Fin π.s ⊕ Fin π.M ⊕ IntermediateFieldAlgebraicClosure π.g π.n₀ π.n₁ × Fin π.M

def LimTendstoAtTopAntiData (π : IdealIndRenameBindData) {k K : Type} [Field k] [Field K] [Algebra k K] (y : elimInr π → k) (X : Frame k K)
    (f : IntermediateFieldAlgebraicClosure π.g π.n₀ π.n₁ → K) : Prop := PlaceCondition_7 π.N X (fun i => y (.inr (.inl i))) ∧ ∃ Q,
  ArithmeticCondition_54 X (fun i => y (.inr (.inl i))) π.N (fun j => y (.inr (.inr (.inl j)))) Q ∧
    ∀ t, y (.inr (.inr (.inr t))) = (Q t.2).val (f t.1)

def ChainLiftValidData (π : IdealIndRenameBindData) (y : elimInr π → ℂ) (C : FieldAlgTopParData) : Prop := ∃ X e,
  DistCondition π.g π.n₀ π.n₁ π.N π.N C.z X (fun i => y (.inr (.inl i))) e ∧ LimTendstoAtTopAntiData π y X fun j => e j.1 j.2

theorem submoduleGt_37 (minAnalyticAt : roleInProof) (wl : SubCondition_3) (Γ : EtaleCoordinates) (ρ : Γ.P → IdealIndRenameBindData) (y : ∀ π, Γ.X π → elimInr (ρ π) → ℂ) (C)
    (h : lamInProof ρ) (hy : ComapDistinctCondition Γ (fun π => elimInr (ρ π)) y) (hC : submonoidEnd Γ C) :
    submoduleInProof_43 Γ fun π x => ChainLiftValidData (ρ π) (y π x) (C π x) := by
  obtain ⟨hg, -, h₀, h₁, hN, hs, hM⟩ := powDvdIdeal h
  refine wl.submoduleGtDistCondition (R := fun π x X f => LimTendstoAtTopAntiData (ρ π) (y π x) X f) hC hs (intermediateFieldGt hy fun _ i => .inr (.inl i)) hg h₀ h₁ hN
    fun Γ' τ X e hX he _ => ?_
  have p : EtaleCoordinatesFrameCurParData Γ' (τ.expMemC C) X _ _ := ⟨hC.pull τ, hX, hs.comp τ.powDvdIdeal, intermediateFieldGt (hy.pull τ) fun _ i => .inr (.inl i)⟩
  refine minAnalyticAt.defs.and (wl.exact p (hN.comp τ.powDvdIdeal)) (minAnalyticAt.pl.ex p.cur (.fin (hM.comp τ.powDvdIdeal)) fun Γ'' υ Q hQ => ?_)
  have t := τ.powDvdIdeal.comp υ.powDvdIdeal
  have hy' := (hy.pull τ).pull υ
  exact minAnalyticAt.defs.and (submoduleGt_42 minAnalyticAt wl (pull p υ) (hN.comp t) (hM.comp t) (intermediateFieldGt hy' fun _ j => .inr (.inr (.inl j))) hQ)
    (submoduleIdentity_90 minAnalyticAt (p.cur.pull υ) (matrixGtFinGt (hg.comp t) (h₀.comp t) (h₁.comp t)) (.fin (hM.comp t))
      (intermediateFieldGt hy' fun _ j => .inr (.inr (.inr j))) hQ (he.pull υ))

theorem inlGt_4 (relIndexNeZero : CoeffFrameCondition) (π : IdealIndRenameBindData) (C : FieldAlgTopParData) : ValFrameCondition .inl fun y => ChainLiftValidData π y C := fun c => by
  obtain ⟨r1, r2⟩ := relIndexNeZero ℂ C.K C.z π.g π.n₀ π.n₁ π.N π.s
  refine (r1.biUnion fun X _ => (r2 X).1.biUnion fun b _ => ((r2 X).2 b).biUnion fun f _ =>
    (cardLeN_3 (normLePow X b π.N) π.M).image fun Q => (Sum.elim c (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
      fun t => (Q t.2).val (f t.1))) : elimInr π → ℂ)).mono ?_
  rintro y ⟨⟨X, e, h1, h2, Q, h3, h4⟩, rfl⟩
  obtain ⟨j, l, l', -, -, hx⟩ := h1.x
  refine Set.mem_biUnion (x := X) ⟨j, l, l', hx⟩ (Set.mem_biUnion h2 (Set.mem_biUnion ⟨e, h1, rfl⟩ ⟨Q, h3.1, ?_⟩))
  funext v
  rcases v with t | t | t | t
  exacts [rfl, rfl, (h3.2 t).symm, (h4 t).symm]

def matrixInr (π : IdealIndRenameBindData) (τ : IsCompactContDiffCondition (elimInr π)) : ℝ := ⨆ w : toNNRealIdentity π.n₀ π.n₁,
  maxTop τ.v (Matrix.of fun i j => τ.φ (.inr (.inr (.inr (⟨w, i⟩, j)))))
    (wt τ.v (fun i => τ.φ (.inr (.inl i))) (fun j => τ.φ (.inr (.inr (.inl j)))) w)

theorem elimInrMatrixInr (minAnalyticAt : roleInProof) (mm : MatrixLamCondition) (weightInProof : LamCondition_11) : ProjectiveVarietiesCondition elimInr matrixInr := by
  refine (minAnalyticAt.mon.many (lamConstGt IdealIndRenameBindData.n₀ IdealIndRenameBindData.n₁) fun P _ ρ h w => ?_).1
  obtain ⟨hg, -, h₀, h₁, -, hs, hM⟩ := powDvdIdeal h
  have hw := lamInProof_41 h₀ h₁ w
  exact (mm P (fun π => elimInr (ρ π)) (fun π => Fin (ρ π).M) (fun π => dim (ρ π).g (w π)) _ _
    (((lamInProof.const 2).mul hw).intermediateFieldGt.mul hg.intermediateFieldGt) (.fin hM) (fun P' _ υ _ j => minAnalyticAt.alg.atom _) fun P' _ υ t j =>
      weightInProof P' (fun π => elimInr (ρ (υ π))) _ _ (fun π => w (υ π)) (fun _ i => .inr (.inl i)) (fun _ i => .inr (.inr (.inl i)))
        j (hs.comp t) (hw.comp t)).2.1

theorem isOpenMemTarget (tendstoGtCoeff : SpecialisationHeights.ModelCondition) (evalIdentity_4 : PointsImpl) {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] [IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
    {X : Frame AlgebraicClosureCarrier K} {s L w M r : ℕ} {b : Fin s → AlgebraicClosureCarrier} {Q : Fin M → PlaceImpl AlgebraicClosureCarrier K} {f : Fin r → K} (hb : AnalyticOnNhdSubfieldCondition X b)
    (hw : 0 < w) (hL : AtTopMeasureCondition X s w L) (hQ : Set.range Q = normLePow X b L) (hf : BijectiveOfRealCondition X w f) {v : AbsoluteValue AlgebraicClosureCarrier ℝ}
    (hvImpl : IsNonarchimedean v) (hu : v (L.factorial : AlgebraicClosureCarrier) = 1) {m : ℝ} (hm : 0 < m)
    (h : m * maxTop v (valuationBound_9 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ 1) : CondSuccCondition v X b w f (-Real.log m) := by
  refine ⟨hf.2, fun c => ?_⟩
  obtain ⟨p1, -, p2⟩ := evalIdentity_4 AlgebraicClosureCarrier K X s b hb L w M Q r f hw hL hQ (BijectiveOfRealCondition.zModIff hf)
  have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) w j := by
    obtain ⟨c, h, h'⟩ := (p2 v).1 j
    exact h' ▸ v.pos h
  have le : maxTop v (valuationBound_9 Q f) (wt v b (fun j => (Q j).val X.x) w) ≤ Real.exp (-Real.log m) := by
    rwa [Real.exp_neg, Real.exp_log hm, ← one_div, le_div_iff₀' hm]
  obtain ⟨d1, d2⟩ := (tendstoGtCoeff.polynomialMvPolynomial_2 AlgebraicClosureCarrier (Fin M) _ v _ _ hvImpl fun j => ((p2 v).1 j).imp fun _ h => h.2).1
    (((tendstoGtCoeff.mvPolynomialIffEval AlgebraicClosureCarrier (Fin M) _ (valuationBound_9 Q f)).2 v _ fun j => (pos j).le).2.2.2.2 (p1 hf.1) pos) c
  rw [(p2 v).2 hvImpl hu c]
  exact ⟨d1.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => mul_nonneg (v.nonneg _) (pos j).le)),
    d2.trans (mul_le_mul_of_nonneg_right le (Real.iSup_nonneg fun j => v.nonneg _))⟩

end LamGenusCondition

open LamGenusCondition in
theorem singleMembershipWeight : SubConditionLiftCondition := by
  intro ⟨k, _, polynomialMvPolynomial_3, hp, tendstoGtCoeff, sp⟩ minAnalyticAt wl relIndexNeZero ⟨c, algebraMapIdentity_3, singleMembership⟩ en li mm weightInProof
  have re := hcardHunit k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity
  have evalIdentity_4 := idealBoundTwo k.aevalEqAlgebraMap polynomialMvPolynomial_3.valuationInProof_4 re (powBoundEvalDistinct k.aevalEqAlgebraMap polynomialMvPolynomial_3 re)
    (twoFin k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 (evalIdentityValuation polynomialMvPolynomial_3.poly) re)
  have aevalMemSubmodule := leSelfPowNatAbs sp (matrixIdentityStarIdentity tendstoGtCoeff.mvPolynomialIffEval (schemeSettingToFinset k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity re) (charZeroAlgebraRat k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 re))
    (dimRange sp)
  obtain ⟨-, matrixInProof_26, -, -, -, existsSubalgebraIsAlgebraic, -⟩ := powDvdIdeal (P := IdealIndRenameBindData) .id'
  obtain ⟨d, polynomialMvPolynomial⟩ := totalDegreeEqZero minAnalyticAt wl (V := elimInr) matrixInProof_26 (fun _ => .inl) (fun _ t => t) ChainLiftValidData (submoduleGt_37 minAnalyticAt wl) (inlGt_4 relIndexNeZero)
  obtain ⟨c₁, t₁, h₁⟩ := minAnalyticAt.height IdealIndRenameBindData elimInr _ _ _ (boxGt_4 matrixInProof_26) d polynomialMvPolynomial (fun π => Fin π.s)
    (fun π τ i => τ.φ (.inr (.inl i))) ⟨.fin existsSubalgebraIsAlgebraic, minAnalyticAt.alg.atom _⟩
  obtain ⟨c₂, t₂, h₂⟩ := minAnalyticAt.clear IdealIndRenameBindData elimInr _ _ _ (boxGt_4 matrixInProof_26) d polynomialMvPolynomial _ (elimInrMatrixInr minAnalyticAt mm weightInProof)
  obtain ⟨B, tB, mBImpl, hB⟩ := (t₁.ofRealIdentity_3.lamGtAdd t₂.mulIdentityNatAbs).bound
  refine ⟨fun p => c p.2, fun p => B (p.1 + p.2.1 + p.2.2.1 + p.2.2.2 + c p.2 + c p.2 +
    c p.2 * c p.2 * (c p.2 + 1) * c p.2), by fun_prop, by fun_prop, fun g n n₀ n₁ hg h₀ h₁' =>
      ⟨_, _, rfl, rfl, Nat.cast_nonneg _, fun F K _ _ _ _ _ _ C hK => ?_⟩⟩
  obtain ⟨X, s, b, e, hex, hf⟩ := singleMembership K C.z C.G g n n₀ n₁ _ C.finsuppEqAdd hK hg h₀ h₁' le_rfl
  simp only
  set N := c (n, n₀, n₁)
  obtain ⟨M, hM, Q, hQ⟩ := en AlgebraicClosureCarrier K X s b hf.branch N
  obtain ⟨σ, C', j, X', hEqInProof_40, hz, hx, hl, hσ, hm, he⟩ := li K C.z X C.finsuppEqAdd.1
  have hX : ∀ᶠ _ : Unit in (pure () : Ultrafilter Unit), X'.x = j X.x := .of_forall fun _ => hx
  let π : IdealIndRenameBindData := ⟨g, n, n₀, n₁, N, s, M⟩
  let y : elimInr π → AlgebraicClosureCarrier := Sum.elim (fun t => C.G.coeff (box t)) (Sum.elim b (Sum.elim (fun j => (Q j).val X.x)
    fun t => (Q t.2).val (e t.1.1 t.1.2)))
  obtain ⟨_, e1, e2, e3Impl⟩ := ((dimRange sp _ _ _ _ _ _ _ _ hl X (fun _ => X') _ hX hσ g n₀ n₁ N N C.z s b e hf).and
    ((rangeIdentity_33 sp hl hσ (X := fun _ => X') hX hQ).and (filterUpwardsEventuallyAllGt hσ (X := fun _ => X') hX Q))).exists
  have hR : ∃ C₁ : FieldAlgTopParData, C₁.TotalDegreeTopCondition (2 * n) ∧ ModelInProof (fun t => (σ ∘ y) (.inl t)) C₁.z ∧ ChainLiftValidData π (σ ∘ y) C₁ :=
    ⟨C', (hm n _ (cardIdentity C.finsuppEqAdd)).2, (hm n _ (cardIdentity C.finsuppEqAdd)).1, X', fun w i => j (e w i), hz ▸ e1, he N s b hex,
      fun i => hEqInProof_40 (Q i), ⟨e2, fun i => (congrFun e3Impl i).symm⟩,
        fun t => (hσ.val (Q t.2) (e t.1.1 t.1.2)).exists.choose_spec.symm⟩
  obtain ⟨r1, r2⟩ := aevalMemSubmodule n F K C g n₀ n₁ N N X s b e hf fun i => (hex i).imp_left fun ⟨m, _, h⟩ => ⟨m, h⟩
  obtain ⟨u1, primrecGtUnpair⟩ := coeffNonneg hp C (box (n := n))
  have hc := hf.card
  have hA : (c₁ π : ℝ) + |c₂ π| ≤ B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) := by
    refine (le_abs_self _).trans ((hB π).trans (Nat.cast_le.2 (mBImpl ?_)))
    have : s * s * (N + 1) * asIdealEqP X ≤ N * N * (N + 1) * N := by gcongr <;> omega
    show g + n + n₀ + n₁ + N + s + M ≤ _
    omega
  have le (A : ℝ) (hC : A ≤ c₁ π + |c₂ π|) : A * (ht (y ∘ .inl) + 1) ≤
      B (g + n + n₀ + n₁ + N + N + N * N * (N + 1) * N) * (C.H + 1) :=
    mul_le_mul (hC.trans hA) (add_le_add_left primrecGtUnpair 1) (add_nonneg u1 zero_le_one) (Nat.cast_nonneg _)
  obtain ⟨m, m1, prodEqMul, maxLeMaxRightMap⟩ := h₂ π σ y hR F fun t => C.rat _
  refine ⟨N, X, s, b, e, hf, hf.branch, hc, hf.ne, r1, r2,
    (h₁ π σ y .trivial hR).1.trans (le _ (le_add_of_nonneg_right (abs_nonneg _))), m, m1,
    prodEqMul.trans (mul_le_mul_of_nonneg_left (le _ ((le_abs_self _).trans (le_add_of_nonneg_left (Nat.cast_nonneg _))))
      (Nat.cast_nonneg _)), fun v hvImpl hu w hw => ?_⟩
  have hw' := addBound_45 h₀ h₁' hw
  refine isOpenMemTarget tendstoGtCoeff evalIdentity_4 hf.branch (by omega) (hf.valuationBound_2.1.mono hw'.2) hQ (hf.basis w hw).1 hvImpl hu
    (v.pos (Nat.cast_ne_zero.2 m1)) (le_trans (mul_le_mul_of_nonneg_left ?_ (v.nonneg _)) (maxLeMaxRightMap v hvImpl))
  exact le_ciSup (f := fun w : toNNRealIdentity n₀ n₁ => maxTop v (valuationBound_9 Q (e w)) (wt v b (fun j => (Q j).val X.x) w))
    (Set.finite_range _).bddAbove ⟨w, hw⟩

end Arithmetic.EffectiveFormImpl
