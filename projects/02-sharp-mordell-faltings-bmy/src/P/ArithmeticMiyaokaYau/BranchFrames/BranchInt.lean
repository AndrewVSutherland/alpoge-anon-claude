import P.ArithmeticMiyaokaYau.FrameNormalForms.YLeComapDistinct
import P.ArithmeticMiyaokaYau.BranchFrames.Done

noncomputable section

namespace Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData

open Module FunctionFieldCurves SpecialisationHeights UnivFilterCondition DataImpl DynamicalSetting Filter IntermediateField NumberField
open scoped Classical

variable {g s M N : ℕ}

theorem FramePlaceDimDimData.pushIdentity_14 (sp : UnivFilterCondition.ModelCondition) {I : Type} {U : Ultrafilter I} {k₀ F₀ k : Type} {F : I → Type} [Field k₀]
    [Field F₀] [Algebra k₀ F₀] [Field k] [∀ i, Field (F i)] [∀ i, Algebra k (F i)] [IrreducibleSubmoduleCondition k₀ F₀]
    [∀ i, IrreducibleSubmoduleCondition k (F i)] {φ : I → k₀ → k} {Φ : ∀ i, F₀ → F i} (hl : subfieldInProof_3 U φ Φ) {σ : ∀ i, PlaceImpl k₀ F₀ → PlaceImpl k (F i)}
    (hσ : SubringIsHomogeneousOneData U φ Φ σ) {X : ∀ i, Frame k (F i)} {D : FramePlaceDimDimData k₀ F₀ g s M} (hX : ∀ᶠ i in U, (X i).x = Φ i D.X.x)
    (h : D.InjOnSubmoduleCondition N) : ∀ᶠ i in U, (D.push (X i) (φ i) (Φ i) (σ i)).InjOnSubmoduleCondition N ∧
      (D.push (X i) (φ i) (Φ i) (σ i)).matrixEqAeval = D.matrixEqAeval.map (φ i) := by
  have arrGt (w) := (sp.formsImpl I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ w).2 (h.genusImpl ▸ h.two)
  filter_upwards [valuationBoundIdentity_13 hσ D.Q D.f₁, valuationBoundIdentity_13 hσ D.Q D.f₂, valuationBoundIdentity_13 hσ D.Q D.p, valuationBoundIdentity_13 hσ D.Q fun j => D.X.D (D.p j),
    valuationBoundIdentity_13 hσ D.Q D.q, filterUpwardsEventuallyAllGt hσ hX D.Q, hX,
    eventually_all.mpr fun j => sp.deriv I U k₀ F₀ k F φ Φ hl D.X (fun i => (X i).D) (D.p j),
    (sp.canon I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ).2.2, (sp.leadingInProof_3 I U k₀ F₀ k F φ Φ hl D.X X σ hX hσ s D.b).1,
    rangeIdentity_33 sp hl hσ hX h.normLePow, totalDegreeBound_4 sp hl hX, arrGt 1 (by omega) _ _ h.one, arrGt 2 (by omega) _ _ h.distBound_4,
    arrGt 7 (by omega) _ _ h.p, arrGt 17 (by omega) _ _ h.q] with i h1 h2 h3 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131 expInProof_148
  simp only [← h7, (X i).hD, mul_one] at h8Impl
  refine ⟨⟨h.two, h9Impl.trans h.genusImpl, h10Impl.mpr h.branch, h11Impl, ?_, h13, depCondition_6, depInProof_131, expInProof_148⟩, ?_⟩
  · have := h.valuationBound_2
    simp only [AtTopMeasureCondition, ← h12] at this
    exact this
  · simp only [FramePlaceDimDimData.matrixEqAeval, FramePlaceDimDimData.push, MatrixInProof.map, h1, h2, h3, h5, h6Impl, h8Impl, h4]

def StabTraceCondition (Z : Finset AlgebraicClosureCarrier) (y : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ) (V : ℝ) : Prop := PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ =>
  ∀ T : Ext E, (∀ a ∈ Z, subalgebraInProof E a) → submonoidAbsoluteValue T y ∧ T.disjointUnionImpl y = finrank ℚ E * V

section EvenAevalIdentityValuationData

variable (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) {I : Type} {U : Filter I} {K : Type} [Field K] [CharZero K] [IsAlgClosed K]
  {φ : I → K → AlgebraicClosureCarrier} {κ : Type} [Finite κ] {a : κ → K} (hφ : FilterNatCastData U (B := fun _ => AlgebraicClosureCarrier) φ)
  (ha : Algebra.IsAlgebraic (adjoin ℚ (Set.range a)) K)
include mapMulMulNeZeroEq hφ ha

theorem filterUpwardsTotalsGt {f : IsCompactContDiffCondition K → ℝ} (hf : EvenEvenData ⊤ f) : ∀ᶠ i in U, ∃ Z V, StabTraceCondition Z (fun v => f ⟨AlgebraicClosureCarrier, φ i, v⟩) V := by
  obtain ⟨S, T, -, -, hS, hT, h⟩ := hf
  filter_upwards [mapMulMulNeZeroEq.totals I U K φ κ a hφ ha S T hS hT _ h] with i hi
  exact ⟨(S ∪ T).image (φ i), _, fun E _ _ _ T' hZImpl => hi E T' fun c hc => hZImpl _ (Finset.mem_image_of_mem _ hc)⟩

theorem evalLeUniv_2 (ad : NormValuationMeanVData) (hp : PluricanonicalDegree.NumberFieldPlaceCondition) (injectiveIdentity : ExtIsNonarchimedeanCondition) {f₁ f₂ f₃ : IsCompactContDiffCondition K → ℝ} (h₁ : EvenEvenData ⊤ f₁)
    (h₂ : EvenEvenData ⊤ f₂) (h₃ : EvenEvenData ⊤ f₃) (n₁ n₂ n₃ : ℤ)
    (h : ∀ (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω), ElimInrCondition L t → ∀ i : K →+* Ω,
      0 ≤ n₁ * eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => f₁ ⟨Ω, i, avImpl b.1⟩) + n₂ * eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => f₂ ⟨Ω, i, avImpl b.1⟩) +
        n₃ * eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t => f₃ ⟨Ω, i, avImpl b.1⟩) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, ∀ Z₁ Z₂ Z₃ V₁ V₂ V₃, StabTraceCondition Z₁ (fun v => f₁ ⟨AlgebraicClosureCarrier, φ i, v⟩) V₁ →
      StabTraceCondition Z₂ (fun v => f₂ ⟨AlgebraicClosureCarrier, φ i, v⟩) V₂ → StabTraceCondition Z₃ (fun v => f₃ ⟨AlgebraicClosureCarrier, φ i, v⟩) V₃ →
        -(ε * ht (fun t => φ i (a t)) + C) ≤ n₁ * V₁ + n₂ * V₂ + n₃ * V₃ := by
  have tr := mapMulMulNeZeroEq.trop K ⊤
  obtain ⟨C, Z, -, hC⟩ := mapMulMulNeZeroEq.transfer I U K φ κ a hφ ha ⊤ _
    (tr.add _ _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂)) (tr.int _ n₃ h₃)) (fun L Ω _ _ _ t hB i => by
      have m := (ad.mean L Ω t hB).vInProof
      have siImpl := (mapMulMulNeZeroEq.meanInProof K L Ω t hB i).1 ⊤
      have e1 := m.add _ _ (siImpl _ (tr.add _ _ (tr.int _ n₁ h₁) (tr.int _ n₂ h₂))) (siImpl _ (tr.int _ n₃ h₃))
      have e2 := m.add _ _ (siImpl _ (tr.int _ n₁ h₁)) (siImpl _ (tr.int _ n₂ h₂))
      exact (h L Ω t hB i).trans_eq (e1.trans (congrArg₂ _ (e2.trans (congrArg₂ _ (m.smul n₁ _ (siImpl _ h₁))
        (m.smul n₂ _ (siImpl _ h₂)))) (m.smul n₃ _ (siImpl _ h₃)))).symm) ε hε
  refine ⟨C, hC.mono fun i hi Z₁ Z₂ Z₃ V₁ V₂ V₃ a₁ a₂ a₃ => ?_⟩
  obtain ⟨E, _, _, _, T, hE, hZImpl⟩ := algebraMapEqZero_2 hp (Z.image (φ i) ∪ (Z₁ ∪ Z₂ ∪ Z₃))
  obtain ⟨-, s1, s2, -⟩ := injectiveIdentity E T
  obtain ⟨b₁, c₁⟩ := a₁ E T fun x hx => hZImpl x (by simp [hx])
  obtain ⟨b₂, c₂⟩ := a₂ E T fun x hx => hZImpl x (by simp [hx])
  obtain ⟨b₃, c₃⟩ := a₃ E T fun x hx => hZImpl x (by simp [hx])
  have h1 := (hi E T fun c hc => hZImpl _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc))).2
  obtain ⟨d1, d2, -⟩ := s1 _ _ (s2 _ n₁ b₁).1 (s2 _ n₂ b₂).1
  rw [(s1 _ _ d1 (s2 _ n₃ b₃).1).2.1, d2, (s2 _ n₁ b₁).2, (s2 _ n₂ b₂).2, (s2 _ n₃ b₃).2, c₁, c₂, c₃] at h1
  exact le_of_mul_le_mul_left (by linarith) hE

end EvenAevalIdentityValuationData

theorem finLeDisjointUnion {E : Type} [Field E] [NumberField E] [Algebra E AlgebraicClosureCarrier] (T : Ext E)
    {y : AbsoluteValue AlgebraicClosureCarrier ℝ → ℝ} (h : submonoidAbsoluteValue T y) (h0 : ∀ v, 0 ≤ y v) (S : Finset (FinitePlace E)) :
    ∑ v ∈ S, y (T.fin v) ≤ T.disjointUnionImpl y := by
  rw [Ext.disjointUnionImpl, finsum_eq_sum_of_support_subset (s := S ∪ h.toFinset) _ fun v hvImpl =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ ((Set.Finite.mem_toFinset h).mpr hvImpl))]
  exact (Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => h0 _).trans
    (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (h0 _)))

def PostCarrier (g N : ℕ) {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] (X : Frame AlgebraicClosureCarrier K) (b : Fin s → AlgebraicClosureCarrier) (A : ℝ) : Prop :=
  ∃ (V₁ V₂ V₃ : ℝ) (Z : Finset AlgebraicClosureCarrier), TendstoFinsetSumCondition X b N 1 V₁ ∧ TendstoFinsetSumCondition X b N 2 V₂ ∧ 4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + A ∧
    (g - 1) * V₃ ≤ (2 * g + 1) * (V₂ - V₁) + A ∧ PluricanonicalDegree.NumberFieldCondition_2 fun E _ _ _ => ∀ (T : Ext E)
      (S : Finset (FinitePlace E)) (y : FinitePlace E → ℝ), (∀ a ∈ Z, subalgebraInProof E a) →
        (∀ v ∈ S, ValFrameCondition g (T.fin v) X b N (y v)) → ∑ v ∈ S, y v ≤ finrank ℚ E * V₃

theorem PostCarrier.mono {K : Type} [Field K] [Algebra AlgebraicClosureCarrier K] {X : Frame AlgebraicClosureCarrier K} {b : Fin s → AlgebraicClosureCarrier} {A A' : ℝ}
    (h : PostCarrier g N X b A) (hA : A ≤ A') : PostCarrier g N X b A' := by
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := h
  exact ⟨V₁, V₂, V₃, Z, h1, h2, by linarith, by linarith, h5⟩

structure FrameDimFixedBranchData (g n N s : ℕ) (A₀ : ℝ) : Type 1 where
  (F K : Type)
  [i₁ : Field F]
  [i₂ : Algebra F AlgebraicClosureCarrier]
  [i₃ : Field K]
  [i₄ : Algebra AlgebraicClosureCarrier K]
  [i₅ : IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
  C : ComputableIrreducibleCondition F K n
  X : Frame AlgebraicClosureCarrier K
  b : Fin s → AlgebraicClosureCarrier
  e : ∀ w, Fin (dim g w) → K
  fixed : DistCondition g 2 2 N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)

attribute [instance] FrameDimFixedBranchData.i₁ FrameDimFixedBranchData.i₂ FrameDimFixedBranchData.i₃ FrameDimFixedBranchData.i₄ FrameDimFixedBranchData.i₅

variable {n : ℕ} {A₀ : ℝ}

def FrameDimFixedBranchData.a (c : FrameDimFixedBranchData g n N s A₀) : (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s → AlgebraicClosureCarrier :=
  Sum.elim (fun t => c.C.G.coeff (box t)) c.b

variable (k : SchemeBranchSmoothCurveIntegralData) (no : GenusConditionCondition) (polynomialMvPolynomial_3 : Val.ModelCondition) (hp : PluricanonicalDegree.NumberFieldPlaceCondition) (mapMulMulNeZeroEq : SpecialisationHeights.ModelCondition) (sp : UnivFilterCondition.ModelCondition)
  (branchInProof_27 : GenusConditionMatrixCondition) (xiImpl : GenusCondition_3) (valuationSubringInProof_3 : FrameGenusCondition) (ixImpl : CardCarrier)
include k no polynomialMvPolynomial_3 hp mapMulMulNeZeroEq sp branchInProof_27 xiImpl valuationSubringInProof_3 ixImpl

theorem comapSubmoduleIdentity_7 (U : Ultrafilter ℕ) (c : ℕ → FrameDimFixedBranchData g n N s A₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ᶠ i in U, PostCarrier g (33 * N ^ 2) (c i).X (c i).b (ε * ht (c i).a + C) := by
  have re := hcardHunit k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity
  have evalIdentity_4 := idealBoundTwo k.aevalEqAlgebraMap polynomialMvPolynomial_3.valuationInProof_4 re (powBoundEvalDistinct k.aevalEqAlgebraMap polynomialMvPolynomial_3 re)
    (twoFin k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 (evalIdentityValuation polynomialMvPolynomial_3.poly) re)
  have injectiveIdentity := disjointUnionUnion polynomialMvPolynomial_3.valuationInProof_4 hp
  have inrLeValuation := powNonnegIInfNonneg k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity mapMulMulNeZeroEq.mvPolynomialIffEval
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.cardInProof_4 ℕ U AlgebraicClosureCarrier (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n _ (fun t i => (c i).a t) (fun i => (c i).C.finsuppEqAdd) fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := boxEqM μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IrreducibleSubmoduleCondition.isAlgClosedInProof F₀
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (a₀ (.inr j))) = (c i).b ∧
      (fun t => φ i (a₀ t)) = (c i).a := hz.mono fun i h => ⟨funext h.1, funext fun j => h.2 _, funext h.2⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := ultrafilterEventuallyExistsIff k.aevalEqAlgebraMap sp (matrixIdentityStarIdentity mapMulMulNeZeroEq.mvPolynomialIffEval (schemeSettingToFinset k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity re)
    (charZeroAlgebraRat k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 re)) ℕ U k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl g 2 2 N N z₀ s (fun j => a₀ (.inr j))
    (fun i => (c i).X) (fun i => (c i).e) (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog ℕ U k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl
  obtain ⟨M, Q, hQ⟩ := finParam k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity k₀ F₀ X₀ s _ hf.branch (33 * N ^ 2)
  obtain ⟨⟨f₁, h₁⟩, hw⟩ := submoduleEqLinearMap sp X₀ hf.genusImpl hf.low.1
  obtain ⟨f₂, h₂⟩ := hw 2 le_rfl
  obtain ⟨p, h₇⟩ := hw 7 (by omega)
  obtain ⟨q, hBranch⟩ := hw 17 (by omega)
  let D : FramePlaceDimDimData k₀ F₀ g s M := ⟨X₀, fun j => a₀ (.inr j), Q, f₁, f₂, p, q⟩
  have hD : D.InjOnSubmoduleCondition (33 * N ^ 2) := ⟨hf.low.1, hf.genusImpl, hf.branch, hQ,
    le_trans (addGePow hf.card 32).1 (by nlinarith [Nat.le_mul_self N]), h₁, h₂, h₇, hBranch⟩
  obtain ⟨t₁, t₂, t₃⟩ := D.matrixEqAeval.logGtComapDistinct mapMulMulNeZeroEq (algMon mapMulMulNeZeroEq (algMon_2 mapMulMulNeZeroEq))
  have base (L Ω : Type) [Field L] [Field Ω] [Algebra L Ω] (t : Ω) (hB : ElimInrCondition L t) (i : k₀ →+* Ω) :
      ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : IrreducibleSubmoduleCondition Ω F) (D' : FramePlaceDimDimData Ω F g s M), D'.InjOnSubmoduleCondition (33 * N ^ 2) ∧
        D'.matrixEqAeval = D.matrixEqAeval.map i := by
    have := hB.closed
    obtain ⟨F', _, _, _, j, hl⟩ := (sp.extend k₀ F₀).1 Ω i
    obtain ⟨X, hX⟩ := sp.frames _ _ k₀ F₀ Ω _ _ _ hl D.X
    obtain ⟨σ, hσ⟩ := sp.maximalIdealEqLog _ _ k₀ F₀ Ω _ _ _ hl
    obtain ⟨x, h⟩ := (FramePlaceDimDimData.pushIdentity_14 sp hl hσ hX hD).exists
    exact ⟨F', _, _, inferInstance, _, h⟩
  obtain ⟨C₁, hC₁⟩ := evalLeUniv_2 mapMulMulNeZeroEq hl.const halg k.spanRange_3 hp injectiveIdentity t₁ t₂ t₃ (4 - 5 * g) g 0 (fun L Ω _ _ _ t hB i => by
    obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
    have := aMemIntermediateField k branchInProof_27 mapMulMulNeZeroEq sp re evalIdentity_4 ixImpl hB h1 no (evalIdentityMatrixIdentity k.spanRange_3 branchInProof_27 mapMulMulNeZeroEq evalIdentity_4) xiImpl
    rw [h2] at this
    exact (this ((mapMulMulNeZeroEq.meanInProof k₀ L Ω t hB i).1 ⊤ _ t₃)).1) hε
  obtain ⟨C₂, hC₂⟩ := evalLeUniv_2 mapMulMulNeZeroEq hl.const halg k.spanRange_3 hp injectiveIdentity t₁ t₂ t₃ (-(2 * g + 1)) (2 * g + 1) (1 - g)
    (fun L Ω _ _ _ t hB i => by
      obtain ⟨F, _, _, _, D', h1, h2⟩ := base L Ω t hB i
      have := aMemIntermediateField k branchInProof_27 mapMulMulNeZeroEq sp re evalIdentity_4 ixImpl hB h1 no (evalIdentityMatrixIdentity k.spanRange_3 branchInProof_27 mapMulMulNeZeroEq evalIdentity_4) xiImpl
      rw [h2] at this
      exact (this ((mapMulMulNeZeroEq.meanInProof k₀ L Ω t hB i).1 ⊤ _ t₃)).2) hε
  refine ⟨max C₁ C₂, ?_⟩
  filter_upwards [hC₁, hC₂, he, filterUpwardsTotalsGt mapMulMulNeZeroEq hl.const halg t₁, filterUpwardsTotalsGt mapMulMulNeZeroEq hl.const halg t₂, filterUpwardsTotalsGt mapMulMulNeZeroEq hl.const halg t₃,
    FramePlaceDimDimData.pushIdentity_14 sp hl hσ (D := D) (hx.mono fun _ h => h.1) hD]
    with i c1 c2 h ⟨Z₁, V₁, a₁⟩ ⟨Z₂, V₂, a₂⟩ ⟨Z₃, V₃, a₃⟩ ⟨ok, e⟩
  replace c1 := c1 _ _ _ _ _ _ a₁ a₂ a₃
  replace c2 := c2 _ _ _ _ _ _ a₁ a₂ a₃
  rw [h.2.2] at c1 c2
  push_cast at c1 c2
  simp only [← e] at a₁ a₂ a₃
  rw [← h.2.1]
  refine ⟨V₁, V₂, V₃, Z₃, ⟨_, _, Z₁, ok.one.1, ok.one.2, fun E _ _ _ T hZImpl => ?_⟩,
    ⟨_, _, Z₂, ok.distBound_4.1, ok.distBound_4.2, fun E _ _ _ T hZImpl => ?_⟩, by linarith [le_max_left C₁ C₂],
    by linarith [le_max_right C₁ C₂], fun E _ _ _ T S y hZImpl hy => ?_⟩
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (inrLeValuation AlgebraicClosureCarrier _ _ s _ ok.branch _ 1 M _ _ _
      one_pos (ok.valuationBound_2.mono (by omega)) ok.normLePow (BijectiveOfRealCondition.zModIff ok.one) v))) (a₁ E T hZImpl).2
  · exact Eq.trans (congrArg _ (funext fun v => congrArg (fun x => -Real.log x) (inrLeValuation AlgebraicClosureCarrier _ _ s _ ok.branch _ 2 M _ _ _
      two_pos (ok.valuationBound_2.mono (by omega)) ok.normLePow (BijectiveOfRealCondition.zModIff ok.distBound_4) v))) (a₂ E T hZImpl).2
  · exact (Finset.sum_le_sum fun v hvImpl => yLeComapDistinct k.aevalEqAlgebraMap re evalIdentity_4 mapMulMulNeZeroEq.mvPolynomialIffEval inrLeValuation sp valuationSubringInProof_3 ok _ ((injectiveIdentity E T).1 v) (hy v hvImpl)).trans
      ((finLeDisjointUnion T (a₃ E T hZImpl).1 (fun _ => le_max_left _ _) S).trans_eq (a₃ E T hZImpl).2)

theorem iocLeB (hA : 0 ≤ A₀) {ε : ℝ} (hε : 0 < ε) (s : ℕ) :
    ∃ A : ℝ, ∀ c : FrameDimFixedBranchData g n N s A₀, PostCarrier g (33 * N ^ 2) c.X c.b (ε * c.C.H + A) := by
  by_contra hc
  push Not at hc
  choose c hc using fun i : ℕ => hc (ε + i)
  set κ : ℝ := Fintype.card ((Fin (n + 1) × Fin (n + 1)) ⊕ Fin s) * (A₀ + 1) with hκ
  have hValueNonneg_22 : 0 ≤ κ := by positivity
  obtain ⟨C, hC⟩ := comapSubmoduleIdentity_7 k no polynomialMvPolynomial_3 hp mapMulMulNeZeroEq sp branchInProof_27 xiImpl valuationSubringInProof_3 ixImpl (hyperfilter ℕ) c (ε := ε / (κ + 1)) (by positivity)
  obtain ⟨i, h1, h2⟩ := (hC.and (cLeI C)).exists
  have h3 : 0 ≤ (c i).C.H := valueNonneg_2 hp _
  have h4 := submoduleSpanInProof hp (disjointUnionUnion polynomialMvPolynomial_3.valuationInProof_4 hp) _ (c i).a ((A₀ + 1) * ((c i).C.H + 1)) (by
    rintro (t | t)
    · exact ((singleIdentity_7 hp (fun t => (c i).C.G.coeff (box t)) t).trans (coeffNonneg hp (c i).C box).2).trans (by nlinarith)
    · exact ((singleIdentity_7 hp (c i).b t).trans (c i).hb).trans (by nlinarith))
  rw [← mul_assoc, ← hκ] at h4
  have h5 : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (h4.trans (by nlinarith)) hε.le
  exact hc i (h1.mono (by linarith))

theorem _root_.Arithmetic.Parshin.SlopeInequality.existsMatrixFull : NumberFieldGenusCondition_3 := by
  intro g n hg
  have re := hcardHunit k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity
  have finsuppAntidiagIffDegree := matrixIdentityStarIdentity mapMulMulNeZeroEq.mvPolynomialIffEval (schemeSettingToFinset k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity re) (charZeroAlgebraRat k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 re)
  obtain ⟨N, A₀, hA, hS⟩ := genusZeroLe hp mapMulMulNeZeroEq sp (keyDim sp (algebraMapAdjoin k.aevalEqAlgebraMap k.heightInProof) finsuppAntidiagIffDegree) (dimRange sp)
    (leSelfPowNatAbs sp finsuppAntidiagIffDegree (dimRange sp)) (famCondition mapMulMulNeZeroEq sp (idealBoundTwo k.aevalEqAlgebraMap polynomialMvPolynomial_3.valuationInProof_4 re (powBoundEvalDistinct k.aevalEqAlgebraMap polynomialMvPolynomial_3 re)
      (twoFin k.aevalEqAlgebraMap polynomialMvPolynomial_3 polynomialMvPolynomial_3.valuationInProof_7 (evalIdentityValuation polynomialMvPolynomial_3.poly) re)) (finParam k.aevalEqAlgebraMap polynomialMvPolynomial_3.cardIffValuationIdentity)
      (algMon mapMulMulNeZeroEq (algMon_2 mapMulMulNeZeroEq)) (dimRange sp)) g n 2 2 hg le_rfl le_rfl
  refine ⟨N, A₀, fun ε hε => ?_⟩
  choose A h using iocLeB (g := g) (n := n) (N := N) k no polynomialMvPolynomial_3 hp mapMulMulNeZeroEq sp branchInProof_27 xiImpl valuationSubringInProof_3 ixImpl hA hε
  obtain ⟨B, hB⟩ := ((Set.finite_Iic N).image A).bddAbove
  refine ⟨B, fun F K _ _ _ _ _ _ C hK => ?_⟩
  obtain ⟨L, X, s, b, e, hf, smImpl⟩ := hS F K C hK
  obtain ⟨V₁, V₂, V₃, Z, h1, h2, h3, h4, h5⟩ := (h s ⟨F, K, C, X, b, e, hf.top, smImpl.height⟩).mono
    (add_le_add_right (hB ⟨s, le_of_add_le_right smImpl.card, rfl⟩) _)
  refine ⟨X, s, b, V₁, V₂, Z, ⟨smImpl.branch, ⟨smImpl.branch.inj, smImpl.ne, smImpl.intermediateFieldAlgebraicNumbers⟩, smImpl.rat.1, smImpl.card⟩, smImpl.height, h1, h2,
    by simpa [add_assoc] using h3, fun E _ _ _ T S y hZImpl hy => ?_⟩
  have hg' : (2 : ℝ) ≤ g := by exact_mod_cast hg
  refine (mul_le_mul_of_nonneg_left (h5 E T S y hZImpl hy) (by linarith)).trans ?_
  rw [mul_left_comm, add_assoc]
  exact mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _)

end Arithmetic.Parshin.SlopeInequality.MatrixAddRightEmbeddingData
