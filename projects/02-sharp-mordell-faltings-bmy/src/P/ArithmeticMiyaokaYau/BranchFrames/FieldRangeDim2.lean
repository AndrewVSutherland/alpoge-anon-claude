import P.ArithmeticMiyaokaYau.BranchFrames.Coord2
import P.ArithmeticMiyaokaYau.BranchFrames.Box

noncomputable section

namespace Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

open NumberField

structure FrameDimFixedBranchData (g n n₀ n₁ N L₁ J m s r n' : ℕ) (A₀ : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ) : Type 1 where
  (F K E : Type)
  [i₁ : Field F]
  [i₂ : Algebra F AlgebraicClosureCarrier]
  [i₃ : Field K]
  [i₄ : Algebra AlgebraicClosureCarrier K]
  [i₅ : IrreducibleSubmoduleCondition AlgebraicClosureCarrier K]
  [i₆ : Field E]
  [i₇ : NumberField E]
  [hComputableIdentity_3 : Algebra E AlgebraicClosureCarrier]
  C : ComputableIrreducibleCondition F K n
  X : Frame AlgebraicClosureCarrier K
  b : Fin s → AlgebraicClosureCarrier
  e : ∀ w, Fin (dim g w) → K
  u : Fin r → Fin s → AlgebraicClosureCarrier
  T : Ext E
  c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) AlgebraicClosureCarrier
  q : Fin g → AlgebraicClosureCarrier
  (h V y l : ℝ)
  fixed : DistCondition g n₀ n₁ N N C.z X b e
  hb : ht b ≤ A₀ * (C.H + 1)
  fderivEqZero_3 : LinearIndependentAevalCondition p b u
  hc : ∀ ν, q ν ≠ 0 ∧ ∀ w ∈ toNNRealIdentity n₀ n₁, (c ν w).det ≠ 0 ∧ ∀ i, ht (c ν w i) ≤ h
  hq : ht q ≤ h
  hu : ∀ a, ht (u a) ≤ h
  upper : ∀ A M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁,
    ∀ D : BaseRedAlgebraMapOnFunData AlgebraicClosureCarrier K ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩,
      D = ⟨X, b, u, q, fun ν w i => ∑ j, c ν w i j • e w j, f, f₁, Q, Q', Q₁⟩ → D.InjOnSubmoduleCondition →
        D.ackBound.SubalgebraCondition (algebraMap E AlgebraicClosureCarrier).fieldRange ∧ (submonoidAbsoluteValue T (fun v => D.ackBound.minIntegralIdentity J v) →
          T.disjointUnionImpl (fun v => D.ackBound.minIntegralIdentity J v) + l ≤ m * (m - 1) / 2 * y + finrank ℚ E * V)

attribute [instance] FrameDimFixedBranchData.i₁ FrameDimFixedBranchData.i₂ FrameDimFixedBranchData.i₃ FrameDimFixedBranchData.i₄ FrameDimFixedBranchData.i₅ FrameDimFixedBranchData.i₆ FrameDimFixedBranchData.i₇ FrameDimFixedBranchData.hComputableIdentity_3

abbrev NameSpanChartKindData (g n n₀ n₁ s r : ℕ) : Type := (Fin (n + 1) × Fin (n + 1)) ⊕ Fin s ⊕ (Fin r × Fin s) ⊕ Fin g ⊕
  (Σ x : Fin g × toNNRealIdentity n₀ n₁, Fin (dim g x.2) × Fin (dim g x.2))

variable {g n n₀ n₁ N L₁ J m s r n' : ℕ} {A₀ : ℝ} {p : Fin n' → MvPolynomial (Fin s) ℤ}

def FrameDimFixedBranchData.a (c : FrameDimFixedBranchData g n n₀ n₁ N L₁ J m s r n' A₀ p) : NameSpanChartKindData g n n₀ n₁ s r → AlgebraicClosureCarrier :=
  Sum.elim (fun t => c.C.G.coeff (box t)) <| Sum.elim c.b <| Sum.elim (fun t => c.u t.1 t.2) <| Sum.elim c.q
    fun t => c.c t.1.1 t.1.2 t.2.1 t.2.2

theorem FrameDimFixedBranchData.cardNonneg_3 (hp : PluricanonicalDegree.NumberFieldPlaceCondition) (hj : SubTranscendentalCondition) (hA : 0 ≤ A₀) (c : FrameDimFixedBranchData g n n₀ n₁ N L₁ J m s r n' A₀ p) :
    0 ≤ c.h ∧ 0 ≤ c.C.H ∧ ht c.a ≤ Fintype.card (NameSpanChartKindData g n n₀ n₁ s r) * ((A₀ + 1) * (c.C.H + 1 + c.h)) := by
  have h0 : 0 ≤ c.h := (valueNonneg_2 hp _).trans c.hq
  have h1 : 0 ≤ c.C.H := valueNonneg_2 hp _
  have h2 : 0 ≤ A₀ * (c.C.H + 1) := by positivity
  have h3 : 0 ≤ A₀ * c.h := by positivity
  refine ⟨h0, h1, hj _ _ _ ?_⟩
  rintro (t | t | t | t | t)
  · have := (singleIdentity_7 hp (fun t => c.C.G.coeff (box t)) t).trans (coeffNonneg hp c.C box).2
    exact this.trans (by nlinarith)
  · exact ((singleIdentity_7 hp c.b t).trans c.hb).trans (by nlinarith)
  · exact ((singleIdentity_7 hp (c.u t.1) t.2).trans (c.hu t.1)).trans (by nlinarith)
  · exact ((singleIdentity_7 hp c.q t).trans c.hq).trans (by nlinarith)
  · exact ((singleIdentity_7 hp (c.c t.1.1 t.1.2 t.2.1) t.2.2).trans (((c.hc t.1.1).2 _ t.1.2.2).2 _)).trans (by nlinarith)

theorem comapSubmoduleIdentity_7 (sp : UnivFilterCondition.ModelCondition) (ta : TangentImpl) (arrGt : PushAckBoundCondition) (withLpEqStar : ValuationBoundUltrafilterCarrier) (hupImpl : mvPolynomialInProof_6) (bu : CharZeroIsAlgClosedCondition_9) {A : ℕ}
    (hn : GenusDimCondition g n₀ n₁ A) (hm : 2 ≤ m) (hL : (N + 1) ^ 2 ≤ L₁) (U : Ultrafilter ℕ)
    (c : ℕ → FrameDimFixedBranchData g n n₀ n₁ N L₁ J m s r n' A₀ p) (ε : ℝ) (hε : 0 < ε) : ∃ C : ℝ, ∀ᶠ i in U,
      (c i).l ≤ m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * ((c i).V + (ε * ht (c i).a + C)) := by
  obtain ⟨k₀, F₀, _, _, _, _, _, φ, Φ, z₀, a₀, hl, -, hz, halg⟩ := sp.cardInProof_4 ℕ U AlgebraicClosureCarrier (fun i => (c i).K)
    (fun i => (c i).C.z) (fun i => (c i).C.G) n (NameSpanChartKindData g n n₀ n₁ s r) (fun t i => (c i).a t) (fun i => (c i).C.finsuppEqAdd)
    fun μ h0 h1 => by
      obtain ⟨t, rfl⟩ := boxEqM μ h0 h1
      exact ⟨.inl t, fun _ => rfl⟩
  have : IsAlgClosed k₀ := IrreducibleSubmoduleCondition.isAlgClosedInProof F₀
  let b₀ : Fin s → k₀ := fun j => a₀ (.inr (.inl j))
  let u₀ : Fin r → Fin s → k₀ := fun a j => a₀ (.inr (.inr (.inl (a, j))))
  let q₀ : Fin g → k₀ := fun ν => a₀ (.inr (.inr (.inr (.inl ν))))
  let c₀ : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) k₀ := fun ν w i j =>
    if h : w ∈ toNNRealIdentity n₀ n₁ then a₀ (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0
  have he : ∀ᶠ i in U, (fun j => Φ i (z₀ j)) = (c i).C.z ∧ (fun j => φ i (b₀ j)) = (c i).b ∧
      (fun a j => φ i (u₀ a j)) = (c i).u ∧ (fun ν => φ i (q₀ ν)) = (c i).q ∧ (fun t => φ i (a₀ t)) = (c i).a ∧
      ∀ ν, ∀ w ∈ toNNRealIdentity n₀ n₁, (c₀ ν w).map (φ i) = (c i).c ν w := hz.mono fun i h =>
    ⟨funext h.1, funext fun j => h.2 _, funext fun a => funext fun j => h.2 _, funext fun ν => h.2 _, funext h.2,
      fun ν w hw => by ext x y; simp only [c₀, dif_pos hw]; exact h.2 _⟩
  obtain ⟨X₀, e₀, hf, hx⟩ := hupImpl ℕ U k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl g n₀ n₁ N N z₀ s b₀ (fun i => (c i).X) (fun i => (c i).e)
    (he.mono fun i h => by rw [h.1, h.2.1]; exact (c i).fixed)
  obtain ⟨hRules_3, hσ⟩ := sp.maximalIdealEqLog ℕ U k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl
  obtain ⟨M, M', M₁, σ, σ', σ₁, f, f₁, Q, Q', Q₁, hD⟩ := bu k₀ F₀ g n₀ n₁ m s r N N _ L₁ z₀ X₀ b₀ e₀ u₀ hf hm
    (addGePow hf.card m).1 ((addGePow hf.card m).2 _ hL) A q₀ c₀ fun ν => by
      refine ⟨fun h0 => ?_, fun w hw h0 => ?_⟩
      · obtain ⟨i, h1, h2⟩ := (he.and hl.const.aevalIff).exists
        exact ((c i).hc ν).1 (by rw [← congrFun h1.2.2.2.1 ν, h0, h2])
      · obtain ⟨i, h1, h2, h3⟩ := (he.and (hl.const.aevalIff.and (hl.const.det (c₀ ν w)))).exists
        exact (((c i).hc ν).2 w hw).1 (by rw [← h1.2.2.2.2.2 ν w hw, ← h3, h0, h2])
  set D₀ : BaseRedAlgebraMapOnFunData k₀ F₀ ⟨g, n₀, n₁, A, m, s, r, M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ :=
    ⟨X₀, b₀, u₀, q₀, fun ν w i => ∑ j, c₀ ν w i j • e₀ w j, f, f₁, Q, Q', Q₁⟩ with hFactorialIdentity
  have hG : ∀ᶠ i in U, ∀ ν, ∀ w ∈ toNNRealIdentity n₀ n₁, ∀ x,
      Φ i (∑ j, c₀ ν w x j • e₀ w j) = ∑ j, φ i (c₀ ν w x j) • Φ i (e₀ w j) :=
    eventually_all.mpr fun ν => (eventually_all_finset _).mpr fun w _ => eventually_all.mpr fun x => subfieldInProof_3.gramEqDet hl _ _
  have key : ∀ᶠ i in U, (D₀.ackBound.map (φ i)).SubalgebraCondition (algebraMap (c i).E AlgebraicClosureCarrier).fieldRange ∧
      (submonoidAbsoluteValue (c i).T (fun v => (D₀.ackBound.map (φ i)).minIntegralIdentity J v) → (c i).T.disjointUnionImpl (fun v => (D₀.ackBound.map (φ i)).minIntegralIdentity J v) + (c i).l ≤
        m * (m - 1) / 2 * (c i).y + finrank ℚ (c i).E * (c i).V) := by
    filter_upwards [arrGt ℕ U k₀ F₀ AlgebraicClosureCarrier _ φ Φ hl X₀ (fun i => (c i).X) hRules_3 (hx.mono fun _ h => h.1) hσ _ D₀ rfl hD, he, hx,
      hG] with i h1 h2 h3 h4
    obtain ⟨h5, h6Impl⟩ := (D₀.push (c i).X (φ i) (Φ i) (hRules_3 i)).swap (fun ν w x => ∑ j, (c i).c ν w x j • (c i).e w j)
      (fun ν w hw => funext fun x => by
        refine Eq.trans ?_ (h4 ν w hw x).symm
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← h2.2.2.2.2.2 ν w hw, h3.2 w hw j]
        rfl) h1.1
    rw [← h1.2, ← h6Impl]
    refine (c i).upper A M M' M₁ σ σ' σ₁ (fun j => Φ i (f j)) (fun j => Φ i (f₁ j)) (fun j => hRules_3 i (Q j))
      (fun j => hRules_3 i (Q' j)) (fun j => hRules_3 i (Q₁ j)) _ ?_ h5
    rw [← h2.2.1, ← h2.2.2.1, ← h2.2.2.2.1]
    rfl
  have htan : LinearIndependentAevalCondition p b₀ u₀ := by
    obtain ⟨i, h1, h2⟩ := (he.and ((ta k₀ s r n' p b₀ u₀).2 ℕ AlgebraicClosureCarrier U φ hl.const)).exists
    exact h2.mp (by rw [h1.2.1, h1.2.2.1]; exact (c i).fderivEqZero_3)
  obtain ⟨C, Z, hZImpl, hC⟩ := withLpEqStar ℕ U k₀ φ _ a₀ hl.const halg _ F₀ D₀ J n' p _ hD hn htan
    (PowBoundAddBoundLamSqLeData.subfieldSubalgebraCondition hl.const (fun i => (algebraMap (c i).E AlgebraicClosureCarrier).fieldRange) _ (key.mono fun _ h => h.1)) ε hε
  refine ⟨C, ?_⟩
  filter_upwards [hC, key, he, (eventually_all_finset Z).mpr fun x hx => (hl.const.subfieldIff_2 _ x).mp (hZImpl hx)]
    with i h1 h2 h3 h4
  obtain ⟨h5, h6Impl⟩ := h1 (c i).E (c i).T h4
  have h7 := h2.2 h5
  rw [h3.2.2.2.2.1] at h6Impl
  linarith

theorem finish (hp : PluricanonicalDegree.NumberFieldPlaceCondition) (sp : UnivFilterCondition.ModelCondition) (ta : TangentImpl) (arrGt : PushAckBoundCondition) (withLpEqStar : ValuationBoundUltrafilterCarrier) (fieldRangeInProof_6 : SubTranscendentalCondition)
    (indexDistinct_3 : NumberFieldFinrankCondition_17) (hupImpl : mvPolynomialInProof_6) (bu : CharZeroIsAlgClosedCondition_9) (caImpl : SupportMonomialCondition) : SubmoduleSubgroupEquivCondition := by
  intro g n n₀ n₁ A N L₁ J m s n' A₀ ε p hA hn hm hε
  by_cases hL : (N + 1) ^ 2 ≤ L₁
  swap
  · exact ⟨0, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V _ h => absurd h hL⟩
  have main : ∃ A₂ : ℝ, ∀ c : FrameDimFixedBranchData g n n₀ n₁ N L₁ J m s (s - n') n' A₀ p,
      c.l ≤ m * (m - 1) / 2 * c.y + finrank ℚ c.E * (c.V + ε * (c.C.H + 1) + A₂ + ε * c.h) := by
    by_contra hc
    push Not at hc
    choose c hc using fun i : ℕ => hc i
    set κ : ℝ := Fintype.card (NameSpanChartKindData g n n₀ n₁ s (s - n')) * (A₀ + 1) with hκ
    have hValueNonneg_22 : 0 ≤ κ := by positivity
    obtain ⟨C, hC⟩ := comapSubmoduleIdentity_7 sp ta arrGt withLpEqStar hupImpl bu hn hm hL (hyperfilter ℕ) c (ε / (κ + 1)) (by positivity)
    obtain ⟨i, h1, h2⟩ := (hC.and (cLeI C)).exists
    obtain ⟨h3, h4, h5⟩ := (c i).cardNonneg_3 hp fieldRangeInProof_6 hA
    rw [← mul_assoc, ← hκ] at h5
    have h6Impl : ε / (κ + 1) * ht (c i).a ≤ ε * ((c i).C.H + 1 + (c i).h) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
      exact mul_le_mul_of_nonneg_left (h5.trans (by nlinarith)) hε.le
    have h7 : (finrank ℚ (c i).E : ℝ) * ((c i).V + (ε / (κ + 1) * ht (c i).a + C)) ≤
        finrank ℚ (c i).E * ((c i).V + ε * ((c i).C.H + 1) + i + ε * (c i).h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [hc i]
  obtain ⟨A₂, h⟩ := main
  refine ⟨A₂, fun F K _ _ _ _ _ _ C L X b e r u f₁ Z V hf _ hV hb hs f hspanImpl => ?_⟩
  obtain rfl : r = s - n' := by have := hs.1; omega
  have hbas : BijectiveOfRealCondition X m f := by
    obtain ⟨-, -, h3⟩ := sp.dim AlgebraicClosureCarrier K X m (hf.genusImpl ▸ hf.low.1)
    refine ⟨linearIndependent_iff_card_eq_finrank_span.mpr ?_, hspanImpl⟩
    rw [Set.finrank, hspanImpl, h3 hm, hf.genusImpl, Fintype.card_fin]
  obtain ⟨Z', hZ'⟩ := caImpl AlgebraicClosureCarrier K g n₀ n₁ m s _ N N _ L₁ C.z X b e u hf.top hm (addGePow hf.card m).1
    ((addGePow hf.card m).2 _ hL) f f₁ hbas hV.1
  refine ⟨Z' ∪ Z, fun E _ _ _ T c q h' y l hZImpl hc hq hu hy hl hvol hinf hfin => ?_⟩
  refine h ⟨F, K, E, C, X, b, e, u, T, fun ν w i j => up (c ν w i j), fun ν => up (q ν), h', V, T.disjointUnionImpl y, T.disjointUnionImpl l,
    hf.top, hb, hs, fun ν => ⟨by simpa using (hc ν).1, fun w hw => ⟨?_, ((hc ν).2 w hw).2⟩⟩, hq, hu, ?_⟩
  · have := (algebraMap E AlgebraicClosureCarrier).map_det (c ν w)
    exact fun h0 => ((hc ν).2 w hw).1 ((map_eq_zero _).mp (this.trans h0))
  · intro A M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ D hD hOSubsetK
    obtain ⟨h1, h2, h3⟩ := hZ' (algebraMap E AlgebraicClosureCarrier).fieldRange (fun a ha => hZImpl a (Finset.mem_union_left _ ha)) A _ _
      M M' M₁ σ σ' σ₁ f' f₁' Q Q' Q₁ (fun ν => ⟨_, rfl⟩) (fun ν w i j => ⟨_, rfl⟩) D hD hOSubsetK
    subst hD
    have h4 := indexDistinct_3 E T ⟨g, n₀, n₁, A, m, s, s - n', M, M', M₁, N, N * m * N + N, L₁, σ, σ', σ₁⟩ K _ N J f f₁ Z V y l hOSubsetK
      le_rfl hbas hV (fun a ha => hZImpl a (Finset.mem_union_right _ ha)) (fun i j => RingHom.mem_fieldRange.mp (h2 i j))
      fun i j => RingHom.mem_fieldRange.mp (h3 i j)
    exact ⟨h1, h4 ⟨⟨hy, hl⟩, hvol, hinf, hfin⟩⟩

end Arithmetic.Parshin.DataImpl.SubringOrderExponentTestData
