import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.TailGtCountCondition

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ : ℕ}

theorem supIdentity_4 (V : ValuationSubring F) {α β : Type} (s : Finset α) (u : Finset β) (f : α → F) (g : β → F) :
    (s ×ˢ u).sup (fun p => V.valuation (f p.1 * g p.2)) =
      s.sup (fun i => V.valuation (f i)) * u.sup (fun j => V.valuation (g j)) := by
  rw [Finset.sup_product_left]
  have h : ∀ x : V.ValueGroup, u.sup (fun j => x * V.valuation (g j)) = x * u.sup (fun j => V.valuation (g j)) :=
    fun x => (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => x * y) (fun _ _ h => by dsimp only; gcongr)
      (by simp [bot_eq_zero])).symm
  simp only [map_mul, h]
  exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun y => y * u.sup (fun j => V.valuation (g j)))
    (fun _ _ h => by dsimp only; gcongr) (by simp [bot_eq_zero])).symm

theorem valuationSubringLeSup (hs : UnivFilterCondition) (G H : Finset F)
    (hfull : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → H.sup V.valuation ≤ G.sup V.valuation) :
    ∃ A : Finset Ω, ∀ V : ValuationSubring F, (∀ a ∈ A, algebraMap Ω F a ∈ V) →
      H.sup V.valuation ≤ G.sup V.valuation := by
  have key : ∀ w ∈ H, ∃ A : Finset Ω, ∀ (V : ValuationSubring F) (c : F), c ∈ V →
      (∀ a ∈ A, c * algebraMap Ω F a ∈ V) → c • w ∈ weierstrassPIdentity G V := fun w hw =>
    hs Ω F F G w fun V hV => (valuationIff_18 V G w).2 ((Finset.le_sup hw).trans (hfull V hV))
  choose A hA using key
  refine ⟨H.attach.biUnion fun w => A w.1 w.2, fun V hV => Finset.sup_le fun w hw => ?_⟩
  have := hA w hw V 1 V.one_mem fun a ha => by
    rw [one_mul]
    exact hV a (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, ha⟩)
  rw [one_smul] at this
  exact (valuationIff_18 V G w).1 this

theorem submoduleIff_16 (b : Valuation Ω ℝ≥0) (s : Finset (Fin ρ → Ω)) (f : Fin ρ → (Fin ρ → Ω) → Ω)
    (hf : ∀ j, ∑ e ∈ s, f j e • e = Pi.single j 1) (hs : ∀ e ∈ s, ∀ j, b (e j) ≤ 1)
    (hfb : ∀ j, ∀ e ∈ s, b (f j e) ≤ 1) (v : Fin ρ → Ω) :
    v ∈ Submodule.span b.integer (s : Set (Fin ρ → Ω)) ↔ ∀ j, b (v j) ≤ 1 := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact hs x hx
    | zero => simp
    | add x y _ _ hx hy => exact fun j => (b.map_add _ _).trans (max_le (hx j) (hy j))
    | smul c x _ hx =>
      intro j
      change b ((c : Ω) * x j) ≤ 1
      rw [map_mul]
      exact mul_le_one' c.2 (hx j)
  · intro hvImpl
    have e : v = ∑ j, ∑ e ∈ s, (v j * f j e) • e := by
      simp_rw [mul_smul, ← Finset.smul_sum, hf]
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e]
    refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun x hx => ?_
    have hc : v j * f j x ∈ b.integer := by
      rw [Valuation.mem_integer_iff, map_mul]
      exact mul_le_one' (hvImpl j) (hfb j x hx)
    exact Submodule.smul_mem _ (⟨_, hc⟩ : b.integer) (Submodule.subset_span hx)

theorem vMemSubmodule_6 (b : Valuation Ω ℝ≥0) {v : Fin ρ → Ω} (hvImpl : ∀ j, b (v j) ≤ 1) :
    v ∈ Submodule.span b.integer (Set.range (1 : Matrix (Fin ρ) (Fin ρ) Ω)) := by
  have e : v = ∑ j, v j • (1 : Matrix (Fin ρ) (Fin ρ) Ω) j := by
    ext k
    simp [Finset.sum_apply, Matrix.one_apply]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ (⟨v j, (Valuation.mem_integer_iff _ _).2 (hvImpl j)⟩ : b.integer)
      (Submodule.subset_span ⟨j, rfl⟩)

theorem normBoundInProof_4 (b : Valuation Ω ℝ≥0) {x y : Fin ρ → Ω} (hx : ∀ j, b (x j) ≤ 1) (hy : ∀ j, b (y j) ≤ 1) :
    b (x ⬝ᵥ y) ≤ 1 :=
  b.map_sum_le fun j _ => by
    rw [map_mul]
    exact mul_le_one' (hx j) (hy j)

end Arithmetic.Parshin.CanonicalClassInequality.TailGtCountCondition

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction TailGtCountCondition
open scoped NNReal Classical Matrix

theorem meanHd : RulesConditionUniformCondition_3 := by
  intro k prodEqZero aMemB L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE n d hd
  have aevalEqZero := k.meanInProof hB
  have hC := k.aevalEqAlgebraMap
  obtain ⟨-, hd'⟩ := aMemB L Ω F t hB hg ρ r E η ξ hE
  obtain ⟨⟨hs0, -⟩, ⟨hg0, -⟩, -⟩ := hd' n d hd
  have hf : ∀ j : Fin ρ, ∃ f : (Fin ρ → Ω) → Ω, ∑ e ∈ mvPolynomialSubring d, f e • e = Pi.single j 1 := fun j => by
    have : Pi.single j (1 : Ω) ∈ Submodule.span Ω (mvPolynomialSubring d : Set (Fin ρ → Ω)) := by rw [hd.base.2]; trivial
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 this
    exact ⟨f, hf⟩
  choose f hf using hf
  let MvPolynomialIdealCondition : Finset F := (d ×ˢ (d ×ˢ d)).image fun p => p.1.g.2 * (p.2.1.g.2 * p.2.2.g.2)
  let H3Impl : Finset F := ((d ×ˢ (d ×ˢ d)) ×ˢ E.l).image fun p => p.1.1.s * (p.1.2.1.s * p.1.2.2.s) * p.2
  have hSupEqPow : ∀ V : ValuationSubring F, MvPolynomialIdealCondition.sup V.valuation = mvPolynomialPolynomial_3 d V ^ 3 := fun V => by
    have h1 := supIdentity_4 V d (d ×ˢ d) (fun i : ExplicitConstantsFormCarrier Ω F ρ => i.g.2) (fun q : ExplicitConstantsFormCarrier Ω F ρ × ExplicitConstantsFormCarrier Ω F ρ => q.1.g.2 * q.2.g.2)
    have h2 := supIdentity_4 V d d (fun i : ExplicitConstantsFormCarrier Ω F ρ => i.g.2) (fun i : ExplicitConstantsFormCarrier Ω F ρ => i.g.2)
    simp only at h1 h2
    simp only [MvPolynomialIdealCondition, Finset.sup_image, Function.comp_def]
    rw [h1, h2, mvPolynomialPolynomial_3, pow_three]
  have hSupEqInjectiveIdentity : ∀ V : ValuationSubring F, H3Impl.sup V.valuation = injectiveIdentity d V ^ 3 * E.l.sup V.valuation := fun V => by
    have h0 := supIdentity_4 V (d ×ˢ (d ×ˢ d)) E.l (fun q : ExplicitConstantsFormCarrier Ω F ρ × ExplicitConstantsFormCarrier Ω F ρ × ExplicitConstantsFormCarrier Ω F ρ => q.1.s * (q.2.1.s * q.2.2.s))
      (fun q : F => q)
    have h1 := supIdentity_4 V d (d ×ˢ d) (fun i : ExplicitConstantsFormCarrier Ω F ρ => i.s) (fun q : ExplicitConstantsFormCarrier Ω F ρ × ExplicitConstantsFormCarrier Ω F ρ => q.1.s * q.2.s)
    have h2 := supIdentity_4 V d d (fun i : ExplicitConstantsFormCarrier Ω F ρ => i.s) (fun i : ExplicitConstantsFormCarrier Ω F ρ => i.s)
    simp only at h0 h1 h2
    simp only [H3Impl, Finset.sup_image, Function.comp_def]
    rw [h0, h1, h2, injectiveIdentity, pow_three]
  have hfull : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → MvPolynomialIdealCondition.sup V.valuation = H3Impl.sup V.valuation :=
    fun V hV => by
      obtain ⟨h1, h2, -⟩ := hd.sec V hV
      rw [hSupEqPow, hSupEqInjectiveIdentity, h1, h2, pow_succ]
  obtain ⟨A1, hA1⟩ := valuationSubringLeSup prodEqZero.cardBound MvPolynomialIdealCondition H3Impl fun V hV => (hfull V hV).ge
  obtain ⟨A2, hA2⟩ := valuationSubringLeSup prodEqZero.cardBound H3Impl MvPolynomialIdealCondition fun V hV => (hfull V hV).le
  have a1 := oneNeZeroMem aevalEqZero {t}
  have a2 := oneNeZeroMem aevalEqZero (Finset.univ.image E.κ)
  have a3 := oneNeZeroMem aevalEqZero ((Finset.univ ×ˢ Finset.univ).image fun p : Fin r × Fin ρ => E.Ξ p.1 p.2)
  have a4Impl := oneNeZeroMem aevalEqZero (d.image ExplicitConstantsFormCarrier.c)
  have ackBound_2 := oneNeZeroMem aevalEqZero ((mvPolynomialSubring d ×ˢ Finset.univ).image fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
  have ackBound_3 := oneNeZeroMem aevalEqZero ((Finset.univ ×ˢ mvPolynomialSubring d).image fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
  have a7 := oneNeZeroMem aevalEqZero (A1 ∪ A2)
  refine hNNInProof (aevalEqZero.both _ _ a1 (aevalEqZero.both _ _ a2 (aevalEqZero.both _ _ a3 (aevalEqZero.both _ _ a4Impl (aevalEqZero.both _ _ ackBound_2
    (aevalEqZero.both _ _ ackBound_3 a7)))))) fun b ⟨h1, h2, h3, h4, h5, h6Impl, h7⟩ => ?_
  have ht : b.1 t ≤ 1 := (h1 t (Finset.mem_singleton_self t)).1
  have hκ : ∀ j, b.1 (E.κ j) ≤ 1 := fun j => (h2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))).1
  have powerSeriesCoeff_13 : ∀ a j, b.1 (E.Ξ a j) ≤ 1 := fun a j =>
    (h3 _ (Finset.mem_image_of_mem (fun p : Fin r × Fin ρ => E.Ξ p.1 p.2) (Finset.mem_univ (a, j)))).1
  have hc : ∀ i ∈ d, b.1 i.c ≤ 1 ∧ (i.c ≠ 0 → b.1 i.c = 1) := fun i hi => h4 _ (Finset.mem_image_of_mem _ hi)
  have uniformPoints : ∀ e ∈ mvPolynomialSubring d, ∀ j, b.1 (e j) ≤ 1 := fun e he j =>
    (h5 _ (Finset.mem_image_of_mem (fun p : (Fin ρ → Ω) × Fin ρ => p.1 p.2)
      (Finset.mem_product.2 ⟨he, Finset.mem_univ j⟩ : (e, j) ∈ mvPolynomialSubring d ×ˢ Finset.univ))).1
  have hfb : ∀ j, ∀ e ∈ mvPolynomialSubring d, b.1 (f j e) ≤ 1 := fun j e he =>
    (h6Impl _ (Finset.mem_image_of_mem (fun p : Fin ρ × (Fin ρ → Ω) => f p.1 p.2)
      (Finset.mem_product.2 ⟨Finset.mem_univ j, he⟩ : (j, e) ∈ Finset.univ ×ˢ mvPolynomialSubring d))).1
  have hball : tailGt b.1 d = {v | ∀ j, b.1 (v j) ≤ 1} := by
    ext v
    simp only [tailGt, Set.mem_ofPred_eq, submoduleIff_16 b.1 (mvPolynomialSubring d) f hf uniformPoints hfb, Pi.smul_apply, smul_eq_mul, map_mul]
    constructor
    · intro h j
      obtain ⟨i, hi, hi0Impl⟩ := hd.base.1
      simpa [(hc i hi).2 hi0Impl] using h i hi j
    · exact fun h i hi j => mul_le_one' (hc i hi).1 (h j)
  have honeImpl : ∀ j, ∀ k, b.1 ((1 : Matrix (Fin ρ) (Fin ρ) Ω) j k) ≤ 1 := fun j k => by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have toIntegerInProof : ∀ V, ValuationConditionConjCondition b.1 V → injectiveIdentity d V ≠ 0 ∧ mvPolynomialPolynomial_3 d V ≠ 0 ∧
      mvPolynomialPolynomial_3 d V ^ 3 * mapDomainEqDegree t E V = injectiveIdentity d V ^ 3 * E.l.sup V.valuation := fun V hV => by
    have hA : ∀ a ∈ A1 ∪ A2, algebraMap Ω F a ∈ V := fun a ha => hV a (h7 a ha).1
    have e := le_antisymm (hA2 V fun a ha => hA a (Finset.mem_union_right _ ha))
      (hA1 V fun a ha => hA a (Finset.mem_union_left _ ha))
    have htwImpl : mapDomainEqDegree t E V = 1 := by
      rw [mapDomainEqDegree, max_eq_left ((V.valuation_le_one_iff _).2 (hV t ht)), one_pow]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hs0
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 hg0
    refine ⟨fun h => hi ?_, fun h => hi' ?_, ?_⟩
    · have hle : V.valuation i.1.s ≤ injectiveIdentity d V := Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.s) i.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · have hle : V.valuation i'.1.g.2 ≤ mvPolynomialPolynomial_3 d V := Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.g.2) i'.2
      rw [h] at hle
      simpa using (Valuation.zero_iff _).1 (le_zero_iff.1 hle)
    · rw [htwImpl, mul_one, ← hSupEqPow, ← hSupEqInjectiveIdentity, e]
  have hmem : ∀ v, v ∈ tailGt b.1 d ↔ ∀ j, b.1 (v j) ≤ 1 := fun v => by rw [hball]; rfl
  refine ⟨hball, ⟨1, 1, fun v hvImpl => vMemSubmodule_6 b.1 ((hmem v).1 hvImpl), fun j => ⟨(hmem _).2 (honeImpl j),
    fun a => normBoundInProof_4 b.1 (fun k => powerSeriesCoeff_13 a k) (honeImpl j)⟩, by simp, by simp⟩, fun v hvImpl => ?_, ?_, toIntegerInProof⟩
  · rw [map_mul]
    exact mul_le_one' (normBoundInProof_4 b.1 hκ ((hmem v).1 hvImpl)) ht
  · refine ⟨by simp, fun y V hV => ⟨1, one_ne_zero, by simp [logLeNatAbs], ?_⟩, fun q _ _ _ => by simp [sumInProof_4],
      fun q _ _ _ => by simp [sumInProof_4], fun q _ _ _ => by simp [sumInProof_4]⟩
    have hH : ValuationConditionConjCondition b.1 V := fun a ha => (hV _).2 ⟨y.algebraMapInProof_4 hC.ratFunc a, by
      rw [y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]; exact ha⟩
    simp only [map_one, one_mul]
    exact (toIntegerInProof V hH).2.2.ge

end Arithmetic.Parshin.CanonicalClassInequality
