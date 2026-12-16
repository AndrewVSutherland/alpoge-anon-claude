import P.CanonicalClassInequality.NodeLengthInequality.Uniform
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

open Module FunctionFieldCurves
open scoped NNReal Classical Matrix

namespace MonoFamIsClosedIInterData

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem valuationLeM_3 (V : ValuationSubring F) (φ : submoduleAddSubmonoid F ρ →ₗ[F] F) {S : Set (submoduleAddSubmonoid F ρ)} {M : V.ValueGroup}
    (h : ∀ s ∈ S, V.valuation (φ s) ≤ M) {w : submoduleAddSubmonoid F ρ} (hw : w ∈ Submodule.span V S) : V.valuation (φ w) ≤ M := by
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (V.valuation.map_add _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx

theorem matrixZModMemT (V : ValuationSubring F) (κ : Fin ρ → Ω) {S : Set (submoduleAddSubmonoid F ρ)} {T : Submodule V (F × F)}
    (h : ∀ s ∈ S, matrixZMod κ s ∈ T) {w : submoduleAddSubmonoid F ρ} (hw : w ∈ Submodule.span V S) : matrixZMod κ w ∈ T := by
  rw [← matrixZModIdentity_6]
  induction hw using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact T.add_mem hx hy
  | smul c x _ hx =>
    have e : c • x = (c : F) • x := rfl
    rw [e, map_smul]
    exact T.smul_mem c hx

def mvPolynomialInProof_435 (c : F) (j : Fin ρ) : submoduleAddSubmonoid F ρ →ₗ[F] F where
  toFun g := g.1 j - g.2 * c
  map_add' g g' := by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  map_smul' a g := by simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem sIdentity_33 {d : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {s : submoduleAddSubmonoid F ρ} (h : s ∈ (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ))) : ∃ i ∈ d, i.g = s := by
  simpa [valuationLtIsAlgebraic] using h

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem coeSubsetImageSubsetImageSubset {d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hs : d ⊆ d') : (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ)) ⊆ valuationLtIsAlgebraic d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

omit [Field Ω] [Field F] [Algebra Ω F] in
theorem coeSubsetImageSubsetImageSubset_2 {d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hs : d ⊆ d') : (mvPolynomialSubring d : Set (Fin ρ → Ω)) ⊆ mvPolynomialSubring d' :=
  Finset.coe_subset.2 (Finset.image_subset_image hs)

variable {b : Valuation Ω ℝ≥0} {d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ)} (hs : d ⊆ d') (hd : ∀ i ∈ d', i ∈ d ∨ SubmoduleMvPolynomialCondition b d i)
include hs hd

theorem injectiveIdentityIdentity_3 {V : ValuationSubring F} (hH : ValuationConditionConjCondition b V) : injectiveIdentity d' V = injectiveIdentity d V := by
  unfold injectiveIdentity
  exact le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.s) h) fun h => (h.1 V hH).2)
    (Finset.sup_mono hs)

theorem maxIdentity_10 {V : ValuationSubring F} (hH : ValuationConditionConjCondition b V) : mvPolynomialPolynomial_3 d' V = mvPolynomialPolynomial_3 d V := by
  unfold mvPolynomialPolynomial_3
  refine le_antisymm (Finset.sup_le fun i hi => (hd i hi).elim
    (fun h => Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.g.2) h) fun h => ?_) (Finset.sup_mono hs)
  have := valuationLeM_3 V (LinearMap.snd F (Fin ρ → F) F) (M := d.sup fun i => V.valuation i.g.2)
    (S := valuationLtIsAlgebraic d) (fun s hs' => by
      obtain ⟨i', hi', rfl⟩ := sIdentity_33 hs'
      exact Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.g.2) hi') (h.1 V hH).1
  simpa using this

theorem submoduleIdentity_166 {V : ValuationSubring F} (hH : ValuationConditionConjCondition b V) :
    Submodule.span V (valuationLtIsAlgebraic d' : Set (submoduleAddSubmonoid F ρ)) = Submodule.span V (valuationLtIsAlgebraic d : Set (submoduleAddSubmonoid F ρ)) := by
  refine le_antisymm (Submodule.span_le.2 fun s hs' => ?_) (Submodule.span_mono (coeSubsetImageSubsetImageSubset hs))
  obtain ⟨i, hi, rfl⟩ := sIdentity_33 hs'
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact (h.1 V hH).1

theorem submoduleIdentity_223 : Submodule.span b.integer (mvPolynomialSubring d' : Set (Fin ρ → Ω)) = Submodule.span b.integer (mvPolynomialSubring d) := by
  refine le_antisymm (Submodule.span_le.2 fun e he => ?_) (Submodule.span_mono (coeSubsetImageSubsetImageSubset_2 hs))
  obtain ⟨i, hi, rfl⟩ : ∃ i ∈ d', i.e = e := by simpa [mvPolynomialSubring] using he
  rcases hd i hi with h | h
  · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h))
  · exact h.2.1

omit hs hd [Field F] [Algebra Ω F] in
theorem powMembership_47 {U : Submodule b.integer (Fin ρ → Ω)} {v : Fin ρ → Ω} (h : ∀ i ∈ d, i.c • v ∈ U) {c : Ω}
    (hc : b c ≤ d.sup fun i => b i.c) : c • v ∈ U := by
  rcases d.eq_empty_or_nonempty with rfl | hNeInProof
  · have : c = 0 := by simpa using hc
    simp [this]
  obtain ⟨i, hi, e⟩ := d.exists_mem_eq_sup hNeInProof fun i => b i.c
  rw [e] at hc
  by_cases h0 : i.c = 0
  · have : c = 0 := by simpa [h0] using hc
    simp [this]
  have hmem : c / i.c ∈ b.integer := by
    rw [Valuation.mem_integer_iff, map_div₀]
    exact div_le_one_of_le₀ hc (by simp)
  have key := U.smul_mem (⟨c / i.c, hmem⟩ : b.integer) (h i hi)
  have e2 : (⟨c / i.c, hmem⟩ : b.integer) • (i.c • v) = c • v := by
    change (c / i.c) • (i.c • v) = c • v
    rw [smul_smul, div_mul_cancel₀ _ h0]
  rwa [e2] at key

theorem tailGtIdentity : tailGt b d' = tailGt b d := by
  ext v
  simp only [tailGt, Set.mem_ofPred_eq, submoduleIdentity_223 hs hd]
  refine ⟨fun h i hi => h i (hs hi), fun h i hi => ?_⟩
  rcases hd i hi with hi' | hD
  · exact h i hi'
  · exact powMembership_47 h hD.2.2

variable (E : Ext Ω F ρ r) (n : ℕ)

theorem baseTopUnique (h : IntegralIdentityLogCondition E n d) : IntegralIdentityLogCondition E n d' := by
  refine ⟨⟨?_, ?_⟩, fun V hV => ?_⟩
  · obtain ⟨i, hi, hc⟩ := h.base.1
    exact ⟨i, hs hi, hc⟩
  · exact top_unique (h.base.2 ▸ Submodule.span_mono (coeSubsetImageSubsetImageSubset_2 hs))
  · have hH : ValuationConditionConjCondition b V := fun a _ => hV a
    obtain ⟨h1, h2, h3⟩ := h.sec V hV
    rw [injectiveIdentityIdentity_3 hs hd hH, maxIdentity_10 hs hd hH]
    refine ⟨h1, h2, fun i hi j => ?_⟩
    rcases hd i hi with hi' | hD
    · exact h3 i hi' j
    · have := valuationLeM_3 V (mvPolynomialInProof_435 (E.prodMemF V j) j) (S := valuationLtIsAlgebraic d) (fun s hs' => by
        obtain ⟨i', hi', rfl⟩ := sIdentity_33 hs'
        exact h3 i' hi' j) (hD.1 V hH).1
      exact this

theorem xMemSubmoduleSubfield (t : Ω) {V : ValuationSubring F} (hH : ValuationConditionConjCondition b V) (h : AtTopMeasureCondition t E b d V) : AtTopMeasureCondition t E b d' V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvImpl, hxV, ⟨p, hp, ⟨c, p₀, hp₀, hpc⟩, w, hw⟩, he⟩ := h
  refine ⟨u, x, σ, hu, hx, hσ, by rw [injectiveIdentityIdentity_3 hs hd hH]; exact hvImpl, hxV,
    ⟨p, by rw [tailGtIdentity hs hd]; exact hp, ⟨c, p₀, coeSubsetImageSubsetImageSubset_2 hs hp₀, hpc⟩, w, ?_⟩, he⟩
  rw [submoduleIdentity_166 hs hd hH, tailGtIdentity hs hd]
  exact hw

theorem submoduleSpanInProof_31 {V : ValuationSubring F} (hH : ValuationConditionConjCondition b V) (h : MatrixZModSubmoduleCondition E d V) : MatrixZModSubmoduleCondition E d' V := by
  intro i hi
  have hsub : Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ} ≤
      Submodule.span V {ω | ∃ i' ∈ d', ∃ i'' ∈ d', ω = i'.s • matrixIdentity_10 E.a E.X.D i''.φ} :=
    Submodule.span_mono fun ω hω => by
      obtain ⟨i', hi', i'', hi'', e⟩ := hω
      exact ⟨i', hs hi', i'', hs hi'', e⟩
  rcases hd i hi with hi' | hD
  · exact hsub (h i hi')
  · refine hsub (matrixZModMemT V E.κ (S := valuationLtIsAlgebraic d) (fun s hs' => ?_) (hD.1 V hH).1)
    obtain ⟨i', hi', rfl⟩ := sIdentity_33 hs'
    exact h i' hi'

theorem admValuationBound (t : Ω) (h : SubfieldWittVectorCondition L t E n b d) : SubfieldWittVectorCondition L t E n b d' where
  adm := baseTopUnique hs hd E n h.adm
  valuationBound_2 V hV := xMemSubmoduleSubfield hs hd E t hV (h.valuationBound_2 V hV)
  log V hV := submoduleSpanInProof_31 hs hd E hV (h.log V hV)
  hTailGtLeOne := by rw [tailGtIdentity hs hd]; exact h.hTailGtLeOne

theorem unfoldInProof_19 {z y : ℝ} (h : MatrixTailGtCondition E b d z y) : MatrixTailGtCondition E b d' z y := by
  unfold MatrixTailGtCondition at h ⊢
  rw [tailGtIdentity hs hd]
  exact h

omit hs hd in
theorem algebraMapInProof_144 [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (y : PlaceImpl Ω F) {V : ValuationSubring F}
    (hV : ∀ f, f ∈ V ↔ y.oneLeFinrank 0 f ∧ b (y.val f) ≤ 1) : ValuationConditionConjCondition b V := by
  intro a ha
  rw [hV, y.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
  exact ⟨y.algebraMapInProof_4 hC.ratFunc a, ha⟩

theorem algebraMapMaxIdentity [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (t : Ω) {μ : PlaceImpl Ω F → ℝ} (h : PlaceValuationSubringCondition_2 t E b d μ) :
    PlaceValuationSubringCondition_2 t E b d' μ := fun y V hV => by
  have hH := algebraMapInProof_144 hC y hV
  rw [injectiveIdentityIdentity_3 hs hd hH, maxIdentity_10 hs hd hH]
  exact h y V hV

theorem countBound [IrreducibleSubmoduleCondition Ω F] (hC : CardInjectiveSupportMonomialPrimes) (t : Ω) {μ : PlaceImpl Ω F → ℝ} {𝒱 : Finset (ValuationSubring F)}
    {z : ℝ} (h : CountImpl t E n b d μ 𝒱 z) : CountImpl t E n b d' μ 𝒱 z where
  theoremProved := h.theoremProved
  depth := algebraMapMaxIdentity hs hd E hC t h.depth
  top q hq h0 hV := h.top q hq h0 fun V hV' => (hV V hV').trans (maxIdentity_10 hs hd (h.theoremProved V hV'))
  twist q hq h0 hV := h.twist q hq h0 fun V hV' => (hV V hV').trans (injectiveIdentityIdentity_3 hs hd (h.theoremProved V hV'))
  can := h.can

end MonoFamIsClosedIInterData

theorem hsHd : BoundedDegreeRulesConditionCondition := by
  intro k L Ω F _ _ _ _ _ _ t ht hg ρ r E η ξ hE b n d d' y hG hs hd
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨MonoFamIsClosedIInterData.admValuationBound hs hd E n t hF, z, μ, 𝒱, MonoFamIsClosedIInterData.unfoldInProof_19 hs hd E hP,
    MonoFamIsClosedIInterData.countBound hs hd E n k.aevalEqAlgebraMap t hC⟩

end Arithmetic.Parshin.CanonicalClassInequality
