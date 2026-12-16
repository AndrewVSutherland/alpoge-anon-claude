import P.CanonicalClassInequality.WeightedNodeInequality.FillAdm
import P.CanonicalClassInequality.WeightedNodeInequality.Prods
import P.CanonicalClassInequality.NodeLengthInequality.AdjoinSimpleGen

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData

open Module FunctionFieldCurves IntermediateField Parshin.NodalReduction
open scoped NNReal Classical Matrix

theorem AtTopMeasureCondition.intermediateFieldGt {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (ExplicitConstantsFormCarrier Ω F ρ)} {V : ValuationSubring F}
    (hF : AtTopMeasureCondition t E N b d d' V) (T : submoduleAddSubmonoid F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ injectiveIdentity d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : ExplicitConstantsFormCarrier Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem ExplicitConstantsFormCarrier.g hi))
  rw [← e, map_add]
  refine U.add_mem (uMembership_6 T ?_ hy) (uMembership_6 T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact submoduleMembership_6 hl.xiImpl (h u hu.le e)

open CanonicalClassInequality.BoundedDegreeImpl in
theorem adjoinSimpleGen : BoundedDegreeCondition_4 := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.prodEqZero.cardBound Ω F (submoduleAddSubmonoid F ρ) (valuationLtIsAlgebraic d') i.g fun V hV =>
    (he.valuationBound_2 V fun a _ => hV a).intermediateFieldGt LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (xEqY_42 V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc hMaxEqLeMaxLeft hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := imageMembership c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open CanonicalClassInequality.MvPolynomialLenData in
theorem meanAdm : ArithmeticCondition_43 := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have aevalEqZero : BothOffVData L t := o.k.meanInProof hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have valuationBound_2 := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.valuationBound_2 V fun a _ => hV a
  have hA := inductionOnEmptyMem_2 aevalEqZero d fun i hi => inductionOnEmptyMem_2 aevalEqZero Finset.univ fun j _ =>
    wMembership_16 aevalEqZero o.prodEqZero.cardBound _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := inductionOnEmptyMem_2 aevalEqZero d fun i hi => inductionOnEmptyMem_2 aevalEqZero d fun i' hi' => inductionOnEmptyMem_2 aevalEqZero Finset.univ fun j _ =>
    wMembership_16 aevalEqZero o.prodEqZero.cardBound (prodsImpl d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [valuationIff_18, prodsEqInjectiveIdentity V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.prodMemF V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.prodMemF V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : ExplicitConstantsFormCarrier Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := inductionOnEmptyMem_2 aevalEqZero d fun i hi => wMembership_16 aevalEqZero o.prodEqZero.cardBound (logBound_33 E d) (matrixZMod E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := valuationBound_2 V hV
    obtain ⟨i₀, hi₀, e⟩ := coeffDistinct hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine submoduleLeW ?_ (hl.log _ (Finset.mem_image_of_mem ExplicitConstantsFormCarrier.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine uMembership_5 h0 ?_ (Submodule.subset_span (by rw [logBoundEqI]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((comapIffValuation_5 V h0).1 (hu.trans e).le) hl.xiImpl
  have hS := inductionOnEmptyMem_2 aevalEqZero d' fun i hi => inductionOnEmptyMem_2 aevalEqZero Finset.univ fun j _ =>
    wMembership_16 aevalEqZero o.prodEqZero.cardBound (d.image ExplicitConstantsFormCarrier.s) (i.g.1 j) fun V hV =>
      (valuationBound_2 V hV).intermediateFieldGt (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact submoduleMembership_6 (hV (e j)) ((valuationIff_18 V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (valuationBound_2 ⊤ fun _ => trivial).intermediateFieldGt (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine hNNInProof (aevalEqZero.both _ _ (o.parInProof_6 L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (aevalEqZero.both _ _ hA (aevalEqZero.both _ _ hM (aevalEqZero.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, hvImpl⟩
  have lE : ∃ c : L, ∀ v ∈ tailGt b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v hvImpl => by simpa using hκ v hvImpl⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => existsMemEqSupValuation hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => logBoundEqI E d ▸ hl i hi V hV, lE⟩
  obtain ⟨hsuImpl, hsg, hc⟩ := hs V hV
  obtain ⟨m, hmdImpl, hvu⟩ := coeffDistinct hF.adm V
  obtain ⟨m', hFinrankEqBy_4, hValuationIdentity_4⟩ : ∃ i ∈ d, mvPolynomialPolynomial_3 d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => hsuImpl (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [hValuationIdentity_4, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : submoduleAddSubmonoid F ρ) ∈ aevalIdentity_2 V (m.s * 1) (up F '' tailGt b.1 d) :=
    coeffIdentityMembership (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact aevalIdentityIffValuationBound _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ hmdImpl, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [onePointIdentity_2, ← matrixZModIdentity_6], fun g hg => ?_, by simp [onePointIdentity_2]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := MonoFamIsClosedIInterData.sIdentity_33 hg
  · refine impGcongrSubset (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (valuationIff_18 V _ _).1 (hm i hi m' hFinrankEqBy_4 j (by simp) V hV)
      rw [prodsEqInjectiveIdentity V hd, hvu, hValuationIdentity_4, ← map_mul] at this
      rw [div_div]
      exact (comapIffValuation_5 V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [logBoundEqI, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact aevalIdentityMembership_2 hu ((comapIffValuation_5 V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (comapIffValuation_5 V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (valuationIff_18 V _ _).1 (hvImpl i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ ExplicitConstantsFormCarrier.s) = _ from hvu] at this

end Arithmetic.Parshin.CanonicalClassInequality.SubringOrderExponentTestData
