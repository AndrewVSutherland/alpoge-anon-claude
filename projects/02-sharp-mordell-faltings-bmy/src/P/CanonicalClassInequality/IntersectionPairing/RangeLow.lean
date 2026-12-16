import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

section rangeInProof_121

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IrreducibleSubmoduleCondition Ω F] [Fintype ι]
  [Fintype κ] {t : Ω}

theorem valuationIdentityDistinct_9 (s : ι → F) (P : PlaceImpl Ω F) : {n | ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = n}.Finite :=
  (Set.finite_range fun i => P.valuationIdentity (s i)).subset fun n ⟨i, _, hi⟩ => ⟨i, hi⟩

theorem valuationIdentityDistinct_7 {s : ι → F} (hs : s ≠ 0) (P : PlaceImpl Ω F) : ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = low s P := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h := Int.csInf_mem (s := {n | ∃ i, s i ≠ 0 ∧ P.valuationIdentity (s i) = n}) ⟨_, i, hi, rfl⟩ (valuationIdentityDistinct_9 s P).bddBelow
  exact h

theorem lowLeValuationIdentity {s : ι → F} (P : PlaceImpl Ω F) {i : ι} (hi : s i ≠ 0) : low s P ≤ P.valuationIdentity (s i) :=
  csInf_le (valuationIdentityDistinct_9 s P).bddBelow ⟨i, hi, rfl⟩

theorem lowInProof_9 (s : ι → F) (P : PlaceImpl Ω F) (i : ι) : P.oneLeFinrank (low s P) (s i) := by
  by_cases hi : s i = 0
  · exact Or.inl hi
  · exact Or.inr (lowLeValuationIdentity P hi)

theorem supportGtLow (hC : CardInjectiveSupportMonomialPrimes) {s : ι → F} (hs : s ≠ 0) :
    (Function.support fun P : PlaceImpl Ω F => -low s P).Finite := by
  have hfin : ∀ i, {P : PlaceImpl Ω F | s i ≠ 0 ∧ P.valuationIdentity (s i) ≠ 0}.Finite := by
    intro i
    by_cases hi : s i = 0
    · simp [hi]
    · exact (hC.ratFunc_4 Ω F (s i) hi).subset fun P hP => hP.2
  refine (Set.finite_iUnion hfin).subset ?_
  intro P hP
  rw [Function.mem_support] at hP
  simp only [Set.mem_iUnion, Set.mem_setOf_eq]
  by_contra hn
  simp only [not_exists, not_and, not_not] at hn
  obtain ⟨i, hi, e⟩ := valuationIdentityDistinct_7 hs P
  exact hP (by rw [← e, hn i hi, neg_zero])

theorem lowIdentity_15 (hC : CardInjectiveSupportMonomialPrimes) {s : ι → F} (hs : s ≠ 0) (P : PlaceImpl Ω F) : aMemB Ω s P = -low s P := by
  unfold aMemB
  rw [FunctionFieldCurves.EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ (supportGtLow hC hs)]

theorem detLogNeZero_2 (hC : CardInjectiveSupportMonomialPrimes) {s : ι → F} (hs : s ≠ 0) (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) :
    detLog s P b ≠ 0 := by
  obtain ⟨i, hi, e⟩ := valuationIdentityDistinct_7 hs P
  obtain ⟨-, -, h3⟩ := aevalIffNeValuationIdentity hC P hi
  rw [e] at h3
  have h4 : 0 < b (P.val (s i / P.aevalIff_4 ^ low s P)) := pos_iff_ne_zero.2 ((map_ne_zero b).2 h3)
  exact (h4.trans_le (Finset.le_sup (f := fun i => b (P.val (s i / P.aevalIff_4 ^ low s P))) (Finset.mem_univ i))).ne'

theorem minIdentity_11 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : logLeNatAbs (x ⊔ y) = min (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [sup_eq_right.2 h, min_eq_right (negLeNegIffLogLeLogLe hx h)]
  · rw [sup_eq_left.2 h, min_eq_left (negLeNegIffLogLeLogLe hy h)]

theorem supGt_2 (hm : BothOffVData L t) {J : Type} (c : J → Ω) :
    ∀ T : Finset J, T.Nonempty → (∀ j ∈ T, c j ≠ 0) → SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (T.sup fun j => b.1 (c j))) := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro h; exact absurd h Finset.not_nonempty_empty
  | insert a T ha ih =>
    intro _ hc
    have h1 := (hm.product (c a) (hc a (Finset.mem_insert_self a T))).1
    rcases T.eq_empty_or_nonempty with rfl | hT
    · simpa using h1
    · have h2 := ih hT fun j hj => hc j (Finset.mem_insert_of_mem hj)
      have h3 := SubmoduleColIdentityCondition.map₂ hm.both (fun u v => min u v) (by simp) h1 h2
      refine (congrArg SubmoduleColIdentityCondition (funext fun b => ?_)).mpr h3
      obtain ⟨j, hj⟩ := hT
      have hp : 0 < T.sup fun j => b.1 (c j) :=
        (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc j (Finset.mem_insert_of_mem hj)))).trans_le
          (Finset.le_sup (f := fun j => b.1 (c j)) hj)
      rw [Finset.sup_insert]
      exact minIdentity_11 (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 (hc a (Finset.mem_insert_self a T)))) hp

theorem univIdentity_50 {J : Type} [Fintype J] (b : Valuation Ω ℝ≥0) (c : J → Ω) :
    (Finset.univ.sup fun j => b (c j)) = (Finset.univ.filter fun j => c j ≠ 0).sup fun j => b (c j) := by
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    by_cases hj : c j = 0
    · simp [hj]
    · exact Finset.le_sup (f := fun j => b (c j)) (by simp [hj])
  · exact Finset.sup_mono (Finset.filter_subset _ _)

theorem detLogGt_3 (k : SchemeBranchSmoothCurveIntegralData) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (P : PlaceImpl Ω F) :
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (detLog s P b.1)) := by
  obtain ⟨i, hi, e⟩ := valuationIdentityDistinct_7 hs P
  obtain ⟨-, -, h3⟩ := aevalIffNeValuationIdentity k.aevalEqAlgebraMap P hi
  rw [e] at h3
  have h := supGt_2 (k.meanInProof ht) (fun i => P.val (s i / P.aevalIff_4 ^ low s P))
    (Finset.univ.filter fun j => P.val (s j / P.aevalIff_4 ^ low s P) ≠ 0) ⟨i, by simp [h3]⟩
    (fun j hj => (Finset.mem_filter.1 hj).2)
  refine (congrArg SubmoduleColIdentityCondition (funext fun b => ?_)).mpr h
  exact congrArg logLeNatAbs (univIdentity_50 b.1 (fun i => P.val (s i / P.aevalIff_4 ^ low s P)))

theorem affineHeightNonneg_4 (k : SchemeBranchSmoothCurveIntegralData) (ht : ElimInrCondition L t) {s : ι → F} (hs : s ≠ 0) (P : PlaceImpl Ω F) :
    0 ≤ affineHeightImpl L s t P := by
  obtain ⟨i, hi, e⟩ := valuationIdentityDistinct_7 hs P
  obtain ⟨-, -, h3⟩ := aevalIffNeValuationIdentity k.aevalEqAlgebraMap P hi
  rw [e] at h3
  have hm := k.meanInProof ht
  have hp := hm.product _ h3
  have hle := hm.vInProof.mono hm.both (detLogGt_3 k ht hs P) hp.1 fun b => negLeNegIffLogLeLogLe
    (pos_iff_ne_zero.2 ((map_ne_zero b.1).2 h3))
    (Finset.le_sup (f := fun i => b.1 (P.val (s i / P.aevalIff_4 ^ low s P))) (Finset.mem_univ i))
  unfold affineHeightImpl
  linarith [hp.2]

theorem valueNonneg_308 (k : SchemeBranchSmoothCurveIntegralData) {s : ι → F} (hs : s ≠ 0) : 0 ≤ (aMemB Ω s).asIdealEqP := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : 0 ≤ (evalLePow Ω (s i) + aMemB Ω s).asIdealEqP := Finsupp.sum_nonneg fun P _ => by
    show 0 ≤ (evalLePow Ω (s i) + aMemB Ω s) P
    rw [Finsupp.add_apply, FunctionFieldCurves.valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 hi, lowIdentity_15 k.aevalEqAlgebraMap hs]
    linarith [lowLeValuationIdentity P hi]
  rw [EqnLocallyOpensToBaseData.mLeAdd, k.aevalEqAlgebraMap.arithmeticCondition_2 Ω F (s i) hi] at h
  linarith

theorem placeConditionLowIdentityMem (k : SchemeBranchSmoothCurveIntegralData) {s : ι → F} (hs : s ≠ 0) (l : ι → L) : powMemSpan Ω s l ∈ pImpl Ω (aMemB Ω s) := by
  rw [k.aevalEqAlgebraMap.placeCondition Ω F (aMemB Ω s) (powMemSpan Ω s l)]
  intro P
  rw [lowIdentity_15 k.aevalEqAlgebraMap hs, neg_neg]
  unfold powMemSpan
  refine P.sumMembership k.aevalEqAlgebraMap.addValuationWithTop _ _ _ fun i _ => ?_
  by_cases hl : algebraMap L Ω (l i) = 0
  · exact Or.inl (by simp [coeffEqSupport, hl])
  · by_cases hi : s i = 0
    · exact Or.inl (by simp [hi])
    · refine Or.inr ?_
      rw [coeffEqSupport, P.valuationIdentityIdentity_7 k.aevalEqAlgebraMap.unfoldVAdd k.aevalEqAlgebraMap.ratFunc hl (s i)]
      exact lowLeValuationIdentity P hi

theorem evalGtIdentity_3 (k : SchemeBranchSmoothCurveIntegralData) (s : ι → F) {σ : F} (hσ : σ ≠ 0) : (evalGt Ω s σ).asIdealEqP = (aMemB Ω s).asIdealEqP := by
  rw [evalGt, EqnLocallyOpensToBaseData.mLeAdd, k.aevalEqAlgebraMap.arithmeticCondition_2 Ω F σ hσ, zero_add]

theorem evalGtIff (k : SchemeBranchSmoothCurveIntegralData) {s : ι → F} (hs : s ≠ 0) {σ : F} (hσ : σ ≠ 0) :
    σ ∈ pImpl Ω (aMemB Ω s) ↔ 0 ≤ evalGt Ω s σ := by
  rw [k.aevalEqAlgebraMap.placeCondition Ω F (aMemB Ω s) σ, Finsupp.le_def]
  refine forall_congr' fun P => ?_
  rw [P.valuationIdentityIff hσ]
  simp only [evalGt, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    FunctionFieldCurves.valuationIdentityIdentity_4 k.aevalEqAlgebraMap.ratFunc_4 hσ, lowIdentity_15 k.aevalEqAlgebraMap hs]
  constructor <;> intro h <;> linarith

section Range

variable {s : ι → F} {s' : κ → F}

theorem existsRangeMemRangeSelf_2 (h : Set.range s' = Set.range s) (i : κ) : ∃ j, s j = s' i := by
  have : s' i ∈ Set.range s := by rw [← h]; exact Set.mem_range_self i
  exact this

theorem existsRangeMemRangeSelf (h : Set.range s' = Set.range s) (i : ι) : ∃ j, s' j = s i := by
  have : s i ∈ Set.range s' := by rw [h]; exact Set.mem_range_self i
  exact this

theorem lowIdentity_26 (h : Set.range s' = Set.range s) (P : PlaceImpl Ω F) : low s' P = low s P := by
  unfold low
  congr 1
  ext n
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := existsRangeMemRangeSelf_2 h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨j, hj⟩ := existsRangeMemRangeSelf h i
    exact ⟨j, by rw [hj]; exact hi, by rw [hj]⟩

theorem univIdentity_63 {M : Type} [SemilatticeSup M] [OrderBot M] (h : Set.range s' = Set.range s) (f : F → M) :
    (Finset.univ.sup fun i => f (s' i)) = Finset.univ.sup fun i => f (s i) := by
  have e : Finset.univ.image s' = Finset.univ.image s := by
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Set.ext_iff.1 h a
  calc (Finset.univ.sup fun i => f (s' i)) = (Finset.univ.image s').sup f := (Finset.sup_image _ _ _).symm
    _ = (Finset.univ.image s).sup f := by rw [e]
    _ = _ := Finset.sup_image _ _ _

theorem lowIdentityEq (h : Set.range s' = Set.range s) : aMemB Ω s' = aMemB Ω s := by
  simp only [aMemB, lowIdentity_26 h]

theorem detLogIdentity_7 (h : Set.range s' = Set.range s) (P : PlaceImpl Ω F) (b : Valuation Ω ℝ≥0) :
    detLog s' P b = detLog s P b := by
  unfold detLog
  rw [lowIdentity_26 h P]
  exact univIdentity_63 h fun a => b (P.val (a / P.aevalIff_4 ^ low s P))

theorem unfoldKeyEq (h : Set.range s' = Set.range s) (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) :
    sInfValuationSubring s' n b φ = sInfValuationSubring s n b φ := by
  unfold sInfValuationSubring
  have key : ∀ (V : ValuationSubring F) (c : Ω),
      (∃ i, ∃ a ∈ V, φ = c • (a * s' i ^ n)) ↔ ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n) := by
    intro V c
    constructor
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := existsRangeMemRangeSelf_2 h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
    · rintro ⟨i, a, ha, e⟩
      obtain ⟨j, hj⟩ := existsRangeMemRangeSelf h i
      exact ⟨j, a, ha, by rw [hj]; exact e⟩
  simp only [key]

theorem elimCondition_12 (h : Set.range s' = Set.range s) {Φ : Finset F} (hc : ElimCondition_2 Φ s) : ElimCondition_2 Φ s' := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hc.1
  obtain ⟨j, hj⟩ := existsRangeMemRangeSelf h i
  refine ⟨Function.ne_iff.2 ⟨j, by rw [hj]; exact hi⟩, fun a c => ?_⟩
  obtain ⟨a', ha⟩ := existsRangeMemRangeSelf_2 h a
  obtain ⟨c', hc'⟩ := existsRangeMemRangeSelf_2 h c
  rw [← ha, ← hc']
  exact hc.2 a' c'

theorem valuationCondition_45 (h : Set.range s' = Set.range s) {Φ : Finset F} {σ : F} (hg : ValuationCondition L t Φ s σ) :
    ValuationCondition L t Φ s' σ := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, by rw [lowIdentityEq h]; exact h2, fun b => ?_⟩
  obtain ⟨S, M, r, hM, hF, hvImpl⟩ := h3 b
  refine ⟨S, M, r, hM, hF, fun i => ?_⟩
  rw [hvImpl i]
  congr 1
  exact (univIdentity_63 h fun a => M.v i a).symm

end Range

end rangeInProof_121

theorem simInProof : IsOpenAnalyticOnNhdCondition_2 := by
  intro k L Ω F _ _ _ _ _ _ t ht ι _ s hs
  refine ⟨fun P => ⟨lowIdentity_15 k.aevalEqAlgebraMap hs P, lowInProof_9 s P, valuationIdentityDistinct_7 hs P,
    fun b => detLogNeZero_2 k.aevalEqAlgebraMap hs P b.1, detLogGt_3 k ht hs P, affineHeightNonneg_4 k ht hs P⟩,
    valueNonneg_308 k hs, placeConditionLowIdentityMem k hs, fun σ hσ => ⟨evalGtIdentity_3 k s hσ, evalGtIff k hs hσ⟩,
    fun κ _ s' h => ⟨lowIdentityEq h, funext fun P => by simp only [affineHeightImpl, detLogIdentity_7 h],
      fun n b => funext (unfoldKeyEq h n b), fun Φ => ⟨elimCondition_12 h, fun σ hσ => valuationCondition_45 h hσ⟩⟩⟩

end Arithmetic.Parshin.Inter
