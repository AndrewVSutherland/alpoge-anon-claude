import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace algebraMapPos_2

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def valuationSubringInProof_9 (b : Valuation Ω ℝ≥0) (V : ValuationSubring F) (hV : ValuationConditionConjCondition b V) :
    ValuationSubring F where
  carrier := {f | ∃ c : Ω, c ≠ 0 ∧ algebraMap Ω F c * f ∈ V}
  mul_mem' := by
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', ?_⟩
    have e : algebraMap Ω F (c * c') * (f * g) =
        (algebraMap Ω F c * f) * (algebraMap Ω F c' * g) := by
      rw [map_mul]; ring
    rw [e]
    exact mul_mem hf hg
  one_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    have key : ∀ (f g : F) (c c' : Ω), c ≠ 0 → c' ≠ 0 → b c ≤ b c' →
        algebraMap Ω F c * f ∈ V → algebraMap Ω F c' * g ∈ V →
          algebraMap Ω F c * (f + g) ∈ V := by
      intro f g c c' hc hc' hle hf hg
      have hq : algebraMap Ω F (c / c') ∈ V := hV _ (by
        rw [map_div₀]
        exact div_le_one_of_le₀ hle (by positivity))
      have e : algebraMap Ω F (c / c') * algebraMap Ω F c' = algebraMap Ω F c := by
        rw [← map_mul, div_mul_cancel₀ c hc']
      have hg' : algebraMap Ω F c * g ∈ V := by
        rw [← e, mul_assoc]
        exact mul_mem hq hg
      rw [mul_add]
      exact add_mem hf hg'
    rintro f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    rcases le_total (b c) (b c') with hle | hle
    · exact ⟨c, hc, key f g c c' hc hc' hle hf hg⟩
    · refine ⟨c', hc', ?_⟩
      rw [add_comm]
      exact key g f c' c hc' hc hle hg hf
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro f ⟨c, hc, hf⟩
    exact ⟨c, hc, by rw [mul_neg]; exact neg_mem hf⟩
  mem_or_inv_mem' := by
    intro f
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨1, one_ne_zero, by simpa using h⟩
    · exact Or.inr ⟨1, one_ne_zero, by simpa using h⟩

def evalDistinct {S : FintFieldAlgRedData L} (M : EtaleCoordinates Ω F S) (i : S.ι) (b : Valuation Ω ℝ≥0)
    (hM : ValuationAlgebraMapInjRedData b M.toValuationRedRedData) (V : ValuationSubring F) (hle : ∀ f ∈ V, M.v i f ≤ 1) :
    ValuationSubring (S.K i) where
  carrier := M.red i '' (V : Set F)
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, mul_mem hf hg, hM.polynomialIdentityIdentity i f g (hle f hf) (hle g hg)⟩
  one_mem' := ⟨1, V.one_mem, hM.redEqOne i⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, add_mem hf hg, hM.polynomialIdentityIdentity_2 i f g (hle f hf) (hle g hg)⟩
  zero_mem' := ⟨0, V.zero_mem, hM.redEqZero i⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, neg_mem hf, hM.redIdentity_7 (hle f hf)⟩
  mem_or_inv_mem' := by
    intro y
    obtain ⟨f, hf1, rfl⟩ := hM.hRedEqY i y
    by_cases h0 : M.red i f = 0
    · exact Or.inl ⟨0, V.zero_mem, by rw [hM.redEqZero i, h0]⟩
    have hvImpl : M.v i f = 1 := (hM.redIff hf1).2 h0
    rcases V.mem_or_inv_mem f with h | h
    · exact Or.inl ⟨f, h, rfl⟩
    · exact Or.inr ⟨f⁻¹, h, hM.redIdentity_2 hvImpl⟩

variable [IrreducibleSubmoduleCondition Ω F] {t : Ω}

theorem aMemV_5 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) {V : ValuationSubring F} (hV : ValuationConditionConjCondition b.1 V)
    (x : PlaceImpl Ω F) (hx : ∀ g, x.oneLeFinrank 1 g → g ∈ V) : ∀ a ∈ M.idealMvPowerSeries (M.sp x), a ∈ V := by
  intro a ha
  have hx0 : x.oneLeFinrank 0 a := ha.1 x (M.overInProof x)
  have h1 := x.algebraMapInProof_11 k.aevalEqAlgebraMap hx0
  have hvImpl := ((k.submoduleMembership_2 h X hM).value (M.sp x) a ha).2 x (M.overInProof x)
  have hb : b.1 (x.val a) ≤ 1 := (k.scaleInProof_2 h b).eRealLeDeg hvImpl
  have e : a = (a - algebraMap Ω F (x.val a)) + algebraMap Ω F (x.val a) := by ring
  rw [e]
  exact add_mem (hx _ h1) (hV _ hb)

theorem existsKeyRed (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (X : Frame Ω F) {b : FieldPointAbsoluteValueStrictData L t} {S : FintFieldAlgRedData L}
    {M : EtaleCoordinates Ω F S} (hM : ValuationEtaleCoordinatesSlopePar b.1 M) {V : ValuationSubring F} (hV : ValuationConditionConjCondition b.1 V) (i : S.ι)
    (hle : ∀ f ∈ V, M.v i f ≤ 1) (hlt : ∀ f, M.v i f < 1 → f ∈ V) :
    ∃ β, ∀ a ∈ M.idealMvPowerSeries β, a ∈ V := by
  have hTendstoIdentity := hM.toValuationAlgebraMapInjRedData
  have key : ∀ a, M.v i a ≤ 1 → M.red i a ∈ evalDistinct M i b.1 hTendstoIdentity V hle → a ∈ V := by
    rintro a ha ⟨f, hf, hfaImpl⟩
    have hlt' : M.v i (a - f) < 1 := (hTendstoIdentity.polynomialIdentityIffCoeff ha (hle f hf)).1 hfaImpl.symm
    have := add_mem (hlt _ hlt') hf
    simpa using this
  by_cases hT : evalDistinct M i b.1 hTendstoIdentity V hle = ⊤
  · obtain ⟨P⟩ : Nonempty (PlaceImpl L (S.K i)) := by
      have := k.aevalEqAlgebraMap.ratFunc_8 L (S.K i)
      exact inferInstance
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    rw [hT]
    exact ValuationSubring.mem_top _
  · let P : PlaceImpl L (S.K i) := ⟨evalDistinct M i b.1 hTendstoIdentity V hle,
      fun c => ⟨_, hV _ ((k.scaleInProof_2 h b).logBound_5 c), hTendstoIdentity.polynomialIdentityEqAlgebraMap i c⟩, hT⟩
    refine ⟨⟨i, P⟩, fun a ha => key a ha.2.1 ?_⟩
    have h0 := ((k.submoduleMembership_2 h X hM).value ⟨i, P⟩ a ha).1
    exact (k.aevalEqAlgebraMap.placeCondition_2 L (S.K i) P _).2 h0

end algebraMapPos_2

theorem algebraMapPos_2 : ArithmeticCondition_110 := by
  intro k hU hR _ L Ω F _ _ _ _ _ _ t h X b S M hM V hV
  by_cases mvPowerSeriesPderiv : ∀ a : Ω, algebraMap Ω F a ∈ V
  · by_cases hT : V = ⊤
    · obtain ⟨i⟩ := S.pos
      obtain ⟨P⟩ : Nonempty (PlaceImpl L (S.K i)) := by
        have := k.aevalEqAlgebraMap.ratFunc_8 L (S.K i)
        exact inferInstance
      exact ⟨⟨i, P⟩, fun a _ => hT ▸ ValuationSubring.mem_top a⟩
    · let x : PlaceImpl Ω F := ⟨V, mvPowerSeriesPderiv, hT⟩
      refine ⟨M.sp x, algebraMapPos_2.aMemV_5 k h X hM hV x fun g hg => ?_⟩
      exact (k.aevalEqAlgebraMap.placeCondition_2 Ω F x g).2 (x.leTransInProof (by norm_num) hg)
  have hiff : ∀ a, algebraMap Ω F a ∈ V ↔ b.1 a ≤ 1 :=
    ((hU L Ω t h F V).2 b hV).resolve_left mvPowerSeriesPderiv
  by_cases hW : algebraMapPos_2.valuationSubringInProof_9 b.1 V hV = ⊤
  · have hscImpl : ∀ f : F, ∃ c : Ω, c ≠ 0 ∧ c • f ∈ V := fun f => by
      have hf : f ∈ algebraMapPos_2.valuationSubringInProof_9 b.1 V hV := hW ▸ ValuationSubring.mem_top f
      obtain ⟨c, hc, hcf⟩ := hf
      exact ⟨c, hc, by rwa [Algebra.smul_def]⟩
    obtain ⟨w, hw1, hw⟩ := hR L Ω F b.1 (k.scaleInProof_2 h b) V hiff hscImpl
    obtain ⟨β, hβ⟩ := hM.centre w hw1
    rcases k.loc.inside L Ω F t h X b S M hM β w hw1 hβ with hw' | hw' | ⟨h1, h2⟩
    · rw [hw'] at hw
      exact algebraMapPos_2.existsKeyRed k h X hM hV β.1 (fun f hf => (hw f).2 hf) (fun f hf => (hw f).1 hf)
    · rw [hw'] at hw
      exact algebraMapPos_2.existsKeyRed k h X hM hV (S.topInProof β).1 (fun f hf => (hw f).2 hf)
        (fun f hf => (hw f).1 hf)
    · refine ⟨β, fun a ha => ?_⟩
      obtain ⟨e, he, a', ha', a'', ha'', rfl⟩ := (k.loc.split L Ω F t h X b S M hM β).2 a ha
      refine add_mem (add_mem (hV e he) ?_) ?_
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a' ha')) h1
      · apply (hw _).1
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (hβ a'' ha'')) h2
  · have hAlgebraMapEqBy_30 : ∀ c : Ω, algebraMap Ω F c ∈ algebraMapPos_2.valuationSubringInProof_9 b.1 V hV := by
      intro c
      by_cases hc : c = 0
      · rw [hc, map_zero]
        exact (algebraMapPos_2.valuationSubringInProof_9 b.1 V hV).zero_mem
      · refine ⟨c⁻¹, inv_ne_zero hc, ?_⟩
        rw [← map_mul, inv_mul_cancel₀ hc, map_one]
        exact V.one_mem
    let x : PlaceImpl Ω F := ⟨algebraMapPos_2.valuationSubringInProof_9 b.1 V hV, hAlgebraMapEqBy_30, hW⟩
    refine ⟨M.sp x, algebraMapPos_2.aMemV_5 k h X hM hV x fun g hg => ?_⟩
    by_contra hg'
    have hg0 : g ≠ 0 := fun e => hg' (e ▸ V.zero_mem)
    have hinv : g⁻¹ ∈ V := (V.mem_or_inv_mem g).resolve_left hg'
    have hx : x.oneLeFinrank 0 g⁻¹ := (k.aevalEqAlgebraMap.placeCondition_2 Ω F x _).1 ⟨1, one_ne_zero, by simpa using hinv⟩
    rw [x.valuationIdentityIff (inv_ne_zero hg0), x.orderIdentity k.aevalEqAlgebraMap.unfoldVAdd hg0] at hx
    rw [x.valuationIdentityIff hg0] at hg
    omega

end Arithmetic.Parshin.NodalReduction
