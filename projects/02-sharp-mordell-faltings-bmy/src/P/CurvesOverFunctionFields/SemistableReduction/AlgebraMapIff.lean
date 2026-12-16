import P.CurvesOverFunctionFields.SemistableReduction.Subring

namespace Arithmetic.FunctionFieldCurves.NodalReduction

open Module Polynomial IntermediateField
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}
  {S : FintFieldAlgRedData L} {V : ValuationRedRedData F S} {β : S.endInProof}

theorem inlInProof_25 (hV : ValuationAlgebraMapInjRedData b V) {a : F} (h : V.v β.1 a < 1) : V.AevalNormCondition β a :=
  ⟨h.le, Or.inl ((hV.polynomialIdentityEqZero _ _ h.le).2 h)⟩

theorem leTransInProof_3 {a : F} (h : V.AevalNormCondition β a) : V.CoeffEvalCondition a β := β.2.leTransInProof (by norm_num) h.2

theorem aevalIff_9 (hC : CardInjectiveSupportMonomialPrimes) {a : F} : V.AevalNormCondition β a ↔ V.v β.1 a ≤ 1 ∧ V.CoeffEvalCondition a β ∧ V.ev β a = 0 :=
  ⟨fun h => ⟨h.1, leTransInProof_3 h, (β.2.iffAlgebraMap hC (leTransInProof_3 h)).2 h.2⟩,
    fun h => ⟨h.1, (β.2.iffAlgebraMap hC h.2.1).1 h.2.2⟩⟩

theorem arithmeticInProof_229 (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a a' : F} (h : V.AevalNormCondition β a) (h' : V.AevalNormCondition β a') :
    V.AevalNormCondition β (a + a') :=
  ⟨hV.addLeOne h.1 h'.1, by rw [hV.polynomialIdentityIdentity_2 _ _ _ h.1 h'.1]; exact hC.addValuationWithTop _ _ _ _ _ _ h.2 h'.2⟩

theorem redIdentityUnfoldVAdd (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a a' : F} (h : V.AevalNormCondition β a) (h' : V.AevalNormCondition β a') :
    V.AevalNormCondition β (a - a') :=
  ⟨hV.subLeOne h.1 h'.1, by rw [hV.redIdentity h.1 h'.1]; exact β.2.subEqAddNeg hC.unfoldVAdd hC.addValuationWithTop h.2 h'.2⟩

theorem algebraMapInProof_31 (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a a' : F} (h : V.AevalNormCondition β a) (h1 : V.v β.1 a' ≤ 1)
    (h2 : V.CoeffEvalCondition a' β) : V.AevalNormCondition β (a * a') :=
  ⟨hV.mulLeOne h.1 h1, by rw [hV.polynomialIdentityIdentity _ _ _ h.1 h1]; simpa using β.2.algebraMapInProof_3 hC.unfoldVAdd h.2 h2⟩

theorem algebraMapBound_6 (hC : CardInjectiveSupportMonomialPrimes) (hb : ValuationCharCharZeroOffDiagData L b) (hV : ValuationAlgebraMapInjRedData b V) {c : Ω} (hc : b c ≤ 1) :
    V.v β.1 (algebraMap Ω F c) ≤ 1 ∧ V.CoeffEvalCondition (algebraMap Ω F c) β := by
  obtain ⟨l, hl⟩ := hb.residue c hc
  refine ⟨by rwa [hV.ext], ?_⟩
  unfold ValuationRedRedData.CoeffEvalCondition
  rw [hV.redEqAlgebraMap (hb.logBound_5 l) hl]
  exact β.2.algebraMapInProof_4 hC.ratFunc l

theorem dimInProof_7 (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.CoeffEvalCondition a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.CoeffEvalCondition a' β) : V.v β.1 (a + a') ≤ 1 ∧ V.CoeffEvalCondition (a + a') β :=
  ⟨hV.addLeOne h.1 h'.1, by
    unfold ValuationRedRedData.CoeffEvalCondition; rw [hV.polynomialIdentityIdentity_2 _ _ _ h.1 h'.1]; exact hC.addValuationWithTop _ _ _ _ _ _ h.2 h'.2⟩

theorem polynomialIdentity_5 (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a a' : F} (h : V.v β.1 a ≤ 1 ∧ V.CoeffEvalCondition a β)
    (h' : V.v β.1 a' ≤ 1 ∧ V.CoeffEvalCondition a' β) : V.v β.1 (a * a') ≤ 1 ∧ V.CoeffEvalCondition (a * a') β :=
  ⟨hV.mulLeOne h.1 h'.1, by
    unfold ValuationRedRedData.CoeffEvalCondition; rw [hV.polynomialIdentityIdentity _ _ _ h.1 h'.1]; simpa using β.2.algebraMapInProof_3 hC.unfoldVAdd h.2 h'.2⟩

theorem algebraMapIff_9 (hC : CardInjectiveSupportMonomialPrimes) (hb : ValuationCharCharZeroOffDiagData L b) (hV : ValuationAlgebraMapInjRedData b V) {c : Ω} :
    V.AevalNormCondition β (algebraMap Ω F c) ↔ b c < 1 := by
  refine ⟨fun h => ?_, fun h => inlInProof_25 hV (by rwa [hV.ext])⟩
  obtain ⟨l, hl⟩ := hb.residue c (by simpa [hV.ext] using h.1)
  have h2 := h.2
  rw [hV.redEqAlgebraMap (hb.logBound_5 l) hl] at h2
  simpa [β.2.cEqZero_2 hC.ratFunc h2] using hl

theorem notNotInProof_2 (hC : CardInjectiveSupportMonomialPrimes) (hb : ValuationCharCharZeroOffDiagData L b) (hV : ValuationAlgebraMapInjRedData b V) : ¬V.AevalNormCondition β 1 := by
  simpa using (algebraMapIff_9 (β := β) (c := 1) hC hb hV).not

theorem addDistinct (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.CoeffEvalCondition a β) (h' : ¬V.AevalNormCondition β a) :
    a ≠ 0 ∧ V.v β.1 a = 1 ∧ V.v β.1 a⁻¹ ≤ 1 ∧ V.CoeffEvalCondition a⁻¹ β := by
  have h1 : V.v β.1 a = 1 := le_antisymm h.1 (not_lt.1 fun hh => h' (inlInProof_25 hV hh))
  have h0 : V.red β.1 a ≠ 0 := (hV.redIff h.1).1 h1
  refine ⟨by rintro rfl; simp at h1, h1, by simp [h1], ?_⟩
  unfold ValuationRedRedData.CoeffEvalCondition
  rw [hV.redIdentity_2 h1]
  refine β.2.inrOrderIdentity hC h0 ?_
  have h2 := (β.2.valuationIdentityIff h0).1 h.2
  have h3 : ¬(1 ≤ β.2.valuationIdentity (V.red β.1 a)) := fun hh => h' ⟨h.1, Or.inr hh⟩
  omega

theorem redInr (hC : CardInjectiveSupportMonomialPrimes) (hV : ValuationAlgebraMapInjRedData b V) {a : F} (h : V.v β.1 a = 1) (h' : ¬V.CoeffEvalCondition a β) : V.AevalNormCondition β a⁻¹ := by
  have h0 : V.red β.1 a ≠ 0 := (hV.redIff h.le).1 h
  refine ⟨by simp [h], Or.inr ?_⟩
  rw [hV.redIdentity_2 h, β.2.orderIdentity hC.unfoldVAdd h0]
  have : ¬(0 ≤ β.2.valuationIdentity (V.red β.1 a)) := fun hh => h' (Or.inr hh)
  omega

theorem logBound_187 (hC : CardInjectiveSupportMonomialPrimes) (hb : ValuationCharCharZeroOffDiagData L b) (hV : ValuationAlgebraMapInjRedData b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.CoeffEvalCondition a β) :
    V.AevalNormCondition β (a - coeffEqSupport Ω (V.ev β a)) := by
  have h1 : V.v β.1 (coeffEqSupport Ω (V.ev β a) : F) ≤ 1 := by rw [hV.ext]; exact hb.logBound_5 _
  refine ⟨hV.subLeOne h.1 h1, ?_⟩
  rw [hV.redIdentity h.1 h1, hV.polynomialIdentityEqAlgebraMap]
  exact β.2.algebraMapInProof_11 hC h.2

theorem algebraMapIff_58 (hC : CardInjectiveSupportMonomialPrimes) (hb : ValuationCharCharZeroOffDiagData L b) (hV : ValuationAlgebraMapInjRedData b V) {a : F} (h : V.v β.1 a ≤ 1 ∧ V.CoeffEvalCondition a β)
    (c : Ω) : V.AevalNormCondition β (a - algebraMap Ω F c) ↔ b (c - algebraMap L Ω (V.ev β a)) < 1 := by
  rw [← algebraMapIff_9 (β := β) hC hb hV, map_sub]
  have h1 := logBound_187 hC hb hV h
  exact ⟨fun h2 => by simpa using redIdentityUnfoldVAdd hC hV h1 h2, fun h2 => by simpa using redIdentityUnfoldVAdd hC hV h1 h2⟩

end Arithmetic.FunctionFieldCurves.NodalReduction
