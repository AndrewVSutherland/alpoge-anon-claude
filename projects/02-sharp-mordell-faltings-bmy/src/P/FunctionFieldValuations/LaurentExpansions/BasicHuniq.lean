import P.FunctionFieldValuations.LaurentExpansions.Points
import P.FunctionFieldValuations.ProperModelCharts.RedIdentity

noncomputable section
namespace Arithmetic.FunctionFieldValuations.LaurentExpansions
open AlgebraicFunctionFields.V IsLocalRing

namespace LocalityAwayTheory
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem genLeDetLog_2 {U : ValuationSubring L} (hf : f ∈ U) : gen W.toSubring {f} ≤ detLog W f U := fun x hx =>
  Subring.subset_closure ⟨f, .inl rfl, hf, 1, one_mem _, map_one _, by
    rw [one_mul]
    exact subringIffIsIntegral.2 (isIntegral_algebraMap (R := gen W.toSubring {f}) (x := ⟨x, hx⟩))⟩

theorem comapSubmoduleIdentity_107 [IsAlgClosed K] [submoduleInProof_4 K L] (P : valuationSubringInProof K L) (a : K) (h : P.1 (f - algebraMap K L a) ≤ 1) :
    comapSubmodule_5 P f = comapSubmodule_5 P (f - algebraMap K L a) := by
  have e : P.ev f = a + P.ev (f - algebraMap K L a) := P.optionEquivLeftEqAeval (by
    rw [map_add, ← sub_sub]
    exact P.specMapIdentity h)
  rw [comapSubmodule_5, e, map_add, ← sub_sub]

end LocalityAwayTheory

theorem basicHuniq (h : ValuationSubringData_5) : LaurentExpansions.ValuationIdentityComapSubmodule := by
  intro K L _ _ _ _ _ _ W hW f m Q ν powDvdIdeal i
  obtain ⟨i1Impl, i2Impl, hV, hb, hs⟩ := h.basic K L W hW
  obtain ⟨-, huniq, -, -⟩ := h.exact K L W hW f m Q ν
  have on := ν.hMem_4 i
  have lw := h.contractInProof K L W hW f ν.tr
  have lb := lw _ (hb (ν.logLeLogHeight i)).1
  have hQ : AnalyticAtBallCondition ν i (Q i) := (ν.centre i).symm
  have only : ∀ b : AnalyticOnNhdSubfieldCondition L W, b.1 ∈ isReducedCompleteOrthogonal W f → b.detLog f = subringInProof_112 ν i → b = ν.logLeLogHeight i := fun b hcovInProof e =>
    by_contra fun ne => ν.off i (huniq _ b on hcovInProof e.symm (Ne.symm ne)).1
  have submoduleInProof_8 : ∀ z ∈ subringInProof_112 ν i, z ∈ (ν.logLeLogHeight i).1.V ∧ (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) ≤ 1 := fun z hz =>
    ((hb _).2 z).2.1.1 (lb.2.2.1 hz)
  have endInProof_4 : ∀ P, AnalyticAtBallCondition ν i P → ∀ z ∈ subringInProof_112 ν i, P.1 z ≤ 1 ∧ P.ev z ∈ W := fun P e z hz =>
    ((hs P).2 z).2.1.1 ((lw _ (hs P).1).2.2.1 (e.ge hz))
  have small : ∀ P, AnalyticAtBallCondition ν i P → ∀ z ∈ subringInProof_112 ν i,
      (W.valuation (P.ev z) < 1 ↔ (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity z) < 1) := fun P e z hz =>
    ⟨fun s => (((hb _).2 z).2.2.1 ((((lw _ (hs P).1).2.2.2.2.2.2.2.1 _ (hb _).1).1 e z (e.ge hz)).2
      (((hs P).2 z).2.2.2 ⟨(endInProof_4 P e z hz).1, s⟩))).2,
    fun s => (((hs P).2 z).2.2.1 (((lb.2.2.2.2.2.2.2.1 _ (hs P).1).1 e.symm z hz).2
      (((hb _).2 z).2.2.2 ⟨(submoduleInProof_8 z hz).1, s⟩))).2⟩
  have existsMonicNatDegree : ∀ z, z ∈ subringInProof_112 ν i ↔ z ∈ (ν.logLeLogHeight i).1.V ∧ ∀ P : valuationSubringInProof K L, AnalyticAtBallCondition ν i P → P.1 z ≤ 1 := fun z =>
    ⟨fun hz => ⟨(submoduleInProof_8 z hz).1, fun P e => (endInProof_4 P e z hz).1⟩, fun hz =>
      h.locality K L W hW f ν.tr _ (hb (ν.logLeLogHeight i)).1 ((hb _).2 f).1 z (fun b hcovInProof e => only b hcovInProof e ▸ hz.1) hz.2⟩
  obtain ⟨a, a1, o⟩ := powDvdIdeal.1 (ν.logLeLogHeight i) (.inr ⟨i, rfl⟩)
  have artinLSeriesCutOutInWeight_3 : a ∈ W := (W.valuation_le_one_iff _).1 a1.le
  have tendstoGtAtTop : (ν.logLeLogHeight i).1.polynomialIdentity (f - algebraMap K L a) ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at o
  have lt : (ν.logLeLogHeight i).2.1 ((ν.logLeLogHeight i).1.polynomialIdentity (f - algebraMap K L a)) < 1 := (valuationSubringInProof.valuationIdentityPos _ tendstoGtAtTop).1 (by omega)
  have fVImpl : f - algebraMap K L a ∈ (ν.logLeLogHeight i).1.V := sub_mem on.1 (((ν.logLeLogHeight i).1.above a).2 artinLSeriesCutOutInWeight_3)
  have fb : f ∈ (ν.logLeLogHeight i).ring := by
    have := add_mem (((hb _).2 _).2.1.2 ⟨fVImpl, lt.le⟩) (((hb (ν.logLeLogHeight i)).1 a).2 artinLSeriesCutOutInWeight_3)
    rwa [sub_add_cancel] at this
  have isAdicCompleteSpan : ∀ c ∈ W, algebraMap K L c ∈ subringInProof_112 ν i := fun c hc => LocalityAwayTheory.genLeDetLog_2 fb (algebraMapMemGen hc)
  have mvPolynomialInProof_117 : f ∈ subringInProof_112 ν i := LocalityAwayTheory.genLeDetLog_2 fb (genMembership rfl)
  have ce : ∀ P, AnalyticAtBallCondition ν i P → ∀ z ∈ subringInProof_112 ν i, comapSubmodule_5 P z ∈ subringInProof_112 ν i := fun P e z hz =>
    sub_mem hz (isAdicCompleteSpan _ (endInProof_4 P e z hz).2)
  have hSubMemIdentity_4 := sub_mem mvPolynomialInProof_117 (isAdicCompleteSpan a artinLSeriesCutOutInWeight_3)
  have red : ∀ P, AnalyticAtBallCondition ν i P → (ν.logLeLogHeight i).1.polynomialIdentity (comapSubmodule_5 P f) = (ν.logLeLogHeight i).1.polynomialIdentity (f - algebraMap K L a) :=
    fun P e => by
      obtain ⟨q1Impl, q2Impl⟩ := endInProof_4 P e _ hSubMemIdentity_4
      rw [LocalityAwayTheory.comapSubmoduleIdentity_107 P a q1Impl, comapSubmodule_5, (ν.logLeLogHeight i).1.redIdentity fVImpl (((ν.logLeLogHeight i).1.above _).2 q2Impl),
        (ν.logLeLogHeight i).1.polynomialIdentityEqAlgebraMap ⟨_, q2Impl⟩,
        (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff _).2 ((small P e _ hSubMemIdentity_4).2 lt)), map_zero, sub_zero]
  have par := fun P (e : AnalyticAtBallCondition ν i P) => ((h.gEqInl K L W hW f m Q ν).2 _ on (ν.off i) P e).2 _ (ce P e f mvPolynomialInProof_117)
    (by rw [red P e, o]) (P.specMapIdentity (endInProof_4 P e f mvPolynomialInProof_117).1)
  have away : ∀ P, AnalyticAtBallCondition ν i P → P ≠ Q i → P.1 (comapSubmodule_5 (Q i) f) = 1 := fun P e ne =>
    (endInProof_4 P e _ (ce _ hQ f mvPolynomialInProof_117)).1.eq_of_not_lt fun s => ne ((par _ hQ).2 P e s)
  refine ⟨⟨(par _ hQ).1, ce _ hQ f mvPolynomialInProof_117, by rw [red _ hQ, o]⟩, only, existsMonicNatDegree,
    fun P e => ⟨(par P e).1, fun ne => ⟨away P e ne, ?_⟩⟩,
    fun z hz => ⟨(endInProof_4 _ hQ z hz).2, (existsMonicNatDegree _).2 ⟨?_, fun P e => ?_⟩, (submoduleInProof_8 z hz).2, small _ hQ z hz⟩⟩
  · rintro ⟨j, rfl⟩
    exact ne (congrArg Q (ν.inj (only _ (ν.hMem_4 j) ((ν.centre j).trans e))))
  · rw [← ValuationSubring.valuation_le_one_iff, map_div₀, (ν.logLeLogHeight i).1.polynomialIdentityIffValuation_2.1 ((red _ hQ).trans_ne tendstoGtAtTop),
      div_one, ValuationSubring.valuation_le_one_iff]
    exact (submoduleInProof_8 _ (ce _ hQ z hz)).1
  · rw [map_div₀]
    by_cases ne : P = Q i
    · subst ne
      have oneMemPow := (par _ hQ).1
      have u0 : comapSubmodule_5 (Q i) f ≠ 0 := fun e => by simp [e, valuationSubringInProof.valuationIdentity] at oneMemPow
      refine div_le_one_of_le₀ ?_ zero_le
      rw [(Q i).subtypeIdentity u0, oneMemPow]
      exact OfSubmoduleQuotientExpEqOneTheory.valuationLtOne_8.1 ((Q i).specMapIdentity (endInProof_4 _ hQ z hz).1)
    · rw [away P e ne, div_one]
      exact (endInProof_4 P e _ (ce _ hQ z hz)).1

end Arithmetic.FunctionFieldValuations.LaurentExpansions
