import P.ArithmeticMiyaokaYau.SearchProcedure.IsAdmissible

noncomputable section

namespace Arithmetic.EffectiveFormImpl

open V.SchemeSetting SearchHeights ArithmeticCondition_71

theorem hcardCard_2 : ArithmeticCondition_71 := by
  intro T hK artinLSeries_19 enumInProof α _ R hR
  obtain ⟨E, hE, hAlgebraMapMembership⟩ := hR
  obtain ⟨f, hf, hfG⟩ := T.enum.rEPred (rEPredGtValuationCondition T hE) (existsValuationCondition_3 T hK artinLSeries_19 enumInProof E)
  refine arithmeticEffectiveForm_15 (T.parInProof_3.any (R := fun (b : α × PostCarrier) x => subalgebraInProof b.2 x)
    (T.parInProof_3.comp (searchProcedureGtSubalgebra T).1 Computable.snd Computable.snd) (Computable.snd.comp hf))
    fun a x => ?_
  obtain ⟨hI, hO, hC⟩ := hfG a
  constructor
  · intro hx
    by_contra hno
    apply hC x
    refine ⟨fun p hp hPowEqBy_127 => ?_, fun o ho getDInProof_5 => hno ⟨o, ho, getDInProof_5⟩⟩
    obtain ⟨θ, hθ⟩ := rangeEqZero_17 _ hPowEqBy_127.2 (fun i => (p.2.1.getD i []).val x) p.2.2.2.2
    apply hI p hp (logGtRec θ x)
    refine ⟨hPowEqBy_127, hθ, ?_⟩
    by_contra hallImpl
    push Not at hallImpl
    exact hx ((hAlgebraMapMembership a x).2 ⟨fun j => (p.2.2.1.getD j []).val (logGtRec θ x) / p.2.2.2.1.val x, hallImpl⟩)
  · rintro ⟨o, ho, getDInProof_5⟩ hx
    exact hO o ho x ⟨getDInProof_5, (hAlgebraMapMembership a x).1 hx⟩

end Arithmetic.EffectiveFormImpl
