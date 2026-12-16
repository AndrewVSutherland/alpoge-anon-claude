import P.NumberFieldHouses.BinaryFormHouses.ArithmeticCondition2
import P.NumberFieldHouses.IdealNormBounds.PolyCanonicalEmbedding
import P.NumberFieldHouses.IdealNormBounds.FinrankBoundFinrankNonneg
import P.NumberFieldHouses.IdealNormBounds.FinrankFinrankPos2
import P.NumberFieldHouses.IdealNormBounds.Ideal
import P.NumberFieldHouses.IdealNormBounds.Split
import P.NumberFieldHouses.IdealNormBounds.NormIdentity

noncomputable section
namespace Arithmetic.BinaryForms
open MvPolynomial NumberField Module Arithmetic.modularFormCard Arithmetic.F

theorem hcoefPowBound (hunitInProof_9 : NumberFieldMvPolynomialCondition_82) (arithmeticAllDegreesForm : NumberFieldMvPolynomialCondition_46) (hB : NumberFieldMvPolynomialCondition_36) (hN : NumberFieldMvPolynomialCondition_128)
    (hL : NumberFieldMvPolynomialCondition_119) (hA : NumberFieldMvPolynomialCondition_129) : NumberFieldLmulCharpolyCondition arithmeticInProof_8 := by
  intro F _ _ d q r K' hd hq hr G hG hsq B hB0 hcoefImpl a b hb hab hbig
  subst hd
  obtain ⟨R, hR⟩ := hunitInProof_9 F q r G B a b hq hr hG hsq hB0 hcoefImpl hb hab
  obtain ⟨h1, h2, h3, h4, h5, h6Impl, h7, h8Impl, h9Impl, h10Impl⟩ := hB F q r G B a b R hq hr hB0 hR hbig
  obtain ⟨n1, n2Impl, toNNRealSubmodule, powBoundInProof_3⟩ := hN F q r G B a b R hq hr hB0 hR hbig
  refine ⟨AbcStatement.ht ((a : F) / b), R.natDegreeIdentity G, R.integerInProof_8, R.corollariesInProof_36, R.integerInProof_9, R.rangeCoeffRange G,
    normFinrank (R.valueImpl G) / finrank ℚ F, R.encodeBound G K', le_rfl, ?_⟩
  have hle : (0 : ℝ) ≤ arithmeticInProof_8 (finrank ℚ F) q r * (logDiscr F + B) := by
    have : (1 : ℝ) ≤ logDiscr F := oneBound_5 F
    positivity
  exact {
    rel := arithmeticAllDegreesForm F q r K' G B a b R hR
    evalDistinct_2 := hR.evalDistinct_2
    coeff := h1
    metricStrictBound := ⟨R.rangeInProof_26, R.polynomialInProof_61, R.polynomialInProof_57, rfl, hR.metricStrictBound⟩
    ne := ⟨hR.hRangeDistinct.1, hR.hRangeDistinct.2.1, hR.hRangeDistinct.2.2.1, h7, h6Impl⟩
    const := ⟨h2, h3, h4, h5⟩
    small := ⟨hle, hbig⟩
    point := ⟨h8Impl, h9Impl⟩
    norm_a := h10Impl
    mean := ⟨n1, n2Impl⟩
    beta := toNNRealSubmodule
    core := powBoundInProof_3
    lead := hL F q r K' G B a b R hq hr hB0 hR hbig
    all := hA F q r K' G B a b R hq hr hB0 hR hbig }

theorem hunitInProof (hunitInProof_4 : NumberFieldInfinitePlaceCondition_21) (hPL : NumberFieldInfinitePlaceCondition_33) (hSC : NumberFieldMvPolynomialCondition_26)
    (hSA : MvPolynomialIsHomogeneousCondition_17) (extInProof_4 : MvPolynomialSquarefreeCondition) (hAnalyticAtLeMax : NumberFieldMvPolynomialCondition_27) (hquotInProof : NumberFieldMvPolynomialCondition_108) (hTS : NumberFieldMvPolynomialCondition_19)
    (normA : NumberFieldMvPolynomialCondition_28) (hNUImpl : NumberFieldLogCondition_27) (hunitInProof_6 : NumberFieldMvPolynomialCondition_23) (hFV : NumberFieldMvPolynomialCondition_17)
    (hEvalGtElim : ProCondition_5) (hRE : ArithmeticConditionCondition_58) (arithmeticAllDegreesForm : NumberFieldMvPolynomialCondition_46) (hB : NumberFieldMvPolynomialCondition_36) (hN : ArithmeticCondition_200)
    (hL : ArithmeticCondition_302) (hA : ArithmeticCondition_293) : NumberFieldLmulCharpolyCondition arithmeticInProof_8 :=
  hcoefPowBound
    (hRE (hEvalGtElim hunitInProof_4 hPL hSC hSA hAnalyticAtLeMax finrankBoundFinrankNonneg) hquotInProof hSA extInProof_4 hTS normA hNUImpl hunitInProof_6 (splitInProof group_ideal_powers_with_radical_bound finrankFinrankPos_7 finrankBoundFinrankNonneg) normIdentity_2)
    arithmeticAllDegreesForm hB (hN hFV finrankBoundFinrankNonneg) (hL finrankBoundFinrankNonneg) (hA hFV finrankBoundFinrankNonneg)

end Arithmetic.BinaryForms
