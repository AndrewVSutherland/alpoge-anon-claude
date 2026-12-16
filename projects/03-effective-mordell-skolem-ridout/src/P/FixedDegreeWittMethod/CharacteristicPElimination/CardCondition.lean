module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.NcardConditionCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.CharPAuxiliary

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

theorem arithmeticSubmoduleMatrix_33 (hN : ENNRealENNRealCondition_4 p) (hU : ENNRealENNRealCondition_3 p) (hL : ENNRealENNRealCondition_2 p) : ENNRealENNRealCondition p := by
  intro s l hl
  obtain ⟨x, hx0, hx1, hxp, hNeInProof, htop⟩ := hN s l hl
  exact ⟨x, hx0, hx1, hxp, hNeInProof, htop, fun i y => ⟨hU s l x hl hx0 hx1 hxp i y, hL s l x hl hx0 hx1 hxp i y⟩⟩

theorem cardCondition_33 (hB : CharPMonotoneCondition p) (hT : MvPolynomialMonotoneCondition) (hTop : ArithmeticSubmoduleMatrixCondition_17 p)
    (hC : MonotoneCondition_3 p K) (hH : MonotoneConditionCondition_5 p K) (hE : MonotoneConditionCondition_12 p K) (hLog : SupportCoeffCondition p K)
    (hZImpl : SubmoduleCoeffCondition p K) (hN : ENNRealENNRealCondition_4 p) (hU : ENNRealENNRealCondition_3 p) (hL : ENNRealENNRealCondition_2 p)
    (hCt : NcardConditionCondition_4 p) (hK : SubmoduleFinrankCondition_5 K) (hX : RootWittVectorCondition p K) (hA : NcardConditionCardConditionCondition p K) :
    CardCondition_3 p K :=
  hA (hH hB hT (hTop hT) hC) (hE hC) hLog hZImpl (hCt (arithmeticSubmoduleMatrix_33 p hN hU hL)) hK hX

end Arithmetic.WittVectorMethod.CharPAuxiliary
