import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

namespace Arithmetic.BombieriLang.ToRatAlgHomProdDivDistribTheory

theorem isTranscendenceBasisGtToRatAlgHom {L K ι : Type} [Field L] [CharZero L] [Field K] [CharZero K] (φ : L →+* K)
    (x : ι → L) (hx : IsTranscendenceBasis ℚ x) :
    IsTranscendenceBasis ℚ (fun i => (⟨φ (x i), ⟨x i, rfl⟩⟩ : φ.toRatAlgHom.fieldRange)) :=
  (AlgEquiv.ofInjectiveField φ.toRatAlgHom).isTranscendenceBasis hx

end Arithmetic.BombieriLang.ToRatAlgHomProdDivDistribTheory
