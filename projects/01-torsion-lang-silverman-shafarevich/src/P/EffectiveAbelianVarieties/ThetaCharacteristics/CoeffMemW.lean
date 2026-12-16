import P.EffectiveAbelianVarieties.ThetaCharacteristics.FoundationsLemmas
import P.EffectiveAbelianVarieties.ThetaCharacteristics.IsPrimitiveRootCondition
import P.EffectiveAbelianVarieties.ThetaCharacteristics.FinFunctionFinEquivPiFinset
import P.EffectiveAbelianVarieties.ThetaCharacteristics.Primrec

namespace AlgebraicNumberSetting.FinprodEqOneOfForallEqOneSqrtLeIffTheory

open Height NumberField Polynomial Module IntermediateField PadicAlgClNormedFieldTheory

theorem computableGtPow {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := primrecInProof.to_comp.comp hf hg

theorem coeffIdentity {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem coeffMemW {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end AlgebraicNumberSetting.FinprodEqOneOfForallEqOneSqrtLeIffTheory
