import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.FinrankBound
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.ComputablePredComputable
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.EtaleCoordinates

namespace AlgebraicNumberSetting

open NumberField
section
variable {F : snocLast} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem transLt_2 {m m' : ℕ} {g : RingAut AlgebraicNumbers} (h : PrimeAlgebraicNumbersCondition_5 m' g) (hm : m ≤ m') :
    PrimeAlgebraicNumbersCondition_5 m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end AlgebraicNumberSetting
