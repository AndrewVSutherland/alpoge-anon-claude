import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AlgebraicNumbers3

namespace AlgebraicNumberSetting

open Height

def up {M : snocLast} (p : Fin 6 → M × M) : Fin 6 → AlgebraicNumbers × AlgebraicNumbers := fun i => ((p i).1, (p i).2)

end AlgebraicNumberSetting
