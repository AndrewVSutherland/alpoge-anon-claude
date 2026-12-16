module

public import Mathlib

@[expose] public section

namespace Corollaries

open scoped LinearAlgebra.Projectivization

variable (p : ℕ) [Fact p.Prime]

noncomputable def zModEquiv :
    GL (Fin 2) (ZMod p) →* Equiv.Perm (ℙ (GaloisField p 2) (Fin 2 → GaloisField p 2)) :=
  (MulAction.toPermHom _ _).comp ((Matrix.GeneralLinearGroup.toLin).toMonoidHom.comp
    (Matrix.GeneralLinearGroup.map (algebraMap (ZMod p) (GaloisField p 2))))

end Corollaries
