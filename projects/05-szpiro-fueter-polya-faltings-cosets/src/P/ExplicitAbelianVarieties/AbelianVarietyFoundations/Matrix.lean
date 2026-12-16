import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.SpecPrimeSpectrum
import P.ExplicitAbelianVarieties.AbelianVarietyFoundations.PrimrecGtPow

namespace ExplicitAbelianVarieties

open Matrix

def finProdFinEquivEquiv (h : ℕ) : Fin (h * 4) ≃ Σ _ : Fin 4, Fin h :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans (Equiv.sigmaEquivProd _ _).symm)

def matrixInProof_220 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) : Matrix (Fin (h * 4)) (Fin (h * 4)) ℂ :=
  (blockDiagonal' fun _ : Fin 4 => Ω).submatrix (finProdFinEquivEquiv h) (finProdFinEquivEquiv h)

end ExplicitAbelianVarieties
