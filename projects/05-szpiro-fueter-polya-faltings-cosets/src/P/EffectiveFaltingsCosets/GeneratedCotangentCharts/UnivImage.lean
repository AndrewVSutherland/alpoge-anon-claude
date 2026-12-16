module
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.FgTopIffEssFiniteType

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

namespace IsAlgClosedCharZeroCondition_2
variable {k : Type} [Field k] [NumberField k] {r : ℕ} (Z : IsAlgClosedCharZeroCondition_2 k r)

def updateRowInProof_2 (t : Z.K) (e : ℕ) (b : Fin (r + 1)) : Fin Z.n → Z.K :=
  (t / Z.ξ b ^ e)⁻¹ • Z.evalLeUniv (t / Z.ξ b ^ e)

def matrixUpdateRow {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (v : Fin Z.n → Z.K) (J : Fin Z.n → Fin g)
    (i₀ : Fin Z.n) : Z.K :=
  (Matrix.updateRow (Matrix.of fun i => w (J i)) i₀ v).det

open Classical in
def univImage_3 {g : ℕ} (w : Fin g → Fin Z.n → Z.K) (t : Z.K) (e : ℕ) (b : Fin (r + 1)) :
    Finset Z.K :=
  Finset.univ.image (fun I => Z.adjugateEqPerm w I) ∪
    Finset.univ.image
      (fun p : (Fin Z.n → Fin g) × Fin Z.n => Z.matrixUpdateRow w (Z.updateRowInProof_2 t e b) p.1 p.2)

end IsAlgClosedCharZeroCondition_2

end Corollaries.GeneratedCotangent
