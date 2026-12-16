module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.NumberFieldSide
open Arithmetic.WittVectorMethod.Core

theorem matrixGtDet_4 {L : Type} [Field L] {s : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : Fin s → ι → Fin s → L) :
    (Matrix.of fun a => ∑ k, u a k).det = ∑ κ : Fin s → ι, (Matrix.of fun a => u a (κ a)).det :=
  (Matrix.detRowAlternating : (Fin s → L) [⋀^Fin s]→ₗ[L] L).toMultilinearMap.map_sum fun a k => u a k

theorem existsNeZeroOfSumNeZeroExistsMax : NumberFieldMatrixCondition_40 := by
  intro L _ _ w s ι _ u hdetImpl
  classical
  have hsum := matrixGtDet_4 u
  obtain ⟨padicAlgCl_21, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [← hsum]; exact hdetImpl)
  obtain ⟨κ, -, hκ⟩ := Finset.exists_max_image Finset.univ
    (fun κ : Fin s → ι => w.valuation L (Matrix.of fun a => u a (κ a)).det) ⟨padicAlgCl_21, Finset.mem_univ _⟩
  have hle : w.valuation L (Matrix.of fun a => ∑ k, u a k).det ≤
      w.valuation L (Matrix.of fun a => u a (κ a)).det := by
    rw [hsum]
    exact (w.valuation L).map_sum_le fun κ' _ => hκ κ' (Finset.mem_univ _)
  refine ⟨κ, fun h0 => hdetImpl ?_, hle⟩
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).1 (le_antisymm hle zero_le)

end Arithmetic.WittVectorMethod.NumberFieldSide
