module
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring
import P.BombieriLangHeights.DivisorialModels.TprodPiTensorProduct
import P.BombieriLangHeights.ExplicitHeights.AlgOfSize

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm

namespace PairFilterLogUpdateCommData

theorem existsArithmeticEffectiveForm {K : Type} [Field K] [CharZero K] {n : ℕ} (t : Fin n → K)
    (ht : IsTranscendenceBasis ℚ t) (y : K) : ∃ g, AlgOfSize g t y := by
  have hQ : ¬ AlgebraicIndependent ℚ fun o : Option (Fin n) => o.elim y t := by
    rw [AlgebraicIndependent.option_iff]
    rintro ⟨-, htrImpl⟩
    exact htrImpl (ht.isAlgebraic.isAlgebraic _)
  have hZImpl : ¬ AlgebraicIndependent ℤ fun o : Option (Fin n) => o.elim y t := by
    intro h
    have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
    exact hQ (h.extendScalars ℚ)
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero] at hZImpl
  push Not at hZImpl
  obtain ⟨H, hH, hH0⟩ := hZImpl
  obtain ⟨g, hg⟩ := ExplicitHeights.PairLiftCondition.boundedDegreeEqAeval H
  exact ⟨g, H, hH0, hg, hH⟩

end PairFilterLogUpdateCommData

theorem schemeSetting_4 : PairFilterLogUpdateCommData := fun K _ _ _ z =>
  ⟨fun _ ⟨hz, _, _, _, w, hw, hgen⟩ => V.SchemeSetting.MapAevalToRatAlgHomTheory.isTranscendenceBasisInProof_3 z w hz hw hgen,
    fun hz x => PairFilterLogUpdateCommData.existsArithmeticEffectiveForm z hz x⟩

end Arithmetic.DivisorialModels
