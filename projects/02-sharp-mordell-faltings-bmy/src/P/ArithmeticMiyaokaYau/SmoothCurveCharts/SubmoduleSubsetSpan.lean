import P.ArithmeticMiyaokaYau.SmoothCurveCharts.IntegralField
import P.ArithmeticMiyaokaYau.SmoothCurveCharts.MvPolynomialField
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open Module NumberField KaehlerDifferential SmoothCurve
open Scheme (CoeffEvalCondition)
open scoped ENNReal NNReal
theorem submoduleSubsetSpan_6 : FinrankConditionCutOutInWeight := by
  intro _ hM hC E K _ _ _ _ hK d t m ht d1 hd hm σ n s
  obtain ⟨h1, h2, h3⟩ := hC E K hK d t m ht d1 hd hm σ n s
  refine ⟨h1, h2, fun hs => h3 hs.1 fun j => hM E K hK d t m ht d1 hd hm σ _ fun W hW => ?_⟩
  obtain ⟨z, hz, c, hc, h⟩ := (hs.2 (s j)).2 (Submodule.subset_span ⟨j, rfl⟩) W hW
  rw [h, mul_smul, ← Scheme.mvPolynomialField.smoothCurveIdentity, ← hd z]
  exact Submodule.subset_span ⟨c, hc, fun _ => z, fun _ => hz, rfl⟩
end Arithmetic.Parshin.SchemeSetting
