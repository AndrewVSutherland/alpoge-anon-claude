import P.ArithmeticHyperbolicity.SpecializationHeights.ArithmeticCondition
import P.ArithmeticHyperbolicity.SpecializationHeights.Tower
import P.ArithmeticHyperbolicity.SpecializationHeights.MvPolynomialIdentity

noncomputable section

open Polynomial Arithmetic.V

namespace Arithmetic.BombieriLang.OfPowerSeriesInjectivePowerSeriesTheory

def preimageImpl {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : PointImpl K E) : PointImpl F E where
  A := z.A.comap ι
  φ := z.φ.comp (ι.restrict (z.A.comap ι) z.A fun _ h => h)

theorem preimageIdentity_7 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : PointImpl K E) (x : F) :
    (preimageImpl ι z).val x = z.val (ι x) := by
  by_cases h : ι x ∈ z.A
  · rw [pointEq z h, pointEq (preimageImpl ι z) (show x ∈ z.A.comap ι from h)]
    rfl
  · have h' : x ∉ (preimageImpl ι z).A := h
    simp only [PointImpl.val, h, h', dite_false]

theorem preimageInProof_2 {F K E : Type} [Field F] [Field K] [Field E] (ι : F →+* K) (z : PointImpl K E)
    (hz : ArithmeticCondition_4 z) : ArithmeticCondition_4 (preimageImpl ι z) := by
  intro a
  rcases hz (ι a) with h | ⟨h, h'⟩
  · exact Or.inl h
  · refine Or.inr ⟨show ι a⁻¹ ∈ z.A by rwa [map_inv₀], ?_⟩
    rw [preimageIdentity_7, map_inv₀, h']

end Arithmetic.BombieriLang.OfPowerSeriesInjectivePowerSeriesTheory

namespace Arithmetic.BombieriLang

theorem towerInProof_10 : CharZeroPolynomialCondition := by
  intro F E _ _ _ _ r t θ P t₀ realInProof_3 ht hgen hP hirr hθ oneLeExpExp hAevalGtElim_2
  obtain ⟨K, _, _, z, ψ, hz, injectiveInProof_268, hψ, normIdentity_9⟩ := OfPowerSeriesInjectivePowerSeriesTheory.towerImpl E r t₀
  obtain ⟨ρ, hMem_27, hρ, valuationInProof_90⟩ := normIdentity_9 P realInProof_3 hP oneLeExpExp hAevalGtElim_2
  obtain ⟨ι, hMapNeZeroDistinct_5, hAlgebraMapNeMapNeZero_3⟩ := OfPowerSeriesInjectivePowerSeriesTheory.mvPolynomialIdentity_207 r t θ P ψ injectiveInProof_268 ρ ht hgen hP hirr hθ
    (by rwa [IsRoot, eval_map] at hρ)
  refine ⟨OfPowerSeriesInjectivePowerSeriesTheory.preimageImpl ι z, OfPowerSeriesInjectivePowerSeriesTheory.preimageInProof_2 ι z hz,
    show ι θ ∈ z.A from hMapNeZeroDistinct_5 ▸ hMem_27, ?_, fun i => ⟨show ι (t i) ∈ z.A from (hAlgebraMapNeMapNeZero_3 i).symm ▸ (hψ _).1, ?_⟩⟩
  · rw [OfPowerSeriesInjectivePowerSeriesTheory.preimageIdentity_7, hMapNeZeroDistinct_5, valuationInProof_90]
  · rw [OfPowerSeriesInjectivePowerSeriesTheory.preimageIdentity_7, hAlgebraMapNeMapNeZero_3, (hψ _).2, MvPolynomial.eval_X]

end Arithmetic.BombieriLang
