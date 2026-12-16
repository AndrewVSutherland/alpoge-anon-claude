import P.ArithmeticHyperbolicity.GeneralTypeModels.PrimeSpectrumOneLeMul
import P.ArithmeticHyperbolicity.GeneralTypeModels.BirationalData

noncomputable section

namespace Arithmetic.GeneralTypeModels

open Arithmetic.V.SchemeSetting

theorem centreBaseField : ArithmeticCondition_532 := by
  intro centre detNePow baseFieldInProof_3 implicitInProof arithmeticCondition_57 baseField
    L K _ _ _ _ X Δ n p m τ f hΔ
  constructor
  · rintro ⟨hp, hr, ht⟩
    refine ⟨hp, hr, fun i O hO => ?_⟩
    obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
    obtain ⟨z, ι, sumBound, hTendstoEqBy⟩ := ht i b q hq
    exact implicitInProof L K X Δ n p m b q z ι _ O hΔ.2.2.1 sumBound hTendstoEqBy hsub
  · intro hF
    obtain ⟨E, τ₀, f₀, hE, -, isSymmInProof_32, hτ, hf⟩ := baseField L K X Δ p m τ f hF
    obtain rfl : (fun a => (τ₀ a : K)) = τ := funext hτ
    obtain rfl : (fun i => (f₀ i : K)) = f := funext hf
    obtain ⟨Y, -, hY⟩ := detNePow L K X E hΔ.2.1 hE
    refine ⟨hF.1, hF.2.1, fun i b q hq => ?_⟩
    obtain ⟨z, ι, sumBound⟩ := hΔ.2.2.2 b q hq
    exact ⟨z, ι, sumBound, baseFieldInProof_3 L K X Δ n p m E Y τ₀ (f₀ i) b q z ι hΔ hY isSymmInProof_32
      (arithmeticCondition_57 L K X Δ p m E Y τ₀ f₀ ⟨τ₀, isSymmInProof_32⟩ hF i) hq sumBound⟩

end Arithmetic.GeneralTypeModels
