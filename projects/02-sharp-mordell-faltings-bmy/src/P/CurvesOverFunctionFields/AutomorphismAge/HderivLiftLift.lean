import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

theorem hderivLiftLift : DerivativeConditionMatrixFderiv_2 := by
  intro hA hPa hLP hderivLift hC L Ω F _ _ _ _ _ _ t hb hg C r d₀ d a₀ a hs b w hw hwu q hq
  obtain ⟨lift, θ, hθ, -⟩ := hPa Ω F C.X
  obtain ⟨d0, -, rangeExp⟩ := hC L Ω t hb C.N b d₀ hs.filterInProof_3.1 hs.filterInProof_3.2 w hw hwu
  have hu := ((hA.mean L Ω t hb).valuationIdentity_2 C.N b).1
  have finsuppStrictBound : w ≠ 0 := by
    rintro rfl
    rw [map_zero, valueEqZero_57] at hwu
    exact hu.ne hwu
  have w1Impl : b.1 w < 1 := (iffUnfoldNegPos ((Valuation.ne_zero_iff _).2 finsuppStrictBound)).1 (hwu ▸ hu)
  have key : ∀ δ : Derivation ℤ Ω Ω, ((∀ c, b.1 (δ c) ≤ b.1 c) ∨ (C.ValuationCondition b ∧ (∀ c, δ (algebraMap L Ω c) = 0) ∧
      ∀ c ∈ C.N.1, b.1 c ≤ 1 → b.1 (δ c) ≤ 1)) → b.1 (θ δ ⟨q, hq⟩) ≤ C.ν 2 b q := fun δ h => by
    obtain ⟨α, ⟨hα, -⟩, -⟩ := lift δ 0
    rw [← hθ δ α hα]
    exact hLP L Ω F t hb hg C b δ α hα h q hq
  have e0 : flipCondition C.X a₀ q = θ d₀ ⟨q, hq⟩ := hθ d₀ a₀ hs.lift.1 ⟨q, hq⟩
  rw [e0]
  refine ⟨?_, fun i => ?_⟩
  · split_ifs with hG
    · simpa using key ((1 / d₀ w) • d₀) (.inr ⟨hG, fun c => by simp [hs.filterInProof_3.2], fun c hc h => by
        rw [Derivation.smul_apply, smul_eq_mul, one_div, inv_mul_eq_div, map_div₀]
        exact div_le_one_of_le₀ (rangeExp c hc h) zero_le⟩)
    · simpa using key ((w / d₀ w) • d₀) (.inl (hderivLift L Ω t hb b _ w (fun c => ⟨0, by simp [hs.filterInProof_3.2]⟩) finsuppStrictBound w1Impl
        (by rw [Derivation.smul_apply, smul_eq_mul, div_mul_cancel₀ _ d0])).1)
  · rw [show flipCondition C.X (a i) q = θ (d i) ⟨q, hq⟩ from hθ _ _ (hs.lift.2 i) ⟨q, hq⟩]
    simpa using key (d i - (d i w / d₀ w) • d₀) (.inl (hderivLift L Ω t hb b _ w (fun c => by
      simpa [hs.filterInProof_3.2] using (hs.existsFrameFlat i).2 c) finsuppStrictBound w1Impl (by simp [d0])).1)

end Arithmetic.FunctionFieldCurves.AutomorphismAge
