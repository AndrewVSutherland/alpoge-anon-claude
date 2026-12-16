module
public import P.EllipticGaloisImages.ProductFormula.SumEqInfinitePlace
public import P.EllipticGaloisImages.ProductFormula.FinitePlaceEqHeightOneSpectrum

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module

theorem finrankEqLog {L : Type} [Field L] [NumberField L] (x : L) :
    (finrank ℚ L : ℝ) * ht x =
      ∑ σ : L →+* ℂ, log⁺ ‖σ x‖ +
        ∑ᶠ v : HeightOneSpectrum (𝓞 L),
          max 0 (-(vAdd v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have hd : (finrank ℚ L : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := L)).ne'
  rw [ht, mul_div_cancel₀ _ hd, NumberField.logHeight₁_eq, sumEqInfinitePlace,
    finitePlaceEqHeightOneSpectrum_2]
  simp only [logEqMax]

end Corollaries
