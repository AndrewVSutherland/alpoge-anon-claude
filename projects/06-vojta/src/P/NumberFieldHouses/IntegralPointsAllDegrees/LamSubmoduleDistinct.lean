import P.NumberFieldHouses.IntegralPointsAllDegrees.XNeInfinitePlace
import P.NumberFieldHouses.HouseAndTraceBounds.HuFractionalIdeal

noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem lamSubmoduleDistinct (x z : 𝓞 F) (hx : x ≠ 0)
    (hI : (Ideal.absNorm (Ideal.span {z, x}) : ℝ) ≤ (3 * finrankExp F) ^ finrank ℚ F) :
    ∃ m₀ u₁ lamSubmodule : 𝓞 F, m₀ ≠ 0 ∧ m₀ = u₁ * x + lamSubmodule * z ∧
      ∀ w : InfinitePlace F, w (m₀ : F) ≤ 9 * finrankExp F ^ 2 ∧ w (lamSubmodule : F) ≤ finrankExp F * w (x : F) := by
  classical
  have hμ : 0 < finrankExp F := lt_of_lt_of_le two_pos unfoldFinrankLe
  have hI0 : Ideal.span {z, x} ≠ ⊥ := by
    intro h0; rw [Ideal.span_eq_bot] at h0; exact hx (h0 x (by simp))
  have hENNRealBound : (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := by
    rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI0
  obtain ⟨u, hu, hb⟩ := hnormValuePos F (Ideal.span {z, x} : FractionalIdeal (𝓞 F)⁰ F) (fun _ => 3 * finrankExp F)
    hENNRealBound (fun _ => by positivity) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
      push_cast; exact hI)
  obtain ⟨m₀, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hm0 : m₀ ≠ 0 := by
    intro h0
    obtain ⟨h1, -⟩ := hb (Classical.arbitrary _)
    rw [h0] at h1
    simp at h1
    nlinarith
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hm
  obtain ⟨c, algebraMapInProof_149⟩ := huFractionalIdeal F c₁ x hx
  refine ⟨m₀, c₂ + c * z, c₁ - c * x, hm0, by rw [← hc]; ring, fun w => ⟨?_, algebraMapInProof_149 w⟩⟩
  have := (hb w).2
  have e : (3 * finrankExp F * (3 * finrankExp F)) = 9 * finrankExp F ^ 2 := by ring
  rw [e] at this
  exact this

end Arithmetic.AllDegreesForm
