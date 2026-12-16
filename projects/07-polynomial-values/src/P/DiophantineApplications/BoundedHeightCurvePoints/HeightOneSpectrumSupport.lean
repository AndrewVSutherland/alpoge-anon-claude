module
public import P.DiophantineApplications.BoundedHeightCurvePoints.UniformCondition
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace Arithmetic.IsDedekindDomainHeightOneSpectrumTheory

open NumberField IsDedekindDomain

variable {F : Type} [Field F] [NumberField F]

private lemma vMemHeightOneSpectrum {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0)
    (h : vAdd v x ≠ 0) :
    v ∈ HeightOneSpectrum.Support (𝓞 F) x ∪ HeightOneSpectrum.Support (𝓞 F) x⁻¹ := by
  have h1 : v.valuation F x ≠ 1 := by
    intro h1
    exact h (by simp [vAdd, h1])
  have h0 : v.valuation F x ≠ 0 := by simpa using hx
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

theorem heightOneSpectrumSupport : NumberFieldHeightOneSpectrum_16 := by
  intro F _ _ x hx
  exact ((HeightOneSpectrum.Support.finite (𝓞 F) x).union
    (HeightOneSpectrum.Support.finite (𝓞 F) x⁻¹)).subset
    fun _ hvImpl => vMemHeightOneSpectrum hx hvImpl

end Arithmetic.IsDedekindDomainHeightOneSpectrumTheory
