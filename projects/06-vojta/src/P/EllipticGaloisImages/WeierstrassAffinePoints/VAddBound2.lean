module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.AddLeVAdd
public import P.EllipticGaloisImages.WeierstrassAffinePoints.VAddBound

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

theorem vAddBound_8 (hD : NumberFieldPrimeHeightOneSpectrum p v P u W e ρ) :
    (p : ℤ) ≤ 24 * vAdd v (p : F) + 1 := by
  classical
  by_cases h : ∃ σ ∈ subgroupInProof_37 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  · have h₁ := addLeVAdd hD h
    have h₂ := hD.vAddPos_2
    omega
  · refine vAddBound_9 hD fun σ hσ hu a => ?_
    obtain ⟨c, hc0, hc⟩ := hD.scalar σ hσ hu
    rw [hc a]
    by_cases h1 : c = 1
    · rw [h1, one_smul]
    by_cases hm1 : c = -1
    · rw [hm1, neg_one_smul, map_neg, Affine.Point.xRep_neg]
    exact absurd ⟨σ, hσ, hu, c, hc0, h1, hm1, hc⟩ h

end Corollaries
