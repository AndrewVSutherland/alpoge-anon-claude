module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.Subgroup

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure NumberFieldPrimeHeightOneSpectrum {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  mBound : 5 ≤ p
  good : ValuationWithZeroMultiplicativeData (P.valuation L) W
  injective : Function.Injective e
  corollariesEqAssociates : ∀ r : F, vAdd P (algebraMap F L r) = Nat.card (subgroupInProof_37 F P) * vAdd v r
  ratio : ∀ c, algebraMap F L (ρ c) = icoTwoCubic W p (e (zMod_53 p c))
  hVAddIdentity : ∑ c, vAdd v (ρ c) = -12 * vAdd v (p : F)
  vAddLeD_2 : ∀ c, vAdd v (ρ c) ≤ 0
  vAddPos_2 : 0 < vAdd v (p : F)
  scalar : ∀ σ ∈ subgroupInProof_37 F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (subgroupInProof_37 F P) ≤
    12 * Nat.card ↥(subgroupInProof_37 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end Corollaries
