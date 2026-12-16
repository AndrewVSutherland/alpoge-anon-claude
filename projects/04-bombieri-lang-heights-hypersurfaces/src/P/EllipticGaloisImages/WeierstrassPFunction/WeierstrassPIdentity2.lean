module
public import P.EllipticGaloisImages.WeierstrassPFunction.DerivWeierstrassP
import P.EllipticGaloisImages.TorsionQExpansions.WeierstrassPEqPow

@[expose] public section

namespace Corollaries.LargeModPImage

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma mulDivMulLeftPowNeZeroEq_2 {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem weierstrassPIdentity_6 (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    weierstrassPInProof_3 k L' z = weierstrassPInProof_3 k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := weierstrassPEqPow L L' c hc h
  fin_cases k <;> simp only [weierstrassPInProof_3] <;> rw [hg₂, hg₃, hP] <;>
    exact mulDivMulLeftPowNeZeroEq_2 hc (by ring) (by ring)

end Corollaries.LargeModPImage
