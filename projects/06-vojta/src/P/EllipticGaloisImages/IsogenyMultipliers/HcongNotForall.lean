module
public import P.EllipticGaloisImages.IsogenyMultipliers.PrimeMultipliersDistinct
public import P.EllipticGaloisImages.IsogenyMultipliers.MultipliersIdentityMDistinct
public import P.EllipticGaloisImages.LatticeIsogenies.HcompRingHom

@[expose] public section

namespace Corollaries

open Module

theorem hcongNotForall (hFPImpl : MatrixIsSquareCondition) (hJImpl : PeriodPairCondition) :
    CorollariesCondition_320 := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ hValueNeZero_20 hp expInProof_151 hcong zetaInProof_5 hbig
  simp only [PeriodPairLatticeCondition_3, not_forall] at zetaInProof_5
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := zetaInProof_5
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have hPBound : 5 ≤ p := by omega
  by_cases hcmImpl : PeriodPairLatticeCondition_4 W₁ σ
  · exact primeMultipliersDistinct hU hF W₁ W₂ hΔ₁ hValueNeZero_20 hp hPBound hcong σ hL₁ hL₂ hα hα0 hcmImpl
      (hbig (hcompRingHom hU hF W₁ hΔ₁ σ hcmImpl))
  · exact multipliersIdentityMDistinct hU hF hS hFPImpl hJImpl W₁ W₂ hΔ₁ hValueNeZero_20 hp expInProof_151 hcong σ hL₁ hL₂ hα hα0 hcmImpl

end Corollaries
