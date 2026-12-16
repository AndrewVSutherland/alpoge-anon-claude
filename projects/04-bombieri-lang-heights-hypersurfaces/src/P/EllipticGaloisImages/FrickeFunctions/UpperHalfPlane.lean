module
public import P.EllipticGaloisImages.TorsionQExpansions.Surjective
public import P.EllipticGaloisImages.QExpansionPrinciple.UpperHalfPlaneIdentity
public import P.EllipticGaloisImages.FrickeFunctions.CardIdentity3
public import P.EllipticGaloisImages.FrickeFunctions.CardIdentity
public import P.EllipticGaloisImages.FrickeFunctions.CardIdentity4
public import P.EllipticGaloisImages.FrickeFunctions.CardIdentity2

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

theorem upperHalfPlane_4 : CardCondition_13 := by
  intro τ
  split_ifs with h₀ h₁
  · obtain ⟨g, hg⟩ := (surjectiveInProof.2 UpperHalfPlane.ρ τ).1 (upperHalfPlaneEqZero.trans h₀.symm)
    subst hg
    rw [cardIdentity_93, cardIdentity_138]
  · obtain ⟨g, hg⟩ := (surjectiveInProof.2 UpperHalfPlane.I τ).1 (upperHalfPlaneIdentity.trans h₁.symm)
    subst hg
    rw [cardIdentity_93, cardIdentity_75]
  · exact cardIdentity_120 h₀ h₁

end Corollaries
