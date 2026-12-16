import P.NumberFieldHouses.WeightedWittVectors.Truncate

noncomputable section
namespace Arithmetic.Flat.One
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial modularFormCard Arithmetic.AllDegreesForm
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

namespace PrimeSubfieldCondition_9

variable {p : ℕ} [Fact p.Prime] {r m : ℕ}

theorem flatEqAevalIdentity (f : FrameTopSideSideData r) :
    Flat.symbol p (m + 1) f.hNeBoundedDegree =
      aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2)) *
              (aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inl 1) -
                (pNeNatDegree f.1 : WittVector p (ExpSymSubmoduleValuationSubringData p (m + 1) (IhCases r))) * aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inl 0)) -
        aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 0)) ^ f.e * aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 1)) := by
  rw [Flat.symbol, ← coe_eval₂Hom]
  simp only [FrameTopSideSideData.hNeBoundedDegree, aevalNeIdeal, map_sub, map_mul, map_pow, map_intCast, eval₂Hom_X']

theorem expBoundIdentity_4 (f : FrameTopSideSideData r) : f.e * f.expBound 0 + f.expBound 1 = f.expBound 2 + 1 := by
  obtain ⟨j, _ | i⟩ := f
  · show r * 1 + 2 = r + 1 + 1
    omega
  · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
    omega

theorem wittVectorIdentity_111 (f : FrameTopSideSideData r) (w : WittVector p (ExpSymSubmoduleValuationSubringData p (m + 1) (IhCases r)))
    (hw : WittVector.truncate (m + 1) (aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2)) * w) =
      WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2))).coeff 0 ^ (m + 1)))) :
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
          aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inl 1)) =
      WittVector.truncate (m + 1)
        (WittVector.map C (pNeNatDegree f.1 : WittVector p (PrimeFieldClosure p)) *
            (WittVector.teichmuller p ((aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 2))).coeff 0 ^ (m + 1)) *
              aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inl 0)) +
          aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 0)) ^ f.e *
            (aevalIdentity p (truncateInProof (IhCases r) m) (PrimeFieldClosure p) (.inr (f, 1)) * w) +
          Flat.symbol p (m + 1) f.hNeBoundedDegree * w) := by
  rw [flatEqAevalIdentity, map_intCast]
  simp only [map_add, map_mul, map_sub, map_pow] at hw ⊢
  rw [← hw]
  ring

end PrimeSubfieldCondition_9
end Arithmetic.Flat.One
