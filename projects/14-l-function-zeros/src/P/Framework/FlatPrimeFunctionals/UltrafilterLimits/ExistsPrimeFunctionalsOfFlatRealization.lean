module

public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.HsIsEmpty
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.XContext
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Matrix
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsLogLogPos
public import P.Framework.FlatPrimeFunctionals.UltrafilterLimits.ExistsUltrafilterMatrix
public import P.Framework.GaussianModelRealization.FlatEvaluations.MoveHcolsMatrix

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem exists_primeFunctionals_of_flat_realization (C : LiouvilleFlatCertificate) (Z : FlatMassMoveMoveData C.F) :
    ∃ Δ, PrimeDefectAxioms PartitionPath.IsNonnegativeFiltration (integratedColumnRank Z.F) Δ := by
  refine exists_primeFunctionals_of_finite_tests _ fun I E P hP => existsLogLogPos I E _ (Z.addIdentity_88 I E)
    (Z.massSumCongr I E) P hP (matrixInProof_360 C Z I E) (fun ℓ h => ?_) (matrixInProof_345 C Z P hP)
  rw [matrixIdentity_345 C (hP ℓ h)]
  let Φ := flatVleftSingleIdentity C (hP ℓ h) Z I E
  exact ⟨⟨Φ.hsCard, Φ.hsLeOfTendstoOfTendsto, Φ.hsMono (hP ℓ h).ne_zero fun p hp _ _ T hT =>
    flatVleftIdentity C (hP ℓ h) p hp T hT, Φ.hsMove, Φ.hsHx, Φ.hsLeAntisymm, Φ.diagonalLePow Z⟩,
    Φ.matrixGt_4, Φ.leAntisymmMatrixGt⟩

theorem nonempty_binaryGaussianModel_of_liouvilleFlat (C : LiouvilleFlatCertificate) : HasBinaryGaussianModel := by
  obtain ⟨Z⟩ := moveHcolsMatrix C.F (C.homogeneous _ C.mem)
  obtain ⟨Δ, hΔ⟩ := exists_primeFunctionals_of_flat_realization C Z
  exact ⟨⟨Z.M, Z.mass, Z.F, Z.move, Z.normal, Z.add, Z.prod, Δ, hΔ⟩⟩

end ArithmeticProofFramework.FlatRealization
