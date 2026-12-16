module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.RationalMapPullbacks.ValMkTransport

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
open ArithmeticProofFramework RadialMetricAction ResidueGeometry

theorem submoduleSystemIdentity_11 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a : ℤ) (e : ℕ) :
    SubmoduleSystem.Sub.comap (BinaryForms.linearMulMatrix (E.g v 0 0) (E.g v 0 1) e) (subInProof_26 E v (a + 1) (e + 1)) = subInProof_26 E v a e := by
  have hg := E.det v
  have hu : E.g v * (E.g v)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)
  have h00Impl : E.g v 0 0 * (E.g v)⁻¹ 0 0 + E.g v 0 1 * (E.g v)⁻¹ 1 0 = 1 := by
    have := congrFun (congrFun hu 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01Impl : E.g v 0 0 * (E.g v)⁻¹ 0 1 + E.g v 0 1 * (E.g v)⁻¹ 1 1 = 0 := by
    have := congrFun (congrFun hu 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  show SubmoduleSystem.Sub.comap _ (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) (e + 1)) (subInProof_97 (E.z v) (a + 1) (e + 1))) =
    SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (subInProof_97 (E.z v) a e)
  rw [submoduleSystemIdentity_14 hg, h00Impl, h01Impl, submoduleSystemIdentity_16]

theorem submoduleSystemLeAdd {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ} (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a : ℤ) (e : ℕ) (α β : L) :
    SubmoduleSystem.Sub.map (BinaryForms.linearMulMatrix α β e) (subInProof_26 E v a e) ≤ subInProof_26 E v a (e + 1) := by
  have hg := E.det v
  rw [SubmoduleSystem.Sub.comapSubmoduleIff]
  show SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) e) (subInProof_97 (E.z v) a e) ≤
    SubmoduleSystem.Sub.comap _ (SubmoduleSystem.Sub.map (BinaryForms.symPowMatrix (E.g v) (e + 1)) (subInProof_97 (E.z v) a (e + 1)))
  rw [submoduleSystemIdentity_14 hg]
  exact SubmoduleSystem.Sub.monoIdentity _ (submoduleSystemBound_3 _ _ _ _ _)

end ZeroFreeHalfPlane.Field.IsGaloisSubTheory.NatDegreeMulLeIsGaloisTheory
