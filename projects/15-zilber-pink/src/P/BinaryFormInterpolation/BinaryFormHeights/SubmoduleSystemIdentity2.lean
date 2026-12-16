module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.SubLeSubmoduleSystem

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace IsGaloisSubTheory
namespace SmulSmulSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem submoduleSystemIdentity_10 (E : h.SupportMonomialDataMatrixExtData k) (h₀ : E.subalgebraMvPolynomial (0, 1)) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit}
    (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) {e : ℕ} (he : 2 * ∑ v, s v + 1 ≤ e) :
    SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : L), (1 : L)) (e + ∑ v, s v)) (subInProof_20 E s (n + 1) (e + ∑ v, s v)) =
      SubmoduleSystem.Sub.map (BinaryForms.monomialRow ((0 : L), (1 : L)) e) (subInProof_20 E s n e) := by
  have he0 : 0 < e := by omega
  have inlInr : 0 < e + ∑ v, s v := by omega
  have hc := NatDegreeMulLeIsGaloisTheory.coeffNeZero_5 E h₀ (s := s)
  apply le_antisymm
  · rw [← NatDegreeMulLeIsGaloisTheory.submoduleSystemEqSum_2 E h₀ hW n he, SubmoduleSystem.Sub.hIdentity, SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro z hz
    rw [SubmoduleSystem.Sub.directSumSubmodulesIffInl] at hz
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction, arithmeticActionIdentity, NatDegreeMulLeIsGaloisTheory.arithmeticActionIdentity_29, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun p _ => ?_)
    · rw [NatDegreeMulLeIsGaloisTheory.arithmeticActionIdentity_42 inlInr, NatDegreeMulLeIsGaloisTheory.arithmeticActionEqCoeff _ he0 inlInr]
      refine SubmoduleSystem.Sub.specIffTop.2 ⟨(NatDegreeMulLeIsGaloisTheory.subInProof_47 E s).coeff 0 • (fun j => z (Sum.inl j)),
        Submodule.smul_mem _ _ hz.1, ?_⟩
      rw [map_smul, NatDegreeMulLeIsGaloisTheory.arithmeticActionIdentity_42 he0]
      funext u
      simp
    · have hy := NatDegreeMulLeIsGaloisTheory.subMembership_9 E hW n p ((BinaryForms.iffEquivIdentity _ _).1 hz.2 p)
      have hm := Submodule.smul_mem _ ((ZeroFreeHalfPlane.NatDegreeMulLeReflectMulTheory.supportCoeff_4 s e (NatDegreeMulLeIsGaloisTheory.reflectMul E) p).coeff 0)
        (SubmoduleSystem.Sub.iffIffConst.1 (NatDegreeMulLeIsGaloisTheory.subLeSubmoduleSystem E h₀ hW n he) hy)
      rw [NatDegreeMulLeIsGaloisTheory.arithmeticActionIdentity_42 inlInr]
      convert hm using 1
      funext u
      simp [NatDegreeMulLeIsGaloisTheory.coeffInProof]
  · rw [SubmoduleSystem.Sub.comapSubmoduleIff, SubmoduleSystem.Sub.iffIffConst]
    intro x hx
    rw [SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction]
    have h1 := hx
    rw [← NatDegreeMulLeIsGaloisTheory.submoduleSystemIdentity_6 E s n e] at h1
    refine SubmoduleSystem.Sub.specIffTop.2 ⟨((NatDegreeMulLeIsGaloisTheory.subInProof_47 E s).coeff 0)⁻¹ •
        arithmeticAction h.W.M.W (BinaryForms.polyMulMatrix (NatDegreeMulLeIsGaloisTheory.subInProof_47 E s) e (e + ∑ v, s v)) x,
      Submodule.smul_mem _ _ (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 h1), ?_⟩
    rw [map_smul, NatDegreeMulLeIsGaloisTheory.arithmeticActionIdentity_42 inlInr, NatDegreeMulLeIsGaloisTheory.arithmeticActionIdentity_42 he0,
      NatDegreeMulLeIsGaloisTheory.arithmeticActionEqCoeff _ he0 inlInr]
    funext u
    simp [smul_smul, inv_mul_cancel₀ hc]

end SmulSmulSubTheory
end IsGaloisSubTheory
end ZeroFreeHalfPlane.Field
