module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.DirectedE

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry
namespace SubIsGaloisTheory
open IsGaloisSubTheory
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : SubmoduleMaskElimMaskData L} {k : ℕ}

theorem submoduleSystemIdentity_20 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (hc : Fintype.card κ = Fintype.card κ') (subalgebraInProof_8 : Matrix κ' κ (𝓞 L))
    (hinj : Function.Injective (idealMemAdjoin h.ω subalgebraInProof_8).mulVec) {U : h.W.M.Sub Unit} (hU : h.W.IsStepGenerated U) :
    h.onePoint ((SubmoduleSystem.Sub.pow κ U).map (toF subalgebraInProof_8)) = h.onePoint (SubmoduleSystem.Sub.pow κ U) := by
  classical
  have hO : Function.Injective subalgebraInProof_8.mulVec := by
    have key : ∀ (x : κ × h.D → ℤ) (p : κ' × h.D),
        (idealMemAdjoin h.ω subalgebraInProof_8).mulVec x p = h.ω.repr (subalgebraInProof_8.mulVec (fun i => ∑ c, x (i, c) • h.ω c) p.1) p.2 := by
      intro x p
      simp only [Matrix.mulVec, dotProduct, idealMemAdjoin, Fintype.sum_prod_type]
      rw [map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, map_sum, Finsupp.finset_sum_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [mul_smul_comm, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
    have hsum : ∀ y : κ → 𝓞 L, (fun i => ∑ c, (fun q : κ × h.D => h.ω.repr (y q.1) q.2) (i, c) • h.ω c) = y := by
      intro y
      funext i
      exact h.ω.sum_repr (y i)
    intro y z hyz
    have hvImpl : (idealMemAdjoin h.ω subalgebraInProof_8).mulVec (fun q : κ × h.D => h.ω.repr (y q.1) q.2) =
        (idealMemAdjoin h.ω subalgebraInProof_8).mulVec (fun q : κ × h.D => h.ω.repr (z q.1) q.2) := by
      funext p
      rw [key, key, hsum, hsum, hyz]
    have hv' := hinj hvImpl
    funext i
    refine h.ω.repr.injective (Finsupp.ext fun c => ?_)
    exact congrFun hv' (i, c)
  let e : κ ≃ κ' := Fintype.equivOfCardEq hc
  let G' : Matrix κ' κ' (𝓞 L) := subalgebraInProof_8.submatrix id e.symm
  have hG' : Function.Injective G'.mulVec := by
    intro y z hyz
    have h1 : ∀ w : κ' → 𝓞 L, G'.mulVec w = subalgebraInProof_8.mulVec (fun i => w (e i)) := by
      intro w
      funext p
      simp only [G', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id]
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp)
    rw [h1, h1] at hyz
    have := hO hyz
    funext j
    simpa using congrFun this (e.symm j)
  have hdetImpl : G'.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    exact hv0Impl (hG' (by rw [hvImpl, Matrix.mulVec_zero]))
  have hMatrixIdentity_5 : (toF (𝔽 := L) G').det ≠ 0 := by
    have hm := (algebraMap (𝓞 L) L).map_det G'
    rw [show toF (𝔽 := L) G' = (algebraMap (𝓞 L) L).mapMatrix G' from rfl, ← hm]
    exact fun h0 => hdetImpl (FaithfulSMul.algebraMap_injective (𝓞 L) L (by rw [h0, map_zero]))
  have hunit : IsUnit (toF (𝔽 := L) G').det := isUnit_iff_ne_zero.2 hMatrixIdentity_5
  have hback : toF (𝔽 := L) subalgebraInProof_8 = (toF (𝔽 := L) G').submatrix id e := by
    ext p i
    simp [G', toF]
  have hright : toF (𝔽 := L) subalgebraInProof_8 * ((toF (𝔽 := L) G')⁻¹).submatrix e id = 1 := by
    rw [hback, Matrix.submatrix_mul_equiv, Matrix.mul_nonsing_inv _ hunit, Matrix.submatrix_id_id]
  have himgImpl : (SubmoduleSystem.Sub.pow κ U).map (toF subalgebraInProof_8) = SubmoduleSystem.Sub.pow κ' U := SubmoduleSystem.Sub.powEqObj hright U
  rw [himgImpl, ← BinaryForms.ValCastSuccValSuccTheory.univSub, ← BinaryForms.ValCastSuccValSuccTheory.univSub,
    h.toExt.supportMonomialEqSum _ fun _ => hU, h.toExt.supportMonomialEqSum _ fun _ => hU]
  simp [Finset.sum_const, Finset.card_univ, hc]

end SubIsGaloisTheory
end ZeroFreeHalfPlane.Field
