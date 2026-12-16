module
public import P.BinaryFormInterpolation.BinaryFormHeights.ToFSub
public import P.BinaryFormInterpolation.BinaryFormHeights.LogLeToF
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.RelBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegralFinsetSumMeasureBotUnique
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

theorem supportMonomialEqOne_3 (g : Matrix (Fin 2) (Fin 2) L) (hg : g.det ≠ 0) (e : ℕ) :
    BinaryForms.symPowMatrix g e * BinaryForms.symPowMatrix g⁻¹ e = 1 := by
  rw [← BinaryForms.matrixIdentity_16, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hg), BinaryForms.matrixEqOne_3]

theorem detNeZero_28 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) : (E.g v).det ≠ 0 := by
  rw [E.cast v, toF, ← RingHom.mapMatrix_apply, ← RingHom.map_det, E.one v, map_one]
  exact one_ne_zero

theorem submoduleSystemBound_4 (E : h.SupportMonomialDataMatrixExtData k) (v : Fin k) (a : ℤ) (e : ℕ) {U : h.W.M.Sub Unit}
    (hU : ∀ i : Fin e, U ≤ (E.z v).step ((a : ℝ) - (i : ℝ))) : SubmoduleSystem.Sub.pow (Fin e) U ≤ subInProof_26 E v a e := by
  rw [← SubmoduleSystem.Sub.powEqObj (supportMonomialEqOne_3 (E.g v) (detNeZero_28 E v) e) U]
  refine SubmoduleSystem.Sub.monoIdentity _ ?_
  rw [← BinaryForms.ValCastSuccValSuccTheory.univSub]
  exact BinaryForms.subTopUniqueLe hU

theorem submoduleSystemLeDirectSum (E : h.SupportMonomialDataMatrixExtData k) {s : Fin k → ℕ} {W : ℤ → h.W.M.Sub Unit} (hW : h.SubAntiAntitoneErrData E s W) (n : ℤ) :
    SubmoduleSystem.Sub.pow (Fin (2 * ∑ v, s v + 1) ⊕ (Σ v, Fin (s v))) (W (n + 2)) ≤
      (subInProof_20 E s n (2 * ∑ v, s v + 1)).directSum
        (BinaryForms.piSubspace fun p : (Σ v, Fin (s v)) => (E.z p.1).step ((((n + 1) * s p.1 - (p.2 : ℕ) : ℤ)) : ℝ)) := by
  rw [SubmoduleSystem.Sub.directSumSubmodulesIdentity_2]
  refine SubmoduleSystem.Sub.directSumSubmodulesBound (le_iInf fun v => submoduleSystemBound_4 E v _ _ fun i => ?_) ?_
  · have h1 : W (n + 2) ≤ W (n + 1) := hW.anti (by omega)
    have h2 := hW.le v n
    have h3 : (E.z v).step ((n : ℝ) * s v) ≤ (E.z v).step (((n * s v : ℤ) : ℝ) - (i : ℝ)) :=
      (E.z v).anti (by push_cast; linarith [(Nat.cast_nonneg (i : ℕ) : (0 : ℝ) ≤ (i : ℕ))])
    exact h1.trans (h2.trans h3)
  · rw [← BinaryForms.ValCastSuccValSuccTheory.univSub]
    refine BinaryForms.subTopUniqueLe fun p => ?_
    have h2 := hW.le p.1 (n + 1)
    rw [show n + 1 + 1 = n + 2 by ring] at h2
    refine h2.trans ((E.z p.1).anti ?_)
    push_cast
    linarith [(Nat.cast_nonneg (p.2 : ℕ) : (0 : ℝ) ≤ (p.2 : ℕ))]

end SubIsGaloisTheory
end ZeroFreeHalfPlane.Field
