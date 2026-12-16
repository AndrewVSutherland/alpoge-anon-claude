module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisGeometryBaseChange.BaseChangeData.Ext

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace SubmoduleMaskElimMaskData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem small (p : valuationSubringInProof L) (y : h.W.M.F) (n : (h.A.res p.1.P).M.F) (hn : IsPolarToInvariants n) :
    radius (polynomialIff y) ≤ dist (h.resInProof p y) n := by
  have hK := isClosedInProof_2 (X := h.W.M.F)
  have hK' := isClosedInProof_2 (X := (h.A.res p.1.P).M.F)
  have hpc := projIdentity hK.1 hK.2 y
  have hθ : IsRenamingInvariant (polynomialIff y) := hpc.1
  have hinv : IsRenamingInvariant (h.resInProof p (polynomialIff y)) := fun g => by
    rw [GaussianGeometry.arithmeticActionLeftMulMatrix, ← h.resIdentity_5, ← GaussianGeometry.arithmeticActionLeftMulMatrix, hθ g]
  have hny := (h.resIdentity_2 p y).2
  have hMulEqFieldSimp_6 := (h.resIdentity_2 p (polynomialIff y)).2
  have hd := h.distBound_3 p y (polynomialIff y)
  have h2 : conePairing y (polynomialIff y) ≤ conePairing (h.resInProof p y) (h.resInProof p (polynomialIff y)) := by
    unfold conePairing
    rw [hny, hMulEqFieldSimp_6]
    have := pow_le_pow_left₀ dist_nonneg hd 2
    linarith
  have h1 : conePairing y (polynomialIff y) = radius (polynomialIff y) ^ 2 := hpc.2.1
  have hContinuousWithinAtIdentity := projIdentity hK'.1 hK'.2 (h.resInProof p y)
  have h3 : conePairing (h.resInProof p y) (h.resInProof p (polynomialIff y)) ≤ conePairing (polynomialIff (h.resInProof p y)) (h.resInProof p (polynomialIff y)) :=
    hContinuousWithinAtIdentity.2.2.1 _ hinv
  have h4 : ∀ a b : (h.A.res p.1.P).M.F, conePairing a b ≤ radius a * radius b := fun a b => by
    have hab : |radius a - radius b| ≤ dist a b := abs_dist_sub_le a b 0
    have hsq : (radius a - radius b) ^ 2 ≤ dist a b ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hab 2
    unfold conePairing
    nlinarith
  have h5 : radius (polynomialIff (h.resInProof p y)) ≤ dist (h.resInProof p y) n := by
    have hn0Impl : polynomialIff n = 0 := (matrixConditionIffPolynomialIff n).1 hn
    have hl := (IsCompleteCAT0.lipschitzWithProj (hK'.1.projIdentitySmul hK'.2)).dist_le_mul (h.resInProof p y) n
    simp only [NNReal.coe_one, one_mul] at hl
    calc radius (polynomialIff (h.resInProof p y)) = dist (polynomialIff (h.resInProof p y)) (polynomialIff n) := by rw [hn0Impl]; rfl
      _ ≤ dist (h.resInProof p y) n := hl
  have ha : 0 ≤ radius (polynomialIff y) := dist_nonneg
  have hb : 0 ≤ radius (polynomialIff (h.resInProof p y)) := dist_nonneg
  have hmainImpl : radius (polynomialIff y) ^ 2 ≤ radius (polynomialIff (h.resInProof p y)) * radius (polynomialIff y) := by
    have := h4 (polynomialIff (h.resInProof p y)) (h.resInProof p (polynomialIff y))
    rw [hMulEqFieldSimp_6] at this
    linarith
  have hle : radius (polynomialIff y) ≤ radius (polynomialIff (h.resInProof p y)) := by
    by_contra hc
    push_neg at hc
    nlinarith
  exact hle.trans h5

end SubmoduleMaskElimMaskData

end ZeroFreeHalfPlane.Field
