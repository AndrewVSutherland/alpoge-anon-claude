module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.ActIdentity
public import P.GaloisGeometryBaseChange.BaseChangeData.ToFCast
public import P.BinaryFormInterpolation.NodeTaylorMatrices.DegBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem logLeToF {S S' : h.W.M.Sub κ} (hS : h.W.IsStepGenerated S) (hS' : h.W.IsStepGenerated S') (hle : S' ≤ S)
    (g : Matrix κ' κ (𝓞 L)) (hg : Function.Injective (idealMemAdjoin h.ω g).mulVec) {N : ℕ} (hN : 1 ≤ N)
    (hCoeffLeN : StepLogCondition_2 (intMatrixCast ℚ (idealMemAdjoin h.ω g)) N) :
    h.onePoint S - h.onePoint S' - (FiniteMassSubmoduleSystem.rank S - FiniteMassSubmoduleSystem.rank S') * Real.log N -
        3 * lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') -
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D) ≤
      h.onePoint (S.map (toF g)) - h.onePoint (S'.map (toF g)) := by
  have himgImpl : ∀ T : h.W.M.Sub κ, h.e κ' (T.map (toF g)) = ArithmeticGaussianGeometry.rationalImage (idealMemAdjoin h.ω g) (h.e κ T) := by
    intro T
    rw [h.e_map, toFCast h.ω h.b h.b_eq]
  have key := ZeroFreeHalfPlane.degBoundInProof_6 h.deg (h.submoduleSystemFinrank S hS) (h.submoduleSystemFinrank S' hS') (OrderHomClass.mono (h.e κ) hle)
    (idealMemAdjoin h.ω g) hg hN hCoeffLeN
  rw [h.hCardIdentity, h.hCardIdentity, Fintype.card_prod, Fintype.card_prod] at key
  have hNeInProof : Nonempty h.D := h.ω.index_nonempty
  have hd : (0 : ℝ) < Fintype.card h.D := by exact_mod_cast Fintype.card_pos
  have hmgImpl : lamBinEntropy (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      (Fintype.card h.D : ℝ) * (lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
    have hc : Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
        (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D := by ring
    rw [hc]
    unfold lamBinEntropy
    rcases Nat.eq_zero_or_pos (Fintype.card κ + 2 * Fintype.card κ') with h0 | h0
    · have h0Impl : (Fintype.card κ : ℝ) + 2 * Fintype.card κ' = 0 := by exact_mod_cast h0
      rw [h0]
      simp [h0Impl]
    · have h0Impl : (0 : ℝ) < Fintype.card κ + 2 * Fintype.card κ' := by exact_mod_cast h0
      push_cast
      rw [show (2 : ℝ) * ((Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D) =
          (2 * (Fintype.card κ + 2 * Fintype.card κ')) * Fintype.card h.D  by ring,
        Real.log_mul (by positivity) hd.ne']
      ring
  rw [hmgImpl] at key
  unfold onePoint
  rw [himgImpl S, himgImpl S']
  have hdivImpl := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) - h.deg.deg (h.e κ S') -
          (Fintype.card h.D * FiniteMassSubmoduleSystem.rank S - Fintype.card h.D * FiniteMassSubmoduleSystem.rank S') * Real.log N -
          3 * ((Fintype.card h.D : ℝ) * (lamBinEntropy (Fintype.card κ + 2 * Fintype.card κ') +
            (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)))) /
          Fintype.card h.D := by
        field_simp
        ring
    _ ≤ _ := hdivImpl
    _ = _ := by ring

end Ext

end ZeroFreeHalfPlane.Field
