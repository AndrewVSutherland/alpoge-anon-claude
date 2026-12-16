module
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory.InfSubTheory
open ArithmeticProofFramework

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : SubmoduleMaskElimMaskData L)

theorem logBound_49 {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) (hS : h.W.IsStepGenerated S) :
    (∀ q : valuationSubringInProof L, (h.detEqFromCols q).rankLeMinpoly t S ≠ ∞) ∧ ∀ s : Finset (valuationSubringInProof L),
      ∑ q ∈ s, ((h.detEqFromCols q).rankLeMinpoly t S).toReal * h.logCard q ≤ h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e κ S) / Fintype.card h.D := by
  classical
  have hW : h.A.IsStepGenerated (h.e κ S) := h.submoduleSystemFinrank S hS
  have hFiniteDimensionalEqIntermediate_2 : h.A.globalImageDefectENNReal (idealMemAdjoin h.ω t) (h.e κ S) ≠ ∞ := h.deg.summable _ _ hW
  have hOfInjectiveIdentity : ∀ P : Nat.Primes, h.A.localImageDefectENNReal P (idealMemAdjoin h.ω t) (h.e κ S) ≠ ∞ := fun P =>
    ArithmeticGaussianGeometry.matrixDistinct P hFiniteDimensionalEqIntermediate_2
  have hNeInProof : ∀ q : valuationSubringInProof L, (h.detEqFromCols q).rankLeMinpoly t S ≠ ∞ := by
    intro q
    have hs := h.matrixIdentity_85 q.1.P {q} (by simp) t S
    rw [Finset.sum_singleton] at hs
    exact ne_top_of_le_ne_top (hOfInjectiveIdentity _) hs
  refine ⟨hNeInProof, fun s => ?_⟩
  set T := s.image fun p : valuationSubringInProof L => p.1.P with hT
  have hP : ∀ P : Nat.Primes, ∑ q ∈ s with q.1.P = P, ((h.detEqFromCols q).rankLeMinpoly t S).toReal ≤
      h.A.localImageDefect P (idealMemAdjoin h.ω t) (h.e κ S) := by
    intro P
    have hs := h.matrixIdentity_85 P (s.filter fun q => q.1.P = P) (fun q hq => (Finset.mem_filter.1 hq).2) t S
    rw [ArithmeticGaussianGeometry.toRealIdentity, ← ENNReal.toReal_sum (fun q _ => hNeInProof q)]
    exact ENNReal.toReal_mono (hOfInjectiveIdentity P) hs
  have differentiableOnEqExp : ∀ P : Nat.Primes, 0 ≤ Real.log (P : ℕ) := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hSLeUniv : ∑ q ∈ s, ((h.detEqFromCols q).rankLeMinpoly t S).toReal * h.logCard q =
      (∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.detEqFromCols q).rankLeMinpoly t S).toReal) /
        (Fintype.card h.D : ℝ) := by
    rw [Finset.sum_div]
    conv_lhs => rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : valuationSubringInProof L => p.1.P) (t := T)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hqPImpl := (Finset.mem_filter.1 hq).2
    simp only [Ext.logCard, hqPImpl]
    ring
  rw [hSLeUniv]
  gcongr
  calc ∑ P ∈ T, Real.log (P : ℕ) * ∑ q ∈ s with q.1.P = P, ((h.detEqFromCols q).rankLeMinpoly t S).toReal
      ≤ ∑ P ∈ T, Real.log (P : ℕ) * h.A.localImageDefect P (idealMemAdjoin h.ω t) (h.e κ S) :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (hP P) (differentiableOnEqExp P)
    _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * h.A.localImageDefect P (idealMemAdjoin h.ω t) (h.e κ S) :=
        Summable.sum_le_tsum T (fun P _ => mul_nonneg (differentiableOnEqExp P)
          (by rw [ArithmeticGaussianGeometry.toRealIdentity]; exact ENNReal.toReal_nonneg)) (ArithmeticGaussianGeometry.summableGtLog hFiniteDimensionalEqIntermediate_2)
    _ = h.A.globalImageDefect (idealMemAdjoin h.ω t) (h.e κ S) := rfl

end ZeroFreeHalfPlane.Field.ToFENNRealTheory.ToFOneLeTheory.ToFToRealMonoTheory.InfSubTheory
