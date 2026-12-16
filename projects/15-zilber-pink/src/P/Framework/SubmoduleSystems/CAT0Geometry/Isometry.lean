module

public import P.Framework.SubmoduleSystems.CAT0Geometry.L2Point
import P.Framework.SubmoduleSystems.CAT0Geometry.MeasureMassUnivIntegrableData

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace L2Point
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem valueEqZero_601 (F : L2Point L) : l2Dist F F = 0 := by
  have h := rankBound_6 le_rfl (valueEqZero_266 F le_rfl)
    (valueEqZero_266 F le_rfl)
  simp only [zero_mul] at h
  exact le_antisymm h (valueNonneg_85 F F)

theorem addCommLeAntisymmEq (F G : L2Point L) : l2Dist F G = l2Dist G F := by
  simp only [l2Dist, add_comm (shiftedRelativeRank F G _)]

theorem fEqG_28 {F G : L2Point L} (h : l2Dist F G = 0) : F = G := by
  have h' := rankBound_4 F G
  rw [h, mul_zero] at h'
  exact L2Point.ext (RealValuedLattice.aEqB_5 (le_antisymm h' (RealValuedLattice.valueNonneg_8 _ _)))

theorem addBound_437 (F G H : L2Point L) : l2Dist F H ≤ l2Dist F G + l2Dist G H := by
  rcases (valueNonneg_85 F G).eq_or_lt with h₁ | h₁
  · obtain rfl := fEqG_28 h₁.symm
    simp [valueEqZero_601]
  rcases (valueNonneg_85 G H).eq_or_lt with h₂ | h₂
  · obtain rfl := fEqG_28 h₂.symm
    simp [valueEqZero_601]
  exact addBound_215 F G H h₁ h₂

instance : MetricSpace (L2Point L) where
  dist := l2Dist
  dist_self := valueEqZero_601
  dist_comm := addCommLeAntisymmEq
  dist_triangle := addBound_437
  eq_of_dist_eq_zero := fEqG_28

theorem distEqIoi (F G : L2Point L) :
    dist F G = √(2 * ∫ r in Set.Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r)) := rfl

theorem univEqENNReal (F G : L2Point L) :
    ∃ μ : Measure ℝ, μ Set.univ = ENNReal.ofReal (ShiftLattice.rank L) ∧
    (∀ r, shiftedRelativeRank F G r = ∫ a, max (a - r) 0 ∂μ) ∧ (∀ r, shiftedRelativeRank G F r = ∫ a, max (-a - r) 0 ∂μ) ∧
    dist F G ^ 2 = ∫ a, a ^ 2 ∂μ := by
  obtain ⟨μ, h⟩ := existsMassInt F G
  exact ⟨μ, h.mass, h.maxIdentity_2, h.maxIdentity_15, h.powEqIoi_2⟩

theorem integrableOnIoi (F G : L2Point L) : IntegrableOn (shiftedRelativeRank F G) (Set.Ioi 0) :=
  integrableOnIoi_2 F G

theorem rankBound (F G : L2Point L) : RealValuedLattice.rankDistance F.pt G.pt ≤ √(ShiftLattice.rank L) * dist F G :=
  rankBound_4 F G

theorem continuousIntegralIdentity : Continuous (integralIdentity : L2Point L → ℝ) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal √(ShiftLattice.rank L)) fun F G => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    exact (RealValuedLattice.subBound _ _).trans (rankBound F G)).continuous

private theorem shiftIdentity_28 (s r : ℝ) (F G : L2Point L) :
    shiftedRelativeRank (F.shift s) (G.shift s) r = shiftedRelativeRank F G r := by
  simp only [shiftedRelativeRank, shiftIdentity_2, ShiftLattice.shiftIdentity_5 r s, ShiftLattice.relIdentity_14]

theorem distIdentity_67 (s : ℝ) (F G : L2Point L) : dist (F.shift s) (G.shift s) = dist F G := by
  show l2Dist _ _ = l2Dist _ _
  simp only [l2Dist, shiftIdentity_28]

theorem distIdentity_43 (s : ℝ) (F G : L2Point L) :
    dist (F.shift s) G ^ 2 = dist F G ^ 2 + 2 * s * (F.integralIdentity - G.integralIdentity) + s ^ 2 * ShiftLattice.rank L :=
  shiftEqIntegralIdentity s F G

theorem distEqIoi_2 (F H : L2Point L) : dist F H ^ 2 / 2 =
    (∫ β in Set.Ioi (0:ℝ), (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt))) +
    ∫ β in Set.Iic (0:ℝ), (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt)) := by
  have e : ∀ r, shiftedRelativeRank F H r =
      val (ShiftLattice.shift (-r) F.pt) - val (H.pt ⊓ ShiftLattice.shift (-r) F.pt) := fun r => by
    rw [shiftedRelativeRank, ← ShiftLattice.relIdentity_14 (-r), ShiftLattice.shiftEqA_2, RealValuedLattice.rel, inf_comm]
  rw [show dist F H = l2Dist F H from rfl, powEqIoi_2,
    integral_add (integrableOnIoi_2 F H) (integrableOnIoi_2 H F)]
  simp only [e]
  rw [integral_comp_neg_Ioi (f := fun β => val (ShiftLattice.shift β F.pt) -
    val (H.pt ⊓ ShiftLattice.shift β F.pt)), neg_zero]
  simp only [shiftedRelativeRank, RealValuedLattice.rel]
  ring

theorem distLeRank {F G : L2Point L} {δ : ℝ} (hδ : 0 ≤ δ) (h₁ : F.pt ≤ ShiftLattice.shift δ G.pt)
    (h₂ : G.pt ≤ ShiftLattice.shift δ F.pt) : dist F G ≤ δ * √(ShiftLattice.rank L) :=
  rankBound_6 hδ (RealValuedLattice.relEqZero h₁) (RealValuedLattice.relEqZero h₂)

variable {L' : Type*} [Lattice L'] [ShiftLattice L']

theorem isometryInProof_7 (f : L → L') (hi hvImpl hs hb) : Isometry (chainInfEqLeft f hi hvImpl hs hb) :=
  Isometry.of_dist_eq fun F G => by
    have e : ∀ (A B : L2Point L) r,
        shiftedRelativeRank (chainInfEqLeft f hi hvImpl hs hb A) (chainInfEqLeft f hi hvImpl hs hb B) r = shiftedRelativeRank A B r := fun A B r => by
      simp only [shiftedRelativeRank, chainInfEqLeft, RealValuedLattice.rel, ← hs, ← hi, hvImpl]
    show l2Dist _ _ = l2Dist _ _
    simp only [l2Dist, e]
end L2Point

end ArithmeticProofFramework
