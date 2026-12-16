module

public import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

private theorem integrableOnGtShift (F H : L2Point L) :
    IntegrableOn (fun β => val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt))
      (Iic 0) := by
  have h0 : IntegrableOn (shiftedRelativeRank F H) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOnIoi F H)
  have h1 := h0.comp_neg
  rw [Set.neg_Ici, neg_zero] at h1
  refine h1.congr_fun (fun β _ => ?_) measurableSet_Iic
  have e : ShiftLattice.shift β (ShiftLattice.shift (-β) H.pt) = H.pt := by
    simpa using shiftEqA_2 (-β) H.pt
  simp only [shiftedRelativeRank]
  rw [← relIdentity_14 β F.pt, e, RealValuedLattice.rel, inf_comm]

private theorem integrableOnGtShift_2 (F H : L2Point L) :
    IntegrableOn (fun β => val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt)) (Ioi 0) :=
  integrableOnIoi H F

theorem distEqShift (F H H' : L2Point L) : (dist F H' ^ 2 - dist F H ^ 2) / 2 =
    ∫ β, (val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0) := by
  set k : ℝ → ℝ := fun β =>
      val (H.pt ⊓ ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt) -
      if 0 < β then val H.pt - val H'.pt else 0 with hk
  have lo : EqOn k (fun β => (val (ShiftLattice.shift β F.pt) - val (H'.pt ⊓ ShiftLattice.shift β F.pt)) -
      (val (ShiftLattice.shift β F.pt) - val (H.pt ⊓ ShiftLattice.shift β F.pt))) (Iic 0) := by
    intro β hβ
    simp only [hk, ite_eq_right (not_lt.2 (mem_Iic.1 hβ))]
    ring
  have hi : EqOn k (fun β => (val H'.pt - val (H'.pt ⊓ ShiftLattice.shift β F.pt)) -
      (val H.pt - val (H.pt ⊓ ShiftLattice.shift β F.pt))) (Ioi 0) := by
    intro β hβ
    simp only [hk, ite_eq_left (mem_Ioi.1 hβ)]
    ring
  have iL := ((integrableOnGtShift F H').sub (integrableOnGtShift F H)).congr_fun lo.symm
    measurableSet_Iic
  have hIntegrableOnIdentity := ((integrableOnGtShift_2 F H').sub (integrableOnGtShift_2 F H)).congr_fun hi.symm
    measurableSet_Ioi
  rw [← intervalIntegral.integral_Iic_add_Ioi iL hIntegrableOnIdentity, setIntegral_congr_fun measurableSet_Iic lo,
    setIntegral_congr_fun measurableSet_Ioi hi,
    integral_sub (integrableOnGtShift F H') (integrableOnGtShift F H),
    integral_sub (integrableOnGtShift_2 F H') (integrableOnGtShift_2 F H)]
  have e := distEqIoi_2 F H
  have e' := distEqIoi_2 F H'
  linarith

end L2Point
end ArithmeticProofFramework
