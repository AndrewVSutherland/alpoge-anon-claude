module

public import P.Framework.SubmoduleSystems.CAT0Geometry.L2Point
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoAtTop
import P.Framework.SubmoduleSystems.CAT0Geometry.ConvexOnUniv

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open RealValuedLattice ShiftLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : L2Point L)

theorem valueNonneg_284 (r : ℝ) : 0 ≤ shiftedRelativeRank F G r := relNonneg _ _

theorem antitoneInProof_16 : Antitone (shiftedRelativeRank F G) := fun _ _ h => relBound _ (L2Point.monotoneGtShift G h)

theorem addBound_423 (r r' : ℝ) : shiftedRelativeRank F H (r + r') ≤ shiftedRelativeRank F G r + shiftedRelativeRank G H r' := by
  have h := relBound_2 F.pt (ShiftLattice.shift r G.pt) (ShiftLattice.shift r (ShiftLattice.shift r' H.pt))
  rw [relIdentity_14] at h
  simpa only [shiftedRelativeRank, ShiftLattice.shift_add] using h

theorem integralIdentityIdentity_17 (r : ℝ) : shiftedRelativeRank F G (-r) = shiftedRelativeRank G F r + (F.integralIdentity - G.integralIdentity) + r * rank L := by
  have h := relIdentity_14 r F.pt (ShiftLattice.shift (-r) G.pt)
  rw [ShiftLattice.shiftIdentity_5, ShiftLattice.shiftEqA_2] at h
  unfold shiftedRelativeRank integralIdentity
  linarith [subEqRel (ShiftLattice.shift r F.pt) G.pt, ShiftLattice.val_shift r F.pt]

theorem valueEqZero_266 {r : ℝ} (hr : 0 ≤ r) : shiftedRelativeRank F F r = 0 := relEqZero (F.chain r hr)

theorem subLeRank {r r' : ℝ} (h : r ≤ r') : shiftedRelativeRank F G r - shiftedRelativeRank F G r' ≤ (r' - r) * rank L := by
  have h1 := relBound_2 F.pt (ShiftLattice.shift r' G.pt) (ShiftLattice.shift r G.pt)
  have h2 := subEqRel (ShiftLattice.shift r' G.pt) (ShiftLattice.shift r G.pt)
  rw [relEqZero (L2Point.monotoneGtShift G h), ShiftLattice.val_shift, ShiftLattice.val_shift] at h2
  unfold shiftedRelativeRank
  linarith

theorem continuousInProof_38 : Continuous (shiftedRelativeRank F G) := by
  refine (LipschitzWith.of_le_add_mul' (rank L) fun x y => ?_).continuous
  rcases le_total x y with hxy | hxy
  · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
    linarith [subLeRank F G hxy]
  · nlinarith [antitoneInProof_16 F G hxy, ShiftLattice.rankNonneg (L := L), dist_nonneg (x := x) (y := y)]

private theorem addBound_207 {a a' b b' : L} (ha : a ≤ a') (hb : b ≤ b') :
    val (a ⊓ b') + val (a' ⊓ b) ≤ val (a' ⊓ b') + val (a ⊓ b) := by
  have := RealValuedLattice.val_sup_add_val_inf (a ⊓ b') (a' ⊓ b)
  have := strictMonotoneLe (sup_le (inf_le_inf_right b' ha) (inf_le_inf_left a' hb))
  have := strictMonotoneLe (inf_le_inf (inf_le_left : a ⊓ b' ≤ a) (inf_le_right : a' ⊓ b ≤ b))
  linarith

theorem shiftBound_3 {β β' γ γ' : ℝ} (hβ : β ≤ β') (hγ : γ ≤ γ') :
    val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ' G.pt)
      + val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ G.pt) ≤
    val (ShiftLattice.shift β' F.pt ⊓ ShiftLattice.shift γ' G.pt)
      + val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) :=
  addBound_207 (L2Point.monotoneGtShift F hβ) (L2Point.monotoneGtShift G hγ)

theorem shiftEqIntegralIdentity_2 (β γ : ℝ) : val (ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt) =
    F.integralIdentity + β * rank L - shiftedRelativeRank F G (γ - β) := by
  have e : ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt =
      ShiftLattice.shift β (F.pt ⊓ ShiftLattice.shift (γ - β) G.pt) := by
    rw [OrderIso.map_inf, ← ShiftLattice.shift_add, show β + (γ - β) = γ by ring]
  rw [e, ShiftLattice.val_shift]
  unfold shiftedRelativeRank RealValuedLattice.rel integralIdentity
  ring

theorem convexOnIci : ConvexOn ℝ univ (shiftedRelativeRank F G) := by
  refine convexOnUniv_2 (continuousInProof_38 F G) fun z h hh => ?_
  have e1 := shiftEqIntegralIdentity_2 F G 0 (z + h)
  have e2 := shiftEqIntegralIdentity_2 F G h z
  have e3Impl := shiftEqIntegralIdentity_2 F G h (z + h)
  have e4 := shiftEqIntegralIdentity_2 F G 0 z
  have t := shiftBound_3 F G hh (le_add_of_nonneg_right hh : z ≤ z + h)
  simp only [sub_zero, add_sub_cancel_right] at e1 e3Impl e4
  linarith

theorem integrableOnGtIoi_11 {φ : ℝ → ℝ} (h : IntegrableOn φ (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    IntegrableOn (fun r => φ (t * r)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff φ 0 ht).mpr (by rwa [mul_zero])

theorem integrableOnIoi_2 : IntegrableOn (shiftedRelativeRank F G) (Ioi 0) := by
  refine ((integrableOnGtIoi_11 F.integrableOn_rel_pt_shift_base one_half_pos).add
    (integrableOnGtIoi_11 G.integrableOn_rel_base_shift_pt one_half_pos)).mono'
      (continuousInProof_38 F G).aestronglyMeasurable (ae_of_all _ fun r => ?_)
  rw [Real.norm_of_nonneg (valueNonneg_284 F G r)]
  have h := addBound_423 F o G (1 / 2 * r) (1 / 2 * r)
  rw [← add_mul, add_halves, one_mul] at h
  exact h

theorem tendstoAtTop_11 : Tendsto (shiftedRelativeRank F G) atTop (𝓝 0) :=
  tendstoAtTop_10 (antitoneInProof_16 F G) (valueNonneg_284 F G) (integrableOnIoi_2 F G)

theorem tendstoGtRank :
    Tendsto (fun r => shiftedRelativeRank F G r + r * rank L) atBot (𝓝 (F.integralIdentity - G.integralIdentity)) := by
  have h := ((tendstoAtTop_11 G F).comp tendsto_neg_atBot_atTop).add_const (F.integralIdentity - G.integralIdentity)
  rw [zero_add] at h
  refine h.congr fun r => ?_
  have := integralIdentityIdentity_17 F G (-r)
  simp only [neg_neg, Function.comp_apply] at this ⊢
  linarith

theorem valueNonneg_85 : 0 ≤ l2Dist F G := Real.sqrt_nonneg _

theorem powEqIoi_2 : l2Dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r) :=
  Real.sq_sqrt (mul_nonneg two_pos.le (setIntegral_nonneg measurableSet_Ioi fun r _ =>
    add_nonneg (valueNonneg_284 F G r) (valueNonneg_284 G F r)))

theorem powBoundInProof_851 {t t' : ℝ} (ht : 0 < t) (ht' : 0 < t') (sum : t + t' = 1) :
    l2Dist F H ^ 2 ≤ l2Dist F G ^ 2 / t + l2Dist G H ^ 2 / t' := by
  have iA := integrableOnGtIoi_11 ((integrableOnIoi_2 F G).add (integrableOnIoi_2 G F)) ht
  have iMemRules :=
    integrableOnGtIoi_11 ((integrableOnIoi_2 G H).add (integrableOnIoi_2 H G)) ht'
  have isAdicCompleteIdeal_2 := integral_comp_mul_left_Ioi (fun r => shiftedRelativeRank F G r + shiftedRelativeRank G F r) 0 ht
  have cBImpl := integral_comp_mul_left_Ioi (fun r => shiftedRelativeRank G H r + shiftedRelativeRank H G r) 0 ht'
  simp only [mul_zero, smul_eq_mul, Pi.add_apply] at isAdicCompleteIdeal_2 cBImpl iA iMemRules
  have key : ∫ r in Ioi (0:ℝ), (shiftedRelativeRank F H r + shiftedRelativeRank H F r) ≤
      ∫ r in Ioi (0:ℝ), ((shiftedRelativeRank F G (t * r) + shiftedRelativeRank G F (t * r))
        + (shiftedRelativeRank G H (t' * r) + shiftedRelativeRank H G (t' * r))) := by
    refine setIntegral_mono ((integrableOnIoi_2 F H).add (integrableOnIoi_2 H F))
      (iA.add iMemRules) fun r => ?_
    have h1 := addBound_423 F G H (t * r) (t' * r)
    have h2 := addBound_423 H G F (t' * r) (t * r)
    rw [← add_mul, sum, one_mul] at h1
    rw [← add_mul, add_comm t', sum, one_mul] at h2
    linarith
  rw [integral_add iA iMemRules, isAdicCompleteIdeal_2, cBImpl] at key
  simp only [powEqIoi_2, div_eq_mul_inv]
  linarith

theorem addBound_215 (h₁ : 0 < l2Dist F G) (h₂ : 0 < l2Dist G H) :
    l2Dist F H ≤ l2Dist F G + l2Dist G H := by
  have hab := add_pos h₁ h₂
  have h := powBoundInProof_851 F G H (div_pos h₁ hab) (div_pos h₂ hab)
    (by rw [← add_div, div_self hab.ne'])
  field_simp at h
  nlinarith [valueNonneg_85 F H]

end L2Point
end ArithmeticProofFramework
