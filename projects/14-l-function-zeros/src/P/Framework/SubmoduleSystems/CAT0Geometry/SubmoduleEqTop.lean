module

public import P.Framework.SubmoduleSystems.CAT0Geometry.Isometry
public import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework
namespace L2Point
open ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem valueNonneg_34 (F G : L2Point L) (r : ℝ) : 0 ≤ shiftedRelativeRank F G r := relNonneg _ _

theorem antitoneInProof_3 (F G : L2Point L) : Antitone (shiftedRelativeRank F G) :=
  fun _ _ h => relBound _ (G.monotoneGtShift h)

theorem distEqSubmodule (F G : L2Point L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (shiftedRelativeRank F G r + shiftedRelativeRank G F r) := by
  rw [distEqIoi, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (valueNonneg_34 F G r) (valueNonneg_34 G F r)))]

theorem monotoneGtShift_2 {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a) :
    Monotone fun s => ShiftLattice.shift s a := fun s t h => by
  simpa [← ShiftLattice.shift_add] using (ShiftLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem integrableOnGtRel_2 (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftLattice.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftLattice.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    relBound x (monotoneGtShift_2 ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (relNonneg _ _)).trans_le (h r))

theorem shiftBound (F G : L2Point L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ ShiftLattice.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem shiftBound_2 (F G : L2Point L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ ShiftLattice.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def degreeOfLeN (F G : L2Point L) : L2Point L where
  pt := F.pt ⊓ G.pt
  chain := shiftBound F G
  integrableOn_rel_pt_shift_base := integrableOnGtRel_2 _ ShiftLattice.base_le_shift F.integrableOn_rel_pt_shift_base fun _ => relBound_3 inf_le_left _
  integrableOn_rel_base_shift_pt := integrableOnGtRel_2 _ (shiftBound F G) (Integrable.add F.integrableOn_rel_base_shift_pt G.integrableOn_rel_base_shift_pt) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (relBound_14 _ _ _)

def submoduleEqTop (F G : L2Point L) : L2Point L where
  pt := F.pt ⊔ G.pt
  chain := shiftBound_2 F G
  integrableOn_rel_pt_shift_base := integrableOnGtRel_2 _ ShiftLattice.base_le_shift (Integrable.add F.integrableOn_rel_pt_shift_base G.integrableOn_rel_pt_shift_base)
    fun _ => relBound_13 _ _ _
  integrableOn_rel_base_shift_pt := integrableOnGtRel_2 _ (shiftBound_2 F G) F.integrableOn_rel_base_shift_pt
    fun r => relBound _ ((ShiftLattice.shift r).monotone le_sup_left)

@[simp] theorem orderIsoEq (F G : L2Point L) : (F.degreeOfLeN G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem orderIsoEq_2 (F G : L2Point L) : (F.submoduleEqTop G).pt = F.pt ⊔ G.pt := rfl

private theorem addBound_556 (H A B : L2Point L) (r : ℝ) :
    shiftedRelativeRank H (A.submoduleEqTop B) r + shiftedRelativeRank (A.submoduleEqTop B) H r + (shiftedRelativeRank H (A.degreeOfLeN B) r + shiftedRelativeRank (A.degreeOfLeN B) H r) ≤
      shiftedRelativeRank H A r + shiftedRelativeRank A H r + (shiftedRelativeRank H B r + shiftedRelativeRank B H r) := by
  simp only [shiftedRelativeRank, rel, orderIsoEq_2, orderIsoEq, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (ShiftLattice.shift r H.pt)]
  linarith [addBound_41 H.pt (ShiftLattice.shift r A.pt) (ShiftLattice.shift r B.pt),
    addBound_41 (ShiftLattice.shift r H.pt) A.pt B.pt, RealValuedLattice.val_sup_add_val_inf A.pt B.pt]

private theorem integrableOnGtIoi_13 (F G : L2Point L) :
    IntegrableOn (fun r => shiftedRelativeRank F G r + shiftedRelativeRank G F r) (Ioi 0) :=
  Integrable.add (integrableOnIoi F G) (integrableOnIoi G F)

theorem distBound_131 (H A B : L2Point L) :
    dist H (A.submoduleEqTop B) ^ 2 + dist H (A.degreeOfLeN B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [distEqSubmodule, ← mul_add]
  rw [← integral_add (integrableOnGtIoi_13 H _) (integrableOnGtIoi_13 H _),
    ← integral_add (integrableOnGtIoi_13 H _) (integrableOnGtIoi_13 H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((integrableOnGtIoi_13 H _).add
    (integrableOnGtIoi_13 H _)) ((integrableOnGtIoi_13 H _).add (integrableOnGtIoi_13 H _))
    measurableSet_Ioi fun r _ => addBound_556 H A B r) zero_le_two

theorem relLeRank (F : L2Point L) (s t : ℝ) :
    rel (ShiftLattice.shift s F.pt) (ShiftLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (relEqZero (F.monotoneGtShift h)).trans_le (mul_nonneg (abs_nonneg _) ShiftLattice.rankNonneg)
  · rw [rel, inf_eq_right.2 (F.monotoneGtShift h), ShiftLattice.val_shift, ShiftLattice.val_shift,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem distLeRank_2 (F G : L2Point L) (s t : ℝ) :
    dist ((F.shift s).degreeOfLeN G) ((F.shift t).degreeOfLeN G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).degreeOfLeN G).pt ≤ ShiftLattice.shift |s - t| ((F.shift t).degreeOfLeN G).pt := fun s t => by
    simpa [← ShiftLattice.shift_add] using inf_le_inf (F.monotoneGtShift
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact distLeRank (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem continuousGtShift (F G : L2Point L) : Continuous fun s => (F.shift s).degreeOfLeN G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (distLeRank_2 F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem ioiIdentity_18 (F G : L2Point L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), shiftedRelativeRank G (F.shift s) r = ∫ u in Ioi s, shiftedRelativeRank G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, shiftedRelativeRank, ← ShiftLattice.shift_add]

theorem tendstoGtShift (F G : L2Point L) : Tendsto (fun s => (F.shift s).degreeOfLeN G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := shiftedRelativeRank G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrableOnIoi G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← ioiIdentity_18 F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((distEqSubmodule _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrableOnGtIoi_13 _ _)
    (integrableOnIoi _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := relBound_14 G.pt (ShiftLattice.shift r (F.shift s).pt) (ShiftLattice.shift r G.pt)
  rw [relEqZero (G.chain r hr.le)] at h
  simp only [shiftedRelativeRank, orderIsoEq, OrderIso.map_inf, relEqZero (inf_le_right.trans (G.chain r hr.le))]
  linarith

end L2Point
end ArithmeticProofFramework
