module

public import P.Framework.SubmoduleSystems.CAT0Geometry.SubmoduleEqTop
import P.Framework.SubmoduleSystems.CAT0Geometry.AddBound2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L]

theorem shiftIdentity_24 (s : ℝ) (a b : L) : rankDistance (ShiftLattice.shift s a) (ShiftLattice.shift s b) = rankDistance a b := by
  simp only [relIdentity_2, relIdentity_14]

theorem relLeAdd_2 (a a' b b' : L) : |rel a b - rel a' b'| ≤ rankDistance a a' + rankDistance b b' := by
  rw [relIdentity_2, relIdentity_2, abs_le]
  constructor <;> linarith [relBound_2 a a' b, relBound_2 a' b' b, relBound_2 a' a b',
    relBound_2 a b b', relNonneg a a', relNonneg a' a, relNonneg b b', relNonneg b' b]

private theorem integrableOnBound {A : ℕ → L2Point L} {a : L}
    (lim : Tendsto (fun n => rankDistance (A n).pt a) atTop (𝓝 0))
    (H : L2Point L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) :
    IntegrableOn (fun r => rel H.pt (shift r a) + rel a (shift r H.pt)) (Ioi 0) ∧
      ∫ r in Ioi 0, (rel H.pt (shift r a) + rel a (shift r H.pt)) ≤ c / 2 := by
  have key : ∀ n r, ‖(L2Point.shiftedRelativeRank H (A n) r + L2Point.shiftedRelativeRank (A n) H r) -
      (rel H.pt (shift r a) + rel a (shift r H.pt))‖ ≤ 2 * rankDistance (A n).pt a := fun n r => by
    have h1 := relLeAdd_2 H.pt H.pt (shift r (A n).pt) (shift r a)
    have h2 := relLeAdd_2 (A n).pt a (shift r H.pt) (shift r H.pt)
    simp only [valueEqZero_30, shiftIdentity_24, zero_add, add_zero] at h1 h2
    rw [Real.norm_eq_abs, L2Point.shiftedRelativeRank, L2Point.shiftedRelativeRank, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine integrableLeC (μ := volume.restrict (Ioi 0))
    (f := fun n r => L2Point.shiftedRelativeRank H (A n) r + L2Point.shiftedRelativeRank (A n) H r)
    (fun n => (L2Point.integrableOnIoi _ _).add (L2Point.integrableOnIoi _ _))
    (fun n r => add_nonneg (L2Point.valueNonneg_34 _ _ _) (L2Point.valueNonneg_34 _ _ _))
    (fun r => tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero (fun n => norm_nonneg _) (key · r) (by simpa using lim.const_mul 2)))
    (hc.mono fun n hn => ?_)
  rw [L2Point.distEqSubmodule] at hn
  linarith

theorem distLeC {A : ℕ → L2Point L} {B : L2Point L}
    (lim : Tendsto (fun n => rankDistance (A n).pt B.pt) atTop (𝓝 0))
    (H : L2Point L) {c : ℝ} (hc : ∀ᶠ n in atTop, dist H (A n) ^ 2 ≤ c) : dist H B ^ 2 ≤ c := by
  simp only [L2Point.distEqSubmodule, L2Point.shiftedRelativeRank]
  linarith [(integrableOnBound lim H hc).2]

theorem aIdentity_70 {A : ℕ → L2Point L} {a : L}
    (lim : Tendsto (fun n => rankDistance (A n).pt a) atTop (𝓝 0))
    {c : ℝ} (hc : ∀ᶠ n in atTop, dist o (A n) ^ 2 ≤ c) : ∃ B : L2Point L, B.pt = a := by
  have ha : ∀ s, 0 ≤ s → a ≤ shift s a := fun s hs =>
    RealValuedLattice.xLeY_2 (a := fun n => (A n).pt) (b := fun n => shift s (A n).pt)
      lim (by simpa only [shiftIdentity_24] using lim) (Eventually.of_forall fun n => (A n).chain s hs)
  obtain ⟨hg, -⟩ := integrableOnBound lim o hc
  refine ⟨⟨a, ha, ?_, ?_⟩, rfl⟩
  · exact L2Point.integrableOnGtRel_2 a ShiftLattice.base_le_shift hg
      fun r => le_add_of_nonneg_left (RealValuedLattice.relNonneg _ _)
  · exact L2Point.integrableOnGtRel_2 ShiftLattice.base ha hg
      fun r => le_add_of_nonneg_right (RealValuedLattice.relNonneg _ _)

theorem instCompleteSpaceSub : CompleteSpace (L2Point L) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨b, hb⟩ := RealValuedLattice.existsLimSig (fun n => (u n).pt) fun ε hε => by
    obtain ⟨k, hk⟩ := Metric.cauchySeq_iff.1 hu (ε / (√(rank L) + 1)) (by positivity)
    refine ⟨k, fun m hm n hn => (L2Point.rankBound _ _).trans_lt ?_⟩
    have := hk m hm n hn
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨R, -, hR⟩ := cauchySeq_bdd hu
  obtain ⟨B, hB⟩ := aIdentity_70 (c := (dist o (u 0) + R) ^ 2) hb
    (Eventually.of_forall fun n => by
      gcongr
      linarith [dist_triangle o (u 0) (u n), hR 0 n])
  subst hB
  refine ⟨B, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hu (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h := distLeC hb (u n) (c := (ε / 2) ^ 2)
    (eventually_atTop.2 ⟨M, fun m hm => by gcongr; exact (hM n hn m hm).le⟩)
  nlinarith [dist_nonneg (x := u n) (y := B)]

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
