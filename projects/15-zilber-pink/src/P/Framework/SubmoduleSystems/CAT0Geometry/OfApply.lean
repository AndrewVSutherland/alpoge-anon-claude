module

public import P.Framework.SubmoduleSystems.CAT0Geometry.SubmoduleEqTop
import P.Framework.SubmoduleSystems.CAT0Geometry.AddBound2

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
open L2Point ShiftLattice RealValuedLattice
variable {L : Type*} [Lattice L] [ShiftLattice L] (F G H : L2Point L)

def oneLeValuation (β γ : ℝ) : L2Point L := (F.shift β).degreeOfLeN (G.shift γ)
def term (τ s : ℝ) : L2Point L := oneLeValuation F G (τ * s) (-(1 - τ) * s)
def of_applyInProof (τ a δ : ℝ) : ℕ → L2Point L
  | 0 => term F G τ a
  | k + 1 => (of_applyInProof τ a δ k).submoduleEqTop (term F G τ (a + (k + 1) * δ))
def aevalEqRange (s : ℝ) : ℝ := ((F.shift s).degreeOfLeN G).integralIdentity
def contDiffAtIdentity (τ s : ℝ) : ℝ :=
  dist H ((F.shift s).degreeOfLeN G) ^ 2 - 2 * (1 - τ) * (s * aevalEqRange F G s - ∫ r in (0:ℝ)..s, aevalEqRange F G r)

theorem expLeRange_2 (β γ : ℝ) :
    (oneLeValuation F G β γ).pt = ShiftLattice.shift β F.pt ⊓ ShiftLattice.shift γ G.pt := rfl

theorem shiftIdentity_15 (β γ : ℝ) : oneLeValuation F G β γ = ((F.shift (β - γ)).degreeOfLeN G).shift γ := by
  ext1
  rw [expLeRange_2, shiftIdentity_2, orderIsoEq, shiftIdentity_2, OrderIso.map_inf, ← ShiftLattice.shift_add, add_sub_cancel]

theorem distIdentity_117 (β γ : ℝ) : dist H (oneLeValuation F G β γ) ^ 2 = dist H ((F.shift (β - γ)).degreeOfLeN G) ^ 2 +
    2 * γ * (aevalEqRange F G (β - γ) - H.integralIdentity) + γ ^ 2 * rank L := by
  rw [shiftIdentity_15, dist_comm, L2Point.distIdentity_43, dist_comm]
  rfl

theorem distIdentity_119 (τ s : ℝ) : dist H (term F G τ s) ^ 2 = dist H ((F.shift s).degreeOfLeN G) ^ 2 -
    2 * (1 - τ) * s * (aevalEqRange F G s - H.integralIdentity) + ((1 - τ) * s) ^ 2 * rank L := by
  rw [term, distIdentity_117, show τ * s - -(1 - τ) * s = s by ring]
  ring

theorem iocIdentity (s : ℝ) : aevalEqRange F G s = G.integralIdentity - shiftedRelativeRank G F s := by
  unfold aevalEqRange L2Point.integralIdentity L2Point.shiftedRelativeRank RealValuedLattice.rel
  rw [orderIsoEq, shiftIdentity_2, inf_comm]
  ring

theorem shiftIdentity_22 (r : ℝ) : (F.shift (-r)).degreeOfLeN G = ((G.shift r).degreeOfLeN F).shift (-r) := by
  ext1
  simp only [orderIsoEq, shiftIdentity_2, OrderIso.map_inf, ShiftLattice.shiftEqA_2, inf_comm]

theorem rankIdentity_6 (r : ℝ) : aevalEqRange F G (-r) = aevalEqRange G F r - r * rank L := by
  unfold aevalEqRange
  rw [shiftIdentity_22, L2Point.integralIdentityIdentity_9]
  ring

theorem monotoneInProof_40 : Monotone (aevalEqRange F G) := fun _ _ h =>
  RealValuedLattice.strictMonotoneLe (inf_le_inf_right _ (L2Point.monotoneGtShift F h))

theorem continuousInProof_30 : Continuous (aevalEqRange F G) :=
  L2Point.continuousIntegralIdentity.comp (L2Point.continuousGtShift F G)

private theorem continuousGtDist_2 : Continuous fun s => dist H ((F.shift s).degreeOfLeN G) :=
  continuous_const.dist (L2Point.continuousGtShift F G)

theorem continuousInProof_15 (τ : ℝ) : Continuous (contDiffAtIdentity F G H τ) := by
  have := intervalIntegral.continuous_primitive
    ((continuousInProof_30 F G).intervalIntegrable (μ := volume)) 0
  have := continuousGtDist_2 F G H
  have := continuousInProof_30 F G
  unfold contDiffAtIdentity
  fun_prop

theorem continuousGtDist (τ : ℝ) : Continuous fun s => dist H (term F G τ s) ^ 2 := by
  simp_rw [distIdentity_119]
  have := continuousGtDist_2 F G H
  have := continuousInProof_30 F G
  fun_prop

variable {τ : ℝ} (hτ : τ ∈ Icc (0:ℝ) 1)

theorem termLeOfApply (τ a δ : ℝ) {j k : ℕ} (h : j ≤ k) :
    (term F G τ (a + j * δ)).pt ≤ (of_applyInProof F G τ a δ k).pt := by
  induction k with
  | zero => simp [Nat.le_zero.mp h, of_applyInProof]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with h | rfl
    · exact (ih h).trans le_sup_left
    · simp [of_applyInProof]

theorem ofApplyLeENNReal {τ a δ : ℝ} {k : ℕ} {x : L} (h : ∀ j ≤ k, (term F G τ (a + j * δ)).pt ≤ x) :
    (of_applyInProof F G τ a δ k).pt ≤ x := by
  induction k with
  | zero => simpa [of_applyInProof] using h 0 le_rfl
  | succ k ih =>
    exact sup_le (ih fun j hj => h j (hj.trans k.le_succ)) (by exact_mod_cast h (k + 1) le_rfl)

include hτ

theorem ofApplyEqAdd (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    (of_applyInProof F G τ a δ k).degreeOfLeN (term F G τ (a + (k + 1) * δ)) =
      oneLeValuation F G (τ * (a + k * δ)) (-(1 - τ) * (a + (k + 1) * δ)) := by
  have h0 := hτ.1
  have h1 : 0 ≤ 1 - τ := sub_nonneg.mpr hτ.2
  ext1
  refine le_antisymm (le_inf (inf_le_left.trans (ofApplyLeENNReal F G fun j hj =>
    inf_le_left.trans (L2Point.monotoneGtShift F (by gcongr))))
      (inf_le_right.trans inf_le_right)) (le_inf ?_ ?_)
  · exact (inf_le_inf_left _ (L2Point.monotoneGtShift G (by nlinarith [mul_nonneg h1 hδ]))).trans
      (termLeOfApply F G τ a δ le_rfl)
  · exact inf_le_inf_right _ (L2Point.monotoneGtShift F (by nlinarith [mul_nonneg h0 hδ]))

theorem coeffLeCard (s : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) : dist H (term F G τ s) ^ 2 -
    dist H (oneLeValuation F G (τ * (s - δ)) (-(1 - τ) * s)) ^ 2 ≤
      contDiffAtIdentity F G H τ s - contDiffAtIdentity F G H τ (s - τ * δ) := by
  have hss : s - τ * δ ≤ s := by nlinarith [mul_nonneg hτ.1 hδ]
  have hc := continuousInProof_30 F G
  have hint : (s - (s - τ * δ)) * aevalEqRange F G (s - τ * δ) ≤
      (∫ r in (0:ℝ)..s, aevalEqRange F G r) - ∫ r in (0:ℝ)..(s - τ * δ), aevalEqRange F G r := by
    rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
    simpa using intervalIntegral.integral_mono_on (μ := volume)
      (f := fun _ => aevalEqRange F G (s - τ * δ)) hss
      intervalIntegrable_const (hc.intervalIntegrable _ _) (fun r hr => monotoneInProof_40 F G hr.1)
  rw [distIdentity_117, show τ * (s - δ) - -(1 - τ) * s = s - τ * δ by ring, distIdentity_119]
  unfold contDiffAtIdentity
  nlinarith [mul_le_mul_of_nonneg_left hint (sub_nonneg.mpr hτ.2)]

theorem distBound_155 (a : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) :
    dist H (of_applyInProof F G τ a δ k) ^ 2 ≤ dist H (term F G τ a) ^ 2 +
      ∑ j ∈ Finset.range k,
        (contDiffAtIdentity F G H τ (a + (j + 1) * δ) - contDiffAtIdentity F G H τ (a + (j + 1) * δ - τ * δ)) := by
  induction k with
  | zero => simp [of_applyInProof]
  | succ k ih =>
    have h := L2Point.distBound_131 H (of_applyInProof F G τ a δ k) (term F G τ (a + (k + 1) * δ))
    have := coeffLeCard F G H hτ (a + (k + 1) * δ) hδ
    rw [ofApplyEqAdd F G hτ a hδ k] at h
    rw [show a + ((k:ℝ) + 1) * δ - δ = a + k * δ by ring] at this
    rw [Finset.sum_range_succ, of_applyInProof]
    linarith

theorem relLeRank_2 (s t : ℝ) : rel (term F G τ s).pt (term F G τ t).pt ≤ |s - t| * rank L := by
  simp only [term, expLeRange_2]
  refine (relBound_14 _ _ _).trans ((add_le_add
    ((relBound_3 inf_le_left _).trans (L2Point.relLeRank F _ _))
    ((relBound_3 inf_le_right _).trans (L2Point.relLeRank G _ _))).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_neg, abs_of_nonneg hτ.1,
    abs_of_nonneg (sub_nonneg.mpr hτ.2)]
  linarith

omit hτ

theorem distIdentity_53 (τ c : ℝ) :
    dist H (term F G τ (-c)) ^ 2 + τ * (contDiffAtIdentity F G H τ c - contDiffAtIdentity F G H τ (-c)) =
    (1 - τ) * dist H ((G.shift c).degreeOfLeN F) ^ 2 + τ * dist H ((F.shift c).degreeOfLeN G) ^ 2 -
      τ * (1 - τ) * (2 * (((∫ r in (0:ℝ)..c, shiftedRelativeRank F G r) - c * shiftedRelativeRank F G c) +
        ((∫ r in (0:ℝ)..c, shiftedRelativeRank G F r) - c * shiftedRelativeRank G F c))) := by
  have e : ∀ (X Y : L2Point L) r, shiftedRelativeRank Y X r = Y.integralIdentity - aevalEqRange X Y r := fun X Y r => by
    rw [iocIdentity]; ring
  have hBoundedDegreeIdentity_2 : ∀ X Y : L2Point L,
      ∫ r in (0:ℝ)..c, shiftedRelativeRank Y X r = c * Y.integralIdentity - ∫ r in (0:ℝ)..c, aevalEqRange X Y r := fun X Y => by
    simp_rw [e X Y]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((continuousInProof_30 X Y).intervalIntegrable _ _)]
    simp
  have hInsertEqImage : ∫ r in (0:ℝ)..(-c), aevalEqRange F G r =
      -(∫ r in (0:ℝ)..c, aevalEqRange G F r) + rank L * c ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_neg (a := 0) (b := c) (fun r => aevalEqRange F G r)
    simp only [rankIdentity_6, neg_zero] at h
    rw [intervalIntegral.integral_sub ((continuousInProof_30 G F).intervalIntegrable _ _)
      ((continuous_mul_const _).intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, integral_id,
      intervalIntegral.integral_symm (0:ℝ) (-c)] at h
    linarith
  have hX : dist H ((F.shift (-c)).degreeOfLeN G) ^ 2 =
      dist H ((G.shift c).degreeOfLeN F) ^ 2 - 2 * c * (aevalEqRange G F c - H.integralIdentity) + c ^ 2 * rank L := by
    rw [shiftIdentity_22, dist_comm, L2Point.distIdentity_43, dist_comm]
    unfold aevalEqRange
    ring
  unfold contDiffAtIdentity
  rw [distIdentity_119, hX, rankIdentity_6, hInsertEqImage, hBoundedDegreeIdentity_2 F G, hBoundedDegreeIdentity_2 G F, e G F c, e F G c]
  ring

theorem tendstoGtLog_3 (τ : ℝ) :
    Tendsto (fun c => dist H (term F G τ (-c)) ^ 2 + τ * (contDiffAtIdentity F G H τ c - contDiffAtIdentity F G H τ (-c)))
      atTop (𝓝 ((1 - τ) * dist H F ^ 2 + τ * dist H G ^ 2 - τ * (1 - τ) * dist F G ^ 2)) := by
  simp_rw [distIdentity_53]
  have d (X Y : L2Point L) := ((tendsto_const_nhds (x := H)).dist (L2Point.tendstoGtShift X Y)).pow 2
  have i (X Y : L2Point L) := tendstoGtAtTop_34 (L2Point.antitoneInProof_3 X Y)
    (L2Point.valueNonneg_34 X Y) (L2Point.integrableOnIoi X Y)
  rw [L2Point.distEqSubmodule F G, integral_add (L2Point.integrableOnIoi F G) (L2Point.integrableOnIoi G F)]
  exact ((tendsto_const_nhds.mul (d G F)).add (tendsto_const_nhds.mul (d F G))).sub
    (tendsto_const_nhds.mul (tendsto_const_nhds.mul ((i F G).add (i G F))))

end ArithmeticProofFramework.LatticeIntegralIntervalSubLeftTheory
