module

public import P.Framework.SubmoduleSystems.L2Filtrations.L2Filtration
import P.Framework.SubmoduleSystems.L2Filtrations.ComapAlgebraMap
import P.Framework.SubmoduleSystems.L2Filtrations.AEqTop

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace ArithmeticProofFramework.IntegrableSqMeasureTheory
open RealValuedLattice CompleteRankLattice
variable {L : Type*} [CompleteRankLattice L]

theorem antitoneGtStep (S : L) (x : L2Filtration L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => RealValuedLattice.strictMonotoneLe (inf_le_inf_left S (x.anti h))

theorem stepStrictBound_3 (x : L2Filtration L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := CompleteRankLattice.tendstoGtAtTop_6 (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem continuousWithinAtGtStep (S : L) (x : L2Filtration L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, hvImpl⟩ := stepStrictBound_3 x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := RealValuedLattice.subLeAdd S (x.anti (mem_Iic.1 hc))
  have h3 := RealValuedLattice.strictMonotoneLe (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [antitoneGtStep S x (mem_Iic.1 hc)]

theorem tendstoGtStep_14 (S : L) (x : L2Filtration L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := CompleteRankLattice.tendstoGtAtTop_6 (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), CompleteRankLattice.val_bot] at h

theorem tendstoGtStep_13 (S : L) (x : L2Filtration L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := CompleteRankLattice.isLUBGt
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← CompleteRankLattice.infLeInfLeftRelBoundEq x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (antitoneGtStep S x) hl.bddAbove

theorem isFiniteMeasureEqStep (x : L2Filtration L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := RealValuedLattice.subLeAdd T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine isFiniteMeasureIdentity (M := val S) anti
    (fun a => (continuousWithinAtGtStep S x a).sub (continuousWithinAtGtStep T x a))
    (by simpa using (tendstoGtStep_14 S x).sub (tendstoGtStep_14 T x)) fun a => ?_
  linarith [CompleteRankLattice.padicValRatNonneg (T ⊓ x.step a), RealValuedLattice.strictMonotoneLe (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : L2Filtration L) (S : L) : Measure ℝ := (isFiniteMeasureEqStep x (bot_le : ⊥ ≤ S)).choose

instance (x : L2Filtration L) (S : L) : IsFiniteMeasure (slice x S) :=
  (isFiniteMeasureEqStep x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem sliceEqStep (x : L2Filtration L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (isFiniteMeasureEqStep x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, CompleteRankLattice.val_bot, sub_zero] at this

private theorem sliceEqENNReal_2 (x : L2Filtration L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← sliceEqStep, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem sliceBound (x : L2Filtration L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, hTsupportEqBallSubsetBall⟩ := isFiniteMeasureEqStep x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, sliceEqStep, hTsupportEqBallSubsetBall]
  ring

theorem sliceEqENNReal (x : L2Filtration L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [sliceEqENNReal_2] using ENNReal.tendsto_ofReal (tendstoGtStep_13 S x)

theorem univEqENNReal (x y : L2Filtration L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := tendstoGtStep_13 ⊤ y
  have zero := tendstoGtStep_14 ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, hPowEqMatrix⟩ := iciBound (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => sliceBound x le_top) (fun _ _ h => sliceBound x (y.anti h))
    (fun t ht => (sliceEqENNReal x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [sliceEqENNReal] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [sliceEqENNReal] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := hPowEqMatrix (Ici a) measurableSet_Ici b
  simp only [sliceEqENNReal_2, inf_comm (y.step _)] at h1 h2
  have hc := (continuousWithinAtGtStep (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (CompleteRankLattice.padicValRatNonneg _)]

end ArithmeticProofFramework.IntegrableSqMeasureTheory
