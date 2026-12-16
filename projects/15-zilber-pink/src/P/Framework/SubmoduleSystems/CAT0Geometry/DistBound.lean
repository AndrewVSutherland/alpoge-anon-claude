module

public import P.Framework.SubmoduleSystems.CAT0Geometry.MaxBound

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

private theorem strictMonotoneLe_3 {M : Type*} [Lattice M] [RealValuedLattice M] {a b : M} (h : a ≤ b) : val a ≤ val b :=
  RealValuedLattice.strict.monotone h

section shiftInProof_8
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)

include hvImpl in
private theorem stepBoundInProof_4 (S : L) (y : L2Filtration L) (b : ℝ) :
    val (S ⊓ y.step b) - (if b ≤ 0 then val S else 0) ≤
    val (f S ⊓ f (y.step b)) - if b ≤ 0 then val (f S) else 0 := by
  have := strictMonotoneLe_3 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ y.step b) ≤ _)
  split_ifs <;> linarith [hvImpl S, hvImpl (S ⊓ y.step b)]

private theorem measurableSndEq (y : L2Filtration L) : (mapRankPreserving f hvImpl ht y).firstMoment = y.firstMoment := by
  have htop : val (⊤ : L') = val (⊤ : L) := by rw [← ht, hvImpl]
  rw [← topIdentity_3, ← topIdentity_3, stepIdentity_3, stepIdentity_3]
  simp only [stepIdentity_2, top_inf_eq, hvImpl, htop]

private theorem matrixBound_204 (x y : L2Filtration L) (a : ℝ) :
    conePairing (ofLatticeElement (x.step a)) y - (if a ≤ 0 then y.firstMoment else 0) ≤
    conePairing (ofLatticeElement (f (x.step a))) (mapRankPreserving f hvImpl ht y) - if a ≤ 0 then (mapRankPreserving f hvImpl ht y).firstMoment else 0 := by
  have : conePairing (ofLatticeElement (x.step a)) y ≤ conePairing (ofLatticeElement (f (x.step a))) (mapRankPreserving f hvImpl ht y) := by
    rw [stepIdentity_3, stepIdentity_3]
    refine integral_mono (integrableGtStep _ _) (integrableGtStep _ _) fun b => ?_
    exact stepBoundInProof_4 f hvImpl _ y b
  rw [measurableSndEq]
  split_ifs <;> linarith

include hvImpl in
private theorem stepIdentity_105 (x : L2Filtration L) (a b : ℝ) :
    val (f (x.step a) ⊓ f (x.step b)) = val (x.step a ⊓ x.step b) := by
  rcases le_total a b with h | h <;> simp [x.anti h, f.mono (x.anti h), hvImpl]

theorem matrixIdentity_18 (x y : L2Filtration L) :
    conePairing x y ≤ conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ∧ radius (mapRankPreserving f hvImpl ht x) = radius x := by
  refine ⟨?_, ?_⟩
  · rw [integrableEqStep x y, integrableEqStep (mapRankPreserving f hvImpl ht x)]
    refine integral_mono (integrableGtStep_2 _ _) (integrableGtStep_2 _ _) fun a => ?_
    exact matrixBound_204 f hvImpl ht x y a
  · have hself : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht x) = conePairing x x := by
      rw [integrableEqStep, integrableEqStep x x]
      simp only [stepIdentity_3, stepIdentity_2, measurableSndEq, stepIdentity_105 f hvImpl x, hvImpl]
    simpa [matrixEqPow, valueNonneg] using hself

private theorem stepIdentity_66 {S : L} {y : L2Filtration L}
    (h : conePairing (ofLatticeElement (f S)) (mapRankPreserving f hvImpl ht y) ≤ conePairing (ofLatticeElement S) y) (b : ℝ) :
    val (S ⊓ y.step b) = val (f S ⊓ f (y.step b)) := by
  rw [stepIdentity_3, stepIdentity_3] at h
  have hae := fEqVolume (integrableGtStep S y)
    (integrableGtStep (f S) (mapRankPreserving f hvImpl ht y))
    (Eventually.of_forall fun b => stepBoundInProof_4 f hvImpl S y b) h
  have hVolumeMeasure : (fun b => val (S ⊓ y.step b)) =ᵐ[volume]
      fun b => val (f S ⊓ (mapRankPreserving f hvImpl ht y).step b) := by
    filter_upwards [hae] with c hc
    rw [hvImpl] at hc
    split_ifs at hc <;> linarith
  exact leAntisymmMonoEq hVolumeMeasure (tendstoGtStep_5 S y b)
    (tendstoGtStep_5 (f S) (mapRankPreserving f hvImpl ht y) b)

theorem distEq {x y : L2Filtration L} (h : conePairing (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) ≤ conePairing x y) :
    jointRankMeasure (mapRankPreserving f hvImpl ht x) (mapRankPreserving f hvImpl ht y) = jointRankMeasure x y := by
  rw [integrableEqStep x y, integrableEqStep (mapRankPreserving f hvImpl ht x)] at h
  have hae := fEqVolume (integrableGtStep_2 x y) (integrableGtStep_2 _ _)
    (Eventually.of_forall fun a => by simpa only [stepIdentity_2] using matrixBound_204 f hvImpl ht x y a) h
  have hVolumeMeasure : (fun a => conePairing (ofLatticeElement (x.step a)) y) =ᵐ[volume]
      fun a => conePairing (ofLatticeElement ((mapRankPreserving f hvImpl ht x).step a)) (mapRankPreserving f hvImpl ht y) := by
    filter_upwards [hae] with a ha
    rw [measurableSndEq] at ha
    split_ifs at ha <;> linarith
  refine (measureIdentity x y fun a b => ?_).symm
  rw [jointRankMeasure_Ici_prod_Ici]
  exact (stepIdentity_66 f hvImpl ht (leAntisymmMonoEq hVolumeMeasure (tendstoGtStep_7 x y a)
    (tendstoGtStep_7 _ _ a)).ge b).symm

variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi in
theorem rangeEqStep_2 : range (mapRankPreserving f hvImpl ht) = {y | ∀ a, y.step a ∈ range f} := by
  refine Set.ext fun y => ⟨fun ⟨x, hx⟩ a => ⟨x.step a, by rw [← hx, stepIdentity_2]⟩, fun hy => ?_⟩
  choose g hg using hy
  have hvalImpl : ∀ a, val (g a) = val (y.step a) := fun a => by rw [← hg, hvImpl]
  have anti : Antitone g := fun a b hab => inf_eq_left.1 <| RealValuedLattice.aEqB_3 inf_le_left
    (by rw [hvalImpl, ← hvImpl (g b ⊓ g a), hi, hg, hg, inf_eq_left.2 (y.anti hab)])
  have hENNRealGt : totalRank L = totalRank L' := by rw [totalRank, totalRank, ← ht, hvImpl]
  refine ⟨L2Filtration.ofIsL2Filtration g ⟨anti, fun a => ?_, ?_, ?_, ?_, ?_⟩, L2Filtration.ext (funext hg)⟩
  · refine RealValuedLattice.aEqB_3 (le_iInf₂ fun b hb => anti hb.le) ?_
    rw [hvalImpl]
    exact ge_of_tendsto (tendstoGtStep y a)
      (eventually_nhdsWithin_of_forall fun b hb => hvalImpl b ▸ strictMonotoneLe_3 (iInf₂_le b hb))
  · refine CompleteRankLattice.aEqTop (hENNRealGt ▸ le_of_tendsto (tendstoGtStep_4 y) (.of_forall fun n => ?_))
    exact hvalImpl (-n) ▸ strictMonotoneLe_3 (le_iSup g _)
  · have hlim := CompleteRankLattice.tendstoGtAtTop_6 y.anti
    rw [y.bot, CompleteRankLattice.val_bot] at hlim
    exact CompleteRankLattice.aEqBot <|
      ge_of_tendsto hlim (.of_forall fun c => hvalImpl c ▸ strictMonotoneLe_3 (iInf_le g c))
  · simpa only [hvalImpl] using y.integrableOn_Ioi_mul_val
  · simpa only [hvalImpl, hENNRealGt] using y.integrableOn_Iio_mul_sub_val
end shiftInProof_8

section iInfSubtype
variable {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (C : ℝ)
  (hvImpl : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)

include hvImpl in
private theorem relBound_5 (S T : L) : RealValuedLattice.rel (f S) (f T) ≤ C * RealValuedLattice.rel S T := by
  unfold RealValuedLattice.rel
  linarith [strictMonotoneLe_3 (le_inf (f.mono inf_le_left) (f.mono inf_le_right) : f (S ⊓ T) ≤ _),
    hvImpl S (S ⊓ T) inf_le_left]

private theorem mulBoundInProof_221 (x y : L2Filtration L) {r : ℝ} (hr : 0 ≤ r) :
    integratedRelativeRank (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) r ≤ C * integratedRelativeRank x y r := by
  unfold integratedRelativeRank
  rw [← integral_const_mul]
  exact integral_mono (L2Filtration.integrableGtRel _ _ r hr) ((L2Filtration.integrableGtRel x y r hr).const_mul C)
    fun a => relBound_5 f C hvImpl (x.step a) (y.step (a - r))

theorem distBound_67 (x y : L2Filtration L) :
    dist (stepStepGt f C hvImpl ht hb x) (stepStepGt f C hvImpl ht hb y) ≤ √C * dist x y := by
  have hI0 : 0 ≤ ∫ r in Ioi (0:ℝ), (integratedRelativeRank x y r + integratedRelativeRank y x r) :=
    setIntegral_nonneg measurableSet_Ioi fun r _ =>
      add_nonneg (integral_nonneg fun _ => RealValuedLattice.relNonneg _ _)
        (integral_nonneg fun _ => RealValuedLattice.relNonneg _ _)
  rw [distEqIoi, distEqIoi, ← Real.sqrt_mul' C (by positivity), mul_left_comm C,
    ← integral_const_mul C]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (setIntegral_mono_on
    ((integrableOnIoi _ _).add (integrableOnIoi _ _))
    (((integrableOnIoi x y).add (integrableOnIoi y x)).const_mul C) measurableSet_Ioi
    fun r hr => ?_) zero_le_two)
  linarith [mulBoundInProof_221 f C hvImpl ht hb x y hr.le, mulBoundInProof_221 f C hvImpl ht hb y x hr.le]

end iInfSubtype

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
