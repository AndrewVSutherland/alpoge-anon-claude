module

public import P.Framework.SubmoduleSystems.L2Filtrations.DegIdentityTopIdentityGt
public import P.Framework.SubmoduleSystems.CAT0Geometry.UnivEqProj

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
open RadialMetricAction
variable {L : Type*} [CompleteRankLattice L]

theorem matrixBound_20 (x : L2Filtration L) (S T : L) :
    conePairing (ofLatticeElement S) x + conePairing (ofLatticeElement T) x ≤ conePairing (ofLatticeElement (S ⊔ T)) x + conePairing (ofLatticeElement (S ⊓ T)) x := by
  have i := fun U : L => integrableGtStep U x
  simp only [stepIdentity_3]
  rw [← integral_add (i S) (i T), ← integral_add (i _) (i _)]
  refine integral_mono ((i S).add (i T)) ((i _).add (i _)) fun a => ?_
  have h := RealValuedLattice.addBound_41 (x.step a) S T
  simp only [inf_comm (x.step a)] at h
  split_ifs <;> linarith [RealValuedLattice.val_sup_add_val_inf (L := L) S T]

theorem distIdentity_94 (S T : L) : dist (ofLatticeElement S) (ofLatticeElement T) = √(RealValuedLattice.rankDistance S T) := by
  rw [← distIdentity_19, Real.sqrt_sq dist_nonneg]

theorem matrixTopIdentity (S T : L) (x : L2Filtration L) :
    |conePairing (ofLatticeElement S) x - conePairing (ofLatticeElement T) x| ≤ radius x * √(RealValuedLattice.rankDistance S T) := by
  rw [matrixIdentity (ofLatticeElement S), matrixIdentity (ofLatticeElement T), ← distIdentity_94]
  exact matrixLeDist_2 x _ _

theorem matrixBound_49 (S : L) {x y : L2Filtration L} (h : x ≤ y) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement S) y := by
  rw [stepIdentity_3, stepIdentity_3]
  exact integral_mono (integrableGtStep S x) (integrableGtStep S y) fun a =>
    sub_le_sub_right (RealValuedLattice.strictMonotoneLe_2 (inf_le_inf_left S (h a))) _

theorem xEqY_7 {x y : L2Filtration L} (h : x ≤ y) (hm : y.firstMoment ≤ x.firstMoment) : x = y := by
  have key := fEqVolume (integrableGtStep ⊤ x) (integrableGtStep ⊤ y)
    (Eventually.of_forall fun a => sub_le_sub_right (RealValuedLattice.strictMonotoneLe_2 (inf_le_inf_left ⊤ (h a))) _)
    (by rwa [← stepIdentity_3, ← stepIdentity_3, topIdentity_3, topIdentity_3])
  exact L2Filtration.ext (funext fun a => RealValuedLattice.aEqB_3 (h a) (leAntisymmMonoEq
    (key.mono fun a ha => by simpa using ha) (tendstoGtStep x a)
    (tendstoGtStep y a)).ge)

private theorem sLeStep_7 (x : L2Filtration L) (S : L) : conePairing (ofLatticeElement S) x ≤ conePairing (ofLatticeElement (x.step 0)) x ∧
    (conePairing (ofLatticeElement (x.step 0)) x ≤ conePairing (ofLatticeElement S) x → S ≤ x.step 0) := by
  have hle : ∀ b, (val (S ⊓ x.step b) - if b ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step b) - if b ≤ 0 then val (x.step 0) else 0 := fun b => by
    split_ifs with hb
    · simp [inf_eq_left.2 (x.anti hb), RealValuedLattice.strictMonotoneLe_2 inf_le_left]
    · simp [inf_eq_right.2 (x.anti (not_le.1 hb).le), RealValuedLattice.strictMonotoneLe_2 inf_le_right]
  rw [stepIdentity_3, stepIdentity_3]
  refine ⟨integral_mono (integrableGtStep _ x) (integrableGtStep _ x) hle,
    fun h => ?_⟩
  have hae := fEqVolume (integrableGtStep S x) (integrableGtStep _ x)
    (Eventually.of_forall hle) h
  exact inf_eq_left.1 (RealValuedLattice.aEqB_3 inf_le_left (uLeV_2
    (hae.mono fun b hb hb0Impl => by simpa [hb0Impl.le, inf_eq_left.2 (x.anti hb0Impl.le)] using hb.ge)
    tendsto_const_nhds (tendstoGtStep_5 S x 0)))

theorem sLeStep_2 (x : L2Filtration L) (a : ℝ) (S : L) :
    conePairing (ofLatticeElement S) x - a * val S ≤ conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ∧
    (conePairing (ofLatticeElement (x.step a)) x - a * val (x.step a) ≤ conePairing (ofLatticeElement S) x - a * val S → S ≤ x.step a) := by
  simpa [matrixIdentity_26, matrixIdentityEq, sub_eq_add_neg] using sLeStep_7 (x.shift (-a)) S

theorem maxBound_4 {x y : L2Filtration L} (h : ∀ a, 0 ≤ conePairing (ofLatticeElement (x.step a)) y) (c : ℝ) :
    ∫ a, max (a - c) 0 ∂x.rankMeasure ≤ ∫ a, max (a - c) 0 ∂(x ⊞₂ y).rankMeasure := by
  have hc : Continuous fun a : ℝ => max (a - c) 0 := by fun_prop
  rw [measureIdentity_9, ← map_fst_jointRankMeasure x y,
    integral_map measurable_fst.aemeasurable hc.aestronglyMeasurable,
    integral_map (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 + p.2).aemeasurable
      hc.aestronglyMeasurable]
  have i1Impl : Integrable (fun p : ℝ × ℝ => max (p.1 - c) 0) (jointRankMeasure x y) :=
    ((integrableGt_2 x y).sub (integrable_const c)).pos_part
  have i2Impl : Integrable (fun p : ℝ × ℝ => if c ≤ p.1 then p.2 else 0) (jointRankMeasure x y) :=
    (integrableGtMeasure_2 x y).indicator (measurableSet_le measurable_const measurable_fst)
  calc ∫ p, max (p.1 - c) 0 ∂jointRankMeasure x y
      ≤ ∫ p, max (p.1 - c) 0 ∂jointRankMeasure x y + ∫ p, (if c ≤ p.1 then p.2 else 0) ∂jointRankMeasure x y :=
        le_add_of_nonneg_right (by rw [← matrixEqMeasure_2]; exact h c)
    _ = ∫ p, (max (p.1 - c) 0 + if c ≤ p.1 then p.2 else 0) ∂jointRankMeasure x y :=
        (integral_add i1Impl i2Impl).symm
    _ ≤ ∫ p, max (p.1 + p.2 - c) 0 ∂jointRankMeasure x y := integral_mono (i1Impl.add i2Impl)
        (((integrableGt_2 x y).add (integrableGtMeasure_2 x y)).sub (integrable_const c)).pos_part
        fun p => by grind

end ArithmeticProofFramework.L2Filtration.InfEqLeftStepTheory
