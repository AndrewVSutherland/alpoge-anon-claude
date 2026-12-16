module
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.ExactModel
public import P.RationalPointApproximation.FamilyResidueBounds.FoundationsLemmas
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction

variable {A : ArithmeticGaussianGeometry}

abbrev NumberFieldAlgebraMapCondition (d : ArakelovDegree A) (C : ℝ) : Prop := d.NumberFieldAlgebraMapCondition C

structure IsRat (d : ArakelovDegree A) (y : A.M.F) (R B : ℝ) : Prop where
  fin : A.IsFiniteStepGenerated y
  mean : y.firstMoment = 0
  range : StepCondition y R
  ht : d.D y ≤ B

theorem isDense_3 (A : ArithmeticGaussianGeometry) : A.toGaussianGeometry.IsDense :=
  ⟨fun ι _ => Set.eq_univ_of_forall fun S ε hε => A.dense ι S ε hε,
    ⟨2, by norm_num, by norm_num⟩⟩

instance : A.toGaussianGeometry.IsDense := isDense_3 A

theorem subEqOne (A : ArithmeticGaussianGeometry) : totalRank (A.M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans A.mass

theorem resIdentity_7 (P) (g : mixedRenamingGroup) (y : A.M.F) : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y :=
  ArithmeticGaussianGeometry.resIdentity_5 P g y

theorem resIdentity_2 (P) (y : A.M.F) : (A.reduceFiltration P y).firstMoment = y.firstMoment ∧ radius (A.reduceFiltration P y) = radius y :=
  ⟨ArithmeticGaussianGeometry.resIdentity_2 P y, ArithmeticGaussianGeometry.resIdentity_3 P y⟩

theorem distBound_3 (P) (y z : A.M.F) : dist (A.reduceFiltration P y) (A.reduceFiltration P z) ≤ dist y z := by
  simpa using (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul y z

theorem stepConditionRes (P) {y : A.M.F} {δ R : ℝ} :
    (StepCondition y R → StepCondition (A.reduceFiltration P y) R) ∧ (StepStepConditionCondition y δ R → StepStepConditionCondition (A.reduceFiltration P y) δ R) :=
  stepCondition_6 (A.red P) (A.rank_red P) (A.redEqTop_2 P)

theorem resIdentity_4 (P) {Γ : Type} {Z : MixedSampleSpace → Γ} (h : Loc Z) :
    A.reduceFiltration P (entropyFiltration A.toGaussianGeometry Z) = entropyFiltration (A.res P) Z :=
  ArithmeticGaussianGeometry.resIdentity_18 P (setoidKer h)

theorem resIdentity_14 (P) (I : Finset MixedAlphabetIndex) : A.reduceFiltration P (negCoordinateFiltration A.toGaussianGeometry I) = negCoordinateFiltration (A.res P) I :=
  ArithmeticGaussianGeometry.resIdentity_18 P (submoduleCondition I)

theorem existsImpSubsetRfl {y : A.M.F} (h : A.IsFiniteStepGenerated y) : ∃ I, RenamingDisjointCondition I y := by
  obtain ⟨I, hI⟩ := h.existsElimInrSubring
  refine ⟨I, fun g I' hg hd => L2Filtration.ext (funext fun a => ?_)⟩
  exact SubmoduleSystem.Hom.appIdentity_15 _ (ψ := SubmoduleSystem.Hom.idImpl _)
    (fun U hU => actEqU hg hd.symm hU) (hI I le_rfl a)

theorem matrixCondition_2 {y : A.M.F} (h : y.firstMoment = 0) : IsPolarToInvariants y := fun p hp => by
  have e := L2Filtration.matrixIdentity_23 (subEqOne A) y p
  rw [A.valueEqZero_97 p hp, matrixEqZero, h, zero_mul] at e
  linarith

variable {d : ArakelovDegree A} {C : ℝ}
private theorem natAbsIdentity_5 (y : A.M.F) (c : ℝ) : d.D (y.shift c) = d.D y := by
  simpa using d.natAbsEqMul_2 1 c y

private theorem distBound_311 (w y : A.M.F) (hy : y.firstMoment = 0) : |w.firstMoment| ≤ dist w y := by
  have e := L2Filtration.distIdentity_12 (subEqOne A) w y
  rw [hy, sub_zero] at e
  exact abs_le.2 (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (dist w.shiftByNegFirstMoment y.shiftByNegFirstMoment)]) dist_nonneg)

namespace IsRat
variable {y : A.M.F} {R B : ℝ}
theorem mono (h : IsRat d y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : IsRat d y R' B' :=
  ⟨h.fin, h.mean, h.range.mono hR, h.ht.trans hB⟩

theorem aevalIff (hA : NumberFieldAlgebraMapCondition d C) : IsRat d 0 0 0 := by
  have e := L2Filtration.mulIdentity_2 0 (0 : A.M.F)
  rw [RadialMetricAction.zero_smul'] at e
  refine ⟨ArithmeticGaussianGeometry.IsFiniteStepGenerated.aevalIff, by simpa using e, ⟨?_, fun a ha => ?_⟩, d.depEqOne.le⟩ <;>
    simp [L2Filtration.stepEqBot, *]

theorem g (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) (g : mixedRenamingGroup) : IsRat d (g • y) R B :=
  ⟨h.fin.valuationStrictBound g, (A.toGaussianGeometry.subgroupEquivMatrixEq g y).trans h.mean,
    (stepCondition_3 (δ := 0) g).1 h.range, (d.actNatAbsEq g h.fin).trans_le h.ht⟩

theorem smul (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) (c : ℝ≥0) :
    IsRat d (c • y) (c * R) (c * B) := by
  refine ⟨h.fin.smul c, by rw [L2Filtration.mulIdentity_2, h.mean, mul_zero], h.range.smul c, ?_⟩
  simpa using mul_le_mul_of_nonneg_left h.ht c.2 |>.trans_eq' (d.natAbsEqMul_2 c 0 y).symm

theorem isMaximalIffAlgebraMap (hA : NumberFieldAlgebraMapCondition d C) (h : A.IsFiniteStepGenerated y) (hR : StepCondition y R) :
    IsRat d y.shiftByNegFirstMoment (R + |y.firstMoment|) (d.D y) :=
  ⟨h.natAbsInProof _, L2Filtration.valueEqZero_13 (subEqOne A) y,
    by have e := hR.natAbsInProof (-y.firstMoment); rwa [abs_neg] at e, (natAbsIdentity_5 y _).le⟩

theorem inlConditionLeDist (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) (a : ℝ≥0) :
    IsRat d (y.truncate a).shiftByNegFirstMoment (a + |(y.truncate a).firstMoment|) B :=
  ⟨(h.fin.inlConditionLeDist a).natAbsInProof _, L2Filtration.valueEqZero_13 (subEqOne A) _,
    by have e := (stepCondition_2 a y).natAbsInProof (-(y.truncate a).firstMoment); rwa [abs_neg] at e,
    (natAbsIdentity_5 _ _).trans_le ((d.negLeNegIntegralMonoLe h.fin a).trans h.ht)⟩

theorem inlBound (hA : NumberFieldAlgebraMapCondition d C) (h : IsRat d y R B) {δ R' : ℝ} (hδ : 0 < δ)
    (hR : R + 2 * δ ≤ R') :
    ∃ w, A.IsFiniteStepGenerated w ∧ StepStepConditionCondition w δ R' ∧ d.D w ≤ B ∧ dist w y ≤ 2 * δ ∧
      |w.firstMoment| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hD⟩ := d.mulIdentity_24 h.fin hδ
  have hm := subEqOne A
  have st : ∀ a, ((y.discretize δ θ hδ).shift (-θ)).step a =
    y.step (θ + δ * ⌈a / δ⌉) := by simp
  have hl := Int.ceil_lt_add_one (-R' / δ)
  rw [← sub_lt_iff_lt_add, lt_div_iff₀ hδ] at hl
  have d₁ := L2Filtration.distIdentity_14 hm (y.discretize δ θ hδ) (-θ)
  have d₂ := L2Filtration.distLeMul (θ := θ) hδ y
  rw [hm, Real.sqrt_one, mul_one, dist_comm] at d₂
  rw [abs_neg, abs_of_nonneg hθ.1] at d₁
  have isOpenMemTarget := (dist_triangle _ _ y).trans (add_le_add d₁.le d₂)
  refine ⟨_, (h.fin.inlBound θ hδ).natAbsInProof _, ⟨fun a => ?_, ?_, fun a ha => ?_⟩,
    (natAbsIdentity_5 _ _).trans_le (hD.trans h.ht), by linarith [hθ.2],
    (distBound_311 _ y h.mean).trans (by linarith [hθ.2])⟩
  · rw [st, st, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  · exact (st _).trans (top_unique (h.range.1 ▸ y.anti (by linarith [hθ.2])))
  · have := Int.le_ceil (a / δ)
    rw [div_le_iff₀ hδ] at this
    exact (st a).trans (h.range.2 _ (by linarith [hθ.1]))

end IsRat
theorem stepIdentity_32 (hA : NumberFieldAlgebraMapCondition d C) {z : A.M.F} (h : A.IsFiniteStepGenerated z) {ϑ : ℝ} (hValuePos_4 : 0 < ϑ) {r : ℕ}
    (hz : StepStepConditionCondition z ϑ (r * ϑ)) :
    (∀ a, A.IsFiniteStepGenerated (L2Filtration.ofLatticeElement (z.step a))) ∧
    ϑ * ∑ v : Fin (2 * r), d.D (L2Filtration.ofLatticeElement (z.step (((v : ℕ) + 1 - r) * ϑ))) = d.D z := by
  refine ⟨fun a => ArithmeticGaussianGeometry.IsFiniteStepGenerated.adjoinEqTop (h.2 a), ?_⟩
  simp only [ArakelovDegree.degIdentity, Finset.sum_neg_distrib, mul_neg]
  rw [ArakelovDegree.D, (show StepLogCondition z ϑ (r * ϑ) from ⟨hz.1, hz.2⟩).stepEqIoc hValuePos_4 d.deg d.degEqZero
    d.degEqZero_2 le_rfl, neg_inj]
  congr 1
  refine Finset.sum_bij (fun v _ => ((v : ℕ) : ℤ) + 1 - r) (fun v _ => ?_) (fun v _ w _ e => ?_)
    (fun i hi => ?_) (fun v _ => by push_cast; ring_nf) <;> (try simp only [Finset.mem_Ioc] at *)
  · omega
  · exact Fin.ext (by omega)
  · exact ⟨⟨(i + r - 1).toNat, by omega⟩, Finset.mem_univ _, by simp; omega⟩

theorem distBound_31 (hA : NumberFieldAlgebraMapCondition d C) {y z : A.M.F} {R R' B B' δ S : ℝ} (hy : IsRat d y R B)
    (hz : IsRat d z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : A.M.F) (f : Nat.Primes → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ A.IsFiniteStepGenerated (y' ⊞₂ z') ∧
      StepCondition (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      d.D (y' ⊞₂ z') ≤ B + B' + C * S * (2 * S / δ) ∧ (∀ P, 0 ≤ f P) ∧
      (∀ T : Finset Nat.Primes,
        ∑ P ∈ T, f P * Real.log (P : ℕ) ≤ B + B' + C * S * (2 * S / δ)) ∧
      ∀ P, dist (A.reduceFiltration P (y' ⊞₂ z')) (A.reduceFiltration P y' ⊞₂ A.reduceFiltration P z') ^ 2 ≤ 8 * S * f P ∧
        dist y' z' ^ 2 ≤ dist (A.reduceFiltration P y') (A.reduceFiltration P z') ^ 2 + 8 * S * f P := by
  obtain ⟨y', xEqZero, my, algebraMapIdentity_8, valueEqZero_14, -⟩ := hy.inlBound hA hδ le_rfl
  obtain ⟨z', subringInProof_8, idealMvPolynomial, SizedSubringUnivDescPochhammerClass, totalDegreeEqElim, -⟩ := hz.inlBound hA hδ le_rfl
  have hMonoIdentity_40 : StepLogCondition y' δ S := ⟨my.1, my.2.mono hR⟩
  have CardSubringCondition : StepLogCondition z' δ S := ⟨idealMvPolynomial.1, idealMvPolynomial.2.mono hR'⟩
  have hR0Impl := hy.range.sizeLePow (subEqOne A)
  have box := hA.box y' z' δ S hδ (by linarith) xEqZero subringInProof_8 hMonoIdentity_40 CardSubringCondition
  have hS : 0 < 2 * S / δ := div_pos (by linarith) hδ
  have differentiableOnEqExp := mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hS).trans
    (sub_le_self _ one_pos.le)) (mul_nonneg hA.nonneg (by linarith : 0 ≤ S))
  have col := fun ℓ : Nat.Primes =>
    mul_nonneg (Real.log_natCast_nonneg ℓ) (ArithmeticGaussianGeometry.scalarColumnImageNonneg ℓ y' z')
  have hT := fun T => (d.summableGtLog_2 hδ xEqZero subringInProof_8 hMonoIdentity_40 CardSubringCondition).sum_le_tsum T fun ℓ _ => col ℓ
  have h0 := hT ∅
  rw [Finset.sum_empty] at h0
  simp only [ArakelovDegree.primesLog] at box
  refine ⟨y', z', fun P => A.scalarColumnImage P y' z', valueEqZero_14, totalDegreeEqElim, xEqZero.box subringInProof_8, (my.2.box idealMvPolynomial.2).mono (by linarith),
    by linarith, fun P => ArithmeticGaussianGeometry.scalarColumnImageNonneg P _ _, fun T => ?_, fun P => ?_⟩
  · simp only [mul_comm (A.scalarColumnImage _ y' z')]
    linarith [hT T, d.valueNonneg_4 (xEqZero.box subringInProof_8)]
  · obtain ⟨h₁, h₂⟩ := d.distLeScalarColumnImage hδ xEqZero subringInProof_8 hMonoIdentity_40 CardSubringCondition P
    refine ⟨h₁, ?_⟩
    rw [integrableOnEqIoi, integrableOnEqIoi, ArithmeticGaussianGeometry.resIdentity_3, ArithmeticGaussianGeometry.resIdentity_3]
    linarith

end ArithmeticProofFramework.ResidueGeometry
