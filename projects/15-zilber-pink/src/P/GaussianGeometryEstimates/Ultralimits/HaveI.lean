module
public import P.GaussianGeometryEstimates.Ultralimits.SlCls

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework
open RadialMetricAction

namespace GeometryPlace
variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem continuousInProof_52 : Continuous v.isUnitIffEval :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun y y' => by
    simpa using (v.integralIdentityIdentity y y').1.trans (L2Filtration.distBound_2 v.totalRank_eq_one y y')).continuous

theorem subLeDist_10 (y y' : L2Filtration 𝔏) {n} (hn : v.integralIdentity n = 0) :
    |v.b y n - v.b y' n| ≤ dist y y' * dist n L2Point.o := by
  have key := (v.integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn v.integralIdentityEqZero
  simp only [v.valueEqZero_16, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 v.totalRank_eq_one y y') dist_nonneg)

theorem continuousGt_16 {n} (hn : v.integralIdentity n = 0) : Continuous fun y => v.b y n :=
  (LipschitzWith.of_dist_le' (K := dist n L2Point.o) fun y y' => by
    simpa only [Real.dist_eq, mul_comm] using v.subLeDist_10 y y' hn).continuous
end GeometryPlace

namespace Ultralimits.IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} {S : IndepCondition R} {u : ℕ → ℕ} (P : S.d.UltrafilterLamPlaceClsData R.U u S.lam)

abbrev IntegralIdentityPrimesCarrier : Type := {n ∈ P.v.B | P.v.integralIdentity n = 0}

theorem integralIdentityMembership (g : ProjectiveVarietiesImpl) (n : IntegralIdentityPrimesCarrier P) : P.mv g n.1 ∈ {n ∈ P.v.B | P.v.integralIdentity n = 0} :=
  ⟨P.subsemiringDepMemOfEqOfMemMem g _ n.2.1, (P.hIntegralIdentityIdentity g _).trans n.2.2⟩

instance : MulAction ProjectiveVarietiesImpl (IntegralIdentityPrimesCarrier P) where
  smul g n := ⟨P.mv g n.1, integralIdentityMembership P g n⟩
  one_smul n := Subtype.ext (by show P.mv 1 n.1 = n.1; rw [map_one]; rfl)
  mul_smul g h n := Subtype.ext (by show P.mv (g * h) n.1 = P.mv g (P.mv h n.1); rw [map_mul]; rfl)

instance : IsIsometricSMul ProjectiveVarietiesImpl (IntegralIdentityPrimesCarrier P) :=
  ⟨fun g => Isometry.of_dist_eq fun n m => (P.mv g).dist_eq n.1 m.1⟩

def haveIInProof_3 (ι : S.X → L2Filtration P.𝔏) : S.MetricSpaceBotGtMulActionRepData :=
  haveI := P.v.integralIdentityIdentity_5.iccHaveI
  { B := IntegralIdentityPrimesCarrier P
    ν := fun x => ⟨P.v.isUnitIffEval (ι x), P.v.integralIdentityMem _, (P.v.integralIdentityIdentity (ι x) (ι x)).2.1⟩
    limUnderAtTop := fun x n => P.v.b (ι x) n.1 }

variable {P} {ι : S.X → L2Filtration P.𝔏} (h : MetricSpaceMatrixSlData ι) (isMaximalIffAlgebraMap : ∀ x, (ι x).shiftByNegFirstMoment = ι x)
  (val : ∀ (x : S.X) c y, S.InlCondition y x.1 → S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y → ι x = P.cls y)

include h isMaximalIffAlgebraMap val in
theorem haveIInProof_5 : (haveIInProof_3 P ι).ModelCondition := by
  have hContDiffEqContDiffFst : Continuous ι := (Isometry.of_dist_eq h.distIdentity_32).continuous
  have cardGt_2 {x : S.X} {c y} (g : ProjectiveVarietiesImpl) (hy : S.InlCondition y x.1) (sl : S.A.SubmoduleSubmoduleConditionCondition_2 S.lam c y) :
      ι (g • x) = P.cls fun i => S.A.toGaussianGeometry.actFiltration (g i) (y i) :=
    val (g • x) c _ (InlCondition.valuationStrictBound hy g).1 (T2SpaceCeilNatCastTheory.lamGt_11 sl g)
  refine ⟨fun g x => Subtype.ext ?_, fun x y => ?_, fun x => ?_, fun x p q t ht => ?_, fun x => ?_,
    fun t x p => ?_, fun g x p => ?_, fun x y p q => ?_, fun x z => ?_, fun x p => ?_⟩
  · refine continuousExtOnEq (f := fun x => P.v.isUnitIffEval (ι (g • x))) (g := fun x => P.mv g (P.v.isUnitIffEval (ι x)))
      (P.v.continuousInProof_52.comp (hContDiffEqContDiffFst.comp (isometryGt g).continuous))
      ((P.mv g).continuous.comp (P.v.continuousInProof_52.comp hContDiffEqContDiffFst)) (fun x c y hy sl => ?_) x
    simp only [cardGt_2 g hy sl, val x c y hy sl, P.artinLSeriesEq c y g sl]
  · show dist (P.v.isUnitIffEval (ι x)) (P.v.isUnitIffEval (ι y)) ≤ dist x y
    exact (P.v.integralIdentityIdentity _ _).1.trans_eq (by rw [isMaximalIffAlgebraMap, isMaximalIffAlgebraMap, h.distIdentity_32])
  · show dist (P.v.isUnitIffEval (ι x)) (P.v.isUnitIffEval (ι 0)) = idealEqLog x
    rw [h.aevalIff, P.v.integralIdentityEq, P.v.distIdentity_5, isMaximalIffAlgebraMap, h.idealEqLog]
  · have key := P.v.distSubZero (ι x) p.1 q.1 t ht
    rwa [← P.v.integralIdentityIdentity_5.haveIInProof p q ht] at key
  · show P.v.b (ι x) (P.v.isUnitIffEval (ι 0)) = 0
    rw [h.aevalIff, P.v.integralIdentityEq, P.v.valueEqZero_16]
  · show P.v.b (ι (t • x)) p.1 = t * P.v.b (ι x) p.1
    rw [h.smul, ← P.v.natAbsEqMul t 0, L2Filtration.natAbsEqX]
  · refine continuousExtOnEq (f := fun x => P.v.b (ι (g • x)) (P.mv g p.1)) (g := fun x => P.v.b (ι x) p.1)
      ((P.v.continuousGt_16 ((P.hIntegralIdentityIdentity g _).trans p.2.2)).comp (hContDiffEqContDiffFst.comp (isometryGt g).continuous))
      ((P.v.continuousGt_16 p.2.2).comp hContDiffEqContDiffFst) (fun x c y hy sl => ?_) x
    simp only [cardGt_2 g hy sl, val x c y hy sl, P.sumCongrEq c y g p.1 sl]
  · have key := le_of_abs_le ((P.v.integralIdentityIdentity (ι x) (ι y)).2.2.2.2 p.1 q.1 p.2.2 q.2.2)
    rwa [isMaximalIffAlgebraMap, isMaximalIffAlgebraMap, h.distIdentity_32] at key
  · have key := (P.v.matrixEqDist (ι x) (ι z)).1
    rwa [isMaximalIffAlgebraMap, isMaximalIffAlgebraMap, h.matrixInProof] at key
  · have key := (P.v.matrixEqDist (ι x) (ι x)).2 p.1 p.2.2
    show dist p.1 (P.v.isUnitIffEval (ι x)) ^ 2 ≤ dist p.1 (P.v.isUnitIffEval (ι 0)) ^ 2 + idealEqLog x ^ 2 - 2 * P.v.b (ι x) p.1
    rw [isMaximalIffAlgebraMap] at key
    rwa [h.aevalIff, P.v.integralIdentityEq, ← h.idealEqLog]

private theorem InlCondition.inlConditionEqMin {x : S.filterInProof_6} {y : ℕ → S.A.M.F} (hy : S.InlCondition y x) {ρ : ℕ → ℕ} {c : ℝ}
    (ev : ∀ᶠ i in (R.U : Filter ℕ), BinaryForms.IsIntegerStepWithin (y i) (ρ i) ∧ (ρ i : ℝ) ≤ c * S.lam i) :
    ∃ w, S.InlCondition w x ∧ (∀ i, BinaryForms.IsIntegerStepWithin (w i) (min (ρ i) (⌈c⌉₊ * S.lam i))) ∧ S.A.SubmoduleSubmoduleConditionCondition_2 S.lam ⌈c⌉₊ w ∧
      ∀ᶠ i in (R.U : Filter ℕ), w i = y i ∧ min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := by
  have eq : ∀ᶠ i in (R.U : Filter ℕ), min (ρ i) (⌈c⌉₊ * S.lam i) = ρ i := ev.mono fun i hi => by
    refine min_eq_left (Nat.cast_le (α := ℝ).1 ?_)
    push_cast
    exact hi.2.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil c) (Nat.cast_nonneg _))
  obtain ⟨w, hw, lw, equivPerm, vAddRingChar⟩ := hy.lamIdentity_17 (ρ := fun i => min (ρ i) (⌈c⌉₊ * S.lam i)) (c := ⌈c⌉₊)
    ((ev.and eq).mono fun i hi => by rw [hi.2]; exact hi.1.1) fun i => min_le_right _ _
  exact ⟨w, hw, lw, equivPerm, vAddRingChar.and eq⟩

include h val in
theorem haveIInProof_4 : LogBoundInlConditionFilterRepData u (haveIInProof_3 P ι) := by
  refine ⟨fun x z y y' ρ ρ' c t ξ hy hy' ev ht => ?_, fun x z y y' c e hy hy' ev n => ?_⟩
  · obtain ⟨w, hw, lw, equivPerm, vAddRingChar⟩ := hy.inlConditionEqMin (ev.mono fun i hi => ⟨hi.1, hi.2.2.1⟩)
    obtain ⟨w', hw', lw', hTopIdentity_5, hAeval_2⟩ := hy'.inlConditionEqMin (ev.mono fun i hi => ⟨hi.2.1, hi.2.2.2.1⟩)
    let t₁ : ℕ → ℚ := fun i => if 1 ≤ |t i| then t i else 1
    have etaleLam : ∀ᶠ i in (R.U : Filter ℕ), t₁ i = t i := ev.mono fun i hi => by simp [t₁, hi.2.2.2.2]
    have one (i : ℕ) : 1 ≤ |t₁ i| := by
      by_cases hi : 1 ≤ |t i| <;> simp [t₁, hi]
    have lim := P.naturalInProof_18 ⌈c⌉₊ w w' _ _ t₁ ξ
      (fun J => ⟨(equivPerm J).1, (hTopIdentity_5 J).1, lw J, lw' J, min_le_right _ _, min_le_right _ _, one J⟩)
      (ht.congr' (etaleLam.mono fun i hi => by simp only [hi]))
    rw [← val x _ w hw equivPerm, ← val z _ w' hw' hTopIdentity_5, ← h.smul] at lim
    refine lim.congr' ((vAddRingChar.and (hAeval_2.and etaleLam)).mono fun i hi => ?_)
    simp only [hi.1.1, hi.1.2, hi.2.1.1, hi.2.1.2, hi.2.2]
  · obtain ⟨w, hw, -, equivPerm, vAddRingChar⟩ := hy.lamIdentity_17 (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.1) fun _ => le_rfl
    obtain ⟨w', hw', -, hTopIdentity_5, hAeval_2⟩ := hy'.lamIdentity_17 (ρ := fun i => c * S.lam i) (ev.mono fun i hi => hi.2.1) fun _ => le_rfl
    have key := P.lamInProof_30 c w w' e equivPerm hTopIdentity_5
      ((ev.and (vAddRingChar.and hAeval_2)).mono fun i hi => by rw [hi.2.1, hi.2.2]; exact hi.1.2.2) n.1 n.2.1 n.2.2
    rwa [← val x c w hw equivPerm, ← val z c w' hw' hTopIdentity_5, ← h.box] at key
end Ultralimits.IndepCondition

end ArithmeticProofFramework
