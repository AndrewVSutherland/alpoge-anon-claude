import P.ShafarevichVarieties.HarmonicForms.ProjectiveVarietiesCondition

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
open submoduleInProof_75

theorem testMap : MvPolynomialEvalCondition_2 → AtTopCondition_7 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ hJImpl
  have smImpl : ∀ l, SourceChartAtCondition_2 (c l) := fun l => ((H.D1 n Z).1 _ (hp.differentiableAtGtTop l)).1
  have t1 : ∀ l, IsCompactContDiffCondition (A l) (matrixEqOne_4 V (χ l)) := fun l => smulContDiffConst (hp.test l)
  have aevalLeMul : ∀ l, IsCompactContDiffCondition (A l) (zilberPinkConjectureEqToL G (χ l)) := fun l => restrictScalarsContDiff (hp.test l)
  choose C0 p0 h0 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (t1 l) (t1 l)
  intro b hb
  obtain ⟨a, mulBoundInProof, ac⟩ := (H.repCondition n V G Z K).2.2.2.1 b hb
  have d3 := fun l y hy => (((H.MatrixIntermediateFieldCondition_2 n V G Z).2.1 (c l) (smImpl l) y hy).1 a)
  choose B β tβ eβ using fun l => (H.MatrixSubringIdentityCondition.2 n (V →L[ℂ] V) (A l) (c l).target (G.toPChartAt a (c l)) (hp.test l).1 (c l).open_target (hp.sub l)
    fun y hy => ((d3 l y hy).1 mulBoundInProof).contDiffWithinAt).1
  choose C1 p1 h1 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (mulGt_59 (aevalLeMul l) (tβ l).2.1).1 (t1 l)
  choose C2Impl p2 h2 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (aevalLeMul l) (mulGt_59 (t1 l) (tβ l).2.1).2
  choose C h6Impl using fun l => (H.E6 n V G κ hκ).1 (B l) (β l) (tβ l)
  refine ⟨∑ l, (C0 l * |C l| + C1 l * 1 + C2Impl l * 1), fun k u => ?_⟩
  have tm := fullConditionOneMulMap H G hκ (inlEqOne k)
  have h6Impl := fun l => h6Impl l _ (inlEqOne k)
  have hJImpl := @sumIdentity_23 _ _ _ _ _ _ K _ _ _ _ _ hJImpl k
  generalize (normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1)) : (E n → V) → E n → V) = M at tm h6Impl hJImpl
  have lF : ∀ l, ProjectiveVarietiesCondition_3 fun f y => β l y (M f y) - M (fun z => β l z (f z)) y := fun l A f hf => by
    obtain ⟨⟨D, hD⟩, -, lin⟩ := tm A f hf
    obtain ⟨⟨D', hD'⟩, -, analyticAtInProof_17⟩ := tm _ _ (continuousLinearMapZeroApplyGt (tβ l) hf.2.1)
    refine ⟨⟨_, unionGtSub (continuousLinearMapZeroApplyGt (tβ l) hD.2.1) hD'⟩, fun A' f' t hf' => ?_⟩
    have : (fun z => β l z ((t • f + f') z)) = t • (fun z => β l z (f z)) + fun z => β l z (f' z) := by
      funext z
      simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul]
    funext y
    change β l y (M (t • f + f') y) - M (fun z => β l z ((t • f + f') z)) y = _
    rw [this, lin A' f' t hf', analyticAtInProof_17 _ _ t (continuousLinearMapZeroApplyGt (tβ l) hf'.2.1)]
    simp only [Pi.add_apply, Pi.smul_apply, map_add, map_smul, smul_sub]
    abel
  choose xNeZeroIsHomogeneousXNotMem n0 e0 using fun l => h0 l _ 1 zero_le_one tm
  choose injectiveNeSubmatrix n1 e1 using fun l => h1 l _ 1 zero_le_one tm
  choose logLeSubmodule n2Impl e2 using fun l => h2 l _ 1 zero_le_one tm
  choose finitePlaceLeHeight toNNRealSubmodule e3Impl using fun l => h0 l _ _ (abs_nonneg (C l)) (hfHBGt (G := G) H (lF l) (h6Impl l))
  have sp : ∀ l α, addIdentity_66 G (c l) α (fun f y => β l y (M f y)) (matrixEqOne_4 V (χ l)) (K.ι u) =
      addIdentity_66 G (c l) α (fun f y => β l y (M f y) - M (fun z => β l z (f z)) y) (matrixEqOne_4 V (χ l)) (K.ι u) +
        addIdentity_66 G (c l) α (fun f => M fun z => β l z (f z)) (matrixEqOne_4 V (χ l)) (K.ι u) := fun l α =>
    addIdentityIdentity_4 (funext fun y => (sub_add_cancel _ _).symm)
  have q1Impl : ∀ l, K.ι (b (xNeZeroIsHomogeneousXNotMem l u)) = addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) (fun f y => β l y (M f y)) (matrixEqOne_4 V (χ l)) (K.ι u) := fun l => by
    funext x
    rw [ac, e0]
    unfold addIdentity_66 NormedAddCommGroupNormedSpaceCond.ext
    by_cases h : x ∈ (c l).source
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hx : c l x ∈ A l
      · have g2 := H.G2 n V G
        have one : G.Γ (chartAtInProof (c l) (c l x)) * G.Γ (toP (c l) (c l x)) = 1 := by
          rw [← g2.2.1, ((H.D1 n Z).2.2.1 (c l) (smImpl l) _ (hp.sub l hx)).1, g2.1]
        have : G.Γ (chartAtInProof (c l) (c l x)) * β l (c l x) = a x * G.Γ (chartAtInProof (c l) (c l x)) := by
          rw [eβ l _ hx, NormedAddCommGroupNormedSpaceCond.toPChartAt, (c l).left_inv h, ← mul_assoc, ← mul_assoc, one, one_mul]
        simp only [matrixEqOne_4, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
        rw [← ContinuousLinearMap.mul_apply (a x), ← this, ContinuousLinearMap.mul_apply]
      · simp only [(t1 l).2.2 _ hx, ContinuousLinearMap.zero_apply, map_zero]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, map_zero]
  have q2Impl : ∀ l, K.ι (xNeZeroIsHomogeneousXNotMem l (b u)) = addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) (fun f => M fun z => β l z (f z)) (matrixEqOne_4 V (χ l)) (K.ι u) := fun l => by
    have : (fun z => matrixEqOne_4 V (χ l) z (G.rep (K.ι (b u)) (c l) z)) = fun z => β l z (matrixEqOne_4 V (χ l) z (G.rep (K.ι u) (c l) z)) := by
      funext z
      by_cases hz : z ∈ A l
      · rw [show K.ι (b u) = fun x => a x (K.ι u x) from funext (ac u), (d3 l z (hp.sub l hz)).2.1 (K.ι u), eβ l z hz]
        simp only [matrixEqOne_4, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.map_smul_of_tower]
      · simp only [(t1 l).2.2 _ hz, ContinuousLinearMap.zero_apply, map_zero]
    rw [e0]
    unfold addIdentity_66
    rw [this]
  have e : ∀ l, K.d (b (xNeZeroIsHomogeneousXNotMem l u) - xNeZeroIsHomogeneousXNotMem l (b u)) = (finitePlaceLeHeight l + injectiveNeSubmatrix l - logLeSubmodule l) u := fun l => K.inj (by
    rw [addIdentityIdentity_2 H K (smImpl l) (hp.sub l) (hp.test l) (t1 l) (lF l) (s := u) (by rw [map_sub, q1Impl, q2Impl, sp, add_sub_cancel_right]),
      ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, map_sub, map_add, e1, e2, e3Impl, add_sub_assoc]
    exact congrArg _ (eq_sub_of_add_eq (sp l _).symm))
  change ‖K.d (b (J k u) - J k (b u))‖ ≤ _
  rw [hJImpl e0, hJImpl e0, map_sum, ← Finset.sum_sub_distrib, map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
  exact ContinuousLinearMap.le_of_opNorm_le _
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (norm_add_le_of_le (toNNRealSubmodule l) (n1 l)) (n2Impl l)) u

end ProjectiveVarieties.Hodge
