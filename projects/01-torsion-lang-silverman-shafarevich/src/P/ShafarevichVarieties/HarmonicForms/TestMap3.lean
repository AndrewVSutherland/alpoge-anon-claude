import P.ShafarevichVarieties.HarmonicForms.ProjectiveVarietiesCondition

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
open submoduleInProof_75

theorem testMap_2 : MvPolynomialEvalCondition_2 → AtTopCondition_8 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ hJImpl
  have smImpl : ∀ l, SourceChartAtCondition_2 (c l) := fun l => ((H.D1 n Z).1 _ (hp.differentiableAtGtTop l)).1
  have t1 : ∀ l, IsCompactContDiffCondition (A l) (matrixEqOne_4 V (χ l)) := fun l => smulContDiffConst (hp.test l)
  have aevalLeMul : ∀ l, IsCompactContDiffCondition (A l) (zilberPinkConjectureEqToL G (χ l)) := fun l => restrictScalarsContDiff (hp.test l)
  choose C0 p0 h0 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (aevalLeMul l) (t1 l)
  choose C2Impl p2 h2 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (t1 l) (aevalLeMul l)
  have tm := fun k => fullConditionOneMulMap H G hκ (inlEqOne k)
  choose xNeZeroIsHomogeneousXNotMem n0 e0 using fun k l => h0 l _ 1 zero_le_one (tm k)
  choose injectiveNeSubmatrix n1 e1 using fun k l => h1 l _ 1 zero_le_one (tm k)
  choose logLeSubmodule n2Impl e2 using fun k l => h2 l _ 1 zero_le_one (tm k)
  have dX := fun k l u => addIdentityIdentity_2 H K (smImpl l) (hp.sub l) (hp.test l) (t1 l) (fderivInProof_5 (tm k)) (e0 k l u)
  refine ⟨⟨∑ l, (C1 l * 1 + C2Impl l * 1), fun k u => ?_⟩, fun k => ?_⟩
  · obtain ⟨C, h5⟩ := H.FullCondition.2 n V G κ hκ
    have e : ∀ l, K.d (xNeZeroIsHomogeneousXNotMem k l u) - xNeZeroIsHomogeneousXNotMem k l (K.d u) = (injectiveNeSubmatrix k l + logLeSubmodule k l) u := fun l => K.inj (by
      rw [map_sub, ContinuousLinearMap.add_apply, map_add, dX, e0, e1, e2,
        addIdentityIdentity_5 (F := fun f => G.contDiffAtInProof (normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1)) f)) (F₁ := fun f => normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1)) (G.contDiffAtInProof f))
          (h5 _ (inlEqOne k) _ _ (repGt_3 H K (smImpl l) (hp.sub l) (t1 l) u)).2.2.2.2.2.1,
        addIdentityIdentity_3 H K (smImpl l) (hp.sub l) (hp.test l) (fderivInProof_5 (tm k))]
      abel)
    change ‖K.d (J k u) - J k (K.d u)‖ ≤ _
    rw [sumIdentity_23 K hJImpl (e0 k), sumIdentity_23 K hJImpl (e0 k), map_sum, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun l _ => e l,
      ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_of_opNorm_le _ (norm_sum_le_of_le _ fun l _ => norm_add_le_of_le (n1 k l) (n2Impl k l)) u
  · obtain ⟨C, h6Impl⟩ := (H.E6 n V G κ hκ).2 _ (inlEqOne k)
    choose finitePlaceLeHeight toNNRealSubmodule e3Impl using fun l => h0 l _ _ (abs_nonneg C) (hfHBGt (G := G) H (fderivInProof_5 (tm k)) fun A f hf => (h6Impl A f hf).1)
    refine ⟨‖∑ l, (finitePlaceLeHeight l + injectiveNeSubmatrix k l)‖, fun u => ?_⟩
    have e : ∀ l, K.d (xNeZeroIsHomogeneousXNotMem k l u) = (finitePlaceLeHeight l + injectiveNeSubmatrix k l) u := fun l => K.inj (by
      rw [ContinuousLinearMap.add_apply, map_add, dX, e3Impl, e1])
    change ‖K.d (J k u)‖ ≤ _
    rw [sumIdentity_23 K hJImpl (e0 k), map_sum, Finset.sum_congr rfl fun l _ => e l, ← ContinuousLinearMap.sum_apply]
    exact ContinuousLinearMap.le_opNorm _ u

end ProjectiveVarieties.Hodge
