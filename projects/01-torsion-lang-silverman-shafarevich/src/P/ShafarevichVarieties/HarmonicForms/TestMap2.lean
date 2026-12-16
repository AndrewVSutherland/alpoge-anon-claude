import P.ShafarevichVarieties.HarmonicForms.ProjectiveVarietiesCondition

set_option autoImplicit false

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge
open submoduleInProof_75

theorem testMap_3 : MvPolynomialEvalCondition_2 → AtTopCondition_6 := by
  intro H n V _ _ _ G Z K m c A χ κ J hp hκ hJImpl
  have smImpl : ∀ l, SourceChartAtCondition_2 (c l) := fun l => ((H.D1 n Z).1 _ (hp.differentiableAtGtTop l)).1
  have t1 : ∀ l, IsCompactContDiffCondition (A l) (matrixEqOne_4 V (χ l)) := fun l => smulContDiffConst (hp.test l)
  have aevalLeMul : ∀ l, IsCompactContDiffCondition (A l) (zilberPinkConjectureEqToL G (χ l)) := fun l => restrictScalarsContDiff (hp.test l)
  choose C0 p0 h0 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (t1 l) (t1 l)
  choose C1 p1 h1 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (aevalLeMul l) (t1 l)
  choose C2Impl p2 h2 using fun l => H.J0Impl n V G Z K (c l) (A l) _ _ (smImpl l) (hp.sub l) (t1 l) (aevalLeMul l)
  obtain ⟨C, h5⟩ := H.FullCondition.2 n V G κ hκ
  intro ε hε
  have ev : ∀ M : ℝ, ∀ᶠ k : ℕ in atTop, M * (1 / ((k : ℝ) + 1)) ≤ ε := fun M =>
    (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul M).eventually (eventually_le_nhds (by simpa using hε))
  have part : ∀ u : Z.M → V, ∑ l, addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) id (matrixEqOne_4 V (χ l)) u = u := fun u => by
    funext x
    have : ∀ l, addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) id (matrixEqOne_4 V (χ l)) u x = (c l).source.indicator (fun x => χ l (c l x) ^ 2) x • u x := fun l => by
      by_cases h : x ∈ (c l).source
      · have := (((H.D2 n V G Z).1 u x).2 (c l) (smImpl l) h).1
        simp only [addIdentity_66, NormedAddCommGroupNormedSpaceCond.ext, Set.indicator_of_mem h, id, matrixEqOne_4, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply,
          ContinuousLinearMap.map_smul_of_tower, ← this, smul_smul, sq]
      · simp only [addIdentity_66, NormedAddCommGroupNormedSpaceCond.ext, Set.indicator_of_notMem h, zero_smul]
    rw [Finset.sum_apply, Finset.sum_congr rfl fun l _ => this l, ← Finset.sum_smul, hp.sum, one_smul]
  filter_upwards [ev ((∑ l, C0 l) * |C|), ev ((∑ l, (C2Impl l + C1 l)) * |C|)] with k b0Impl b1Impl
  have polynomialMvPolynomial : ProjectiveVarietiesCondition_32 (G.hom κ (1 / ((k : ℝ) + 1))) (|C| * (1 / ((k : ℝ) + 1))) := fun A f hf =>
    have := h5 _ (inlEqOne k) A f hf
    ⟨⟨_, this.2.1⟩, this.2.2.2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (inlEqOne k).le)
      (Real.sqrt_nonneg _)), fun A' f' a hf' => (this.2.2.2.2.2.2.2 A' f' a hf').2.1⟩
  have pos := mul_nonneg (abs_nonneg C) (inlEqOne k).le
  choose ContainsSpecialLinearPtsCondition n0 e0 using fun l => h0 l _ _ pos polynomialMvPolynomial
  choose hMap_4 n1 e1 using fun l => h1 l _ _ pos polynomialMvPolynomial
  choose hMap_6 n2Impl e2 using fun l => h2 l _ _ pos polynomialMvPolynomial
  refine ⟨∑ l, ContainsSpecialLinearPtsCondition l, ∑ l, (hMap_6 l - hMap_4 l), (norm_sum_le_of_le _ fun l _ => n0 l).trans ?_,
    (norm_sum_le_of_le _ fun l _ => norm_sub_le_of_le (n2Impl l) (n1 l)).trans ?_, fun u => K.inj ?_⟩
  · rwa [← Finset.sum_mul, ← mul_assoc]
  · simp only [← add_mul]
    rwa [← Finset.sum_mul, ← mul_assoc]
  · have e : ∀ l, addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) (normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1))) (matrixEqOne_4 V (χ l)) (K.ι u) -
        addIdentity_66 G (c l) (matrixEqOne_4 V (χ l)) id (matrixEqOne_4 V (χ l)) (K.ι u) = K.ι (K.d (ContainsSpecialLinearPtsCondition l u) + ContainsSpecialLinearPtsCondition l (K.d u) + (hMap_6 l - hMap_4 l) u) := fun l => by
      have q := (h5 _ (inlEqOne k) _ _ (repGt_3 H K (smImpl l) (hp.sub l) (t1 l) u)).2.2.2.2.2.2.1
      rw [ContinuousLinearMap.sub_apply, map_add, map_add, map_sub,
        addIdentityIdentity_2 H K (smImpl l) (hp.sub l) (hp.test l) (t1 l) (fderivInProof_5 polynomialMvPolynomial) (e0 l u), e0, e1, e2,
        addIdentityIdentity_4 (F := normedAddCommGroupNormedSpace κ (1 / ((k : ℝ) + 1))) (F₁ := fun f => G.contDiffAtInProof (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.contDiffAtInProof f))
          (F₂ := id) (eq_add_of_sub_eq q),
        addIdentityIdentity_4 (F := fun f => G.contDiffAtInProof (G.hom κ (1 / ((k : ℝ) + 1)) f) + G.hom κ (1 / ((k : ℝ) + 1)) (G.contDiffAtInProof f))
          (F₁ := fun f => G.contDiffAtInProof (G.hom κ (1 / ((k : ℝ) + 1)) f)) (F₂ := fun f => G.hom κ (1 / ((k : ℝ) + 1)) (G.contDiffAtInProof f)) rfl,
        addIdentityIdentity_3 H K (smImpl l) (hp.sub l) (hp.test l) (fderivInProof_5 polynomialMvPolynomial)]
      abel
    change K.ι (J k u - u) = K.ι (K.d ((∑ l, ContainsSpecialLinearPtsCondition l) u) + (∑ l, ContainsSpecialLinearPtsCondition l) (K.d u) + (∑ l, (hMap_6 l - hMap_4 l)) u)
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, map_sum K.d,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, map_sum, ← Finset.sum_congr rfl fun l _ => e l, Finset.sum_sub_distrib,
      part, map_sub, hJImpl]

end ProjectiveVarieties.Hodge
