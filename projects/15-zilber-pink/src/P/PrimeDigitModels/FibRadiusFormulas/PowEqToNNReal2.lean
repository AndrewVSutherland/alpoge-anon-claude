module
public import P.PrimeDigitModels.FibRadiusFormulas.TendstoIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ArithmeticProofFramework.ResidueGeometry.OnePointMeasurableRealToNNRealTheory

variable {p : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (B : WeightedProjectiveModel p M)

theorem continuousGt_20 : Continuous fun x : M.F => radius x := by
  unfold radius
  exact continuous_id.dist continuous_const

theorem powEqToNNReal_3 (N : Finset (OnePoint (ZMod p))) (s : OnePoint (ZMod p)) {y : OnePoint (ZMod p) → M.F}
    (d c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hd : ∀ v, IsBoundedWeight p (d v)) (hc : ∀ v, IsBoundedWeight p (c v))
    (derivationMvPolynomial matrixInProof_23 : ℕ → OnePoint (ZMod p) → ℝ → ℝ≥0) (hdk : ∀ k v, IsBoundedWeight p (derivationMvPolynomial k v)) (hTotalDegreeLePow : ∀ k v, IsBoundedWeight p (matrixInProof_23 k v))
    (e : ℕ → ℝ) (he : Tendsto e atTop (𝓝 0)) (he1 : ∀ k, e k ≤ 1)
    (happ : ∀ k v, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(derivationMvPolynomial k v μ : ℝ) - d v μ| ≤ e k ∧ |(matrixInProof_23 k v μ : ℝ) - c v μ| ≤ e k)
    (hk : ∀ k, radius (fibZMod p N (fun v => (natDegreeNeEval B (derivationMvPolynomial k v) v ⊞₂ V B (matrixInProof_23 k v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, toNNRealInProof_14 N (derivationMvPolynomial k) (matrixInProof_23 k) μ ∂B.m + radius (fibZMod p N y s) ^ 2) :
    radius (fibZMod p N (fun v => (natDegreeNeEval B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, toNNRealInProof_14 N d c μ ∂B.m + radius (fibZMod p N y s) ^ 2 := by
  have hIcoEqLeRfl : (1 : ℝ) ∈ Set.Ico 1 (p : ℝ) := ⟨le_rfl, by exact_mod_cast (Fact.out : p.Prime).one_lt⟩
  have he0 : ∀ k, 0 ≤ e k := fun k => (abs_nonneg _).trans (happ k OnePoint.infty 1 hIcoEqLeRfl).1
  set m := √(B.m.real Set.univ)
  have hdist : ∀ k, dist (fibZMod p N (fun v => (natDegreeNeEval B (derivationMvPolynomial k v) v ⊞₂ V B (matrixInProof_23 k v)) ⊞₂ y v) s)
      (fibZMod p N (fun v => (natDegreeNeEval B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ≤ N.card * (3 * (e k * m)) := by
    intro k
    refine (distBound_33 N s).trans ?_
    calc ∑ v ∈ N, dist ((natDegreeNeEval B (derivationMvPolynomial k v) v ⊞₂ V B (matrixInProof_23 k v)) ⊞₂ y v) ((natDegreeNeEval B (d v) v ⊞₂ V B (c v)) ⊞₂ y v)
        ≤ ∑ _v ∈ N, 3 * (e k * m) := Finset.sum_le_sum fun v _ => by
          refine (distBound _ _ _ _).trans ?_
          rw [dist_self, add_zero]
          refine (distBound _ _ _ _).trans ?_
          have h1 := distLeReal B (hdk k v) (hd v) (valueNeZero_5 v) (he0 k) fun μ hμ => (happ k v μ hμ).1
          have h2 := distLeReal_2 B (hTotalDegreeLePow k v) (hc v) (he0 k) fun μ hμ => (happ k v μ hμ).2
          change dist (B.F (derivationMvPolynomial k v) (pointVector v)) (B.F (d v) (pointVector v)) + dist (V B (matrixInProof_23 k v)) (V B (c v)) ≤ _
          linarith
      _ = N.card * (3 * (e k * m)) := by simp
  have hL : Tendsto (fun k => radius (fibZMod p N (fun v => (natDegreeNeEval B (derivationMvPolynomial k v) v ⊞₂ V B (matrixInProof_23 k v)) ⊞₂ y v) s) ^ 2) atTop
      (𝓝 (radius (fibZMod p N (fun v => (natDegreeNeEval B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2)) := by
    have hb : Tendsto (fun k => (N.card : ℝ) * (3 * (e k * m))) atTop (𝓝 0) := by
      simpa using ((he.mul_const m).const_mul 3).const_mul (N.card : ℝ)
    have ht := tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun k => dist_nonneg) hdist hb)
    exact ((continuousGt_20.tendsto _).comp ht).pow 2
  choose Dd hDd using fun v => (hd v).2
  choose Cc hCc using fun v => (hc v).2
  set D := ∑ v ∈ N, (Dd v : ℝ)
  set C := ∑ v ∈ N, (Cc v : ℝ)
  have hI : Tendsto (fun k => ∫ μ, toNNRealInProof_14 N (derivationMvPolynomial k) (matrixInProof_23 k) μ ∂B.m) atTop
      (𝓝 (∫ μ, toNNRealInProof_14 N d c μ ∂B.m)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (N.card * ((D + 1) / 2 + (C + 1))) ^ 2 + (N.card * (D + 1)) ^ 2 / 2)
      (fun k => (measurableToNNReal_3 N (fun v => (hdk k v).1) fun v => (hTotalDegreeLePow k v).1).aestronglyMeasurable)
      (integrable_const _) (fun k => ?_) ?_
    · filter_upwards [aevalMemAdjoin_2 B.icoEqZero] with μ hμ
      rw [Real.norm_of_nonneg (toNNRealNonneg _ _ _ _)]
      refine toNNRealLeCard hμ (fun v hvImpl => ?_) (fun v hvImpl => ?_)
      · have h1 := le_abs_self ((derivationMvPolynomial k v μ : ℝ) - d v μ)
        have h2 : (d v μ : ℝ) ≤ Dd v := by exact_mod_cast hDd v ⟨μ, hμ, rfl⟩
        have h3 : (Dd v : ℝ) ≤ D :=
          Finset.single_le_sum (f := fun v => (Dd v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hvImpl
        linarith [(happ k v μ hμ).1, he1 k]
      · have h1 := le_abs_self ((matrixInProof_23 k v μ : ℝ) - c v μ)
        have h2 : (c v μ : ℝ) ≤ Cc v := by exact_mod_cast hCc v ⟨μ, hμ, rfl⟩
        have h3 : (Cc v : ℝ) ≤ C :=
          Finset.single_le_sum (f := fun v => (Cc v : ℝ)) (fun _ _ => NNReal.coe_nonneg _) hvImpl
        linarith [(happ k v μ hμ).2, he1 k]
    · filter_upwards [aevalMemAdjoin_2 B.icoEqZero] with μ hμ
      have hx : Tendsto (fun k => fun v => derivationMvPolynomial k v μ) atTop (𝓝 fun v => d v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).1) he)
      have hz : Tendsto (fun k => fun v => matrixInProof_23 k v μ) atTop (𝓝 fun v => c v μ) := tendsto_pi_nhds.2 fun v => by
        rw [← NNReal.tendsto_coe]
        exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun k => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs]; exact (happ k v μ hμ).2) he)
      have hs : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          (onePointZMod_7 N (fun v => q.1 v / μ.toNNReal) : ℝ) :=
        (continuousOnePoint N).comp (continuous_pi fun v => ((continuous_apply v).comp continuous_fst).div_const _)
      have hg : Continuous fun q : (OnePoint (ZMod p) → ℝ≥0) × (OnePoint (ZMod p) → ℝ≥0) =>
          2 * (∑ v ∈ N, ((q.1 v : ℝ) / 2 + q.2 v)) ^ 2 +
            ((μ.toNNReal : ℝ) * (onePointZMod_7 N (fun v => q.1 v / μ.toNNReal) : ℝ)) ^ 2 / 2 :=
        (continuous_const.mul ((continuous_finset_sum _ fun v _ =>
          ((NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_fst)).div_const 2).add
            (NNReal.continuous_coe.comp ((continuous_apply v).comp continuous_snd))).pow 2)).add
          (((continuous_const.mul hs).pow 2).div_const 2)
      have := (hg.tendsto _).comp (hx.prodMk_nhds hz)
      unfold toNNRealInProof_14
      simp only [NNReal.coe_mul]
      exact this
  exact tendsto_nhds_unique hL ((hI.add_const (radius (fibZMod p N y s) ^ 2)).congr fun k => (hk k).symm)

theorem powEqToNNReal_2 (N : Finset (OnePoint (ZMod p))) (d c : OnePoint (ZMod p) → ℝ → ℝ≥0)
    (hd : ∀ v, IsBoundedWeight p (d v)) (hc : ∀ v, IsBoundedWeight p (c v)) {y : OnePoint (ZMod p) → M.F}
    (hy : ∀ v ∈ N, ∀ γ, IsBoundedWeight p γ → ElimInrCondition_2 B γ (y v)) (s : OnePoint (ZMod p)) :
    radius (fibZMod p N (fun v => (natDegreeNeEval B (d v) v ⊞₂ V B (c v)) ⊞₂ y v) s) ^ 2 =
      ∫ μ, toNNRealInProof_14 N d c μ ∂B.m + radius (fibZMod p N y s) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hδ : ∀ k : ℕ, (0 : ℝ≥0) < (((k : ℝ≥0) + 1) * p)⁻¹ := fun k => by
    have : (0 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  choose derivationMvPolynomial matrixInProof_23 hdk hTotalDegreeLePow happ hk using fun k : ℕ => tendstoIdentity B N s hy d c hd hc (hδ k)
  have mvPolynomialOptionEquivPolynomial : ∀ k : ℕ, (((((k : ℝ≥0) + 1) * p)⁻¹ : ℝ≥0) : ℝ) * p = 1 / ((k : ℝ) + 1) := fun k => by
    push_cast
    field_simp
  refine powEqToNNReal_3 B N s d c hd hc derivationMvPolynomial matrixInProof_23 hdk hTotalDegreeLePow (fun k => 1 / ((k : ℝ) + 1))
    tendsto_one_div_add_atTop_nhds_zero_nat (fun k => ?_) (fun k v μ hμ => ?_) hk
  · rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  · rw [← mvPolynomialOptionEquivPolynomial k]
    exact happ k v μ hμ

end ZeroFreeHalfPlane.Cone.OnePointConeTheory_2
