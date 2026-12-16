module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.GaloisPrimeEstimates.ScaleParameters.Mono
public import P.GaloisPrimeEstimates.ScaleParameters.MeasurableConditionSmul
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone
public import P.BoxTileEstimates.ModulusFrames.FderivBoundIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MeasurableSetIocIndicatorTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem valueEqZero_697 (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (hX : IsUniformLocal (fun ω k => X k ω)) : (w.spanUniv_7 N J X).firstMoment = 0 := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_7 ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_2
  exact w.spanEqZero_5 _ _ fun k _ => (J k.1).mean _ ((iffCardSubmoduleIndep.mp hX).1 k)

theorem fderivBoundIdentity (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) (hX : IsUniformLocal (fun ω k => X k ω)) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) :
    (w.fderivBound N t Ω P A X).firstMoment = 0 ∧ radius (w.fderivBound N t Ω P A X) ≤ t * Real.sqrt (N * A.card * (Real.log P + z)) := by
  classical
  rw [ArtinLSeries.MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.fderivBoundEqSpan w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (iffCardSubmoduleIndep (E := fun k ω => X k ω)).mp hX
  have hc := fun k => ArtinLSeries.MeanDisjointFilterTheory.DisjointFilterToNNRealZeroTheory.zModEqSubmoduleMatrix w Ω P X hX
    (fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal) k
  refine ⟨w.spanEqZero_5 _ _ fun k _ => (hc k).1, ?_⟩
  obtain ⟨-, hn, -⟩ := zMod_8 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have hLogLeS : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hper : ∀ k : σ × Fin N, radius ((if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0 := by
    intro k
    obtain ⟨-, -, hL, hfunImpl⟩ := hc k
    have expInProof_149 := logIdentityCardBoundLe (hU k).1 hfunImpl
    have hH2 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := ZeroFreeHalfPlane.logBound_3 (hU k).1
    rw [ZMod.card] at hH2
    have hMap_2 : radius (entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        Real.log (P : ℕ) + z := by
      rw [radius_sq_entropyFiltration_eq_entropy hL]; linarith [hq k.1]
    rw [valuationIdentity_3, mul_pow]
    split_ifs with hk
    · rw [Real.coe_toNNReal t ht]
      exact mul_le_mul_of_nonneg_left hMap_2 (sq_nonneg _)
    · simp
  have hcountImpl : (0 : ℝ) ≤ N * A.card * (Real.log (P : ℕ) + z) := by
    rcases A.eq_empty_or_nonempty with hA | ⟨α, -⟩
    · simp [hA]
    · have h0 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have hz : 0 ≤ Real.log (P : ℕ) + z := by linarith [hq α]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hz
  have hsum : ∑ k : σ × Fin N, (if k.1 ∈ A then t ^ 2 * (Real.log (P : ℕ) + z) else 0) =
      t ^ 2 * (N * A.card * (Real.log (P : ℕ) + z)) := by
    have key : ∀ c : ℝ, ∑ k : σ × Fin N, (if k.1 ∈ A then c else 0) = N * A.card * c := by
      intro c
      rw [Fintype.sum_prod_type]
      have h1 : ∀ x : σ, ∑ _y : Fin N, (if x ∈ A then c else 0) = N * (if x ∈ A then c else 0) := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Finset.sum_congr rfl fun x _ => h1 x, ← Finset.mul_sum, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      ring
    rw [key]
    ring
  have h2 : radius (boxSum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • entropyFiltration w.A.toGaussianGeometry
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2 := by
    rw [hn, mul_pow, Real.sq_sqrt hcountImpl, ← hsum]
    exact Finset.sum_le_sum fun k _ => hper k
  calc _ = Real.sqrt (radius (boxSum Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        entropyFiltration w.A.toGaussianGeometry (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (valueNonneg _)).symm
    _ ≤ Real.sqrt ((t * Real.sqrt (N * A.card * (Real.log P + z))) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * Real.sqrt (N * A.card * (Real.log P + z)) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

theorem expBound_142 {g : TendstoFinsetSumCondition} {n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : MeasurableCondition n b) (ht : g.LamCondition b)
    (h1 : ∀ m μ, b m μ ≤ 1) : rangeIoi_8 n b ≤ n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
  have hβ := g.hValuePos
  have hE1 : 1 ≤ Real.exp (g.K * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le)
  have hsub : ∀ i < g.K, g.tendstoGtElimDistinct i ⊆ Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) := by
    intro i hi μ hμ
    obtain ⟨h1, h2⟩ := hμ
    constructor
    · calc g.β ≤ g.β * Real.exp (i * g.η) :=
            le_mul_of_one_le_right hβ.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.hValuePos_2.le))
        _ < μ := h1
    · refine h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hβ.le)
      have : ((i : ℝ) + 1) ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this g.hValuePos_2.le
  have hptImpl : ∀ m μ, (b m μ : ℝ) ≤ (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
    intro m μ
    by_cases hμ : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
    · rw [Set.indicator_of_mem hμ]; exact_mod_cast h1 m μ
    · rw [Set.indicator_of_notMem hμ, ht.2 m μ (fun i hi hValuePos_29 => hμ (hsub i hi hValuePos_29))]; simp
  have hint : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ) ≤ g.β * (Real.exp (g.K * g.η) - 1) := by
    intro m
    have hIooIdentity : Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) ∩ Set.Ioi 0 = Set.Ioc g.β (g.β * Real.exp (g.K * g.η)) :=
      Set.inter_eq_left.2 fun μ h => lt_trans hβ h.1
    calc ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
        ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator (fun _ => (1 : ℝ)) μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => NNReal.coe_nonneg _) ?_
            (Filter.Eventually.of_forall fun μ => hptImpl m μ)
          refine (integrable_indicator_iff measurableSet_Ioc).2 ?_
          refine integrableOn_const ?_
          rw [Measure.restrict_apply measurableSet_Ioc, hIooIdentity, Real.volume_Ioc]
          exact ENNReal.ofReal_ne_top
      _ = g.β * (Real.exp (g.K * g.η) - 1) := by
          rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hIooIdentity,
            setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le
              (le_mul_of_one_le_right hβ.le hE1)]
          ring
  unfold rangeIoi_8
  calc ∑ m ∈ Finset.range n, ∫ μ in Set.Ioi (0 : ℝ), (b m μ : ℝ)
      ≤ ∑ _m ∈ Finset.range n, g.β * (Real.exp (g.K * g.η) - 1) := Finset.sum_le_sum fun m _ => hint m
    _ = n * (g.β * (Real.exp (g.K * g.η) - 1)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem spanEqZero_16 {ι : Type} (s : Finset ι) (c : ℝ≥0) (p : ι → w.A.M.F) (hp : ∀ i ∈ s, (p i).firstMoment = 0) :
    (boxSum s fun i => c • p i).firstMoment = 0 := by
  exact w.spanEqZero_2 s (fun _ => c) p hp

theorem boundedDegreeMvPolynomial_7 (P : Nat.Primes) (n : w.A.X P) : (w.A.pl P).b 0 n = 0 := by
  exact ZeroFreeHalfPlane.boundedDegreeMvPolynomial_7 P n

theorem valueEqZero_466 [IsEmpty σ] (N : ℕ) {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α))
    (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1)) : w.spanUniv_7 N J X = 0 := by
  unfold ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_7 ZeroFreeHalfPlane.PairMemDomUpperData.spanUniv_2
  rw [Finset.univ_eq_empty]
  simp only [boxSum, Finset.toList_empty, List.map_nil, List.foldr_nil]

end ArtinLSeries.MeasurableSetIocIndicatorTheory

end
