module
public import P.BoxTileEstimates.ModulusFrames.Frame
import P.BoxTileEstimates.ModulusFrames.ZModGtCard
import P.BoxTileEstimates.ModulusFrames.XLeRange
import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace SdiffEqFilterSumBijTheory

theorem xLePrimes {x : ℝ} (hx : 10 ^ 6 ≤ x) : x ≤ ∑ P ∈ primesInProof_8 x (4 * x), Real.log P := by
  classical
  have hmem : ∀ P : Nat.Primes, P ∈ primesInProof_8 x (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 ∧ x ≤ (P : ℝ) := by
    intro P
    have h1 : P ∈ primesInProof_10 (4 * x) ↔ (P : ℕ) < ⌊4 * x⌋₊ + 1 :=
      (Finset.mem_subtype (p := Nat.Prime) (a := P)).trans Finset.mem_range
    exact (Finset.mem_filter (s := primesInProof_10 (4 * x)) (p := fun P : Nat.Primes => x ≤ (P : ℝ))).trans
      (and_congr_left' h1)
  have heq : ∑ P ∈ primesInProof_8 x (4 * x), Real.log P =
      ∑ p ∈ (Finset.range (⌊4 * x⌋₊ + 1)).filter (fun p : ℕ => p.Prime ∧ x ≤ (p : ℝ)), Real.log p := by
    refine Finset.sum_bij' (fun P _ => (P : ℕ)) (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · intro P hP
      rw [hmem] at hP
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hP.1, P.2, hP.2⟩
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_range] at hp
      exact (hmem _).2 ⟨hp.1, hp.2.2⟩
    · intro P _
      rfl
    · intro p _
      rfl
    · intro P _
      rfl
  rw [heq]
  exact ZeroFreeHalfPlane.ThetaGeThetaLeLog4MulXTheory.xLeRange hx

theorem subringBound_4 {x y : ℝ} (hy : 0 ≤ y) {P : Nat.Primes} (hP : P ∈ primesInProof_8 x y) : (P : ℝ) ≤ y := by
  have h1 : P ∈ primesInProof_10 y := (Finset.mem_filter.mp hP).1
  have h2 : (P : ℕ) < ⌊y⌋₊ + 1 :=
    Finset.mem_range.mp ((Finset.mem_subtype (p := Nat.Prime) (a := P)).mp h1)
  have h3 : (P : ℕ) ≤ ⌊y⌋₊ := by omega
  have h4 : ((P : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast h3
  exact h4.trans (Nat.floor_le hy)

theorem logBound_510 {Ps : Finset Nat.Primes} (f : Nat.Primes → ℝ) (X Y : ℝ)
    (hL : 0 < ∑ P ∈ Ps, Real.log P)
    (h : -X - (∑ P ∈ Ps, Real.log P) * Y ≤ ∑ P ∈ Ps, Real.log P * f P) :
    ∃ P ∈ Ps, -X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y ≤ f P := by
  by_contra hNeInProof
  push_neg at hNeInProof
  have hne' : Ps.Nonempty := by
    rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
    · rw [h0, Finset.sum_empty] at hL
      exact absurd hL (lt_irrefl 0)
    · exact h0
  have hlt : ∑ P ∈ Ps, Real.log P * f P <
      ∑ P ∈ Ps, Real.log P * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) :=
    Finset.sum_lt_sum_of_nonempty hne' fun P hP =>
      mul_lt_mul_of_pos_left (hNeInProof P hP) (Real.log_pos (by exact_mod_cast P.2.one_lt))
  rw [← Finset.sum_mul] at hlt
  have hinv := mul_inv_cancel₀ hL.ne'
  have e : (∑ P ∈ Ps, Real.log P) * (-X * (∑ P ∈ Ps, Real.log P)⁻¹ - Y) =
      -X - (∑ P ∈ Ps, Real.log P) * Y := by
    linear_combination (-X) * hinv
  linarith

theorem locEqFderivBound (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (N : ℕ) (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (t : ℝ)
    (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ) (X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1))
    (hX : IsUniformLocal fun ω k => X k ω) (g : mixedRenamingGroup) :
    w.rootInProof_3 P (w.spanUniv_7 N J fun k => moveVar g (X k)) (w.fderivBound N t Ω P A fun k => moveVar g (X k)) =
      w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N t Ω P A X) := by
  have hU : ∀ k, IsUniformLocal (X k) := ((iffCardSubmoduleIndep (E := X)).mp hX).1
  have hArtinLSeriesIdentity_3 : w.spanUniv_7 N J (fun k => moveVar g (X k)) = g • w.spanUniv_7 N J X := by
    unfold PairMemDomUpperData.spanUniv_7 PairMemDomUpperData.spanUniv_2
    rw [spanIdentity_2]
    refine congrArg (boxSum Finset.univ) (funext fun k => ?_)
    exact ((J k.1).eqv g (X k) (hU k)).symm
  have hAevalNeZero_3 : w.fderivBound N t Ω P A (fun k => moveVar g (X k)) = g • w.fderivBound N t Ω P A X := by
    unfold PairMemDomUpperData.fderivBound
    rw [spanIdentity_2]
    refine congrArg (boxSum _) (funext fun k => ?_)
    have hl : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) :=
      Loc.comp (hU k).1 (fun v : ZMod (q k.1) => ((v.val : ZMod (P : ℕ)), v.val / Ω k.1))
    rw [smul_comm g t.toNNReal, locIdentity g hl]
    rfl
  have e1 := w.A.placeEq P g (w.fderivBound N t Ω P A X) (w.spanUniv_7 N J X) ((w.A.pl P).isUnitIffEval (w.fderivBound N t Ω P A X))
  unfold PairMemDomUpperData.rootInProof_3
  rw [hArtinLSeriesIdentity_3, hAevalNeZero_3, GaussianGeometry.arithmeticActionLeftMulMatrix, GaussianGeometry.arithmeticActionLeftMulMatrix, e1.1, e1.2]

end SdiffEqFilterSumBijTheory

theorem primesBound_3 {T : ℝ} (hT : 4 * 10 ^ 6 ≤ T) (E : Finset Nat.Primes)
    (hE : (E.card : ℝ) * Real.log T ≤ T / 8) :
    T / 8 ≤ ∑ P ∈ primesInProof_8 (T / 4) T \ E, Real.log P := by
  classical
  have hx : (10 : ℝ) ^ 6 ≤ T / 4 := by linarith
  have hENNRealGt := SdiffEqFilterSumBijTheory.xLePrimes hx
  rw [show 4 * (T / 4) = T by ring] at hENNRealGt
  have hT0Impl : 0 ≤ T := by linarith
  have hsplit := Finset.sum_filter_add_sum_filter_not (primesInProof_8 (T / 4) T) (fun P => P ∈ E)
    fun P : Nat.Primes => Real.log P
  have hinImpl : ∑ P ∈ (primesInProof_8 (T / 4) T).filter (fun P => P ∈ E), Real.log P ≤ (E.card : ℝ) * Real.log T := by
    calc ∑ P ∈ (primesInProof_8 (T / 4) T).filter (fun P => P ∈ E), Real.log P
        ≤ ∑ P ∈ (primesInProof_8 (T / 4) T).filter (fun P => P ∈ E), Real.log T :=
          Finset.sum_le_sum fun P hP => Real.log_le_log (by exact_mod_cast P.2.pos)
            (SdiffEqFilterSumBijTheory.subringBound_4 hT0Impl (Finset.mem_filter.mp hP).1)
      _ = (((primesInProof_8 (T / 4) T).filter (fun P => P ∈ E)).card : ℝ) * Real.log T := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (E.card : ℝ) * Real.log T := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
          exact_mod_cast Finset.card_le_card fun P hP => (Finset.mem_filter.mp hP).2
  rw [Finset.sdiff_eq_filter]
  linarith

theorem zModMemCard (hH : NeZeroMeasurableConditionCondition) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.AtTopMeasureCondition sc (q α) (a α)) (A : Finset σ) (Ps : Finset Nat.Primes),
      Ps ⊆ primesInProof_8 (sc.T / 4) sc.T → sc.T / 8 ≤ ∑ P ∈ Ps, Real.log P →
    ∃ P ∈ Ps, ∀ X : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal (fun ω k => X k ω) →
      N * ∑ α ∈ A, rangeIoi_8 sc.n (a α) - 2 * ((Fintype.card σ * N : ℕ) : ℝ) * g.β / z ^ 2 ≤
        w.rootInProof_3 P (w.spanUniv_7 N J X) (w.fderivBound N (expInProof_25 sc g) Ω P A X) := by
  obtain ⟨c₂, c₀, hlev⟩ := zModGtCard_3 hH
  refine ⟨max c₀ (c₂ + 3), ?_⟩
  intro c' hc' w hI sc g S z hM σ hσ hSqrtIdentity N a q Ω hq hF J A Ps hPs hENNRealGt
  have hc0 : c₀ ≤ c' := le_trans (le_max_left _ _) hc'
  have hc2Impl : c₂ + 3 ≤ c' := le_trans (le_max_right _ _) hc'
  have hz : (100 : ℝ) ≤ z := hM.hOneLeZ
  have hS : (100 : ℝ) ≤ S := hz.trans hM.mulLeDim
  have hS0 : 0 < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hβ : 0 < g.β := g.hValuePos
  have hPowEqBy_405 : S ^ c₂ * S ^ 3 ≤ sc.T := by
    rw [← pow_add]
    exact (pow_le_pow_right₀ hS1 hc2Impl).trans hM.hPowBound_19
  have subgroupInProof_18 : (10 : ℝ) ^ 6 ≤ sc.T := by
    have h3 : S ^ 3 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    have hmarkedImpl : (100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) hS 3
    have e : (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
    linarith [hM.hPowBound_19]
  have hLtOfLtOfLeIdentity : 0 < sc.T := by linarith
  have hL0Impl : 0 < ∑ P ∈ Ps, Real.log P := by linarith
  by_cases hex : ∃ X₀ : ∀ k : σ × Fin N, MixedSampleSpace → ZMod (q k.1), IsUniformLocal fun ω k => X₀ k ω
  swap
  · push_neg at hex
    obtain ⟨P, hP⟩ : Ps.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Ps with h0 | h0
      · rw [h0, Finset.sum_empty] at hL0Impl
        exact absurd hL0Impl (lt_irrefl 0)
      · exact h0
    exact ⟨P, hP, fun X hX => absurd hX (hex X)⟩
  obtain ⟨X₀, hValuationIdentity_3⟩ := hex
  have hrange : ∀ P ∈ Ps, 3 * Real.exp (g.K * g.η) ≤ (P : ℝ) ∧ (P : ℝ) ≤ sc.T := by
    intro P hP
    have hmem := hPs hP
    have h1 : sc.T / 4 ≤ (P : ℝ) := (Finset.mem_filter.mp hmem).2
    have h2 := SdiffEqFilterSumBijTheory.subringBound_4 hLtOfLtOfLeIdentity.le hmem
    have h3 := hM.expBound_4
    constructor <;> linarith
  have hl := hlev c' hc0 w hI sc g S z hM σ N a q Ω hF J A Ps hrange X₀ hValuationIdentity_3
  obtain ⟨matrixDim, hMr⟩ : ∃ matrixDim : ℝ, matrixDim = ((Fintype.card σ * N : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hMr] at hl ⊢
  obtain ⟨P, hP, hSubringGtMvPolynomial⟩ := SdiffEqFilterSumBijTheory.logBound_510 (Ps := Ps)
    (fun P => w.rootInProof_3 P (w.spanUniv_7 N J X₀) (w.fderivBound N (expInProof_25 sc g) Ω P A X₀) -
      N * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2))
    (2 * matrixDim * g.β * S ^ c₂) (matrixDim * g.β / S ^ 3) hL0Impl (by refine le_trans (le_of_eq ?_) hl; ring)
  refine ⟨P, hP, fun X hX => ?_⟩
  obtain ⟨gg, hgg⟩ := IsUniformLocal.conj hValuationIdentity_3 hX
  have hXEqCore : X = fun k => moveVar gg (X₀ k) := by
    funext k ω
    exact (congrFun (congrFun hgg ω) k).symm
  subst hXEqCore
  rw [SdiffEqFilterSumBijTheory.locEqFderivBound w N J (expInProof_25 sc g) Ω P A X₀ hValuationIdentity_3 gg]
  have hu : 0 ≤ matrixDim * g.β := mul_nonneg (by rw [hMr]; positivity) hβ.le
  have hA : S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ ≤ 8 / S ^ 3 := by
    rw [← div_eq_mul_inv, div_le_div_iff₀ hL0Impl (by positivity)]
    linarith
  have depInProof_132 : 17 / S ^ 3 ≤ 1 / z ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hCoeffMemS : z ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (by linarith) hM.mulLeDim 2
    have hS2 : 100 * S ^ 2 ≤ S * S ^ 2 := mul_le_mul_of_nonneg_right hS (sq_nonneg S)
    have e : S * S ^ 2 = S ^ 3 := by ring
    nlinarith [sq_nonneg z]
  have e1 := mul_le_mul_of_nonneg_left hA (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hu)
  have e2 := mul_le_mul_of_nonneg_left depInProof_132 hu
  have hneg : 2 * matrixDim * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ + matrixDim * g.β / S ^ 3 ≤ matrixDim * g.β / z ^ 2 := by
    have r1 : 2 * matrixDim * g.β * S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹ =
        2 * (matrixDim * g.β) * (S ^ c₂ * (∑ P ∈ Ps, Real.log P)⁻¹) := by ring
    have r2 : 2 * (matrixDim * g.β) * (8 / S ^ 3) + matrixDim * g.β / S ^ 3 = matrixDim * g.β * (17 / S ^ 3) := by ring
    have addBound : matrixDim * g.β / z ^ 2 = matrixDim * g.β * (1 / z ^ 2) := by ring
    rw [r1, addBound]
    linarith
  have hsum : (N : ℝ) * ∑ α ∈ A, (rangeIoi_8 sc.n (a α) - g.β / z ^ 2) =
      N * ∑ α ∈ A, rangeIoi_8 sc.n (a α) - N * ((A.card : ℝ) * (g.β / z ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    ring
  have hcard : (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ matrixDim * g.β / z ^ 2 := by
    have hc : (A.card : ℝ) ≤ Fintype.card σ := by exact_mod_cast Finset.card_le_univ A
    have hqz : 0 ≤ g.β / z ^ 2 := div_nonneg hβ.le (sq_nonneg z)
    calc (N : ℝ) * ((A.card : ℝ) * (g.β / z ^ 2)) ≤ N * ((Fintype.card σ : ℝ) * (g.β / z ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hqz) (Nat.cast_nonneg N)
      _ = matrixDim * g.β / z ^ 2 := by
          rw [hMr]
          push_cast
          ring
  have e3Impl : 2 * matrixDim * g.β / z ^ 2 = 2 * (matrixDim * g.β / z ^ 2) := by ring
  rw [e3Impl]
  linarith

end ArtinLSeries
