module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EntryLoc
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod
import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.IsRat
import P.ResidueGeometry.UnipotentAveraging.RankFuncCarrier

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ShiftedCoefficientFamilies.LengthToListLengthMapTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem isRatLeAdd {S ε ValuationSubringOverCondition BsImpl δ K : ℝ} (ω : TotalDegreeRegularCondition) (hS : 100 ≤ S) (hε : 1 / S ≤ ε)
    (hε₁ : ε ≤ 1) (hΛ : S ^ 10 ≤ ω.Λ) (hValueNonneg_81 : 0 ≤ ValuationSubringOverCondition) (hValueNonneg_72 : 0 ≤ BsImpl) (hK0 : 0 ≤ K) (hRs : ValuationSubringOverCondition ≤ S)
    (hBs : BsImpl ≤ S) (l : List w.A.M.F) (hl : ∀ x ∈ l, ∃ s, IsRat w.d s ValuationSubringOverCondition BsImpl ∧ dist s x ≤ δ)
    (logInProof_159 : (l.length : ℝ) * (ValuationSubringOverCondition + ε) ≤ S) (hlB : (l.length : ℝ) * (BsImpl + K) ≤ S)
    (hK : 10 ^ 4 * ((l.length : ℝ) * (ValuationSubringOverCondition + ε) + 1) * Real.log S ≤ K) :
    ∃ u, IsRat w.d u (l.length * (ValuationSubringOverCondition + ε)) (l.length * (BsImpl + K)) ∧
      dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * (δ + ε) := by
  have hε0 : 0 ≤ ε := le_trans (by positivity) hε
  have hL : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  induction l with
  | nil => exact ⟨0, by simpa using IsRat.aevalIff w.bGt, by simp⟩
  | cons x t ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at logInProof_159 hlB hK ⊢
    have ht0Impl : (0 : ℝ) ≤ t.length := Nat.cast_nonneg _
    obtain ⟨s, hs, hsdImpl⟩ := hl x (by simp)
    have hAevalGt_2 : 10 ^ 4 * ((t.length : ℝ) * (ValuationSubringOverCondition + ε) + 1) * Real.log S ≤ K :=
      le_trans (by gcongr; nlinarith) hK
    obtain ⟨u', hu', hud⟩ := ih (fun y hy => hl y (by simp [hy])) (by nlinarith) (by nlinarith) hAevalGt_2
    obtain ⟨u, hu, hd, -⟩ := isRatLeDist w.bGt ω hS hε hε₁ hRs (by nlinarith) hBs (by nlinarith) hΛ
      hs hu'
    refine ⟨u, hu.mono (by nlinarith) ?_, ?_⟩
    · have : 10 ^ 4 * (ValuationSubringOverCondition + (t.length : ℝ) * (ValuationSubringOverCondition + ε) + 1) * Real.log S ≤ K :=
        le_trans (by gcongr; nlinarith) hK
      nlinarith
    · simp only [List.foldr_cons]
      have h1 := RadialMetricAction.distBound s u' x (t.foldr (· ⊞₂ ·) 0)
      have h2 := dist_triangle u (s ⊞₂ u') (x ⊞₂ t.foldr (· ⊞₂ ·) 0)
      nlinarith

private theorem zModGt_22 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}
    {q q' : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (v : SpecAlgebraicClosureCarrier) :
    SubmoduleCondition_3 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => zMod_23 a.2 (polynomialIdentityGt_2 v (lift a.1)) := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // zMod_23 a.2 (polynomialIdentityGt_2 v (lift a.1)) = c} ≃
      (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((polynomialIdentityGt_2 v (lift d) α : ℤ) : ZMod (q α))), by
        funext α; simp only [zMod_23]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [zMod_23] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {q q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

theorem rationalPointFamZMod_3 {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (v : SpecAlgebraicClosureCarrier) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ S₁)
    {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {Y : FamImpl w (∀ α, ZMod (q α))} {R D o : ℝ}
    (hR : R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1 ≤ S₁)
    (hD : D + (r + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9) (h : RationalPointInProof Y R D o) :
    RationalPointInProof (famZMod_10 (q' := q') v ρ₀ Y) (R + 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) + r + 1)
      (D + (r + 1) * S₁ ^ 6 * Real.log S) (o + (2 * (r + ρ₀) + r + 1) * δ) := by
  intro X hX
  show w.IsHomogeneousSubalgebraCondition (zModLift v ρ₀ Y X) _ _ _
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  have hS := hr.hPowLeS
  have hS₁ := hr.hPowBound_6
  have hSBound_8 := hr.hSBound
  have hIsRat_5 := hr.hPowLeS_2
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hδ1 := hr.hOneBound
  have kInProof : (0 : ℝ) ≤ ρ₀ := NNReal.coe_nonneg ρ₀
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hMulNonnegIdentity : (0 : ℝ) ≤ S₁ := by linarith
  have hS0 : (0 : ℝ) ≤ S := by linarith
  have hPowEqLeTrans_104 : S₁ ^ 2 ≤ S := le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hIsRat_5
  have hPowIdentity_498 : S₁ ≤ S₁ ^ 2 := by nlinarith
  have hPowEqLeSelfPow_32 : S ≤ S ^ 2 := by nlinarith
  have frameInProof_2 : (10 : ℝ) ^ 6 ≤ S ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 3
    norm_num at this ⊢; linarith
  have hByIdentity_97 : (10 : ℝ) ^ 6 ≤ S₁ ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10 ^ 9) hS₁ 4
    norm_num at this ⊢; linarith
  have hLogEqMulNonneg_14 : 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right hByIdentity_97 (pow_nonneg hMulNonnegIdentity 2)
    calc 10 ^ 6 * S₁ ^ 2 ≤ S₁ ^ 4 * S₁ ^ 2 := this
      _ = S₁ ^ 6 := by ring
  have hL1Impl : 1 ≤ Real.log S := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hL0Impl : 0 ≤ Real.log S := by linarith
  have hBallMembership : Real.log S ≤ S := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hFieldSimpIdentity : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ hValueNonneg]
    have : 1 ≤ S₁ * δ := by
      have hMulBound_32 := hr.hLe_9
      rw [div_le_iff₀ (by linarith)] at hMulBound_32
      linarith
    have h2 := mul_le_mul_of_nonneg_left this hMulNonnegIdentity
    calc σ ≤ S₁ * 1 := by linarith
      _ ≤ S₁ * (S₁ * δ) := h2
      _ = S₁ ^ 2 * δ := by ring
  have hLogEqLogNonneg_26 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  set ValuationSubringOverCondition := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  set BsImpl := 2000 * (σ + 1) with hBs
  have hValueNonneg_81 : 0 ≤ ValuationSubringOverCondition := by rw [hRs]; positivity
  have hValueNonneg_72 : 0 ≤ BsImpl := by rw [hBs]; linarith
  have hMulIdentity_501 : BsImpl ≤ 4000 * S₁ := by rw [hBs]; linarith
  set T := S ^ 5 with hT
  set ε := 1 / T with hε
  have hcoordEach_2 : 10 ^ 6 * S ^ 2 ≤ T := by
    have := mul_le_mul_of_nonneg_right frameInProof_2 (pow_nonneg hS0 2)
    calc 10 ^ 6 * S ^ 2 ≤ S ^ 3 * S ^ 2 := this
      _ = T := by rw [hT]; ring
  have hTBound_2 : 100 ≤ T := by linarith
  have hValueNonneg_27 : T ^ 10 ≤ ω.Λ := by
    rw [hT, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hεδ : 2 * ε ≤ δ := by
    have h1 : 2 * ε ≤ 1 / S := by
      rw [hε, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    exact h1.trans ((one_div_le_one_div_of_le (by linarith) hSBound_8).trans hr.hLe_9)
  have hSubMemPow : ε ≤ 1 := by linarith
  have hLogBound_47 : Real.log T = 5 * Real.log S := by rw [hT, Real.log_pow]; norm_num
  set K := 10 ^ 4 * (S₁ + 1) * Real.log T with hK
  have hLogEqMulLeMulOfNonnegRight : S₁ * Real.log S ≤ S₁ ^ 2 * Real.log S := mul_le_mul_of_nonneg_right hPowIdentity_498 hL0Impl
  have hK0 : 0 ≤ K := by rw [hK, hLogBound_47]; positivity
  have hLogEqBy_201 : K ≤ 10 ^ 5 * (S₁ * Real.log S) := by
    have h1 : Real.log S ≤ S₁ * Real.log S := le_mul_of_one_le_left hL0Impl (by linarith)
    rw [hK, hLogBound_47]; linarith
  have derivationInProof_134 : K ≤ 10 ^ 5 * S ^ 2 := by
    have h1 : S₁ * Real.log S ≤ S * S := mul_le_mul (by linarith) hBallMembership hL0Impl hS0
    have h2 : S * S = S ^ 2 := by ring
    linarith
  have hu : IsUniformLocal fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1)) := hX.comp (zModGt_22 v)
  obtain ⟨y₀, hy₀, hd₀⟩ := h _ hu
  have hR0Impl : 0 ≤ R := MatrixTranslateIsSymmPhaseCases.IsRat.rNonneg hy₀
  have hrR : (0 : ℝ) ≤ r * ValuationSubringOverCondition := mul_nonneg hr0 hValueNonneg_81
  have hRStrictBound : (0 : ℝ) ≤ ρ₀ * ValuationSubringOverCondition := mul_nonneg kInProof hValueNonneg_81
  have hAddEqBy_105 : R + (r * ValuationSubringOverCondition + ρ₀ * ValuationSubringOverCondition + ValuationSubringOverCondition) + r + 1 ≤ S₁ := by
    have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * ValuationSubringOverCondition + ρ₀ * ValuationSubringOverCondition + ValuationSubringOverCondition := by rw [hRs]; ring
    linarith
  have hrε : r * ε ≤ r := mul_le_of_le_one_right hr0 hSubMemPow
  have hAddIdentity_457 : (r : ℝ) * (ValuationSubringOverCondition + ε) = r * ValuationSubringOverCondition + r * ε := by ring
  have hIsRat_4 : (r : ℝ) ≤ S₁ := by linarith
  have hIsRat_6 : (ρ₀ : ℝ) ≤ S₁ := by linarith
  have hL2 : Loc fun o => (X o).2 := hX.1.comp Prod.snd
  have hH2 : H (fun o => (X o).2) ≤ σ ^ 2 := by
    refine (ZeroFreeHalfPlane.logBound_3 hL2).trans (le_trans (le_of_eq ?_) hH)
    rw [Fintype.card_pi]
    simp only [ZMod.card]
    push_cast
    rfl
  have hIsIntegralIdentity_7 : ∀ i, H (fun o => zMod_37 i (X o).2) ≤ σ ^ 2 := fun i =>
    (logIdentityCardBoundLe hL2 (fun a b hab => by simp only [hab])).trans hH2
  obtain ⟨s₀, hs₀, hBGt_6, -⟩ := isRatLePrimes w.bGt hL2 hσ hValueNonneg hδ1 hH2
  have frameInProof_3 : (r : ℝ) * (BsImpl + K) ≤ 2 * 10 ^ 5 * S ^ 2 := by
    have h1 : BsImpl + K ≤ 2 * 10 ^ 5 * (S₁ * S) := by
      have h2 : S₁ * Real.log S ≤ S₁ * S := mul_le_mul_of_nonneg_left hBallMembership hMulNonnegIdentity
      have h3 : S₁ ≤ S₁ * S := le_mul_of_one_le_right hMulNonnegIdentity (by linarith)
      linarith
    calc (r : ℝ) * (BsImpl + K) ≤ S₁ * (2 * 10 ^ 5 * (S₁ * S)) :=
          mul_le_mul hIsRat_4 h1 (by positivity) hMulNonnegIdentity
      _ = 2 * 10 ^ 5 * (S₁ ^ 2 * S) := by ring
      _ ≤ 2 * 10 ^ 5 * (S * S) := by gcongr
      _ = 2 * 10 ^ 5 * S ^ 2 := by ring
  have hlB : (r : ℝ) * (BsImpl + K) ≤ T := by linarith
  have hlen : ((((Finset.range r).toList.map
      (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2)).length : ℕ) : ℝ) = r := by
    rw [List.length_map, Finset.length_toList, Finset.card_range]
  have hFilterIdentity_2 := isRatLeAdd (w := w) (δ := δ) (K := K) ω hTBound_2 (le_of_eq hε.symm) hSubMemPow hValueNonneg_27
    hValueNonneg_81 hValueNonneg_72 hK0 (by linarith) (by linarith)
    ((Finset.range r).toList.map (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2))
    (by
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨i, -, rfl⟩ := hx
      obtain ⟨s, hs, hsdImpl, -⟩ := isRatLePrimes w.bGt (hX.1.comp fun a => zMod_37 i a.2) hσ hValueNonneg hδ1 (hIsIntegralIdentity_7 i)
      exact ⟨s, hs, hsdImpl⟩)
    (by rw [hlen]; linarith) (by rw [hlen]; exact hlB)
    (by rw [hlen, hK]; gcongr; all_goals linarith)
  rw [hlen] at hFilterIdentity_2
  obtain ⟨u₁, hu₁, hIsRat_10⟩ := hFilterIdentity_2
  have realInProof_68 := IsRat.smul w.bGt hs₀ ρ₀
  have hBBound_9 : (ρ₀ : ℝ) * BsImpl ≤ 4000 * S := by
    have h1 := mul_le_mul hIsRat_6 hMulIdentity_501 hValueNonneg_72 hMulNonnegIdentity
    have h2 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
    linarith
  obtain ⟨lamSubmodule, hu₂, hLamSubmoduleBGt, -⟩ := isRatLeDist w.bGt ω hTBound_2 (le_of_eq hε.symm) hSubMemPow (by linarith)
    (by linarith) hlB (by linarith) hValueNonneg_27 hu₁ realInProof_68
  have hb1 : 10 ^ 4 * (r * (ValuationSubringOverCondition + ε) + ρ₀ * ValuationSubringOverCondition + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hb2 : 10 ^ 4 * (R + (r * (ValuationSubringOverCondition + ε) + ρ₀ * ValuationSubringOverCondition + ε) + 1) * Real.log T ≤ K := by
    rw [hK]; gcongr; all_goals linarith
  have hAddIdentity_406 : r * (BsImpl + K) + ρ₀ * BsImpl + K ≤ T := by linarith
  have hbalanced : D ≤ T := by
    have : 0 ≤ (r + 1) * S₁ ^ 6 * Real.log S := by positivity
    linarith
  obtain ⟨u₃, hu₃, hBGtLeOfEq, -⟩ := isRatLeDist w.bGt ω hTBound_2 (le_of_eq hε.symm) hSubMemPow (by linarith)
    (by linarith) hbalanced (by linarith) hValueNonneg_27 hy₀ hu₂
  refine ⟨u₃, hu₃.mono ?_ ?_, ?_⟩
  · have : 20 * (r + ρ₀ + 1) * σ * (1 + Real.log (σ / δ)) = r * ValuationSubringOverCondition + ρ₀ * ValuationSubringOverCondition + ValuationSubringOverCondition := by rw [hRs]; ring
    rw [this]
    linarith
  · have hA1 : BsImpl + K ≤ S₁ ^ 6 * Real.log S := by
      have h1 : S₁ ≤ S₁ * Real.log S := le_mul_of_one_le_right hMulNonnegIdentity hL1Impl
      have h2 := mul_le_mul_of_nonneg_right hLogEqMulNonneg_14 hL0Impl
      linarith
    have hA2 : ρ₀ * BsImpl + 2 * K ≤ S₁ ^ 6 * Real.log S := by
      have h1 := mul_le_mul hIsRat_6 hMulIdentity_501 hValueNonneg_72 hMulNonnegIdentity
      have h3 : S₁ ^ 2 ≤ S₁ ^ 2 * Real.log S := le_mul_of_one_le_right (by positivity) hL1Impl
      have h2 := mul_le_mul_of_nonneg_right hLogEqMulNonneg_14 hL0Impl
      have h4 : S₁ * (4000 * S₁) = 4000 * S₁ ^ 2 := by ring
      have h5 : 0 ≤ S₁ ^ 2 * Real.log S := by positivity
      linarith
    have hA3 := mul_le_mul_of_nonneg_left hA1 hr0
    linarith
  · have h1 := RadialMetricAction.distBound y₀ lamSubmodule (Y.Y fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1)))
      (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) ⊞₂
        ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => (X o).2)
    have h2 := RadialMetricAction.distBound u₁ (ρ₀ • s₀)
      (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2))
      (ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => (X o).2)
    rw [RadialMetricAction.distIdentity] at h2
    have h3 := mul_le_mul_of_nonneg_left hBGt_6 kInProof
    have h4 := dist_triangle u₃ (y₀ ⊞₂ lamSubmodule) ((Y.Y fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1))) ⊞₂
      (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) ⊞₂
        ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => (X o).2))
    have h5 := dist_triangle lamSubmodule (u₁ ⊞₂ ρ₀ • s₀)
      (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) ⊞₂
        ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => (X o).2)
    have hbF : boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) =
        ((Finset.range r).toList.map (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2)).foldr
          (· ⊞₂ ·) 0 := rfl
    rw [← hbF] at hIsRat_10
    have h6Impl := mul_le_mul_of_nonneg_left hεδ hr0
    have h7 : 0 ≤ (r : ℝ) * δ := mul_nonneg hr0 hValueNonneg.le
    have h8Impl : 0 ≤ (ρ₀ : ℝ) * δ := mul_nonneg kInProof hValueNonneg.le
    show dist u₃ ((Y.Y fun o => zMod_23 (X o).2 (polynomialIdentityGt_2 v (lift (X o).1))) ⊞₂
      (boxSum (Finset.range r) (fun i => entropyFiltration w.A.toGaussianGeometry fun o => zMod_37 i (X o).2) ⊞₂
        ρ₀ • entropyFiltration w.A.toGaussianGeometry fun o => (X o).2)) ≤ _
    linarith

end ArtinLSeries.ShiftedCoefficientFamilies.LengthToListLengthMapTheory
