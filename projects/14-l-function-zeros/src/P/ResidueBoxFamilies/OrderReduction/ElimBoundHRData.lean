module
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLePrimes
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeDist
import P.GaloisPrimeEstimates.DigitExpansions.IsRatLeSqrt
import P.GaloisPrimeEstimates.ScaleParameters.DistHS
import P.ResidueGeometry.UnipotentAveraging.DistBound
import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.ResidueBoxFamilies.OrderReduction.RationalPointGtLog
import P.ResidueBoxFamilies.OrderReduction.RationalPointFamZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

namespace FamilyOperations

structure ElimBoundHRData (S S₁ δ : ℝ) : Prop where
  hPowLeS : 100 ≤ S
  hPowBound_6 : 10 ^ 9 ≤ S₁
  hSBound : S₁ ≤ S
  hPowLeS_2 : S₁ ^ 8 ≤ S
  hLe_9 : 1 / S₁ ≤ δ
  hOneBound : δ ≤ 1
  elimBound : ∃ ω : TotalDegreeRegularCondition, S ^ 140 ≤ ω.Λ

section One

variable {Γ Γ' Φ Θ : Type} [Fintype Γ] [Fintype Γ'] [Fintype Φ] [Fintype Θ]

theorem rationalPoint {y : FamImpl w Γ} {R R' D D' o o' : ℝ} (h : RationalPointInProof y R D o) (hR : R ≤ R') (hD : D ≤ D')
    (ho : o ≤ o') : RationalPointInProof y R' D' o' := by
  exact fun X hX => PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ (h X hX) hR hD ho

theorem rationalPointComapSubmodule {f : Γ' → Γ} (hf : SubmoduleCondition_3 f) {y : FamImpl w Γ} {R D o : ℝ} (h : RationalPointInProof y R D o) :
    RationalPointInProof (comapSubmodule f hf y) R D o := by
  exact fun X hX => h _ (comapGt hf X hX)

theorem rationalPointSmul {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (c : ℝ≥0) (hc : (c : ℝ) ≤ S₁) {y : FamImpl w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (y.smul c) (c * R + δ) (c * D + S₁ ^ 6 * Real.log S) (c * o + δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by have := hr.hPowBound_6; positivity) hr.hLe_9
  have differentiableOnEqExp : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
  have h6Impl : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (pow_nonneg (by linarith [hr.hPowBound_6]) 6) differentiableOnEqExp
  refine ⟨c • r, (IsRat.smul w.bGt hr' c).mono (by linarith) (by linarith), ?_⟩
  show dist (c • r) (c • y.Y X) ≤ c * o + δ
  rw [RadialMetricAction.distIdentity]
  have := mul_le_mul_of_nonneg_left hd (NNReal.coe_nonneg c)
  linarith

theorem rationalPointLog {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (φ : Γ → Θ) {σ : ℝ}
    (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : ∀ X : MixedSampleSpace → Γ, IsUniformLocal X → H (fun o => φ (X o)) ≤ σ ^ 2) {y : FamImpl w Γ}
    {R D o : ℝ} (hR : R ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (distDistBound ρ φ y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 1) * δ) := by
  intro X hX
  obtain ⟨r, hr', hd⟩ := h X hX
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  have hS := hr.hPowLeS
  have hS₁ := hr.hPowBound_6
  have hSBound_8 := hr.hSBound
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hδ1 := hr.hOneBound
  have differentiableOnEqExp : 0 < Real.log S := Real.log_pos (by linarith)
  have hZImpl : Loc fun o => φ (X o) := hX.1.comp φ
  obtain ⟨s, hs, hsdImpl, -⟩ := isRatLePrimes w.bGt hZImpl hσ hValueNonneg hδ1 (hH X hX)
  have kInProof : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have hFieldSimpIdentity : σ / δ ≤ S₁ ^ 2 := by
    rw [div_le_iff₀ hValueNonneg]
    have : 1 ≤ S₁ * δ := by
      have hMulBound_32 := hr.hLe_9
      rw [div_le_iff₀ (by linarith)] at hMulBound_32
      linarith
    nlinarith
  have hln : Real.log (σ / δ) ≤ S₁ ^ 2 :=
    (Real.log_le_sub_one_of_pos (div_pos (by linarith) hValueNonneg)).trans (by linarith)
  have hLogEqLogNonneg_26 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ hValueNonneg]; linarith)
  set ValuationSubringOverCondition := 20 * σ * (1 + Real.log (σ / δ)) with hRs
  have hValueNonneg_81 : 0 ≤ ValuationSubringOverCondition := by positivity
  have hPowEqBy_144 : ρ * ValuationSubringOverCondition ≤ 40 * S₁ ^ 4 := by
    have h1 : ValuationSubringOverCondition ≤ 20 * S₁ * (1 + S₁ ^ 2) := by
      rw [hRs]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    calc ρ * ValuationSubringOverCondition ≤ S₁ * (20 * S₁ * (1 + S₁ ^ 2)) := mul_le_mul hρ h1 hValueNonneg_81 (by linarith)
      _ ≤ 40 * S₁ ^ 4 := by nlinarith
  have hBBound_9 : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 := by
    calc ρ * (2000 * (σ + 1)) ≤ S₁ * (2000 * (S₁ + 1)) := mul_le_mul hρ (by linarith) (by positivity) (by linarith)
      _ ≤ 4000 * S₁ ^ 2 := by nlinarith
  have frameInProof_12 : 100 ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hS 5]
  have mvPolynomialInProof_11 : S₁ ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by linarith) hSBound_8 4
  have hPowEqPowNonneg_21 : 100 * S ^ 4 ≤ S ^ 5 := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ S by linarith) 4]
  have hSLeMul : S ≤ S ^ 5 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (show (1 : ℝ) ≤ S by linarith) 4]
  have hinv : 1 / S ^ 5 ≤ δ := by
    refine le_trans ?_ hr.hLe_9
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hValueNonneg_27 : (S ^ 5) ^ 10 ≤ ω.Λ := by
    rw [← pow_mul]
    exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num)) hΛ
  have hDle : D ≤ S ^ 5 := by linarith
  obtain ⟨u, hu, hud, -⟩ := isRatLeDist w.bGt ω frameInProof_12 hinv hδ1 (by linarith) (by nlinarith) hDle
    (by nlinarith) hValueNonneg_27 hr' (IsRat.smul w.bGt hs ρ)
  have hLogIdentity_35 : Real.log (S ^ 5) = 5 * Real.log S := by rw [Real.log_pow]; norm_num
  rw [hLogIdentity_35] at hu
  refine ⟨u, hu.mono ?_ ?_, ?_⟩
  · have : (ρ : ℝ) * ValuationSubringOverCondition = 20 * ρ * σ * (1 + Real.log (σ / δ)) := by rw [hRs]; ring
    linarith
  · have h3 : (1 : ℝ) ≤ S₁ ^ 3 := one_le_pow₀ (by linarith)
    have h4 : S₁ ≤ S₁ ^ 4 := by
      calc S₁ = S₁ * 1 := by ring
        _ ≤ S₁ * S₁ ^ 3 := mul_le_mul_of_nonneg_left h3 (by linarith)
        _ = S₁ ^ 4 := by ring
    have hR1 : R + ρ * ValuationSubringOverCondition + 1 ≤ 42 * S₁ ^ 4 := by linarith
    have hl1Impl : 1 ≤ Real.log S := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      linarith [Real.exp_one_lt_d9]
    have hL0Impl : 0 ≤ Real.log S := by linarith
    have hA : ρ * (2000 * (σ + 1)) ≤ 4000 * S₁ ^ 2 * Real.log S :=
      hBBound_9.trans (le_mul_of_one_le_right (by positivity) hl1Impl)
    have hB : 10 ^ 4 * (R + ρ * ValuationSubringOverCondition + 1) * (5 * Real.log S) ≤ 10 ^ 4 * (42 * S₁ ^ 4) * (5 * Real.log S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR1 (by norm_num)) (by linarith)
    have h2 : (10 : ℝ) ^ 18 ≤ S₁ ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) hS₁ 2
      norm_num at this ⊢
      linarith
    have zModCastHom_3 : S₁ ^ 2 ≤ S₁ ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h6Impl : (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 6 := by
      have := mul_le_mul_of_nonneg_right h2 (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
      calc (10 : ℝ) ^ 18 * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
        _ = S₁ ^ 6 := by ring
    have hC : 4000 * S₁ ^ 2 + 10 ^ 4 * (42 * S₁ ^ 4) * 5 ≤ S₁ ^ 6 := by linarith
    have extInProof_5 := mul_le_mul_of_nonneg_right hC hL0Impl
    have hfin : ρ * (2000 * (σ + 1)) + 10 ^ 4 * (R + ρ * ValuationSubringOverCondition + 1) * (5 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
      nlinarith
    linarith
  · show dist u (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o)) ≤ o + (2 * ρ + 1) * δ
    have h1 := RadialMetricAction.distBound r (ρ • s) (y.Y X) (ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o))
    rw [RadialMetricAction.distIdentity] at h1
    have h2 := mul_le_mul_of_nonneg_left hsdImpl kInProof
    have h3 := dist_triangle u (r ⊞₂ ρ • s) (y.Y X ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry fun o => φ (X o))
    nlinarith

theorem rationalPointPush [Nonempty Φ] {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) {y : FamImpl w (Γ × Φ)} {R D o : ℝ} (hR : R ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) : RationalPointInProof (push y) (R + δ) (D + S₁ ^ 6 * Real.log S) (o + 2 * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := isRatLeSqrt Φ hX.1
  have evalInProof_31 : IsUniformLocal (pairVariables X U) := indepIff.2 ⟨hX, hU, hind.symm⟩
  rw [pushIdentity y X U evalInProof_31]
  obtain ⟨r, hr', hd⟩ := h _ evalInProof_31
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  have hS := hr.hPowLeS
  have hS₁ := hr.hPowBound_6
  have hSBound_8 := hr.hSBound
  have hpowImpl : S₁ ^ 5 ≤ S := le_trans (pow_le_pow_right₀ (by linarith [hr.hPowBound_6]) (by norm_num)) hr.hPowLeS_2
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by positivity) hr.hLe_9
  have hδ1 := hr.hOneBound
  have hMulEqFieldSimp : 1 ≤ S₁ * δ := by
    have hMulBound_32 := hr.hLe_9
    rw [div_le_iff₀ (by linarith)] at hMulBound_32
    linarith
  set a : ℝ := 2 * S₁ / δ with ha
  have ha0 : 0 ≤ a := by positivity
  have hMulEqFieldSimp_9 : a * δ = 2 * S₁ := by rw [ha]; field_simp
  have haS : a ≤ 2 * S₁ ^ 2 := by
    rw [ha, div_le_iff₀ hValueNonneg]
    nlinarith
  set N : ℕ := ⌈a ^ 2⌉₊ + 1 with hN
  have inlInr : 0 < N := Nat.succ_pos _
  have hNa : a ^ 2 ≤ (N : ℝ) := by
    rw [hN]
    push_cast
    linarith [Nat.le_ceil (a ^ 2)]
  have hNle : (N : ℝ) ≤ 4 * S₁ ^ 4 + 2 := by
    rw [hN]
    push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 by positivity)
    have h2 : a ^ 2 ≤ (2 * S₁ ^ 2) ^ 2 := pow_le_pow_left₀ ha0 haS 2
    nlinarith
  have h4 : (2 : ℝ) ≤ S₁ ^ 4 := by nlinarith [one_le_pow₀ (n := 3) (show (1 : ℝ) ≤ S₁ by linarith)]
  have h5 : 5 * S₁ ^ 4 ≤ S₁ ^ 5 := by
    have := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ S₁ by linarith) (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 5 * S₁ ^ 4 ≤ S₁ * S₁ ^ 4 := this
      _ = S₁ ^ 5 := by ring
  have hNS : (N : ℝ) ≤ S := by linarith
  have hinv : 1 / S ≤ δ := le_trans (one_div_le_one_div_of_le (by linarith) hSBound_8) hr.hLe_9
  obtain ⟨u, hu, hud, -⟩ := isRatLeSqrt_3 w.bGt ω hS hinv hδ1 (by linarith) (by linarith) hX.1 hr' inlInr hNS
    one_pos le_rfl hΛ
  have hsq : a ≤ Real.sqrt N := by
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha0).symm
      _ ≤ Real.sqrt N := Real.sqrt_le_sqrt hNa
  have hSqrtEqMulNonneg : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast inlInr)
  have hproj : 2 * R / Real.sqrt N ≤ δ := by
    rw [div_le_iff₀ hSqrtEqMulNonneg]
    nlinarith
  refine ⟨u, hu.mono le_rfl ?_, ?_⟩
  · have hl1Impl : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
    have realInProof_33 : (N : ℝ) * (R + 1) ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by
      rcases le_or_gt 0 (R + 1) with h0 | h0
      · exact mul_le_mul hNle (by linarith) h0 (by positivity)
      · have : (N : ℝ) * (R + 1) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h0.le
        have : 0 ≤ (4 * S₁ ^ 4 + 2) * (S₁ + 1) := by positivity
        linarith
    have h6Impl : 4 * 10 ^ 5 * ((4 * S₁ ^ 4 + 2) * (S₁ + 1)) ≤ S₁ ^ 6 := by
      have e1 : (4 * S₁ ^ 4 + 2) * (S₁ + 1) ≤ 10 * S₁ ^ 5 := by nlinarith
      have e2 : 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ ^ 6 := by
        have := mul_le_mul_of_nonneg_right (show (4 * 10 ^ 6 : ℝ) ≤ S₁ by linarith)
          (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
        calc 4 * 10 ^ 6 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
          _ = S₁ ^ 6 := by ring
      linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left realInProof_33 (by norm_num : (0 : ℝ) ≤ 4 * 10 ^ 5)) hl1Impl
    have := mul_le_mul_of_nonneg_right h6Impl hl1Impl
    nlinarith
  · have h1 := MatrixTranslateIsSymmPhaseCases.distBound_34 X r (y.Y (pairVariables X U))
    have h2 := dist_triangle u (projFixedByStabilizer X r) (projFixedByStabilizer X (y.Y (pairVariables X U)))
    linarith

theorem rationalPointUnivCard {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) {σ : ℝ} (hσ : 1 ≤ σ)
    (hPowIdentity_12 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {y : FamImpl w Γ} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (univCard θ y) (R + 20 * θ * σ * (1 + Real.log (σ / δ)) + 1) (D + S₁ ^ 6 * Real.log S)
      (o + (2 * θ + 3) * δ) := by
  have hro : OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData S S₁ δ := ⟨hr.hPowBound_6, hr.hPowLeS_2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hPowBound_6]) (by linarith [hr.hPowBound_6])) hr.hLe_9, hr.hOneBound, hr.elimBound⟩
  intro X hX
  have hValueNonneg : 0 < δ := lt_of_lt_of_le (by have := hr.hPowBound_6; positivity) hr.hLe_9
  have hS : 0 ≤ S := by linarith [hr.hPowLeS]
  have hη : 1 / (8 * S₁) ≤ δ / 2 := by
    have h := hr.hLe_9
    rw [div_le_iff₀ (by linarith [hr.hPowBound_6])] at h
    rw [div_le_div_iff₀ (by linarith [hr.hPowBound_6]) (by norm_num)]
    linarith
  have hA := OneDivLeOneDivOfLeCoeNonnegTheory.logInProof_43 hro hη (by linarith [hr.hOneBound]) hX (y.fix X hX) θ hθ hσ hPowIdentity_12 hH (h X hX)
    (by linarith [hr.hOneBound]) (by linarith)
  have idealInProof_70 : 0 ≤ (θ : ℝ) * δ := mul_nonneg (NNReal.coe_nonneg θ) hValueNonneg.le
  exact PairMemDomUpperData.IsHomogeneousSubalgebraCondition.mono _ hA (by linarith [hr.hOneBound]) le_rfl (by linarith)

theorem rationalPointGtLog_2 {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) {N : ℕ} (hN : 1 ≤ N) {y : FamImpl w Γ} {R D o : ℝ}
    (hR : N * (R + 1) ≤ S₁) (hD : N * D + N * S₁ ^ 6 * Real.log S ≤ S) (h : RationalPointInProof y R D o) :
    RationalPointInProof (FamImpl.productSubmodules fun _ : Fin N => y) (N * (R + δ)) (N * D + N * S₁ ^ 6 * Real.log S) (N * (o + δ)) := by
  obtain ⟨ω, hΛ⟩ := hr.elimBound
  exact SumMapToListFoldrConsTheory.rationalPointGtLog hr.hPowLeS hr.hPowBound_6 hr.hSBound hr.hLe_9 hr.hOneBound ω hΛ hN hR hD h

end One

section ZModCarrier

variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem rationalPointRestrict {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁) (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2)
    {y : FamImpl w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (restrictImpl ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  have hro : OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData S S₁ δ := ⟨hr.hPowBound_6, hr.hPowLeS_2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hPowBound_6]) (by linarith [hr.hPowBound_6])) hr.hLe_9, hr.hOneBound, hr.elimBound⟩
  exact OneDivLeOneDivOfLeCoeNonnegTheory.rationalPointRestrict_2 hro hr.hLe_9 ρ hρ q' hσ hPowIdentity_12 hH hR hR' hD h

theorem rationalPointFamZMod {S S₁ δ : ℝ} (hr : ElimBoundHRData S S₁ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁) (q' : σ' → ℕ)
    [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (hPowIdentity_12 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : FamImpl w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : RationalPointInProof y R D o) :
    RationalPointInProof (famZMod_2 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  have hro : OneDivLeOneDivOfLeCoeNonnegTheory.ParWidthFactorialBoundTestData S S₁ δ := ⟨hr.hPowBound_6, hr.hPowLeS_2,
    le_trans (one_div_le_one_div_of_le (by linarith [hr.hPowBound_6]) (by linarith [hr.hPowBound_6])) hr.hLe_9, hr.hOneBound, hr.elimBound⟩
  exact OneDivLeOneDivOfLeCoeNonnegTheory.rationalPointFamZMod_4 hro hr.hLe_9 θ hθ q' hσ hPowIdentity_12 hH hR hR' hD h

end ZModCarrier

end FamilyOperations

end ArtinLSeries
