import Mathlib
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.DifferentiableOnVanishingIdeal
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.Zmultiples
import P.SiegelSubdomainBounds.SiegelReductionTheory.HselfUnfold
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.IsUnitDet
import P.SiegelSubdomainBounds.SiegelReductionTheory.IsSymmIsSymm
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.FromBlocksHc
import P.SiegelSubdomainBounds.SiegelReductionTheory.HcommSubmodule
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubmoduleMatrix
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.NormLeB
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.EvalIdentity
import P.SiegelSubdomainBounds.SubdomainZeroEstimates.PowGt

set_option autoImplicit false
noncomputable section
namespace SiegelModularVarieties
open Matrix Complex
variable {g : ℕ}

private lemma mulIdentity_12 (a b : matrixSymplecticGroup g ℤ) : derivationInProof (a * b) = derivationInProof a * derivationInProof b := by
  simp only [derivationInProof]
  exact Matrix.map_mul (f := Int.castRingHom ℚ)

private lemma oneIdentity_5 : derivationInProof (1 : matrixSymplecticGroup g ℤ) = 1 := by
  simp [derivationInProof]

private lemma arithmeticActionIdentity (a b : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) :
    arithmeticActionImpl (a * b).1 τ = arithmeticActionImpl a.1 (arithmeticActionImpl b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [h1, h1, h1, Submonoid.coe_mul, mulIdentity_12]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma arithmeticActionMembership (a : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl a.1 τ ∈ pNeEval g := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [h1]
  exact ((h4 _ (h2 a).1).2 τ hτ).1

private lemma arithmeticActionEqEval {τ : Pt g} : arithmeticActionImpl (1 : submoduleAddSubmonoid g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := zmultiplesInProof g
  rw [h1, OneMemClass.coe_one, oneIdentity_5]
  exact (h3 τ).1

private lemma invMemInvMulCancelEq (a : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl a⁻¹.1 (arithmeticActionImpl a.1 τ) = τ := by
  rw [← arithmeticActionIdentity _ _ hτ, inv_mul_cancel, arithmeticActionEqEval]

private lemma arithmeticActionIdentity_50 (a : submoduleAddSubmonoid g) {τ : Pt g} (hτ : τ ∈ pNeEval g) : arithmeticActionImpl a.1 (arithmeticActionImpl a⁻¹.1 τ) = τ := by
  rw [← arithmeticActionIdentity _ _ hτ, mul_inv_cancel, arithmeticActionEqEval]

private lemma continuousOnArithmeticAction (a : submoduleAddSubmonoid g) : ContinuousOn (arithmeticActionImpl a.1) (pNeEval g) := by
  obtain ⟨h1, h2, -, h4⟩ := zmultiplesInProof g
  rw [show arithmeticActionImpl a.1 = castToBlocks (derivationInProof a.1) from funext (h1 a.1)]
  exact (h4 _ (h2 a).1).1

private lemma traceIdentity_53 (σ : Pt g) (S : Matrix (Fin g) (Fin g) ℝ) (z : ℂ)
    (B : Matrix (Fin g) (Fin g) ℤ) :
    relBoundArithmeticAction (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ)) = relBoundArithmeticAction σ + z.im * S.trace := by
  simp [relBoundArithmeticAction, Matrix.trace, Finset.sum_add_distrib, Finset.mul_sum]

private lemma expLePow_17 {δ C₁ η t τS : ℝ} (m k : ℕ) (hδ : 0 < δ) (hC : δ ≤ C₁) (hη : 0 < η)
    (ht : Real.log (4 * (C₁ / δ) ^ (2 * (m + 1))) / (δ * η ^ 2) ≤ t) (hS : η * t ≤ τS) :
    C₁ ^ (2 * (m * (k + 1) + k)) * Real.exp (-(δ * (k + 1) * τS * η)) ≤
      δ ^ (2 * (m * (k + 1) + k)) / 4 := by
  set q := C₁ / δ with hq
  have hq1Impl : 1 ≤ q := by rw [hq, le_div_iff₀ hδ]; linarith
  set a := q ^ (2 * (m + 1)) with ha
  have ha1Impl : 1 ≤ a := one_le_pow₀ hq1Impl
  have hC₁ : C₁ = δ * q := by rw [hq]; field_simp
  have differentiableOnEqExp : (k + 1 : ℝ) * Real.log (4 * a) ≤ δ * (k + 1) * τS * η := by
    have h1 : Real.log (4 * a) ≤ δ * η ^ 2 * t := by
      rw [div_le_iff₀ (by positivity)] at ht; linarith
    have h2 : δ * η ^ 2 * t ≤ δ * η * τS := by
      have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ δ * η)
      nlinarith
    have h3 : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith
  have hexpImpl : Real.exp (-(δ * (k + 1) * τS * η)) ≤ ((4 * a) ^ (k + 1))⁻¹ := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 4 * a), ← Real.exp_nat_mul, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hpowImpl : q ^ (2 * (m * (k + 1) + k)) ≤ a ^ (k + 1) := by
    rw [ha, ← pow_mul]
    exact pow_le_pow_right₀ hq1Impl (by nlinarith)
  rw [hC₁, mul_pow]
  have hSupportHouseEqBy : 0 < δ ^ (2 * (m * (k + 1) + k)) := by positivity
  calc δ ^ (2 * (m * (k + 1) + k)) * q ^ (2 * (m * (k + 1) + k)) *
        Real.exp (-(δ * (k + 1) * τS * η))
      ≤ δ ^ (2 * (m * (k + 1) + k)) * a ^ (k + 1) * ((4 * a) ^ (k + 1))⁻¹ := by
        gcongr
    _ = δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) ^ (k + 1) := by
        have : a ^ (k + 1) ≠ 0 := by positivity
        rw [mul_pow, one_div, inv_pow]
        field_simp
    _ ≤ δ ^ (2 * (m * (k + 1) + k)) * (1 / 4) :=
        mul_le_mul_of_nonneg_left (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) hSupportHouseEqBy.le
    _ = δ ^ (2 * (m * (k + 1) + k)) / 4 := by ring

private lemma powBoundInProof_637 {D X Y sizeInProof_5 ValuationSubringRelativeInequality LinearIndependentEvalCondition : ℝ} (m k : ℕ) (hD : 0 < D) (hSizeNonneg : 0 ≤ sizeInProof_5)
    (hN : ValuationSubringRelativeInequality ^ 2 = D * Y ^ 2) (hU : sizeInProof_5 ≤ LinearIndependentEvalCondition * ValuationSubringRelativeInequality ^ k) :
    (D ^ m * X ^ 2) ^ (k + 1) * sizeInProof_5 ^ 2 / D ^ (m * (k + 1) + k) ≤ (X ^ 2) ^ (k + 1) * LinearIndependentEvalCondition ^ 2 * (Y ^ 2) ^ k := by
  have hU2Impl : sizeInProof_5 ^ 2 ≤ LinearIndependentEvalCondition ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by
    calc sizeInProof_5 ^ 2 ≤ (LinearIndependentEvalCondition * ValuationSubringRelativeInequality ^ k) ^ 2 := pow_le_pow_left₀ hSizeNonneg hU 2
      _ = LinearIndependentEvalCondition ^ 2 * (ValuationSubringRelativeInequality ^ 2) ^ k := by ring
      _ = LinearIndependentEvalCondition ^ 2 * (D ^ k * (Y ^ 2) ^ k) := by rw [hN, mul_pow]
  rw [div_le_iff₀ (by positivity)]
  calc (D ^ m * X ^ 2) ^ (k + 1) * sizeInProof_5 ^ 2 ≤ (D ^ m * X ^ 2) ^ (k + 1) * (LinearIndependentEvalCondition ^ 2 * (D ^ k * (Y ^ 2) ^ k)) :=
        mul_le_mul_of_nonneg_left hU2Impl (by positivity)
    _ = (X ^ 2) ^ (k + 1) * LinearIndependentEvalCondition ^ 2 * (Y ^ 2) ^ k * D ^ (m * (k + 1) + k) := by ring

private lemma powBoundInProof_716 {D Y CastGtMulMemCondition ValuationSubringRelativeInequality s : ℝ} (n : ℕ) (hD : 0 < D) (hF : 0 ≤ CastGtMulMemCondition)
    (hN : ValuationSubringRelativeInequality ^ 2 = D * Y ^ 2) (modelInProof_49 : CastGtMulMemCondition ≤ s * ValuationSubringRelativeInequality ^ n) : CastGtMulMemCondition ^ 2 / D ^ n ≤ s ^ 2 * (Y ^ 2) ^ n := by
  rw [div_le_iff₀ (by positivity)]
  calc CastGtMulMemCondition ^ 2 ≤ (s * ValuationSubringRelativeInequality ^ n) ^ 2 := pow_le_pow_left₀ hF modelInProof_49 2
    _ = s ^ 2 * (ValuationSubringRelativeInequality ^ 2) ^ n := by ring
    _ = s ^ 2 * (Y ^ 2) ^ n * D ^ n := by rw [hN, mul_pow]; ring

private lemma powBoundInProof_568 {D Y CastGtMulMemCondition ValuationSubringRelativeInequality s δ : ℝ} (n : ℕ) (hD : 0 < D) (hN : ValuationSubringRelativeInequality ^ 2 = D * Y ^ 2)
    (hδ : 0 ≤ δ) (hY : δ ≤ Y) (hs : 0 ≤ s) (hF : 0 ≤ CastGtMulMemCondition) (aevalInProof_81 : 0 ≤ ValuationSubringRelativeInequality)
    (h : CastGtMulMemCondition ^ 2 / D ^ n ≤ s ^ 2 * (δ ^ (2 * n) / 4)) : CastGtMulMemCondition ≤ s / 2 * ValuationSubringRelativeInequality ^ n := by
  rw [div_le_iff₀ (by positivity)] at h
  have h1 : δ ^ (2 * n) ≤ (Y ^ 2) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ hδ hY 2) n
  have h2 : CastGtMulMemCondition ^ 2 ≤ (s / 2 * ValuationSubringRelativeInequality ^ n) ^ 2 := by
    calc CastGtMulMemCondition ^ 2 ≤ s ^ 2 * (δ ^ (2 * n) / 4) * D ^ n := h
      _ ≤ s ^ 2 * ((Y ^ 2) ^ n / 4) * D ^ n := by gcongr
      _ = (s / 2) ^ 2 * (ValuationSubringRelativeInequality ^ 2) ^ n := by rw [hN, mul_pow]; ring
      _ = (s / 2 * ValuationSubringRelativeInequality ^ n) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ hF (by positivity) two_ne_zero).1 h2

private theorem aevalIdentityNonneg_5 {M : ℕ} {c' η : ℝ} {𝒯 : Finset (Finset (toLexInProof g M))}
    (hB : Base g M c' 𝒯) (h7 : ∀ γ : submoduleAddSubmonoid g, ∀ τ ∈ pNeEval g,
      ‖spanBound M (arithmeticActionImpl γ.1 τ)‖ ^ 2 = ‖(den γ.1 τ).det‖ * ‖spanBound M τ‖ ^ 2)
    (hη : 0 < η) {T : Finset (toLexInProof g M)} (hT : T ∈ 𝒯) :
    ∃ R₀ : ℝ, ∀ (γ : submoduleAddSubmonoid g) (σ : Pt g) (S : Matrix (Fin g) (Fin g) ℝ), R₀ ≤ relBoundArithmeticAction σ →
      η * relBoundArithmeticAction σ ≤ S.trace →
      (∀ z : ℂ, -η ≤ z.im → ∃ B : Matrix (Fin g) (Fin g) ℤ, B.IsSymm ∧
        MatrixIsSymmHermiteHermiteData c' (σ + z • S.map ofReal + B.map (Int.cast : ℤ → ℂ))) →
      ∀ (k : ℕ) (u : Pt g → ℂ) (s : ℝ), SpanBoundBddAevalIdentityData M k u → 0 ≤ s →
      (∀ z : ℂ, -η ≤ z.im →
        ‖aevalIdentity_3 M T (arithmeticActionImpl γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))‖ ≤
          s * ‖spanBound M (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))‖ ^ (4 ^ g * (k + 1) + k)) →
      ‖aevalIdentity_3 M T (arithmeticActionImpl γ.1 σ) ^ (k + 1) * u (arithmeticActionImpl γ.1 σ)‖ ≤
        s / 2 * ‖spanBound M (arithmeticActionImpl γ.1 σ)‖ ^ (4 ^ g * (k + 1) + k) := by
  obtain ⟨C, δ, hδ, hdec⟩ := hB.decay
  refine ⟨Real.log (4 * (max C δ / δ) ^ (2 * (4 ^ g + 1))) / (δ * η ^ 2), ?_⟩
  intro γ σ S hR hS logInProof_154 k u s hu hs hbdImpl
  set C₁ := max C δ with hC₁
  have hTransLeIdentity : 0 < C₁ := hδ.trans_le (le_max_right _ _)
  obtain ⟨hLogEqLogLeLog_15, hZmultiples_5, -, hZmultiples_6⟩ := zmultiplesInProof g
  have hact : ∀ τ ∈ pNeEval g, arithmeticActionImpl γ.1 τ ∈ pNeEval g := by
    intro τ hτ; rw [hLogEqLogLeLog_15]; exact ((hZmultiples_6 _ (hZmultiples_5 γ).1).2 τ hτ).1
  obtain ⟨LinearIndependentEvalCondition, hCuImpl⟩ := hu.bdd
  set n := 4 ^ g * (k + 1) + k with hn
  set lam : ℝ := δ * (k + 1) * S.trace with hlam
  have dvdTrans_4 : ∀ z : ℂ, -η ≤ z.im → σ + z • S.map ofReal ∈ pNeEval g := fun z hz => by
    obtain ⟨B, hBs, hbasisInr⟩ := logInProof_154 z hz
    exact (SurjOnOfInjOnOfCardLeEqEmptyOfIsTheory.iffCast_2 _ hBs).1 hbasisInr.1
  have hd0Impl : ∀ z : ℂ, -η ≤ z.im → (den γ.1 (σ + z • S.map ofReal)).det ≠ 0 :=
    fun z hz => ((hZmultiples_5 γ).2 _ (dvdTrans_4 z hz)).1
  obtain ⟨T', hT', hCLeHi⟩ := SurjOnOfInjOnOfCardLeEqEmptyOfIsTheory.aevalIdentityEqDen hB hT γ
  have hDifferentiableOnEqBy : ∀ z : ℂ, -η ≤ z.im → ‖spanBound M (σ + z • S.map ofReal)‖ ≤ C₁ := by
    intro z hz
    obtain ⟨B, hBs, hbasisInr⟩ := logInProof_154 z hz
    obtain ⟨_, _, hn'⟩ := SurjOnOfInjOnOfCardLeEqEmptyOfIsTheory.evalIdentity_10 fromBlocksHc hB h7 hBs hT'
    rw [(hn' _ (dvdTrans_4 z hz)).2]
    exact (pi_norm_le_iff_of_nonneg hTransLeIdentity.le).2 fun i => ((hdec _ hbasisInr).2.1 i).trans (le_max_left _ _)
  have hAevalIdentityBound_2 : ∀ z : ℂ, -η ≤ z.im → ‖aevalIdentity_3 M T' (σ + z • S.map ofReal)‖ ≤
      C₁ * Real.exp (-(δ * (relBoundArithmeticAction σ + z.im * S.trace))) := by
    intro z hz
    obtain ⟨B, hBs, hbasisInr⟩ := logInProof_154 z hz
    obtain ⟨T'', hT'', hn'⟩ := SurjOnOfInjOnOfCardLeEqEmptyOfIsTheory.evalIdentity_10 fromBlocksHc hB h7 hBs hT'
    rw [(hn' _ (dvdTrans_4 z hz)).1, ← traceIdentity_53 σ S z B]
    exact ((hdec _ hbasisInr).2.2 T'' hT'').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  have h0 : σ + (0 : ℂ) • S.map ofReal = σ := by simp
  have hValueNonneg_21 : -η ≤ (0 : ℂ).im := by simp; linarith
  have hlowImpl : δ ≤ ‖spanBound M σ‖ := by
    obtain ⟨B, hBs, hbasisInr⟩ := logInProof_154 0 hValueNonneg_21
    obtain ⟨_, _, hn'⟩ := SurjOnOfInjOnOfCardLeEqEmptyOfIsTheory.evalIdentity_10 fromBlocksHc hB h7 hBs hT'
    rw [h0] at hbasisInr
    have hs0 := dvdTrans_4 0 hValueNonneg_21
    rw [h0] at hs0
    rw [(hn' σ hs0).2]
    obtain ⟨i, hi⟩ := (hdec _ hbasisInr).1
    exact hi.trans (norm_le_pi_norm _ i)
  have hf : DifferentiableOnMatrixCondition (fun τ => aevalIdentity_3 M T τ ^ (k + 1) * u τ) :=
    DifferentiableWithinAtConstTheory.mulGt_55 (DifferentiableWithinAtConstTheory.powGt_27 (DifferentiableWithinAtConstTheory.aevalIdentity_105 hB T) (k + 1))
      hu.differentiableAtGtTop
  set Φ : ℂ → ℂ := fun z => (aevalIdentity_3 M T (arithmeticActionImpl γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))) ^ 2 / (den γ.1 (σ + z • S.map ofReal)).det ^ n *
      exp (-2 * I * lam * z) with hΦ
  have hdiff : ∀ z : ℂ, -(η / 2) ≤ z.im → DifferentiableAt ℂ Φ z := by
    intro z hz
    have logHeightLeFinrank : ∀ᶠ w in nhds z, σ + w • S.map ofReal ∈ pNeEval g :=
      Filter.eventually_of_mem
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (show -η < z.im by linarith))
        fun w hw => dvdTrans_4 w (le_of_lt hw)
    have h1 := DifferentiableWithinAtConstTheory.differentiableAtGtArithmeticAction zmultiplesInProof γ σ (S.map ofReal) hf logHeightLeFinrank
    have h2 := DifferentiableWithinAtConstTheory.differentiableAtGtDen γ.1 σ (S.map ofReal) z
    exact ((h1.pow 2).div (h2.pow n) (pow_ne_zero _ (hd0Impl z (by linarith)))).mul (by fun_prop)
  have hnorm : ∀ z : ℂ, ‖Φ z‖ = ‖aevalIdentity_3 M T (arithmeticActionImpl γ.1 (σ + z • S.map ofReal)) ^ (k + 1) *
      u (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))‖ ^ 2 / ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n *
      Real.exp (2 * lam * z.im) := by
    intro z
    rw [hΦ, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_exp]
    congr 2
    simp [Complex.mul_re, Complex.mul_im]
  have hsplit : ∀ z : ℂ, -η ≤ z.im →
      ‖aevalIdentity_3 M T (arithmeticActionImpl γ.1 (σ + z • S.map ofReal)) ^ (k + 1) * u (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))‖ ^ 2 /
        ‖(den γ.1 (σ + z • S.map ofReal)).det‖ ^ n ≤
      (‖aevalIdentity_3 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max LinearIndependentEvalCondition 0 ^ 2 *
        (‖spanBound M (σ + z • S.map ofReal)‖ ^ 2) ^ k := by
    intro z hz
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (hd0Impl z hz)
    have hU : ‖u (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))‖ ≤
        max LinearIndependentEvalCondition 0 * ‖spanBound M (arithmeticActionImpl γ.1 (σ + z • S.map ofReal))‖ ^ k :=
      (hCuImpl _ (hact _ (dvdTrans_4 z hz))).trans
        (mul_le_mul_of_nonneg_right (le_max_left LinearIndependentEvalCondition 0) (pow_nonneg (norm_nonneg _) _))
    have := powBoundInProof_637 (X := ‖aevalIdentity_3 M T' (σ + z • S.map ofReal)‖) (4 ^ g) k hD (norm_nonneg _)
      (h7 γ _ (dvdTrans_4 z hz)) hU
    rw [← hCLeHi _ (dvdTrans_4 z hz)] at this
    rw [norm_mul, norm_pow, show ∀ a b : ℝ, (a ^ (k + 1) * b) ^ 2 = (a ^ 2) ^ (k + 1) * b ^ 2 from
      fun a b => by ring]
    exact this
  have hA : ∀ z : ℂ, -(η / 2) ≤ z.im → ‖Φ z‖ ≤
      (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * relBoundArithmeticAction σ)) * max LinearIndependentEvalCondition 0 ^ 2 * (C₁ ^ 2) ^ k := by
    intro z hz
    have hz' : -η ≤ z.im := by linarith
    have hE : (Real.exp (-(δ * (relBoundArithmeticAction σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
        Real.exp (2 * lam * z.im) = Real.exp (-(2 * δ * (k + 1) * relBoundArithmeticAction σ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; rw [hlam]; push_cast; ring
    rw [hnorm]
    calc _ ≤ (‖aevalIdentity_3 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) * max LinearIndependentEvalCondition 0 ^ 2 *
          (‖spanBound M (σ + z • S.map ofReal)‖ ^ 2) ^ k * Real.exp (2 * lam * z.im) :=
          mul_le_mul_of_nonneg_right (hsplit z hz') (Real.exp_pos _).le
      _ ≤ ((C₁ * Real.exp (-(δ * (relBoundArithmeticAction σ + z.im * S.trace)))) ^ 2) ^ (k + 1) * max LinearIndependentEvalCondition 0 ^ 2 *
          (C₁ ^ 2) ^ k * Real.exp (2 * lam * z.im) := by
          have hX : (‖aevalIdentity_3 M T' (σ + z • S.map ofReal)‖ ^ 2) ^ (k + 1) ≤
              ((C₁ * Real.exp (-(δ * (relBoundArithmeticAction σ + z.im * S.trace)))) ^ 2) ^ (k + 1) :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hAevalIdentityBound_2 z hz') 2) _
          have hY : (‖spanBound M (σ + z • S.map ofReal)‖ ^ 2) ^ k ≤ (C₁ ^ 2) ^ k :=
            pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hDifferentiableOnEqBy z hz') 2) _
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hX (sq_nonneg _))
            hY (pow_nonneg (sq_nonneg _) _) (mul_nonneg (pow_nonneg (sq_nonneg _) _) (sq_nonneg _)))
            (Real.exp_pos _).le
      _ = (C₁ ^ 2) ^ (k + 1) * ((Real.exp (-(δ * (relBoundArithmeticAction σ + z.im * S.trace))) ^ 2) ^ (k + 1) *
          Real.exp (2 * lam * z.im)) * max LinearIndependentEvalCondition 0 ^ 2 * (C₁ ^ 2) ^ k := by ring
      _ = (C₁ ^ 2) ^ (k + 1) * Real.exp (-(2 * δ * (k + 1) * relBoundArithmeticAction σ)) * max LinearIndependentEvalCondition 0 ^ 2 *
          (C₁ ^ 2) ^ k := by rw [hE]
  have edgeInProof_7 : ∀ x : ℝ, ‖Φ ((x : ℂ) - ((η / 2 : ℝ) : ℂ) * I)‖ ≤
      s ^ 2 * C₁ ^ (2 * n) * Real.exp (-(lam * η)) := by
    intro x
    set z : ℂ := (x : ℂ) - ((η / 2 : ℝ) : ℂ) * I
    have hzi : z.im = -(η / 2) := by simp [z]
    have hz' : -η ≤ z.im := by rw [hzi]; linarith
    have hD : 0 < ‖(den γ.1 (σ + z • S.map ofReal)).det‖ := norm_pos_iff.2 (hd0Impl z hz')
    have he := powBoundInProof_716 n hD (norm_nonneg _) (h7 γ _ (dvdTrans_4 z hz')) (hbdImpl z hz')
    rw [hnorm, hzi, show 2 * lam * -(η / 2) = -(lam * η) by ring]
    refine mul_le_mul_of_nonneg_right (he.trans ?_) (Real.exp_pos _).le
    rw [pow_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (hDifferentiableOnEqBy z hz') 2) n) (sq_nonneg s)
  have hPL := RightHalfPlaneOfBoundedOnRealIsTheory.normLeB_2 (F := Φ) (by positivity) hdiff hA edgeInProof_7
  rw [hnorm 0, h0] at hPL
  simp only [Complex.zero_im, mul_zero, Real.exp_zero, mul_one] at hPL
  have hSphereMembership := expLePow_17 (4 ^ g) k hδ (le_max_right C δ) hη hR hS
  have hD0 : 0 < ‖(den γ.1 σ).det‖ := by
    have := hd0Impl 0 hValueNonneg_21; rw [h0] at this; exact norm_pos_iff.2 this
  have hs0 := dvdTrans_4 0 hValueNonneg_21
  rw [h0] at hs0
  refine powBoundInProof_568 n hD0 (h7 γ σ hs0) hδ.le hlowImpl hs (norm_nonneg _) (norm_nonneg _) (hPL.trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by rw [hlam]; exact hSphereMembership) (sq_nonneg s)

theorem submoduleSubSelf : BallDifferentiableOnCondition := by
  intro g M 𝒯 hL 𝔩 τ₀ hN T hT
  obtain ⟨-, -, c, c', η, hc', hcc, hη, hred, hbaseInProof_4, hB⟩ := id hL
  have hc : 0 < c := hc'.trans_le hcc
  obtain ⟨-, -, hfin, -, -, -, h7, -⟩ := submoduleMatrix_24 g M 𝒯 hL
  set W := submoduleSubmodule 𝔩 τ₀ with hW
  have hWs : W ⊆ pNeEval g := fun τ hτ => hτ.1
  have hRelBoundIdentity : (relBound_6 W {τ | MatrixIsSymmHermiteHermiteData c τ}).Finite := hcommSubmodule g c 𝔩 τ₀ hc hN
  have hZImpl : ∀ Z ∈ relBound_6 W {τ | MatrixIsSymmHermiteHermiteData c τ}, ∃ (lieInProof_138 : Lie g) (τ' : Pt g), SubSubmoduleCondition lieInProof_138 τ' ∧ Z = submoduleSubmodule lieInProof_138 τ' := by
    rintro Z ⟨⟨γ, rfl⟩, -⟩
    obtain ⟨hLogEqLogLeLog_15, hZmultiples_5, -, -⟩ := zmultiplesInProof g
    obtain ⟨isWeightedHomogeneous_38, -, hDerivation_17⟩ := isUnitDet_5 g (derivationInProof γ.1) (hZmultiples_5 γ).1
    obtain ⟨lieInProof_138, hOfReal_5⟩ := isWeightedHomogeneous_38 𝔩
    obtain ⟨hNormalIdentity, -, -, himgImpl, -⟩ := (hDerivation_17 𝔩 lieInProof_138 hOfReal_5).2.2 τ₀ hN.1
    refine ⟨lieInProof_138, _, hNormalIdentity hN, ?_⟩
    rw [show arithmeticActionImpl γ.1 = castToBlocks (derivationInProof γ.1) from funext (hLogEqLogLeLog_15 γ.1), himgImpl]
  choose! ofRealInProof_11 ofRealInProof_10 hNZ hZeq using hZImpl
  choose subalgebraEnd_3 hSubalgebraEndMembership using fun Z : Set (Pt g) => hbaseInProof_4 (submoduleInProof_2 (ofRealInProof_11 Z)) (ofRealIdentity (ofRealInProof_10 Z))
  obtain ⟨R₁, hR₁⟩ := (hRelBoundIdentity.image subalgebraEnd_3).bddAbove
  obtain ⟨R₀, hR₀⟩ := aevalIdentityNonneg_5 hB h7 hη hT
  set R := max R₀ R₁
  set CutOutInWeightContainsSpecial := {τ : Pt g | MatrixIsSymmHermiteHermiteData c τ ∧ relBoundArithmeticAction τ ≤ R}
  have hKc : IsCompact CutOutInWeightContainsSpecial := (fromBlocksHc g).2.2.1 c R hc
  have boundedDegree_145 : ∀ Z ∈ relBound_6 W {τ | MatrixIsSymmHermiteHermiteData c τ}, IsCompact (Z ∩ CutOutInWeightContainsSpecial) := by
    intro Z hZImpl
    refine hKc.of_isClosed_subset (isClosed_of_closure_subset fun x hx => ?_) Set.inter_subset_right
    have hxK : x ∈ CutOutInWeightContainsSpecial := hKc.isClosed.closure_subset (closure_mono Set.inter_subset_right hx)
    refine ⟨?_, hxK⟩
    have hx' := closure_mono Set.inter_subset_left hx
    rw [hZeq Z hZImpl] at hx' ⊢
    exact (hselfUnfold g _ _ (hNZ Z hZImpl)).2.2.1 x hxK.1.1 hx'
  have : Finite (submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) := Subgroup.finite_quotient_of_finiteIndex
  have hMonomialIdentity : ∀ (Z : Set (Pt g)) (q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M), ∃ x : submoduleAddSubmonoid g,
      (∃ y : submoduleAddSubmonoid g, arithmeticActionImpl y.1 '' W = Z ∧ (y : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) = q) →
        arithmeticActionImpl x.1 '' W = Z ∧ (x : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) = q := by
    intro Z q
    by_cases h : ∃ y : submoduleAddSubmonoid g, arithmeticActionImpl y.1 '' W = Z ∧ (y : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) = q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose pick hMonomialIdentity using hMonomialIdentity
  set Q := fun Z : Set (Pt g) => {q : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M | ∃ y : submoduleAddSubmonoid g, arithmeticActionImpl y.1 '' W = Z ∧ (y : submoduleAddSubmonoid g ⧸ adjoinLeSubmodule g M) = q}
  refine ⟨⋃ Z ∈ relBound_6 W {τ | MatrixIsSymmHermiteHermiteData c τ}, ⋃ q ∈ Q Z, arithmeticActionImpl (pick Z q)⁻¹.1 '' (Z ∩ CutOutInWeightContainsSpecial), ?_, ?_, ?_⟩
  · intro x hx
    simp only [Set.mem_iUnion, Set.mem_image] at hx
    obtain ⟨Z, hZImpl, q, hq, y, ⟨hyZ, -⟩, rfl⟩ := hx
    rw [← (hMonomialIdentity Z q hq).1] at hyZ
    obtain ⟨w, hw, rfl⟩ := hyZ
    rw [invMemInvMulCancelEq _ (hWs hw)]
    exact hw
  · exact hRelBoundIdentity.isCompact_biUnion fun Z hZImpl => (Set.toFinite (Q Z)).isCompact_biUnion fun q _ =>
      (boundedDegree_145 Z hZImpl).image_of_continuousOn ((continuousOnArithmeticAction _).mono fun x hx => hx.2.1.1)
  intro k u s hu hs hbound τ hτ
  obtain ⟨γ, hγ⟩ := hred τ hτ.1
  have hZmem : arithmeticActionImpl γ.1 '' W ∈ relBound_6 W {τ | MatrixIsSymmHermiteHermiteData c τ} := ⟨⟨γ, rfl⟩, ⟨_, ⟨τ, hτ, rfl⟩, hγ⟩⟩
  by_cases hR : R ≤ relBoundArithmeticAction (arithmeticActionImpl γ.1 τ)
  · right
    set Z := arithmeticActionImpl γ.1 '' W
    have hArithmeticActionEqHZmem : arithmeticActionImpl γ.1 τ ∈ submoduleSubmodule (ofRealInProof_11 Z) (ofRealInProof_10 Z) := hZeq Z hZmem ▸ ⟨τ, hτ, rfl⟩
    obtain ⟨S, hSU, hTranscendentalIdentity_2, logInProof_154⟩ := hSubalgebraEndMembership Z (arithmeticActionImpl γ.1 τ) hγ hArithmeticActionEqHZmem.2
      ((hR₁ ⟨Z, hZmem, rfl⟩).trans ((le_max_right _ _).trans hR))
    have frameInProof_13 := (hselfUnfold g _ _ (hNZ Z hZmem)).2.1 _ hArithmeticActionEqHZmem
    have key := hR₀ γ⁻¹ (arithmeticActionImpl γ.1 τ) S ((le_max_left _ _).trans hR) hTranscendentalIdentity_2 logInProof_154 k u s hu hs ?_
    · rwa [invMemInvMulCancelEq _ hτ.1] at key
    intro z hz
    obtain ⟨B, hBs, hbasisInr⟩ := logInProof_154 z hz
    have hmem : arithmeticActionImpl γ.1 τ + z • S.map ofReal ∈ pNeEval g :=
      (SurjOnOfInjOnOfCardLeEqEmptyOfIsTheory.iffCast_2 _ hBs).mp hbasisInr.1
    have hws := isSymmIsSymm g _ _ S frameInProof_13.1 hSU z hmem
    rw [frameInProof_13.2.1, ← hZeq Z hZmem] at hws
    obtain ⟨w, hw, hw'⟩ := hws
    rw [← hw', invMemInvMulCancelEq _ (hWs hw)]
    exact hbound w hw
  · left
    obtain ⟨hxZImpl, hxq⟩ := hMonomialIdentity (arithmeticActionImpl γ.1 '' W) γ ⟨γ, rfl, rfl⟩
    have hst : (pick (arithmeticActionImpl γ.1 '' W) γ)⁻¹ * γ ∈ adjoinLeSubmodule g M := QuotientGroup.eq.mp hxq
    refine ⟨γ⁻¹ * pick (arithmeticActionImpl γ.1 '' W) γ, ?_, arithmeticActionImpl (pick (arithmeticActionImpl γ.1 '' W) γ)⁻¹.1 (arithmeticActionImpl γ.1 τ), ?_, ?_⟩
    · simpa using inv_mem hst
    · simp only [Set.mem_iUnion, Set.mem_image]
      exact ⟨_, hZmem, γ, ⟨γ, rfl, rfl⟩, arithmeticActionImpl γ.1 τ, ⟨⟨τ, hτ, rfl⟩, hγ, le_of_not_ge hR⟩, rfl⟩
    · rw [arithmeticActionIdentity _ _ (arithmeticActionMembership _ (arithmeticActionMembership _ hτ.1)), arithmeticActionIdentity_50 _ (arithmeticActionMembership _ hτ.1),
        invMemInvMulCancelEq _ hτ.1]

end SiegelModularVarieties
