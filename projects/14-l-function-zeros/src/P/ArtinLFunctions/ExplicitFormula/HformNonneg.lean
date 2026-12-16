module

public import P.ArtinLFunctions.ExplicitFormula.Hform
public import P.ArtinLFunctions.ExplicitFormula.FinsuppIdentity
public import P.ArtinLFunctions.ExplicitFormula.CexpUIcc

@[expose] public section

namespace ArtinLSeries.AnalyticOrderNatAtDivTheory

open Complex

variable {G : Type*} [Group G] [Fintype G] {sh : G → ℕ → ℝ}

theorem hformLeCard_2 (θ e : G → ℂ) {b : ℝ} (hb : ∀ τ, ‖e τ‖ ≤ b) :
    ‖hform θ e‖ ≤ (∑ σ : G, ‖θ σ‖) * (Fintype.card G * b ^ 2) := by
  have h := hformLeCard θ 0 e (a := 0) (fun τ => by simp) hb
  have hz : hform θ 0 = 0 := by simp [hform]
  simpa [hz] using h

theorem hformBound (θ A e : G → ℂ) {a b : ℝ} (ha : ∀ τ, ‖A τ‖ ≤ a) (hb : ∀ τ, ‖e τ‖ ≤ b) :
    (hform θ (fun τ => A τ + e τ)).re ≤
      (hform θ A).re + (∑ σ : G, ‖θ σ‖) * (Fintype.card G * (2 * a * b + b ^ 2)) := by
  have h := hformLeCard θ A e ha hb
  have h2 := (le_abs_self _).trans
    (Complex.abs_re_le_norm (hform θ (fun τ => A τ + e τ) - hform θ A))
  rw [Complex.sub_re] at h2
  linarith

theorem hformNonneg (D : MatrixInProof_3 sh) (h0 : ∑ σ : G, D.aevalIdentity_4 0 σ = 0) {γ : ℝ}
    (hγ : ¬ StarRingEndCondition (D.aevalIdentity_4 γ)) :
    ∃ ψ : G → ℂ, (∀ τ, ‖ψ τ‖ ≤ 1) ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ C : ℝ, ∀ u0 T : ℝ, 0 < u0 → 0 ≤ T →
      ∑ t ∈ ({0, γ, -γ} : Finset ℝ),
          (hform (D.aevalIdentity_4 t) (fun τ => cexpInProof_4 T (target γ ψ u0 T τ) t)).re ≤
        -(κ * logInProof_27 u0 T ^ 2) + C * (logInProof_27 u0 T + 1) := by
  rcases eq_or_ne γ 0 with rfl | hValueNonneg_24
  · have hθ : ∀ σ, starRingEnd ℂ (D.aevalIdentity_4 0 σ) = D.aevalIdentity_4 0 σ := fun σ => by
      have := finsuppIdentity_8 D 0 σ
      rw [neg_zero] at this
      exact this.symm
    obtain ⟨x, hx1, hx⟩ := hformNeg_2 hθ hγ
    refine ⟨fun τ => (x τ : ℂ), fun τ => by simpa [Complex.norm_real] using hx1 τ,
      -(hform (D.aevalIdentity_4 0) (fun τ => (x τ : ℂ))).re, by linarith, 0, fun u0 T hu0 hT => ?_⟩
    have hS : ({0, 0, -0} : Finset ℝ) = {0} := by simp
    rw [hS, Finset.sum_singleton]
    have hF : (fun τ => cexpInProof_4 T (target 0 (fun τ => (x τ : ℂ)) u0 T τ) 0) =
        fun τ => (logInProof_27 u0 T : ℂ) + ((logInProof_27 u0 T : ℝ) : ℂ) * (x τ : ℂ) := by
      funext τ
      rw [cexpIdentity_5 _ _ hu0 hT]
      simp only [add_zero, sub_zero, cexpEqLog hu0 hT, Complex.conj_ofReal]
      ring
    rw [hF, hformIdentity_2 _ _ h0, hformIdentity, Complex.re_ofReal_mul]
    nlinarith
  · obtain ⟨φ, hφ1, hφ⟩ := hformNeg hγ
    have hg : 0 < |γ| := abs_pos.2 hValueNonneg_24
    set n : ℝ := (Fintype.card G : ℝ) with hn
    set S0 : ℝ := ∑ σ : G, ‖D.aevalIdentity_4 0 σ‖ with hS0
    set S1 : ℝ := ∑ σ : G, ‖D.aevalIdentity_4 γ σ‖ with hS1
    set S2Impl : ℝ := ∑ σ : G, ‖D.aevalIdentity_4 (-γ) σ‖ with hS2
    set b : ℝ := 3 / |γ| with hb
    set b0Impl : ℝ := 2 / |γ| with hb0Impl
    have hn0Impl : 0 ≤ n := Nat.cast_nonneg _
    have hSumNonnegIdentity_5 : 0 ≤ S0 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hPowEqLeTrans_10 : 0 ≤ S1 := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hValueNonneg_28 : 0 ≤ S2Impl := Finset.sum_nonneg fun σ _ => norm_nonneg _
    have hStarRingEnd_7 : 0 ≤ b := by positivity
    have hCoeffDistinct_5 : 0 ≤ b0Impl := by positivity
    refine ⟨fun τ => starRingEnd ℂ (φ τ), fun τ => by simpa using hφ1 τ,
      -(hform (D.aevalIdentity_4 γ) φ).re / 2, by linarith, S0 * (n * b0Impl ^ 2) + (S1 + S2Impl) * (n * (b + b ^ 2)),
      fun u0 T hu0 hT => ?_⟩
    set B : ℝ := logInProof_27 u0 T with hB
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (cexpLeLog hu0 hT 0)
    have tendstoInProof_16 : ∀ ξ : ℝ, ξ ≠ 0 → ‖cexpInProof_9 u0 T ξ‖ ≤ 2 / |ξ| := fun ξ hξ =>
      cexpBound_2 hu0 hT hξ
    have hExpBound_9 : ∀ (τ : G) (ξ : ℝ), ξ ≠ 0 →
        ‖starRingEnd ℂ (φ τ) / 2 * cexpInProof_9 u0 T ξ‖ ≤ 1 / |ξ| ∧
          ‖φ τ / 2 * cexpInProof_9 u0 T ξ‖ ≤ 1 / |ξ| := by
      intro τ ξ hξ
      have h1 := tendstoInProof_16 ξ hξ
      have h2 := hφ1 τ
      have hAevalIffEval : 0 < |ξ| := abs_pos.2 hξ
      have key : ‖φ τ‖ / 2 * ‖cexpInProof_9 u0 T ξ‖ ≤ 1 / |ξ| := by
        calc ‖φ τ‖ / 2 * ‖cexpInProof_9 u0 T ξ‖ ≤ 1 / 2 * (2 / |ξ|) :=
              mul_le_mul (by linarith) h1 (norm_nonneg _) (by norm_num)
          _ = 1 / |ξ| := by ring
      refine ⟨?_, ?_⟩ <;> simpa [norm_mul, Complex.norm_conj] using key
    have hAddEqTwoMul : |γ + γ| = 2 * |γ| := by rw [← two_mul, abs_mul, abs_two]
    have hSubEqMul_3 : |-γ - γ| = 2 * |γ| := by
      rw [show -γ - γ = -(2 * γ) by ring, abs_neg, abs_mul, abs_two]
    have finsuppSingle_53 : 2 / |γ| + 1 / (2 * |γ|) ≤ b := by
      rw [hb, div_add_div _ _ hg.ne' (by positivity), div_le_div_iff₀ (by positivity) hg]
      nlinarith
    have hne1 : (0 : ℝ) ∉ ({γ, -γ} : Finset ℝ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hValueNonneg_24 h.symm, fun h => hValueNonneg_24 (by linarith)⟩
    have hne2 : γ ∉ ({-γ} : Finset ℝ) := by
      simp only [Finset.mem_singleton]
      intro h
      exact hValueNonneg_24 (by linarith)
    rw [Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_singleton]
    have e0 : (hform (D.aevalIdentity_4 0) (fun τ => cexpInProof_4 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0)).re ≤ S0 * (n * b0Impl ^ 2) := by
      have hF : (fun τ => cexpInProof_4 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) 0) =
          fun τ => (B : ℂ) + (starRingEnd ℂ (φ τ) / 2 * cexpInProof_9 u0 T γ +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * cexpInProof_9 u0 T (-γ)) := by
        funext τ
        rw [cexpIdentity_5 _ _ hu0 hT, cexpEqLog hu0 hT, zero_add, zero_sub]
        ring
      rw [hF, hformIdentity_2 _ _ h0]
      refine ((le_abs_self _).trans (Complex.abs_re_le_norm _)).trans (hformLeCard_2 _ _ ?_)
      intro τ
      rw [Complex.conj_conj]
      refine (norm_add_le _ _).trans ?_
      have h1 := (hExpBound_9 τ γ hValueNonneg_24).1
      have h2 := (hExpBound_9 τ (-γ) (neg_ne_zero.2 hValueNonneg_24)).2
      rw [abs_neg] at h2
      rw [hb0Impl]
      linarith [show 1 / |γ| + 1 / |γ| = 2 / |γ| by ring]
    have e1 : (hform (D.aevalIdentity_4 γ) (fun τ => cexpInProof_4 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ)).re ≤
        (B / 2) ^ 2 * (hform (D.aevalIdentity_4 γ) φ).re + S1 * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => cexpInProof_4 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) γ) =
          fun τ => ((B / 2 : ℝ) : ℂ) * φ τ + (cexpInProof_9 u0 T γ +
            starRingEnd ℂ (φ τ) / 2 * cexpInProof_9 u0 T (γ + γ)) := by
        funext τ
        rw [cexpIdentity_5 _ _ hu0 hT, sub_self, cexpEqLog hu0 hT, Complex.conj_conj]
        push_cast
        ring
      rw [hF]
      refine (hformBound _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := tendstoInProof_16 γ hValueNonneg_24
        have h2 := (hExpBound_9 τ (γ + γ) (by rw [← two_mul]; exact mul_ne_zero two_ne_zero hValueNonneg_24)).1
        rw [hAddEqTwoMul] at h2
        linarith
      · rw [hformIdentity, Complex.re_ofReal_mul]
    have e2 : (hform (D.aevalIdentity_4 (-γ)) (fun τ => cexpInProof_4 T
        (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ))).re ≤
        (B / 2) ^ 2 * (hform (D.aevalIdentity_4 γ) φ).re + S2Impl * (n * (2 * (B / 2) * b + b ^ 2)) := by
      have hF : (fun τ => cexpInProof_4 T (target γ (fun τ => starRingEnd ℂ (φ τ)) u0 T τ) (-γ)) =
          fun τ => ((B / 2 : ℝ) : ℂ) * starRingEnd ℂ (φ τ) + (cexpInProof_9 u0 T (-γ) +
            starRingEnd ℂ (starRingEnd ℂ (φ τ)) / 2 * cexpInProof_9 u0 T (-γ - γ)) := by
        funext τ
        rw [cexpIdentity_5 _ _ hu0 hT, neg_add_cancel, cexpEqLog hu0 hT]
        push_cast
        ring
      rw [hF]
      refine (hformBound _ _ _ (a := B / 2) (b := b) (fun τ => ?_) (fun τ => ?_)).trans ?_
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity),
          Complex.norm_conj]
        nlinarith [hφ1 τ, norm_nonneg (φ τ)]
      · refine (norm_add_le _ _).trans ?_
        have h1 := tendstoInProof_16 (-γ) (neg_ne_zero.2 hValueNonneg_24)
        rw [abs_neg] at h1
        have h2 := (hExpBound_9 τ (-γ - γ) (by
          rw [show -γ - γ = -(2 * γ) by ring]; exact neg_ne_zero.2 (mul_ne_zero two_ne_zero hValueNonneg_24))).2
        rw [Complex.conj_conj] at *
        rw [hSubEqMul_3] at h2
        linarith
      · have hθ : D.aevalIdentity_4 (-γ) = fun σ => starRingEnd ℂ (D.aevalIdentity_4 γ σ) := funext (finsuppIdentity_8 D γ)
        have hc : (hform (D.aevalIdentity_4 (-γ)) (fun τ => starRingEnd ℂ (φ τ))).re =
            (hform (D.aevalIdentity_4 γ) φ).re := by
          rw [hθ, hformEqStarRingEnd, Complex.conj_re]
        rw [hformIdentity, Complex.re_ofReal_mul, hc]
    have hBBound_6 : 0 ≤ B * b := mul_nonneg hB0 hStarRingEnd_7
    have t1 : 0 ≤ S0 * (n * b0Impl ^ 2) * B := by positivity
    have t2 : 0 ≤ (S1 + S2Impl) * (n * (b + b ^ 2 * B)) := by positivity
    nlinarith

end ArtinLSeries.AnalyticOrderNatAtDivTheory
