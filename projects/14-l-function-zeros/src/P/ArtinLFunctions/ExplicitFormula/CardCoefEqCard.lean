module

public import P.ArtinLFunctions.ExplicitFormula.CardCoef
public import P.ArtinLFunctions.ExplicitFormula.IntegrableEqOne
public import P.ArtinLFunctions.ExplicitFormula.CoefLogDeriv

@[expose] public section

namespace ArtinLSeries

open Complex MeasureTheory

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {sh : G → ℕ → ℝ}

theorem MatrixInProof_3.cardCoefEqCard (D : MatrixInProof_3 sh) (σ : G) {ξ h : ℝ} (hξ : 0 < ξ) (hh : 0 < h) :
    1 / (2 * Real.pi) * ∫ t : ℝ, D.cardCoef σ ξ h (2 + t * I) =
      artinLSeries_17 ξ h 1 / Fintype.card G +
        1 / (2 * Real.pi) * ∫ t : ℝ, D.cardCoef σ ξ h (3 / 5 + t * I) := by
  have hG : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  set c : ℂ := artinLSeries_17 ξ h 1 / Fintype.card G with hc
  have hptImpl : ∀ s : ℂ, s ≠ 1 → s + 1 ≠ 0 → D.cardCoef σ ξ h s =
      MonoNormSqAddMulITheory.coefLogDeriv D σ ξ h s + c * ((2 : ℂ) / ((s - 1) * (s + 1))) := by
    intro s hs1 hs2Impl
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.2 hs1
    unfold MatrixInProof_3.cardCoef MonoNormSqAddMulITheory.coefLogDeriv
    rw [dslope_of_ne _ hs1, slope_def_field]
    rw [hc]
    norm_num
    field_simp
    ring
  have hLogBound_36 : ∀ x : ℝ, x ≠ 1 → x ≠ -1 → ∀ t : ℝ, D.cardCoef σ ξ h (x + t * I) =
      MonoNormSqAddMulITheory.coefLogDeriv D σ ξ h (x + t * I) + c * ((2 : ℂ) / ((x + t * I - 1) * (x + t * I + 1))) := by
    intro x hx1 hx2 t
    refine hptImpl _ (fun e => hx1 ?_) (fun e => hx2 ?_)
    · have := congrArg Complex.re e
      simpa using this
    · have := congrArg Complex.re e
      simp at this
      linarith
  obtain ⟨hM2, hIntegralCongrAe, hM⟩ := MonoNormSqAddMulITheory.integrableEqOne
  obtain ⟨hH2, hIntegralCongrAe_2, hH⟩ := MonoNormSqAddMulITheory.integrableEqIntegral D σ hξ hh
  have e2 : ∫ t : ℝ, D.cardCoef σ ξ h (2 + t * I) =
      (∫ t : ℝ, MonoNormSqAddMulITheory.coefLogDeriv D σ ξ h (2 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((2 + t * I - 1) * (2 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add hH2 (hM2.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := hLogBound_36 2 (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  have hPowIdentity_73 : ∫ t : ℝ, D.cardCoef σ ξ h (3 / 5 + t * I) =
      (∫ t : ℝ, MonoNormSqAddMulITheory.coefLogDeriv D σ ξ h (3 / 5 + t * I)) +
        c * ∫ t : ℝ, (2 : ℂ) / ((3 / 5 + t * I - 1) * (3 / 5 + t * I + 1)) := by
    rw [← integral_const_mul, ← integral_add hIntegralCongrAe_2 (hIntegralCongrAe.const_mul c)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have := hLogBound_36 (3 / 5) (by norm_num) (by norm_num) t
    push_cast at this
    exact this
  rw [e2, hPowIdentity_73, hH]
  linear_combination c * hM

end ArtinLSeries
