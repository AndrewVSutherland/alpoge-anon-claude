import Mathlib
import P.EllipticTranscendence.NonstandardPointCounting.Slice

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace UnlikelyIntersections.B.EquivCongrLeftEquivCongrLeftApplyTheory

open scoped NNReal ENNReal
open UnlikelyIntersections.B

theorem elimEqLam {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    mvPowerSeries_8 (Sum.elim lam x) (finsuppSumFinsuppEquivProdFinsupp γ β) = mvPowerSeries_8 lam γ * mvPowerSeries_8 x β := by
  simp only [mvPowerSeries_8, finsuppSumFinsuppEquivProdFinsupp, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem normLeToReal {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖mvPowerSeries_8 y α‖ ≤ (wt ρ α).toReal := by
  rw [mvPowerSeries_8, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem summableGtMvPowerSeries_3 {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : mvPowerSeriesCoeff_2 ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • mvPowerSeries_8 y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (normLeToReal ρ y hy α) (norm_nonneg _)

theorem discrDivisibility : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (hZeroGe_10 : Λ → ℝ≥0) (hZeroGe_9 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), mvPowerSeriesCoeff_2 (Sum.elim hZeroGe_10 hZeroGe_9) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (hZeroGe_10 i : ℝ)) → (∀ i, ‖x i‖ ≤ (hZeroGe_9 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * mvPowerSeries_8 x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ hZeroGe_10 hZeroGe_9 f hf lam x hlam hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim hZeroGe_10 hZeroGe_9 i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact hlam i
    | inr i => exact hx i
  have hsum := summableGtMvPowerSeries_3 (Sum.elim hZeroGe_10 hZeroGe_9) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • mvPowerSeries_8 (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = finsuppSumFinsuppEquivProdFinsupp p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have hSLeUniv : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * mvPowerSeries_8 x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • mvPowerSeries_8 lam γ) * mvPowerSeries_8 x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, elimEqLam, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise hSLeUniv

theorem logLeFinrank_7 : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (mvPowerSeries_18 (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => finsuppSumFinsuppEquivProdFinsupp γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [finsuppSumFinsuppEquivProdFinsupp] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (mvPowerSeries_18 (X := X) a) • mvPowerSeries_8 (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => finsuppSumFinsuppEquivProdFinsupp γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [finsuppSumFinsuppEquivProdFinsupp, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (mvPowerSeries_18 (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [mvPowerSeries_18, if_neg h2]
      simp [hc]
  unfold ev mvPowerSeriesCoeff
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (finsuppSumFinsuppEquivProdFinsupp γ (0 : X →₀ ℕ)) (mvPowerSeries_18 (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [mvPowerSeries_18, finsuppSumFinsuppEquivProdFinsupp, Equiv.apply_symm_apply, if_pos]
  have h0 : mvPowerSeries_8 x (0 : X →₀ ℕ) = 1 := by simp [mvPowerSeries_8]
  simp only [hc, elimEqLam, h0, mul_one]

theorem mvPowerSeries_40 : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (mvPowerSeries_23 e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev mvPowerSeriesCoeff
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (mvPowerSeries_23 e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [mvPowerSeries_23]
    rw [hα]
  have hx : mvPowerSeries_8 y (Finsupp.equivCongrLeft (M := ℕ) e α) = mvPowerSeries_8 (fun i => y (e i)) α := by
    unfold mvPowerSeries_8
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem discrDivisibility_5 : UnlikelyIntersections.B.MvPowerSeriesElimCondition_2 := ⟨discrDivisibility, logLeFinrank_7, mvPowerSeries_40⟩

end UnlikelyIntersections.B.EquivCongrLeftEquivCongrLeftApplyTheory
