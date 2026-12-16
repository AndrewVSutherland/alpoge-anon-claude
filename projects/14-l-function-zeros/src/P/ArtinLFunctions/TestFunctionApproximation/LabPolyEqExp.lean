module

public import P.ArtinLFunctions.TestFunctionApproximation.TargetExp
public import P.ArtinLFunctions.TestFunctionApproximation.MulIdentity

@[expose] public section

namespace ArtinLSeries.IntervalIntegralEVariationOnTheory

open MeasureTheory

variable {G : Type*} [Group G] [Fintype G]

theorem labPolyEqExp {φ : G → ℕ → ℕ → ℕ → ℝ} {η β ε T Δ c1 γ : ℝ} {ψ : G → ℂ} {m R : ℕ}
    (hm : 4 ≤ m) (hΔ : Δ = 1 / (m : ℝ)) (hη : 0 < η) (hLe_63 : η ≤ β) (hMulBound_34 : β ≤ 1 / (4 * m))
    (hRT : (R : ℝ) * Δ ≤ T) :
    labPoly η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expInProof_42 ε T Δ i.2) (fun i : G × Fin R => rangeFilter_9 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => targetExp φ η β ε T Δ γ ψ i.1 i.2 * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) =
      fun τ u => expInProof_60 ε T Δ c1 * expInProof_33 (rangeTargetExp φ η β ε T Δ γ ψ R) τ u := by
  classical
  funext τ u
  have hfl : ∀ r : ℕ, ∀ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ, ⌊(s : ℝ) * η⌋₊ = ⌊(r : ℝ) * Δ⌋₊ := by
    intro r s hs
    unfold rangeFilter_9 at hs
    obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hs
    rw [hΔ] at h1 h2 ⊢
    refine mulIdentity_461 (by omega) h1 ?_
    have : (0 : ℝ) ≤ β := by linarith
    nlinarith
  have he : ∀ u : ℝ, Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := fun u => by
    rw [← Real.exp_add]; simp
  calc labPoly η φ (fun i : G × Fin R => i.1) (fun i : G × Fin R => expInProof_42 ε T Δ i.2) (fun i : G × Fin R => rangeFilter_9 η β ((i.2 : ℕ) * Δ) Δ) (fun (i : G × Fin R) (s : ℕ) => targetExp φ η β ε T Δ γ ψ i.1 i.2 * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2)) τ u
      = ∑ r : Fin R, ∑ s ∈ rangeFilter_9 η β (((r : ℕ) : ℝ) * Δ) Δ,
          targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            polyInProof η (φ τ ⌊(s : ℝ) * η⌋₊ (expInProof_42 ε T Δ r)) s u := by
        unfold labPoly
        rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_eq_single τ]
        · simp
        · intro τ' _ h
          simp [h]
        · simp
    _ = ∑ r ∈ Finset.range R, ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ,
          targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            polyInProof η (φ τ ⌊(s : ℝ) * η⌋₊ (expInProof_42 ε T Δ r)) s u :=
        Fin.sum_univ_eq_sum_range (fun r : ℕ => ∑ s ∈ rangeFilter_9 η β ((r : ℝ) * Δ) Δ,
          targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
            polyInProof η (φ τ ⌊(s : ℝ) * η⌋₊ (expInProof_42 ε T Δ r)) s u) R
    _ = ∑ r ∈ Finset.range R, expInProof_60 ε T Δ c1 * (Real.exp (u / 2) *
          (targetExp φ η β ε T Δ γ ψ τ r * expInProof_64 φ η β ε T Δ τ r u)) := by
        refine Finset.sum_congr rfl fun r _ => ?_
        unfold expInProof_64 expRangeFilter expInProof_43
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        rw [hfl r s hs]
        calc _ = targetExp φ η β ε T Δ γ ψ τ r * expInProof_60 ε T Δ c1 * Real.exp ((s : ℝ) * η / 2) *
              polyInProof η (φ τ ⌊(r : ℝ) * Δ⌋₊ (expInProof_42 ε T Δ r)) s u *
                (Real.exp (u / 2) * Real.exp (-(u / 2))) := by rw [he, mul_one]
          _ = _ := by ring
    _ = expInProof_60 ε T Δ c1 * expInProof_33 (rangeTargetExp φ η β ε T Δ γ ψ R) τ u := by
        unfold expInProof_33 rangeTargetExp
        rw [Finset.mul_sum, Finset.mul_sum]

end ArtinLSeries.IntervalIntegralEVariationOnTheory
