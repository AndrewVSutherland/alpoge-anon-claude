module
public import P.ThetaIntegralModels.ThetaFunctionCharts.ProdCexpEqCexp
public import P.ThetaIntegralModels.ThetaConstants.SummableCexpEq
public import P.ThetaIntegralModels.ThetaConstants.DerivExpEqProdCexp

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

theorem addNeZero_45 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : SiegelImpl τ) (a : Fin g → ℝ)
    (z : Fin g → ℂ) : ∃ α β : Fin g → Fin 2,
      prodCexp_2 0 τ (fun j => a j + ((α j : ℕ) : ℝ) / 2) (fun j => z j + ((β j : ℕ) : ℂ) / 2) ≠ 0 := by
  by_contra hcon
  simp only [not_exists, not_not] at hcon
  set b : Fin g → ℝ := fun j => 2 * a j with hb
  have hprodImpl : ∀ w : Fin g → ℂ,
      prodCexp_2 0 τ b (fun j => 2 * z j - 3 * w j) * prodCexp_2 0 τ 0 w ^ 3 = 0 := by
    intro w
    have hR := summableCexpEq hτ ![b, 0, 0, 0] ![fun j => 2 * z j - 3 * w j, w, w, w]
    have hzeroImpl : ∀ α β : Fin g → Fin 2,
        prodCexp_5 0 τ (matrixInProof_269 ![b, 0, 0, 0] α)
          (matrixInProof_250 ![fun j => 2 * z j - 3 * w j, w, w, w] β) = 0 := by
      intro α β
      refine Finset.prod_eq_zero (Finset.mem_univ 0) ?_
      have h1 : matrixInProof_269 ![b, 0, 0, 0] α 0 = fun j => a j + ((α j : ℕ) : ℝ) / 2 := by
        funext j
        simp [matrixInProof_269, matrixInProof_215, Fin.sum_univ_four, hb]
      have h2 : matrixInProof_250 ![fun j => 2 * z j - 3 * w j, w, w, w] β 0 =
          fun j => z j + ((β j : ℕ) : ℂ) / 2 := by
        funext j
        simp [matrixInProof_250, matrixInProof_215, Fin.sum_univ_four]
        ring
      simp only [Pi.zero_apply]
      rw [h1, h2]
      exact hcon α β
    simp only [hzeroImpl, mul_zero, Finset.sum_const_zero] at hR
    rw [prodCexp_5, Fin.prod_univ_four] at hR
    rw [← hR]
    change _ = prodCexp_2 0 τ b (fun j => 2 * z j - 3 * w j) * prodCexp_2 0 τ 0 w *
      prodCexp_2 0 τ 0 w * prodCexp_2 0 τ 0 w
    ring
  obtain ⟨w₁, hw₁⟩ := prodCexpNeZero hτ
  set zp : Fin g → ℂ := w₁ - τ *ᵥ fun j => (b j : ℂ) with hPowEqPolynomial_2
  have hProdCexpDistinct : prodCexp_2 0 τ b zp ≠ 0 := by
    have h := prodCexpEqCexp hτ.1 0 b zp
    rw [zero_add, hPowEqPolynomial_2, sub_add_cancel] at h
    rw [hPowEqPolynomial_2, h]
    exact mul_ne_zero (Complex.exp_ne_zero _) hw₁
  set w₀ : Fin g → ℂ := fun j => (2 * z j - zp j) / 3 with hw₀
  set u : Fin g → ℂ := w₁ - w₀ with hu
  set v : Fin g → ℂ := fun j => -3 * u j with hvImpl
  have hargImpl : ∀ t : ℂ, (fun j => 2 * z j - 3 * (w₀ + t • u) j) = zp + t • v := by
    intro t
    funext j
    simp only [hw₀, hvImpl, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf : AnalyticOnNhd ℂ (fun t : ℂ => prodCexp_2 0 τ b (zp + t • v)) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      (hasDerivAtGtSum 0 hτ b zp v t).differentiableAt
  have hh : AnalyticOnNhd ℂ (fun t : ℂ => prodCexp_2 0 τ 0 (w₀ + t • u) ^ 3) Set.univ :=
    analyticOnNhd_univ_iff_differentiable.mpr fun t =>
      ((hasDerivAtGtSum 0 hτ 0 w₀ u t).differentiableAt).pow 3
  have hfh : ∀ t ∈ (Set.univ : Set ℂ),
      prodCexp_2 0 τ b (zp + t • v) * prodCexp_2 0 τ 0 (w₀ + t • u) ^ 3 = 0 := by
    intro t _
    rw [← hargImpl t]
    exact hprodImpl _
  rcases hf.eq_zero_or_eq_zero_of_mul_eq_zero hh hfh isPreconnected_univ with h | h
  · have h0 := h 0 (Set.mem_univ _)
    rw [zero_smul, add_zero] at h0
    exact hProdCexpDistinct h0
  · have h1 := h 1 (Set.mem_univ _)
    rw [one_smul, hu, add_sub_cancel] at h1
    exact hw₁ (pow_eq_zero_iff (by norm_num) |>.mp h1)

theorem valueNeZero_158 {M : ℕ} (hM : 0 < M) (h4 : 4 ∣ M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : SiegelImpl τ) : ∃ σ : CharZeroDerivationRankGermData g 2 → CharZeroDerivationRankGermData g M,
      ArithmeticAbelianHeightsCondition_36 σ ∧ expInProof_27 M τ σ ≠ 0 := by
  obtain ⟨N, rfl⟩ := h4
  have hN : 0 < N := by omega
  have hex : ∀ s : CharZeroDerivationRankGermData g 2, ∃ α β : Fin g → Fin 2,
      prodCexp_2 0 τ (fun j => ((s.1 j : ℕ) : ℝ) / 4 + ((α j : ℕ) : ℝ) / 2)
        (fun j => ((s.2 j : ℕ) : ℂ) / 4 + ((β j : ℕ) : ℂ) / 2) ≠ 0 :=
    fun s => addNeZero_45 hτ (fun j => ((s.1 j : ℕ) : ℝ) / 4)
      (fun j => ((s.2 j : ℕ) : ℂ) / 4)
  choose α β hαβ using hex
  have hlt : ∀ x y : Fin 2, (x : ℕ) * N + (y : ℕ) * (2 * N) < 4 * N := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    have hy : (y : ℕ) ≤ 1 := by omega
    nlinarith
  have hmodImpl : ∀ x y : Fin 2, ((x : ℕ) * N + (y : ℕ) * (2 * N)) % (4 * N / 2) = (x : ℕ) * (4 * N / 4) := by
    intro x y
    have hx : (x : ℕ) ≤ 1 := by omega
    rw [show 4 * N / 2 = 2 * N by omega, show 4 * N / 4 = N by omega, Nat.add_mul_mod_self_right]
    exact Nat.mod_eq_of_lt (by nlinarith)
  have realInProof_33 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hNCImpl : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  refine ⟨fun s => (fun j => ⟨(s.1 j : ℕ) * N + (α s j : ℕ) * (2 * N), hlt _ _⟩,
    fun j => ⟨(s.2 j : ℕ) * N + (β s j : ℕ) * (2 * N), hlt _ _⟩), fun s j => ⟨hmodImpl _ _, hmodImpl _ _⟩, ?_⟩
  rw [expInProof_27, Finset.prod_ne_zero_iff]
  intro s _
  rw [expInProof, tsumCongrMultisetEq, prodCexp]
  convert hαβ s using 2
  · funext j
    push_cast
    field_simp
    ring
  · funext j
    simp only [Pi.zero_apply, zero_add]
    push_cast
    field_simp
    ring

end Arithmetic.AbelianHeights
