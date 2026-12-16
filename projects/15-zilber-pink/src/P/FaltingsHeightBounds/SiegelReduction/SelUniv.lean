module

public import P.FaltingsHeightBounds.SiegelReduction.ArithmeticAbelianHeightsCondition3

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

private lemma expIdentity_273 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm)
    {u α' w β' b bbImpl v : Fin g → ℂ} (hw : w = u + α') (hb : bbImpl = β' + b)
    (hvImpl : v = τ *ᵥ α' + β' + b) :
    exp (Real.pi * I * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * (w ⬝ᵥ bbImpl)) =
      exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))) *
        exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) + 2 * Real.pi * I * (u ⬝ᵥ v)) := by
  subst hw hb hvImpl
  have hsym : α' ⬝ᵥ τ *ᵥ u = u ⬝ᵥ τ *ᵥ α' := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]
  rw [← exp_add]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  linear_combination (Real.pi * I) * hsym

private lemma addLtMul_4 {m : ℕ} (hm : 0 < m) (a b : Fin 2) :
    m * ((a : ℕ) + 2 * (b : ℕ)) < 4 * m := by
  fin_cases a <;> fin_cases b <;> simp <;> omega

private def castLEInProof_4 {m : ℕ} (hm : 0 < m) (e h : CharZeroDerivationRankGermData g 2) :
    CharZeroDerivationRankGermData g (4 * m) :=
  (fun j => ⟨m * ((e.1 j : ℕ) + 2 * (h.1 j : ℕ)), addLtMul_4 hm _ _⟩,
    fun j => ⟨m * ((e.2 j : ℕ) + 2 * (h.2 j : ℕ)), addLtMul_4 hm _ _⟩)

private def arithmeticAbelianHeights_323 (τ : Matrix (Fin g) (Fin g) ℂ) (e : CharZeroDerivationRankGermData g 2) : Fin g → ℂ :=
  τ *ᵥ (fun j => ((e.1 j : ℕ) : ℂ) / 4) + fun j => ((e.2 j : ℕ) : ℂ) / 4

private lemma castLEIdentity_5 {m : ℕ} (hm : 0 < m) (e h : CharZeroDerivationRankGermData g 2) :
    eqnInProof_2 (4 * m) (castLEInProof_4 hm e h) = (fun j => (e.1 j : ℕ), fun j => (e.2 j : ℕ)) := by
  have key : ∀ a b : Fin 2, 4 * (m * ((a : ℕ) + 2 * (b : ℕ))) / (4 * m) % 2 = a := by
    intro a b
    rw [← mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
    omega
  ext j
  · exact key (e.1 j) (h.1 j)
  · exact key (e.2 j) (h.2 j)

private lemma castLEInProof_5 {m : ℕ} (hm : 0 < m) (e h : CharZeroDerivationRankGermData g 2) :
    EqnCondition_4 (4 * m) (castLEInProof_4 hm e h) := by
  intro j
  refine ⟨⟨(e.1 j : ℕ) + 2 * (h.1 j : ℕ), ?_⟩, ⟨(e.2 j : ℕ) + 2 * (h.2 j : ℕ), ?_⟩⟩ <;>
    simp only [castLEInProof_4] <;> ring

private lemma diagonalEqCexp {m : ℕ} (hm : 0 < m) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (e h : CharZeroDerivationRankGermData g 2) :
    ∃ K : ℂ, K ≠ 0 ∧ expInProof (4 * m) τ (castLEInProof_4 hm e h) =
      K * expInProof_2 2 τ (arithmeticAbelianHeights_323 τ e) h := by
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  set α' : Fin g → ℂ := fun j => ((e.1 j : ℕ) : ℂ) / 4
  set β' : Fin g → ℂ := fun j => ((e.2 j : ℕ) : ℂ) / 4
  set b : Fin g → ℂ := fun j => ((h.2 j : ℕ) : ℂ) / 2
  refine ⟨exp (Real.pi * I * (α' ⬝ᵥ τ *ᵥ α') + 2 * Real.pi * I * (α' ⬝ᵥ (β' + b))),
    exp_ne_zero _, ?_⟩
  unfold expInProof expInProof_2
  rw [← tsum_mul_left]
  refine tsum_congr fun n => expIdentity_273 hτ ?_ ?_ ?_
  · funext j
    simp only [castLEInProof_4, Pi.add_apply, α']
    push_cast
    field_simp
    ring
  · funext j
    simp only [castLEInProof_4, Pi.add_apply, Pi.zero_apply, β', b]
    push_cast
    field_simp
    ring
  · funext j
    simp only [arithmeticAbelianHeights_323, Pi.add_apply, α', β', b]
    push_cast
    ring

public theorem selUniv_2 : ArithmeticAbelianHeightsCondition_53 := by
  intro H g M hM h4 τ hτ
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  choose selImpl hInrIdentity using fun e : CharZeroDerivationRankGermData g 2 => H g τ hτ (arithmeticAbelianHeights_323 τ e)
  refine ⟨Finset.univ.image fun e => castLEInProof_4 hm e (selImpl e), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    exact castLEInProof_5 hm e (selImpl e)
  · intro c hc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    rw [castLEIdentity_5]
    exact fun j => ⟨(e.1 j).isLt, (e.2 j).isLt⟩
  · intro c hc c' hc' hcc
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc)
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hc')
    rw [castLEIdentity_5, castLEIdentity_5, Prod.mk.injEq] at hcc
    have : e = e' := Prod.ext (funext fun j => Fin.ext (congrFun hcc.1 j))
      (funext fun j => Fin.ext (congrFun hcc.2 j))
    rw [this]
  · intro p hp
    let e : CharZeroDerivationRankGermData g 2 := (fun j => ⟨p.1 j, (hp j).1⟩, fun j => ⟨p.2 j, (hp j).2⟩)
    refine ⟨castLEInProof_4 hm e (selImpl e), Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_univ e)), ?_⟩
    rw [castLEIdentity_5]
  · simp only [mvPolynomialInProof_24, map_prod, eval_X, expInProof_4]
    refine Finset.prod_ne_zero_iff.mpr fun c hc => ?_
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨K, hK, hθ⟩ := diagonalEqCexp hm hτ.1 e (selImpl e)
    rw [hθ]
    exact mul_ne_zero hK (hInrIdentity e)

end Arithmetic.AbelianHeights
