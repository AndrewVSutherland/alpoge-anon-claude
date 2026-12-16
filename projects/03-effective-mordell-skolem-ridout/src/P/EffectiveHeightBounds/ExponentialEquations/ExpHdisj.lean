module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth.Subspace
open NumberField

private lemma mulGt_118 {ι R : Type} [Field R] {y : ι → R} {I : Finset ι}
    (h : CardCondition_22 y I) {c : R} (hc : c ≠ 0) :
    CardCondition_22 (fun i => c * y i) I := by
  obtain ⟨hcard, hNeInProof, hsum, hminImpl⟩ := h
  refine ⟨hcard, fun i hi => mul_ne_zero hc (hNeInProof i hi), ?_, fun J hJImpl hJne => ?_⟩
  · rw [← Finset.mul_sum, hsum, mul_zero]
  · rw [← Finset.mul_sum]
    exact mul_ne_zero hc (hminImpl J hJImpl hJne)

private lemma expInProof_116 {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {k : ℕ} {γ : Fin k → Kˣ}
    (hγ : ∀ i, FinitePlaceCondition T (γ i : K)) (n : Fin k → ℤ) :
    FinitePlaceCondition T (expInProof_13 γ n : K) := by
  refine ⟨Units.ne_zero _, fun v hvImpl => ?_⟩
  simp only [expInProof_13, Units.coe_prod, Units.val_zpow_eq_zpow_val, map_prod, map_zpow₀]
  exact Finset.prod_eq_one fun i _ => by rw [(hγ i).2 v hvImpl, one_zpow]

private lemma unitsNeZero {K : Type} [Field K] [NumberField K]
    {T : Finset (FinitePlace K)} {u w : Kˣ} (hu : FinitePlaceCondition T (u : K))
    (hw : FinitePlaceCondition T (w : K)) : FinitePlaceCondition T ((u / w : Kˣ) : K) := by
  refine ⟨Units.ne_zero _, fun v hvImpl => ?_⟩
  rw [Units.val_div_eq_div_val, map_div₀, hu.2 v hvImpl, hw.2 v hvImpl, div_one]

theorem expHdisj (A : ℕ → ℕ → ℕ) : DisjointConditionCondition A := by
  intro hLam reflInProof_14 K _ _ d hd T r k a β hβ n hn
  set y : Fin r → K := fun j => a j * (expInProof_13 (β j) n : K) with hy
  obtain ⟨P, hminImpl, hdisj, hcov⟩ := hLam K (Fin r) y hn
  refine ⟨P, hminImpl, hdisj, fun j hj => hcov j (mul_ne_zero hj (Units.ne_zero _)), ?_⟩
  intro I hI j₀ hMulLeAdd j hj
  set x : Fin r → K := fun j' =>
    ((expInProof_13 (β j') n / expInProof_13 (β j₀) n : Kˣ) : K) with hx
  have hx₀ : x j₀ = 1 := by simp [hx]
  have hxunit : ∀ j' ∈ I, FinitePlaceCondition T (x j') := fun j' _ =>
    unitsNeZero (expInProof_116 (hβ j') n)
      (expInProof_116 (hβ j₀) n)
  have hax : (fun j' => a j' * x j') =
      fun j' => ((expInProof_13 (β j₀) n : K))⁻¹ * y j' := by
    funext j'
    simp only [hx, hy, Units.val_div_eq_div_val]
    ring
  have hCardConditionEqBy : CardCondition_22 (fun j' => a j' * x j') I := by
    rw [hax]
    exact mulGt_118 (hminImpl I hI) (inv_ne_zero (Units.ne_zero _))
  exact reflInProof_14 K d hd T r a x I j₀ hMulLeAdd hx₀ hxunit hCardConditionEqBy j hj

end Arithmetic.Roth.Subspace
