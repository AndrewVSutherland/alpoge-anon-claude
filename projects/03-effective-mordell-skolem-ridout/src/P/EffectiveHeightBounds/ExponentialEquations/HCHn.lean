module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

private theorem htermAbsMul {s : ℕ} (H E : ℕ) (q : Fin s → ℕ) (c : Fin s → ℤ) (β : ℤ)
    (n : Fin s → ℕ) (hq : ∀ i, q i ≤ H) (hc : ∀ i, |c i| ≤ H) (hβ : |β| ≤ H)
    (hn : ∀ i, n i ≤ E) :
    |β - ∑ i, c i * (q i : ℤ) ^ n i| ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
  have htermImpl : ∀ i, |c i * (q i : ℤ) ^ n i| ≤ ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
    intro i
    rw [abs_mul, abs_pow, Nat.abs_cast]
    have hDegreeOfNeZero : (q i : ℤ) ≤ (H : ℤ) + 1 := by exact_mod_cast (hq i).trans (Nat.le_succ H)
    have h1 : |c i| ≤ (H : ℤ) + 1 := by linarith [hc i]
    have h2 : (q i : ℤ) ^ n i ≤ ((H : ℤ) + 1) ^ E :=
      (pow_le_pow_left₀ (by positivity) hDegreeOfNeZero _).trans
        (pow_le_pow_right₀ (by linarith [Int.natCast_nonneg H]) (hn i))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  calc |β - ∑ i, c i * (q i : ℤ) ^ n i|
      ≤ |β| + |∑ i, c i * (q i : ℤ) ^ n i| := abs_sub _ _
    _ ≤ |β| + ∑ i, |c i * (q i : ℤ) ^ n i| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ (H : ℤ) + ∑ _i : Fin s, ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        gcongr with i; exact htermImpl i
    _ ≤ (H : ℤ) + 1 + s * ((H : ℤ) + 1) * ((H : ℤ) + 1) ^ E := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        linarith

theorem hCHn (A : ℕ → ℕ) : PrimeConditionCondition_18 A := by
  intro hRed hOneEqBy s L D H q C C' b hq hMvPolynomialDivisibility hC hC' hb n z aevalElim_16
  obtain ⟨n', z₁, hExtendDet, hn'⟩ := hRed s L D H q C C' b hq hMvPolynomialDivisibility hC hC' hb n z aevalElim_16
  obtain ⟨-, -, -, -, -, -, hbound⟩ := hOneEqBy L D H C' hC'
  let w : Fin L → ℤ := fun r => b r - ∑ i, C r i * (q i : ℤ) ^ n' i
  have hwz : ∀ r, ∑ d, C' r d * z₁ d = w r := fun r => by
    have := hExtendDet r
    simp only [w]
    linarith
  have hWBound : ∀ r, |w r| ≤ (arithmeticRoth_73 A s L H : ℤ) := fun r => by
    have := htermAbsMul H (succMaxLe A s L H) q (C r) (b r) n' hMvPolynomialDivisibility (hC r) (hb r) hn'
    simp only [w, arithmeticRoth_73]
    push_cast
    exact this
  obtain ⟨z', hz', hHzHbound⟩ := hbound w (arithmeticRoth_73 A s L H) hWBound ⟨z₁, hwz⟩
  refine ⟨n', z', fun r => ?_, fun i => (hn' i).trans ?_, fun d => (hHzHbound d).trans ?_⟩
  · have := hz' r
    simp only [w] at this
    linarith
  · unfold factorialInProof_68
    omega
  · have hle : factorialInProof_34 L H + L * factorialInProof_34 L H * (arithmeticRoth_73 A s L H + D * (H + 1) *
        factorialInProof_34 L H) ≤ factorialInProof_68 A s L D H := by
      unfold factorialInProof_68
      rw [add_assoc]
      exact Nat.le_add_left _ _
    exact_mod_cast hle

end Arithmetic.Roth.Subspace
