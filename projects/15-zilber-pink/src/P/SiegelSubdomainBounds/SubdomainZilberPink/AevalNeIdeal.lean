import P.SiegelSubdomainBounds.SubdomainZeroEstimates.SubgroupArithmeticActionSpanBound
set_option autoImplicit false
noncomputable section
namespace SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
open Matrix Complex MvPolynomial SiegelModularVarieties SubdomainZilberPink.BijectiveFderivCondition

variable {g : ℕ} {W : Set (Pt g)} {Δ : Subgroup (submoduleAddSubmonoid g)}

section SubgroupCoreConditionCondition

variable {M : ℕ}

lemma differentiableOnConst (c : ℂ) : SubgroupArithmeticActionSpanBound W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma differentiableOnConst_2 (k : ℕ) : SubgroupArithmeticActionSpanBound W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma addGt_53 {k : ℕ} {u v : Pt g → ℂ} (hu : SubgroupArithmeticActionSpanBound W Δ M k u) (hvImpl : SubgroupArithmeticActionSpanBound W Δ M k v) :
    SubgroupArithmeticActionSpanBound W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := hvImpl.bdd
  refine ⟨hu.differentiableAtGtTop.add hvImpl.differentiableAtGtTop, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, hvImpl.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖spanBound M τ‖ ^ k + C₂ * ‖spanBound M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖spanBound M τ‖ ^ k := by ring

lemma addGtMul_5 {a b : ℕ} {u v : Pt g → ℂ} (hu : SubgroupArithmeticActionSpanBound W Δ M a u) (hvImpl : SubgroupArithmeticActionSpanBound W Δ M b v) :
    SubgroupArithmeticActionSpanBound W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := hvImpl.bdd
  refine ⟨hu.differentiableAtGtTop.mul hvImpl.differentiableAtGtTop, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, hvImpl.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖spanBound M τ‖ ^ a) * (C₂ * ‖spanBound M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖spanBound M τ‖ ^ (a + b) := by ring

end SubgroupCoreConditionCondition

section Line

variable {κ : Type}

def aevalNeIdeal (b : κ → ℕ) (u : κ → Pt g → ℂ) (τ : Pt g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma evalIdentity_122 (b : κ → ℕ) (u : κ → Pt g → ℂ) (τ : Pt g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (aevalNeIdeal b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [aevalNeIdeal]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [aevalNeIdeal, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma coeffGt_2 {M : ℕ} {b : κ → ℕ} {u : κ → Pt g → ℂ}
    (hu : ∀ i, SubgroupArithmeticActionSpanBound W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    SubgroupArithmeticActionSpanBound W Δ M k fun τ => (aevalNeIdeal b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (aevalNeIdeal b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [aevalNeIdeal]
      rw [h]
      exact differentiableOnConst a
    · have h : (fun τ => (aevalNeIdeal b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [aevalNeIdeal]
      rw [h]
      exact differentiableOnConst_2 _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact addGt_53 (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (aevalNeIdeal b u τ (p * X i)).coeff k =
        if b i ≤ k then (aevalNeIdeal b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : aevalNeIdeal b u τ (p * X i) =
          aevalNeIdeal b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [aevalNeIdeal, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := addGtMul_5 (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact differentiableOnConst_2 k

end Line

end SubdomainZilberPink.DiffContDiffOnDifferentiableOnData
