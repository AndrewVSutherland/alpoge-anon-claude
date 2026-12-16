import P.ExplicitAbelianVarieties.GoodReduction.ConsValSumUnivFive

open ExplicitBounds.ThetaFunctions
namespace ExplicitAbelianVarieties

open Matrix

variable {g h k j n r s t t' : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} {κ ν ν' : ℂ} {R : Subring ℂ}
    {x z : FinInProof (Fin h)}
  {B B' : FinInProof (Fin h) → FinInProof (Fin h) → ℝ} {F G : FinInProof (Fin h) →
    ℂ} {v w : FinInProof (Fin h) →ₗ[ℝ] FinInProof (Fin h)}

theorem MvPolynomialIsHomogeneousCondition_5.presheafMemLocalRing [IsLocalRing R] (hF : MvPolynomialIsHomogeneousCondition_5 W R r t B F) (hW : IsSymmPosDefCondition W)
    (b : GeneratesIntermediateFieldCondition r W κ R) (hr : 2 ≤ r)
    (ht : Even (t + r)) (hB : ∀ a c, B a c = ((r ^ j) ^ 2 : ℕ) * explicitBounds a c)
    (hz : GeneratesInProof R (intermediateFieldInProof_18 W κ (r ^ 2) z) ν) : F z / ν ^ (r ^ j) ^ 2 ∈ R := by
  have r₀ : r ≠ 0 := by omega
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have r₂ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have n₁ : ((r ^ j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ r₀)
  have : NeZero (r ^ 2 * r ^ j) := ⟨by positivity⟩
  obtain ⟨G, hG⟩ : ∃ G : FinInProof (Fin h) → ℂ, G = fun x => F (((r ^ j : ℕ) : ℝ)⁻¹ • x) :=
    ⟨_, rfl⟩
  have differentiableAtGtTop : DifferentiableExpCondition W 1 G := by
    obtain ⟨f, f₁, f₂⟩ := hF.subDotProductSmulDotProduct hW hB
    refine ⟨fun w => f (((r ^ j : ℕ) : ℂ)⁻¹ • w), by fun_prop, fun x => ?_⟩
    simp only [hG, f₂, smulFstSmulSndEq_2, Prod.smul_fst, explicitBoundsIdentity_4, smul_dotProduct,
      dotProduct_smul, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 2
    push_cast
    field_simp
  have period : ∀ l, expExpDifferentiable (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) G = G :=
    fun l => funext fun x => by
    have e : ((r ^ j : ℕ) : ℝ)⁻¹ • explicitBounds_2 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l) =
      r ^ 2 • explicitBounds_2 l := by
      rw [explicitBoundsEq, Int.cast_natCast, Nat.cast_mul, mul_comm, mul_smul,
        inv_smul_smul₀ n₁, Nat.cast_smul_eq_nsmul]
    have p := hF.period l (((r ^ j : ℕ) : ℝ)⁻¹ • x)
    have e' : B (r ^ 2 • explicitBounds_2 l) (((r ^ j : ℕ) : ℝ)⁻¹ • x) = explicitBounds
      (explicitBounds_2 (((r ^ 2 * r ^ j : ℕ) : ℤ) • l)) x := by
      rw [hB, explicitBoundsEq, ← Nat.cast_smul_eq_nsmul ℝ, explicitBoundsIdentity,
        explicitBoundsIdentity, explicitBoundsIdentity_2]
      push_cast
      field_simp
    obtain ⟨k, hk⟩ : Even (t + (r ^ 2 * r ^ j) ^ 2) := by
      rw [← pow_add, ← pow_mul]
      simpa [Nat.even_add, Nat.even_pow] using ht
    simp only [expExpDifferentiable, hG, Pi.smul_apply, smul_eq_mul, expDifferentiable, smul_add,
      Complex.ofReal_one, one_mul]
    rw [e, ← e', p, ← expEqPow, expIdentity_123, ← mul_assoc, ← expIdentity_4,
      expIdentity_9 (t := 0) (k * (l.1 ⬝ᵥ l.2)), expEqOne,
      one_mul]
    have hk' : (t : ℂ) + (r ^ 2 * r ^ j) ^ 2 = k + k := by exact_mod_cast hk
    simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    linear_combination (l.1 ⬝ᵥ l.2 : ℤ) * hk'
  have e := congrFun (submoduleEqCard (m := r ^ 2 * r ^ j) (F := G)) (r ^ j • z)
  rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← inv_mul_eq_iff_eq_mul₀ (by simp [r₀]),
    show G (r ^ j • z) = F z by
      rw [hG, ← Nat.cast_smul_eq_nsmul ℝ]; exact congrArg F (inv_smul_smul₀ n₁ z)] at e
  have inv : ((r ^ 2 * r ^ j : ℕ) : ℂ)⁻¹ ∈ R := by
    simpa [← inv_pow] using R.mul_mem (R.pow_mem b.1 j) (R.pow_mem b.1 2)
  rw [← e, mul_div_assoc, Finset.sum_div]
  refine R.mul_mem (by
    simpa [mul_comm, mul_pow] using R.mul_mem (R.pow_mem inv h) (R.pow_mem inv h))
    (R.sum_mem fun c _ => ?_)
  obtain ⟨a, ha⟩ := intermediateFieldIdentity_13 hW differentiableAtGtTop period c
  obtain ⟨l, y, hy, one⟩ := b.specMapIdentity_3 (oneNeZeroElim c)
  have u : ExplicitBoundsCondition_3 (nNeValuation r l) := isRatInProof_6 (oneNeZeroInProof l) r₀
  have h₁ : submoduleInProof_135 c G (nNeValuation r l) ∈ R := by
    rw [submoduleInProof_135, Finset.sum_apply]
    refine R.sum_mem fun d _ => R.mul_mem (by
      simpa using b.expMemR (oneNeZeroElim c)
        (oneNeZeroInProof _) (-2))
      (R.mul_mem (by simpa using b.2.1 ((valuationInteger d).1 ⬝ᵥ (valuationInteger d).2 : ℤ))
        (R.mul_mem (by
          simpa using b.expMemR (oneNeZeroInProof _) u 1) ?_))
    rw [hG]
    convert hF.value (j + 1) (l + (r : ℤ) • valuationInteger d) using 2
    rw [nNeValuation, nNeValuation, addIdentity_14, explicitBoundsEq, Int.cast_natCast, pow_succ r j,
      Nat.cast_mul, mul_inv, mul_smul,
      smul_add (r : ℝ)⁻¹, inv_smul_smul₀ r₁]
  convert R.mul_mem
    (R.mul_mem (R.mul_mem hy (b.expMemR (oneNeZeroElim c) u
    (-1))) h₁)
    (b.powMemR hW hr hz j (valuationInteger c)) using 1
  have h₂ : expInProof_3 ((-1 : ℤ) * explicitBounds (explicitBounds_4 c) (nNeValuation r l)) * expInProof_3
    ((1 : ℝ) * explicitBounds (explicitBounds_4 c) (nNeValuation r l)) = 1 := by
    simp [← expIdentity_4, expEqOne]
  rw [ha, intermediateFieldInProof_18,
    show nNeValuation (r ^ 2 * r ^ j) (valuationInteger c) = explicitBounds_4 c
    from (valuationIntegerIdentity c).symm]
  simp only [Pi.smul_apply, smul_eq_mul]
  generalize expDifferentiable 1 (explicitBounds_4 c) (expInProof_6 W) (r ^ j • z) = T
  rw [expDifferentiable, add_comm _ (explicitBounds_4 c)]
  linear_combination (-a * T / ν ^ (r ^ j) ^ 2) * (one + y * κ * expInProof_6 W
    (explicitBounds_4 c + nNeValuation r l) * h₂)

end ExplicitAbelianVarieties
