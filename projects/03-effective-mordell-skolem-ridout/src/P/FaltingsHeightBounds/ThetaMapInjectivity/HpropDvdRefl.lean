module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition5

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

variable {g : ℕ}

private def arithmeticAbelianHeights_66 (N : ℕ) (p : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (((N : ℤ) * p j : ℤ) : ℂ)

private def arithmeticAbelianHeights_74 (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (p : Fin g → ℤ)
    (z : Fin g → ℂ) : ℂ :=
  -(Real.pi * I * (arithmeticAbelianHeights_66 N p ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_66 N p)) -
    2 * Real.pi * I * (arithmeticAbelianHeights_66 N p ⬝ᵥ z)

private lemma mulIdentity_825 (τ : Matrix (Fin g) (Fin g) ℂ) (K : ℕ)
    (p q : Fin g → ℤ) :
    (K : ℂ) • toAffinePoint_3 τ p q =
      toAffinePoint_3 τ (fun j => (K : ℤ) * p j) (fun j => (K : ℤ) * q j) := by
  funext i
  simp only [toAffinePoint_3, Pi.smul_apply, Pi.add_apply, mulVec, dotProduct, smul_eq_mul,
    Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma addEqExp_3 (hQ : MatrixIsSymmCondition) {N : ℕ} (hN : N ≠ 0)
    {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) :
    expInProof_9 N τ (z + (N : ℂ) • toAffinePoint_3 τ p q) =
      exp (arithmeticAbelianHeights_74 N τ p z) • expInProof_9 N τ z := by
  funext c
  simp only [expInProof_9, Pi.smul_apply, smul_eq_mul]
  rw [mulIdentity_825, hQ g N τ z _ _ c hτ]
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨∑ j, ((c.1 j : ℕ) : ℤ) * q j - ∑ j, p j * ((c.2 j : ℕ) : ℤ), ?_⟩
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have h1 : ((fun j => (((N : ℤ) * p j : ℤ) : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) =
      (arithmeticAbelianHeights_66 N p ⬝ᵥ z) + ∑ j, (p j : ℂ) * ((c.2 j : ℕ) : ℂ) := by
    simp only [arithmeticAbelianHeights_66, dotProduct, mul_add, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  have h2 : ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (((N : ℤ) * q j : ℤ) : ℂ)) =
      ∑ j, ((c.1 j : ℕ) : ℂ) * (q j : ℂ) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    field_simp
  rw [h1, h2, arithmeticAbelianHeights_74]
  unfold arithmeticAbelianHeights_66
  push_cast
  ring

private lemma addGt_37 (R : Matrix (Fin g) (Fin g) ℂ) (b : Fin g → ℂ) :
    Differentiable ℂ fun z : Fin g → ℂ => R *ᵥ z + b :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).differentiable.add_const b

private lemma addIdentity_786 (hI : MatrixSiegelCondition_9) {τ : Matrix (Fin g) (Fin g) ℂ}
    {z z' : Fin g → ℂ} (hτ : SiegelImpl τ) (h : ExpCondition_8 2 τ τ z z') :
    ∃ p q : Fin g → ℤ, z' = z + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q := by
  obtain ⟨p, q, hpq⟩ := hI g τ z z' hτ h
  exact ⟨p, q, by rw [hpq, Nat.cast_ofNat]⟩

theorem hpropDvdRefl : ArithmeticAbelianHeightsCondition_84 := by
  intro hD hV hI hQ hE g τ τ' R b hτ hτ' hprop
  have h2 : (0 : ℕ) < 2 := by norm_num
  have memComplSingletonIff_2 : 2 ∣ 2 := dvd_refl 2
  have inlInr : (2 : ℕ) ≠ 0 := by norm_num
  choose κ hValueNonneg_22 hκ using hprop
  have hθ : ∀ z, expInProof_9 2 τ z ≠ 0 := fun z => hV g 2 τ z h2 memComplSingletonIff_2 hτ
  have hcomp : ∀ z c, expInProof_2 2 τ z c ≠ 0 →
      κ z = expInProof_2 2 τ' (R *ᵥ z + b) c / expInProof_2 2 τ z c := by
    intro z c hc
    have h := congrFun (hκ z) c
    simp only [expInProof_9, Pi.smul_apply, smul_eq_mul] at h
    rw [h, mul_div_cancel_right₀ _ hc]
  have hdiff : Differentiable ℂ κ := by
    intro z0
    obtain ⟨c, hc⟩ : ∃ c, expInProof_2 2 τ z0 c ≠ 0 := by
      by_contra h
      push Not at h
      exact hθ z0 (funext h)
    have logHeightLeFinrank : ∀ᶠ z in nhds z0, expInProof_2 2 τ z c ≠ 0 :=
      (hD g 2 τ c hτ z0).continuousAt.eventually_ne hc
    have hnum : DifferentiableAt ℂ (fun z => expInProof_2 2 τ' (R *ᵥ z + b) c) z0 :=
      ((hD g 2 τ' c hτ').comp (addGt_37 R b)) z0
    have hden : DifferentiableAt ℂ (fun z => expInProof_2 2 τ z c) z0 := hD g 2 τ c hτ z0
    refine (hnum.mul (hden.inv hc)).congr_of_eventuallyEq ?_
    filter_upwards [logHeightLeFinrank] with z hz
    rw [hcomp z c hz, div_eq_mul_inv]
    rfl
  have hper : ∀ p q : Fin g → ℤ, ∃ (a : Fin g → ℂ) (c : ℂ), ∀ z,
      κ (z + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q) = exp (a ⬝ᵥ z + c) * κ z := by
    intro p q
    have hshift : ∀ z,
        expInProof_9 2 τ' (R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q)) =
        (κ (z + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q) * exp (arithmeticAbelianHeights_74 2 τ p z) / κ z) •
          expInProof_9 2 τ' (R *ᵥ z + b) := by
      intro z
      have h1 : R *ᵥ z + b + R *ᵥ (((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q) =
          R *ᵥ (z + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q) + b := by
        rw [mulVec_add]
        abel
      rw [h1, hκ, addEqExp_3 hQ inlInr hτ.1 z p q, hκ z, smul_smul, smul_smul]
      congr 1
      field_simp [hValueNonneg_22 z]
    obtain ⟨p', q', hpq⟩ := addIdentity_786 hI (z := R *ᵥ 0 + b)
      (z' := R *ᵥ 0 + b + R *ᵥ (((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q)) hτ'
      ⟨_, div_ne_zero (mul_ne_zero (hValueNonneg_22 _) (exp_ne_zero _)) (hValueNonneg_22 0), hshift 0⟩
    have lastInProof_6 : R *ᵥ (((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q) =
        ((2 : ℕ) : ℂ) • toAffinePoint_3 τ' p' q' :=
      add_left_cancel hpq
    refine ⟨(-(2 * Real.pi * I)) • (arithmeticAbelianHeights_66 2 p' ᵥ* R) +
        (2 * Real.pi * I) • arithmeticAbelianHeights_66 2 p,
      -(Real.pi * I * (arithmeticAbelianHeights_66 2 p' ⬝ᵥ τ' *ᵥ arithmeticAbelianHeights_66 2 p')) -
        2 * Real.pi * I * (arithmeticAbelianHeights_66 2 p' ⬝ᵥ b) +
        Real.pi * I * (arithmeticAbelianHeights_66 2 p ⬝ᵥ τ *ᵥ arithmeticAbelianHeights_66 2 p), fun z => ?_⟩
    have hz := hshift z
    rw [lastInProof_6, addEqExp_3 hQ inlInr hτ'.1] at hz
    have hscImpl := smul_left_injective ℂ (hV g 2 τ' (R *ᵥ z + b) h2 memComplSingletonIff_2 hτ') hz
    have hkeyImpl : κ (z + ((2 : ℕ) : ℂ) • toAffinePoint_3 τ p q) =
        exp (arithmeticAbelianHeights_74 2 τ' p' (R *ᵥ z + b) - arithmeticAbelianHeights_74 2 τ p z) * κ z := by
      rw [exp_sub, hscImpl]
      field_simp [hValueNonneg_22 z, exp_ne_zero]
    rw [hkeyImpl]
    congr 2
    simp only [arithmeticAbelianHeights_74, dotProduct_add, dotProduct_mulVec, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
    ring
  obtain ⟨A, l, c, extraInProof⟩ := hE g 2 τ κ h2 hτ hdiff hValueNonneg_22 hper
  exact ⟨A, l, c, fun z => by rw [hκ z, extraInProof z]⟩

end Arithmetic.AbelianHeights
