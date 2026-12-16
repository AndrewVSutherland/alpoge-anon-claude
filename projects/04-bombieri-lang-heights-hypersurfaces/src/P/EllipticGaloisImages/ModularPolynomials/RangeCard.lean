module

public import P.EllipticGaloisImages.ModularPolynomials.IsIntegralEqEval
public import P.EllipticGaloisImages.ModularPolynomials.CoeffEqAlgebraMap
public import P.EllipticGaloisImages.ModularPolynomials.IsIntegralAlgHomIffOfId
public import P.EllipticGaloisImages.ModularPolynomials.AtImInftyTendstoNormInvNhdsNEZeroAtTop
public import P.EllipticGaloisImages.ModularPolynomials.NatDegreeIdentity
public import P.EllipticGaloisImages.ModularPolynomials.NormEqDiscriminant
public import P.EllipticGaloisImages.ModularPolynomials.DetEqAdd

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace UpperHalfPlaneMatrixGroupsTheory_2

theorem coeffEqCastRingHom_3 (m k : ℕ) :
    ∃ P : ℤ[X], ∀ τ,
      (discriminantInProof_3 m τ).coeff k = (P.map (Int.castRingHom ℂ)).eval (discriminantInProof_2 τ) := by
  obtain ⟨P₁, hint, h₁⟩ := isIntegralEqEval m k
  obtain ⟨P₂, h₂⟩ := coeffEqAlgebraMap_2 m k
  have hP : P₁ = P₂.map (algebraMap ℚ ℂ) := pEqQ_4 fun τ ↦ by rw [← h₁, h₂]
  have hl : P₁ ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨z, hz⟩ := zEqN (hint n)
      ⟨P₂.coeff n, by rw [hP, Polynomial.coeff_map]; rfl⟩
    exact ⟨z, by simp [hz]⟩
  obtain ⟨P, hSubringGtMvPolynomial⟩ := Polynomial.mem_lifts _ |>.mp hl
  exact ⟨P, fun τ ↦ by rw [hSubringGtMvPolynomial, h₁]⟩

def isSquareInProof (m k : ℕ) : ℤ[X] :=
  (coeffEqCastRingHom_3 m k).choose

theorem coeffEqCastRingHom (m k : ℕ) (τ : ℍ) :
    (discriminantInProof_3 m τ).coeff k =
      ((isSquareInProof m k).map (Int.castRingHom ℂ)).eval (discriminantInProof_2 τ) :=
  (coeffEqCastRingHom_3 m k).choose_spec τ

def rangeCard_3 (m : ℕ) : ℤ[X] :=
  ∑ k ∈ Finset.range ((divisorsAntidiagonalBiUnion m).card + 1), X ^ k * isSquareInProof m k

theorem rangeCardEqDiscriminant (m : ℕ) (τ : ℍ) :
    ((rangeCard_3 m).map (Int.castRingHom ℂ)).eval (discriminantInProof_2 τ) =
      ∏ x ∈ divisorsAntidiagonalBiUnion m, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ)) := by
  have hprodImpl : ∏ x ∈ divisorsAntidiagonalBiUnion m, (discriminantInProof_2 τ - discriminantInProof_2 (ofComplexInProof_2 x τ)) =
      (discriminantInProof_3 m τ).eval (discriminantInProof_2 τ) := by
    simp [discriminantInProof_3, Polynomial.eval_prod]
  rw [hprodImpl, Polynomial.eval_eq_sum_range (p := discriminantInProof_3 m τ), natDegreeEqCard]
  simp only [rangeCard_3, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeffEqCastRingHom, mul_comm]

theorem isUnitRangeCard {m : ℕ} (hm : 0 < m) (hsq : ¬IsSquare m) :
    IsUnit (rangeCard_3 m).leadingCoeff := by
  obtain ⟨a, c, hc, he⟩ := normEqDiscriminant hm hsq
  obtain ⟨hdegImpl, hcoeff⟩ := natDegreeIdentity_10
    (P := (rangeCard_3 m).map (Int.castRingHom ℂ))
    (fun τ ↦ (rangeCardEqDiscriminant m τ).symm) he
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hc0 : c 0 ≠ 0 := by
    intro h
    simp [h] at hc
  have hSubfieldIdentity_4 : ((rangeCard_3 m).map (Int.castRingHom ℂ)).natDegree = a :=
    le_antisymm hdegImpl (Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact hc0))
  rw [Polynomial.natDegree_map_eq_of_injective hinj] at hSubfieldIdentity_4
  have hlc : (((rangeCard_3 m).leadingCoeff : ℤ) : ℂ) = c 0 := by
    rw [Polynomial.leadingCoeff, hSubfieldIdentity_4, ← hcoeff, Polynomial.coeff_map]
    rfl
  have h1 : |((rangeCard_3 m).leadingCoeff : ℝ)| = 1 := by
    rw [← hc, ← hlc, Complex.norm_intCast]
  have h2 : |(rangeCard_3 m).leadingCoeff| = 1 := by exact_mod_cast h1
  rw [Int.isUnit_iff]
  rcases abs_eq zero_le_one |>.mp h2 with h | h
  · exact Or.inl h
  · exact Or.inr h

theorem isIntegralDiscriminant (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : ¬IsSquare A.det)
    (τ : ℍ) (hτ : (A 0 0 * τ + A 0 1 : ℂ) = τ * (A 1 0 * τ + A 1 1)) :
    IsIntegral ℤ (discriminantInProof_2 τ) := by
  classical
  have hdetImpl : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hy : 0 < τ.im := τ.im_pos
  have hreImpl := congrArg Complex.re hτ
  have himImpl := congrArg Complex.im hτ
  simp only [Complex.add_re, Complex.mul_re, Complex.intCast_re, Complex.intCast_im,
    Complex.add_im, Complex.mul_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul,
    sub_zero, add_zero] at hreImpl himImpl
  have hc : A 1 0 ≠ 0 := by
    intro hc0
    have hCoeffEqPosOfNeZero : ((A 1 0 : ℤ) : ℝ) = 0 := by exact_mod_cast hc0
    rw [hCoeffEqPosOfNeZero] at hreImpl himImpl
    have sumBound : ((A 0 0 : ℤ) : ℝ) = A 1 1 := by
      have : (((A 0 0 : ℤ) : ℝ) - A 1 1) * τ.im = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hy.ne'
    have hb : ((A 0 1 : ℤ) : ℝ) = 0 := by linear_combination hreImpl - τ.re * sumBound
    apply hA
    refine ⟨A 0 0, ?_⟩
    rw [hdetImpl, hc0]
    have h1 : A 0 0 = A 1 1 := by exact_mod_cast sumBound
    have h2 : A 0 1 = 0 := by exact_mod_cast hb
    rw [h1, h2]
    ring
  have hcR : ((A 1 0 : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hc
  have hx : ((A 0 0 : ℤ) : ℝ) - A 1 1 = 2 * A 1 0 * τ.re := by
    have : (((A 0 0 : ℤ) : ℝ) - A 1 1 - 2 * A 1 0 * τ.re) * τ.im = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hy.ne'
  have h4 : 4 * ((A.det : ℤ) : ℝ) =
      (((A 0 0 : ℤ) : ℝ) + A 1 1) ^ 2 + 4 * ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [hdetImpl]
    push_cast
    have hb : ((A 0 1 : ℤ) : ℝ) = -(A 1 0) * (τ.re ^ 2 + τ.im ^ 2) := by
      linear_combination hreImpl - τ.re * hx
    rw [hb]
    have : ((A 0 0 : ℤ) : ℝ) = A 1 1 + 2 * A 1 0 * τ.re := by linarith
    rw [this]
    ring
  have hDetEqLtOfLtOfLe : 0 < A.det := by
    have : (0 : ℝ) < 4 * ((A.det : ℤ) : ℝ) := by
      rw [h4]
      have : 0 < ((A 1 0 : ℤ) : ℝ) ^ 2 * τ.im ^ 2 := by positivity
      nlinarith [sq_nonneg (((A 0 0 : ℤ) : ℝ) + A 1 1)]
    have : (0 : ℝ) < ((A.det : ℤ) : ℝ) := by linarith
    exact_mod_cast this
  set m := A.det.toNat with hm
  have hDetNeHprod : (m : ℤ) = A.det := Int.toNat_of_nonneg hDetEqLtOfLtOfLe.le
  have hm0 : 0 < m := by omega
  have hsq : ¬IsSquare m := by
    rintro ⟨r, hr⟩
    apply hA
    exact ⟨r, by rw [← hDetNeHprod, hr]; push_cast; ring⟩
  obtain ⟨γ, x, hxm, hγ⟩ := detEqAdd A hDetEqLtOfLtOfLe
  have hden : ((A 1 0 : ℂ) * τ + A 1 1) ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, zero_mul, add_zero, Complex.zero_im] at this
    rcases mul_eq_zero.mp this with h | h
    · exact hcR h
    · exact hy.ne' h
  have hfix : γ • ofComplexInProof_2 x τ = τ := by
    apply UpperHalfPlane.ext
    rw [hγ τ, div_eq_iff hden, hτ]
  have hjj : discriminantInProof_2 τ = discriminantInProof_2 (ofComplexInProof_2 x τ) := by
    calc discriminantInProof_2 τ = discriminantInProof_2 (γ • ofComplexInProof_2 x τ) := by rw [hfix]
      _ = discriminantInProof_2 (ofComplexInProof_2 x τ) := discriminantIdentity γ _
  have oneLeExpExp : ((rangeCard_3 m).map (Int.castRingHom ℂ)).eval (discriminantInProof_2 τ) = 0 := by
    rw [rangeCardEqDiscriminant]
    exact Finset.prod_eq_zero hxm (by rw [hjj, sub_self])
  obtain ⟨u, hu⟩ := isUnitRangeCard hm0 hsq
  refine ⟨Polynomial.C (↑u⁻¹ : ℤ) * rangeCard_3 m, ?_, ?_⟩
  · exact Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu]; simp)
  · rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, ← Polynomial.eval_map, algebraMap_int_eq, oneLeExpExp,
      mul_zero]

end UpperHalfPlaneMatrixGroupsTheory_2
