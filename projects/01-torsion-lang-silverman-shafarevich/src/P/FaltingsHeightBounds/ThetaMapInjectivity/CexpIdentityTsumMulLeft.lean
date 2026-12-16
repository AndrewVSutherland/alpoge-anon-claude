module
public import P.FaltingsHeightBounds.ThetaMapInjectivity.ArithmeticAbelianHeightsCondition3

noncomputable section

namespace Arithmetic.AbelianHeights

open Matrix Complex

private def cexpInProof {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : CharZeroDerivationRankGermData g N) (n : Fin g → ℤ) : ℂ :=
  let u : Fin g → ℂ := fun j => n j + ((c.1 j : ℕ) : ℂ) / N
  exp (Real.pi * I * (u ⬝ᵥ τ *ᵥ u) +
    2 * Real.pi * I * (u ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N))

private lemma cexpIdentity_2 {g : ℕ} (N : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : CharZeroDerivationRankGermData g N) :
    expInProof_2 N τ z c = ∑' n, cexpInProof N τ z c n :=
  rfl

private lemma dotProductMulVecDotProductCommEq {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (x y : Fin g → ℂ) : x ⬝ᵥ τ *ᵥ y = y ⬝ᵥ τ *ᵥ x := by
  rw [dotProduct_mulVec, ← mulVec_transpose, hτ.eq, dotProduct_comm]

private lemma cexpEqExp_13 {g N : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : τ.IsSymm) (z : Fin g → ℂ) (p q : Fin g → ℤ) (c : CharZeroDerivationRankGermData g N)
    (n : Fin g → ℤ) :
    cexpInProof N τ (z + toAffinePoint_3 τ p q) c n =
      exp (-(Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (p j : ℂ))) -
          2 * Real.pi * I * ((fun j => (p j : ℂ)) ⬝ᵥ fun j => z j + ((c.2 j : ℕ) : ℂ) / N) +
          2 * Real.pi * I * ((fun j => ((c.1 j : ℕ) : ℂ) / N) ⬝ᵥ fun j => (q j : ℂ))) *
        cexpInProof N τ z c (n + p) := by
  set toKInProof : Fin g → ℂ := fun j => (p j : ℂ)
  set mvPolynomialGt : Fin g → ℂ := fun j => (q j : ℂ)
  set mulIdentityNatAbs_2 : Fin g → ℂ := fun j => (n j : ℂ)
  set α : Fin g → ℂ := fun j => ((c.1 j : ℕ) : ℂ) / N
  set w : Fin g → ℂ := fun j => z j + ((c.2 j : ℕ) : ℂ) / N
  have hu : (fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = mulIdentityNatAbs_2 + α := rfl
  have hvImpl : (fun j => ((n + p) j : ℂ) + ((c.1 j : ℕ) : ℂ) / N) = mulIdentityNatAbs_2 + α + toKInProof := by
    funext j
    simp only [Pi.add_apply, Int.cast_add, mulIdentityNatAbs_2, α, toKInProof]
    ring
  have hz : (fun j => (z + toAffinePoint_3 τ p q) j + ((c.2 j : ℕ) : ℂ) / N) =
      w + τ *ᵥ toKInProof + mvPolynomialGt := by
    funext j
    simp only [toAffinePoint_3, Pi.add_apply, w, toKInProof, mvPolynomialGt]
    ring
  have hk : (((n ⬝ᵥ q : ℤ)) : ℂ) = mulIdentityNatAbs_2 ⬝ᵥ mvPolynomialGt := by
    simp [dotProduct, mulIdentityNatAbs_2, mvPolynomialGt]
  simp only [cexpInProof]
  rw [hu, hvImpl, hz, show (fun j => z j + ((c.2 j : ℕ) : ℂ) / N) = w from rfl]
  conv_rhs => rw [← mul_one (exp _ * exp _), ← exp_int_mul_two_pi_mul_I (n ⬝ᵥ q)]
  rw [← exp_add, ← exp_add, hk]
  congr 1
  simp only [mulVec_add, dotProduct_add, add_dotProduct]
  rw [dotProductMulVecDotProductCommEq hτ toKInProof mulIdentityNatAbs_2, dotProductMulVecDotProductCommEq hτ toKInProof α]
  ring

end Arithmetic.AbelianHeights

public section

namespace Arithmetic.AbelianHeights

open Matrix Complex

theorem cexpIdentityTsumMulLeft : MatrixIsSymmCondition := by
  intro g N τ z p q c hτ
  simp only [cexpIdentity_2, cexpEqExp_13 hτ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight p).tsum_eq (cexpInProof N τ z c)

end Arithmetic.AbelianHeights

end
