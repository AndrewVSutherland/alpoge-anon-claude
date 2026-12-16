module
public import P.EllipticGaloisImages.KroneckerCongruences.PeriodPair

@[expose] public section
namespace Corollaries

open UpperHalfPlane

private theorem injectiveGtModLt {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (hlpImpl : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 hlpImpl
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem zModEqPeriodPair_2 (hW : PrimeZModCondition_2) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (hlpImpl : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      periodPair_2 k p (((matrixInProof_134 l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (ofComplexInProof l (some b) τ) =
        periodPair_2 k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (injectiveGtModLt hp hl hlpImpl)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have hFEqMvPolynomial : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have hdivImpl : p * (j : ℕ) = l * m + b := by rw [← hFEqMvPolynomial]; exact (Nat.div_add_mod _ _).symm
  have hkeyImpl : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) hdivImpl
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have hAlgebraMapNeZero : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have himImpl : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos hAlgebraMapNeZero
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [matrixInProof_134, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at hkeyImpl
      linear_combination (-a 1) * hkeyImpl
    · simp [matrixInProof_134, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have hOneBound_46 : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos hAlgebraMapNeZero
    have hMulEqAdd_17 : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast hdivImpl
    have hContDiffAtIdentity : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, ofComplexInProof]
    simp only [ofComplex_apply_of_im_pos himImpl, ofComplex_apply_of_im_pos hOneBound_46, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -hMulEqAdd_17

end Corollaries
