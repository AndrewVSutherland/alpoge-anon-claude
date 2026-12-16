import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData2

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting Arithmetic.BombieriLang

namespace Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory

scoped instance (priority := high) priorityRatFunc : Algebra ℚ (RatFunc ℚ) :=
  RatFunc.instAlgebraOfPolynomial ℚ ℚ

def ratFunc_46 : RatFunc ℚ := RatFunc.X ^ 6 - 1

theorem ratFuncNeZero : ratFunc_46 ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := ℚ)
  refine ⟨Polynomial.X ^ 6 - Polynomial.C 1, Polynomial.X_pow_sub_C_ne_zero (by norm_num) 1, ?_⟩
  simpa [ratFunc_46] using h

def aevalNeIdeal : Model ℚ (RatFunc ℚ) where
  M := 1
  x := ![1, RatFunc.X]
  x_zero := rfl
  x_ne b := by fin_cases b <;> simp [RatFunc.X_ne_zero]
  adjoin_x := by
    exact top_unique ((RatFunc.adjoin_X (K := ℚ)).symm.le.trans
      (IntermediateField.adjoin.mono ℚ _ _ (Set.singleton_subset_iff.2 (Set.mem_range.2 ⟨1, rfl⟩))))

def mvPolynomialInProof_302 : MvPolynomial (Fin 2) ℚ := X 1 ^ 6 - X 0 ^ 6

theorem aevalEqRatFunc : aeval aevalNeIdeal.x mvPolynomialInProof_302 = ratFunc_46 := by
  show aeval (![1, RatFunc.X] : Fin 2 → RatFunc ℚ) (X 1 ^ 6 - X 0 ^ 6) = RatFunc.X ^ 6 - 1
  simp

def countSize_2 : ModelCountSizeEqnData aevalNeIdeal where
  count := 1
  size := 1
  eqn _ _ := mvPolynomialInProof_302
  deg _ := 6
  level := 2
  weight _ := 1
  valuePos_15 := two_pos
  homogeneous _ _ := (isHomogeneous_X_pow 1 6).sub (isHomogeneous_X_pow 0 6)
  proper _ := ⟨0, by rw [aevalEqRatFunc]; exact ratFuncNeZero⟩

def algebraMapIdentity : Fin 1 → RatFunc ℚ := fun _ => RatFunc.X

def coeff (i : Fin 2) : RatFunc ℚ := RatFunc.X ^ (i : ℕ) / ratFunc_46

end Arithmetic.SubmoduleSubmoduleCondition_3.TranscendentalXRatFuncTheory
