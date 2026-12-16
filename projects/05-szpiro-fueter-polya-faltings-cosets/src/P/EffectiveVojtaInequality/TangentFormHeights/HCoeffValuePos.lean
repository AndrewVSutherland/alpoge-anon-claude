import P.EffectiveVojtaInequality.TangentFormHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition

open NumberField Height MvPolynomial Module

namespace ArithmeticCondition_393

theorem gEqZero_19 {F : Type} [Field F] {G : MvPolynomial (Fin 3) F} {z : Fin 3 → F}
    (hG : G.IsHomogeneous 0) (hz : eval z G = 0) : G = 0 := by
  by_contra h
  have h0 : G = C (G.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hG.totalDegree h)
  rw [h0, eval_C] at hz
  exact h (h0.trans (by rw [hz, map_zero]))

theorem valuePos_52 {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {z : Fin 3 → F} (hG : G.IsHomogeneous N) (hsmImpl : AlgebraicClosureAevalCondition Λ G) (hz : eval z G = 0) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with rfl | h
  · have h0 := gEqZero_19 hG hz
    obtain ⟨c, hc, -⟩ := hsmImpl (fun _ => 1) (by intro h; simpa using congrFun h 0) (by simp [h0])
    simp [h0] at hc
  · exact h

theorem consInProof_24 {F : Type} (z : Fin 3 → F) (y : Fin 1 → Fin 3 → F) :
    (Fin.cons z y : Fin 2 → Fin 3 → F) = ![z, y 0] := by
  ext i : 1
  fin_cases i <;> rfl

theorem unfoldFactorialLe_2 {q m m' : ℕ} (h : m ≤ m') : factorialMvPolynomial_4 q m ≤ factorialMvPolynomial_4 q m' := by
  unfold factorialMvPolynomial_4 factorialInProof_4
  gcongr

theorem cardLeMatrix_10 {F : Type} [Field F] [NumberField F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hN : 0 < N)
    (hcoefImpl : coeffHeightImpl (matrixZMod_5 Λ G) ≤ coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F * Real.log N) :
    (factorialMvPolynomial_4 3 (N - 1 + Λ.card) : ℝ) * (coeffHeightImpl (matrixZMod_5 Λ G) + finrank ℚ F) ≤
      ((factorialMvPolynomial_4 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F) := by
  have hh : 0 ≤ coeffHeightImpl (fun _ : Unit => G) := logHeight_nonneg _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have differentiableOnEqExp : Real.log N ≤ N := by linarith [Real.log_le_sub_one_of_pos hN']
  have hcard : N - 1 + Λ.card ≤ N + 2 := by
    have := Λ.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  have hm : (factorialMvPolynomial_4 3 (N - 1 + Λ.card) : ℝ) ≤ factorialMvPolynomial_4 3 (N + 2) := by exact_mod_cast unfoldFactorialLe_2 hcard
  have h1 : coeffHeightImpl (matrixZMod_5 Λ G) + finrank ℚ F ≤
      (N + 1) * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F) := by
    have : (finrank ℚ F : ℝ) * Real.log N ≤ finrank ℚ F * N := mul_le_mul_of_nonneg_left differentiableOnEqExp hd
    nlinarith [mul_nonneg hN'.le hh]
  calc (factorialMvPolynomial_4 3 (N - 1 + Λ.card) : ℝ) * (coeffHeightImpl (matrixZMod_5 Λ G) + finrank ℚ F)
      ≤ factorialMvPolynomial_4 3 (N - 1 + Λ.card) * ((N + 1) * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
    _ ≤ factorialMvPolynomial_4 3 (N + 2) * ((N + 1) * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
    _ = ((factorialMvPolynomial_4 3 (N + 2) * (N + 1) : ℕ) : ℝ) * (coeffHeightImpl (fun _ : Unit => G) + finrank ℚ F) := by
        push_cast
        ring

end ArithmeticCondition_393

open ArithmeticCondition_393 in
theorem hCoeffValuePos : ArithmeticCondition_393 := by
  intro hzInProof_2 germInProof_18 interInProof_6 hCoeffInProof_27 hRootInProof_7 hCoeff N F _ _ Λ G z q y hG hsmImpl hΛ hz hq htan hli
  have hN : 0 < N := valuePos_52 hG hsmImpl hz
  obtain rfl : q = 1 := le_antisymm (germInProof_18 N F Λ G z q y hG hsmImpl hz htan hli) hq
  refine ⟨rfl, ?_⟩
  have hy : y = fun _ => y 0 := funext fun j => congrArg y (Subsingleton.elim j 0)
  have pairInProof_27 : LinearIndependent F ![z, y 0] := by rwa [consInProof_24] at hli
  obtain ⟨c, hc, hzy⟩ := interInProof_6 N F Λ G z (y 0) hG hsmImpl hz (htan 0) pairInProof_27
  have hvalImpl := hRootInProof_7 F Λ G z (y 0) c hc hΛ hzy
  rw [← hy] at hvalImpl
  obtain ⟨hhom, transcendentalAlgebraMap_9⟩ := hCoeffInProof_27 N F Λ G hN hG hsmImpl
  have hmapImpl := hzInProof_2 3 (N - 1 + Λ.card) (Fin 3 × Fin 3) F (matrixZMod_5 Λ G) hhom transcendentalAlgebraMap_9 z
  have hcast : ((N - 1 + Λ.card : ℕ) : ℝ) = (N : ℝ) - 1 + Λ.card := by
    rw [Nat.cast_add, Nat.cast_sub hN, Nat.cast_one]
  rw [hcast] at hmapImpl
  linarith [cardLeMatrix_10 hN (hCoeff N F Λ G hN hG)]

end Arithmetic.TangentFormHeights.IsAlgClosedCharZeroCondition
