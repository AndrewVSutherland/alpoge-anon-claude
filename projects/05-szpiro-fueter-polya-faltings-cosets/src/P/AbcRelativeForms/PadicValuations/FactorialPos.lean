module
public import P.AbcRelativeForms.PadicValuations.ArithmeticSubmoduleMatrixCondition

@[expose] public section

namespace Arithmetic.WittVectorMethod.NumberFieldSide

section
variable {L : Type} [Field L]

theorem maxIdentity_179 (t : ℝ) : max (-t) 0 - max t 0 = -t := by
  rcases le_total t 0 with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

theorem maxLeLog_5 (differentiableOnIdentity : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : 1 / 2 ≤ differentiableOnIdentity (1 - y)) :
    maxInProof_10 (fun z => -Real.log (differentiableOnIdentity z)) y + Real.log (differentiableOnIdentity y) ≤ Real.log 2 := by
  have hb : 0 < differentiableOnIdentity (1 - y) := differentiableOnIdentity.pos (sub_ne_zero.mpr (Ne.symm h1))
  have differentiableOnEqExp : -Real.log 2 ≤ Real.log (differentiableOnIdentity (1 - y)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (by norm_num) (by rw [inv_eq_one_div]; exact h)
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm := maxIdentity_179 (Real.log (differentiableOnIdentity y))
  show max (-Real.log (differentiableOnIdentity y)) 0 + max (-Real.log (differentiableOnIdentity (1 - y))) 0 - max (- -Real.log (differentiableOnIdentity y)) 0 +
    Real.log (differentiableOnIdentity y) ≤ Real.log 2
  rw [neg_neg]
  have : max (-Real.log (differentiableOnIdentity (1 - y))) 0 ≤ Real.log 2 := max_le (by linarith) h2.le
  linarith

theorem maxLeLog_7 (differentiableOnIdentity : AbsoluteValue L ℝ) {y : L} (h1 : y ≠ 1)
    (h : differentiableOnIdentity (1 - y) < 1 / 2) :
    maxInProof_10 (fun z => -Real.log (differentiableOnIdentity z)) y + Real.log (differentiableOnIdentity (1 - y)) ≤ Real.log 2 := by
  have hb : 0 < differentiableOnIdentity (1 - y) := differentiableOnIdentity.pos (sub_ne_zero.mpr (Ne.symm h1))
  have htriImpl : (1 : ℝ) ≤ differentiableOnIdentity y + differentiableOnIdentity (1 - y) := by
    have e : y + (1 - y) = 1 := by ring
    have := differentiableOnIdentity.add_le y (1 - y)
    rwa [e, differentiableOnIdentity.map_one] at this
  have hlb : Real.log (differentiableOnIdentity (1 - y)) < 0 := Real.log_neg hb (by linarith)
  have hla : -Real.log 2 < Real.log (differentiableOnIdentity y) := by
    rw [← Real.log_inv]
    exact Real.log_lt_log (by norm_num) (by rw [inv_eq_one_div]; linarith)
  have hm := maxIdentity_179 (Real.log (differentiableOnIdentity y))
  show max (-Real.log (differentiableOnIdentity y)) 0 + max (-Real.log (differentiableOnIdentity (1 - y))) 0 - max (- -Real.log (differentiableOnIdentity y)) 0 +
    Real.log (differentiableOnIdentity (1 - y)) ≤ Real.log 2
  rw [neg_neg, max_eq_left (by linarith : (0 : ℝ) ≤ -Real.log (differentiableOnIdentity (1 - y)))]
  linarith

theorem maxDistinct_6 (differentiableOnIdentity : AbsoluteValue L ℝ) {N : L} (hN : N ≠ 0) {y : L} (hy : y ≠ 0)
    (h1 : y ≠ 1) :
    ∃ u : Fin 3, arithmeticSubmoduleMatrix_2 u y ≠ 0 ∧ arithmeticSubmoduleMatrix_5 u y ≠ 0 ∧
      maxInProof_10 (fun z => -Real.log (differentiableOnIdentity z)) y - (Real.log 2 - Real.log (differentiableOnIdentity N)) ≤
        Real.log (differentiableOnIdentity (N * arithmeticSubmoduleMatrix_5 u y / arithmeticSubmoduleMatrix_2 u y)) := by
  have ha : 0 < differentiableOnIdentity y := differentiableOnIdentity.pos hy
  have hb' : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hn : 0 < differentiableOnIdentity N := differentiableOnIdentity.pos hN
  have c0 : arithmeticSubmoduleMatrix_2 (0 : Fin 3) y = y := rfl
  have d0 : arithmeticSubmoduleMatrix_5 (0 : Fin 3) y = 1 := rfl
  have c1 : arithmeticSubmoduleMatrix_2 (1 : Fin 3) y = 1 - y := rfl
  have d1 : arithmeticSubmoduleMatrix_5 (1 : Fin 3) y = -1 := rfl
  by_cases h : 1 / 2 ≤ differentiableOnIdentity (1 - y)
  · refine ⟨0, by rw [c0]; exact hy, by rw [d0]; exact one_ne_zero, ?_⟩
    rw [c0, d0, mul_one, map_div₀, Real.log_div hn.ne' ha.ne']
    have := maxLeLog_5 differentiableOnIdentity h1 h
    linarith
  · push_neg at h
    refine ⟨1, by rw [c1]; exact hb', by rw [d1]; exact neg_ne_zero.mpr one_ne_zero, ?_⟩
    have e : N * -1 / (1 - y) = -(N / (1 - y)) := by ring
    rw [c1, d1, e, AbsoluteValue.map_neg, map_div₀, Real.log_div hn.ne' (differentiableOnIdentity.pos hb').ne']
    have := maxLeLog_7 differentiableOnIdentity h1 h
    linarith

def factorialPos_5 {d : ℕ} (u : Fin 3) (i : Fin d) : PermEquivPermData d :=
  ⟨1, u, i, ⟨0, Nat.factorial_pos d⟩, false⟩

theorem factorialPosEqFactorial {d : ℕ} (ζ : L) (x : Fin d → L) (u : Fin 3) (i : Fin d) :
    (factorialPos_5 u i).algebraMapIdentity ζ x = (d.factorial : L) * arithmeticSubmoduleMatrix_2 u (x i) := by
  simp [factorialPos_5, PermEquivPermData.algebraMapIdentity]

theorem factorialPosEqFactorial_2 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) :
    (factorialPos_5 u i).evalLeUniv ζ x g = ((d.factorial : L) * arithmeticSubmoduleMatrix_5 u (x i)) • g i := by
  ext k
  simp [factorialPos_5, PermEquivPermData.evalLeUniv, Finset.sum_apply, mul_assoc]

theorem factorialIdentity_21 {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L) (u : Fin 3)
    (i : Fin d) (hN : (d.factorial : L) ≠ 0) (hu : arithmeticSubmoduleMatrix_2 u (x i) ≠ 0) :
    ((d.factorial : L) / (factorialPos_5 u i).algebraMapIdentity ζ x) • (factorialPos_5 u i).evalLeUniv ζ x g =
      ((d.factorial : L) * arithmeticSubmoduleMatrix_5 u (x i) / arithmeticSubmoduleMatrix_2 u (x i)) • g i := by
  rw [factorialPosEqFactorial, factorialPosEqFactorial_2, smul_smul]
  congr 1
  field_simp

end

theorem factorialCastNeZero : NumberFieldAbsoluteValueCondition_4 := by
  intro L _ _ d s ζ x g A differentiableOnIdentity hx hdetImpl
  have hN : ((d.factorial : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)
  choose u hu0 hu1 hu using fun a : Fin s => maxDistinct_6 differentiableOnIdentity hN (hx (A a)).1 (hx (A a)).2
  set c : Fin s → L := fun a => (d.factorial : L) * arithmeticSubmoduleMatrix_5 (u a) (x (A a)) / arithmeticSubmoduleMatrix_2 (u a) (x (A a))
    with hc
  have hc0 : ∀ a, c a ≠ 0 := fun a => div_ne_zero (mul_ne_zero hN (hu1 a)) (hu0 a)
  have hjacImpl : matrixDependent ζ x g (fun a => factorialPos_5 (u a) (A a)) =
      (∏ a, c a) * (Matrix.of fun a => g (A a)).det := by
    unfold matrixDependent
    have hM : (Matrix.of fun a => ((d.factorial : L) / (factorialPos_5 (u a) (A a)).algebraMapIdentity ζ x) •
        (factorialPos_5 (u a) (A a)).evalLeUniv ζ x g) = Matrix.diagonal c * Matrix.of fun a => g (A a) := by
      ext a k
      rw [Matrix.of_apply, factorialIdentity_21 ζ x g (u a) (A a) hN (hu0 a), Matrix.diagonal_mul]
      simp [hc]
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
  have hprodImpl : (∏ a, c a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hc0 a
  refine ⟨fun a => factorialPos_5 (u a) (A a), fun a => ⟨rfl, fun h => by simp [factorialPos_5] at h⟩, ?_, ?_⟩
  · rw [hjacImpl]; exact mul_ne_zero hprodImpl hdetImpl
  · rw [hjacImpl, map_mul, map_prod, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun a _ => (differentiableOnIdentity.pos (hc0 a)).ne') (differentiableOnIdentity.pos hdetImpl).ne',
      Real.log_prod fun a _ => (differentiableOnIdentity.pos (hc0 a)).ne']
    have hs : ∑ a, (maxInProof_10 (fun y => -Real.log (differentiableOnIdentity y)) (x (A a)) -
        (Real.log 2 - Real.log (differentiableOnIdentity ((d.factorial : ℕ) : L)))) ≤ ∑ a, Real.log (differentiableOnIdentity (c a)) :=
      Finset.sum_le_sum fun a _ => hu a
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    linarith

end Arithmetic.WittVectorMethod.NumberFieldSide
