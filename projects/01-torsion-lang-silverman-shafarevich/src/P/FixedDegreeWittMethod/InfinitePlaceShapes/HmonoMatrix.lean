import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
namespace ArithmeticFixedDegreeCondition_18

variable {F : Type} [Field F] {s r : ℕ}

theorem injectiveMatrix_20 (x : Fin s ⊕ Fin r → F)
    (V : Matrix (Fin s) (Fin s ⊕ Fin r) F) (hx : ∀ l, x l ≠ 0)
    (hV : ∀ i j, V i (.inl j) = if i = j then 1 else 0) :
    Function.Injective (matrixInProof_153 x V).mulVec := by
  intro a b h
  funext j
  have h' := congrFun h (.inl j)
  simp only [Matrix.mulVec, dotProduct, matrixInProof_153, hV, ite_div, one_div, zero_div, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h'
  exact mul_left_cancel₀ (inv_ne_zero (hx _)) h'

theorem matrixIdentity_518 (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
    (C : Matrix (Fin s) (Fin s) F) (a : Fin s) (l : Fin s ⊕ Fin r) :
    Matrix.vecMul (fun b => C b a) V l / x l = (matrixInProof_153 x V * C) l a := by
  simp only [Matrix.vecMul, dotProduct, Matrix.mul_apply, matrixInProof_153, Finset.sum_div]
  exact Finset.sum_congr rfl fun b _ => by ring

end ArithmeticFixedDegreeCondition_18

open ArithmeticFixedDegreeCondition_18 in
theorem hmonoMatrix : ArithmeticFixedDegreeCondition_18 := by
  intro hminImpl F _ _ k s r x V Φ S J _ hx hV hLF hns
  obtain ⟨C, L, hC, hmono, hbdImpl, hsum, matrixCondition_94⟩ := hminImpl F (Fin s ⊕ Fin r) s (matrixInProof_153 x V) Φ S
    (injectiveMatrix_20 x V hx hV) fun w => ⟨(hLF w).1, (hLF w).2.1, (hLF w).2.2.1⟩
  refine ⟨matrixInProof_153 x V * C, L, ⟨⟨C, hC, rfl⟩, hmono, hbdImpl, hsum, matrixCondition_94⟩, fun a => ?_⟩
  by_contra hle
  replace hle := not_lt.mp hle
  refine hns ⟨fun b => C b a, fun h0 => hC (Matrix.det_eq_zero_of_column_eq_zero a
    fun b => congrFun h0 b), fun w => (hLF w).2.2.2 _ fun l => ?_, fun w l => ?_⟩
  · have hfunImpl : (fun l => Matrix.vecMul (fun b => C b a) V l / x l) =
        fun l => (matrixInProof_153 x V * C) l a := funext (matrixIdentity_518 x V C a)
    rw [hfunImpl]
    exact (hbdImpl l a).1 w
  · rw [matrixIdentity_518]
    exact ((hbdImpl l a).2 w).trans (Real.exp_le_exp.mpr hle)

end Arithmetic.FixedDegree
