import P.ArithmeticMiyaokaYau.SearchProcedure.ValuationCondition
noncomputable section
namespace Arithmetic.EffectiveFormImpl
namespace MemFlatMapFlatMapTheory
open MvPolynomial V.SchemeSetting SearchHeights

theorem aIdentity_13 {R : Type} (a : R) (x : ℕ → R) : logGtRec a x 0 = a := rfl

theorem addIdentity_105 {R : Type} (a : R) (x : ℕ → R) (n : ℕ) : logGtRec a x (n + 1) = x n := rfl

theorem rangeIdentity_247 {β : Type} (n i : ℕ) (f : ℕ → β) (d : β) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem rangeIdentity_206 (n i : ℕ) (f : ℕ → SearchProcedure) (hi : ¬i < n) : ((List.range n).map f).getD i [] = [] := by
  simp [List.getD_eq_getElem?_getD, hi]

end MemFlatMapFlatMapTheory
open MvPolynomial V.SchemeSetting SearchHeights MemFlatMapFlatMapTheory

theorem outHgood : GroundAvoidsCentersCondition_2 := by
  intro hGGIndepHspanHsize tendstoGtCoeff out E x hs
  classical
  obtain ⟨n, D, submoduleBinaryPolynomial, R, hD, hgood⟩ := algebIdentity tendstoGtCoeff E x hs
  let h := hGGIndepHspanHsize.code
  let optionEquivLeftEqAeval_2 : ℕ → MvPolynomial ℕ ℤ := fun j => X (2 * j)
  let e1 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 1 - 1
  let e2 : MvPolynomial ℕ ℤ := rename (2 * ·) D * X 3 ^ (n + 1) +
    ∑ k ∈ Finset.range (n + 1), rename (2 * ·) (submoduleBinaryPolynomial k) * X 3 ^ k
  let V : ℕ → MvPolynomial ℕ ℤ := valuationBound optionEquivLeftEqAeval_2 fun i => if i < logHeightBound E then aeval (logGtRec (X 3) optionEquivLeftEqAeval_2) (R i) * X 1 else 0
  let e3Impl : MvPolynomial ℕ ℤ := ∑ l ∈ Finset.range E.length, (E.getD l []).val V * X (2 * (l + 3) + 1) - 1
  let EB : List SearchProcedure := [searchProcedure_4 h e1, searchProcedure_4 h e2, searchProcedure_4 h e3Impl]
  let searchProcedure_15 : (ℕ → ℂ) → (ℕ → ℂ) → SearchProcedure → ℂ := fun x' y c =>
    c.val (valuationBound x' fun i => if i < logHeightBound E then aeval (logGtRec (y 1) x') (R i) * y 0 else 0)
  have key : ∀ x' y : ℕ → ℂ, (∀ c ∈ EB, c.val (normLeBoundedContinuousFunction x' y) = 0) ↔
      (aeval x' D * y 0 - 1 = 0 ∧
        aeval x' D * y 1 ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (submoduleBinaryPolynomial k) * y 1 ^ k = 0 ∧
        ∑ l ∈ Finset.range E.length, searchProcedure_15 x' y (E.getD l []) * y (l + 3) - 1 = 0) := by
    intro x' y
    have hdb : ∀ P : MvPolynomial ℕ ℤ, aeval (normLeBoundedContinuousFunction x' y) (rename (2 * ·) P) = aeval x' P := fun P => by
      have e : (normLeBoundedContinuousFunction x' y ∘ fun j => 2 * j) = x' := funext fun j => mulIdentity_58 x' y j
      rw [aeval_rename, e]
    have h1 : normLeBoundedContinuousFunction x' y 1 = y 0 := addIdentity_38 x' y 0
    have h3 : normLeBoundedContinuousFunction x' y 3 = y 1 := addIdentity_38 x' y 1
    have hcons : (fun i => aeval (normLeBoundedContinuousFunction x' y) (logGtRec (X 3) optionEquivLeftEqAeval_2 i)) = logGtRec (y 1) x' := by
      funext s
      cases s with
      | zero => simp only [aIdentity_13, aeval_X, h3]
      | succ s => simp only [addIdentity_105, optionEquivLeftEqAeval_2, aeval_X, mulIdentity_58]
    have hh : ∀ p : MvPolynomial ℕ ℤ, aeval (normLeBoundedContinuousFunction x' y) (aeval (logGtRec (X 3) optionEquivLeftEqAeval_2) p) = aeval (logGtRec (y 1) x') p := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp =>
        simp only [map_mul, hp, aeval_X]
        exact congrArg _ (congrFun hcons i)
    have hV : ∀ t, aeval (normLeBoundedContinuousFunction x' y) (V t) =
        valuationBound x' (fun i => if i < logHeightBound E then aeval (logGtRec (y 1) x') (R i) * y 0 else 0) t := by
      intro t
      simp only [V, valuationBound]
      split_ifs with ht hi
      · simp only [optionEquivLeftEqAeval_2, aeval_X, mulIdentity_58]
      · rw [map_mul, aeval_X, h1]
        rw [hh]
      · simp
    have hc : ∀ c : SearchProcedure, aeval (normLeBoundedContinuousFunction x' y) (c.val V) = searchProcedure_15 x' y c := fun c => by
      rw [← unfoldSearchProcedureGt (aeval (R := ℤ) (normLeBoundedContinuousFunction x' y))]
      exact congrArg (fun v => c.val v) (funext hV)
    simp only [EB, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, searchProcedureEqAeval]
    simp only [e1, e2, e3Impl, map_sub, map_add, map_mul, map_pow, map_sum, map_one, aeval_X, hdb, h1, h3,
      addIdentity_38, hc]
  obtain ⟨A, d2, hA, hd2Impl, hCutEqMin⟩ := out EB x (by
    rintro ⟨y, hy⟩
    obtain ⟨k1Impl, k2Impl, k3⟩ := (key x y).mp hy
    have hy0 : y 0 = (aeval x D)⁻¹ := by
      exact eq_inv_of_mul_eq_one_right (sub_eq_zero.mp k1Impl)
    have hE := hgood (y 1) k2Impl
    have hz : ∀ l ∈ Finset.range E.length, searchProcedure_15 x y (E.getD l []) * y (l + 3) = 0 := by
      intro l hl
      have hmem : E.getD l [] ∈ E := by
        rw [List.getD_eq_getElem _ _ (Finset.mem_range.mp hl)]
        exact List.getElem_mem _
      have := hE _ hmem
      rw [show searchProcedure_15 x y (E.getD l []) = 0 from ?_, zero_mul]
      rw [← this, spanIdentity_36]
      simp only [searchProcedure_15, hy0, div_eq_mul_inv]
    rw [Finset.sum_eq_zero hz, zero_sub] at k3
    exact one_ne_zero (neg_eq_zero.mp k3))
  let fderivGt_4 : MvPolynomial ℕ ℤ := d2.val X
  have hAevalIdentity_222 : ∀ v : ℕ → ℂ, d2.val v = aeval v fderivGt_4 := fun v => aevalMvPolynomial v d2
  refine ⟨A, (List.range (n + 1)).map (fun k => searchProcedure_4 h (submoduleBinaryPolynomial k * fderivGt_4)),
    (List.range (logHeightBound E)).map (fun i => searchProcedure_4 h (R i * rename Nat.succ fderivGt_4)), searchProcedure_4 h (D * fderivGt_4), n, hA, ?_, ?_⟩
  · rw [searchProcedureEqAeval, map_mul, ← hAevalIdentity_222]
    exact mul_ne_zero hD hd2Impl
  intro x' hA' hd' θ hθ c hc
  rw [searchProcedureEqAeval, map_mul] at hd'
  have hD' : aeval x' D ≠ 0 := left_ne_zero_of_mul hd'
  have hAevalNeRightNeZeroOfMul : aeval x' fderivGt_4 ≠ 0 := right_ne_zero_of_mul hd'
  have aevalEqEvalEval : aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (submoduleBinaryPolynomial k) * θ ^ k = 0 := by
    rw [searchProcedureEqAeval, map_mul, rangeIdentity_73] at hθ
    have e : ∑ i ∈ Finset.range (n + 1),
        (((List.range (n + 1)).map fun k => searchProcedure_4 h (submoduleBinaryPolynomial k * fderivGt_4)).getD i []).val x' * θ ^ i =
          aeval x' fderivGt_4 * ∑ k ∈ Finset.range (n + 1), aeval x' (submoduleBinaryPolynomial k) * θ ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [rangeIdentity_247 _ _ _ _ (Finset.mem_range.mp hi), searchProcedureEqAeval, map_mul]
      ring
    rw [e] at hθ
    have : aeval x' fderivGt_4 * (aeval x' D * θ ^ (n + 1) + ∑ k ∈ Finset.range (n + 1), aeval x' (submoduleBinaryPolynomial k) * θ ^ k) = 0 := by
      rw [← hθ]; ring
    exact (mul_eq_zero.mp this).resolve_left hAevalNeRightNeZeroOfMul
  have hfunImpl : (fun i => (((List.range (logHeightBound E)).map fun i => searchProcedure_4 h (R i * rename Nat.succ fderivGt_4)).getD i []).val
      (logGtRec θ x') / (searchProcedure_4 h (D * fderivGt_4)).val x') =
        fun i => if i < logHeightBound E then aeval (logGtRec θ x') (R i) * (aeval x' D)⁻¹ else 0 := by
    funext i
    by_cases hi : i < logHeightBound E
    · simp only [hi, ↓reduceIte]
      rw [rangeIdentity_247 _ _ _ _ hi, searchProcedureEqAeval, searchProcedureEqAeval, map_mul, map_mul, aeval_rename]
      have e : (logGtRec θ x' ∘ Nat.succ) = x' := rfl
      rw [e]
      field_simp
    · simp only [hi, ↓reduceIte]
      rw [rangeIdentity_206 _ _ _ hi]
      simp [SearchProcedure.val]
  rw [hfunImpl]
  by_contra hNeInProof
  obtain ⟨l, hl, hlc⟩ := List.mem_iff_getElem.mp hc
  let comapIffValuation : ℂ := c.val (normLeBoundedContinuousFunction x' fun i => if i < logHeightBound E then aeval (logGtRec θ x') (R i) * (aeval x' D)⁻¹ else 0)
  let y : ℕ → ℂ := fun t => if t = 0 then (aeval x' D)⁻¹ else if t = 1 then θ else if t = l + 3 then comapIffValuation⁻¹ else 0
  have hy0 : y 0 = (aeval x' D)⁻¹ := by simp [y]
  have hy1 : y 1 = θ := by simp [y]
  have hvalImpl : ∀ l', searchProcedure_15 x' y (E.getD l' []) = (E.getD l' []).val
      (normLeBoundedContinuousFunction x' fun i => if i < logHeightBound E then aeval (logGtRec θ x') (R i) * (aeval x' D)⁻¹ else 0) := by
    intro l'
    simp only [searchProcedure_15, hy0, hy1, spanIdentity_36]
  refine hCutEqMin x' hA' ?_ ⟨y, (key x' y).mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← hAevalIdentity_222] at hAevalNeRightNeZeroOfMul
    exact hAevalNeRightNeZeroOfMul
  · rw [hy0, mul_inv_cancel₀ hD', sub_self]
  · rw [hy1]; exact aevalEqEvalEval
  · rw [Finset.sum_eq_single l]
    · rw [hvalImpl, List.getD_eq_getElem _ _ hl, hlc]
      have hy3Impl : y (l + 3) = comapIffValuation⁻¹ := by simp [y]
      rw [hy3Impl, mul_inv_cancel₀ hNeInProof, sub_self]
    · intro l' _ hl'
      have hy3Impl : y (l' + 3) = 0 := by simp [y, hl']
      rw [hy3Impl, mul_zero]
    · intro hl'
      exact absurd (Finset.mem_range.mpr hl) hl'

end Arithmetic.EffectiveFormImpl
