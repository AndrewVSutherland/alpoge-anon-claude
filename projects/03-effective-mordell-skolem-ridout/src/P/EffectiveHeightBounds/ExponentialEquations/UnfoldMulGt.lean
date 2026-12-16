module
public import P.EffectiveHeightBounds.ExponentialEquations.DisjointConditionCondition

@[expose] public section

namespace Arithmetic.Roth.Subspace

variable {K : Type} [Field K] {N k : ℕ}

private lemma sumGt_77 (h : ExpConditionCondition_6) {ι : Type} (s : Finset ι)
    (f : ι → (Fin k → ℤ) → K) (hf : ∀ t ∈ s, ExpCondition_18 (f t)) :
    ExpCondition_18 fun n => ∑ t ∈ s, f t n := by
  have hs := Finset.sum_induction f (fun g => ExpCondition_18 g)
    (fun a b ha hb => (h K k).2.2.1 a b ha hb) ((h K k).1 0) hf
  convert hs using 1
  funext n
  simp [Finset.sum_apply]

private lemma mulGt_84 (h : ExpConditionCondition_6)
    {M M' : (Fin k → ℤ) → Matrix (Fin N) (Fin N) K}
    (hM : ∀ a b, ExpCondition_18 fun n => M n a b)
    (hM' : ∀ a b, ExpCondition_18 fun n => M' n a b) (a b : Fin N) :
    ExpCondition_18 fun n => (M n * M' n) a b := by
  simp only [Matrix.mul_apply]
  exact sumGt_77 h _ (fun t n => M n a t * M' n t b)
    fun t _ => (h K k).2.2.2 _ _ (hM a t) (hM' t b)

private lemma matrixGt_83 (h : ExpConditionCondition_6)
    (A : (Matrix (Fin N) (Fin N) K)ˣ) (hA : MatrixDiagonalCondition_3 (A : Matrix (Fin N) (Fin N) K))
    (i : Fin k) (a b : Fin N) :
    ExpCondition_18 fun n : Fin k → ℤ =>
      ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) a b := by
  obtain ⟨P, μ, hValMul_4⟩ := hA
  have hμ : ∀ t, μ t ≠ 0 := by
    intro t ht
    have hdetImpl := Matrix.isUnits_det_units A
    rw [hValMul_4, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_eq_zero (Finset.mem_univ t) ht] at hdetImpl
    simp at hdetImpl
  obtain ⟨u, hu⟩ : ∃ u : Fin N → Kˣ, ∀ t, (u t : K) = μ t :=
    ⟨fun t => Units.mk0 _ (hμ t), fun _ => rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin N → Kˣ) →* (Matrix (Fin N) (Fin N) K)ˣ,
      ∀ v, (φ v : Matrix (Fin N) (Fin N) K) = Matrix.diagonal fun t => (v t : K) :=
    ⟨(Units.map (Matrix.diagonalRingHom (Fin N) K : (Fin N → K) →* Matrix (Fin N) (Fin N) K)).comp
      MulEquiv.piUnits.symm.toMonoidHom, fun _ => rfl⟩
  have hA' : A = P * φ u * P⁻¹ := by
    ext : 1
    rw [Units.val_mul, Units.val_mul, hφ, hValMul_4]
    congr 2
    exact Matrix.diagonal_eq_diagonal_iff.mpr fun t => (hu t).symm
  have key : ∀ n : Fin k → ℤ, ((A ^ n i : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K)
      = (P : Matrix (Fin N) (Fin N) K) * Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K)) *
        ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) := by
    intro n
    rw [hA', conj_zpow, ← map_zpow, Units.val_mul, Units.val_mul, hφ]
    rfl
  simp only [key]
  have hdiag : ∀ a b, ExpCondition_18 fun n : Fin k → ℤ =>
      (Matrix.diagonal (fun t => ((u t ^ n i : Kˣ) : K))) a b := by
    intro a b
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      exact (h K k).2.1 i (u a)
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact (h K k).1 0
  exact mulGt_84 h
    (M := fun _ => (P : Matrix (Fin N) (Fin N) K) * _)
    (M' := fun _ => ((P⁻¹ : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K))
    (mulGt_84 h (M := fun _ => (P : Matrix (Fin N) (Fin N) K))
      (fun a b => (h K k).1 _) hdiag) (fun a b => (h K k).1 _) a b

private lemma matrixGtOfFn (h : ExpConditionCondition_6) :
    ∀ (j : ℕ) (F : Fin j → (Fin k → ℤ) → Matrix (Fin N) (Fin N) K),
      (∀ l a b, ExpCondition_18 fun n => F l n a b) →
        ∀ a b, ExpCondition_18 fun n => (List.ofFn fun l => F l n).prod a b
  | 0, F, _, a, b => by
    simpa using (h K k).1 ((1 : Matrix (Fin N) (Fin N) K) a b)
  | j + 1, F, hF, a, b => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact mulGt_84 h (hF 0)
      (matrixGtOfFn h j _ fun l => hF l.succ) a b

theorem unfoldMulGt : ArithmeticRothCondition_35 := by
  unfold ArithmeticRothCondition_35 MatrixMvPolynomialCondition_33
  intro h K _ N k B A hA G
  have hW : ∀ a b, ExpCondition_18 fun n => matrixInProof_348 B A n a b := by
    intro a b
    unfold matrixInProof_348
    exact mulGt_84 h (fun a b => (h K k).1 (B 0 a b))
      (matrixGtOfFn h k
        (fun l n => ((A l ^ n l : (Matrix (Fin N) (Fin N) K)ˣ) : Matrix (Fin N) (Fin N) K) *
          B l.succ)
        fun l => mulGt_84 h (matrixGt_83 h (A l) (hA l) l)
          fun a b => (h K k).1 (B l.succ a b)) a b
  induction G using MvPolynomial.induction_on with
  | C c => simpa using (h K k).1 c
  | add p q hp hq =>
    convert (h K k).2.2.1 _ _ hp hq using 1
    funext n
    simp
  | mul_X p x hp =>
    convert (h K k).2.2.2 _ _ hp (hW x.1 x.2) using 1
    funext n
    simp

end Arithmetic.Roth.Subspace
