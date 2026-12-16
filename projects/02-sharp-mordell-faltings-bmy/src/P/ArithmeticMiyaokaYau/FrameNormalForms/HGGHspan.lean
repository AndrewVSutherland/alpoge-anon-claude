import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

namespace Arithmetic.Parshin.SpecialisationHeights.ISupOfIsEmptyUpdateColNeTheory

open Matrix

variable {k J : Type} {r : ℕ}

theorem infinitePlaceLeLogHeight [Field k] {ι : Type} {v : AbsoluteValue k ℝ} (hvImpl : IsNonarchimedean v) (s : Finset ι)
    (f : ι → k) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, v (f i) ≤ M) : v (∑ i ∈ s, f i) ≤ M :=
  Finset.sum_induction f (fun x => v x ≤ M) (fun a b ha hb => (hvImpl a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem submatrixDet_3 [Field k] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k) :
    submatrixDet v A 1 = ⨆ σ : Fin r → J, v (A.submatrix id σ).det := by
  simp [submatrixDet]

theorem submatrixBound_5 [Field k] [Finite J] (v : AbsoluteValue k ℝ) (A : Matrix (Fin r) J k)
    (σ : Fin r → J) :
    v (A.submatrix id σ).det ≤ submatrixDet v A 1 := by
  rw [submatrixDet_3]
  exact le_ciSup (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    (Set.finite_range _).bddAbove σ

theorem submatrixIdentity_17 [Field k] (A : Matrix (Fin r) J k) (σ : Fin r → J) (i : Fin r) (j : J) :
    (A.submatrix id σ).updateCol i (fun l => A l j) = A.submatrix id (Function.update σ i j) := by
  ext l m
  by_cases h : m = i
  · subst h
    simp
  · simp [Matrix.updateCol_ne h, Function.update_of_ne h]

theorem submatrixIdentity_15 [Field k] [Fintype J] (A : Matrix (Fin r) J k) (c : J → k) :
    A *ᵥ c = ∑ j, c j • fun l => A l j := by
  ext l
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem submatrixIdentity_45 [Field k] [Fintype J] (A : Matrix (Fin r) J k) (σ : Fin r → J)
    (i : Fin r) (c : J → k) :
    ((A.submatrix id σ).updateCol i (A *ᵥ c)).det =
      ∑ j, c j * (A.submatrix id (Function.update σ i j)).det := by
  rw [← Matrix.cramer_apply, submatrixIdentity_15, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply,
    submatrixIdentity_17]

theorem sumEqSubmatrix [Field k] [Fintype J] [DecidableEq J] (A : Matrix (Fin r) J k)
    (σ : Fin r → J) (x : Fin r → k) :
    A *ᵥ (fun j => ∑ m, if σ m = j then x m else 0) = A.submatrix id σ *ᵥ x := by
  ext l
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

end Arithmetic.Parshin.SpecialisationHeights.ISupOfIsEmptyUpdateColNeTheory

namespace Arithmetic.Parshin.SpecialisationHeights

open Matrix ISupOfIsEmptyUpdateColNeTheory

theorem hGGHspan : FactorialConditionMonicCondition := by
  intro _ k J _ _ r v A ω hvImpl _ hpos y
  classical
  constructor
  · rintro ⟨c, hc, rfl⟩ σ i
    rw [submatrixIdentity_45]
    refine infinitePlaceLeLogHeight hvImpl _ _ hpos.le fun j _ => ?_
    rw [map_mul]
    calc v (c j) * v (A.submatrix id (Function.update σ i j)).det
        ≤ 1 * submatrixDet v A 1 := mul_le_mul (hc j) (submatrixBound_5 v A _) (v.nonneg _) zero_le_one
      _ = submatrixDet v A 1 := one_mul _
  · intro H
    have hNeInProof : Nonempty (Fin r → J) := by
      by_contra h
      rw [not_nonempty_iff] at h
      rw [submatrixDet_3, Real.iSup_of_isEmpty] at hpos
      exact lt_irrefl _ hpos
    obtain ⟨σ, hσ⟩ := exists_eq_ciSup_of_finite (f := fun σ : Fin r → J => v (A.submatrix id σ).det)
    rw [← submatrixDet_3] at hσ
    set B := A.submatrix id σ with hB
    have hdetImpl : B.det ≠ 0 := v.pos_iff.mp (hσ ▸ hpos)
    set x : Fin r → k := (B.det)⁻¹ • B.cramer y with hx
    have hLamIdentity_2 : ∀ m, v (x m) ≤ 1 := fun m => by
      rw [hx, Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀, Matrix.cramer_apply, hσ,
        inv_mul_le_iff₀ hpos, mul_one]
      exact H σ m
    refine ⟨fun j => ∑ m, if σ m = j then x m else 0, fun j => ?_, ?_⟩
    · refine infinitePlaceLeLogHeight hvImpl _ _ zero_le_one fun m _ => ?_
      split_ifs
      · exact hLamIdentity_2 m
      · simp
    · rw [sumEqSubmatrix, ← hB, hx, Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul,
        inv_mul_cancel₀ hdetImpl, one_smul]

end Arithmetic.Parshin.SpecialisationHeights
