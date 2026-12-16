import P.MilnorWoodMethod.FiberDiscriminants.ExpBound

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {b : Fin k → A}

theorem cIdentity_27 (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) {c c' : CardZModCondition k → ℂ} (h : existsMvPolynomialAeval_2 c φ f = 0)
    (h' : existsMvPolynomialAeval_2 c' φ f = 0) : c = c' := by
  have e := congrArg Subtype.val (h.trans h'.symm)
  rw [sumIdentity_162, sumIdentity_162, add_right_inj, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e
  simp only [← sub_smul] at e
  exact funext fun p => sub_eq_zero.1 (valueEqZero_308 injectiveExpBound.injOn
    (fun p _ => coeffCondition_17 hφ hf p) e p (Finset.mem_univ p))

private theorem BijectiveOfRealCondition.aevalEqZero_167 (hb : BijectiveOfRealCondition φ b) (f : A) :
    ∃ q : Fin k → ℂ[X], f ^ k + ∑ j, aeval φ (q j) * f ^ (j : ℕ) = 0 := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin k) (Fin k) ℂ[X], ∀ a, f * b a = ∑ a', aeval φ (N a a') * b a' := by
    choose N hN using fun a => (hb (f * b a)).exists
    exact ⟨Matrix.of N, hN⟩
  let σ : ℂ[X][X] →+* A := eval₂RingHom (aeval φ : ℂ[X] →ₐ[ℂ] A) f
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    obtain ⟨q, hq⟩ := (hb 1).exists
    simp at hq
  have hdetImpl : (σ.mapMatrix N.charmatrix).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨b, hb0Impl, funext fun a => ?_⟩
    have e : ∀ a', σ (N.charmatrix a a') = (if a = a' then f else 0) - aeval φ (N a a') := fun a' => by
      rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, map_sub, apply_ite σ]
      simp [σ]
    simp [Matrix.mulVec, dotProduct, e, sub_mul, ← hN]
  have hd : N.charpoly.natDegree = k := by simp
  refine ⟨fun j => N.charpoly.coeff j, ?_⟩
  rw [← RingHom.map_det, ← Matrix.charpoly, N.charpoly_monic.as_sum, hd, Finset.sum_range] at hdetImpl
  simpa [σ, eval₂_finsetSum] using hdetImpl

private theorem coeffEqAeval_14 (φ f : ℂ⸨X⸩) {q : Fin k → ℂ[X]}
    (hq : ∀ (j : Fin k) (e : ℕ), k * (k + 1) ≤ e * k + j * (k + 1) → (q j).coeff e = 0) :
    ∑ p : CardZModCondition k, (q p.1.2).coeff p.1.1 • (φ ^ (p.1.1 : ℕ) * f ^ (p.1.2 : ℕ)) = ∑ j, aeval φ (q j) * f ^ (j : ℕ) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin (k + 1) × Fin k => p.1 * k + p.2 * (k + 1) < k * (k + 1))
    (by simp) fun p => (q p.2).coeff p.1 • (φ ^ (p.1 : ℕ) * f ^ (p.2 : ℕ)), Finset.sum_filter_of_ne,
    Fintype.sum_prod_type_right]
  · refine Finset.sum_congr rfl fun j _ => ?_
    have hd : (q j).natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.2 fun e he => hq j e (by nlinarith)
    rw [aevalEqRange_2 φ (Nat.lt_succ_of_le hd), Finset.sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => (mulIdentity_302 _ _ _).symm
  · intro p _ hp
    by_contra h
    exact hp (by rw [hq p.2 p.1 (not_lt.1 h), zero_smul])

theorem BijectiveOfRealCondition.idealMembership_5 (hb : BijectiveOfRealCondition φ b) (hk : 0 < k) (hφ : CoeffCondition_2 k φ.1) (hf : CoeffCondition_2 (k + 1) f.1) :
    ∃ c : CardZModCondition k → ℂ, existsMvPolynomialAeval_2 c φ f = 0 := by
  obtain ⟨q, hq⟩ := hb.aevalEqZero_167 f
  let q' : Fin k → ℂ[X] := fun j => q j + if j = ⟨0, hk⟩ then X ^ (k + 1) else 0
  have e : ∑ j, aeval φ.1 (q' j) * f.1 ^ (j : ℕ) = φ.1 ^ (k + 1) - f.1 ^ k := by
    have e' := congrArg Subtype.val hq
    simp only [Subalgebra.coe_add, Subalgebra.coe_pow, AddSubmonoidClass.coe_finsetSum, Subalgebra.coe_mul,
      polynomialIdentity_6, Subalgebra.coe_zero] at e'
    simp only [q', map_add, add_mul, Finset.sum_add_distrib, apply_ite (aeval φ.1),
      map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_pow, aeval_X, pow_zero, mul_one]
    linear_combination e'
  have hp : AbsoluteValueMvPolynomialCondition ((k * (k + 1) : ℕ) - 1) (∑ j, aeval φ.1 (q' j) * f.1 ^ (j : ℕ)) := by
    have h₁ : CoeffCondition_2 (k * (k + 1)) (φ.1 ^ (k + 1)) := mul_comm k (k + 1) ▸ hφ.pow (k + 1)
    simpa only [e, h₁.1, one_smul] using (hf.pow k).coeffInProof_8 h₁.arithmeticInProof_124
  refine ⟨fun p => (q' p.1.2).coeff p.1.1, Subtype.ext ?_⟩
  rw [sumIdentity_162, coeffEqAeval_14 (q := q') _ _ fun j e h => (addGtPow_2 hf).coeffEqZero_2 hφ hp (by omega), e]
  simp

end Arithmetic.MilnorWood.PointedCurveAlgebra
