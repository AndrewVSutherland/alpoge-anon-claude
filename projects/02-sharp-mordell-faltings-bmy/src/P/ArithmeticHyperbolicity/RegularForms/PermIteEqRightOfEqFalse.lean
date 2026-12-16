import P.ArithmeticHyperbolicity.RegularForms.BirationalData

noncomputable section

namespace Arithmetic.RegularForms

open Arithmetic.GeneralTypeModels

namespace consMapSum

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem prodEqErase_2 {ι : Type} [DecidableEq ι] (E : Derivation L K K) (s : Finset ι) (f : ι → K) :
    E (∏ i ∈ s, f i) = ∑ k ∈ s, ∏ i ∈ s, if i = k then E (f i) else f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha, smul_eq_mul,
      smul_eq_mul, Finset.prod_insert ha, ite_eq_left_of_eq_true _ _ (eq_self a), Finset.mul_sum]
    have h1 : ∏ i ∈ s, (if i = a then E (f i) else f i) = ∏ i ∈ s, f i :=
      Finset.prod_congr rfl fun i hi =>
        ite_eq_right_of_eq_false _ _ (eq_false (by rintro rfl; exact ha hi))
    have h2 : ∀ k ∈ s, ∏ i ∈ insert a s, (if i = k then E (f i) else f i) =
        f a * ∏ i ∈ s, (if i = k then E (f i) else f i) := fun k hk => by
      rw [Finset.prod_insert ha,
        ite_eq_right_of_eq_false _ _ (eq_false (by rintro rfl; exact ha hk))]
    rw [h1, Finset.sum_congr rfl h2]
    ring

theorem specIdentity_2 {n : ℕ} {D : Fin n → Derivation L K K} {z : Fin n → K} (h : DetIdentityCondition D z)
    (a b : Fin n) (w : K) : D a (D b w) = D b (D a w) := by
  have hz : ∀ i, ⁅D a, D b⁆ (z i) = 0 := fun i => by
    rw [Derivation.commutator_apply, h.1, h.1]
    split_ifs <;> simp
  have key := congrArg (⁅D a, D b⁆).liftKaehlerDifferential (h.2 w)
  rw [Derivation.liftKaehlerDifferential_comp_D, map_sum] at key
  simp only [map_smul, Derivation.liftKaehlerDifferential_comp_D, hz, smul_zero,
    Finset.sum_const_zero] at key
  rw [← sub_eq_zero, ← Derivation.commutator_apply, key]

def P {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (y : Fin p → K) (σ : Equiv.Perm (Fin (p + 1))) :
    K :=
  ∏ i : Fin p, D (σ i.succ) (y i)

theorem powerSeriesExpand {p : ℕ} (D : Fin (p + 1) → Derivation L K K) (r : K) (y : Fin p → K) :
    adjugateEqPerm D (Fin.cons r y) = ∑ σ, ((Equiv.Perm.sign σ : ℤ) • (D (σ 0) r * P D y σ)) := by
  unfold adjugateEqPerm
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def, Fin.prod_univ_succ]
  simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, P]

theorem equivEqZero {p : ℕ} {D : Fin (p + 1) → Derivation L K K} {z : Fin (p + 1) → K} (h : DetIdentityCondition D z)
    (y : Fin p → K) : ∑ σ, ((Equiv.Perm.sign σ : ℤ) • D (σ 0) (P D y σ)) = 0 := by
  simp only [P, prodEqErase_2, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hNeInProof : (0 : Fin (p + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
  refine Finset.sum_ninvolution (fun σ => σ * Equiv.swap 0 k.succ) (fun σ => ?_) (fun σ _ => ?_)
    (fun σ => Finset.mem_univ _) (fun σ => by simp [mul_assoc])
  · have hq : (∏ i : Fin p, if i = k then D ((σ * Equiv.swap 0 k.succ) 0)
          (D ((σ * Equiv.swap 0 k.succ) i.succ) (y i))
        else D ((σ * Equiv.swap 0 k.succ) i.succ) (y i)) =
        ∏ i : Fin p, if i = k then D (σ 0) (D (σ i.succ) (y i)) else D (σ i.succ) (y i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      by_cases hik : i = k
      · subst hik
        simp only [ite_true, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact specIdentity_2 h _ _ _
      · have h1 : i.succ ≠ 0 := Fin.succ_ne_zero i
        have h2 : i.succ ≠ k.succ := fun e => hik (Fin.succ_inj.mp e)
        simp only [hik, ite_false, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hq, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hNeInProof]
    simp
  · intro he
    have := congrArg (fun τ : Equiv.Perm (Fin (p + 1)) => τ 0) he
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] at this
    exact hNeInProof (σ.injective this).symm

theorem derivativeEqHahnSeries {p : ℕ} {D : Fin (p + 1) → Derivation L K K} {z : Fin (p + 1) → K} (h : DetIdentityCondition D z)
    (c : K) (y : Fin p → K) :
    ∑ l, D l (c * adjugateEqPerm D (Fin.cons (z l) y)) = adjugateEqPerm D (Fin.cons c y) := by
  simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB : ∑ l, D l (adjugateEqPerm D (Fin.cons (z l) y)) = 0 := by
    simp only [powerSeriesExpand, h.1, ite_mul, one_mul, zero_mul, smul_ite, smul_zero, map_sum]
    simp only [apply_ite (D _), map_zero, map_zsmul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact equivEqZero h y
  have hA : ∑ l, adjugateEqPerm D (Fin.cons (z l) y) * D l c = adjugateEqPerm D (Fin.cons c y) := by
    simp only [powerSeriesExpand, h.1, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (σ 0)]
    · simp only [ite_true, one_mul, zsmul_eq_mul]
      ring
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  rw [hB, mul_zero, zero_add, hA]

end consMapSum

theorem consMapSum : DerivationConsCondition := by
  intro L K _ _ _ p t D z c y h
  simp only [consInProof_2, srcStrictBound, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => consMapSum.derivativeEqHahnSeries h (c a) (y a)

end Arithmetic.RegularForms
