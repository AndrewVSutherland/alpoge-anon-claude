module

public import P.EffectiveFunctionFields.PrimitiveElementModels.ValuationConditionArithmetic
public import P.EffectiveFunctionFields.PrimitiveElementModels.HpqPrim

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra

namespace CharZeroTranscendentalCondition_13

theorem aevalEqAlgebraMap_3 {K L σ : Type} [Fintype σ] [Field K] [Field L] [Algebra K L] {e : ℕ}
    {φ : MvPolynomial σ ℤ} (hφ : φ.IsHomogeneous e) (Z : L) (b : σ → K) :
    aeval (fun j => Z * algebraMap K L (b j)) φ = Z ^ e * algebraMap K L (aeval b φ) := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdegImpl : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdegImpl, map_mul, map_prod, map_pow,
    eq_intCast, map_intCast]
  ring


theorem boundedDegreeHomogeneousComponent {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (N : ℕ) :
    Bounded g (homogeneousComponent N P) := by
  classical
  have hsub : (homogeneousComponent N P).support ⊆ P.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (homogeneousComponent N P).support, ((homogeneousComponent N P).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent N P).support, (P.coeff a).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [coeff_homogeneousComponent]; split_ifs <;> simp
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem optionEquivLeftEqAeval_4 {L : Type} [CommRing L] {m : ℕ} (t : Fin m → L) (x : L)
    (p : MvPolynomial (Option (Fin m)) ℤ) :
    (optionEquivLeft ℤ (Fin m) p).eval₂ (aeval t).toRingHom x = aeval (fun o => o.elim x t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem optionEquivLeftEqRename {m : ℕ} (r : MvPolynomial (Fin m) ℤ) :
    (optionEquivLeft ℤ (Fin m)).symm (Polynomial.C r) = rename some r := by
  induction r using MvPolynomial.induction_on with
  | C x => simp [optionEquivLeft_symm_C_C]
  | add p q hp hq => rw [Polynomial.C_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [Polynomial.C_mul, map_mul, map_mul, hp, optionEquivLeft_symm_C_X, rename_X]

theorem finsuppIdentity_113 {m : ℕ} (D : ℕ) (d : Fin m →₀ ℕ) :
    Finsupp.weight 1 (d.optionElim D) = D + Finsupp.weight 1 d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
  simp [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]

theorem isHomogeneousNeMonic {K L : Type} [Field K] [Field L] [Algebra K L] {Z : L}
    (hZImpl : Transcendental K Z) {m g : ℕ} (a : Fin m → K) (c : K) (Q : MvPolynomial (Option (Fin m)) ℤ)
    (hind : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L))
    (hQb : Bounded g Q)
    (hAevalGtElim : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) Q = 0)
    (hQ1Impl : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) (pderiv none Q) ≠ 0) :
    ∃ (e : ℕ) (h : MvPolynomial (Fin m) ℤ) (W : Polynomial (MvPolynomial (Fin m) ℤ)), e ≤ g ∧ h.IsHomogeneous e ∧
      Bounded g h ∧ aeval (fun j => Z * algebraMap K L (a j)) h ≠ 0 ∧ W.Monic ∧ NatDegreeBoundedDegreeCondition ((g + 1) ^ 2) W ∧
      W.eval₂ (aeval fun j => Z * algebraMap K L (a j)).toRingHom
        (aeval (fun j => Z * algebraMap K L (a j)) h * (Z * algebraMap K L c)) = 0 := by
  classical
  set t : Fin m → L := fun j => Z * algebraMap K L (a j) with ht
  set x : L := Z * algebraMap K L c with hx
  set v : Option (Fin m) → L := fun o => o.elim x t with hvImpl
  set b : Option (Fin m) → K := fun o => o.elim c a with hb
  have hvb : v = fun o => Z * algebraMap K L (b o) := by funext o; cases o <;> rfl
  have hcomp : ∀ N, aeval v (homogeneousComponent N Q) = Z ^ N * algebraMap K L (aeval b (homogeneousComponent N Q)) :=
    fun N => by rw [hvb]; exact aevalEqAlgebraMap_3 (homogeneousComponent_isHomogeneous N Q) Z b
  have hzeroImpl : ∀ N, aeval v (homogeneousComponent N Q) = 0 := by
    set S := Finset.range (Q.totalDegree + 1)
    set p : Polynomial K := ∑ N ∈ S, Polynomial.monomial N (aeval b (homogeneousComponent N Q)) with hp
    have hp0 : Polynomial.aeval Z p = 0 := by
      rw [← hAevalGtElim]
      conv_rhs => rw [← sum_homogeneousComponent Q]
      rw [hp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [hcomp, Polynomial.aeval_monomial, mul_comm]
    have hp1 : p = 0 := (transcendental_iff.mp hZImpl) p hp0
    intro N
    by_cases hN : N ∈ S
    · have h1 := congrArg (fun q : Polynomial K => q.coeff N) hp1
      simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hN,
        if_true, Polynomial.coeff_zero] at h1
      rw [hcomp, h1, map_zero, mul_zero]
    · rw [homogeneousComponent_eq_zero _ _ (by simp [S] at hN; omega), map_zero]
  obtain ⟨N₀, hRangeTotalDegree, hN₀⟩ : ∃ N ∈ Finset.range (Q.totalDegree + 1),
      aeval v (pderiv none (homogeneousComponent N Q)) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [← map_sum, ← map_sum, sum_homogeneousComponent]
    exact hQ1Impl
  set Q₀ := homogeneousComponent N₀ Q with inrInProof_38
  set R := optionEquivLeft ℤ (Fin m) Q₀ with hR
  have hRb : NatDegreeBoundedDegreeCondition g R :=
    (boundedDegree_2 (Fin m) (Fin m) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Q₀ (boundedDegreeHomogeneousComponent hQb N₀)
  have hEvalIdentity_31 : R.eval₂ (aeval t).toRingHom x = 0 := by rw [hR, optionEquivLeftEqAeval_4]; exact hzeroImpl N₀
  have hD : 1 ≤ R.natDegree := by
    by_contra hlt
    push_neg at hlt
    have injectiveAlgebraMap_27 : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hqcImpl : Q₀ = rename some (R.coeff 0) := by
      rw [← optionEquivLeftEqRename, ← injectiveAlgebraMap_27, hR, AlgEquiv.symm_apply_apply]
    apply hN₀
    rw [hqcImpl, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact Option.some_ne_none j hj
  have hR0Impl : R ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  set h := R.leadingCoeff with hh
  have listHeightLog : h ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR0Impl
  have hByIdentity_873 : N₀ ≤ g := by
    have := Finset.mem_range.mp hRangeTotalDegree; have := hQb.1; omega
  refine ⟨N₀ - R.natDegree, h, R.integralNormalization, by omega, ?_, hRb.2 _, ?_,
    Polynomial.monic_integralNormalization hR0Impl, ⟨?_, fun i => ?_⟩, ?_⟩
  ·
    intro d hd
    have h1 : Q₀.coeff (d.optionElim R.natDegree) ≠ 0 := by
      rw [← optionEquivLeft_coeff_coeff]; exact hd
    have h2 := homogeneousComponent_isHomogeneous N₀ Q h1
    rw [finsuppIdentity_113] at h2
    omega
  · intro h0; exact listHeightLog (hind (by rw [h0, map_zero]))
  · rw [Polynomial.natDegree_integralNormalization]
    exact hRb.1.trans (by nlinarith)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact boundedDegreeMvPolynomial_22 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    · refine boundedDegree_15 ?_ (boundedDegree_25 (hRb.2 i) (boundedDegree_28 (hRb.2 R.natDegree) (R.natDegree - 1 - i)))
      have : R.natDegree - 1 - i ≤ g := by have := hRb.1; omega
      nlinarith
  · have h1 := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD (aeval t).toRingHom x
    rw [hEvalIdentity_31, mul_zero] at h1
    exact h1

end CharZeroTranscendentalCondition_13

open CharZeroTranscendentalCondition_13 in
public theorem elimInjective_2 : CharZeroTranscendentalCondition_13 := by
  intro K L _ _ _ _ Z hZImpl m g a c P hind hPb hP0 hP1
  classical
  set σ : Fin m ⊕ Unit → Option (Fin m) := Sum.elim some fun _ => none with hσ
  have hσi : Function.Injective σ := by
    rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp_all [hσ]
  have hcomp : (fun o : Option (Fin m) => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) ∘ σ =
      Sum.elim (fun j => Z * algebraMap K L (a j)) fun _ => Z * algebraMap K L c := by
    funext i; rcases i with i | ⟨⟩ <;> rfl
  have linearIndependentInProof_55 : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L) :=
    (hind.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ)) :)
  refine isHomogeneousNeMonic hZImpl a c (rename σ P) linearIndependentInProof_55
    ((boundedDegree_2 _ _ g g P P).2.2.2.2.2.2.2.2.2.1 hPb σ) ?_ ?_
  · rw [aeval_rename, hcomp]; exact hP0
  · have : (none : Option (Fin m)) = σ (Sum.inr ()) := rfl
    rw [this, pderiv_rename hσi, aeval_rename, hcomp]
    exact hP1

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3
