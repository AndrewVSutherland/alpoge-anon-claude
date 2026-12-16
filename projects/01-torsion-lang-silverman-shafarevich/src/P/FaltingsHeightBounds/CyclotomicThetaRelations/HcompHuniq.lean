module
public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition2

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

private def mvPolynomialInProof_816 {X : Type*} (S : Finset (X →₀ ℕ)) :
    (S → ℂ) →ₗ[ℂ] MvPolynomial X ℂ where
  toFun q := ∑ m : S, monomial (m : X →₀ ℕ) (q m)
  map_add' q q' := by simp [Finset.sum_add_distrib]
  map_smul' c q := by simp [Finset.smul_sum, smul_monomial]

private theorem mvPolynomialIdentity_519 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    (m : S) :
    (mvPolynomialInProof_816 S q).coeff m = q m := by
  classical
  change (∑ m' : S, monomial (m' : X →₀ ℕ) (q m')).coeff m = q m
  rw [coeff_sum, Finset.sum_eq_single m]
  · simp [coeff_monomial]
  · intro b _ hb
    have hb' : (b : X →₀ ℕ) ≠ m := fun h => hb (Subtype.ext h)
    simp [coeff_monomial, hb']
  · exact fun h => absurd (Finset.mem_univ m) h

private theorem mvPolynomialMemK_2 {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ)
    {K : Subfield ℂ} (hq : ∀ m, q m ∈ K) (n : X →₀ ℕ) :
    (mvPolynomialInProof_816 S q).coeff n ∈ K := by
  classical
  change (∑ m : S, monomial (m : X →₀ ℕ) (q m)).coeff n ∈ K
  rw [coeff_sum]
  refine sum_mem fun m _ => ?_
  rw [coeff_monomial]
  split_ifs
  · exact hq m
  · exact zero_mem _

private theorem mvPolynomialSubsetS {X : Type*} (S : Finset (X →₀ ℕ)) (q : S → ℂ) :
    (mvPolynomialInProof_816 S q).support ⊆ S := by
  classical
  intro n hn
  obtain ⟨m, -, hm⟩ := Finset.mem_biUnion.mp (support_sum hn)
  rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
  exact m.2

private theorem mvPolynomialEqQ_5 {X : Type*} (Q : MvPolynomial X ℂ) :
    mvPolynomialInProof_816 Q.support (fun m => Q.coeff m) = Q := by
  change ∑ m : Q.support, monomial (m : X →₀ ℕ) (Q.coeff m) = Q
  rw [Finset.sum_coe_sort Q.support (fun m => monomial m (Q.coeff m))]
  exact support_sum_monomial_coeff Q

private theorem unfoldFilterTrueOfMemEq
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, inlInProof_30 m = d ∧ inrInProof_12 m = e) (d' e' : ℕ) :
    mvPolynomialInProof_166 d' e' Q = Q ∨ mvPolynomialInProof_166 d' e' Q = 0 := by
  unfold mvPolynomialInProof_166
  by_cases hde : d' = d ∧ e' = e
  · left
    obtain ⟨rfl, rfl⟩ := hde
    rw [Finset.filter_true_of_mem hQ]
    exact support_sum_monomial_coeff Q
  · right
    rw [Finset.filter_false_of_mem]
    · simp
    · rintro m hm ⟨h1, h2⟩
      exact hde ⟨h1.symm.trans (hQ m hm).1, h2.symm.trans (hQ m hm).2⟩

private theorem qMembership_4
    (hcomp : MvPolynomialMatrixCondition_9 g M) (hexpImpl : MvPolynomialMatrixCondition_8 g M) (hM : 0 < M)
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, inlInProof_30 m = d ∧ inrInProof_12 m = e)
    (hF : ∀ A v, supportCoeff_8 Q A v = 0) : Q ∈ idealMvPolynomial_10 g M := by
  rw [hcomp]
  intro d' e' τ z hτ
  have hvImpl : eval (elimInProof_34 M τ z) Q = 0 := by
    obtain ⟨-, hs⟩ := hexpImpl hM Q τ z hτ
    simp only [hF, zero_mul] at hs
    exact hs.unique hasSum_zero
  rcases unfoldFilterTrueOfMemEq hQ d' e' with h | h
  · rw [h]; exact hvImpl
  · rw [h]; exact map_zero _

private theorem valueEqZero_939
    (hfin : MatrixMatrixCondition_9 g M) (hexpImpl : MvPolynomialMatrixCondition_8 g M)
    (huniq : MatrixIsSymmCondition_3 g) (submoduleSpanInProof_52 : MatrixSubfieldCondition_2 g M) (hM : 0 < M)
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ}
    (hQ : ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ), SiegelImpl τ →
      eval (elimInProof_34 M τ z) Q = 0)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) : supportCoeff_8 Q A v = 0 := by
  have h := huniq (M ^ 2) (fun AlgebraicNumbersAddMonoidEndData => supportCoeff_8 Q AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2) (pow_pos hM 2) ?_ ?_
  · exact congrFun h (A, v)
  · intro AlgebraicNumbersAddMonoidEndData hNeInProof
    obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNeInProof
    exact (submoduleSpanInProof_52 hfin hM m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2).2 (right_ne_zero_of_mul hm)
  · intro τ z hτ
    obtain ⟨hs, hh⟩ := hexpImpl hM Q τ z hτ
    rw [hQ τ z hτ] at hh
    exact ⟨hs, hh⟩

private theorem qMemSubmodule_5
    (hcomp : MvPolynomialMatrixCondition_9 g M) (hfin : MatrixMatrixCondition_9 g M)
    (hexpImpl : MvPolynomialMatrixCondition_8 g M) (submoduleSpanInProof_52 : MatrixSubfieldCondition_2 g M)
    (hkerImpl : SubfieldSubmoduleCondition_2) (hM : 0 < M)
    {Q : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ} {d e : ℕ}
    (hQ : ∀ m ∈ Q.support, inlInProof_30 m = d ∧ inrInProof_12 m = e)
    (hF : ∀ A v, supportCoeff_8 Q A v = 0) :
    Q ∈ Submodule.span ℂ {P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ |
      P ∈ idealMvPolynomial_10 g M ∧ ∀ m, P.coeff m ∈ subfieldInProof_15 M} := by
  classical
  set S := Q.support
  let a : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) → S → ℂ :=
    fun AlgebraicNumbersAddMonoidEndData m =>
      matrixExpElim (m : (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) →₀ ℕ) AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2
  have ha : ∀ j s, a j s ∈ subfieldInProof_15 M := fun j s => (submoduleSpanInProof_52 hfin hM s.1 j.1 j.2).1
  have hsum : ∀ q : S → ℂ, ∀ AlgebraicNumbersAddMonoidEndData, supportCoeff_8 (mvPolynomialInProof_816 S q) AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 =
      ∑ s, q s * a AlgebraicNumbersAddMonoidEndData s := by
    intro q AlgebraicNumbersAddMonoidEndData
    unfold supportCoeff_8
    rw [Finset.sum_subset (mvPolynomialSubsetS S q)]
    · rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mvPolynomialIdentity_519]
    · intro m _ hm
      rw [notMem_support_iff.mp hm, zero_mul]
  have hp : ∀ j, ∑ s, (fun m : S => Q.coeff m) s * a j s = 0 := by
    intro j
    rw [← hsum, mvPolynomialEqQ_5]
    exact hF j.1 j.2
  have hspanImpl := hkerImpl (subfieldInProof_15 M) S _ a ha _ hp
  have hmapImpl := Submodule.mem_map_of_mem (f := mvPolynomialInProof_816 S) hspanImpl
  rw [Submodule.map_span, mvPolynomialEqQ_5] at hmapImpl
  refine Submodule.span_mono ?_ hmapImpl
  rintro _ ⟨q, ⟨hIrreducibleIdentity, hq0Impl⟩, rfl⟩
  refine ⟨qMembership_4 hcomp hexpImpl hM (d := d) (e := e) ?_ ?_, ?_⟩
  · intro m hm
    exact hQ m (mvPolynomialSubsetS S q hm)
  · intro A v
    rw [hsum q (A, v)]
    exact hq0Impl (A, v)
  · exact mvPolynomialMemK_2 S q hIrreducibleIdentity

theorem hcompHuniq_2 : ArithmeticAbelianHeightsCondition_201 := by
  intro g M hcomp hfin hexpImpl huniq submoduleSpanInProof_52 hkerImpl hM P hP
  classical
  set B := P.support.image fun m => (inlInProof_30 m, inrInProof_12 m)
  have hsum : ∑ de ∈ B, mvPolynomialInProof_166 de.1 de.2 P = P := by
    unfold mvPolynomialInProof_166
    calc ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => inlInProof_30 m = de.1 ∧ inrInProof_12 m = de.2), monomial m (P.coeff m)
        = ∑ de ∈ B, ∑ m ∈ P.support.filter
          (fun m => (inlInProof_30 m, inrInProof_12 m) = de), monomial m (P.coeff m) := by
          refine Finset.sum_congr rfl fun de _ => ?_
          congr 1
          ext m
          simp [Prod.ext_iff]
      _ = ∑ m ∈ P.support, monomial m (P.coeff m) :=
          Finset.sum_fiberwise_of_maps_to (fun m hm => Finset.mem_image_of_mem _ hm) _
      _ = P := support_sum_monomial_coeff P
  rw [← hsum]
  refine Submodule.sum_mem _ fun de _ => ?_
  refine qMemSubmodule_5 hcomp hfin hexpImpl submoduleSpanInProof_52 hkerImpl hM (d := de.1) (e := de.2) ?_ ?_
  · intro m hm
    have hm' := support_sum hm
    obtain ⟨n, hn, hmn⟩ := Finset.mem_biUnion.mp hm'
    rw [Finset.mem_singleton.mp (support_monomial_subset hmn)]
    exact (Finset.mem_filter.mp hn).2
  · exact valueEqZero_939 hfin hexpImpl huniq submoduleSpanInProof_52 hM
      (fun τ z hτ => (hcomp P).1 hP de.1 de.2 τ z hτ)

end Arithmetic.AbelianHeights
