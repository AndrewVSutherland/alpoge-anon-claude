import P.ArithmeticVariants.GrowthSteps.ArithmeticVariantsCondition4

noncomputable section
namespace Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)

variable {F : Type} [Field F] {γ : Type} [Fintype γ] {s : ℕ}

private def supportCoeff_6 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff_4 {σ : Type} (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff_6 P = ∑ a ∈ S, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem supportCoeffBound_26 {σ : Type} (P Q : MvPolynomial σ ℤ) : supportCoeff_6 (P + Q) ≤ supportCoeff_6 P + supportCoeff_6 Q := by
  classical
  rw [supportCoeffEqCoeff_4 (P + Q) support_add, supportCoeffEqCoeff_4 P Finset.subset_union_left,
    supportCoeffEqCoeff_4 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem supportCoeffBound_35 {σ ι : Type} (S : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    supportCoeff_6 (∑ i ∈ S, P i) ≤ ∑ i ∈ S, supportCoeff_6 (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [supportCoeff_6]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_26 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffEqNatAbs {σ : Type} (n : σ →₀ ℕ) (a : ℤ) : supportCoeff_6 (monomial n a) ≤ a.natAbs := by
  classical
  rw [supportCoeffEqCoeff_4 _ support_monomial_subset]
  simp

private def finsuppEquivFunOnFinite_11 (m : γ ⊕ Fin s →₀ ℕ) : γ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun k => m (.inl k)

private def finsuppEquivFunOnFinite_8 (m : γ ⊕ Fin s →₀ ℕ) : Fin s →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => m (.inr i)

private theorem sumBound_99 (m : γ ⊕ Fin s →₀ ℕ) :
    ((finsuppEquivFunOnFinite_11 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_11]

private theorem sumBound_121 (m : γ ⊕ Fin s →₀ ℕ) :
    ((finsuppEquivFunOnFinite_8 m).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type]
  simp [finsuppEquivFunOnFinite_8]

private def specialiseImpl (c : γ → F) : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (Fin s) F :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun k => C (c k)) X)

omit [Fintype γ] in
private theorem derivationEqAeval {A : Type} [CommRing A] [Algebra F A] (c : γ → F) (x : Fin s → A)
    (p : MvPolynomial (γ ⊕ Fin s) ℤ) : derivationInProof_2 (algebraMap F A ∘ c) x p = aeval x (specialiseImpl c p) := by
  have h : derivationInProof_2 (algebraMap F A ∘ c) x = (aeval x).toRingHom.comp (specialiseImpl c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [derivationInProof_2, specialiseImpl]
    · rintro (k | i) <;> simp [derivationInProof_2, specialiseImpl]
  exact RingHom.congr_fun h p

omit [Fintype γ] in
private theorem derivationEqEval_2 (c : γ → F) (t : Fin s → F) (p : MvPolynomial (γ ⊕ Fin s) ℤ) :
    derivationInProof_2 c t p = eval t (specialiseImpl c p) := by
  simpa [coe_aeval_eq_eval] using derivationEqAeval c t p

private theorem aevalEqMonomial (c : γ → F) (m : γ ⊕ Fin s →₀ ℕ) (a : ℤ) :
    specialiseImpl c (monomial m a) = monomial (finsuppEquivFunOnFinite_8 m) (aeval c (monomial (finsuppEquivFunOnFinite_11 m) a)) := by
  rw [specialiseImpl, coe_eval₂Hom, eval₂_monomial, aeval_monomial, monomial_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
  simp [finsuppEquivFunOnFinite_11, finsuppEquivFunOnFinite_8, map_prod, map_pow, mul_assoc]

private theorem specialiseEqSupport (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    specialiseImpl c q = ∑ m ∈ q.support, monomial (finsuppEquivFunOnFinite_8 m) (aeval c (monomial (finsuppEquivFunOnFinite_11 m) (q.coeff m))) := by
  conv_lhs => rw [q.as_sum]
  rw [map_sum]
  simp only [aevalEqMonomial]

open Classical in
private def mvPolynomialInProof_130 (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) : MvPolynomial γ ℤ :=
  ∑ m ∈ q.support, if finsuppEquivFunOnFinite_8 m = α then monomial (finsuppEquivFunOnFinite_11 m) (q.coeff m) else 0

private theorem monomialEqSpecialise (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) (α : Fin s →₀ ℕ) :
    (specialiseImpl c q).coeff α = aeval c (mvPolynomialInProof_130 q α) := by
  classical
  rw [specialiseEqSupport, mvPolynomialInProof_130, coeff_sum, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_monomial]
  split_ifs <;> simp_all

private theorem specialiseLeTotalDegree (c : γ → F) (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    (specialiseImpl c q).totalDegree ≤ q.totalDegree := by
  rw [specialiseEqSupport]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  exact (totalDegree_monomial_le _ _).trans ((sumBound_121 m).trans (le_totalDegree hm))

private theorem boundedDegreeMvPolynomial_20 {e : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (hq : Bounded e q) (α : Fin s →₀ ℕ) :
    Bounded e (mvPolynomialInProof_130 q α) := by
  classical
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_), ?_⟩
  · split_ifs
    · exact (totalDegree_monomial_le _ _).trans ((sumBound_99 m).trans ((le_totalDegree hm).trans hq.1))
    · simp
  · refine (supportCoeffBound_35 _ _).trans ((Finset.sum_le_sum fun m _ => ?_).trans hq.2)
    split_ifs
    · exact supportCoeffEqNatAbs _ _
    · simp [supportCoeff_6]

omit [Fintype γ] in
private theorem valueEqZero_291 {c : γ → F} {t : Fin s → F} (ϑ : F)
    {p : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : ∀ k, derivationInProof_2 c t (p.coeff k) = 0) : evalDerivation c t ϑ p = 0 := by
  simp [evalDerivation, Polynomial.eval₂_eq_sum_range, h]

omit [Fintype γ] in
private theorem derivationEqZero_2 {K : Type} [Field K] [Algebra F K] {c : γ → F} {T : Fin s → K}
    (hT : AlgebraicIndependent F T) (t : Fin s → F) {p : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hp : derivationInProof_2 (algebraMap F K ∘ c) T p = 0) : derivationInProof_2 c t p = 0 := by
  rw [derivationEqAeval] at hp
  rw [derivationEqEval_2, (map_eq_zero_iff _ hT).mp hp, map_zero]

private theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b * (1 + b) ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  have h2 : 2 ≤ (a + 10) ^ 2 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (a + 10))
  calc b * (1 + b) ≤ (a + b + 2) * (a + b + 2) := Nat.mul_le_mul (by omega) (by omega)
    _ = (a + b + 2) ^ 2 := (sq _).symm
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h2

theorem hquotAlgebraMap : ArithmeticVariantsCondition_9 := by
  intro _ a G hG hinv hquot F γ _ _ _ s g W f c H K _ _ T Θ t ϑ hγ maximalIdealValuation_2 hW hf hH hc hT hMonic hminImpl hquotInProof_3 hEvalDerivationEqZero
  obtain ⟨q, b', hq, -, hq0Impl, hqb⟩ := hinv g K γ (Fin s) (algebraMap F K ∘ c) T Θ W f maximalIdealValuation_2 hW hf hMonic hminImpl hquotInProof_3
  by_cases hEvalDerivationEqZero_2 : evalDerivation c t ϑ f = 0
  swap
  · exact Or.inr hEvalDerivationEqZero_2
  left
  set R := Polynomial.C q - b' * f with hR
  have hmodImpl := Polynomial.modByMonic_add_div R W
  have hRBound_2 : evalDerivation (algebraMap F K ∘ c) T Θ R = 0 := by
    simp only [evalDerivation, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hqb ⊢
    rw [hqb, sub_self]
  have hAlgebraMapIdentity_110 : evalDerivation (algebraMap F K ∘ c) T Θ (R %ₘ W) = 0 := by
    rw [← hmodImpl] at hRBound_2
    simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hRBound_2 hMonic ⊢
    rwa [hMonic, zero_mul, add_zero] at hRBound_2
  have hcoefImpl := hminImpl (R %ₘ W) (Polynomial.degree_modByMonic_lt R maximalIdealValuation_2) hAlgebraMapIdentity_110
  have hEvalDerivationIdentity_2 : evalDerivation c t ϑ (R %ₘ W) = 0 :=
    valueEqZero_291 ϑ fun k => derivationEqZero_2 hT t (hcoefImpl k)
  have hqt : derivationInProof_2 c t q = 0 := by
    have hEvalDerivationIdentity : evalDerivation c t ϑ R = 0 := by
      rw [← hmodImpl]
      simp only [evalDerivation, Polynomial.eval₂_add, Polynomial.eval₂_mul] at hEvalDerivationIdentity_2 hEvalDerivationEqZero ⊢
      rw [hEvalDerivationIdentity_2, hEvalDerivationEqZero, zero_mul, add_zero]
    simp only [evalDerivation, hR, Polynomial.eval₂_sub, Polynomial.eval₂_C, Polynomial.eval₂_mul] at hEvalDerivationIdentity hEvalDerivationEqZero_2
    rwa [hEvalDerivationEqZero_2, mul_zero, sub_zero] at hEvalDerivationIdentity
  have hself : ∀ b, b ≤ G b := fun b => le_trans (Nat.le_mul_of_pos_right b (by omega)) (powBoundInProof_50 hG b)
  have hB : G (G g) * (1 + g) ≤ G^[3] g :=
    le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ((hself g).trans (hself (G g))) 1)) (powBoundInProof_50 hG _)
  have hsum : ∑ l, ht (c l) ≤ g * H := by
    refine (Finset.sum_le_sum fun l _ => hc l).trans ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) (by linarith)
  have integerInProof_17 : (G (G g) : ℝ) * (1 + g) ≤ (G^[3] g : ℕ) := by exact_mod_cast hB
  refine ⟨specialiseImpl c q, fun h0 => hq0Impl ?_, ?_, fun α => ?_, ?_⟩
  · rw [derivationEqAeval, h0, map_zero]
  · exact (specialiseLeTotalDegree c q).trans (hq.1.trans ((hself _).trans (hself _)))
  · have hQ : QuotOfSize (G g) c (aeval c (mvPolynomialInProof_130 q α)) :=
      ⟨mvPolynomialInProof_130 q α, 1, boundedDegreeMvPolynomial_20 hq α, by simp [Bounded, Nat.one_le_two_pow], by simp, by simp⟩
    rw [monomialEqSpecialise]
    refine (hquot (G g) F γ c _ hQ).trans ?_
    calc (G (G g) : ℝ) * (1 + ∑ l, ht (c l)) ≤ G (G g) * ((1 + g) * H) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _)
      _ = (G (G g) * (1 + g)) * H := by ring
      _ ≤ (G^[3] g : ℕ) * H := mul_le_mul_of_nonneg_right integerInProof_17 (by linarith)
  · rw [← derivationEqEval_2]
    exact hqt

end Arithmetic.Variants.PointsImpl.HeightTransferCondition_2
