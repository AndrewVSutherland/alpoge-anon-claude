module
public import P.ArithmeticVariants.ParameterDependence.NumberFieldLogHeightCondition

@[expose] public section

noncomputable section

namespace Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialDenCondition

open MvPolynomial Arithmetic.SuperellipticCurves Arithmetic.V.EffectiveForm

namespace MvPolynomialBoundedDegreeCondition_12

theorem supportEqCoeff_3 {σ : Type} (P : MvPolynomial σ ℤ) {U : Finset (σ →₀ ℕ)}
    (hU : P.support ⊆ U) : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ U, (P.coeff m).natAbs := by
  refine Finset.sum_subset hU fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]

theorem supportBound_3 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  rw [supportEqCoeff_3 (P + Q) (MvPolynomial.support_add (p := P) (q := Q)),
    supportEqCoeff_3 P (Finset.subset_union_left (s₂ := Q.support)),
    supportEqCoeff_3 Q (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  have hcoeff : (P + Q).coeff m = P.coeff m + Q.coeff m := by simp
  rw [hcoeff]
  exact Int.natAbs_add_le _ _

theorem supportIdentity_16 {σ : Type} (P : MvPolynomial σ ℤ) :
    ∑ m ∈ (-P).support, ((-P).coeff m).natAbs = ∑ m ∈ P.support, (P.coeff m).natAbs := by
  rw [MvPolynomial.support_neg]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem mvPolynomialEqOne_6 {σ : Type} (i : σ) :
    ∑ m ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff m).natAbs = 1 := by
  classical
  simp [MvPolynomial.support_X]

theorem boundedDegree {σ : Type} {s g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded s P) (hsg : s ≤ g) :
    Bounded g P :=
  ⟨hP.1.trans hsg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hsg)⟩

theorem boundedDegreeRename {σ τ : Type} {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [coeff_rename_mapDomain f hf]
  exact hP.2

theorem injectiveInProof_229 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) : Function.Injective (inlInr_91 n T) := by
  intro b c h
  unfold inlInr_91 at h
  by_cases hb : b ∈ T <;> by_cases hc : c ∈ T <;> simp_all

theorem totalDegreeLeOne_7 {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    (mvPolynomialInProof_314 n T a).totalDegree ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [mvPolynomialInProof_314]
  | succ j => simp [mvPolynomialInProof_314, totalDegree_X]

theorem supportLeOne {k : ℕ} (n : ℕ) (T : Finset (Fin (k + 1))) (a : Fin (k + 2)) :
    ∑ m ∈ (mvPolynomialInProof_314 n T a).support, ((mvPolynomialInProof_314 n T a).coeff m).natAbs ≤ 1 := by
  induction a using Fin.cases with
  | zero => simp [mvPolynomialInProof_314]
  | succ j => simp only [mvPolynomialInProof_314, Fin.cases_succ]; rw [mvPolynomialEqOne_6]

theorem boundedDegreeInr {k n g : ℕ} (T : Finset (Fin (k + 1))) (p : Fin n × Fin (k + 2)) (hg : 2 ≤ g) :
    Bounded g (X (.inr (.inr p)) - X (.inl (.inr p.1)) + mvPolynomialInProof_314 n T p.2 : MvPolynomial (OverSpecOpensData k n T) ℤ) := by
  refine ⟨?_, ?_⟩
  · refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · rw [totalDegree_X]; omega
    · rw [totalDegree_X]; omega
    · exact (totalDegreeLeOne_7 n T p.2).trans (by omega)
  · have hpowImpl : 4 ≤ 2 ^ g := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
    rw [sub_eq_add_neg]
    refine (supportBound_3 _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (supportBound_3 _ _) _) ?_
    rw [supportIdentity_16, mvPolynomialEqOne_6, mvPolynomialEqOne_6]
    have := supportLeOne n T p.2
    omega

theorem cardLeAdd_31 (k n : ℕ) (T : Finset (Fin (k + 1))) : Fintype.card (OverSpecOpensData k n T) ≤ (k + 3) * (n + 2) := by
  have hT : Fintype.card T ≤ k + 1 := by
    simpa using T.card_le_univ
  have hcompl : Fintype.card {b : Fin (k + 1) // b ∉ T} ≤ k + 1 := by
    exact (Fintype.card_subtype_le _).trans (by simp)
  simp only [OverSpecOpensData, ArithmeticExplicitInequalities_16, ArithmeticExplicitInequalities_19, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

end MvPolynomialBoundedDegreeCondition_12

open MvPolynomialBoundedDegreeCondition_12 in
theorem boundedDegree_38 : MvPolynomialBoundedDegreeCondition_12 := by
  intro k n s g T E hE hsg hg
  refine ⟨cardLeAdd_31 k n T, fun i => ?_⟩
  rcases i with b | p
  · exact boundedDegreeRename (injectiveInProof_229 n T) (boundedDegree (hE b.1) hsg)
  · exact boundedDegreeInr T p hg

end Arithmetic.SuperellipticCurves.ExplicitInequalitiesImpl.MvPolynomialDenCondition
