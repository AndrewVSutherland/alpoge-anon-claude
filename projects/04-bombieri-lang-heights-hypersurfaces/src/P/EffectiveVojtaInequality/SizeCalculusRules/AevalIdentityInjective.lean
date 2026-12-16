module
public import P.EffectiveVojtaInequality.SizeCalculusRules.Count

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm.SizeCalculus
open MvPolynomial

section Norm

variable {σ : Type}

private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

private theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff (support_add (p := P) (q := Q)),
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_2]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (supportCoeffBound_6 _ _).trans (Nat.add_le_add_left ih _)

private theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) : supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  rw [supportCoeffEqCoeff support_monomial_subset, Finset.sum_singleton]
  simp

private theorem degreeBoundInProof (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  classical
  rw [Finsupp.sum]
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

private theorem finsuppEqSum_17 {m : σ →₀ ℕ} {i : σ} (hi : m i ≠ 0) :
    ((m - Finsupp.single i 1).sum fun _ e => e) + 1 = m.sum fun _ e => e := by
  have h : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  conv_rhs => rw [← h]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

private theorem pderivLeTotalDegree_7 (i : σ) (P : MvPolynomial σ ℤ) :
    (pderiv i P).totalDegree ≤ P.totalDegree - 1 ∧
      supportCoeff_2 (pderiv i P) ≤ supportCoeff_2 P * P.totalDegree := by
  classical
  have hsum : pderiv i P =
      ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    by_cases hi : m i = 0
    · simp [hi]
    · have h1 := finsuppEqSum_17 hi
      have h2 := le_totalDegree hm
      by_cases hc : P.coeff m * (m i : ℤ) = 0
      · simp [hc]
      · rw [totalDegree_monomial _ hc]
        omega
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * P.totalDegree := by
          refine Finset.sum_le_sum fun m hm => ?_
          rw [supportCoeffLeNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _ ((degreeBoundInProof m i).trans (le_totalDegree hm))
      _ = supportCoeff_2 P * P.totalDegree := by rw [supportCoeff_2, Finset.sum_mul]

private theorem pderivLeTotalDegree_3 (i : σ) (P : MvPolynomial σ ℤ) (j : ℕ) :
    ((pderiv i)^[j] P).totalDegree ≤ P.totalDegree - j ∧
      supportCoeff_2 ((pderiv i)^[j] P) ≤ supportCoeff_2 P * P.totalDegree ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2⟩ := pderivLeTotalDegree_7 i ((pderiv i)^[j] P)
    refine ⟨by omega, h2.trans ?_⟩
    rw [pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul ih.2 (ih.1.trans (Nat.sub_le _ _))

end Norm

section Root

variable {τ K : Type} [Field K]

private def mvPolynomialPolynomial_14 (y : τ → K) : MvPolynomial (Option τ) ℤ →ₐ[ℤ] Polynomial K :=
  aeval fun o : Option τ => o.elim Polynomial.X fun i => Polynomial.C (y i)

private theorem polynomialEqPderiv_2 (y : τ → K) (P : MvPolynomial (Option τ) ℤ) :
    Polynomial.derivative (mvPolynomialPolynomial_14 y P) = mvPolynomialPolynomial_14 y (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialPolynomial_14]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [mvPolynomialPolynomial_14, Derivation.leibniz, hp] at * <;> ring

private theorem evalEqAeval_15 (y : τ → K) (x : K) (P : MvPolynomial (Option τ) ℤ) :
    (mvPolynomialPolynomial_14 y P).eval x = aeval (fun o : Option τ => o.elim x y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialPolynomial_14]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p o hp => cases o <;> simp [mvPolynomialPolynomial_14, hp] at *

private theorem injectiveInProof_132 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y) :
    Function.Injective (mvPolynomialPolynomial_14 y) := by
  have h : mvPolynomialPolynomial_14 y = (Polynomial.mapAlgHom (aeval y)).comp (optionEquivLeft ℤ τ).toAlgHom := by
    refine MvPolynomial.algHom_ext fun o => ?_
    cases o <;> simp [mvPolynomialPolynomial_14, optionEquivLeft_X_none, optionEquivLeft_X_some]
  rw [h, AlgHom.coe_comp, Polynomial.coe_mapAlgHom]
  refine (Polynomial.map_injective _ fun p q hpq => ?_).comp (optionEquivLeft ℤ τ).injective
  refine map_injective _ (algebraMap ℤ ℚ).injective_int (hy ?_)
  rw [aeval_map_algebraMap, aeval_map_algebraMap]
  exact hpq

private theorem polynomialEqPderiv_3 (y : τ → K) (P : MvPolynomial (Option τ) ℤ)
    (j : ℕ) : Polynomial.derivative^[j] (mvPolynomialPolynomial_14 y P) = mvPolynomialPolynomial_14 y ((pderiv none)^[j] P) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      polynomialEqPderiv_2]

end Root

private theorem addBound_304 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, hG⟩, hitImpl⟩ := hL
  have hstepImpl : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG b))
  have hself : ∀ n b, b ≤ G^[n] b := by
    intro n
    induction n with
    | zero => exact fun b => le_rfl
    | succ n ih => exact fun b => (ih b).trans (by rw [Function.iterate_succ_apply']; exact hstepImpl _)
  have h1 : G g ≤ G' g := by
    refine le_trans ?_ (hitImpl g)
    rw [Function.iterate_succ_apply]
    exact hself 98 (G g)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG g]

theorem aevalIdentityInjective : LiftCountCondition_5 := by
  intro G G' hL E g x ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩
  set q := mvPolynomialPolynomial_14 E.y H
  have hq : q ≠ 0 := fun h => hH0 (injectiveInProof_132 E.indep (h.trans (map_zero _).symm))
  have hiterImpl : ∀ j, (Polynomial.derivative^[j] q).eval x =
      aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[j] H) := fun j => by
    rw [polynomialEqPderiv_3, evalEqAeval_15]
  set m := q.rootMultiplicity x
  have hm : 0 < m := (Polynomial.rootMultiplicity_pos hq).mpr (by
    rw [Polynomial.IsRoot, evalEqAeval_15]; exact hAevalIdentity_5)
  have hAevalGtElim_2 : aeval (fun o : Option E.τ => o.elim x E.y) ((pderiv none)^[m] H) ≠ 0 := by
    rw [← hiterImpl, Polynomial.eval_iterate_derivative_rootMultiplicity]
    exact smul_ne_zero (Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hq)
  have hsucc : (pderiv none)^[m] H = pderiv none ((pderiv none)^[m - 1] H) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm]
    rw [Function.iterate_succ_apply']
  obtain ⟨hdegImpl, hnorm⟩ := pderivLeTotalDegree_3 none H (m - 1)
  have hmgImpl : m ≤ g := by
    by_contra hlt
    have h0 : ((pderiv none)^[m - 1] H).totalDegree = 0 := by have := boundedDegree_138.1; omega
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    rw [hsucc, h0, pderiv_C, map_zero] at hAevalGtElim_2
    exact hAevalGtElim_2 rfl
  have hsize := addBound_304 hL g
  refine ⟨(pderiv none)^[m - 1] H, ⟨by have := boundedDegree_138.1; omega, ?_⟩, ?_, by rwa [← hsucc]⟩
  · change supportCoeff_2 _ ≤ _
    calc supportCoeff_2 ((pderiv none)^[m - 1] H) ≤ 2 ^ g * g ^ g := by
          refine hnorm.trans (Nat.mul_le_mul boundedDegree_138.2 ?_)
          exact (Nat.pow_le_pow_left boundedDegree_138.1 _).trans (Nat.pow_le_pow_right (by omega) (by omega))
      _ ≤ 2 ^ g * (2 ^ g) ^ g :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
      _ = 2 ^ (g + g * g) := by rw [← pow_mul, ← pow_add]
      _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by omega) hsize
  · rw [← hiterImpl]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)

end Arithmetic.V.EffectiveForm.SizeCalculus
