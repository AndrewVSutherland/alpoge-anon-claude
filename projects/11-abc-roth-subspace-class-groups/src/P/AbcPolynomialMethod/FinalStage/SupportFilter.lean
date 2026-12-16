import P.AbcPolynomialMethod.FinalStage.ArithmeticSubmoduleMatrixCondition

section

noncomputable section
namespace ExplicitBounds.SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2
open MvPolynomial

def mvPolynomialDvdAeval {s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFractionRing_2 (s + 1)) : Polynomial (mvPolynomialFractionRing_2 s) :=
  finSuccEquiv ℤ s (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
    Fin (s + 1) → mvPolynomialFractionRing_2 (s + 1)) P)

def polynomialInProof_8 {s : ℕ} (e : Fin s → ℕ) : mvPolynomialFractionRing_2 (s + 1) →+* Polynomial (mvPolynomialFractionRing_2 s) :=
  (finSuccEquiv ℤ s).toRingEquiv.toRingHom.comp
    (aeval (Fin.cases (X 0) fun i => X i.succ + C (e i : ℤ) * X 0 :
      Fin (s + 1) → mvPolynomialFractionRing_2 (s + 1))).toRingHom

theorem polynomialIdentity_42 {s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFractionRing_2 (s + 1)) : polynomialInProof_8 e P = mvPolynomialDvdAeval e P :=
  rfl

theorem finSuccEquivEqPolynomial {s : ℕ} (c : ℤ) : finSuccEquiv ℤ s (C c) = Polynomial.C (C c) := by
  rw [finSuccEquiv_apply, eval₂Hom_C]
  rfl

theorem polynomialIdentity_15 {s : ℕ} (e : Fin s → ℕ) (c : ℤ) : mvPolynomialDvdAeval e (C c) = Polynomial.C (C c) := by
  rw [mvPolynomialDvdAeval, aeval_C, MvPolynomial.algebraMap_eq, finSuccEquivEqPolynomial]

theorem polynomialIdentity_22 {s : ℕ} (e : Fin s → ℕ) : mvPolynomialDvdAeval e (X 0) = Polynomial.X := by
  rw [mvPolynomialDvdAeval, aeval_X, Fin.cases_zero, finSuccEquiv_X_zero]

theorem succEqPolynomial {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    mvPolynomialDvdAeval e (X i.succ) = Polynomial.C (X i) + Polynomial.C (C (e i : ℤ)) * Polynomial.X := by
  rw [mvPolynomialDvdAeval, aeval_X, Fin.cases_succ, map_add, map_mul, finSuccEquiv_X_succ, finSuccEquiv_X_zero,
    finSuccEquivEqPolynomial]

theorem natDegreeLeOne_4 {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (mvPolynomialDvdAeval e (X j)).natDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · rw [polynomialIdentity_22]
    exact Polynomial.natDegree_X_le
  · rw [succEqPolynomial, add_comm]
    exact Polynomial.natDegree_linear_le

theorem coeffEqOne_11 {s : ℕ} (e : Fin s → ℕ) : (mvPolynomialDvdAeval e (X 0)).coeff 1 = 1 := by
  rw [polynomialIdentity_22, Polynomial.coeff_X_one]

theorem succIdentity_11 {s : ℕ} (e : Fin s → ℕ) (i : Fin s) :
    (mvPolynomialDvdAeval e (X i.succ)).coeff 1 = C (e i : ℤ) := by
  simp [succEqPolynomial]

theorem rangeIdentity_40 {s : ℕ} (e : Fin s → ℕ) (H : mvPolynomialFractionRing_2 (s + 1)) :
    mvPolynomialDvdAeval e H = ∑ a ∈ H.support, Polynomial.C (C (H.coeff a)) * ∏ j, mvPolynomialDvdAeval e (X j) ^ a j := by
  rw [← polynomialIdentity_42]
  conv_lhs => rw [H.as_sum]
  simp only [map_sum, monomial_eq, map_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    map_prod, map_pow]
  simp only [polynomialIdentity_42, polynomialIdentity_15]

theorem natDegreeEqCoeff_5 {R ι : Type} [CommRing R] (S : Finset ι)
    (g : ι → Polynomial R) (a : ι → ℕ) (hg : ∀ j, (g j).natDegree ≤ 1) :
    (∏ j ∈ S, g j ^ a j).natDegree ≤ ∑ j ∈ S, a j ∧
      (∏ j ∈ S, g j ^ a j).coeff (∑ j ∈ S, a j) = ∏ j ∈ S, (g j).coeff 1 ^ a j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    have hp : (g j ^ a j).natDegree ≤ a j := by
      simpa using Polynomial.natDegree_pow_le_of_le (a j) (hg j)
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    simpa using congrArg (· * _) (Polynomial.coeff_pow_of_natDegree_le (m := a j) (hg j))

theorem coeffEqSucc {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) :
    ∏ j, (mvPolynomialDvdAeval e (X j)).coeff 1 ^ a j = C (∏ i, (e i : ℤ) ^ a i.succ) := by
  simp [Fin.prod_univ_succ, coeffEqOne_11, succIdentity_11]

theorem sumEqFinsupp_3 {s : ℕ} (a : Fin (s + 1) →₀ ℕ) :
    (a.sum fun _ k => k) = a 0 + (Finsupp.tail a).sum fun _ k => k := by
  simp [Finsupp.sum_fintype, Fin.sum_univ_succ, Finsupp.tail_apply]

def supportFilter_6 {s : ℕ} (H : mvPolynomialFractionRing_2 (s + 1)) : mvPolynomialFractionRing_2 s :=
  ∑ a ∈ H.support.filter (fun a => (a.sum fun _ k => k) = H.totalDegree),
    monomial (Finsupp.tail a) (H.coeff a)

theorem evalEqSucc {s : ℕ} (e : Fin s → ℕ) (a : Fin (s + 1) →₀ ℕ) (c : ℤ) :
    eval (fun i => (e i : ℤ)) (monomial (Finsupp.tail a) c) = c * ∏ i, (e i : ℤ) ^ a i.succ := by
  simp [eval_monomial, Finsupp.prod_fintype, Finsupp.tail_apply]

theorem natDegreeEqEval_2 {s : ℕ} (e : Fin s → ℕ) (H : mvPolynomialFractionRing_2 (s + 1)) :
    (mvPolynomialDvdAeval e H).natDegree ≤ H.totalDegree ∧
      (mvPolynomialDvdAeval e H).coeff H.totalDegree = C (eval (fun i => (e i : ℤ)) (supportFilter_6 H)) := by
  classical
  have key (a : Fin (s + 1) →₀ ℕ) : (∏ j, mvPolynomialDvdAeval e (X j) ^ a j).natDegree ≤ ∑ j, a j ∧
      (∏ j, mvPolynomialDvdAeval e (X j) ^ a j).coeff (∑ j, a j) = C (∏ i, (e i : ℤ) ^ a i.succ) := by
    obtain ⟨h1, h2⟩ := natDegreeEqCoeff_5 Finset.univ (fun j => mvPolynomialDvdAeval e (X j)) a
      (natDegreeLeOne_4 e)
    exact ⟨h1, h2.trans (coeffEqSucc e a)⟩
  have hsum (a : Fin (s + 1) →₀ ℕ) : (a.sum fun _ k => k) = ∑ j, a j :=
    Finsupp.sum_fintype _ _ fun _ => rfl
  have hle (a) (ha : a ∈ H.support) : ∑ j, a j ≤ H.totalDegree :=
    (hsum a).symm.le.trans (le_totalDegree ha)
  rw [rangeIdentity_40]
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun a ha =>
    (Polynomial.natDegree_C_mul_le _ _).trans ((key a).1.trans (hle a ha)), ?_⟩
  rw [Polynomial.finsetSum_coeff, supportFilter_6, map_sum, map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Polynomial.coeff_C_mul]
  split_ifs with h
  · rw [← h, hsum a, (key a).2, evalEqSucc, map_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((key a).1.trans_lt
      ((hle a ha).lt_of_ne (by rwa [hsum a] at h))), mul_zero]

theorem supportFilterLeTotalDegree {s : ℕ} (H : mvPolynomialFractionRing_2 (s + 1)) :
    (supportFilter_6 H).totalDegree ≤ H.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (monomialLeSum _ _).trans ?_
  have h := (Finset.mem_filter.1 ha).2
  have h' := sumEqFinsupp_3 a
  omega

theorem supportFilterNeZero_2 {s : ℕ} (H : mvPolynomialFractionRing_2 (s + 1)) (hH : H ≠ 0) : supportFilter_6 H ≠ 0 := by
  classical
  obtain ⟨a₀, ha₀, hsup⟩ := Finset.exists_mem_eq_sup H.support (support_nonempty.2 hH)
    fun a => a.sum fun _ k => k
  have hcoeff : (supportFilter_6 H).coeff (Finsupp.tail a₀) = H.coeff a₀ := by
    rw [supportFilter_6, coeff_sum, Finset.sum_eq_single a₀]
    · simp
    · intro b hb hba
      rw [coeff_monomial, ite_eq_right_iff]
      intro ht
      have h1 := sumEqFinsupp_3 b
      have h2 := sumEqFinsupp_3 a₀
      have hb' := (Finset.mem_filter.1 hb).2
      rw [ht] at h1
      have h0 : b 0 = a₀ 0 := by rw [totalDegree] at hb'; omega
      exact (hba (by rw [← Finsupp.cons_tail b, ← Finsupp.cons_tail a₀, h0, ht])).elim
    · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hsup.symm⟩) h
  intro h
  apply mem_support_iff.1 ha₀
  rw [← hcoeff, h]
  simp

theorem totalDegreeNeLeadingCoeff {s : ℕ} (H : mvPolynomialFractionRing_2 (s + 1)) (hH : H ≠ 0) :
    ∃ (e : Fin s → ℕ) (h₀ : ℤ), (∀ i, e i ≤ H.totalDegree) ∧ h₀ ≠ 0 ∧
    (mvPolynomialDvdAeval e H).leadingCoeff = C h₀ := by
  classical
  set D := H.totalDegree
  obtain ⟨x, hxS, hNeInProof⟩ : ∃ x : Fin s → ℤ,
      (∀ i, x i ∈ (Finset.range (D + 1)).image fun k : ℕ => (k : ℤ)) ∧
        eval x (supportFilter_6 H) ≠ 0 := by
    by_contra! hcon
    refine supportFilterNeZero_2 H hH (eq_zero_of_eval_zero_at_prod_finset _ _ (fun i => ?_) hcon)
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range, Nat.lt_succ_iff]
    exact (degreeOf_le_totalDegree _ i).trans (supportFilterLeTotalDegree H)
  choose k hk hkx using fun i => Finset.mem_image.1 (hxS i)
  obtain rfl : x = fun i => (k i : ℤ) := funext fun i => (hkx i).symm
  obtain ⟨h1, h2⟩ := natDegreeEqEval_2 k H
  have hc : (mvPolynomialDvdAeval k H).coeff D ≠ 0 := by
    rw [h2]
    exact fun h => hNeInProof (C_injective (Fin s) ℤ (by rw [h, map_zero]))
  refine ⟨k, _, fun i => Nat.lt_succ_iff.1 (Finset.mem_range.1 (hk i)), hNeInProof, ?_⟩
  rw [Polynomial.leadingCoeff, le_antisymm h1 (Polynomial.le_natDegree_of_ne_zero hc), h2]

theorem evalEqAeval_7 {s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFractionRing_2 (s + 1)) (t : Fin (s + 1) → ℚ) :
    (mvPolynomialDvdAeval e P).eval₂ (aeval fun i => t i.succ - e i * t 0).toRingHom (t 0) = aeval t P := by
  have h : (Polynomial.eval₂RingHom (aeval fun i => t i.succ - e i * t 0).toRingHom
      (t 0)).comp (polynomialInProof_8 e) = (aeval t).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => Fin.cases ?_ (fun i => ?_) j
    · simp
    · simp [polynomialIdentity_42, polynomialIdentity_22]
    · simp [polynomialIdentity_42, succEqPolynomial]
  exact RingHom.congr_fun h P

theorem aevalLeTotalDegree_6 {σ τ : Type} (Q : σ → MvPolynomial τ ℤ)
    (hQ : ∀ i, (Q i).totalDegree ≤ 1) (P : MvPolynomial σ ℤ) :
    (aeval Q P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [aeval_monomial, MvPolynomial.algebraMap_eq]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    (le_totalDegree ha))
  exact (totalDegree_pow _ _).trans ((Nat.mul_le_mul le_rfl (hQ i)).trans (mul_one _).le)

theorem finSuccEquivCoeff_2 {X b s : ℕ} {f : mvPolynomialFractionRing_2 (s + 1)} (hf : MatrixDerivationCondition X b f) (k : ℕ) :
    MatrixDerivationCondition X b ((finSuccEquiv ℤ s f).coeff k) := by
  classical
  refine ⟨?_, le_trans ?_ hf.2⟩
  · by_cases h : (finSuccEquiv ℤ s f).coeff k = 0
    · simp [h]
    · exact (Nat.le_add_right _ _).trans
        ((totalDegree_coeff_finSuccEquiv_add_le f k h).trans hf.1)
  · have hinj : Function.Injective (Finsupp.cons k : (Fin s →₀ ℕ) → Fin (s + 1) →₀ ℕ) :=
      fun m m' h => by simpa using congrArg Finsupp.tail h
    calc supportCoeff ((finSuccEquiv ℤ s f).coeff k)
        = ∑ m ∈ ((finSuccEquiv ℤ s f).coeff k).support.map ⟨Finsupp.cons k, hinj⟩,
            (f.coeff m).natAbs := by
          simp [supportCoeff, Finset.sum_map, finSuccEquiv_coeff_coeff]
      _ ≤ supportCoeff f := by
          refine Finset.sum_le_sum_of_subset fun m hm => ?_
          obtain ⟨m', hm', rfl⟩ := Finset.mem_map.1 hm
          rwa [mem_support_iff, finSuccEquiv_coeff_coeff, ← mem_support_iff] at hm'

theorem succLeOne {s : ℕ} (e : Fin s → ℕ) (j : Fin (s + 1)) :
    (Fin.cases (X 0) (fun i => X i.succ + C (e i : ℤ) * X 0) j :
      mvPolynomialFractionRing_2 (s + 1)).totalDegree ≤ 1 := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact (totalDegree_X _).le
  · refine (totalDegree_add _ _).trans (max_le (totalDegree_X _).le ?_)
    rw [C_mul_X_eq_monomial]
    exact (monomialLeSum _ _).trans (by simp)

theorem mvPolynomialGt_31 {X b s : ℕ} (e : Fin s → ℕ) (hX : 2 ≤ X) (he : ∀ i, e i ≤ b)
    (j : Fin (s + 1)) :
    MatrixDerivationCondition X (b + 1) (Fin.cases (MvPolynomial.X 0)
      (fun i => MvPolynomial.X i.succ + C (e i : ℤ) * MvPolynomial.X 0) j : mvPolynomialFractionRing_2 (s + 1)) := by
  refine ⟨(succLeOne e j).trans (by omega), ?_⟩
  have hpowImpl := bLePow_4 hX (b + 1)
  refine Fin.cases ?_ (fun i => ?_) j
  · change ExplicitBounds.supportCoeff (MvPolynomial.X 0 : mvPolynomialFractionRing_2 (s + 1)) ≤ _
    rw [ExplicitBounds.supportCoeffEqOne_2]
    omega
  · simp only [Fin.cases_succ]
    refine (ExplicitBounds.supportCoeffBound_3 _ _).trans ?_
    rw [ExplicitBounds.supportCoeffEqOne_2, C_mul_X_eq_monomial, ExplicitBounds.supportCoeffLeNatAbs, Int.natAbs_natCast]
    have := he i
    omega

theorem natDegreeLeB (hSC : MvPolynomialMaxCondition) {X b s : ℕ} (e : Fin s → ℕ) (P : mvPolynomialFractionRing_2 (s + 1))
    (hX : 2 ≤ X) (he : ∀ i, e i ≤ b) (hP : MatrixDerivationCondition X b P) :
    NatDegreeCoeffCondition X (b + b * (b + 1)) (mvPolynomialDvdAeval e P) ∧ (mvPolynomialDvdAeval e P).natDegree ≤ b := by
  have hsub := (hSC (Fin (s + 1)) X b (b + 1) P P hX).2.2.2.2.2 (Fin (s + 1)) _ hP
    (mvPolynomialGt_31 e hX he)
  have hdegImpl : (mvPolynomialDvdAeval e P).natDegree ≤ b := by
    rw [mvPolynomialDvdAeval, natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans
      ((aevalLeTotalDegree_6 _ (succLeOne e) P).trans hP.1)
  exact ⟨⟨hdegImpl.trans (Nat.le_add_right _ _), finSuccEquivCoeff_2 hsub⟩, hdegImpl⟩

end ExplicitBounds.SharpInequalityReduction.ArithmeticSubmoduleMatrixCondition_2
