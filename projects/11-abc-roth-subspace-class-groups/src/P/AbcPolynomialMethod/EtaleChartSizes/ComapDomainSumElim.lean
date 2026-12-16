import P.EffectiveVojtaInequality.SizeCalculusRules.Count

namespace ExplicitBounds.EffectiveFormSteps

open MvPolynomial Arithmetic.V.EffectiveForm

variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private def supportCoeff_2 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem supportCoeffEqCoeff {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    supportCoeff_2 P = ∑ m ∈ S, (P.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, Int.natAbs_zero]

private theorem supportCoeffBound_6 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P + Q) ≤ supportCoeff_2 P + supportCoeff_2 Q := by
  classical
  rw [supportCoeffEqCoeff support_add,
    supportCoeffEqCoeff (Finset.subset_union_left (s₂ := Q.support)),
    supportCoeffEqCoeff (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private theorem supportCoeffIdentity_2 (P : MvPolynomial σ ℤ) : supportCoeff_2 (-P) = supportCoeff_2 P := by
  simp [supportCoeff_2]

private theorem supportCoeffLeNatAbs_2 (m : σ →₀ ℕ) (c : ℤ) :
    supportCoeff_2 (monomial m c) = c.natAbs := by
  classical
  rw [supportCoeff_2, support_monomial]
  split_ifs with h <;> simp [h]

private theorem supportCoeffEqOne_3 : supportCoeff_2 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, supportCoeffLeNatAbs_2, Int.natAbs_one]

private theorem supportCoeffBound_4 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, supportCoeff_2 (f j) :=
  Finset.le_sum_of_subadditive supportCoeff_2 (by simp [supportCoeff_2]) supportCoeffBound_6 s f

private theorem supportCoeffBound_8 (P Q : MvPolynomial σ ℤ) :
    supportCoeff_2 (P * Q) ≤ supportCoeff_2 P * supportCoeff_2 Q := by
  calc supportCoeff_2 (P * Q)
      = supportCoeff_2 (∑ a ∈ P.support, ∑ b ∈ Q.support,
          monomial (a + b) (P.coeff a * Q.coeff b)) := by
        conv_lhs => rw [P.as_sum, Q.as_sum]
        simp_rw [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        (supportCoeffBound_4 _ _).trans <| Finset.sum_le_sum fun a _ =>
          (supportCoeffBound_4 _ _).trans_eq (Finset.sum_congr rfl fun b _ => supportCoeffLeNatAbs_2 _ _)
    _ = supportCoeff_2 P * supportCoeff_2 Q := by
        simp only [supportCoeff_2, Int.natAbs_mul, Finset.sum_mul_sum]

private theorem supportCoeffLeCard {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff_2 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, supportCoeff_2 (f j) :=
  Finset.le_prod_of_submultiplicative supportCoeff_2 supportCoeffEqOne_3.le supportCoeffBound_8 s f

private theorem supportCoeffBound_10 (P : MvPolynomial σ ℤ) (k : ℕ) :
    supportCoeff_2 (P ^ k) ≤ supportCoeff_2 P ^ k := by
  simpa using supportCoeffLeCard (Finset.range k) fun _ => P

private theorem supportCoeffBound_18 {P : MvPolynomial τ ℤ} {R : MvPolynomial σ ℤ}
    {e : (τ →₀ ℕ) → σ →₀ ℕ} (he : Function.Injective e) (h : ∀ d, P.coeff d = R.coeff (e d)) :
    supportCoeff_2 P ≤ supportCoeff_2 R := by
  classical
  calc supportCoeff_2 P = ∑ m ∈ P.support.image e, (R.coeff m).natAbs := by
        rw [Finset.sum_image fun a _ b _ hab => he hab]
        exact Finset.sum_congr rfl fun d _ => by rw [h]
    _ ≤ supportCoeff_2 R := Finset.sum_le_sum_of_subset fun m hm => by
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hm
        rw [mem_support_iff, ← h]
        exact mem_support_iff.mp hd

private theorem supportLeSupportCoeff (P : MvPolynomial σ ℤ) :
    P.support.card ≤ supportCoeff_2 P := by
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.mpr (mem_support_iff.mp hm)

private theorem aevalLeSum_4 {b : ℕ} (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded b (f i)) (m : σ →₀ ℕ) (c : ℤ) :
    (aeval f (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      supportCoeff_2 (aeval f (monomial m c)) ≤ c.natAbs * 2 ^ (b * m.sum fun _ e => e) := by
  have hdegImpl : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod, hdegImpl, Finset.mul_sum]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (totalDegree_pow _ _).trans (by rw [mul_comm b]; exact Nat.mul_le_mul_left _ (hf i).1)
  · refine (supportCoeffBound_8 _ _).trans ?_
    rw [C_apply, supportCoeffLeNatAbs_2, ← Finset.prod_pow_eq_pow_sum]
    refine Nat.mul_le_mul_left _ ((supportCoeffLeCard _ _).trans ?_)
    refine Finset.prod_le_prod fun i _ => (supportCoeffBound_10 _ _).trans ?_
    rw [pow_mul]
    exact Nat.pow_le_pow_left (hf i).2 _

private theorem sumAlgEquivEqMonomial (m : σ ⊕ τ →₀ ℕ) (c : ℤ) :
    sumAlgEquiv ℤ σ τ (monomial m c) =
      monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn)
        (monomial (m.comapDomain Sum.inr Sum.inr_injective.injOn) c) := by
  simp only [sumAlgEquiv, AlgEquiv.trans_apply, ← single_eq_monomial]
  rw [AddMonoidAlgebra.domCongr_single, AddMonoidAlgebra.curryAlgEquiv_single]
  rfl

private theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ)
    (b : τ →₀ ℕ) : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  classical
  induction R using MvPolynomial.induction_on' with
  | monomial m c =>
    have key : m = a.sumElim b ↔ m.comapDomain Sum.inl Sum.inl_injective.injOn = a ∧
        m.comapDomain Sum.inr Sum.inr_injective.injOn = b := by
      constructor
      · rintro rfl
        constructor <;> ext <;> simp
      · rintro ⟨rfl, rfl⟩
        ext (i | i) <;> simp
    rw [sumAlgEquivEqMonomial, coeff_monomial]
    by_cases h1 : m.comapDomain Sum.inl Sum.inl_injective.injOn = a <;>
      by_cases h2 : m.comapDomain Sum.inr Sum.inr_injective.injOn = b <;>
      simp [key, h1, h2, coeff_monomial]
  | add p q hp hq => simp [hp, hq]

private theorem mvPolynomialEqPolynomial_2 (p : MvPolynomial σ ℤ) :
    optionEquivLeft ℤ σ (rename some p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, optionEquivLeft_X_some]

private theorem rEqRange_2 (R : MvPolynomial (Option σ) ℤ) {n : ℕ}
    (hn : (optionEquivLeft ℤ σ R).natDegree < n) :
    R = ∑ k ∈ Finset.range n, rename some ((optionEquivLeft ℤ σ R).coeff k) * X none ^ k := by
  apply (optionEquivLeft ℤ σ).injective
  simp only [map_sum, map_mul, map_pow, mvPolynomialEqPolynomial_2, optionEquivLeft_X_none]
  exact Polynomial.as_sum_range_C_mul_X_pow' _ hn

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.mono (hP : Bounded g P) (h : g ≤ g') : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.monomialMemFinsupp (m : σ →₀ ℕ) (c : ℤ) (hm : (m.sum fun _ e => e) ≤ g)
    (hc : c.natAbs ≤ 2 ^ g) : Bounded g (MvPolynomial.monomial m c) :=
  ⟨(totalDegree_monomial_le m c).trans hm, (supportCoeffLeNatAbs_2 m c).trans_le hc⟩

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.aevalIff (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.ackMembership (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) :=
  ⟨by simp, supportCoeffEqOne_3.trans_le Nat.one_le_two_pow⟩

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.X (i : σ) : Bounded 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  Bounded.monomialMemFinsupp _ _ (by simp) (by simp)

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.C {m : ℤ} (hm : m.natAbs ≤ 2 ^ g) :
    Bounded g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  Bounded.monomialMemFinsupp _ _ (by simp) hm

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.existsCharZeroIsAlgClosed (hP : Bounded g P) : Bounded g (-P) :=
  ⟨(totalDegree_neg P).trans_le hP.1, (supportCoeffIdentity_2 P).trans_le hP.2⟩

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.add (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add _ _).trans (max_le (hP.1.trans g.le_succ) (hQ.1.trans g.le_succ)),
    (supportCoeffBound_6 P Q).trans ?_⟩
  have := hP.2
  have := hQ.2
  rw [pow_succ]
  unfold supportCoeff_2
  omega

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.mul (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hP.1 hQ.1),
    (supportCoeffBound_8 _ _).trans ((Nat.mul_le_mul hP.2 hQ.2).trans_eq (pow_add _ _ _).symm)⟩

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.pow (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) := by
  refine ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (supportCoeffBound_10 P k).trans ((Nat.pow_le_pow_left hP.2 k).trans_eq ?_)⟩
  rw [← pow_mul, mul_comm]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.evalGt_2 (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (MvPolynomial.pderiv i P) := by
  have hsum : MvPolynomial.pderiv i P =
      ∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => pderiv_monomial
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (le_totalDegree hm).trans (hP.1.trans (by omega))
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support,
          supportCoeff_2 (MvPolynomial.monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * g := Finset.sum_le_sum fun m hm => by
          rw [supportCoeffLeNatAbs_2, Int.natAbs_mul, Int.natAbs_natCast]
          exact Nat.mul_le_mul_left _
            ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hP.1))
      _ = supportCoeff_2 P * g := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.rename (f : σ → τ) (hP : Bounded g P) :
    Bounded g (MvPolynomial.rename f P) := by
  refine ⟨(totalDegree_rename_le f P).trans hP.1, le_trans ?_ hP.2⟩
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (supportCoeffBound_4 _ _).trans_eq (Finset.sum_congr rfl fun m _ => ?_)
  rw [rename_monomial, supportCoeffLeNatAbs_2]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.supportLeTotalDegree (hP : Bounded g P) : P.support.card ≤ 2 ^ g :=
  (supportLeSupportCoeff P).trans hP.2

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.aeval (hP : Bounded g P) (f : σ → MvPolynomial τ ℤ)
    (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (MvPolynomial.aeval f P) := by
  have hsum : MvPolynomial.aeval f P =
      ∑ m ∈ P.support, MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  have hm : ∀ m ∈ P.support, g' * (m.sum fun _ e => e) ≤ g * g' := fun m hm => by
    rw [mul_comm g]
    exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hP.1)
  rw [hsum]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
    exact ((aevalLeSum_4 f hf m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ m ∈ P.support, supportCoeff_2 (MvPolynomial.aeval f (MvPolynomial.monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ (g * g') :=
          Finset.sum_le_sum fun m hmem => (aevalLeSum_4 f hf m _).2.trans
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (hm m hmem)))
      _ = supportCoeff_2 P * 2 ^ (g * g') := Finset.sum_mul .. |>.symm
      _ ≤ 2 ^ (g + g * g') := (Nat.mul_le_mul_right _ hP.2).trans_eq (pow_add _ _ _).symm

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.mprInProof {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun i hi => (hf i hi).1.trans (Nat.le_add_right _ _)),
    (supportCoeffBound_4 _ _).trans ?_⟩
  calc ∑ i ∈ s, supportCoeff_2 (f i) ≤ s.card * 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi =>
        (hf i hi).2
    _ ≤ 2 ^ s.card * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    _ = 2 ^ (g + s.card) := by rw [pow_add, mul_comm]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.inlMemInr {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) : Bounded (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨(totalDegree_finsetProd _ _).trans ?_, (supportCoeffLeCard _ _).trans ?_⟩
  · exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
  · calc ∏ i ∈ s, supportCoeff_2 (f i) ≤ ∏ _i ∈ s, 2 ^ g := Finset.prod_le_prod fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [Finset.prod_const, ← pow_mul, mul_comm]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.det [Fintype τ] [DecidableEq τ]
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded g (M i j)) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  set n := Fintype.card τ
  have htermImpl (p : Equiv.Perm τ) : Bounded (n * g) (Equiv.Perm.sign p • ∏ i, M (p i) i) := by
    have hprodImpl := Bounded.inlMemInr Finset.univ (fun i => M (p i) i) fun i _ => hM _ _
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h
    · simpa [h] using hprodImpl
    · simpa [h] using hprodImpl.existsCharZeroIsAlgClosed
  rw [Matrix.det_apply]
  refine ⟨(totalDegree_finsetSum _ _).trans (Finset.sup_le fun p _ =>
    (htermImpl p).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))),
    (supportCoeffBound_4 _ _).trans ?_⟩
  calc ∑ p : Equiv.Perm τ, supportCoeff_2 (Equiv.Perm.sign p • ∏ i, M (p i) i)
      ≤ n.factorial * 2 ^ (n * g) :=
        (Finset.sum_le_card_nsmul _ _ _ fun p _ => (htermImpl p).2).trans_eq
          (by rw [Finset.card_univ, Fintype.card_perm, smul_eq_mul])
    _ ≤ 2 ^ (n * n) * 2 ^ (n * g) := by
        refine Nat.mul_le_mul_right _ ((Nat.factorial_le_pow n).trans ?_)
        rw [pow_mul]
        exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
    _ = 2 ^ (n * (g + n)) := by rw [← pow_add, mul_add, add_comm]

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.boundedDegreeSumAlgEquiv_5 (R : MvPolynomial (σ ⊕ τ) ℤ)
    (hR : Bounded g R) (a : σ →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  refine ⟨Finset.sup_le fun b hb => ?_,
    (supportCoeffBound_18 (e := a.sumElim) ?_ (sumAlgEquivEqCoeff R a)).trans hR.2⟩
  · have hmem : a.sumElim b ∈ R.support := by
      rw [mem_support_iff, ← sumAlgEquivEqCoeff]
      exact mem_support_iff.mp hb
    refine le_trans ?_ ((le_totalDegree hmem).trans hR.1)
    rw [Finsupp.sum_sumElim]
    exact Nat.le_add_left _ _
  · intro b b' h
    ext i
    simpa using DFunLike.congr_fun h (Sum.inr i)

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.optionEquivLeftInProof_5 (R : MvPolynomial (Option σ) ℤ)
    (hR : Bounded g R) : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1,
    (supportCoeffBound_18 (e := fun d => d.optionElim k) ?_
      fun d => optionEquivLeft_coeff_coeff (p := R) (m := k) (d := d)).trans hR.2⟩⟩
  · rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree R none).trans hR.1
  · intro d d' h
    ext i
    simpa using DFunLike.congr_fun h (some i)

theorem _root_.Arithmetic.V.EffectiveForm.Bounded.boundedDegree_131 (R : MvPolynomial (Option σ) ℤ)
    (hR : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R)) : Bounded (2 * g + 1) R := by
  rw [rEqRange_2 R (n := g + 1) (Nat.lt_succ_of_le hR.1)]
  have hX (k : ℕ) : supportCoeff_2 (MvPolynomial.X none ^ k : MvPolynomial (Option σ) ℤ) = 1 := by
    rw [X_pow_eq_monomial, supportCoeffLeNatAbs_2, Int.natAbs_one]
  constructor
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X_pow]
    have := (totalDegree_rename_le some _).trans (hR.2 k).1
    have := Finset.mem_range.mp hk
    omega
  · refine (supportCoeffBound_4 _ _).trans ?_
    calc ∑ k ∈ Finset.range (g + 1), supportCoeff_2
          (MvPolynomial.rename some ((optionEquivLeft ℤ σ R).coeff k) * MvPolynomial.X none ^ k)
        ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ =>
          (supportCoeffBound_8 _ _).trans (by rw [hX, mul_one]; exact ((hR.2 k).rename some).2)
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; ring_nf

theorem monoAevalIff : MvPolynomialBoundedDegreeCondition := fun _ _ _ _ _ _ =>
  ⟨fun h hP => hP.mono h, .aevalIff _, .X, fun _ => .C, .existsCharZeroIsAlgClosed, .add, .mul, .pow, .evalGt_2,
    fun hP f => hP.rename f, Bounded.supportLeTotalDegree, Bounded.aeval,
    fun s f hf => ⟨.mprInProof s f hf, .inlMemInr s f hf⟩, fun M hM => .det M hM,
    Bounded.boundedDegreeSumAlgEquiv_5, Bounded.optionEquivLeftInProof_5,
    Bounded.boundedDegree_131⟩

theorem _root_.Arithmetic.V.EffectiveForm.NatDegreeBoundedDegreeCondition.mono {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : NatDegreeBoundedDegreeCondition g q) (h : g ≤ g') : NatDegreeBoundedDegreeCondition g' q :=
  ⟨hq.1.trans h, fun k => (hq.2 k).mono h⟩

theorem _root_.Arithmetic.V.EffectiveForm.Exceptional.mono {F : Type} [CommRing F] {t : σ → F} {e e' : ℕ}
    (ht : Exceptional e t) (h : e ≤ e') : Exceptional e' t :=
  let ⟨H, hH, hb, hz⟩ := ht; ⟨H, hH, hb.mono h, hz⟩

theorem _root_.Arithmetic.V.EffectiveForm.AlgOfSize.mono {K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : AlgOfSize g y x) (h : g ≤ g') : AlgOfSize g' y x :=
  Exceptional.mono hx h

theorem _root_.Arithmetic.V.EffectiveForm.QuotOfSize.mono {K : Type} [CommRing K] {w : τ → K} {x : K}
    (hx : QuotOfSize g w x) (h : g ≤ g') : QuotOfSize g' w x :=
  let ⟨a, b, ha, hb, hNeInProof, he⟩ := hx; ⟨a, b, ha.mono h, hb.mono h, hNeInProof, he⟩

theorem _root_.Arithmetic.V.EffectiveForm.FieldCharZeroCharZeroQuotData.FamImpl.mono (E : FieldCharZeroCharZeroQuotData) {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : E.FamImpl g w) (h : g ≤ g') : E.FamImpl g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => (hw.2.2 l).mono h⟩

end ExplicitBounds.EffectiveFormSteps
