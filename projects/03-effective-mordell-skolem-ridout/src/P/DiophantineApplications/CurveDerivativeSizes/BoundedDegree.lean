module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded

@[expose] public section

namespace Corollaries.Curves

open MvPolynomial Arithmetic.V.EffectiveForm

variable {σ τ : Type}

private def l1InProof (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem boundedDegreeIffTotalDegree {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded g P ↔ P.totalDegree ≤ g ∧ l1InProof P ≤ 2 ^ g := Iff.rfl

private theorem sumBound_85 {α β : Type*} {s : Finset β} {t : Finset α} (φ : β → α)
    (hφ : Set.InjOn φ s) (hst : ∀ b ∈ s, φ b ∈ t) (h : α → ℕ) :
    ∑ b ∈ s, h (φ b) ≤ ∑ a ∈ t, h a := by
  classical
  rw [← Finset.sum_image hφ]
  exact Finset.sum_le_sum_of_subset fun a ha => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 ha
    exact hst b hb

private theorem coeffIdentity_7 (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : l1InProof P = ∑ a ∈ S, (P.coeff a).natAbs := by
  refine Finset.sum_subset h fun a _ ha => ?_
  have : P.coeff a = 0 := by simpa using ha
  simp [this]

private theorem supportIdentity_4 (P : MvPolynomial σ ℤ) : l1InProof (-P) = l1InProof P := by
  simp [l1InProof, support_neg]

private theorem supportBound (P Q : MvPolynomial σ ℤ) :
    l1InProof (P + Q) ≤ l1InProof P + l1InProof Q := by
  classical
  rw [coeffIdentity_7 (P + Q) support_add,
    coeffIdentity_7 P Finset.subset_union_left,
    coeffIdentity_7 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem supportBound_2 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1InProof (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof (f i) := by
  classical
  refine Finset.induction_on s (by simp [l1InProof]) ?_
  intro j s hj ih
  rw [Finset.sum_insert hj, Finset.sum_insert hj]
  exact (supportBound _ _).trans (Nat.add_le_add_left ih _)

private theorem monomialEqNatAbs (s : σ →₀ ℕ) (c : ℤ) : l1InProof (monomial s c) ≤ c.natAbs := by
  classical
  rw [coeffIdentity_7 _ support_monomial_subset]
  simp

private theorem mvPolynomialLeNatAbs_3 (m : ℤ) : l1InProof (C m : MvPolynomial σ ℤ) ≤ m.natAbs := by
  rw [C_apply]; exact monomialEqNatAbs _ _

private theorem mvPolynomialLeOne_12 : l1InProof (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [← C_1]; exact mvPolynomialLeNatAbs_3 1

private theorem mulBoundInProof_41 (P Q : MvPolynomial σ ℤ) :
    l1InProof (P * Q) ≤ l1InProof P * l1InProof Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  rw [h]
  calc _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
        refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
        refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
        exact (monomialEqNatAbs _ _).trans (Int.natAbs_mul _ _).le
    _ = l1InProof P * l1InProof Q := by rw [l1InProof, l1InProof, Finset.sum_mul_sum]

private theorem prodBound_4 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1InProof (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1InProof (f i) := by
  classical
  refine Finset.induction_on s (by simpa using mvPolynomialLeOne_12) ?_
  intro j s hj ih
  rw [Finset.prod_insert hj, Finset.prod_insert hj]
  exact (mulBoundInProof_41 _ _).trans (Nat.mul_le_mul_left _ ih)

private theorem powBoundInProof_294 (P : MvPolynomial σ ℤ) (k : ℕ) :
    l1InProof (P ^ k) ≤ l1InProof P ^ k := by
  induction k with
  | zero => simpa using mvPolynomialLeOne_12
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (mulBoundInProof_41 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem degreeBoundInProof (a : σ →₀ ℕ) (i : σ) : a i ≤ a.sum fun _ e => e := by
  have hle : Finsupp.single i (a i) ≤ a := Finsupp.single_le_iff.2 le_rfl
  conv_rhs => rw [← tsub_add_cancel_of_le hle]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
  exact Nat.le_add_left _ _

private theorem boundedDegree {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  boundedDegreeIffTotalDegree.2 ⟨(totalDegree_X i).le,
    (monomialEqNatAbs (Finsupp.single i 1) 1).trans (by norm_num)⟩

private theorem boundedDegreeMvPolynomial_4 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Bounded g (C m : MvPolynomial σ ℤ) :=
  boundedDegreeIffTotalDegree.2 ⟨by rw [totalDegree_C]; exact Nat.zero_le g, (mvPolynomialLeNatAbs_3 m).trans hm⟩

private theorem boundedDegree_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) : Bounded g (-P) :=
  boundedDegreeIffTotalDegree.2 ⟨by rw [totalDegree_neg]; exact hP.1, by rw [supportIdentity_4]; exact hP.2⟩

private theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g Q) :
    Bounded (g + 1) (P + Q) := by
  refine boundedDegreeIffTotalDegree.2 ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g))
    (hQ.1.trans (Nat.le_succ g))), (supportBound P Q).trans ?_⟩
  have h1 := hP.2
  have h2 := hQ.2
  rw [pow_succ]
  change l1InProof P ≤ 2 ^ g at h1
  change l1InProof Q ≤ 2 ^ g at h2
  omega

private theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) :=
  boundedDegreeIffTotalDegree.2 ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (mulBoundInProof_41 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) :
    Bounded (k * g) (P ^ k) :=
  boundedDegreeIffTotalDegree.2 ⟨(totalDegree_pow P k).trans (Nat.mul_le_mul_left k hP.1),
    (powBoundInProof_294 P k).trans
      ((Nat.pow_le_pow_left hP.2 k).trans (by rw [mul_comm k g, pow_mul]))⟩

private theorem pderivEqSupport (P : MvPolynomial σ ℤ) (i : σ) : pderiv i P =
    ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * (a i : ℤ)) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp only [pderiv_monomial]

private theorem monomialLeTotalDegree (P : MvPolynomial σ ℤ) (i : σ) (a : σ →₀ ℕ)
    (ha : a ∈ P.support) :
    (monomial (a - Finsupp.single i 1) (P.coeff a * (a i : ℤ))).totalDegree ≤ P.totalDegree := by
  by_cases hi : a i = 0
  · simp [hi]
  · refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
    have hle : Finsupp.single i 1 ≤ a := Finsupp.single_le_iff.2 (by omega)
    conv_rhs => rw [← tsub_add_cancel_of_le hle]
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _

private theorem boundedDegreeMvPolynomial_5 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) := by
  rw [pderivEqSupport]
  refine boundedDegreeIffTotalDegree.2 ⟨totalDegree_finsetSum_le fun a ha =>
    (monomialLeTotalDegree P i a ha).trans (hP.1.trans (by omega)), ?_⟩
  calc _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g := by
        refine (supportBound_2 _ _).trans (Finset.sum_le_sum fun a ha =>
          (monomialEqNatAbs _ _).trans ?_)
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ ((degreeBoundInProof a i).trans ((le_totalDegree ha).trans hP.1))
    _ = l1InProof P * g := by rw [l1InProof, Finset.sum_mul]
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hP.2 Nat.lt_two_pow_self.le
    _ = 2 ^ (2 * g) := by rw [two_mul, pow_add]

private theorem boundedDegreeRename {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (f : σ → τ) :
    Bounded g (rename f P) := by
  refine boundedDegreeIffTotalDegree.2 ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  have h : rename f P = ∑ a ∈ P.support, monomial (Finsupp.mapDomain f a) (P.coeff a) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [rename_monomial]
  rw [h]
  exact ((supportBound_2 _ _).trans
    (Finset.sum_le_sum fun a _ => monomialEqNatAbs _ _)).trans hP.2

private theorem supportLeTotalDegree {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) :
    P.support.card ≤ 2 ^ g := by
  refine le_trans ?_ hP.2
  rw [Finset.card_eq_sum_ones]
  exact Finset.sum_le_sum fun a ha => Int.natAbs_pos.2 (mem_support_iff.1 ha)
private theorem boundedDegreeMemSupport_3 {g g' : ℕ} (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded g' (f i))
    (a : σ →₀ ℕ) (ha : (∑ i ∈ a.support, a i) ≤ g) :
    Bounded (g * g') (∏ i ∈ a.support, f i ^ a i) := by
  refine boundedDegreeIffTotalDegree.2 ⟨(totalDegree_finsetProd _ _).trans ?_, (prodBound_4 _ _).trans ?_⟩
  · calc ∑ i ∈ a.support, (f i ^ a i).totalDegree ≤ ∑ i ∈ a.support, a i * g' :=
          Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i).1)
      _ = (∑ i ∈ a.support, a i) * g' := (Finset.sum_mul _ _ _).symm
      _ ≤ g * g' := Nat.mul_le_mul_right _ ha
  · calc ∏ i ∈ a.support, l1InProof (f i ^ a i) ≤ ∏ i ∈ a.support, 2 ^ (g' * a i) :=
          Finset.prod_le_prod fun i _ => (powBoundInProof_294 _ _).trans
            ((Nat.pow_le_pow_left (hf i).2 _).trans (by rw [pow_mul]))
      _ = 2 ^ (g' * ∑ i ∈ a.support, a i) := by rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
      _ ≤ 2 ^ (g * g') := Nat.pow_le_pow_right two_pos
          ((Nat.mul_comm _ _).trans_le (Nat.mul_le_mul_right _ ha))

private theorem aevalLeSupportCoeff {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded g' (f i)) : Bounded (g + g * g') (aeval f P) := by
  have h : aeval f P = ∑ a ∈ P.support, C (P.coeff a) * ∏ i ∈ a.support, f i ^ a i := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [aeval_monomial, Finsupp.prod, algebraMap_eq]
  have htermImpl : ∀ a ∈ P.support, Bounded (g * g') (∏ i ∈ a.support, f i ^ a i) := fun a ha =>
    boundedDegreeMemSupport_3 f hf a ((le_totalDegree ha).trans hP.1)
  rw [h]
  refine boundedDegreeIffTotalDegree.2 ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (htermImpl a ha).1.trans (Nat.le_add_left _ _)
  · calc _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * 2 ^ (g * g') :=
          (supportBound_2 _ _).trans (Finset.sum_le_sum fun a ha =>
            (mulBoundInProof_41 _ _).trans (Nat.mul_le_mul (mvPolynomialLeNatAbs_3 _) (htermImpl a ha).2))
      _ = l1InProof P * 2 ^ (g * g') := by rw [l1InProof, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ (g * g') := Nat.mul_le_mul_right _ hP.2
      _ = 2 ^ (g + g * g') := (pow_add _ _ _).symm

private theorem boundedDegreeMembership_5 {ι : Type*} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i) := by
  refine ⟨boundedDegreeIffTotalDegree.2 ⟨totalDegree_finsetSum_le fun i hi =>
    (hf i hi).1.trans (Nat.le_add_right _ _), ?_⟩, boundedDegreeIffTotalDegree.2 ⟨?_, ?_⟩⟩
  · calc l1InProof (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof (f i) := supportBound_2 _ _
      _ ≤ s.card • 2 ^ g := Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).2
      _ ≤ 2 ^ s.card * 2 ^ g := by
          rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (g + s.card) := by rw [← pow_add, Nat.add_comm]
  · calc (∏ i ∈ s, f i).totalDegree ≤ ∑ i ∈ s, (f i).totalDegree := totalDegree_finsetProd _ _
      _ ≤ s.card • g := Finset.sum_le_card_nsmul _ _ _ fun i hi => (hf i hi).1
      _ = s.card * g := smul_eq_mul _ _
  · calc l1InProof (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1InProof (f i) := prodBound_4 _ _
      _ ≤ (2 ^ g) ^ s.card := Finset.prod_le_pow_card _ _ _ fun i hi => (hf i hi).2
      _ = 2 ^ (s.card * g) := by rw [← pow_mul, Nat.mul_comm]

private theorem boundedDegreeCard {ι : Type} [Fintype ι] [DecidableEq ι] {g : ℕ}
    (M : Matrix ι ι (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded g (M i j)) :
    Bounded (Fintype.card ι * (g + Fintype.card ι)) M.det := by
  have hLtInProof_10 : ∀ e : Equiv.Perm ι,
      ((Equiv.Perm.sign e : ℤ) : MvPolynomial σ ℤ) = C (Equiv.Perm.sign e : ℤ) := fun e => by
    rw [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]
  have hprodImpl : ∀ e : Equiv.Perm ι, Bounded (Fintype.card ι * g) (∏ i, M (e i) i) := fun e => by
    have := (boundedDegreeMembership_5 Finset.univ (fun i => M (e i) i) (fun i _ => hM _ _)).2
    rwa [Finset.card_univ] at this
  rw [Matrix.det_apply']
  refine boundedDegreeIffTotalDegree.2 ⟨totalDegree_finsetSum_le fun e _ => ?_, ?_⟩
  · rw [hLtInProof_10]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact (hprodImpl e).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · calc _ ≤ ∑ _e : Equiv.Perm ι, 2 ^ (Fintype.card ι * g) :=
          (supportBound_2 _ _).trans (Finset.sum_le_sum fun e _ => by
            rw [hLtInProof_10]
            refine (mulBoundInProof_41 _ _).trans ?_
            have h1 := mvPolynomialLeNatAbs_3 (σ := σ) (Equiv.Perm.sign e : ℤ)
            rw [Int.units_natAbs] at h1
            calc _ ≤ 1 * 2 ^ (Fintype.card ι * g) := Nat.mul_le_mul h1 (hprodImpl e).2
              _ = _ := Nat.one_mul _)
      _ = (Fintype.card ι).factorial * 2 ^ (Fintype.card ι * g) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]
      _ ≤ 2 ^ (Fintype.card ι * Fintype.card ι) * 2 ^ (Fintype.card ι * g) :=
          Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (by
            rw [pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _))
      _ = 2 ^ (Fintype.card ι * (g + Fintype.card ι)) := by rw [← pow_add]; congr 1; ring
private theorem sumAlgEquivEqCoeff (R : MvPolynomial (σ ⊕ τ) ℤ) (a : σ →₀ ℕ) (b : τ →₀ ℕ) :
    ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b = R.coeff (a.sumElim b) := by
  have h : ((sumAlgEquiv ℤ σ τ R).coeff a).coeff b =
      R.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (a, b)) := by
    simp [sumAlgEquiv, AddMonoidAlgebra.curryAlgEquiv, AddMonoidAlgebra.curryRingEquiv,
      AddMonoidAlgebra.curryAddEquiv]
  rw [h, Finsupp.sumFinsuppAddEquivProdFinsupp_symm_apply]

private theorem boundedDegreeSumAlgEquiv {g : ℕ} {R : MvPolynomial (σ ⊕ τ) ℤ} (hR : Bounded g R)
    (a : σ →₀ ℕ) : Bounded g ((sumAlgEquiv ℤ σ τ R).coeff a) := by
  have hmem : ∀ b ∈ ((sumAlgEquiv ℤ σ τ R).coeff a).support, a.sumElim b ∈ R.support := fun b hb =>
    mem_support_iff.2 (by rw [← sumAlgEquivEqCoeff]; exact mem_support_iff.1 hb)
  refine boundedDegreeIffTotalDegree.2 ⟨?_, ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun b hb => ?_
    have h1 : (a.sumElim b).sum (fun _ e => e) = (a.sum fun _ e => e) + b.sum fun _ e => e :=
      Finsupp.sum_sumElim _ _ _
    have h2 := le_totalDegree (hmem b hb)
    have h3 := hR.1
    omega
  · calc l1InProof ((sumAlgEquiv ℤ σ τ R).coeff a)
        = ∑ b ∈ ((sumAlgEquiv ℤ σ τ R).coeff a).support, (R.coeff (a.sumElim b)).natAbs := by
          simp only [l1InProof, sumAlgEquivEqCoeff]
      _ ≤ l1InProof R := sumBound_85 (fun b => a.sumElim b)
          (fun b _ b' _ h => Finsupp.ext fun x => by
            simpa using DFunLike.congr_fun h (Sum.inr x)) hmem fun m => (R.coeff m).natAbs
      _ ≤ 2 ^ g := hR.2

private theorem optionEquivLeftInProof {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : Bounded g R) : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R) := by
  refine ⟨?_, fun k => boundedDegreeIffTotalDegree.2
    ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ R k).trans hR.1, ?_⟩⟩
  · rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree R none).trans hR.1
  · calc l1InProof ((optionEquivLeft ℤ σ R).coeff k)
        = ∑ d ∈ ((optionEquivLeft ℤ σ R).coeff k).support, (R.coeff (d.optionElim k)).natAbs := by
          simp only [l1InProof, optionEquivLeft_coeff_coeff]
      _ ≤ l1InProof R := sumBound_85 (fun d : σ →₀ ℕ => d.optionElim k)
          (fun d _ d' _ h => by simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h)
          (fun d hd => mem_support_iff.2 (by
            rw [← optionEquivLeft_coeff_coeff]; exact mem_support_iff.1 hd))
          fun m => (R.coeff m).natAbs
      _ ≤ 2 ^ g := hR.2

private theorem boundedDegree_16 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R)) : Bounded (2 * g + 1) R := by
  have hcoeff : ∀ m, R.coeff m = ((optionEquivLeft ℤ σ R).coeff (m none)).coeff m.some :=
      fun m => by
    rw [optionEquivLeft_coeff_coeff, Finsupp.optionElim_some]
  have hmem : ∀ m ∈ R.support,
      m none ≤ g ∧ m.some ∈ ((optionEquivLeft ℤ σ R).coeff (m none)).support := by
    intro m hm
    have h := mem_support_iff.1 hm
    rw [hcoeff] at h
    exact ⟨(Polynomial.le_natDegree_of_ne_zero fun h0 => h (by simp [h0])).trans hR.1,
      mem_support_iff.2 h⟩
  refine boundedDegreeIffTotalDegree.2 ⟨?_, ?_⟩
  · unfold totalDegree
    refine Finset.sup_le fun m hm => ?_
    obtain ⟨h1, h2⟩ := hmem m hm
    have h3 := le_totalDegree h2
    have h4 := (hR.2 (m none)).1
    have h5 : m.sum (fun _ e => e) = m none + m.some.sum fun _ e => e :=
      Finsupp.sum_option_index _ _ (fun _ => rfl) (fun _ _ _ => rfl)
    omega
  · have hSLeUniv : ∀ k, ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs ≤
        l1InProof ((optionEquivLeft ℤ σ R).coeff k) := by
      intro k
      have hc : ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs =
          ∑ m ∈ R.support with m none = k,
            (((optionEquivLeft ℤ σ R).coeff k).coeff m.some).natAbs :=
        Finset.sum_congr rfl fun m hm => by rw [hcoeff, (Finset.mem_filter.1 hm).2]
      rw [hc]
      refine sumBound_85 (fun m : Option σ →₀ ℕ => m.some) ?_ ?_
        (fun d : σ →₀ ℕ => (((optionEquivLeft ℤ σ R).coeff k).coeff d).natAbs)
      · intro m hm m' hm' h
        have hk := (Finset.mem_filter.1 hm).2
        have hk' := (Finset.mem_filter.1 hm').2
        have h' : m.some = m'.some := h
        calc m = m.some.optionElim (m none) := (Finsupp.optionElim_some m).symm
          _ = m'.some.optionElim (m' none) := by rw [h', hk, hk']
          _ = m' := Finsupp.optionElim_some m'
      · intro m hm
        obtain ⟨hm1, hk⟩ := Finset.mem_filter.1 hm
        rw [← hk]
        exact (hmem m hm1).2
    have hsplit : l1InProof R =
        ∑ k ∈ Finset.range (g + 1), ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs :=
      (Finset.sum_fiberwise_of_maps_to (s := R.support) (t := Finset.range (g + 1))
        (g := fun m : Option σ →₀ ℕ => m none) (f := fun m => (R.coeff m).natAbs)
        (fun m hm => Finset.mem_range.2 (by have := (hmem m hm).1; omega))).symm
    calc l1InProof R
        = ∑ k ∈ Finset.range (g + 1), ∑ m ∈ R.support with m none = k, (R.coeff m).natAbs := hsplit
      _ ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g :=
          Finset.sum_le_sum fun k _ => (hSLeUniv k).trans (hR.2 k).2
      _ = (g + 1) * 2 ^ g := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
      _ ≤ 2 ^ (g + 1) * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g + 1) := by rw [← pow_add]; congr 1; omega

theorem boundedDegree_50 : MvPolynomialBoundedDegreeCondition := by
  intro σ τ g g' P Q
  refine ⟨fun h hP => boundedDegree h hP, boundedDegreeIffTotalDegree.2 ⟨by simp, by simp [l1InProof]⟩,
    fun i => boundedDegreeMvPolynomial i, fun m hm => boundedDegreeMvPolynomial_4 m hm, fun hP => boundedDegree_5 hP,
    fun hP hQ => boundedDegree_6 hP hQ, fun hP hQ => boundedDegree_3 hP hQ, fun hP k => boundedDegree_4 hP k,
    fun hP i => boundedDegreeMvPolynomial_5 hP i, fun hP f => boundedDegreeRename hP f, fun hP => supportLeTotalDegree hP,
    fun hP f hf => aevalLeSupportCoeff hP f hf, fun s f hf => boundedDegreeMembership_5 s f hf, ?_,
    fun R hR a => boundedDegreeSumAlgEquiv hR a, fun R hR => optionEquivLeftInProof hR,
    fun R hR => boundedDegree_16 hR⟩
  intro _ _ M hM
  exact boundedDegreeCard M hM

end Corollaries.Curves
