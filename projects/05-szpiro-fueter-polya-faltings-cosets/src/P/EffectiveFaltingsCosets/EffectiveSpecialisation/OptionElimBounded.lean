module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Bounded
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalPderiv

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveForm
open MvPolynomial

section Norm
variable {σ : Type}

def supportCoeff (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem supportCoeffEqCoeff_14 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)} (h : P.support ⊆ s) :
    supportCoeff P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

theorem supportCoeffBound_3 (P Q : MvPolynomial σ ℤ) : supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := by
  classical
  rw [supportCoeffEqCoeff_14 (s := P.support ∪ Q.support) support_add,
    supportCoeffEqCoeff_14 (P := P) Finset.subset_union_left,
    supportCoeffEqCoeff_14 (P := Q) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

theorem supportCoeffIdentity (P : MvPolynomial σ ℤ) : supportCoeff (-P) = supportCoeff P := by
  simp [supportCoeff, support_neg, Int.natAbs_neg]

theorem supportCoeffBound {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    supportCoeff (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_3 _ _).trans (Nat.add_le_add_left ih _)

theorem supportCoeffLeNatAbs (d : σ →₀ ℕ) (c : ℤ) : supportCoeff (monomial d c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [supportCoeff, hc]
  · simp [supportCoeff, support_monomial, hc]

theorem supportCoeffLeNatAbs_9 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    supportCoeff (monomial a c * Q) ≤ c.natAbs * supportCoeff Q := by
  classical
  have hs : (monomial a c * Q).support ⊆ Q.support.image (a + ·) := by
    intro m hm
    rw [MvPolynomial.mem_support_iff, coeff_monomial_mul'] at hm
    split_ifs at hm with ham
    · refine Finset.mem_image.2 ⟨m - a, ?_, add_tsub_cancel_of_le ham⟩
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    · exact absurd rfl hm
  rw [supportCoeffEqCoeff_14 hs, Finset.sum_image fun x _ y _ h => add_left_cancel h, supportCoeff,
    Finset.mul_sum]
  exact (Finset.sum_congr rfl fun b _ => by rw [coeff_monomial_mul, Int.natAbs_mul]).le

theorem supportCoeffBound_2 (P Q : MvPolynomial σ ℤ) : supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := by
  calc supportCoeff (P * Q) = supportCoeff (∑ a ∈ P.support, monomial a (P.coeff a) * Q) := by
        rw [← Finset.sum_mul, ← as_sum]
    _ ≤ ∑ a ∈ P.support, supportCoeff (monomial a (P.coeff a) * Q) := supportCoeffBound _ _
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * supportCoeff Q :=
        Finset.sum_le_sum fun a _ => supportCoeffLeNatAbs_9 _ _ _
    _ = supportCoeff P * supportCoeff Q := by rw [← Finset.sum_mul]; rfl

theorem supportCoeffBound_9 {τ : Type} (f : σ → τ) (P : MvPolynomial σ ℤ) :
    supportCoeff (rename f P) ≤ supportCoeff P := by
  calc supportCoeff (rename f P) = supportCoeff (∑ a ∈ P.support, monomial (a.mapDomain f) (P.coeff a)) := by
        conv_lhs => rw [as_sum P]
        rw [map_sum]
        simp only [rename_monomial]
    _ ≤ ∑ a ∈ P.support, supportCoeff (monomial (a.mapDomain f) (P.coeff a)) := supportCoeffBound _ _
    _ = supportCoeff P := Finset.sum_congr rfl fun a _ => supportCoeffLeNatAbs _ _

end Norm

section Bounded
variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

theorem boundedDegreeIffTotalDegree : Bounded g P ↔ P.totalDegree ≤ g ∧ supportCoeff P ≤ 2 ^ g := Iff.rfl

theorem Bounded.mono (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  ⟨by simp, by simp⟩

theorem boundedDegreeMvPolynomial_4 (c : ℤ) (hc : c.natAbs ≤ 2 ^ g) : Bounded g (C c : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_C c).le.trans (Nat.zero_le g), ?_⟩
  change supportCoeff _ ≤ _
  rw [C_apply, supportCoeffLeNatAbs]
  exact hc

theorem boundedDegreeMvPolynomial_2 (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]
  exact boundedDegreeMvPolynomial_4 1 (by simpa using Nat.one_le_two_pow)

theorem boundedDegreeMvPolynomial_8 (i : σ) (N : ℕ) : Bounded N (X i ^ N : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X_pow], ?_⟩
  change supportCoeff _ ≤ _
  rw [X_pow_eq_monomial, supportCoeffLeNatAbs]
  exact Nat.one_le_two_pow

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := by
  simpa using boundedDegreeMvPolynomial_8 i 1

theorem Bounded.existsCharZeroIsAlgClosed (hP : Bounded g P) : Bounded g (-P) := by
  rw [boundedDegreeIffTotalDegree] at hP ⊢
  rwa [totalDegree_neg, supportCoeffIdentity]

theorem Bounded.add (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) := by
  rw [boundedDegreeIffTotalDegree] at hP hQ ⊢
  refine ⟨(totalDegree_add P Q).trans
    (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  calc supportCoeff (P + Q) ≤ supportCoeff P + supportCoeff Q := supportCoeffBound_3 P Q
    _ ≤ 2 ^ g + 2 ^ g := Nat.add_le_add hP.2 hQ.2
    _ = 2 ^ (g + 1) := by rw [pow_succ, mul_two]

theorem Bounded.intermediateFieldGt (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact hP.add hQ.existsCharZeroIsAlgClosed

theorem Bounded.mul (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) := by
  rw [boundedDegreeIffTotalDegree] at hP hQ ⊢
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  calc supportCoeff (P * Q) ≤ supportCoeff P * supportCoeff Q := supportCoeffBound_2 P Q
    _ ≤ 2 ^ g * 2 ^ g' := Nat.mul_le_mul hP.2 hQ.2
    _ = 2 ^ (g + g') := (pow_add 2 g g').symm

theorem Bounded.mprInProof {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded g (f i)) : Bounded (g + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPolynomial_3 g
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, ← add_assoc]
    exact ((h i (Finset.mem_insert_self i s)).mono (Nat.le_add_right g s.card)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded.inlMemInr {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded g (f i)) : Bounded (s.card * g) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPolynomial_2 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
      Nat.add_comm (s.card * g) g]
    exact (h i (Finset.mem_insert_self i s)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bounded.rename {τ : Type} (f : σ → τ) (hP : Bounded g P) :
    Bounded g (MvPolynomial.rename f P) := by
  rw [boundedDegreeIffTotalDegree] at hP ⊢
  exact ⟨(totalDegree_rename_le f P).trans hP.1, (supportCoeffBound_9 f P).trans hP.2⟩

theorem Bounded.evalGt_2 (i : σ) (hP : Bounded g P) :
    Bounded (2 * g) (MvPolynomial.pderiv i P) := by
  classical
  obtain ⟨hdegImpl, hsum⟩ := hP
  have hHfDim : MvPolynomial.pderiv i P =
      ∑ a ∈ P.support, monomial (a - Finsupp.single i 1) (P.coeff a * a i) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
    simp only [pderiv_monomial]
  have hFinsuppIdentity_12 : ∀ a ∈ P.support, Finsupp.degree a ≤ g :=
    fun a ha => (le_totalDegree ha).trans hdegImpl
  rw [hHfDim]
  refine ⟨totalDegree_finsetSum_le fun a ha => ?_, ?_⟩
  · refine (totalDegree_monomial_le _ _).trans ((Finsupp.degree_mono tsub_le_self).trans ?_)
    exact (hFinsuppIdentity_12 a ha).trans (Nat.le_mul_of_pos_left g two_pos)
  · refine (supportCoeffBound _ _).trans ?_
    simp only [supportCoeffLeNatAbs, Int.natAbs_mul, Int.natAbs_natCast]
    calc ∑ a ∈ P.support, (P.coeff a).natAbs * a i ≤ ∑ a ∈ P.support, (P.coeff a).natAbs * g :=
          Finset.sum_le_sum fun a ha =>
            Nat.mul_le_mul_left _ ((Finsupp.le_degree i a).trans (hFinsuppIdentity_12 a ha))
      _ = supportCoeff P * g := by rw [supportCoeff, Finset.sum_mul]
      _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul hsum Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

theorem Bounded.det {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded g (M i j)) : Bounded (Fintype.card n * (g + Fintype.card n)) M.det := by
  classical
  set N := Fintype.card n with hN
  have hprodImpl : ∀ τ : Equiv.Perm n, Bounded (N * g) (∏ i, M (τ i) i) := fun τ => by
    simpa using Bounded.inlMemInr Finset.univ (fun i => M (τ i) i) fun i _ => h _ _
  have htermImpl : ∀ τ : Equiv.Perm n,
      Bounded (N * g) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := fun τ => by
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hs | hs <;> rw [hs]
    · simpa using hprodImpl τ
    · simpa [Units.neg_smul] using (hprodImpl τ).existsCharZeroIsAlgClosed
  have hfac : N.factorial ≤ 2 ^ (N * N) :=
    calc N.factorial ≤ N ^ N := Nat.factorial_le_pow _
      _ ≤ (2 ^ N) ^ N := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2 ^ (N * N) := by rw [← pow_mul]
  rw [Matrix.det_apply]
  refine ⟨totalDegree_finsetSum_le fun τ _ => ?_, ?_⟩
  · exact (htermImpl τ).1.trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  · refine (supportCoeffBound _ _).trans ?_
    calc _ ≤ ∑ sumLeSum : Equiv.Perm n, 2 ^ (N * g) := Finset.sum_le_sum fun τ _ => (htermImpl τ).2
      _ = N.factorial * 2 ^ (N * g) := by simp [hN, Fintype.card_perm]
      _ ≤ 2 ^ (N * N) * 2 ^ (N * g) := Nat.mul_le_mul_right _ hfac
      _ = 2 ^ (N * (g + N)) := by rw [← pow_add, mul_add, add_comm]

theorem Bounded.optionEquivLeftEqCoeff {R : MvPolynomial (Option σ) ℤ} (hR : Bounded g R)
    (k : ℕ) : Bounded g ((optionEquivLeft ℤ σ R).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le (p := R) (i := k)).trans hR.1, ?_⟩
  set CardMonoCondition := (optionEquivLeft ℤ σ R).coeff k
  have hinj : Function.Injective fun d : σ →₀ ℕ => d.optionElim k :=
    Function.LeftInverse.injective (g := Finsupp.some) fun d => Finsupp.some_optionElim k d
  calc ∑ d ∈ CardMonoCondition.support, (CardMonoCondition.coeff d).natAbs
        = ∑ d ∈ CardMonoCondition.support, (R.coeff (d.optionElim k)).natAbs :=
          Finset.sum_congr rfl fun d _ => by rw [optionEquivLeft_coeff_coeff]
    _ = ∑ e ∈ CardMonoCondition.support.image fun d => d.optionElim k, (R.coeff e).natAbs :=
          (Finset.sum_image (f := fun e => (R.coeff e).natAbs) fun a _ b _ hab => hinj hab).symm
    _ ≤ ∑ e ∈ R.support, (R.coeff e).natAbs := by
          refine Finset.sum_le_sum_of_subset fun e he => ?_
          obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
          rw [MvPolynomial.mem_support_iff, ← optionEquivLeft_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hd
    _ ≤ 2 ^ g := hR.2

theorem Bounded.totalDegreeEqAeval_5 {F : Type} [Field F] [CharZero F] {x : σ → F}
    (hP : Bounded g P) (h0 : P ≠ 0) (hx : aeval x P = 0) (hg : g * (g + 1) ≤ g') :
    ∃ (H : MvPolynomial σ ℤ) (s : σ), Bounded g' H ∧ aeval x H = 0 ∧
      aeval x (MvPolynomial.pderiv s H) ≠ 0 := by
  obtain ⟨H, s, hd, hc, hH, hs⟩ :=
    Corollaries.GeneratedCotangent.EffectiveFormImpl.CoeTsubVarsCTheory.totalDegreeEqAeval_5 x h0 hP.1 hP.2 hx
  refine ⟨H, s, ⟨hd.trans ((Nat.le_mul_of_pos_right g g.succ_pos).trans hg), hc.trans ?_⟩, hH,
    hs⟩
  calc 2 ^ g * g ^ g ≤ 2 ^ g * 2 ^ (g * g) := by
        rw [pow_mul]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le g)
    _ = 2 ^ (g * (g + 1)) := by rw [← pow_add]; congr 1; ring
    _ ≤ 2 ^ g' := Nat.pow_le_pow_right two_pos hg

end Bounded

section Mono
variable {g g' : ℕ}

theorem Exceptional.mono {σ F : Type} [CommRing F] {t : σ → F} (h : g ≤ g')
    (ht : Exceptional g t) : Exceptional g' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, hb.mono h, hz⟩

theorem AlgOfSize.mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x :=
  Exceptional.mono h hx

theorem QuotOfSize.mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} (h : g ≤ g')
    (hx : QuotOfSize g w x) : QuotOfSize g' w x := by
  obtain ⟨p, q, hp, hq, hNeInProof, heq⟩ := hx
  exact ⟨p, q, hp.mono h, hq.mono h, hNeInProof, heq⟩

end Mono

end Arithmetic.V.EffectiveForm
