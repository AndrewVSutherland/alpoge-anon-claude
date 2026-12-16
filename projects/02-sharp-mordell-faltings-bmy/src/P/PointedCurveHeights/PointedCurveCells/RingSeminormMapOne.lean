import P.PointedCurveHeights.PointedCurveCells.CellsTrunc

noncomputable section

open MvPolynomial Arithmetic.V.EffectiveForm

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells

private def sumInProof_15 {σ : Type} (m : σ →₀ ℕ) : ℕ := m.sum fun _ e => e

private lemma sumIdentity_741 {σ : Type} (a b : σ →₀ ℕ) : sumInProof_15 (a + b) = sumInProof_15 a + sumInProof_15 b :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

private lemma sumIdentity_621 {σ : Type} (m : Option σ →₀ ℕ) : sumInProof_15 m = m none + sumInProof_15 m.some :=
  Finsupp.sum_option_index m _ (fun _ => rfl) (fun _ _ _ => rfl)

private def expBound {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ P.support, (P.coeff m).natAbs * c ^ sumInProof_15 m

private lemma expBoundEqCoeff {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ S) : expBound c P = ∑ m ∈ S, (P.coeff m).natAbs * c ^ sumInProof_15 m := by
  unfold expBound
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

private lemma expBoundBound_4 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    expBound c (P + Q) ≤ expBound c P + expBound c Q := by
  classical
  rw [expBoundEqCoeff c (P + Q) (support_add (p := P) (q := Q)),
    expBoundEqCoeff c P Finset.subset_union_left, expBoundEqCoeff c Q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp, ← add_mul]
  exact Nat.mul_le_mul_right _ (Int.natAbs_add_le _ _)

private lemma expBoundEqZero {σ : Type} (c : ℕ) : expBound c (0 : MvPolynomial σ ℤ) = 0 := by
  simp [expBound]

private lemma expBoundBound_2 {σ ι : Type} (c : ℕ) (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    expBound c (∑ i ∈ s, f i) ≤ ∑ i ∈ s, expBound c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [expBoundEqZero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (expBoundBound_4 c _ _).trans (Nat.add_le_add_left ih _)

private lemma expBoundEqNatAbs {σ : Type} (c : ℕ) (m : σ →₀ ℕ) (a : ℤ) :
    expBound c (monomial m a) = a.natAbs * c ^ sumInProof_15 m := by
  classical
  rw [expBoundEqCoeff c _ support_monomial_subset]
  simp

private lemma finsuppIdentity_38 {σ : Type} (c : ℕ) (P : MvPolynomial σ ℤ) : expBound c (-P) = expBound c P := by
  simp [expBound]

private lemma expBoundBound_3 {σ : Type} (c : ℕ) (P Q : MvPolynomial σ ℤ) :
    expBound c (P * Q) ≤ expBound c P * expBound c Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (expBoundBound_2 c _ _).trans ?_
  rw [expBound, expBound, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (expBoundBound_2 c _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, expBoundEqNatAbs, sumIdentity_741, Int.natAbs_mul, pow_add]
  exact le_of_eq (by ring)

section Seminorm

variable {R σ : Type} [CommRing R] (γ : σ → R)

private def mvPolynomialAeval_59 (a : R) : Set ℕ := {n | ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ expBound 2 P ≤ n}

private lemma sInfLeExpBound {a : R} {P : MvPolynomial σ ℤ} (h : aeval γ P = a) :
    sInf (mvPolynomialAeval_59 γ a) ≤ expBound 2 P :=
  Nat.sInf_le ⟨P, h, le_rfl⟩

private lemma aevalEqExpBound (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ∃ P : MvPolynomial σ ℤ, aeval γ P = a ∧ expBound 2 P ≤ sInf (mvPolynomialAeval_59 γ a) := by
  obtain ⟨P, hP⟩ := hγ a
  exact Nat.sInf_mem (s := mvPolynomialAeval_59 γ a) ⟨_, P, hP, le_rfl⟩

private lemma sInfBound (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    sInf (mvPolynomialAeval_59 γ (-a)) ≤ sInf (mvPolynomialAeval_59 γ a) := by
  obtain ⟨P, hP, hw⟩ := aevalEqExpBound γ hγ a
  refine (sInfLeExpBound γ (P := -P) (by rw [map_neg, hP])).trans ?_
  rwa [finsuppIdentity_38]

private def ringSeminorm (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) : RingSeminorm R where
  toFun a := ((sInf (mvPolynomialAeval_59 γ a) : ℕ) : ℝ)
  map_zero' := by
    have h := sInfLeExpBound γ (P := 0) (map_zero _)
    rw [expBoundEqZero] at h
    simp [Nat.le_zero.mp h]
  add_le' a b := by
    obtain ⟨P, hP, hwP⟩ := aevalEqExpBound γ hγ a
    obtain ⟨Q, hQ, hSubalgebraEqLog⟩ := aevalEqExpBound γ hγ b
    have h := sInfLeExpBound γ (P := P + Q) (by rw [map_add, hP, hQ])
    exact_mod_cast h.trans ((expBoundBound_4 2 P Q).trans (Nat.add_le_add hwP hSubalgebraEqLog))
  neg' a := by
    have h := sInfBound γ hγ (-a)
    rw [neg_neg] at h
    exact_mod_cast le_antisymm (sInfBound γ hγ a) h
  mul_le' a b := by
    obtain ⟨P, hP, hwP⟩ := aevalEqExpBound γ hγ a
    obtain ⟨Q, hQ, hSubalgebraEqLog⟩ := aevalEqExpBound γ hγ b
    have h := sInfLeExpBound γ (P := P * Q) (by rw [map_mul, hP, hQ])
    exact_mod_cast h.trans ((expBoundBound_3 2 P Q).trans (Nat.mul_le_mul hwP hSubalgebraEqLog))

private lemma ringSeminormEqSInf (hγ : Function.Surjective (aeval γ : MvPolynomial σ ℤ → R)) (a : R) :
    ringSeminorm γ hγ a = ((sInf (mvPolynomialAeval_59 γ a) : ℕ) : ℝ) := rfl

end Seminorm

private lemma boundedDegree_134 {σ : Type} {P : MvPolynomial σ ℤ} {s : ℕ} (h : expBound 2 P ≤ 2 ^ s) :
    Bounded s P := by
  refine ⟨Finset.sup_le fun m hm => ?_, ?_⟩
  · have hc : 1 ≤ (P.coeff m).natAbs := Int.natAbs_pos.mpr (mem_support_iff.mp hm)
    have hm' : 2 ^ sumInProof_15 m ≤ 2 ^ s :=
      calc 2 ^ sumInProof_15 m ≤ (P.coeff m).natAbs * 2 ^ sumInProof_15 m := Nat.le_mul_of_pos_left _ hc
        _ ≤ expBound 2 P := Finset.single_le_sum (f := fun m => (P.coeff m).natAbs * 2 ^ sumInProof_15 m)
            (fun _ _ => Nat.zero_le _) hm
        _ ≤ 2 ^ s := h
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hm'
  · refine le_trans (Finset.sum_le_sum fun m _ => ?_) h
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

private lemma prodIdentity_162 {R σ : Type} [CommRing R] (x : σ → R) (t : R) (m : Option σ →₀ ℕ) :
    (m.prod fun o e => (fun o => o.elim t x) o ^ e) = t ^ m none * m.some.prod fun i e => x i ^ e :=
  Finsupp.prod_option_index m _ (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

private lemma mulEqAeval_11 {σ : Type} (N s : ℕ) (P : MvPolynomial (Option σ) ℤ) (hP : Bounded s P) :
    ∃ P₀ : MvPolynomial σ ℤ, Bounded (s * (N + 1)) P₀ ∧
      ∀ (R : Type) [CommRing R] (x : σ → R) (t : R), N * t = 1 →
        aeval x P₀ = N ^ s * aeval (fun o => o.elim t x) P := by
  have hdegImpl : ∀ m ∈ P.support, sumInProof_15 m ≤ s := fun m hm => (le_totalDegree hm).trans hP.1
  refine ⟨∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)), ⟨?_, ?_⟩, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    have h := hdegImpl m hm
    rw [sumIdentity_621] at h
    exact (show sumInProof_15 m.some ≤ s by omega).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  · have hN : (N + 1) ^ s ≤ 2 ^ (N * s) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
    have hw : expBound 1 (∑ m ∈ P.support, monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none))) ≤
        (N + 1) ^ s * 2 ^ s := by
      refine (expBoundBound_2 1 _ _).trans ?_
      calc ∑ m ∈ P.support, expBound 1 (monomial m.some (P.coeff m * (N : ℤ) ^ (s - m none)))
          ≤ ∑ m ∈ P.support, (N + 1) ^ s * (P.coeff m).natAbs := by
            refine Finset.sum_le_sum fun m _ => ?_
            rw [expBoundEqNatAbs, one_pow, mul_one, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast,
              mul_comm]
            exact Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (Nat.le_succ N) _).trans
              (Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.sub_le _ _)))
        _ = (N + 1) ^ s * ∑ m ∈ P.support, (P.coeff m).natAbs := by rw [Finset.mul_sum]
        _ ≤ (N + 1) ^ s * 2 ^ s := Nat.mul_le_mul_left _ hP.2
    have h1 : ∀ Q : MvPolynomial σ ℤ, ∑ a ∈ Q.support, (Q.coeff a).natAbs = expBound 1 Q := by
      intro Q; simp [expBound]
    rw [h1]
    refine hw.trans ((Nat.mul_le_mul_right _ hN).trans (le_of_eq ?_))
    rw [← pow_add]
    ring_nf
  · intro R _ x t h
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, aeval_monomial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hk : m none ≤ s := by
      have := hdegImpl m hm
      rw [sumIdentity_621] at this
      omega
    have key : (N : R) ^ s * t ^ m none = (N : R) ^ (s - m none) := by
      have hs : (N : R) ^ s = (N : R) ^ (s - m none) * (N : R) ^ m none := by
        rw [← pow_add, Nat.sub_add_cancel hk]
      rw [hs, mul_assoc, ← mul_pow, h, one_pow, mul_one]
    rw [prodIdentity_162]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    linear_combination (-((P.coeff m : R) * m.some.prod fun i e => x i ^ e)) * key

theorem ringSeminormMapOne : SurjectiveAevalCondition := by
  refine ⟨fun R σ _ γ hγ => ⟨ringSeminorm γ hγ, ?_, fun i => ?_, fun a s ha => ?_⟩,
    fun σ N s P hP => mulEqAeval_11 N s P hP⟩
  · rw [ringSeminormEqSInf]
    have h := sInfLeExpBound γ (P := 1) (map_one _)
    have h1 : expBound 2 (1 : MvPolynomial σ ℤ) = 1 := by
      rw [← C_1, C_apply, expBoundEqNatAbs]
      simp [sumInProof_15]
    rw [h1] at h
    exact_mod_cast h
  · rw [ringSeminormEqSInf]
    have h := sInfLeExpBound γ (P := X i) (aeval_X γ i)
    have h2 : expBound 2 (X i : MvPolynomial σ ℤ) = 2 := by
      rw [X, expBoundEqNatAbs]
      simp [sumInProof_15]
    rw [h2] at h
    exact_mod_cast h
  · rw [ringSeminormEqSInf] at ha
    obtain ⟨P, hP, hw⟩ := aevalEqExpBound γ hγ a
    have ha' : sInf (mvPolynomialAeval_59 γ a) ≤ 2 ^ s := by exact_mod_cast ha
    refine ⟨P, ?_, hP⟩
    have hb := boundedDegree_134 (hw.trans ha')
    exact ⟨hb.1.trans (Nat.le_succ s), hb.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))⟩

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
