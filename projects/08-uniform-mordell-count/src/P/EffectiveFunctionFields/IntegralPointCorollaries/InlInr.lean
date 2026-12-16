module
public import P.EffectiveFunctionFields.IntegralPointCorollaries.LiftCondition
public import P.EffectiveFunctionFields.IntegralPointCorollaries.CorollariesIntegral3

@[expose] public section

noncomputable section
namespace Corollaries.Integral
open NumberField Height Module AbcStatement Arithmetic.V.EffectiveForm Corollaries.ModelValuationSubringFieldAdjoinData

def mvPolynomialInProof_623 : Fin 4 → MvPolynomial (Fin 5 ⊕ Unit ⊕ Fin 4) ℤ :=
  ![MvPolynomial.X (.inr (.inr 0)) ^ 2 - MvPolynomial.X (.inr (.inl ())) ^ 3 -
      MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) - MvPolynomial.X (.inl 1),
    2 * MvPolynomial.X (.inr (.inr 1)) - 3 * MvPolynomial.X (.inr (.inl ())) ^ 2 - MvPolynomial.X (.inl 0),
    MvPolynomial.X (.inr (.inr 2)) - MvPolynomial.X (.inr (.inl ())) - 1,
    MvPolynomial.X (.inr (.inr 3)) ^ 2 - 2 * MvPolynomial.X (.inr (.inr 3)) + 1 -
      MvPolynomial.X (.inr (.inl ())) ^ 3 - MvPolynomial.X (.inl 0) * MvPolynomial.X (.inr (.inl ())) -
      MvPolynomial.X (.inl 1)]

variable {F : Type} [Field F]

def corollariesIntegral_2 (a b c : F) : Fin 5 → F := ![a, b, c, 6, 4 * a ^ 3 + 27 * b ^ 2]

def elimInProof_70 (a x y : F) : Unit ⊕ Fin 4 → F :=
  Sum.elim (fun _ => x) ![y, (3 * x ^ 2 + a) / 2, x + 1, y + 1]

def elimInProof_84 (a x y : F) : Unit → Unit ⊕ Fin 4 → F :=
  fun _ => Sum.elim (fun _ => 1) ![(3 * x ^ 2 + a) / (2 * y), 3 * x, 1, (3 * x ^ 2 + a) / (2 * y)]

def inlInr_105 : Fin 5 → Unit ⊕ Fin 4 := ![.inl (), .inr 0, .inr 1, .inr 2, .inr 3]

theorem elimIdentity_44 (a x y : F) (i : Fin 5) :
    elimInProof_70 a x y (inlInr_105 i) = corollariesIntegral_4 a x y i := by
  fin_cases i <;> simp [elimInProof_70, inlInr_105, corollariesIntegral_4]

theorem matrixDetIdentity_5 (a x y : F) (i : Fin 5) :
    matrixDet_3 (elimInProof_70 a x y) (elimInProof_84 a x y) (fun _ => inlInr_105 i) = corollariesIntegral_3 a x y i := by
  rw [matrixDet_3, Matrix.det_unique]
  fin_cases i <;> simp [elimInProof_70, inlInr_105, elimInProof_84, corollariesIntegral_3]
  · rw [div_div]; ring
  · rw [div_div_eq_mul_div]; ring
  · rw [div_div]

private def NatDegreeCoeffCondition {σ : Type} (d s : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ d ∧ ∑ m ∈ P.support, (P.coeff m).natAbs ≤ s

private lemma supportBound_11 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs ≤
      ∑ m ∈ P.support, (P.coeff m).natAbs + ∑ m ∈ Q.support, (Q.coeff m).natAbs := by
  classical
  have hP : ∑ m ∈ P.support, (P.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (P.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hQ : ∑ m ∈ Q.support, (Q.coeff m).natAbs = ∑ m ∈ P.support ∪ Q.support, (Q.coeff m).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  have hPQ : ∑ m ∈ (P + Q).support, ((P + Q).coeff m).natAbs =
      ∑ m ∈ P.support ∪ Q.support, ((P + Q).coeff m).natAbs :=
    Finset.sum_subset MvPolynomial.support_add fun m _ hm => by
      rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
  rw [hP, hQ, hPQ, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (P.coeff m) (Q.coeff m)

private lemma NatDegreeCoeffCondition.add {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : NatDegreeCoeffCondition d s P)
    (hQ : NatDegreeCoeffCondition d t Q) : NatDegreeCoeffCondition d (s + t) (P + Q) :=
  ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le hP.1 hQ.1),
    (supportBound_11 P Q).trans (Nat.add_le_add hP.2 hQ.2)⟩

private lemma NatDegreeCoeffCondition.existsCharZeroIsAlgClosed {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : NatDegreeCoeffCondition d s P) :
    NatDegreeCoeffCondition d s (-P) := by
  refine ⟨(MvPolynomial.totalDegree_neg P).le.trans hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

private lemma NatDegreeCoeffCondition.intermediateFieldGt {σ : Type} {d s t : ℕ} {P Q : MvPolynomial σ ℤ} (hP : NatDegreeCoeffCondition d s P)
    (hQ : NatDegreeCoeffCondition d t Q) : NatDegreeCoeffCondition d (s + t) (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.existsCharZeroIsAlgClosed

private lemma mvPolynomialEqNatAbs_3 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) :
    ∑ n ∈ (MvPolynomial.monomial m c).support, ((MvPolynomial.monomial m c).coeff n).natAbs = c.natAbs := by
  classical
  by_cases hc : c = 0 <;> simp [MvPolynomial.support_monomial, hc]

private lemma mvPolynomialInProof_809 {σ : Type} {d n : ℕ} (hn : n ≤ d) (i : σ) :
    NatDegreeCoeffCondition d 1 (MvPolynomial.X i ^ n : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_X_pow i n).le.trans hn, ?_⟩
  rw [MvPolynomial.X_pow_eq_monomial, mvPolynomialEqNatAbs_3]; rfl

private lemma mvPolynomialInProof_761 {σ : Type} {d : ℕ} (hd : 1 ≤ d) (i : σ) :
    NatDegreeCoeffCondition d 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simpa using mvPolynomialInProof_809 hd i

private lemma mvPolynomialInProof_857 {σ : Type} {d : ℕ} (hd : 2 ≤ d) (i j : σ) :
    NatDegreeCoeffCondition d 1 (MvPolynomial.X i * MvPolynomial.X j : MvPolynomial σ ℤ) := by
  refine ⟨(MvPolynomial.totalDegree_mul _ _).trans ?_, ?_⟩
  · simpa [MvPolynomial.totalDegree_X] using hd
  · rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mvPolynomialEqNatAbs_3]; rfl

private lemma mvPolynomialInProof_976 {σ : Type} (d : ℕ) : NatDegreeCoeffCondition d 1 (1 : MvPolynomial σ ℤ) := by
  refine ⟨MvPolynomial.totalDegree_one.le.trans (Nat.zero_le d), ?_⟩
  rw [← MvPolynomial.C_1, MvPolynomial.C_apply, mvPolynomialEqNatAbs_3]; rfl

private lemma NatDegreeCoeffCondition.rootTwoMul {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : NatDegreeCoeffCondition d s P) :
    NatDegreeCoeffCondition d (s + s) (2 * P) := by
  rw [_root_.two_mul]; exact hP.add hP

private lemma NatDegreeCoeffCondition.mvPolynomialInProof_808 {σ : Type} {d s : ℕ} {P : MvPolynomial σ ℤ} (hP : NatDegreeCoeffCondition d s P) :
    NatDegreeCoeffCondition d (s + s + s) (3 * P) := by
  rw [show (3 : MvPolynomial σ ℤ) * P = P + P + P by ring]; exact (hP.add hP).add hP

theorem boundedDegreeMvPolynomial_45 {g : ℕ} (hg : 3 ≤ g) (i : Fin 4) : Bounded g (mvPolynomialInProof_623 i) := by
  have h8Impl : 8 ≤ 2 ^ g := (show 8 ≤ 2 ^ 3 by norm_num).trans (Nat.pow_le_pow_right two_pos hg)
  suffices h : ∃ s ≤ 8, NatDegreeCoeffCondition 3 s (mvPolynomialInProof_623 i) from
    let ⟨s, hs, h⟩ := h; ⟨h.1.trans hg, h.2.trans (hs.trans h8Impl)⟩
  fin_cases i <;> simp only [mvPolynomialInProof_623]
  · exact ⟨_, by norm_num, (((mvPolynomialInProof_809 (by norm_num) _).intermediateFieldGt (mvPolynomialInProof_809 (by norm_num) _)).intermediateFieldGt
      (mvPolynomialInProof_857 (by norm_num) _ _)).intermediateFieldGt (mvPolynomialInProof_761 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, (((mvPolynomialInProof_761 (by norm_num) _).rootTwoMul).intermediateFieldGt
      ((mvPolynomialInProof_809 (by norm_num) _).mvPolynomialInProof_808)).intermediateFieldGt (mvPolynomialInProof_761 (by norm_num) _)⟩
  · exact ⟨_, by norm_num, ((mvPolynomialInProof_761 (by norm_num) _).intermediateFieldGt (mvPolynomialInProof_761 (by norm_num) _)).intermediateFieldGt (mvPolynomialInProof_976 _)⟩
  · exact ⟨_, by norm_num, (((((mvPolynomialInProof_809 (by norm_num) _).intermediateFieldGt (mvPolynomialInProof_761 (by norm_num) _).rootTwoMul).add
      (mvPolynomialInProof_976 _)).intermediateFieldGt (mvPolynomialInProof_809 (by norm_num) _)).intermediateFieldGt (mvPolynomialInProof_857 (by norm_num) _ _)).intermediateFieldGt
      (mvPolynomialInProof_761 (by norm_num) _)⟩

private lemma mvPolynomialEqZero_87 {σ : Type} (i : σ) (n : ℕ) [n.AtLeastTwo] :
    MvPolynomial.pderiv i (no_index (OfNat.ofNat n) : MvPolynomial σ ℤ) = 0 := by
  rw [← map_ofNat MvPolynomial.C n, MvPolynomial.pderiv_C]

theorem endConditionMvPolynomial_2 [CharZero F] {a b x y : F} (c : F) (hPolynomialMembership : y ^ 2 = x ^ 3 + a * x + b)
    (hy : y ≠ 0) : EndCondition mvPolynomialInProof_623 (corollariesIntegral_2 a b c) (elimInProof_70 a x y) (elimInProof_84 a x y) := by
  unfold EndCondition
  refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
  · fin_cases i <;> simp [mvPolynomialInProof_623, corollariesIntegral_2, elimInProof_70]
    all_goals first | linear_combination hPolynomialMembership | ring
  · have hM : (Matrix.of fun i j => MvPolynomial.aeval (Sum.elim (corollariesIntegral_2 a b c) (elimInProof_70 a x y))
        (MvPolynomial.pderiv (.inr (.inr j)) (mvPolynomialInProof_623 i))) = Matrix.diagonal ![2 * y, 2, 1, 2 * y] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [mvPolynomialInProof_623, corollariesIntegral_2, elimInProof_70, MvPolynomial.pderiv_X, mvPolynomialEqZero_87]
      ring
    rw [hM, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hy]
  · simp [elimInProof_84]
  · fin_cases i <;>
      simp [mvPolynomialInProof_623, corollariesIntegral_2, elimInProof_70, elimInProof_84, Fintype.sum_sum_type, Fin.sum_univ_four,
        MvPolynomial.pderiv_X, Pi.single_apply, mvPolynomialEqZero_87] <;>
      field_simp <;> ring

end Corollaries.Integral
