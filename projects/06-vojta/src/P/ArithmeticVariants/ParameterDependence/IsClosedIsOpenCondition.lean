module
public import P.ArithmeticVariants.ParameterDependence.Sized
public import P.ArithmeticVariants.ParameterDependence.ConvLhsAsSumMap

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.ConstantHAbcStatementCondition
open Polynomial Arithmetic.V.EffectiveForm Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory

variable {τ ι : Type} [Fintype ι]

def evalDistinct_2 (ρ : MvPolynomial ι ℤ) (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) (D : ℕ) :
    (MvPolynomial τ ℤ)[X] :=
  ∑ m ∈ ρ.support, ρ.coeff m • ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l))

theorem evalDistinctEqEval {K : Type} [Field K] (φ : MvPolynomial τ ℤ →+* K) (θ : K) (ρ : MvPolynomial ι ℤ)
    (A : ι → (MvPolynomial τ ℤ)[X]) (B : (MvPolynomial τ ℤ)[X]) {D : ℕ} (hD : ρ.totalDegree ≤ D)
    (hB : B.eval₂ φ θ ≠ 0) :
    (evalDistinct_2 ρ A B D).eval₂ φ θ = B.eval₂ φ θ ^ D * MvPolynomial.aeval (fun l => (A l).eval₂ φ θ / B.eval₂ φ θ) ρ := by
  classical
  rw [evalDistinct_2, MvPolynomial.aeval_eq_eval₂Hom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq', Finset.mul_sum]
  have hz : ∀ z : ℤ, (z : (MvPolynomial τ ℤ)[X]).eval₂ φ θ = z := fun z => map_intCast (Polynomial.eval₂RingHom φ θ) z
  simp only [zsmul_eq_mul, eval₂_finsetSum, eval₂_mul, eval₂_pow, hz, eval₂_finsetProd]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ l, m l ≤ D := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    exact h.trans hD
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, eq_intCast]
  rw [pow_sub₀ _ hB hm']
  field_simp

def IsClosedIsOpenCondition (d b k : ℕ) (F : (MvPolynomial τ ℤ)[X]) : Prop := SizedImpl (k * d) (k * (b + k * d + 1)) F

theorem mvPolynomialInProof_588 (d b : ℕ) : IsClosedIsOpenCondition d b 0 (1 : (MvPolynomial τ ℤ)[X]) := by
  refine ⟨by simp, fun j => ?_⟩
  simp only [zero_mul]
  rw [coeff_one]
  split_ifs
  · exact Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.ArithmeticExplicitInequalities_2.boundedDegreeMvPolynomial_2
  · exact boundedDegreeMvPolynomial_34 0

theorem sizedInProof_23 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : IsClosedIsOpenCondition d b k X) (hF : SizedImpl d b F) :
    IsClosedIsOpenCondition d b (k + 1) (X * F) := by
  refine sizedInProof (sizedInProof_3 hX hF) (by ring_nf; omega) ?_
  nlinarith

theorem succPowSucc_17 {d b k : ℕ} {X F : (MvPolynomial τ ℤ)[X]} (hX : IsClosedIsOpenCondition d b k X) (hF : SizedImpl d b F) (j : ℕ) :
    IsClosedIsOpenCondition d b (k + j) (X * F ^ j) := by
  induction j with
  | zero => simpa using hX
  | succ j ih =>
    rw [pow_succ, ← mul_assoc, ← add_assoc]
    exact sizedInProof_23 ih hF

omit [Fintype ι] in
theorem sumMemProd_4 {d b : ℕ} (A : ι → (MvPolynomial τ ℤ)[X]) (hA : ∀ l, SizedImpl d b (A l)) (m : ι → ℕ)
    (s : Finset ι) : IsClosedIsOpenCondition d b (∑ l ∈ s, m l) (∏ l ∈ s, A l ^ m l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mvPolynomialInProof_588 d b
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_comm, add_comm]
    exact succPowSucc_17 ih (hA a) _

theorem sizedMulLeMulRight {d b k k' : ℕ} {F : (MvPolynomial τ ℤ)[X]} (h : IsClosedIsOpenCondition d b k F) (hk : k ≤ k') : IsClosedIsOpenCondition d b k' F :=
  sizedInProof h (Nat.mul_le_mul_right _ hk) (Nat.mul_le_mul hk (by nlinarith))

omit [Fintype ι] in
theorem sizedMembership_3 {κ : Type} (s : Finset κ) (c : κ → ℤ) {e : ℕ} (hc : ∑ i ∈ s, (c i).natAbs ≤ 2 ^ e) {d b : ℕ}
    (T : κ → (MvPolynomial τ ℤ)[X]) (hT : ∀ i ∈ s, SizedImpl d b (T i)) : SizedImpl d (b + e) (∑ i ∈ s, c i • T i) := by
  classical
  refine ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_smul_le _ _).trans (hT i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_), ?_⟩
  · rw [coeff_smul]
    exact (MvPolynomial.totalDegree_smul_le _ _).trans ((hT i hi).2 k |>.1.trans (Nat.le_add_right _ _))
  · show Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.supportCoeff_2 _ ≤ _
    refine (Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.ArithmeticExplicitInequalities_12.supportCoeffBound_4
      Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.supportSubsetUnionLeft s _).trans ?_
    have htermImpl : ∀ i ∈ s, Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.supportCoeff_2 ((c i • T i).coeff k) ≤ (c i).natAbs * 2 ^ b := by
      intro i hi
      rw [coeff_smul]
      have h2 : Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.supportCoeff_2 ((T i).coeff k) ≤ 2 ^ b := ((hT i hi).2 k).2
      refine le_trans ?_ (Nat.mul_le_mul_left _ h2)
      unfold Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.supportCoeff_2
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
        (Finset.sum_le_sum fun a _ => ?_)
      rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
    calc _ ≤ ∑ i ∈ s, (c i).natAbs * 2 ^ b := Finset.sum_le_sum htermImpl
      _ = (∑ i ∈ s, (c i).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ e * 2 ^ b := Nat.mul_le_mul_right _ hc
      _ = 2 ^ (b + e) := by rw [← pow_add, add_comm]

theorem sizedEvalDistinct {d b D : ℕ} (ρ : MvPolynomial ι ℤ) (hρ : Bounded D ρ) (A : ι → (MvPolynomial τ ℤ)[X])
    (B : (MvPolynomial τ ℤ)[X]) (hA : ∀ l, SizedImpl d b (A l)) (hB : SizedImpl d b B) :
    SizedImpl (D * d) (D * (b + D * d + 1) + D) (evalDistinct_2 ρ A B D) := by
  classical
  have htermImpl : ∀ m ∈ ρ.support, IsClosedIsOpenCondition d b D ((∏ l, A l ^ m l) * B ^ (D - ∑ l, m l)) := by
    intro m hm
    have hm' : ∑ l, m l ≤ D := by
      have h := MvPolynomial.le_totalDegree hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
      exact h.trans hρ.1
    have := succPowSucc_17 (sumMemProd_4 A hA (fun l => m l) Finset.univ) hB (D - ∑ l, m l)
    rwa [Nat.add_sub_cancel' hm'] at this
  have h := sizedMembership_3 ρ.support (fun m => ρ.coeff m) (e := D) hρ.2 _ htermImpl
  exact sizedInProof h le_rfl (by omega)

end Arithmetic.Variants.Toolkit.ParameterDependence.ConstantHAbcStatementCondition
