module
public import P.EffectiveVojtaInequality.SizeArithmetic.ModByMonicOneNatDegree
public import P.ArithmeticVariants.ParameterDependence.SupportMonomial
public import P.ArithmeticVariants.ParameterDependence.SupportSubsetUnionLeft
public import P.ArithmeticVariants.ParameterDependence.InductionOnEmptyMap

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory
open Polynomial Arithmetic.V.EffectiveForm
open Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl (supportCoeff_2 supportMonomial_29 supportSubsetUnionLeft)

variable {σ : Type}

def SizedImpl (d b : ℕ) (F : (MvPolynomial σ ℤ)[X]) : Prop := F.natDegree ≤ d ∧ ∀ k, Bounded b (F.coeff k)

theorem boundedDegree_15 {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded b P) (hb : b ≤ b') : Bounded b' P :=
  ⟨h.1.trans hb, h.2.trans (Nat.pow_le_pow_right (by norm_num) hb)⟩

theorem boundedDegreeMvPolynomial_34 (b : ℕ) : Bounded b (0 : MvPolynomial σ ℤ) := ⟨by simp, by simp⟩

theorem boundedDegree_113 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded b P) (hQ : Bounded b Q) :
    Bounded (b + 1) (P + Q) := by
  refine ⟨(MvPolynomial.totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ _)) (hQ.1.trans (Nat.le_succ _))),
    ?_⟩
  have h := supportSubsetUnionLeft P Q
  have hP2 : supportCoeff_2 P ≤ 2 ^ b := hP.2
  have hQ2Impl : supportCoeff_2 Q ≤ 2 ^ b := hQ.2
  show supportCoeff_2 (P + Q) ≤ 2 ^ (b + 1)
  rw [pow_succ]
  omega

theorem boundedDegree_125 {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded b P) : Bounded b (-P) := by
  refine ⟨by rw [MvPolynomial.totalDegree_neg]; exact hP.1, ?_⟩
  simpa [MvPolynomial.support_neg] using hP.2

theorem boundedDegree_89 {b : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded b P) (hQ : Bounded b Q) :
    Bounded (b + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact boundedDegree_113 hP (boundedDegree_125 hQ)

theorem boundedDegree_25 {b b' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded b P) (hQ : Bounded b' Q) :
    Bounded (b + b') (P * Q) :=
  Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.ArithmeticExplicitInequalities_2.boundedDegree_3 supportMonomial_29 hP hQ

theorem boundedDegreeMembership_7 {ι : Type} (s : Finset ι) {b : ℕ} (f : ι → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded b (f i)) :
    Bounded (b + s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedDegreeMvPolynomial_34 b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    have h1 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have h2 := boundedDegree_15 (hf a (Finset.mem_insert_self a s)) (Nat.le_add_right b s.card)
    exact boundedDegree_113 h2 h1

theorem sizedInProof {d d' b b' : ℕ} {F : (MvPolynomial σ ℤ)[X]} (h : SizedImpl d b F) (hd : d ≤ d') (hb : b ≤ b') :
    SizedImpl d' b' F := ⟨h.1.trans hd, fun k => boundedDegree_15 (h.2 k) hb⟩

theorem sizedPolynomial {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded b P) : SizedImpl 0 b (C P) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [coeff_C]
  split_ifs
  · exact hP
  · exact boundedDegreeMvPolynomial_34 b

theorem sizedMvPolynomial_2 (b : ℕ) : SizedImpl 1 b (X : (MvPolynomial σ ℤ)[X]) := by
  refine ⟨natDegree_X_le, fun k => ?_⟩
  rw [coeff_X]
  split_ifs
  · exact ⟨by simp, by simpa using Nat.one_le_two_pow⟩
  · exact boundedDegreeMvPolynomial_34 b

theorem sizedInProof_13 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : SizedImpl d b F) (hG : SizedImpl d b G) :
    SizedImpl d (b + 1) (F + G) :=
  ⟨(natDegree_add_le F G).trans (max_le hF.1 hG.1), fun k => by rw [coeff_add]; exact boundedDegree_113 (hF.2 k) (hG.2 k)⟩

theorem sizedInProof_17 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : SizedImpl d b F) : SizedImpl d b (-F) :=
  ⟨by rw [natDegree_neg]; exact hF.1, fun k => by rw [coeff_neg]; exact boundedDegree_125 (hF.2 k)⟩

theorem sizedInProof_6 {d b : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : SizedImpl d b F) (hG : SizedImpl d b G) :
    SizedImpl d (b + 1) (F - G) := by
  rw [sub_eq_add_neg]
  exact sizedInProof_13 hF (sizedInProof_17 hG)

theorem sizedMembership {ι : Type} (s : Finset ι) {d b : ℕ} (f : ι → (MvPolynomial σ ℤ)[X])
    (hf : ∀ i ∈ s, SizedImpl d b (f i)) : SizedImpl d (b + s.card) (∑ i ∈ s, f i) := by
  refine ⟨natDegree_sum_le_of_forall_le s f fun i hi => (hf i hi).1, fun k => ?_⟩
  rw [finsetSum_coeff]
  exact boundedDegreeMembership_7 s _ fun i hi => (hf i hi).2 k

theorem sizedInProof_3 {d d' b b' : ℕ} {F G : (MvPolynomial σ ℤ)[X]} (hF : SizedImpl d b F) (hG : SizedImpl d' b' G) :
    SizedImpl (d + d') (b + b' + (d + 1)) (F * G) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hF.1 hG.1), fun k => ?_⟩
  rw [coeff_mul]
  have h : Bounded (b + b' + ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card)
      (∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2) :=
    boundedDegreeMembership_7 _ _ fun x _ => boundedDegree_25 (hF.2 _) (hG.2 _)
  have hsum : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, F.coeff x.1 * G.coeff x.2 =
      ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d), F.coeff x.1 * G.coeff x.2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · rfl
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (not_le.mp hx)), zero_mul]
  rw [hsum]
  refine boundedDegree_15 h (Nat.add_le_add_left ?_ _)
  calc ((Finset.HasAntidiagonal.antidiagonal k).filter (fun x : ℕ × ℕ => x.1 ≤ d)).card
      ≤ (Finset.range (d + 1)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst (fun x hx => ?_) (fun x hx y hy hxy => ?_)
        · simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
          simp [Nat.lt_succ_of_le hx.2]
        · simp only [Finset.coe_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_ofPred_eq] at hx hy
          ext
          · exact hxy
          · omega
    _ = d + 1 := Finset.card_range _

theorem sizedInProof_12 {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : SizedImpl d b F) (k : ℕ) :
    SizedImpl (k * d) (k * (b + (k + 1) * (d + 1))) (F ^ k) := by
  induction k with
  | zero =>
    simp only [zero_mul]
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact Arithmetic.MvPolynomialIsHomogeneousCondition_7.ExplicitInequalitiesImpl.SizedImpl.ArithmeticExplicitInequalities_2.boundedDegreeMvPolynomial_2
    · exact boundedDegreeMvPolynomial_34 0
  | succ k ih =>
    rw [pow_succ]
    refine sizedInProof (sizedInProof_3 ih hF) (by ring_nf; omega) ?_
    nlinarith

theorem sizedDerivative {d b : ℕ} {F : (MvPolynomial σ ℤ)[X]} (hF : SizedImpl d b F) :
    SizedImpl d (b + d) (derivative F) := by
  refine ⟨(natDegree_derivative_le F).trans ((Nat.sub_le _ _).trans hF.1), fun k => ?_⟩
  rw [coeff_derivative]
  by_cases hk : k + 1 ≤ d
  · have h := hF.2 (k + 1)
    refine ⟨?_, ?_⟩
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [show ((k : MvPolynomial σ ℤ) + 1) = MvPolynomial.C ((k : ℤ) + 1) by simp,
        MvPolynomial.totalDegree_C]
      have := h.1
      omega
    · rw [show F.coeff (k + 1) * ((k : MvPolynomial σ ℤ) + 1) = ((k : ℤ) + 1) • F.coeff (k + 1) by
        rw [zsmul_eq_mul]; push_cast; ring]
      have h2 : supportCoeff_2 (F.coeff (k + 1)) ≤ 2 ^ b := h.2
      show supportCoeff_2 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ 2 ^ (b + d)
      have hs : supportCoeff_2 (((k : ℤ) + 1) • F.coeff (k + 1)) ≤ (k + 1) * supportCoeff_2 (F.coeff (k + 1)) := by
        unfold supportCoeff_2
        rw [Finset.mul_sum]
        refine (Finset.sum_le_sum_of_subset_of_nonneg (MvPolynomial.support_smul) (fun _ _ _ => Nat.zero_le _)).trans
          (Finset.sum_le_sum fun a _ => ?_)
        rw [MvPolynomial.coeff_smul, smul_eq_mul, Int.natAbs_mul]
        exact Nat.mul_le_mul_right _ (by omega)
      have hk2Impl : k + 1 ≤ 2 ^ d := hk.trans (Nat.lt_two_pow_self).le
      calc _ ≤ (k + 1) * supportCoeff_2 (F.coeff (k + 1)) := hs
        _ ≤ 2 ^ d * 2 ^ b := Nat.mul_le_mul hk2Impl h2
        _ = 2 ^ (b + d) := by rw [pow_add, mul_comm]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF.1 (by omega)), zero_mul]
    exact boundedDegreeMvPolynomial_34 _

theorem sizedInProof_15 {g d D b : ℕ} {W F : (MvPolynomial σ ℤ)[X]} (hW : W.Monic) (hWs : SizedImpl d g W)
    (hF : SizedImpl D b F) : SizedImpl d (b + (g + 1) * D + (D + 2)) (F %ₘ W) := by
  classical
  have hsplit : F %ₘ W = ∑ k ∈ Finset.range (D + 1), C (F.coeff k) * (X ^ k %ₘ W) := by
    conv_lhs => rw [F.as_sum_range' (D + 1) (Nat.lt_succ_of_le hF.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [modByMonicHom_apply, ← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, smul_modByMonic, smul_eq_C_mul]
  rw [hsplit]
  have htermImpl : ∀ k ∈ Finset.range (D + 1), SizedImpl d (b + (g + 1) * D + 1) (C (F.coeff k) * (X ^ k %ₘ W)) := by
    intro k hk
    have hk' : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine ⟨?_, fun j => ?_⟩
    · refine natDegree_C_mul_le _ _ |>.trans ?_
      by_cases hW1Impl : W = 1
      · subst hW1Impl; simp
      · exact (natDegree_modByMonic_le _ hW).trans hWs.1
    · rw [coeff_C_mul]
      have h1 := Arithmetic.V.EffectiveForm.SizeCalculus.modByMonicOneNatDegree σ g k W hW (fun i => hWs.2 i) j
      refine boundedDegree_15 (boundedDegree_25 (hF.2 k) h1) ?_
      have : (g + 1) * k ≤ (g + 1) * D := Nat.mul_le_mul_left _ hk'
      omega
  have := sizedMembership _ _ htermImpl
  rw [Finset.card_range] at this
  exact sizedInProof this le_rfl (by omega)

end Arithmetic.Variants.Toolkit.ParameterDependence.SmulModByMonicModByMonicHomApplyTheory
