import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomial

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic.MilnorWood.PlaneCurves.StepProofs.NumberFieldFinrankCondition_15.LeProdOfSubmultiplicativeChooseLeTheory

open CardFinsuppAntidiagNatEqChooseCastTheory

private structure MapZeroMapOneMapNegMapAddLeData {R : Type*} [CommRing R] (ν : R → ℕ) : Prop where
  map_zero : ν 0 = 0
  map_one : ν 1 = 1
  map_neg : ∀ x, ν (-x) = ν x
  map_add_le : ∀ x y, ν (x + y) ≤ ν x + ν y
  hMulBound_23 : ∀ x y, ν (x * y) ≤ ν x * ν y

private def supportCoeff_28 {R σ : Type*} [CommRing R] (ν : R → ℕ) (p : MvPolynomial σ R) : ℕ :=
  ∑ m ∈ p.support, ν (p.coeff m)

section FilterCondition

variable {R σ : Type*} [CommRing R] {ν : R → ℕ}

private theorem sumLeT (hν : MapZeroMapOneMapNegMapAddLeData ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ν (f i) :=
  Finset.le_sum_of_subadditive ν hν.map_zero.le hν.map_add_le s f

private theorem prodBound_52 (hν : MapZeroMapOneMapNegMapAddLeData ν) {ι : Type*} (s : Finset ι) (f : ι → R) :
    ν (∏ i ∈ s, f i) ≤ ∏ i ∈ s, ν (f i) :=
  Finset.le_prod_of_submultiplicative ν hν.map_one.le hν.hMulBound_23 s f

private theorem supportCoeffEqCoeff_16 (hν : MapZeroMapOneMapNegMapAddLeData ν) {p : MvPolynomial σ R}
    {S : Finset (σ →₀ ℕ)} (hS : p.support ⊆ S) :
    supportCoeff_28 ν p = ∑ m ∈ S, ν (p.coeff m) := by
  unfold supportCoeff_28
  refine Finset.sum_subset hS fun m _ hm => ?_
  rw [notMem_support_iff.mp hm, hν.map_zero]

private theorem supportCoeffIdentity_20 (hν : MapZeroMapOneMapNegMapAddLeData ν) (s : σ →₀ ℕ) (c : R) :
    supportCoeff_28 ν (monomial s c) = ν c := by
  classical
  rw [supportCoeffEqCoeff_16 hν support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem coeffLeSupportCoeff_4 (hν : MapZeroMapOneMapNegMapAddLeData ν) (p : MvPolynomial σ R)
    (m : σ →₀ ℕ) : ν (p.coeff m) ≤ supportCoeff_28 ν p := by
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun m => ν (p.coeff m)) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, hν.map_zero]
    exact Nat.zero_le _

private theorem supportCoeffEqZero_8 :
    supportCoeff_28 ν (0 : MvPolynomial σ R) = 0 := by
  simp [supportCoeff_28]

private theorem supportCoeffBound_47 [DecidableEq σ] (hν : MapZeroMapOneMapNegMapAddLeData ν)
    (p q : MvPolynomial σ R) :
    supportCoeff_28 ν (p + q) ≤ supportCoeff_28 ν p + supportCoeff_28 ν q := by
  rw [supportCoeffEqCoeff_16 hν support_add,
    supportCoeffEqCoeff_16 hν (Finset.subset_union_left (s₂ := q.support)),
    supportCoeffEqCoeff_16 hν (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by
    exact hν.map_add_le _ _

private theorem supportCoeff_30 [DecidableEq σ] (hν : MapZeroMapOneMapNegMapAddLeData ν) :
    MapZeroMapOneMapNegMapAddLeData (supportCoeff_28 (σ := σ) ν) where
  map_zero := supportCoeffEqZero_8
  map_one := by
    rw [show (1 : MvPolynomial σ R) = monomial 0 1 by rw [← C_1, C_apply],
      supportCoeffIdentity_20 hν, hν.map_one]
  map_neg p := by
    simp only [supportCoeff_28, support_neg, coeff_neg, hν.map_neg]
  map_add_le := supportCoeffBound_47 hν
  hMulBound_23 p q := by
    have h : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
        monomial (a + b) (p.coeff a * q.coeff b) := by
      conv_lhs => rw [p.as_sum, q.as_sum]
      rw [Finset.sum_mul_sum]
      simp only [monomial_mul_monomial]
    have hsum := fun {ι : Type _} (s : Finset ι) (f : ι → MvPolynomial σ R) =>
      Finset.le_sum_of_subadditive (supportCoeff_28 ν) (supportCoeffEqZero_8).le
        (supportCoeffBound_47 hν) s f
    rw [h]
    calc _ ≤ ∑ a ∈ p.support, supportCoeff_28 ν
          (∑ b ∈ q.support, monomial (a + b) (p.coeff a * q.coeff b)) := hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
          supportCoeff_28 ν (monomial (a + b) (p.coeff a * q.coeff b)) :=
        Finset.sum_le_sum fun a _ => hsum _ _
      _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, ν (p.coeff a) * ν (q.coeff b) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
          rw [supportCoeffIdentity_20 hν]
          exact hν.hMulBound_23 _ _
      _ = supportCoeff_28 ν p * supportCoeff_28 ν q := by
        rw [supportCoeff_28, supportCoeff_28, Finset.sum_mul_sum]

private theorem natAbsInProof_20 : MapZeroMapOneMapNegMapAddLeData Int.natAbs where
  map_zero := rfl
  map_one := rfl
  map_neg := Int.natAbs_neg
  map_add_le := Int.natAbs_add_le
  hMulBound_23 x y := (Int.natAbs_mul x y).le

private theorem detLeCard_30 {n : Type*} [Fintype n] [DecidableEq n] (hν : MapZeroMapOneMapNegMapAddLeData ν)
    (M : Matrix n n R) {E : ℕ} (hE : ∀ i j, ν (M i j) ≤ E) :
    ν M.det ≤ (Fintype.card n).factorial * E ^ Fintype.card n := by
  rw [det_apply]
  refine (sumLeT hν _ _).trans ?_
  calc ∑ τ : Equiv.Perm n, ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i)
        ≤ ∑ sumLeSum : Equiv.Perm n, E ^ Fintype.card n := by
        refine Finset.sum_le_sum fun τ _ => ?_
        have hs : ν (Equiv.Perm.sign τ • ∏ i, M (τ i) i) = ν (∏ i, M (τ i) i) := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h]
          · rw [one_smul]
          · rw [Units.neg_smul, one_smul, hν.map_neg]
        rw [hs]
        refine (prodBound_52 hν _ _).trans ?_
        exact (Finset.prod_le_pow_card _ _ _ fun i _ => hE _ _).trans_eq (by rw [Finset.card_univ])
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, smul_eq_mul]

end FilterCondition

private theorem supportCoeff_33 :
    MapZeroMapOneMapNegMapAddLeData (supportCoeff_28 (σ := Fin 3 →₀ ℕ) Int.natAbs) :=
  supportCoeff_30 natAbsInProof_20

private theorem supportCoeff_36 :
    MapZeroMapOneMapNegMapAddLeData (supportCoeff_28 (σ := Fin 3) (supportCoeff_28 (σ := Fin 3 →₀ ℕ) Int.natAbs)) :=
  supportCoeff_30 supportCoeff_33

private theorem supportCoeffLeUnivImage (δ : ℕ) (i : Fin 3) :
    supportCoeff_28 (supportCoeff_28 Int.natAbs) (pderiv i (mvPolynomialInProof_287 δ)) ≤ (univImage_5 δ).card * δ := by
  rw [mvPolynomialInProof_287, map_sum]
  refine (sumLeT supportCoeff_36 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ hμ => ?_
  rw [pderiv_monomial, supportCoeffIdentity_20 supportCoeff_33, one_mul]
  refine (supportCoeff_33.hMulBound_23 _ _).trans ?_
  have h1 : supportCoeff_28 Int.natAbs (X μ) = 1 := by
    rw [X, supportCoeffIdentity_20 natAbsInProof_20]
    rfl
  have h2 : ((μ i : ℕ) : MvPolynomial (Fin 3 →₀ ℕ) ℤ) = monomial 0 ((μ i : ℕ) : ℤ) := by
    rw [← C_apply, map_natCast]
  have h3 : μ i ≤ δ := by
    rw [Finset.mem_finsuppAntidiag] at hμ
    rw [← hμ.1]
    exact Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [h1, one_mul, h2, supportCoeffIdentity_20 natAbsInProof_20, Int.natAbs_natCast]
  exact h3

private theorem supportCoeffLeUnivImage_2 (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) (MvPolynomial (Fin 3 →₀ ℕ) ℤ)) (j : Fin 3) :
    supportCoeff_28 (supportCoeff_28 Int.natAbs) (mvPolynomialInProof_280 n α F j) ≤ (univImage_5 n).card * supportCoeff_28 (supportCoeff_28 Int.natAbs) F := by
  unfold mvPolynomialInProof_280
  refine (sumLeT supportCoeff_36 _ _).trans ?_
  rw [Finset.card_eq_sum_ones, Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [one_mul]
  split_ifs
  · rw [supportCoeffIdentity_20 supportCoeff_33]
    exact coeffLeSupportCoeff_4 supportCoeff_33 F μ
  · rw [supportCoeff_36.map_zero]
    exact Nat.zero_le _

private def univImageCard (δ : ℕ) : ℕ :=
  (univImage_5 δ).card * δ +
    6 * ((univImage_5 (δ - 1)).card * ((univImage_5 δ).card * δ)) ^ 3

private theorem supportCoeffBound_52 (δ : ℕ) (r : UnivImageCarrier δ) :
    supportCoeff_28 (supportCoeff_28 Int.natAbs) (mvPolynomialInProof_347 δ (mvPolynomialInProof_287 δ) r) ≤ univImageCard δ := by
  rcases r with ⟨i, β⟩ | α
  · simp only [mvPolynomialInProof_347]
    refine (supportCoeff_36.hMulBound_23 _ _).trans ?_
    rw [supportCoeffIdentity_20 supportCoeff_33, supportCoeff_33.map_one,
      one_mul]
    exact (supportCoeffLeUnivImage δ i).trans (Nat.le_add_right _ _)
  · simp only [mvPolynomialInProof_347]
    refine (detLeCard_30 supportCoeff_36 _
      (E := (univImage_5 (δ - 1)).card * ((univImage_5 δ).card * δ))
      fun i j => ?_).trans ?_
    · exact (supportCoeffLeUnivImage_2 _ _ _ _).trans
        (Nat.mul_le_mul_left _ (supportCoeffLeUnivImage δ i))
    · rw [Fintype.card_fin]
      exact Nat.le_add_left _ _

theorem supportLePow_2 {δ : ℕ} (hδ : 2 ≤ δ) :
    ∑ m ∈ (mvPolynomialInProof_323 δ).support, ((mvPolynomialInProof_323 δ).coeff m).natAbs ≤
      2 ^ (3 * δ) ^ 5 := by
  have hdetImpl : supportCoeff_28 Int.natAbs (mvPolynomialInProof_323 δ) ≤
      (Fintype.card (UnivImageCarrier_2 δ)).factorial * univImageCard δ ^ Fintype.card (UnivImageCarrier_2 δ) := by
    refine detLeCard_30 supportCoeff_33 _ fun c γ => ?_
    exact (coeffLeSupportCoeff_4 supportCoeff_33 _ γ.1).trans
      (supportCoeffBound_52 δ _)
  refine hdetImpl.trans ?_
  have hN : Fintype.card (UnivImageCarrier_2 δ) = (2 * δ - 2).choose 2 := by
    rw [Fintype.card_coe, univImageEqAdd, show 2 * δ - 4 + 2 = 2 * δ - 2 by omega]
  rw [hN]
  set N := (2 * δ - 2).choose 2
  have hpowImpl : ∀ a b : ℕ, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  have hcard : ∀ n, (univImage_5 n).card ≤ 2 ^ (n + 2) := fun n => by
    rw [univImageEqAdd]
    exact Nat.choose_le_two_pow _ _
  have hA : (univImage_5 δ).card * δ ≤ 2 ^ (2 * δ + 2) := by
    calc (univImage_5 δ).card * δ ≤ 2 ^ (δ + 2) * 2 ^ δ :=
          Nat.mul_le_mul (hcard δ) Nat.lt_two_pow_self.le
      _ = 2 ^ (2 * δ + 2) := by rw [← pow_add]; ring_nf
  have hB : (univImage_5 (δ - 1)).card * ((univImage_5 δ).card * δ) ≤
      2 ^ (3 * δ + 3) := by
    calc _ ≤ 2 ^ (δ + 1) * 2 ^ (2 * δ + 2) :=
          Nat.mul_le_mul ((hcard _).trans (hpowImpl _ _ (by omega))) hA
      _ = 2 ^ (3 * δ + 3) := by rw [← pow_add]; ring_nf
  have hE : univImageCard δ ≤ 2 ^ (9 * δ + 12) := by
    unfold univImageCard
    have h3 : ((univImage_5 (δ - 1)).card * ((univImage_5 δ).card * δ)) ^ 3 ≤
        2 ^ (9 * δ + 9) :=
      (Nat.pow_le_pow_left hB 3).trans_eq (by rw [← pow_mul]; ring_nf)
    have h4 : 2 ^ (2 * δ + 2) ≤ 2 ^ (9 * δ + 9) := hpowImpl _ _ (by omega)
    calc _ ≤ 2 ^ (9 * δ + 9) + 6 * 2 ^ (9 * δ + 9) := Nat.add_le_add (hA.trans h4) (by omega)
      _ ≤ 2 ^ (9 * δ + 12) := by
        have h8Impl : 2 ^ (9 * δ + 12) = 8 * 2 ^ (9 * δ + 9) := by
          rw [show 9 * δ + 12 = 3 + (9 * δ + 9) by omega, pow_add]
          norm_num
        omega
  have hN2 : N ≤ 2 ^ (2 * δ) :=
    (Nat.choose_le_two_pow _ _).trans (hpowImpl _ _ (by omega))
  have extInProof_11 : N ≤ 4 * δ ^ 2 :=
    (Nat.choose_le_pow _ _).trans (by
      calc (2 * δ - 2) ^ 2 ≤ (2 * δ) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * δ ^ 2 := by ring)
  have intermediateFieldInProof_132 : N * univImageCard δ ≤ 2 ^ (11 * δ + 12) :=
    (Nat.mul_le_mul hN2 hE).trans_eq (by rw [← pow_add]; ring_nf)
  have hexpImpl : (11 * δ + 12) * (4 * δ ^ 2) ≤ (3 * δ) ^ 5 := by
    have h2 : 4 ≤ δ ^ 2 := by nlinarith
    have h3 : 2 * δ ^ 2 ≤ δ ^ 3 := by nlinarith
    have h5 : 4 * δ ^ 3 ≤ δ ^ 5 := by nlinarith
    nlinarith
  calc N.factorial * univImageCard δ ^ N ≤ N ^ N * univImageCard δ ^ N :=
        Nat.mul_le_mul_right _ (Nat.factorial_le_pow N)
    _ = (N * univImageCard δ) ^ N := (mul_pow _ _ _).symm
    _ ≤ (2 ^ (11 * δ + 12)) ^ N := Nat.pow_le_pow_left intermediateFieldInProof_132 N
    _ = 2 ^ ((11 * δ + 12) * N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ (3 * δ) ^ 5 := hpowImpl _ _ ((Nat.mul_le_mul_left _ extInProof_11).trans hexpImpl)

end Arithmetic.MilnorWood.PlaneCurves.StepProofs.NumberFieldFinrankCondition_15.LeProdOfSubmultiplicativeChooseLeTheory
