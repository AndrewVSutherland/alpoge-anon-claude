module
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
namespace CharZeroDerivationCondition_13
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition

variable {n : ℕ}

private theorem aevalEqOptionEquivLeft_2 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    aeval (fun o => o.elim x y) H = (optionEquivLeft ℤ σ H).eval₂ (aeval y).toRingHom x := by
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some, Polynomial.eval₂_mul]

private theorem optionEquivLeftEqPolynomial_2 {σ : Type} (P : MvPolynomial (Option σ) ℤ) :
    optionEquivLeft ℤ σ (pderiv none P) = Polynomial.derivative (optionEquivLeft ℤ σ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o <;> simp [hp, Derivation.leibniz, optionEquivLeft_X_none, optionEquivLeft_X_some,
      Polynomial.derivative_mul, pderiv_X, Pi.single_apply] <;> ring

private theorem aevalIdentity_42 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (z : Fin n → K)
    (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0) (P : MvPolynomial (Option (Fin n)) ℤ) :
    D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P) * D y +
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv (some i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have h : D (a : K) = 0 := by
      have h' := D.map_algebraMap (a : ℚ)
      simpa only [eq_ratCast, Rat.cast_intCast] using h'
    simp [algebraMap_int_eq, eq_intCast, h]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    cases o with
    | none =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X none : MvPolynomial (Option (Fin n)) ℤ) = y := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      simp <;> ring
    | some j =>
      have hx : aeval (fun o : Option (Fin n) => o.elim y z) (X (some j) : MvPolynomial (Option (Fin n)) ℤ) = z j := by simp
      rw [map_mul, hx, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hz j]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hx, pderiv_X, Pi.single_apply]
      by_cases hij : i = j
      · subst hij; simp <;> ring
      · simp [hij, Ne.symm hij] <;> ring

private def mvPolynomialInProof_1006 (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n)
    (P : MvPolynomial (Option (Fin n)) ℤ) : MvPolynomial (Option (Fin n)) ℤ :=
  pderiv (some i) P * pderiv none H - pderiv none P * pderiv (some i) H

private def aevalDistinct_3 (H : MvPolynomial (Option (Fin n)) ℤ) (i : Fin n) :
    ℕ → MvPolynomial (Option (Fin n)) ℤ
  | 0 => X none
  | k + 1 => pderiv none H * mvPolynomialInProof_1006 H i (aevalDistinct_3 H i k) -
      C (2 * k : ℤ) * aevalDistinct_3 H i k * mvPolynomialInProof_1006 H i (pderiv none H)

private theorem aevalIdentity_821 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (P : MvPolynomial (Option (Fin n)) ℤ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) *
        D (aeval (fun o : Option (Fin n) => o.elim y z) P) =
      aeval (fun o : Option (Fin n) => o.elim y z) (mvPolynomialInProof_1006 H i P) := by
  have h0 := aevalIdentity_42 D z y i hz H
  rw [hH, map_zero] at h0
  rw [aevalIdentity_42 D z y i hz P, mvPolynomialInProof_1006, map_sub, map_mul, map_mul]
  linear_combination (-(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none P))) * h0

private theorem powIdentity_1110 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K) (q : K) (m : ℕ) :
    q * D (q ^ m) = m * q ^ m * D q := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    push_cast
    linear_combination q * ih

private theorem aevalIdentity_275 {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (z : Fin n → K) (y : K) (i : Fin n) (hz : ∀ j, D (z j) = if i = j then 1 else 0)
    {H : MvPolynomial (Option (Fin n)) ℤ} (hH : aeval (fun o : Option (Fin n) => o.elim y z) H = 0)
    (k : ℕ) :
    aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D^[k] y =
      aeval (fun o : Option (Fin n) => o.elim y z) (aevalDistinct_3 H i k) := by
  induction k with
  | zero => simp [aevalDistinct_3]
  | succ k ih =>
    have e1 := aevalIdentity_821 D z y i hz hH (aevalDistinct_3 H i k)
    have e2 := aevalIdentity_821 D z y i hz hH (pderiv none H)
    have e3Impl := powIdentity_1110 D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) (2 * k)
    have e4 : D (aeval (fun o : Option (Fin n) => o.elim y z) (aevalDistinct_3 H i k)) =
        aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k) * D (D^[k] y) +
          D^[k] y * D (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ^ (2 * k)) := by
      rw [← ih, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [Function.iterate_succ_apply', aevalDistinct_3, map_sub, map_mul, map_mul, map_mul, ← e1, ← e2,
      aeval_C]
    simp only [algebraMap_int_eq, eq_intCast] at *
    push_cast at *
    rw [← ih] at e4 ⊢
    linear_combination -(aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) ^ 2 * e4 -
      (D^[k] y) * (aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H)) * e3Impl

private theorem totalDegreeLeSupportCoeff_7 {σ : Type} {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R)) : R.totalDegree ≤ 2 * g ∧ supportCoeff R ≤ 2 ^ (2 * g) := by
  set q := optionEquivLeft ℤ σ R
  rw [rEqRange R]
  have htermImpl : ∀ k ∈ Finset.range (q.natDegree + 1),
      (rename some (q.coeff k) * X none ^ k).totalDegree ≤ 2 * g ∧
        supportCoeff (rename some (q.coeff k) * X none ^ k) ≤ 2 ^ g := fun k hk => by
    have hk' : k ≤ g := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hR.1
    have hq := boundedDegreeRename (hR.2 k) (some : σ → Option σ)
    refine ⟨(totalDegree_mul _ _).trans ?_, (supportCoeffBound_2 _ _).trans ?_⟩
    · rw [totalDegree_X_pow]
      have := hq.1
      omega
    · rw [X_pow_eq_monomial, supportCoeffLeNatAbs, Int.natAbs_one, mul_one]
      exact hq.2
  obtain ⟨h1, h2⟩ := infinitePlaceLeLogHeight _ _ htermImpl
  refine ⟨h1, h2.trans ?_⟩
  rw [Finset.card_range]
  calc (q.natDegree + 1) * 2 ^ g ≤ 2 ^ g * 2 ^ g :=
        Nat.mul_le_mul_right _ ((Nat.succ_le_succ hR.1).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem mvPolynomialLeSupportCoeff_7 {H P : MvPolynomial (Option (Fin n)) ℤ} {g a M : ℕ} (i : Fin n)
    (hderImpl : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ supportCoeff (pderiv o H) ≤ 2 ^ (4 * g))
    (ha : P.totalDegree ≤ a) (hM : supportCoeff P ≤ M) :
    (mvPolynomialInProof_1006 H i P).totalDegree ≤ a + 2 * g ∧
      supportCoeff (mvPolynomialInProof_1006 H i P) ≤ 2 * (a * M * 2 ^ (4 * g)) := by
  have hp : ∀ o, (pderiv o P).totalDegree ≤ a ∧ supportCoeff (pderiv o P) ≤ a * M := fun o =>
    ⟨(pderivEqZero P o).trans ha, (supportCoeffLeTotalDegree P o).trans (Nat.mul_le_mul ha hM)⟩
  have htermImpl : ∀ o o', (pderiv o P * pderiv o' H).totalDegree ≤ a + 2 * g ∧
      supportCoeff (pderiv o P * pderiv o' H) ≤ a * M * 2 ^ (4 * g) := fun o o' =>
    ⟨(totalDegree_mul _ _).trans (add_le_add (hp o).1 (hderImpl o').1),
      (supportCoeffBound_2 _ _).trans (Nat.mul_le_mul (hp o).2 (hderImpl o').2)⟩
  unfold mvPolynomialInProof_1006
  rw [sub_eq_add_neg]
  refine ⟨(totalDegree_add _ _).trans (max_le (htermImpl _ _).1 ((totalDegree_neg _).le.trans (htermImpl _ _).1)),
    (supportCoeffBound_3 _ _).trans ?_⟩
  rw [supportCoeffIdentity]
  have h1 := (htermImpl (some i) none).2
  have h2 := (htermImpl none (some i)).2
  omega

private theorem aevalDistinctLeSupportCoeff {H : MvPolynomial (Option (Fin n)) ℤ} {g : ℕ} (i : Fin n)
    (hderImpl : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ supportCoeff (pderiv o H) ≤ 2 ^ (4 * g)) (k : ℕ) :
    (aevalDistinct_3 H i k).totalDegree ≤ 1 + 4 * g * k ∧
      supportCoeff (aevalDistinct_3 H i k) ≤ 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) := by
  induction k with
  | zero => simp [aevalDistinct_3, X, supportCoeffLeNatAbs]
  | succ k ih =>
    obtain ⟨ha, hM⟩ := ih
    obtain ⟨hd1Impl, hn1⟩ := mvPolynomialLeSupportCoeff_7 i hderImpl ha hM
    obtain ⟨hd2Impl, hn2⟩ := mvPolynomialLeSupportCoeff_7 i hderImpl (hderImpl none).1 (hderImpl none).2
    have hLtOfLtOfLeIdentity : 1 ≤ 2 ^ (4 * g) := Nat.one_le_two_pow
    have hC : supportCoeff (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) = 2 * k := by
      rw [C_apply, supportCoeffLeNatAbs]; omega
    have carrierInProof_16 : (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ).totalDegree = 0 := totalDegree_C _
    rw [aevalDistinct_3, sub_eq_add_neg]
    constructor
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        have := (hderImpl none).1
        nlinarith
      · rw [totalDegree_neg]
        refine (totalDegree_mul _ _).trans ?_
        have h3 := (totalDegree_mul (C (2 * k : ℤ) : MvPolynomial (Option (Fin n)) ℤ) (aevalDistinct_3 H i k))
        nlinarith
    · have hN := (supportCoeffBound_3 _ _).trans (add_le_add ((supportCoeffBound_2 _ _).trans
        (Nat.mul_le_mul (hderImpl none).2 hn1)) ((supportCoeffIdentity _).le.trans ((supportCoeffBound_2 _ _).trans
          (Nat.mul_le_mul ((supportCoeffBound_2 _ _).trans (Nat.mul_le_mul hC.le hM)) hn2))))
      refine hN.trans ?_
      have hE : 2 + 16 * g * k ≤ 2 ^ (2 + 16 * g * k) := Nat.lt_two_pow_self.le
      have coefficientNormMvPolynomial : 2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g) = 2 ^ (12 * g) := by
        rw [← pow_add, ← pow_add]; ring_nf
      calc 2 ^ (4 * g) * (2 * ((1 + 4 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (4 * g))) +
            2 * k * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 * (2 * g * 2 ^ (4 * g) * 2 ^ (4 * g)))
          = (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * (2 ^ (4 * g) * 2 ^ (4 * g)) := by
            ring
        _ ≤ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) *
            (2 ^ (4 * g) * 2 ^ (4 * g) * 2 ^ (4 * g)) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hLtOfLtOfLeIdentity)
        _ ≤ 2 ^ (2 + 16 * g * k) * 2 ^ (k * (12 * g + 2) + 16 * g * k ^ 2) * 2 ^ (12 * g) := by
            rw [coefficientNormMvPolynomial]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hE)
        _ = 2 ^ (2 + 16 * g * k + (k * (12 * g + 2) + 16 * g * k ^ 2) + 12 * g) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ ((k + 1) * (12 * g + 2) + 16 * g * (k + 1) ^ 2) :=
            Nat.pow_le_pow_right (by norm_num) (by nlinarith)

end CharZeroDerivationCondition_13

open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.MvPolynomialBoundedDegreeCondition CharZeroDerivationCondition_13 in
theorem optionEquivLeftAeval : CharZeroDerivationCondition_13 := by
  intro K _ _ n g k z D i y W hD hgen hW
  have hz : ∀ j, D i (z j) = if i = j then 1 else 0 := hD i
  set H := (optionEquivLeft ℤ (Fin n)).symm W with hPInProof_3
  have hHW : optionEquivLeft ℤ (Fin n) H = W := by simp [hPInProof_3]
  have hvalImpl : ∀ P, aeval (fun o : Option (Fin n) => o.elim y z) P =
      (optionEquivLeft ℤ (Fin n) P).eval₂ (aeval z).toRingHom y := aevalEqOptionEquivLeft_2 z y
  have hH0 : aeval (fun o : Option (Fin n) => o.elim y z) H = 0 := by
    rw [hvalImpl, hHW]; exact hgen.2.1
  have hQ : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) = subalgebraMetric z y W.derivative := by
    rw [hvalImpl, optionEquivLeftEqPolynomial_2, hHW]; rfl
  have hAevalGtElim : aeval (fun o : Option (Fin n) => o.elim y z) (pderiv none H) ≠ 0 := hQ ▸ hgen.2.2.1
  have boundedDegree_138 := totalDegreeLeSupportCoeff_7 (R := H) (hHW ▸ hW)
  have hderImpl : ∀ o, (pderiv o H).totalDegree ≤ 2 * g ∧ supportCoeff (pderiv o H) ≤ 2 ^ (4 * g) := fun o =>
    ⟨(pderivEqZero H o).trans boundedDegree_138.1, (supportCoeffLeTotalDegree H o).trans (by
      calc H.totalDegree * supportCoeff H ≤ 2 ^ (2 * g) * 2 ^ (2 * g) :=
            Nat.mul_le_mul (boundedDegree_138.1.trans Nat.lt_two_pow_self.le) boundedDegree_138.2
        _ = 2 ^ (4 * g) := by rw [← pow_add]; ring_nf)⟩
  have hQb : Bounded (4 * g) (pderiv none H) := ⟨(hderImpl none).1.trans (by omega), (hderImpl none).2⟩
  have hB : 8 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧ 1 + 4 * g * k ≤ 30 * (g + k + 1) ^ 3 ∧
      k * (12 * g + 2) + 16 * g * k ^ 2 ≤ 30 * (g + k + 1) ^ 3 := by
    obtain ⟨s, hs⟩ : ∃ s, s = g + k + 1 := ⟨_, rfl⟩
    rw [← hs]
    have hg : g ≤ s := by omega
    have hk : k ≤ s := by omega
    have h1 : 1 ≤ s := by omega
    have hgk : g * k ≤ s * s := Nat.mul_le_mul hg hk
    have hPowEqBy_386 : g * k ^ 2 ≤ s * s * s := by
      rw [sq, ← mul_assoc]; exact Nat.mul_le_mul (Nat.mul_le_mul hg hk) hk
    have hss : s * s ≤ s * s * s := Nat.le_mul_of_pos_right _ h1
    have hsq : s ≤ s * s := Nat.le_mul_of_pos_right _ h1
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩
  obtain ⟨hn1, hn2⟩ := aevalDistinctLeSupportCoeff (n := n) i hderImpl k
  refine ⟨⟨aevalDistinct_3 H i k, pderiv none H ^ (2 * k), ⟨hn1.trans hB.2.1,
    hn2.trans (Nat.pow_le_pow_right (by norm_num) hB.2.2)⟩, boundedDegree (by nlinarith [hB.1]) (boundedDegree_4 hQb (2 * k)),
    by rw [map_pow]; exact pow_ne_zero _ hAevalGtElim, by rw [map_pow]; exact aevalIdentity_275 (D i) z y i hz hH0 k⟩,
    ⟨pderiv none H, 1, hQb, ⟨by simp, by simp [Nat.one_le_two_pow]⟩, by simp, by simp [hQ]⟩⟩

end Arithmetic.DivisorialModels
