module
public import P.VojtaSharpForm.JacobianHeightDescent.OpenImmersionRestriction2

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Polynomial Arithmetic.V.EffectiveForm

private structure SizeSizeZeroSizeOneSizeZeroData (R : Type) [CommRing R] where
  size : R → ℕ
  size_zero : size 0 = 0
  sizeIdentity_2 : ∀ a, size (-a) = size a
  sizeLeMax : ∀ a b, size (a + b) ≤ size a + size b
  sizeIdentity : ∀ a b, size (a * b) ≤ size a * size b
  size_one : size 1 ≤ 1

variable {R : Type} [CommRing R]

private lemma SizeSizeZeroSizeOneSizeZeroData.sizeIdentity_3 (N : SizeSizeZeroSizeOneSizeZeroData R) (a b : R) : N.size (a - b) ≤ N.size a + N.size b
    := by
  rw [sub_eq_add_neg, ← N.sizeIdentity_2 b]; exact N.sizeLeMax _ _

private lemma SizeSizeZeroSizeOneSizeZeroData.sizeBound_5 (N : SizeSizeZeroSizeOneSizeZeroData R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [N.size_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (N.sizeLeMax _ _).trans (Nat.add_le_add_left ih _)

private lemma SizeSizeZeroSizeOneSizeZeroData.sizeBound_9 (N : SizeSizeZeroSizeOneSizeZeroData R) {ι : Type} (s : Finset ι) (f : ι → R) :
    N.size (∏ i ∈ s, f i) ≤ ∏ i ∈ s, N.size (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using N.size_one
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (N.sizeIdentity _ _).trans (Nat.mul_le_mul_left _ ih)

private lemma SizeSizeZeroSizeOneSizeZeroData.sizeIdentity_22 (N : SizeSizeZeroSizeOneSizeZeroData R) (u : ℤˣ) (x : R) : N.size (u • x) =
    N.size x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [one_smul]
  · rw [Units.neg_smul, one_smul, N.sizeIdentity_2]

private def sizeNatAbs : SizeSizeZeroSizeOneSizeZeroData ℤ where
  size := Int.natAbs
  size_zero := rfl
  sizeIdentity_2 := Int.natAbs_neg
  sizeLeMax := Int.natAbs_add_le
  sizeIdentity a b := (Int.natAbs_mul a b).le
  size_one := le_rfl

private def supportCoeff_34 {σ : Type} (N : R → ℕ) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) : ℕ :=
  ∑ a ∈ P.support, N (P.coeff a) * w a

variable {σ : Type}

private lemma supportCoeffEqSize_2 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) {P : MvPolynomial σ
    R} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : supportCoeff_34 N.size w P = ∑ a ∈ s, N.size (P.coeff a) * w a := by
  refine Finset.sum_subset h fun a _ ha => ?_
  rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]

private lemma sizeLeSupportCoeff (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) (a
    : σ →₀ ℕ) :
    N.size (P.coeff a) * w a ≤ supportCoeff_34 N.size w P := by
  by_cases ha : a ∈ P.support
  · exact Finset.single_le_sum (f := fun a => N.size (P.coeff a) * w a)
      (fun _ _ => Nat.zero_le _) ha
  · rw [show P.coeff a = 0 by simpa using ha, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma supportCoeffBound_61 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (hN : ∀ r : R, r ≠ 0 → 1
    ≤ N.size r) {P : MvPolynomial σ R}
    {a : σ →₀ ℕ} (ha : a ∈ P.support) : w a ≤ supportCoeff_34 N.size w P :=
  calc w a ≤ N.size (P.coeff a) * w a := Nat.le_mul_of_pos_left _ (hN _ (by simpa using ha))
    _ ≤ _ := sizeLeSupportCoeff N w P a

private lemma supportCoeffBound_50 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (P Q : MvPolynomial σ R) :
    supportCoeff_34 N.size w (P + Q) ≤ supportCoeff_34 N.size w P + supportCoeff_34 N.size w Q := by
  classical
  rw [supportCoeffEqSize_2 N w (MvPolynomial.support_add (p := P) (q := Q)),
    supportCoeffEqSize_2 N w (Finset.subset_union_left : P.support ⊆ P.support ∪ Q.support),
    supportCoeffEqSize_2 N w (Finset.subset_union_right : Q.support ⊆ P.support ∪ Q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.sizeLeMax (P.coeff a) (Q.coeff a))

private lemma supportCoeffIdentity_21 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (P : MvPolynomial σ R) :
    supportCoeff_34 N.size w (-P) = supportCoeff_34 N.size w P := by
  simp [supportCoeff_34, N.sizeIdentity_2]

private lemma supportCoeffLeSize_2 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (a : σ →₀ ℕ) (r : R) :
    supportCoeff_34 N.size w (MvPolynomial.monomial a r) ≤ N.size r * w a := by
  classical
  rw [supportCoeffEqSize_2 N w MvPolynomial.support_monomial_subset]
  simp

private lemma supportCoeffBound_69 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) {ι : Type} (s : Finset ι) (f :
    ι → MvPolynomial σ R) :
    supportCoeff_34 N.size w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, supportCoeff_34 N.size w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [supportCoeff_34]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_50 N w _ _).trans (Nat.add_le_add_left ih _)

private lemma supportCoeffBound_55 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (hw : ∀ a b, w (a + b) ≤ w a *
    w b) (P Q : MvPolynomial σ R) :
    supportCoeff_34 N.size w (P * Q) ≤ supportCoeff_34 N.size w P * supportCoeff_34 N.size w Q := by
  have h : P * Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      MvPolynomial.monomial (a + b) (P.coeff a * Q.coeff b) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [MvPolynomial.monomial_mul_monomial]
  have e : supportCoeff_34 N.size w P * supportCoeff_34 N.size w Q = ∑ a ∈ P.support, ∑ b ∈ Q.support,
      (N.size (P.coeff a) * w a) * (N.size (Q.coeff b) * w b) := by
    rw [supportCoeff_34, supportCoeff_34, Finset.sum_mul_sum]
  rw [h, e]
  refine (supportCoeffBound_69 N w _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (supportCoeffBound_69 N w _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  refine (supportCoeffLeSize_2 N w _ _).trans ?_
  calc N.size (P.coeff a * Q.coeff b) * w (a + b)
      ≤ (N.size (P.coeff a) * N.size (Q.coeff b)) * (w a * w b) :=
        Nat.mul_le_mul (N.sizeIdentity _ _) (hw _ _)
    _ = _ := by ring

private lemma supportCoeffLeSize_3 (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (r : R) : supportCoeff_34 N.size w
    (MvPolynomial.C r) ≤ N.size r * w 0 := by
  rw [MvPolynomial.C_apply]; exact supportCoeffLeSize_2 N w 0 r

private def SizeSizeZeroSizeOneSizeZeroData.lift (N : SizeSizeZeroSizeOneSizeZeroData R) (w : (σ →₀ ℕ) → ℕ) (finsuppStrictBound : w 0 ≤ 1) (hw : ∀ a b, w (a +
    b) ≤ w a * w b) :
    SizeSizeZeroSizeOneSizeZeroData (MvPolynomial σ R) where
  size := supportCoeff_34 N.size w
  size_zero := by simp [supportCoeff_34]
  sizeIdentity_2 := supportCoeffIdentity_21 N w
  sizeLeMax := supportCoeffBound_50 N w
  sizeIdentity := supportCoeffBound_55 N w hw
  size_one := by
    rw [← MvPolynomial.C_1]
    exact (supportCoeffLeSize_3 N w 1).trans (by simpa using Nat.mul_le_mul N.size_one finsuppStrictBound)

private def sumInProof_16 (t : ℕ) (a : σ →₀ ℕ) : ℕ := t ^ (a.sum fun _ e => e)

private lemma sumLeOne_19 (t : ℕ) : sumInProof_16 t (0 : σ →₀ ℕ) ≤ 1 := by simp [sumInProof_16]

private lemma sumBound_192 (t : ℕ) (a b : σ →₀ ℕ) :
    sumInProof_16 t (a + b) ≤ sumInProof_16 t a * sumInProof_16 t b := by
  rw [sumInProof_16, sumInProof_16, sumInProof_16,
    Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), pow_add]

private def mvPolynomialInProof_105 {γ : Type} (t : ℕ) : SizeSizeZeroSizeOneSizeZeroData (MvPolynomial γ ℤ) :=
  sizeNatAbs.lift (sumInProof_16 t) (sumLeOne_19 t) (sumBound_192 t)

private lemma oneLeSize_3 (r : ℤ) (hr : r ≠ 0) : 1 ≤ sizeNatAbs.size r := Int.natAbs_pos.mpr hr

private lemma oneLeMvPolynomial_2 {γ : Type} (t : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : r ≠ 0) :
    1 ≤ (mvPolynomialInProof_105 t).size r := by
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hr
  have h1 : 1 ≤ sumInProof_16 t a := Nat.one_le_pow _ _ ht
  exact (supportCoeffBound_61 sizeNatAbs (sumInProof_16 t) oneLeSize_3
    (by simpa using ha : a ∈ r.support)).trans' h1

private lemma mvPolynomialLePow_21 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (r : MvPolynomial γ ℤ) (hr : Bounded b
    r) :
    (mvPolynomialInProof_105 t).size r ≤ 2 ^ b * t ^ b := by
  change ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ (a.sum fun _ e => e) ≤ _
  calc _ ≤ ∑ a ∈ r.support, (r.coeff a).natAbs * t ^ b := Finset.sum_le_sum fun a ha =>
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right ht ((MvPolynomial.le_totalDegree ha).trans
            hr.1))
    _ = (∑ a ∈ r.support, (r.coeff a).natAbs) * t ^ b := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ hr.2

private lemma mvPolynomialLeM {γ : Type} (t m : ℕ) : (mvPolynomialInProof_105 t).size (m : MvPolynomial γ ℤ) ≤ m := by
  have e : (m : MvPolynomial γ ℤ) = MvPolynomial.C (m : ℤ) := (map_natCast _ m).symm
  rw [e]
  exact (supportCoeffLeSize_3 sizeNatAbs (sumInProof_16 t) _).trans (by simp [sizeNatAbs, sumInProof_16])

private lemma mvPolynomialLePow_20 {γ : Type} (t b : ℕ) (ht : 1 ≤ t) (g : Polynomial (MvPolynomial γ ℤ))
    (hg : NatDegreeBoundedDegreeCondition b g) (m k : ℕ) : (mvPolynomialInProof_105 t).size ((hasseDeriv m g).coeff k) ≤ 4 ^ b * t ^ b
        := by
  rw [hasseDeriv_coeff]
  by_cases hk : k + m ≤ b
  · refine ((mvPolynomialInProof_105 t).sizeIdentity _ _).trans ?_
    have h1 : (mvPolynomialInProof_105 t).size (((k + m).choose m : ℕ) : MvPolynomial γ ℤ) ≤ 2 ^ b :=
      (mvPolynomialLeM t _).trans ((Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by
          norm_num) hk))
    calc _ ≤ 2 ^ b * (2 ^ b * t ^ b) := Nat.mul_le_mul h1 (mvPolynomialLePow_21 t b ht _ (hg.2 _))
      _ = 4 ^ b * t ^ b := by rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]; ring
  · rw [coeff_eq_zero_of_natDegree_lt (by have := hg.1; omega), mul_zero, (mvPolynomialInProof_105 t).size_zero]
    exact Nat.zero_le _


private lemma SizeSizeZeroSizeOneSizeZeroData.sizeBound_7 (N : SizeSizeZeroSizeOneSizeZeroData R) (a : R) (k : ℕ) :
    N.size (a ^ k) ≤ N.size a ^ k := by
  induction k with
  | zero => simpa using N.size_one
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (N.sizeIdentity _ _).trans (Nat.mul_le_mul_right _ ih)

private def supportCoeff_21 (N : R → ℕ) (s : ℕ) (p : R[X]) : ℕ := ∑ k ∈ p.support, N (p.coeff k) * s ^ k

private lemma supportCoeffEqSize (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) {p : R[X]} {t : Finset ℕ}
    (h : p.support ⊆ t) : supportCoeff_21 N.size s p = ∑ k ∈ t, N.size (p.coeff k) * s ^ k := by
  refine Finset.sum_subset h fun k _ hk => ?_
  rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]

private lemma sizeLeSupportCoeff_2 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p : R[X]) (k : ℕ) :
    N.size (p.coeff k) * s ^ k ≤ supportCoeff_21 N.size s p := by
  by_cases hk : k ∈ p.support
  · exact Finset.single_le_sum (f := fun k => N.size (p.coeff k) * s ^ k)
      (fun _ _ => Nat.zero_le _) hk
  · rw [show p.coeff k = 0 by simpa using hk, N.size_zero, zero_mul]; exact Nat.zero_le _

private lemma supportCoeffBound_39 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p q : R[X]) :
    supportCoeff_21 N.size s (p + q) ≤ supportCoeff_21 N.size s p + supportCoeff_21 N.size s q := by
  classical
  rw [supportCoeffEqSize N s (Polynomial.support_add (p := p) (q := q)),
    supportCoeffEqSize N s (Finset.subset_union_left : p.support ⊆ p.support ∪ q.support),
    supportCoeffEqSize N s (Finset.subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← add_mul]
  exact Nat.mul_le_mul_right _ (by simpa using N.sizeLeMax (p.coeff k) (q.coeff k))

private lemma supportCoeffIdentity_8 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p : R[X]) :
    supportCoeff_21 N.size s (-p) = supportCoeff_21 N.size s p := by
  simp [supportCoeff_21, N.sizeIdentity_2]

private lemma supportCoeffLeSize (N : SizeSizeZeroSizeOneSizeZeroData R) (s k : ℕ) (r : R) :
    supportCoeff_21 N.size s (monomial k r) ≤ N.size r * s ^ k := by
  classical
  rw [supportCoeffEqSize N s (Polynomial.support_monomial_subset k r)]
  simp

private lemma supportCoeffBound_60 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) {ι : Type} (u : Finset ι) (f : ι → R[X]) :
    supportCoeff_21 N.size s (∑ i ∈ u, f i) ≤ ∑ i ∈ u, supportCoeff_21 N.size s (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [supportCoeff_21]
  | @insert i u hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (supportCoeffBound_39 N s _ _).trans (Nat.add_le_add_left ih _)

private lemma supportCoeffBound_31 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (p q : R[X]) :
    supportCoeff_21 N.size s (p * q) ≤ supportCoeff_21 N.size s p * supportCoeff_21 N.size s q := by
  have h : p * q = ∑ i ∈ p.support, ∑ j ∈ q.support, monomial (i + j) (p.coeff i * q.coeff j) := by
    conv_lhs => rw [p.as_sum_support, q.as_sum_support]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have e : supportCoeff_21 N.size s p * supportCoeff_21 N.size s q = ∑ i ∈ p.support, ∑ j ∈ q.support,
      (N.size (p.coeff i) * s ^ i) * (N.size (q.coeff j) * s ^ j) := by
    rw [supportCoeff_21, supportCoeff_21, Finset.sum_mul_sum]
  rw [h, e]
  refine (supportCoeffBound_60 N s _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (supportCoeffBound_60 N s _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine (supportCoeffLeSize N s _ _).trans ?_
  calc N.size (p.coeff i * q.coeff j) * s ^ (i + j)
      ≤ (N.size (p.coeff i) * N.size (q.coeff j)) * (s ^ i * s ^ j) :=
        Nat.mul_le_mul (N.sizeIdentity _ _) (pow_add s i j).le
    _ = _ := by ring

private def SizeSizeZeroSizeOneSizeZeroData.mvPolynomialTrivSqZeroExt (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) : SizeSizeZeroSizeOneSizeZeroData R[X] where
  size := supportCoeff_21 N.size s
  size_zero := by simp [supportCoeff_21]
  sizeIdentity_2 := supportCoeffIdentity_8 N s
  sizeLeMax := supportCoeffBound_39 N s
  sizeIdentity := supportCoeffBound_31 N s
  size_one := by
    rw [← monomial_zero_one]
    exact (supportCoeffLeSize N s 0 1).trans (by simpa using N.size_one)

private lemma sizeBound_38 (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) (r : R) :
    (N.mvPolynomialTrivSqZeroExt s).size (C r) ≤ N.size r := by
  rw [← monomial_zero_left]
  exact (supportCoeffLeSize N s 0 r).trans (by simp)

private lemma sizeLeS (N : SizeSizeZeroSizeOneSizeZeroData R) (s : ℕ) : (N.mvPolynomialTrivSqZeroExt s).size (X : R[X]) ≤ s := by
  rw [← monomial_one_one_eq_X]
  exact (supportCoeffLeSize N s 1 1).trans (by simpa using Nat.mul_le_mul_right s N.size_one)

private lemma sizeLeFactorial {A : Type} [CommRing A] (S : SizeSizeZeroSizeOneSizeZeroData A) (f g : A[X]) (m n FInProof KerIsOfFinAddOrderRangeKerData : ℕ)
    (hf : ∀ k, S.size (f.coeff k) ≤ FInProof) (hg : ∀ k, S.size (g.coeff k) ≤ KerIsOfFinAddOrderRangeKerData) :
    S.size (resultant f g m n) ≤ (m + n).factorial * (KerIsOfFinAddOrderRangeKerData ^ m * FInProof ^ n) := by
  have htermImpl : ∀ p : Equiv.Perm (Fin (m + n)),
      S.size (Equiv.Perm.sign p • ∏ i, sylvester f g m n (p i) i) ≤ KerIsOfFinAddOrderRangeKerData ^ m * FInProof ^ n := by
    intro p
    rw [S.sizeIdentity_22]
    refine (S.sizeBound_9 _ _).trans ?_
    rw [Fin.prod_univ_add]
    refine Nat.mul_le_mul ?_ ?_
    · calc _ ≤ ∏ _i : Fin m, KerIsOfFinAddOrderRangeKerData := Finset.prod_le_prod fun i _ => ?_
        _ = KerIsOfFinAddOrderRangeKerData ^ m := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_left]
      split_ifs
      · exact hg _
      · rw [S.size_zero]; exact Nat.zero_le _
    · calc _ ≤ ∏ _i : Fin n, FInProof := Finset.prod_le_prod fun i _ => ?_
        _ = FInProof ^ n := by simp
      simp only [sylvester, Matrix.of_apply, Fin.addCases_right]
      split_ifs
      · exact hf _
      · rw [S.size_zero]; exact Nat.zero_le _
  rw [resultant, Matrix.det_apply]
  refine (S.sizeBound_5 _ _).trans ?_
  calc _ ≤ ∑ _p : Equiv.Perm (Fin (m + n)), KerIsOfFinAddOrderRangeKerData ^ m * FInProof ^ n := Finset.sum_le_sum fun p _ => htermImpl p
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

private lemma hasseDerivLeSum {A : Type} [CommRing A] {n : ℕ} (g : A[X])
    (e : Fin n → ℕ) (hg : g.natDegree ≤ n) :
    (∏ m : Fin n, hasseDeriv m g ^ e m).natDegree ≤ n * ∑ m, e m := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m _ => natDegree_pow_le.trans ?_
  calc e m * (hasseDeriv m g).natDegree ≤ e m * n :=
        Nat.mul_le_mul_left _ ((natDegree_hasseDeriv_le _ _).trans (by omega))
    _ = n * e m := mul_comm _ _

private lemma prodIdentity_168 {Ω : Type} [Field Ω] {n : ℕ} (b : ℕ) (a : Ω) (x : Fin n → Ω)
    (e : Fin n → ℕ) (hb : n * ∑ m, e m ≤ b) : polynomialInProof_39 b (polynomialInProof_23 a x) e =
      C (a ^ b) * ∏ i, (1 - X * C (∏ m : Fin n, polynomialHasseDeriv a x m i ^ e m)) := by
  have hdegImpl : (polynomialInProof_23 a x).natDegree ≤ n := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hn : (1 - C X * (∏ m : Fin n, hasseDeriv m (polynomialInProof_23 a x) ^ e m).map
      (C : Ω →+* Polynomial Ω)).natDegree ≤ b := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    refine (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans ?_)
    exact (hasseDerivLeSum _ e hdegImpl).trans hb
  unfold polynomialInProof_39
  set h := (1 - C X * (∏ m : Fin n, hasseDeriv m (polynomialInProof_23 a x) ^ e m).map
    (C : Ω →+* Polynomial Ω)) with hh
  have hmapImpl : (polynomialInProof_23 a x).map (C : Ω →+* Polynomial Ω) = C (C a) * ∏ i, (X - C (C (x i))) := by
    simp [polynomialInProof_23, Polynomial.map_prod]
  have hmonImpl : (∏ i : Fin n, (X - C (C (x i) : Polynomial Ω))).natDegree = n := by
    rw [natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
    simp
  have hprodImpl := resultant_prod_left Finset.univ
    (fun i : Fin n => X - C (C (x i) : Polynomial Ω)) h b (by simp) hn
  rw [hmonImpl] at hprodImpl
  rw [hmapImpl, resultant_C_mul_left, hprodImpl, C_pow]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hn, hh]
  simp [eval_prod, polynomialHasseDeriv, Polynomial.eval_map, Polynomial.eval₂_at_apply]

private lemma mapRingHomUnfoldEq {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (b : ℕ) (g : Polynomial R) (e : Fin n → ℕ) :
    polynomialInProof_39 b (g.map φ) e = (polynomialInProof_39 b g e).map φ := by
  rw [show (polynomialInProof_39 b g e).map φ = mapRingHom φ (polynomialInProof_39 b g e) from rfl]
  unfold polynomialInProof_39
  rw [← resultant_map_map]
  congr 1
  · rw [Polynomial.map_map, Polynomial.map_map, mapRingHom_comp_C]
  · simp only [Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul, Polynomial.map_C,
      coe_mapRingHom, Polynomial.map_X, Polynomial.map_map, mapRingHom_comp_C,
      Polynomial.map_prod, Polynomial.map_pow, hasseDeriv_map]

private lemma mvPolynomialLePow_16 {γ : Type} {n b : ℕ} (t : ℕ) (ht : 1 ≤ t)
    (g : Polynomial (MvPolynomial γ ℤ)) (e : Fin n → ℕ) (he : ∑ m, e m ≤ b)
    (hg : NatDegreeBoundedDegreeCondition b g) (k : ℕ) :
    (mvPolynomialInProof_105 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) ≤
      ((b + 1) * (4 ^ b * t ^ b)) ^ b := by
  set T := (mvPolynomialInProof_105 (γ := γ) t).mvPolynomialTrivSqZeroExt 1
  have hA : 0 < (b + 1) * (4 ^ b * t ^ b) := by positivity
  have hD : ∀ m : ℕ, T.size (hasseDeriv m g) ≤ (b + 1) * (4 ^ b * t ^ b) := by
    intro m
    have hsub : (hasseDeriv m g).support ⊆ Finset.range (b + 1) :=
      supp_subset_range_natDegree_succ.trans (Finset.range_subset_range.mpr (by
        have := natDegree_hasseDeriv_le g m; have := hg.1; omega))
    change supportCoeff_21 (mvPolynomialInProof_105 t).size 1 (hasseDeriv m g) ≤ _
    rw [supportCoeffEqSize (mvPolynomialInProof_105 t) 1 hsub]
    calc _ ≤ ∑ _k ∈ Finset.range (b + 1), 4 ^ b * t ^ b := Finset.sum_le_sum fun k _ => by
          rw [one_pow, mul_one]; exact mvPolynomialLePow_20 t b ht g hg m k
      _ = _ := by simp
  calc _ = (mvPolynomialInProof_105 t).size ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k) * 1 ^ k := by
        rw [one_pow, mul_one]
    _ ≤ T.size (∏ m : Fin n, hasseDeriv m g ^ e m) := sizeLeSupportCoeff_2 (mvPolynomialInProof_105 t) 1 _ k
    _ ≤ ∏ m : Fin n, T.size (hasseDeriv m g ^ e m) := T.sizeBound_9 _ _
    _ ≤ ∏ m : Fin n, ((b + 1) * (4 ^ b * t ^ b)) ^ e m := Finset.prod_le_prod fun m _ =>
        (T.sizeBound_7 _ _).trans (Nat.pow_le_pow_left (hD m) _)
    _ = ((b + 1) * (4 ^ b * t ^ b)) ^ ∑ m, e m := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ _ := Nat.pow_le_pow_right hA he

private lemma mvPolynomialLeFactorial_3 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : NatDegreeBoundedDegreeCondition b g) (t s : ℕ) (ht : 1 ≤ t)
    (hs : 1 ≤ s) : ((mvPolynomialInProof_105 t).mvPolynomialTrivSqZeroExt s).size (polynomialInProof_39 b g e) ≤
      (n + b).factorial *
        ((2 * s * ((b + 1) * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) := by
  set S := (mvPolynomialInProof_105 (γ := γ) t).mvPolynomialTrivSqZeroExt s
  set A := (b + 1) * (4 ^ b * t ^ b)
  have hA : 0 < A := by positivity
  unfold polynomialInProof_39
  refine sizeLeFactorial S _ _ n b _ _ (fun k => ?_) (fun k => ?_)
  · rw [Polynomial.coeff_map]
    exact (sizeBound_38 (mvPolynomialInProof_105 t) s _).trans (mvPolynomialLePow_21 t b ht _ (hg.2 k))
  · rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_map]
    have h1 : S.size ((1 : Polynomial (Polynomial (MvPolynomial γ ℤ))).coeff k) ≤ 1 := by
      rw [Polynomial.coeff_one]
      split_ifs
      · exact S.size_one
      · rw [S.size_zero]; exact Nat.zero_le _
    have h2 : S.size (X * C ((∏ m : Fin n, hasseDeriv m g ^ e m).coeff k)) ≤ s * A ^ b :=
      (S.sizeIdentity _ _).trans (Nat.mul_le_mul (sizeLeS (mvPolynomialInProof_105 t) s)
        ((sizeBound_38 (mvPolynomialInProof_105 t) s _).trans (mvPolynomialLePow_16 t ht g e he hg k)))
    have hX : 1 ≤ s * A ^ b := Nat.mul_le_mul hs (Nat.one_le_pow _ _ hA)
    calc _ ≤ 1 + s * A ^ b := (S.sizeIdentity_3 _ _).trans (Nat.add_le_add h1 h2)
      _ ≤ 2 * (s * A ^ b) := by omega
      _ = 2 * s * A ^ b := (mul_assoc _ _ _).symm

private lemma sizeLeTower (n b : ℕ) (hn : n ≤ b) :
    (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) ≤ 2 ^ (9 * b ^ 3) := by
  have h1 : (n + b).factorial ≤ 2 ^ ((n + b) * (n + b)) :=
    calc (n + b).factorial ≤ (n + b) ^ (n + b) := Nat.factorial_le_pow _
      _ ≤ (2 ^ (n + b)) ^ (n + b) := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = _ := (pow_mul _ _ _).symm
  have h2 : (b + 1) * 4 ^ b ≤ 2 ^ (3 * b) :=
    calc (b + 1) * 4 ^ b ≤ 2 ^ b * 4 ^ b := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
      _ = 2 ^ (3 * b) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add]; congr 1; ring
  have h3 : (2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b ≤ 2 ^ ((3 * b * b + 1) * n + b * b) :=
    calc _ ≤ (2 * (2 ^ (3 * b)) ^ b) ^ n * (2 ^ b) ^ b :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _)) _)
      _ = _ := by ring
  have h4 : (n + b) * (n + b) + ((3 * b * b + 1) * n + b * b) ≤ 9 * b ^ 3 := by
    rcases Nat.eq_zero_or_pos b with hb | hb
    · subst hb; have : n = 0 := by omega
      subst this; simp
    · have e1 : n * n ≤ b * b := Nat.mul_le_mul hn hn
      have e2 : n * b ≤ b * b := Nat.mul_le_mul_right _ hn
      have e3Impl : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
      have e4 : b * b ≤ b * b * b := Nat.le_mul_of_pos_right _ hb
      have e5 : b ≤ b * b := Nat.le_mul_of_pos_right _ hb
      nlinarith
  calc _ ≤ 2 ^ ((n + b) * (n + b)) * 2 ^ ((3 * b * b + 1) * n + b * b) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((n + b) * (n + b) + ((3 * b * b + 1) * n + b * b)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (9 * b ^ 3) := Nat.pow_le_pow_right (by norm_num) h4

private lemma distIdentity_53 (F c s t n b : ℕ) :
    F * ((2 * s * (c * (4 ^ b * t ^ b)) ^ b) ^ n * (2 ^ b * t ^ b) ^ b) =
      F * ((2 * (c * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b) * (s ^ n * t ^ (b * b * n + b * b)) := by
  ring

private lemma natDegreeLeN_16 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (he : ∑ m, e m ≤ b) (hg : NatDegreeBoundedDegreeCondition b g) :
    (polynomialInProof_39 b g e).natDegree ≤ n := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hbound := mvPolynomialLeFactorial_3 g e he hg 1 (K + 1) le_rfl (by omega)
  rw [distIdentity_53, one_pow, mul_one] at hbound
  change _ ≤ K * (K + 1) ^ n at hbound
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra hNeInProof
  have hw : (K + 1) ^ k ≤ ((mvPolynomialInProof_105 1).mvPolynomialTrivSqZeroExt (K + 1)).size (polynomialInProof_39 b g e) :=
    calc (K + 1) ^ k ≤ (mvPolynomialInProof_105 1).size ((polynomialInProof_39 b g e).coeff k) * (K + 1) ^ k :=
          Nat.le_mul_of_pos_left _ (oneLeMvPolynomial_2 1 le_rfl _ hNeInProof)
      _ ≤ _ := sizeLeSupportCoeff_2 (mvPolynomialInProof_105 1) (K + 1) _ k
  have h4 : (K + 1) ^ (n + 1) ≤ (K + 1) ^ k := Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : K * (K + 1) ^ n < (K + 1) ^ (n + 1) := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
  omega

private lemma boundedDegreeCoeff_4 {γ : Type} {n b : ℕ} (g : Polynomial (MvPolynomial γ ℤ))
    (e : Fin n → ℕ) (hn : n ≤ b) (he : ∑ m, e m ≤ b) (hg : NatDegreeBoundedDegreeCondition b g) (k : ℕ) :
    Bounded (9 * b ^ 3) ((polynomialInProof_39 b g e).coeff k) := by
  set K := (n + b).factorial * ((2 * ((b + 1) * 4 ^ b) ^ b) ^ n * (2 ^ b) ^ b)
  have hK : 0 < K := by positivity
  have hcoeff : ∀ t, 1 ≤ t → (mvPolynomialInProof_105 t).size ((polynomialInProof_39 b g e).coeff k) ≤
      K * t ^ (b * b * n + b * b) := by
    intro t ht
    have hbound := mvPolynomialLeFactorial_3 g e he hg t 1 ht le_rfl
    rw [distIdentity_53, one_pow, one_mul] at hbound
    change _ ≤ K * t ^ (b * b * n + b * b) at hbound
    have h := sizeLeSupportCoeff_2 (mvPolynomialInProof_105 t) 1 (polynomialInProof_39 b g e) k
    rw [one_pow, mul_one] at h
    exact h.trans hbound
  refine ⟨?_, ?_⟩
  · unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun β hβ => ?_
    have hw := supportCoeffBound_61 sizeNatAbs (sumInProof_16 (K + 1)) oneLeSize_3 hβ
    have h3 : (K + 1) ^ (β.sum fun _ e => e) ≤ K * (K + 1) ^ (b * b * n + b * b) :=
      hw.trans (hcoeff (K + 1) (by omega))
    have h6Impl : (β.sum fun _ e => e) ≤ b * b * n + b * b := by
      by_contra hlt
      have h4 : (K + 1) ^ (b * b * n + b * b + 1) ≤ (K + 1) ^ (β.sum fun _ e => e) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : K * (K + 1) ^ (b * b * n + b * b) < (K + 1) ^ (b * b * n + b * b + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self K) (pow_pos (by omega) _)
      omega
    have e3Impl : b * b * n ≤ b * b * b := Nat.mul_le_mul_left _ hn
    have e4 : b * b ≤ b * b * b := by
      rcases Nat.eq_zero_or_pos b with hb | hb
      · simp [hb]
      · exact Nat.le_mul_of_pos_right _ hb
    exact h6Impl.trans (by nlinarith)
  · have h := hcoeff 1 le_rfl
    have e2 : ∑ a ∈ ((polynomialInProof_39 b g e).coeff k).support,
        (((polynomialInProof_39 b g e).coeff k).coeff a).natAbs =
          (mvPolynomialInProof_105 1).size ((polynomialInProof_39 b g e).coeff k) := by
      simp [mvPolynomialInProof_105, SizeSizeZeroSizeOneSizeZeroData.lift, supportCoeff_34, sizeNatAbs, sumInProof_16]
    rw [e2]
    calc _ ≤ K * 1 ^ (b * b * n + b * b) := h
      _ = K := by rw [one_pow, mul_one]
      _ ≤ 2 ^ (9 * b ^ 3) := sizeLeTower n b hn

theorem prodIdentity_37 : PolynomialPolynomialCondition :=
  ⟨fun _ _ _ b a x e _ hb => prodIdentity_168 b a x e hb,
    fun _ _ _ _ φ _ b g e => mapRingHomUnfoldEq φ b g e,
    fun _ _ _ g e hn he hg =>
      ⟨natDegreeLeN_16 g e he hg, boundedDegreeCoeff_4 g e hn he hg⟩⟩

end Arithmetic.V.SharpForm
