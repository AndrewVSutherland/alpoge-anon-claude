module
public import P.EffectiveFunctionFields.BirationalPresentations.HeightTransfer
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree

@[expose] public section

noncomputable section
namespace Arithmetic.CurveReduction.EffectiveFormImpl
open Polynomial Arithmetic.V.EffectiveForm

variable {τ : Type}

private theorem boundedDegree {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  (boundedDegree_2 τ τ g g' P 0).1 h hP

private theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial τ ℤ) :=
  (boundedDegree_2 τ τ g g 0 0).2.1

private theorem boundedDegree_6 {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P)
    (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (boundedDegree_2 τ τ g g P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded g P)
    (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (boundedDegree_2 τ τ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegreeCoeff_2 {B : ℕ} {p : Polynomial (MvPolynomial τ ℤ)}
    (h : ∀ k, Bounded B (p.coeff k)) (k : ℕ) : Bounded B ((X * p).coeff k) := by
  cases k with
  | zero => simpa using boundedDegreeMvPolynomial_3 B
  | succ k => simpa [coeff_X_mul] using h k

private theorem boundedDegreePolynomial_4 {B : ℕ} {t : MvPolynomial τ ℤ} (h : Bounded B t) (k : ℕ) :
    Bounded B ((C t : Polynomial (MvPolynomial τ ℤ)).coeff k) := by
  rw [coeff_C]
  split_ifs
  exacts [h, boundedDegreeMvPolynomial_3 B]

private theorem leadingCoeffEqNatDegree {g : ℕ} (ν : Polynomial (MvPolynomial τ ℤ))
    (hν : ∀ k, Bounded g (ν.coeff k)) (hn : 0 < ν.natDegree) (j : ℕ) :
    ∃ q r : Polynomial (MvPolynomial τ ℤ), C ν.leadingCoeff ^ j * X ^ j = q * ν + r ∧
      r.natDegree < ν.natDegree ∧ q.natDegree ≤ j ∧
      ∀ k, Bounded (j * (g + 1)) (q.coeff k) ∧ Bounded (j * (g + 1)) (r.coeff k) := by
  induction j with
  | zero =>
    refine ⟨0, 1, by simp, by simpa using hn, by simp, fun k => ⟨by simpa using boundedDegreeMvPolynomial_3 0, ?_⟩⟩
    simpa using boundedDegreePolynomial_4 ((boundedDegree_2 τ τ 0 0 0 0).2.2.2.1 1 (by simp)) k
  | succ j ih =>
    obtain ⟨q, r, hqr, hr, hq, hB⟩ := ih
    set a := ν.leadingCoeff
    set n := ν.natDegree
    set t := r.coeff (n - 1)
    have ha : Bounded g a := hν n
    refine ⟨C a * (X * q) + C t, C a * (X * r) - C t * ν, ?_, ?_, ?_, fun k => ?_⟩
    · linear_combination C a * X * hqr
    · have top : ∀ k, n ≤ k → (C a * (X * r) - C t * ν).coeff k = 0 := by
        intro k hk
        obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_mul]
        rcases hk.eq_or_lt with h | h
        · rw [show k = n - 1 by omega, Nat.sub_add_cancel hn]
          change a * t - t * a = 0
          ring
        · rw [coeff_eq_zero_of_natDegree_lt (by omega : r.natDegree < k),
            coeff_eq_zero_of_natDegree_lt h]
          ring
      have := natDegree_le_iff_coeff_eq_zero.2 fun k (hk : n - 1 < k) => top k (by omega)
      omega
    · refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
      refine natDegree_C_mul_le _ _ |>.trans ((natDegree_mul_le).trans ?_)
      have := natDegree_X_le (R := MvPolynomial τ ℤ)
      omega
    · have hj : g + j * (g + 1) + 1 = (j + 1) * (g + 1) := by ring
      rw [← hj, coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, sub_eq_add_neg]
      refine ⟨boundedDegree_6 (boundedDegree_3 ha (boundedDegreeCoeff_2                     (fun k => (hB k).1) k))
        (boundedDegree (by omega) (boundedDegreePolynomial_4 (hB (n - 1)).2            k)),
        boundedDegree_6 (boundedDegree_3 ha (boundedDegreeCoeff_2 (fun k                    => (hB k).2) k)) ?_⟩
      exact (boundedDegree_2 τ τ _ 0 _ 0).2.2.2.2.1
        (boundedDegree (by omega) (boundedDegree_3 (hB (n - 1)).2 (hν        k)))

theorem boundedDegreeLeadingCoeff : PolynomialMvPolynomialCondition_16 := by
  intro τ g e j ν hν hn hje
  have ha : Bounded g ν.leadingCoeff := hν.2 _
  have hpowImpl := (boundedDegree_2 τ τ g 0 ν.leadingCoeff 0).2.2.2.2.2.2.2.1 ha
  by_cases hj : j < ν.natDegree
  · refine ⟨0, C ν.leadingCoeff ^ e * X ^ j, by simp, ?_, by simp,
      fun k => ⟨by simpa using boundedDegreeMvPolynomial_3 _, ?_⟩, fun _ => rfl⟩
    · rw [← C_pow]
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hj
    · rw [← C_pow, coeff_C_mul_X_pow]
      split_ifs
      exacts [boundedDegree (by nlinarith) (hpowImpl e), boundedDegreeMvPolynomial_3 _]
  obtain ⟨q, r, hqr, hr, hq, hB⟩ := leadingCoeffEqNatDegree ν hν.2 hn j
  have hs : (e - j) * g + j * (g + 1) ≤ e * (g + 1) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hje
    rw [Nat.add_sub_cancel_left]
    nlinarith
  refine ⟨C (ν.leadingCoeff ^ (e - j)) * q, C (ν.leadingCoeff ^ (e - j)) * r, ?_,
    (natDegree_C_mul_le _ _).trans_lt hr, (natDegree_C_mul_le _ _).trans hq, fun k => ?_,
    fun h => absurd h hj⟩
  · rw [← pow_sub_mul_pow _ hje, mul_assoc, hqr, C_pow]
    ring
  · simp only [coeff_C_mul]
    exact ⟨boundedDegree hs (boundedDegree_3 (hpowImpl _) (hB k).1),
      boundedDegree hs (boundedDegree_3 (hpowImpl _) (hB k).2)⟩

end Arithmetic.CurveReduction.EffectiveFormImpl
