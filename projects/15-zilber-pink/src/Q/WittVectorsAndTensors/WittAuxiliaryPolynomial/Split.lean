module
public import Q.WittVectorsAndTensors.WittAuxiliaryPolynomial.WeightedTotalDegreeMemVars

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

variable {σ α k : Type*} [Field k] {w rk : σ → ℕ}
  {T : α → MvPolynomial σ k →ₐ[k] (MvPolynomial σ k)[X]}

namespace DvdNotUnitWellFoundedDvdNotUnitTheory

theorem weightedTotalDegreeEqZero (w : σ → ℕ) : weightedTotalDegree w (1 : MvPolynomial σ k) = 0 := by
  have h : PolynomialCondition w 0 (1 : MvPolynomial σ k) := by simpa using PolynomialCondition.C (w := w) 0 (1 : k)
  exact Nat.le_zero.mp ((polynomialConditionIffWeighted 0 _).1 h)
theorem weightedTotalDegreeIdentity_2 (w : σ → ℕ) {F : MvPolynomial σ k} (hF : F ≠ 0) (a : ℕ) :
    weightedTotalDegree w (F ^ a) = a * weightedTotalDegree w F := by
  induction a with
  | zero => rw [pow_zero, zero_mul]; exact weightedTotalDegreeEqZero w
  | succ n ih => rw [pow_succ, weightedTotalDegreeIdentity (pow_ne_zero n hF) hF, ih]; ring
theorem gen (w : σ → ℕ) {s : ℕ} (hs : 0 < s) (P : MvPolynomial σ k) (hP : P ≠ 0) :
    ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      s * weightedTotalDegree w H ≤ 2 * weightedTotalDegree w U ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  classical
  revert hP
  induction P using (wellFounded_dvdNotUnit (α := MvPolynomial σ k)).induction with
  | h P ih =>
  intro hP
  by_cases hUnivGtGood : ∃ (F : MvPolynomial σ k) (a : ℕ), Irreducible F ∧ F ^ a ∣ P ∧ s ≤ 2 * a
  ·
    obtain ⟨F, a, hF, ⟨Q, rfl⟩, hsa⟩ := hUnivGtGood
    have ha : 0 < a := by omega
    have hF0 : F ≠ 0 := hF.ne_zero
    have hQ : Q ≠ 0 := right_ne_zero_of_mul hP
    have hlt : DvdNotUnit Q (F ^ a * Q) :=
      ⟨hQ, F ^ a, fun hu => hF.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self F ha.ne') hu),
        mul_comm _ _⟩
    obtain ⟨H, U, P₁, r, hH, hQe, hU, hdegImpl, hP₁⟩ := ih Q hlt hQ
    have hU0Impl : U ≠ 0 := left_ne_zero_of_mul (hQe ▸ hQ)
    refine ⟨F * H, F ^ a * U, P₁, a + r, mul_ne_zero hF0 hH, by rw [hQe]; ring, ?_, ?_, hP₁⟩
    · rw [mul_pow]
      exact mul_dvd_mul (pow_dvd_pow F (Nat.le_add_right a r))
        (hU.trans (pow_dvd_pow H (Nat.le_add_left r a)))
    · rw [weightedTotalDegreeIdentity hF0 hH, weightedTotalDegreeIdentity (pow_ne_zero a hF0) hU0Impl, weightedTotalDegreeIdentity_2 w hF0]
      nlinarith [Nat.mul_le_mul_right (weightedTotalDegree w F) hsa]
  ·
    push_neg at hUnivGtGood
    refine ⟨1, 1, P, 0, one_ne_zero, (one_mul P).symm, one_dvd _, ?_, hUnivGtGood⟩
    simp [weightedTotalDegreeEqZero]
end DvdNotUnitWellFoundedDvdNotUnitTheory

theorem split (w : σ → ℕ) {P : MvPolynomial σ k} {N s M : ℕ} (hP : P ≠ 0) (hN : PolynomialCondition w N P)
    (hs : 0 < s) (hM : N ≤ M * s) : ∃ H U P₁ : MvPolynomial σ k, ∃ r : ℕ, H ≠ 0 ∧
      PolynomialCondition w (2 * M) H ∧ P = U * P₁ ∧ U ∣ H ^ r ∧
      ∀ (F : MvPolynomial σ k) (a : ℕ), Irreducible F → F ^ a ∣ P₁ → 2 * a < s := by
  obtain ⟨H, U, P₁, r, hH, hPe, hU, hdegImpl, hP₁⟩ := DvdNotUnitWellFoundedDvdNotUnitTheory.gen w hs P hP
  refine ⟨H, U, P₁, r, hH, ?_, hPe, hU, hP₁⟩
  have hUle : weightedTotalDegree w U ≤ N := (polynomialConditionIffWeighted N U).1 (hN.actionInProof hP ⟨P₁, hPe⟩)
  rw [polynomialConditionIffWeighted]
  have h2 : s * weightedTotalDegree w H ≤ s * (2 * M) := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2 hs
end WittVectorDegrees
