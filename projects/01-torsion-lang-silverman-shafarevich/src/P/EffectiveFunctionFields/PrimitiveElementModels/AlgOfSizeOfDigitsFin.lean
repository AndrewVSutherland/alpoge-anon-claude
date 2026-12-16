module
public import P.EffectiveFunctionFields.PrimitiveElementModels.MetricStrictBound
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.EffectiveAlgebra
open MvPolynomial Arithmetic.V.EffectiveForm

namespace MinimalPrimTheory

section Bounded
variable {σ : Type}

theorem boundedDegree_8 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (boundedDegree_2 σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_3 (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ g g 0 0).2.1

theorem boundedDegreeMvPolynomial (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) := (boundedDegree_2 σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_4 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded g (C m : MvPolynomial σ ℤ) :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.1 m hm

theorem boundedDegree_3 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded g P) (hQ : Bounded g' Q) :
    Bounded (g + g') (P * Q) := (boundedDegree_2 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem boundedDegree_4 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (boundedDegree_2 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem boundedDegreeCard {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded g (M i j)) : Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (boundedDegree_2 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem boundedDegree_16 {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : NatDegreeBoundedDegreeCondition g (optionEquivLeft ℤ σ R)) : Bounded (2 * g + 1) R :=
  (boundedDegree_2 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem aevalEqOptionEquivLeft_5 {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem toRingHomAlgOfSize {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : NatDegreeBoundedDegreeCondition g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : AlgOfSize (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    boundedDegree_16 _ (by simpa using hb), by rw [aevalEqOptionEquivLeft_5, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem algOfSize_4 {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, boundedDegree_8 h hb, he⟩

end Bounded

theorem polynomialIdentity_47 {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end MinimalPrimTheory

open MinimalPrimTheory

variable {E : FieldCharZeroCharZeroQuotData} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ModelInProof
variable (M : ModelInProof g w)

theorem boundedDegree_40 : Bounded (8 * g ^ 2) M.metricStrictBound := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, Bounded g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, Bounded (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases polynomialIdentity_47 M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact boundedDegreeMvPolynomial_3 _
    · exact boundedDegree_8 (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine boundedDegree_3 (hc _) (boundedDegreeMvPolynomial_4 _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact boundedDegreeMvPolynomial_3 _
  have hdetImpl := boundedDegreeCard _ hentry
  rw [Fintype.card_fin] at hdetImpl
  refine boundedDegree_8 ?_ hdetImpl
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem algOfSizeOfDigitsFin_3 : AlgOfSize (2 * g + 1) M.ofDigitsFin M.aevalPrim :=
  toRingHomAlgOfSize _ M.minimal M.minimalMonic M.size.2.2.2.2.2.1
    ((M.evalAeval_2 M.minimal M.prim).mp ((M.polynomialMvPolynomial_33 _).mpr dvd_rfl))

theorem algOfSizeOfDigitsFin_4 (l : ι) : AlgOfSize (2 * g + 1) M.ofDigitsFin ((M.lead : E.K) * w l) := by
  refine toRingHomAlgOfSize _ (M.eqn l) (M.eqnMonic_2 l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.evalAeval_2 (M.eqn l) _).mp (M.hEqnMembership l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem algOfSizeOfDigitsFin_2 (hR : SizeCalculus.AlgOfSizeQuotOfSizeCondition G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    AlgOfSize (G (2 * g + 1)) M.ofDigitsFin (M.aevalPrim ^ i) := by
  have hq : QuotOfSize (2 * g + 1) (fun _ : Unit => M.aevalPrim) (M.aevalPrim ^ i) := by
    refine ⟨X () ^ i, 1, boundedDegree_8 (by simpa using hi) (boundedDegree_4 (boundedDegreeMvPolynomial ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact boundedDegreeMvPolynomial_4 1 Nat.one_le_two_pow
  exact (hR M.dimOfDigitsFin (2 * g + 1) Unit).1 (fun _ => M.aevalPrim) _ (fun _ => M.algOfSizeOfDigitsFin_3) hq

theorem algOfSizeOfDigitsFin (hA : SizeCalculus.AlgOfSizeNatAbsCondition G) (hG : ValuationCondition G) (l : ι) :
    AlgOfSize (G (G (G (2 * g + 1)))) M.ofDigitsFin (w l) := by
  have h1 := M.algOfSizeOfDigitsFin_4 l
  have hlead : AlgOfSize (G (2 * g + 1)) M.ofDigitsFin ((M.lead : ℤ) : E.K) :=
    (hA M.dimOfDigitsFin (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.dimOfDigitsFin (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have h1Impl := algOfSize_4 ((hG.valuationStrictBound_2 _).le.trans (hG.valuationStrictBound_2 _).le) h1
  have hprodImpl := (hA M.dimOfDigitsFin (G (G (2 * g + 1))) _ _ hinv h1Impl).2.1
  have hNeInProof : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.hLeadPos.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at hNeInProof ⊢; rw [← mul_assoc, inv_mul_cancel₀ hNeInProof, one_mul]
  have h2 : AlgOfSize (G (G (G (2 * g + 1)))) M.ofDigitsFin (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    hprodImpl
  rwa [heq] at h2

end ModelInProof
end Arithmetic.EffectiveAlgebra
