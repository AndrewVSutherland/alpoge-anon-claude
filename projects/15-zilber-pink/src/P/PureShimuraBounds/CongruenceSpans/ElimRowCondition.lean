import P.PureShimuraBounds.CongruenceSpans.LinearIndepOnIffAevalEquiv
import P.PureShimuraBounds.ZariskiClosureBounds.Range
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds.M.DeprecatedOptionEquivLeftTheory
open MvPolynomial Set Function PureShimura.SubmoduleEqvCondition
variable {k R κ : Type} [Field k] [CommRing R] [Algebra k R] {O : Subring k}

section
open AckLeAckLtAckRightTheory ValInvImpTheory
open Fintype (card)
variable {B b : ℕ} (o : ContainsSpecialLinearImpl B)
variable (O b) in
def ElimRowCondition : Prop := ∀ (σ ν : Type) [Fintype σ] [Fintype ν] (M : ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
  (∀ l, matrixInProof_9 b (map O.subtype (M l))) → ∀ (x : ν → MvPolynomial σ k) (c : MvPolynomial σ O),
    ∑ l, map O.subtype (M l) * x l = map O.subtype c → ∃ y : ν → _, ∑ l, M l * y l = c
include o
theorem specialisesElim (j : ℕ) {i : ℕ} (h : i ≤ 16384 := by omega) : finrankEqSubmodule^[i] (A j B) ≤ A (j + 1) B :=
  (powBoundUnfold (factorialBound o) h).trans (addIdentity_4.trans (by rw [add_comm])).le
theorem matrixOptionEquivLeft {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, matrixInProof_9 B (q.coeff i)) :
    matrixInProof_9 (A 1 B) ((optionEquivLeft k κ).symm q) := by
  have c := fun a => optionEquivLeft_coeff_some_coeff_none k κ a ((optionEquivLeft k κ).symm q)
  simp only [AlgEquiv.apply_symm_apply] at c
  refine ⟨Finset.sup_le fun a u => ?_, fun a => c a ▸ subringMono ((p _).2 _) (powIdentity_2 le_rfl)⟩
  have n := (c a).trans_ne (mem_support_iff.1 u)
  rw [Finsupp.sum_option_index _ _ (fun _ => rfl) fun _ _ _ => rfl]
  exact ad (j := 0) o ((Polynomial.le_natDegree_of_ne_zero fun z => n (by rw [z, hahnSeriesEqPowerSeries])).trans d)
    ((le_totalDegree (mem_support_iff.2 n)).trans (p _).1)
variable [Fintype κ] (n : card κ ≤ B)
include n
theorem matrixDerivative {q : Polynomial (MvPolynomial κ k)} (d : q.natDegree ≤ B) (p : ∀ i, matrixInProof_9 B (q.coeff i)) (i : ℕ) :
    matrixInProof_9 (A 1 B) (q.derivative.coeff i) := by
  rw [Polynomial.coeff_derivative]
  by_cases l : i + 1 ≤ B
  · rw [show (i + 1 : MvPolynomial κ k) = C (((i + 1 : ℕ) : ℤ) : k) by simp]
    exact matrixInProof_46 (matrixInProof_99 n (p _) (mvPolynomialInProof_303 (subringInProof_14 (by rw [Nat.abs_cast]; exact Int.ofNat_le.2 l) (by omega)))
      (coeffEqSupport (j := 0) o (by omega))) (specialisesElim o 0)
  · have z := Polynomial.coeff_eq_zero_of_natDegree_lt (d.trans_lt (not_le.1 l))
    rw [z, zero_mul, ← z]
    exact matrixInProof_46 (p _) (powIdentity_2 le_rfl)
theorem matrixEqAeval_3 (z : κ → R) {c : κ → ℤ} (h : ∀ i, |c i| ≤ B) : ∃ P : MvPolynomial κ k, matrixInProof_9 (A 1 B) P ∧ ∑ i, c i • z i = aeval z P :=
  have l : 1 ≤ B := coeffEqSupport (j := 0) o (by omega)
  ⟨∑ i, monomial (Finsupp.single i 1) (c i : k), matrixInProof_46 (matrixMonomial n fun i _ => ⟨(totalDegree_monomial_le _ _).trans (by simpa using l),
    subringMonomial_2 (subringInProof_14 (h i) l) _⟩) (specialisesElim o 0), by simp [aeval_monomial]⟩
theorem fDivisibility [IsAlgClosed k] {μ : MvPolynomial κ k} (p : matrixInProof_9 B μ) (h : Irreducible μ) (al : ∀ c, IsAlgebraicSubringCondition B c → c ∈ O)
    (l : A 8 B ≤ b) (row : ElimRowCondition O b) : ∃ ν : MvPolynomial κ O, map O.subtype ν = μ ∧
      (∀ (F : Type) [Field F] (φ : O →+* F), Irreducible (map φ ν)) ∧ ∀ f, μ ∣ map O.subtype f → ν ∣ f := by
  classical
  obtain ⟨ν, e⟩ := lift fun d => al _ (p.2 d)
  have powBoundInProof : ∀ j, 2 ≤ A j B := fun j => coeffEqSupport o (by omega)
  have oneMemPow : 1 ≤ B := one_le_two.trans (powBoundInProof 0)
  refine ⟨ν, e, fun F _ φ => ?_, fun f ⟨c, u⟩ => ?_⟩
  · obtain ⟨T, hT⟩ : ∃ T : Finset (κ →₀ ℕ), ∀ d, d ∈ T ↔ d.degree < μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_lt _).mem_toFinset⟩
    obtain ⟨U, hU⟩ : ∃ U : Finset (κ →₀ ℕ), ∀ d, d ∈ U ↔ d.degree ≤ 2 * μ.totalDegree :=
      ⟨_, fun _ => (Finsupp.finite_of_degree_le _).mem_toFinset⟩
    obtain ⟨c, u⟩ := mvPolynomialEqOne_15 T h hT U fun d => (hU d).2
    have t : card T ≤ A 2 B := (Fintype.card_coe T).trans_le ((cardBound_177 T fun d m => ((hT d).1 m).le.trans p.1).trans
      (ValInvImpTheory.finrankEqSubmodule o (ad (j := 0) o le_rfl (coeffEqSupport o (by omega))) (powIdentity_2 n)))
    have t' : card (T ⊕ T) ≤ A 3 B := Fintype.card_sum.trans_le (ad o t t)
    obtain ⟨c', u'⟩ := row _ U (fun d => EEImpl T ν d.1) ((up t').trans l) ((up ((Fintype.card_coe U).trans_le
      ((cardBound_177 U fun d => (hU d).1).trans (ValInvImpTheory.finrankEqSubmodule o (ad o (evalGtIdentity (j := 0) o (powBoundInProof 0) p.1) (coeffEqSupport o (by omega))) (powIdentity_2 n))))).trans l)
      (fun d => by
        have a : matrixInProof_9 (A 5 B) (∑ p : T × T with p.1.1 + p.2.1 = d.1, X (.inl p.1) * X (.inr p.2) : MvPolynomial (T ⊕ T) k) :=
          matrixInProof_46 (matrixMonomial (R := A 4 B) (up ((Finset.card_le_univ _).trans ((Fintype.card_prod _ _).trans_le (evalGtIdentity o t t))))
            fun _ _ => matrixInProof_46 (matrixInProof_99 t' (matrixMvPolynomial_2 (coeffEqSupport o (by omega)) _) (matrixMvPolynomial_2 (coeffEqSupport o (by omega)) _) (powBoundInProof 3)) (specialisesElim o 3)) (specialisesElim o 4)
        have a' : matrixInProof_9 (A 5 B) (C (-1 * μ.coeff d.1) : MvPolynomial (T ⊕ T) k) := mvPolynomialInProof_303 (subringMono (subringCard_2 (by
          simpa using subringInProof_14 (K := k) (R := B) (c := -1) (by simpa using oneMemPow) oneMemPow) (p.2 _) (powBoundInProof 0))
          (up (specialisesElim o 0)))
        rw [coeffMapGermFilterEq, e, EEImpl]
        exact ⟨(totalDegree_add _ _).trans ((up (max_le a.1 a'.1)).trans l), fun m => by
          rw [coeffIdentity_87]; exact subringMono (subringCard_3 (a.2 m) (a'.2 m) (powBoundInProof 5)) ((up (specialisesElim o 5)).trans l)⟩) c 1
      (by simpa only [coeffMapGermFilterEq, e, map_one, mul_comm] using u)
    exact irreducibleInProof_6 T h hT U e (fun d => al _ (subringFderivIdentity (p.2 d))) u' φ
  · obtain ⟨y, v⟩ := row κ Unit (fun _ => ν) ((powIdentity_2 n).trans l) ((coeffEqSupport o (by simp)).trans l)
      (fun _ => e ▸ matrixInProof_46 p ((powIdentity_2 le_rfl).trans l)) (fun _ => c) f (by simpa [e] using u.symm)
    exact ⟨y (), by simpa using v.symm⟩
end
end PureShimuraBounds.M.DeprecatedOptionEquivLeftTheory
