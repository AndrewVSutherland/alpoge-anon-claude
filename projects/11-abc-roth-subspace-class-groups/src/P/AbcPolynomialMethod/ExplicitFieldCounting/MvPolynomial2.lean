import P.AbcPolynomialMethod.ExplicitFieldCounting.BirationalData2
import P.AbcPolynomialMethod.ExplicitFieldCounting.ComputableIterate

section

noncomputable section
namespace ExplicitBounds.CountingFieldsBounds
open Arithmetic Arithmetic.V Arithmetic.V.PadicNormVectorTheory
namespace AbsoluteValueDualNumberTheory
open Arithmetic.V.PadicNormVectorTheory.AbsoluteValueDualNumberTheory
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

namespace LiftExplicitBoundsCondition_2

theorem boundedDegree (bGt : MvPolynomialBoundedDegreeCondition) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (bGt σ σ g g' P P).1 h hP

def mvPolynomialInProof_60 {σ : Type} [Fintype σ] {d : ℕ} (x : σ → MvPolynomial (Fin d) ℤ) :
    MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ :=
  ∑ p, rename Sum.inl (x p) * X (Sum.inr (Sum.inl p))

theorem boundedDegreeCard_16 (bGt : MvPolynomialBoundedDegreeCondition) {σ : Type} [Fintype σ] {d g : ℕ}
    (x : σ → MvPolynomial (Fin d) ℤ) (hx : ∀ p, Bounded g (x p)) :
    Bounded (g + 1 + card σ) (mvPolynomialInProof_60 x) := by
  have term : ∀ p ∈ (Finset.univ : Finset σ),
      Bounded (g + 1) (rename Sum.inl (x p) * X (Sum.inr (Sum.inl p)) :
        MvPolynomial (Fin d ⊕ (σ ⊕ Fin d)) ℤ) := by
    intro p _
    obtain ⟨-, -, -, -, -, -, -, -, -, hAevalIdentity_4, -⟩ :=
        bGt (Fin d) (Fin d ⊕ (σ ⊕ Fin d)) g g (x p) (x p)
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := bGt (Fin d ⊕ (σ ⊕ Fin d)) (Fin d ⊕ (σ ⊕ Fin d)) g 1
      (rename Sum.inl (x p)) (X (Sum.inr (Sum.inl p)))
    exact hmul (hAevalIdentity_4 (hx p) Sum.inl) (hX _)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ :=
    bGt (Fin d ⊕ (σ ⊕ Fin d)) σ (g + 1) (g + 1) 0 0
  have := (hsum Finset.univ _ term).1
  rwa [Finset.card_univ] at this

theorem aevalIdentity_27 {ι A B : Type} [CommRing A] [CommRing B] [Algebra ℤ B] (f : A →+* B) (v : ι → A)
    (P : MvPolynomial ι ℤ) :
    aeval (f ∘ v) P = f (aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem matrixIdentity_722 {d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (z : Fin d → A) :
    AbsoluteValueDualNumberTheory.matrixInProof_74 (f ∘ z) = f ∘ AbsoluteValueDualNumberTheory.matrixInProof_74 z := by
  funext i
  simp only [AbsoluteValueDualNumberTheory.matrixInProof_74, Function.comp_apply, ← Polynomial.coeff_map, Polynomial.map_prod,
      Polynomial.map_sub,
    Polynomial.map_X, Polynomial.map_C]

theorem mvPolynomialEqAeval_28 {σ ι A : Type} [CommRing A] {inst : Algebra ℤ (MvPolynomial σ A)}
    (e : ι → A) (R : MvPolynomial (σ ⊕ ι) ℤ) :
    aeval (Sum.elim X (C ∘ e) : σ ⊕ ι → MvPolynomial σ A) R =
      map (aeval e).toRingHom (sumAlgEquiv ℤ σ ι R) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem mvPolynomialEqAeval_10 {σ : Type} [Fintype σ] {d : ℕ} {A : Type} [CommRing A]
    {inst : Algebra ℤ (MvPolynomial σ A)}
    (x : σ → MvPolynomial (Fin d) ℤ) (z : Fin d → A) (s : Fin d → Fin d) :
    aeval (Sum.elim ((C ∘ z) ∘ s) (Sum.elim X (C ∘ AbsoluteValueDualNumberTheory.matrixInProof_74 z)) :
        Fin d ⊕ (σ ⊕ Fin d) → MvPolynomial σ A) (mvPolynomialInProof_60 x) =
      ∑ p, C (aeval (z ∘ s) (x p)) * X p := by
  simp only [mvPolynomialInProof_60, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_comp_inl, Sum.elim_inr,
    Sum.elim_inl]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show (C ∘ z) ∘ s = (C : A →+* MvPolynomial σ A) ∘ (z ∘ s) from rfl, aevalIdentity_27]

theorem matrixLeLift {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (2 * g + 1) ≤ G' g := by
  have h₀ : 2 * g + 1 ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine le_trans ?_ (hG.1.2 g)
    have : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  exact hG.le (hG.1.powBoundInProof_4 h₀) (by norm_num)

end LiftExplicitBoundsCondition_2

open LiftExplicitBoundsCondition_2 in
theorem bGtMaps : AbsoluteValueDualNumberTheory.LiftExplicitBoundsCondition_2 := by
  intro bGt G G' hG maps g d σ _ x hd hx
  have hH : Bounded (2 * g + 1) (mvPolynomialInProof_60 x) :=
    boundedDegree bGt (by omega) (boundedDegreeCard_16 bGt x hx)
  obtain ⟨R, hR, hvalImpl⟩ := maps (2 * g + 1) d d (σ ⊕ Fin d) Sum.inr (mvPolynomialInProof_60 x) (by omega) hH
  refine ⟨fun α => (sumAlgEquiv ℤ σ (Fin d) R).coeff α, fun α => ?_, fun A _ z α => ?_⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcoImpl, -⟩ :=
      bGt σ (Fin d) (G (2 * g + 1)) 0 0 0
    exact boundedDegree bGt (matrixLeLift hG g) (hcoImpl R hR α)
  · have hy : (Sum.elim X (C ∘ AbsoluteValueDualNumberTheory.matrixInProof_74 z) : σ ⊕ Fin d → MvPolynomial σ A) ∘ Sum.inr =
      AbsoluteValueDualNumberTheory.matrixInProof_74 (C ∘ z) := by
      rw [matrixIdentity_722]; rfl
    have h := hvalImpl (MvPolynomial σ A) (C ∘ z) (Sum.elim X (C ∘ AbsoluteValueDualNumberTheory.matrixInProof_74 z)) hy
    rw [mvPolynomialEqAeval_28] at h
    simp only [mvPolynomialEqAeval_10] at h
    rw [← h, coeff_map]
    rfl

end ExplicitBounds.CountingFieldsBounds.AbsoluteValueDualNumberTheory
