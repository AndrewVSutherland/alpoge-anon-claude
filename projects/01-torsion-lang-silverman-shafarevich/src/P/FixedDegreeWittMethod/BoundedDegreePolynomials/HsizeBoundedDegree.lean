import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Fintype (card)

namespace CardConditionBoundedDegreeCondition

variable {σ : Type}

theorem boundedDegree (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_3 (hL : MvPolynomialBoundedDegreeCondition) (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem boundedDegreeMvPolynomial (hL : MvPolynomialBoundedDegreeCondition) (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_2 (hL : MvPolynomialBoundedDegreeCondition) : Bounded 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem boundedDegreeMvPolynomial_5 (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P) (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename {τ : Type} (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (f : σ → τ) : Bounded g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem boundedDegreeCard (hL : MvPolynomialBoundedDegreeCondition) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded g (M i j)) : Bounded (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem derivationFieldIdentity (hL : MvPolynomialBoundedDegreeCondition) {s r : ℕ} {φ γ : Type} (P : ShapeKindData s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded 1 (P.fieldIdentity (polyInProof_6 (γ := γ) (φ := φ)) j l k) := by
  unfold ShapeKindData.fieldIdentity
  split_ifs
  · exact boundedDegreeMvPolynomial hL _
  · exact boundedDegreeMvPolynomial_2 hL
  · exact boundedDegreeMvPolynomial_3 hL 1

theorem boundedDegreePoly_2 (hL : MvPolynomialBoundedDegreeCondition) {s r : ℕ} {φ γ : Type} (P : ShapeKindData s r φ) (j : ℕ) :
    Bounded ((s + r) * (1 + (s + r))) (polyInProof_7 (γ := γ) (φ := φ) P j) :=
  boundedDegreeCard hL _ fun _ _ => derivationFieldIdentity hL P j _ _

theorem boundedDegree_82 (hL : MvPolynomialBoundedDegreeCondition) {s r g : ℕ} {φ : Type} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
    (h : 𝓛.CardNatAbsCondition g) : Bounded (r * (2 * g + r)) (matrixMvPolynomial_7 (φ := φ) 𝓛) := by
  unfold matrixMvPolynomial_7 matrixDependent
  refine boundedDegreeRename hL (boundedDegreeCard hL _ fun i j => ?_) _
  exact boundedDegreeMvPolynomial_5 hL (boundedDegreeRename hL (h.2.2 i) _) _

end CardConditionBoundedDegreeCondition

open CardConditionBoundedDegreeCondition in
theorem hsizeBoundedDegree : CardConditionBoundedDegreeCondition := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact boundedDegree hL h1 (boundedDegreeMvPolynomial hL _)
  · exact boundedDegree hL h1 (boundedDegreeMvPolynomial hL _)
  · exact boundedDegree hL h1 (by simpa [polyInProof_4, size] using boundedDegreeMvPolynomial hL _)
  · refine boundedDegree hL ?_ (boundedDegreePoly_2 hL P j)
    nlinarith
  · refine boundedDegree hL h1 ?_
    show Bounded 1 (polyInProof_3 _ _ _)
    simpa [polyInProof_3] using boundedDegreeMvPolynomial hL _
  · refine boundedDegree hL ?_ (boundedDegree_82 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end Arithmetic.FixedDegree
