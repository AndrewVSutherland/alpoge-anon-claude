module
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Equiv

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.CorollariesLogCotangentCondition_7
open MvPolynomial

variable {k L L' : Type} [Field k] [CommRing L] [CommRing L'] [Algebra k L] [Algebra k L'] {r : ℕ}

def mvPolynomialInProof_292 (σ : MvPolynomial (Fin (r + 1)) k) (law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (y : Fin (r + 1) → L) : MvPolynomial (Fin (r + 1)) L :=
  aeval (fun l => aeval (Sum.elim X fun l' => C (y l')) (law l)) σ

theorem aevalIdentity_403 {A : Type} [CommRing A] [Algebra k A] [Algebra L A] [IsScalarTower k L A]
    (σ : MvPolynomial (Fin (r + 1)) k) (law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)
    (y : Fin (r + 1) → L) (x : Fin (r + 1) → A) :
    aeval x (mvPolynomialInProof_292 σ law y) = aeval (fun l => aeval (Sum.elim x fun l' => algebraMap L A (y l')) (law l)) σ := by
  have h1 : ∀ p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      aeval x (aeval (Sum.elim X fun l' => C (y l')) p : MvPolynomial (Fin (r + 1)) L) =
        aeval (Sum.elim x fun l' => algebraMap L A (y l')) p := by
    intro p
    have := congrArg (fun φ => φ p)
      (MvPolynomial.comp_aeval (R := k) (Sum.elim X fun l' => C (y l')) ((aeval x).restrictScalars k))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    have hf : (fun o => aeval x (Sum.elim X (fun l' => C (y l')) o : MvPolynomial (Fin (r + 1)) L)) =
        Sum.elim x fun l' => algebraMap L A (y l') := funext fun o => by cases o <;> simp
    rw [this, hf]
  have := congrArg (fun φ => φ σ) (MvPolynomial.comp_aeval (R := k)
    (fun l => aeval (Sum.elim X fun l' => C (y l')) (law l)) ((aeval x).restrictScalars k))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
  rw [mvPolynomialInProof_292, this]
  simp_rw [h1]

theorem mvPolynomialIdentity_227 (f : L →ₐ[k] L') (σ : MvPolynomial (Fin (r + 1)) k)
    (law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) (y : Fin (r + 1) → L) :
    map (f : L →+* L') (mvPolynomialInProof_292 σ law y) = mvPolynomialInProof_292 σ law fun l => f (y l) := by
  have hm : ∀ p : MvPolynomial (Fin (r + 1)) L, map (f : L →+* L') p = mapAlgHom f p := fun p => rfl
  have h1 : ∀ p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k,
      mapAlgHom f (aeval (Sum.elim X fun l' => C (y l')) p : MvPolynomial (Fin (r + 1)) L) =
        aeval (Sum.elim X fun l' => C (f (y l'))) p := by
    intro p
    have := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := k) (Sum.elim X fun l' => C (y l')) (mapAlgHom f))
    simp only [AlgHom.comp_apply] at this
    have hf : (fun o => mapAlgHom f (Sum.elim X (fun l' => C (y l')) o : MvPolynomial (Fin (r + 1)) L)) =
        Sum.elim X fun l' => C (f (y l')) := funext fun o => by cases o <;> simp [mapAlgHom_apply]
    rw [this, hf]
  have := congrArg (fun φ => φ σ) (MvPolynomial.comp_aeval (R := k)
    (fun l => aeval (Sum.elim X fun l' => C (y l')) (law l)) (mapAlgHom f))
  simp only [AlgHom.comp_apply] at this
  rw [hm, mvPolynomialInProof_292, this]
  simp_rw [h1]
  rfl

end Corollaries.LogCotangent.CorollariesLogCotangentCondition_7
