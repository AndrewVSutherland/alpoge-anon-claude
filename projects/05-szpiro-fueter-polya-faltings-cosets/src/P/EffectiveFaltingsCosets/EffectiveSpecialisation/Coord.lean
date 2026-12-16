module
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.Max
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.Chart
public import P.EffectiveFaltingsCosets.EffectiveSpecialisation.AevalIdentity

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent
open NumberField Height Module MvPolynomial

namespace EffectiveFormImpl
open Arithmetic.V.EffectiveForm

variable {r : ℕ} {B : Finset (Fin (r + 1))}

abbrev EffectiveFormCarrier (r : ℕ) (B : Finset (Fin (r + 1))) : Type :=
  Unit ⊕ Fin (r + 1) ⊕ (Fin (r + 1) × B) ⊕ (Fin (r + 1) × B) ⊕ B

def EffectiveFormCarrier.aevalIdentity_4 : EffectiveFormCarrier r B := Sum.inl ()

def EffectiveFormCarrier.coordImpl (l : Fin (r + 1)) : EffectiveFormCarrier r B := Sum.inr (Sum.inl l)

def EffectiveFormCarrier.adjoinRootMaximalIdeal (l : Fin (r + 1)) (b : B) : EffectiveFormCarrier r B := Sum.inr (Sum.inr (Sum.inl (l, b)))

def EffectiveFormCarrier.shift (l : Fin (r + 1)) (b : B) : EffectiveFormCarrier r B :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b))))

def EffectiveFormCarrier.isClosedImmersionEqRange (b : B) : EffectiveFormCarrier r B := Sum.inr (Sum.inr (Sum.inr (Sum.inr b)))

def mvPolynomialInProof_35 (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (EffectiveFormCarrier r B) ℤ :=
  rename (fun o : Option (Fin (r + 1)) => o.elim EffectiveFormCarrier.aevalIdentity_4 EffectiveFormCarrier.coordImpl) q

theorem cardIdentity_78 :
    Fintype.card (EffectiveFormCarrier r B) =
      1 + (r + 1 + ((r + 1) * B.card + ((r + 1) * B.card + B.card))) := by
  simp [EffectiveFormCarrier, Fintype.card_sum, Fintype.card_prod]

theorem cardBound_100 {G : ℕ → ℕ} (hG : ValuationCondition G) {g : ℕ} (hr : r + 1 ≤ g) :
    Fintype.card (EffectiveFormCarrier r B) ≤ G g := by
  have hB : B.card ≤ r + 1 := by simpa using B.card_le_univ
  have h3 : (g + 2) ^ 3 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have hm : (r + 1) * B.card ≤ g * g := Nat.mul_le_mul hr (hB.trans hr)
  rw [cardIdentity_78]
  nlinarith

theorem aevalIdentity_147 {A : Type} [CommRing A] (v : EffectiveFormCarrier r B → A)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval v (mvPolynomialInProof_35 q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (v EffectiveFormCarrier.aevalIdentity_4)
      fun l => v (EffectiveFormCarrier.coordImpl l)) q := by
  rw [mvPolynomialInProof_35, aeval_rename]
  congr 2
  funext o
  cases o <;> rfl

def mvPolynomialEmpty (μ : MvPolynomial Unit ℤ) (qs : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ)
    (o : Fin (r + 1)) : EffectiveFormCarrier r B → MvPolynomial (EffectiveFormCarrier r B) ℤ
  | Sum.inl () => rename (fun _ => EffectiveFormCarrier.aevalIdentity_4) μ
  | Sum.inr (Sum.inl l) => if l = o then X (EffectiveFormCarrier.coordImpl l) - 1 else 0
  | Sum.inr (Sum.inr (Sum.inl (l, b))) =>
    X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b) * X (EffectiveFormCarrier.coordImpl b.1) - X (EffectiveFormCarrier.coordImpl l)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) =>
    X (EffectiveFormCarrier.shift l b) - 1 - X (EffectiveFormCarrier.adjoinRootMaximalIdeal l b)
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) =>
    X (EffectiveFormCarrier.isClosedImmersionEqRange b) * X (EffectiveFormCarrier.coordImpl b.1) ^ e - mvPolynomialInProof_35 qs

def univErase_3 (o : Fin (r + 1)) : Finset (EffectiveFormCarrier r B) :=
  (Finset.univ.erase o).image EffectiveFormCarrier.coordImpl

def idealEqZero {F : Type} [Field F] (t : F) (ζ : Fin (r + 1) → F) (e : ℕ) (σ : F) :
    EffectiveFormCarrier r B → F
  | Sum.inl () => t
  | Sum.inr (Sum.inl l) => ζ l
  | Sum.inr (Sum.inr (Sum.inl (l, b))) => ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl (l, b)))) => 1 + ζ l / ζ b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b))) => σ / ζ b ^ e

def effectiveForm_9 (G : ℕ → ℕ) (m : ℕ) : ℕ := G^[16] m

end EffectiveFormImpl

end Corollaries.GeneratedCotangent
