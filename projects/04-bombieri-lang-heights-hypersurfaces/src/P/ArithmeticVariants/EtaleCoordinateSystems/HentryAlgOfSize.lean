module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftConditionCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
open Arithmetic.V Arithmetic.V.EffectiveForm
open Fintype (card)

namespace DerivationCardCondition

theorem algOfSize {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (hg : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, ⟨hdegImpl, hsum⟩, hvalImpl⟩ := hx
  exact ⟨H, hH, ⟨hdegImpl.trans hg, hsum.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, hvalImpl⟩

theorem algOfSize_20 {G : ℕ → ℕ} (hL : SizeCalculus.ModelCondition G) (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (D : Derivation ℚ E.K E.K) (x : E.K)
    (hτ : card E.τ ≤ g) (hD : ∀ i, AlgOfSize g E.y (D (E.y i))) (hx : AlgOfSize g E.y x) :
    AlgOfSize (G (G g)) E.y (D x / x) := by
  obtain ⟨hCol_6, -, -, -, -, -, -, wittVector_118, -⟩ := hL
  have hDx : AlgOfSize (G g) E.y (D x) := wittVector_118 E g D x ⟨hτ, hτ, hD⟩ hx
  have hinv : AlgOfSize (G g) E.y x⁻¹ := (hCol_6 E g x x hx hx).2.2.2.1
  rw [div_eq_mul_inv]
  exact (hCol_6 E (G g) _ _ hDx hinv).2.1

end DerivationCardCondition

theorem hentryAlgOfSize : ValuationConditionCondition_41 := by
  intro G hG hL E g s D u hτ hs hD hu
  have hentry : ∀ a i, AlgOfSize (G^[2] g) E.y (Matrix.of (fun a i => D a (u i) / u i) a i) :=
    fun a i => DerivationCardCondition.algOfSize_20 hL E g (D a) (u i) hτ (hD a) (hu i)
  have hcard : card (Fin s) ≤ G^[2] g := by
    simpa using hs.trans (hG.bLePow 2 g)
  have hdetImpl : AlgOfSize (G^[3] g) E.y (matrixDet_2 D u) := (hL.2.1 E (G^[2] g) (Fin s)).2 _ hcard hentry
  refine ⟨DerivationCardCondition.algOfSize (hG.valuationStrictBound_2 _).le hdetImpl, ?_⟩
  exact (hL.1 E (G^[3] g) _ _ hdetImpl hdetImpl).2.2.2.1

end Arithmetic.Variants.LogDerivativeLemmas.StrictDerivationTheory
