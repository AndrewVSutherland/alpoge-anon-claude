module
public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field
open Fintype (card)

namespace MonotoneIterateOfIdLeCardLeTheory

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have hidImpl : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le hidImpl hij b

theorem boundedDegree {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded e P) :
    Bounded e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end MonotoneIterateOfIdLeCardLeTheory

open MonotoneIterateOfIdLeCardLeTheory in
theorem bGtInl : ValuationConditionSizedCondition := by
  intro G hG bGt g σ ν F _ _ _ _ _ S X c' x' c x hS hspImpl hDepPos_3
  let E : FieldCharZeroCharZeroQuotData := ⟨X.K, S.U ⊕ S.T, S.vEqAlgebraicIndependent c' (x' ∘ .inl), hS.indep⟩
  have hfam : E.FamImpl (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, hH0, boundedDegree_138, hAevalIdentity_5⟩ := bGt.2.2.1 E (G g) σ (x' ∘ .inl) hfam hDepPos_3
  refine ⟨H, hH0, boundedDegree (powBoundInProof_6 hG (by norm_num : 2 ≤ 10) g) boundedDegree_138, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact hAevalIdentity_5
  have := hspImpl _ h'
  rw [aeval_rename] at this
  exact this

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
