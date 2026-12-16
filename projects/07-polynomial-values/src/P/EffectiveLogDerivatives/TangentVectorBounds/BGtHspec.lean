module
public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field

namespace IdLeIterateOfIdLeCardLeTheory

theorem mulLePow_3 {G : ℕ → ℕ} (hG : ValuationCondition G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => mulLePow_3 hG a) k _

theorem boundedDegree {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : Bounded a P) : Bounded b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem exceptionalInProof {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : Exceptional a t) :
    Exceptional b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, boundedDegree hab hb, he⟩

end IdLeIterateOfIdLeCardLeTheory

open IdLeIterateOfIdLeCardLeTheory in
theorem bGtHspec : ValuationConditionSizedCondition_2 := by
  intro G hG bGt liftCondition_220 g σ ν _ _ _ _ S X c' x' 𝒢 hS naturalInProof_44 F _ c x hspec
  let E : FieldCharZeroCharZeroQuotData := { K := X.K, τ := S.U ⊕ S.T, y := S.vEqAlgebraicIndependent c' (x' ∘ .inl), indep := hS.indep }
  have hPowBound_74 : G g ≤ G^[30] g := powBoundInProof_6 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have finInfLeD : E.FamImpl (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact exceptionalInProof hPowBound_74 (hS.size.1 j)
      · exact exceptionalInProof hPowBound_74 (hS.size.2.1 l)
  obtain ⟨h, hb, hNeInProof, hptImpl⟩ := liftCondition_220 E (G^[30] g) _ (Sum.elim c' x') 𝒢 finInfLeD hS.top naturalInProof_44
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, AlgOfSize (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      exceptionalInProof (mulLePow_3 hG _) (finInfLeD.2.2 l)
    obtain ⟨H, hH0, boundedDegree_138, hHspec_6⟩ :=
      bGt.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb hNeInProof
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact powBoundInProof_6 hG (by norm_num) g
    refine ⟨H, hH0, boundedDegree h32 boundedDegree_138, ?_⟩
    have hvImpl := hHspec_6 F (Sum.elim c x) hspec hz
    convert hvImpl using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, hHbmax, hzw⟩ := hptImpl F (Sum.elim c x) hspec hz
    exact ⟨z, hHbmax, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
