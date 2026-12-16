import P.ResidueGeometry.PrimeErrorTerms.LeTransLtOfLtOfLe
import P.AbcPolynomialMethod.AllDegreesAbcConstants.NumberFieldNonneg

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairMemDomUpperData
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits ArithmeticProofFramework.Ultralimits.BoundedDegreeCondition RadialMetricAction

theorem partsDep : PrimeNeZeroCondition_40 := by
  intro n σ _ _ α γ hNeInProof a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealTheory.cardBoundIdentity_3 hNeInProof ha
  have dep : ∀ (l : Λ) m, subMembership (fun j => CombToNNRealTheory.cardBound η Λ a (α, l, j)) (m + 1) ≤
      subMembership (fun j => CombToNNRealTheory.cardBound η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealTheory.subMembershipIdentity_5, CombToNNRealTheory.subMembershipIdentity_5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, tendstoGtElimDistinct 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealTheory.aevalNeIdeal E α γ (zMod_32 (N v))) (CombToNNRealTheory.cardBound η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealTheory.zModIdentity_34 (N v)
    simpa only [one_mul, CombToNNRealTheory.expEqPolynomialIdentity] using CombToNNRealTheory.combIdentity_3 hE hNeInProof 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealTheory.exists_liftImpl hs
  simp only [label]
  rw [CombToNNRealTheory.expEqPolynomialIdentity, CombToNNRealTheory.expEqPolynomialIdentity, CombToNNRealTheory.combIdentity_3 hE hNeInProof 𝒥 hβ hχ dep,
      CombToNNRealTheory.combIdentity_4 𝒥 hE, hENNRealGt,
    CombToNNRealTheory.evalIdentityEqUniv hN fun t => 𝒥.comb (CombToNNRealTheory.aevalNeIdeal E α γ t) (CombToNNRealTheory.cardBound η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealTheory.sumEqCard 𝒥 hE hNeInProof hK hη existsCongr hl (b := CombToNNRealTheory.cardBound η Λ b)
    (fun l m => by simp only [CombToNNRealTheory.completionIdentity, CombToNNRealTheory.subMembershipIdentity_5, hb, sub_self]) hc (parts η Λ)
        (card.symm ▸ hp) s
  have size := (CombToNNRealTheory.sumBound_29 (Finset.univ.map ⟨_, hN⟩) _ s).trans
      (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealTheory.combLeCard 𝒥 (CombToNNRealTheory.zModInfty hE hNeInProof t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResidueGeometry.lo η x ^ 2 * ResidueGeometry.windowMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealTheory.valueNonneg_31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealTheory.numberFieldNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealTheory.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

end Arithmetic.E.PairMemDomUpperData
