module
public import P.EffectiveLogDerivatives.TangentVectorBounds.ArithmeticVariantsCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.Field

namespace ElimCompInrIdLeIterateOfIdLeTheory

theorem powBoundInProof_6 {G : ℕ → ℕ} (hG : ValuationCondition G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have hidImpl : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le hidImpl k b)

theorem powBoundInProof_185 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (powBoundInProof_6 hL.1 hi b).trans (hL.2 b)

theorem boundedDegree {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : Bounded e H) (he : e ≤ e') : Bounded e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem exceptionalInProof {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb he, hz⟩

theorem arithmeticOne {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : MvPolynomialAevalCondition_2 e r t) (he : e ≤ e') : MvPolynomialAevalCondition_2 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem specialisesInProof_8 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : Specialises (Sum.elim c' x') (Sum.elim c x)) : Specialises x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem logNonneg_6 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem valueNonneg_2 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end ElimCompInrIdLeIterateOfIdLeTheory

open ElimCompInrIdLeIterateOfIdLeTheory in
theorem hcardHg : ArithmeticVariantsCondition_84 := by
  intro hTU skelInProof_2 integralNormalizationInProof hEvalGtElim hIndepGt hVal hLinearIndependentGt arithmeticAllDegreesForm hTB G G' hL logHeightInProof_12 hLogLePow_16 hCompInProof_9 hPW hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT isIntegralInProof_181 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', SubringEtaleLamEtaleRegData, hNormLeT, hLogLeZ, hSp, kInProof⟩ := hCompInProof_9 g σ ν F ρ S x v c hcard hρ hS hT isIntegralInProof_181
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (exceptionalInProof (integralNormalizationInProof G hG logHeightInProof_12 g σ ν F S X c' x' c x hLogLeZ hSp hind)
      (powBoundInProof_185 hL (by norm_num) g))
  obtain ⟨v', hT', hv', hJImpl⟩ := hIndepGt G hG logHeightInProof_12 hLogLePow_16 g σ ν ρ S X c' x' hcard hρ hLogLeZ kInProof
    (skelInProof_2 σ ν X.K F ρ x' x (specialisesInProof_8 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, aevalEqPolynomial, x₀, e, hFG, hCoordIdentity_2, hjacImpl⟩ := hLinearIndependentGt hTU hTB σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, naturalInProof_44, hElimCompInr, hrel⟩ :=
    arithmeticAllDegreesForm G hG logHeightInProof_12 hSR g σ ν S X c' x' v' SubringEtaleLamEtaleRegData K₀ ι aevalEqPolynomial x₀ e hcard hNormLeT hLogLeZ hv' hJImpl hFG hCoordIdentity_2 hjacImpl
  rcases hEvalGtElim G hG logHeightInProof_12 hPW g σ ν S X c' x' 𝒢 hLogLeZ naturalInProof_44 F c x hSp with hE | ⟨z, hHbmax, hzcImpl, hzx⟩
  · exact .inr (.inl (exceptionalInProof hE (powBoundInProof_185 hL (by norm_num) g)))
  have hvalImpl := hVal hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => hHbmax _ (hElimCompInr s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast powBoundInProof_185 hL (by norm_num) g'
  refine .inr (.inr (arithmeticOne (hrel F g' r hg' hr z x v c hHbmax hzx hzcImpl hvalImpl hV ?_ ?_)
    (powBoundInProof_185 hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (logNonneg_6 F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (valueNonneg_2 _)).trans (hc j)

end Arithmetic.Variants.LogDerivativeLemmas.Field.MatrixTranslateIsSymmPhaseCases
