import P.MixedShimuraVarieties.MixedShimuraBounds.LamCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.PureShimuraBounds.EffectiveWitnesses.AckAckSuccSucc
import P.MixedShimuraVarieties.MixedSiegelBounds.CoeffWeightedHomogeneousComponentOfModuleFinite

set_option autoImplicit false
namespace MixedShimuraBounds.J
open PureShimura MixedShimura
open PureShimuraBounds (submoduleCompletion SubmoduleCompletionPairIdentityData casesZero)
open PureShimuraBounds.J (MonoFamIsClosedIInterData B)
abbrev frameInProof := PureShimuraBounds.J.frameInProof
variable {m i : ℕ} {S : EvenAevalIdentityValuationData} {X Y : (ℕ → ℕ) → Prop}
theorem up (h : frameInProof m i X) (m' i' : ℕ) (a : m ≤ m' := by decide) (b : i ≤ i' := by decide) : frameInProof m' i' X := fun _ g l => PureShimuraBounds.J.frameInProof.at h g l i' a b
theorem analyticAtGtPolynomial (h : frameInProof m i X) (h' : frameInProof m i Y) : frameInProof m i fun F => X F ∧ Y F := fun F g l => ⟨h F g l, h' F g l⟩
theorem mulEqDiagonal (j : ∀ F, submoduleCompletion F → X F → Y (casesZero F)) (h : frameInProof m i X) : frameInProof m (1 + i) Y := PureShimuraBounds.J.frameInProof.intermediateFieldBound fun F g l => j _ (PureShimuraBounds.J.submoduleCompletion_4 g i) (h F g l)
theorem elimBound_2 {X Y : (ℕ → ℕ) → EvenAevalIdentityValuationData → Prop} (j : RelationTransGenCondition X Y) (p : frameInProof m i (MvPolynomialCarrier_2 · S)) (h : frameInProof m i (X · S)) : frameInProof m (1 + i) (Y · S) :=
  PureShimuraBounds.J.frameInProof.intermediateFieldBound fun F g l => j _ S (p F g l) (h F g l)
theorem lo (M : MonoFamIsClosedIInterData Y) (k n : ℕ) (j : ∀ F, submoduleCompletion F → X F → Y (casesZero^[k] (PureShimuraBounds.mvPolynomialPolynomial (casesZero^[n] F)))) (h : frameInProof m i X) (a : 6 ≤ m := by decide)
    (b : n + i ≤ 999 := by decide) : frameInProof (m + 1) k Y :=
  PureShimuraBounds.J.frameInProof.mvPolynomialPolynomial M k (i := n + i) (fun g => by rw [Function.iterate_add_apply]; exact j _ (PureShimuraBounds.J.submoduleCompletion_4 g i) (h _ g le_rfl)) a b
theorem castLeSubmoduleCompletion : MonoFamIsClosedIInterData (SubmoduleCompletionExplicitCondition · S) := fun F G l h D R s y k _ ξ t p w => by
  have := h D R s y k ξ t p w
  have z : 0 ≤ OptimalSubvarieties.ThetaGaloisOrbits.ht ξ := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have t0 : 0 ≤ t := nonneg_of_mul_nonneg_left (by simpa using w ∅ (by simp)) (Nat.cast_pos.2 (Module.finrank_pos (R := ℚ) (M := k)))
  have tendstoGtAtTop : 0 ≤ OptimalSubvarieties.ThetaGaloisOrbits.logDiscr_2 k := div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero k))) (Nat.cast_nonneg _)
  exact this.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (l R)) (by positivity))
theorem impWittVector : MonoFamIsClosedIInterData (NumberFieldSubalgebraCondition_8 · S) := fun F G l h D R s A a y y' k₀ k _ _ b c d => (h D R s A a y y' k₀ k b c d).imp
  (fun ⟨U, N, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ => ⟨U, N, u1, primrecGtUnpair, wittVector, u4.trans (pow_le_pow_right₀ (by linarith) (l R)), hNLeT_2⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀
      (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)]) (l R)) _) (Nat.cast_nonneg _))
theorem impWittVector_2 : MonoFamIsClosedIInterData (SubringSubCondition_5 · S) := fun F G l h D R s A a y y' k _ ξ b c => (h D R s A a y y' k ξ b c).imp
  (fun ⟨U, N, u1, primrecGtUnpair, wittVector, u4, hNLeT_2⟩ => ⟨U, N, u1, primrecGtUnpair, wittVector, u4, hNLeT_2.trans (pow_le_pow_right₀ (by linarith) (l R))⟩) fun w T t =>
    (w T t).trans (mul_le_mul_of_nonneg_right (add_le_add_right (pow_le_pow_right₀ (by linarith) (l R)) _) (Nat.cast_nonneg _))
theorem powLePowRightCastNonneg (h0 : OptimalSubvarieties.ThetaGaloisOrbits.submoduleField) : MonoFamIsClosedIInterData (SubringConditionCondition · S) := fun F G l h g M lv a f R finiteTypeEqSpec μ b 𝒢 c x d H e =>
  let ⟨ω, u, v⟩ := h g M lv a f R finiteTypeEqSpec μ b 𝒢 c x d H e
  ⟨ω, u.trans (pow_le_pow_right₀ (by linarith [(MixedSiegelBounds.P.matrixLeT h0 e).2.2, Nat.cast_nonneg (α := ℝ) d]) (l R)), v⟩
theorem addLeAddRight : MonoFamIsClosedIInterData (SubringContainsSpecialLinear_8 · S) := fun F G l h g r M R b lv finiteTypeEqSpec s δ V c =>
  let ⟨u, v, w⟩ := h g r M R b lv finiteTypeEqSpec s δ V c
  ⟨u, v.trans (l _), fun W o i => let ⟨P, p1, ⟨⟨k, k1Impl, k2Impl⟩, p2⟩, p3Impl⟩ := w W o i; ⟨P, p1, ⟨⟨k, k1Impl.trans (l _), k2Impl⟩, p2⟩, p3Impl⟩⟩
end MixedShimuraBounds.J
