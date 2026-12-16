import P.DiophantineApplications.PlaneOcticHeights.ExpInjWithZero
import P.DiophantineApplications.PlaneOcticHeights.ArithmeticCondition

noncomputable section

namespace Arithmetic.PlaneOctic

open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers

namespace centerInvariant_3

def F {K : Type} [Field K] (a b c e : K) : K := octicQuartic ((a - b) ^ 2 - 4 * (c * e)) (a * b) (c * e)

theorem centerInvariantEq {K : Type} [Field K] (v : Fin 4 → K) : planeOctic v = F (v 0) (v 1) (v 2) (v 3) := rfl

theorem conjIdentityIdentity_14 {K : Type} [Field K] (u : Fin 4 → K) :
    planeOctic (u ∘ pairSwap 0) = F (u 0) (u 1) (u 2) (u 3) := by
  simp [centerInvariantEq, pairSwap, Function.comp_apply, Equiv.swap_apply_def]

theorem conjIdentityIdentity_12 {K : Type} [Field K] (u : Fin 4 → K) :
    planeOctic (u ∘ pairSwap 1) = F (u 0) (u 2) (u 1) (u 3) := by
  simp [centerInvariantEq, pairSwap, Function.comp_apply, Equiv.swap_apply_def]

theorem conjIdentityIdentity_24 {K : Type} [Field K] (u : Fin 4 → K) :
    planeOctic (u ∘ pairSwap 2) = F (u 0) (u 3) (u 2) (u 1) := by
  simp [centerInvariantEq, pairSwap, Function.comp_apply, Equiv.swap_apply_def]

theorem existsSubmoduleAnalyticAt {K : Type} [Field K] (a b c e : K) (hs : a + b + c + e = 0) (h : F a b c e = 0) :
    F a b c e = 0 ∧ F b a c e = 0 ∧ F a b e c = 0 ∧ F b a e c = 0 ∧
      F c e a b = 0 ∧ F e c a b = 0 ∧ F c e b a = 0 ∧ F e c b a = 0 := by
  have hm : (c - e) ^ 2 - 4 * (a * b) = (a - b) ^ 2 - 4 * (c * e) := by
    linear_combination (c + e - a - b) * hs
  have hMulMemAdjoin : F c e a b = F a b c e := by
    unfold F; rw [hm]; unfold octicQuartic; ring
  have h1 : ∀ x y z w : K, F y x z w = F x y z w := by intro x y z w; unfold F; ring_nf
  have h2 : ∀ x y z w : K, F x y w z = F x y z w := by intro x y z w; unfold F; ring_nf
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact h
  · rw [h2]; exact h
  · rw [h1, h2]; exact h
  · rw [hMulMemAdjoin]; exact h
  · rw [h1, hMulMemAdjoin]; exact h
  · rw [h2, hMulMemAdjoin]; exact h
  · rw [h1, h2, hMulMemAdjoin]; exact h

theorem centerInvariant {K : Type} [Field K] (α A B C E : K) (hα : α ^ 4 = 2)
    (h1 : A ^ 2 + B ^ 2 = α * C * E) (h2 : C ^ 2 + E ^ 2 = α * A * B) :
    A ^ 8 + B ^ 8 + -C ^ 8 + -E ^ 8 = 0 ∧ F (A ^ 8) (B ^ 8) (-C ^ 8) (-E ^ 8) = 0 := by
  set β := α ^ 2 with hAddIdentity_9
  set P := A * B with hP
  set Q := C * E with hQ
  have hβ : β ^ 2 = 2 := by rw [hAddIdentity_9, ← pow_mul]; exact hα
  have s1 : (A ^ 2 + B ^ 2) ^ 2 = β * Q ^ 2 := by rw [h1, hAddIdentity_9, hQ]; ring
  have s2 : (C ^ 2 + E ^ 2) ^ 2 = β * P ^ 2 := by rw [h2, hAddIdentity_9, hP]; ring
  have hAB : A ^ 8 + B ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((A ^ 2 + B ^ 2) ^ 2 + β * Q ^ 2 - 4 * P ^ 2) * s1 + Q ^ 4 * hβ
  have hCE : C ^ 8 + E ^ 8 = 2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2 := by
    linear_combination ((C ^ 2 + E ^ 2) ^ 2 + β * P ^ 2 - 4 * Q ^ 2) * s2 + P ^ 4 * hβ
  refine ⟨by linear_combination hAB - hCE, ?_⟩
  have hm : (A ^ 8 - B ^ 8) ^ 2 - 4 * (-C ^ 8 * -E ^ 8)
      = 8 * P ^ 2 * Q ^ 2 * (5 * P ^ 2 * Q ^ 2 - 2 * β * (P ^ 4 + Q ^ 4)) := by
    linear_combination (A ^ 8 + B ^ 8 + (2 * P ^ 4 + 2 * Q ^ 4 - 4 * β * P ^ 2 * Q ^ 2)) * hAB
      + 16 * P ^ 4 * Q ^ 4 * hβ
  have hp : A ^ 8 * B ^ 8 = P ^ 8 := by rw [hP]; ring
  have ht : -C ^ 8 * -E ^ 8 = Q ^ 8 := by rw [hQ]; ring
  unfold F
  rw [hm, hp, ht]
  unfold octicQuartic
  linear_combination 65536 * P ^ 8 * Q ^ 8 * (P ^ 4 + Q ^ 4) ^ 2 * (P ^ 8 * β ^ 2 + 2 * P ^ 8
    - 10 * P ^ 6 * Q ^ 2 * β + 2 * P ^ 4 * Q ^ 4 * β ^ 2 + 21 * P ^ 4 * Q ^ 4
    - 10 * P ^ 2 * Q ^ 6 * β + Q ^ 8 * β ^ 2 + 2 * Q ^ 8) * hβ

theorem gramEqDet {K : Type} [Field K] (u : Fin 4 → K) (i0 i1Impl i2Impl i3Impl : Fin 4) (h01Impl : i0 ≠ i1Impl)
    (hAddSubgroupBound : i0 ≠ i2Impl) (hAddNeZero_2 : i0 ≠ i3Impl) (h12 : i1Impl ≠ i2Impl) (h13 : i1Impl ≠ i3Impl) (h23 : i2Impl ≠ i3Impl)
    (hs : u i0 + u i1Impl + u i2Impl + u i3Impl = 0) (hF : F (u i0) (u i1Impl) (u i2Impl) (u i3Impl) = 0) :
    IsOnOctic u := by
  obtain ⟨oneMemPow, powBoundInProof, oneBound, mulBoundInProof_4, powBoundInProof_18, powDivisibility_2, mulLePow_13, addBound_44⟩ := existsSubmoduleAnalyticAt _ _ _ _ hs hF
  fin_cases i0 <;> fin_cases i1Impl <;> fin_cases i2Impl <;> fin_cases i3Impl <;>
    simp only [ne_eq, not_true_eq_false] at h01Impl hAddSubgroupBound hAddNeZero_2 h12 h13 h23 <;>
    first
    | (refine ⟨0, ?_⟩; rw [conjIdentityIdentity_14]; assumption)
    | (refine ⟨1, ?_⟩; rw [conjIdentityIdentity_12]; assumption)
    | (refine ⟨2, ?_⟩; rw [conjIdentityIdentity_24]; assumption)

end centerInvariant_3

theorem centerInvariant_3 : BoxConditionCondition_2 := by
  intro K _ u h
  obtain ⟨σ, α, A, B, C, E, hα, tailInProof_5, sumFinsuppEquivProdFinsuppInProof_3, hMaxEqLeMaxRight_3, hPowIdentity_16, h1, h2⟩ := h
  obtain ⟨hs, hF⟩ := centerInvariant_3.centerInvariant α A B C E hα h1 h2
  have hC : -C ^ 8 = u (σ 2) := by rw [hMaxEqLeMaxRight_3]; ring
  have hE : -E ^ 8 = u (σ 3) := by rw [hPowIdentity_16]; ring
  rw [tailInProof_5, sumFinsuppEquivProdFinsuppInProof_3, hC, hE] at hs hF
  exact centerInvariant_3.gramEqDet u _ _ _ _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) hs hF

end Arithmetic.PlaneOctic
