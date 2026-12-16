import Mathlib
import P.ClassFieldTheory.RiemannHypothesisReductions.Dslope
import P.ClassFieldTheory.RiemannHypothesisReductions.DedekindZetaEqDirichletCharacter
import P.ClassFieldTheory.RiemannHypothesisReductions.ValueNeZero
import P.ClassFieldTheory.RiemannHypothesisReductions.IsOpenIsOpenLtEq

namespace DeductionImpl

namespace SchemeSettingImpl

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

theorem schemeSetting_6 (h : NumberFieldDifferentiableCondition_3) : NeZeroDirichletCharacterCondition := by
  intro N _ χ s hs0 hs1 hzeroImpl
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K := CyclotomicField.isCyclotomicExtension N ℚ
  have : NumberField K := IsCyclotomicExtension.numberField {N} ℚ K
  have hN : N ≠ 0 := NeZero.ne N
  obtain ⟨Z, hZIdentity, hZeq, hDirichletCharacter⟩ := h K
  have hs : s ≠ 1 := by
    intro h1
    rw [h1] at hs1
    simp at hs1
  have hF : DifferentiableOn ℂ (fun t ↦ Z t * heightOneSpectrumAsIdeal_2 N K t) {(1 : ℂ)}ᶜ :=
    (hZIdentity.mul (differentiableInProof_11 (K := K) hN)).differentiableOn
  have hG : DifferentiableOn ℂ
      (fun t ↦ (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t) {(1 : ℂ)}ᶜ := by
    intro t ht
    have ht' : t ≠ 1 := ht
    apply DifferentiableAt.differentiableWithinAt
    apply DifferentiableAt.mul (differentiableAt_id.sub_const 1)
    have := DifferentiableAt.fun_finsetProd (u := Finset.univ)
      (f := fun (χ' : DirichletCharacter ℂ N) t ↦ χ'.LFunction t) (x := t)
      (fun χ' _ ↦ DirichletCharacter.differentiableAt_LFunction χ' t (Or.inl ht'))
    simpa using this
  have hEqImpl : ∀ t : ℂ, 1 < t.re →
      Z t * heightOneSpectrumAsIdeal_2 N K t = (t - 1) * ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction t := by
    intro t ht
    rw [hZeq t ht, mul_assoc, dedekindZetaEqDirichletCharacter (N := N) (K := K) ht]
  have key := isOpenIsOpenComplSingletonEq hF hG hEqImpl (s := s) hs
  have hprodImpl : ∏ χ' : DirichletCharacter ℂ N, χ'.LFunction s = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ χ) hzeroImpl
  simp only [hprodImpl, mul_zero] at key
  rcases mul_eq_zero.mp key with hZImpl | hB
  · exact hDirichletCharacter s hs0 hZImpl
  · exact absurd hB (valueNeZero_225 (K := K) hN hs0)

end SchemeSettingImpl

end DeductionImpl
