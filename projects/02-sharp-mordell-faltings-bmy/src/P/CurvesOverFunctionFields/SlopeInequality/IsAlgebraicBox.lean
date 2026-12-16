import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical Pointwise

theorem isAlgebraicBox : ArithmeticValuationCondition_9 := by
  intro hC interCondition_5 arithmeticSubmoduleMatrix_87 hK extInProof_4 hMem_2 hSU numInProof_5 k F _ _ _ _ X hg Q Δ hΔ a b a' b' i i' hb hdegImpl hLinearIndependentGt hSp
  have hMvPolynomialNeZero_3 : Q.Y.K Δ = 0 := ((hK k F X hg Q).2 Δ hΔ.1).1
  have hinj := (extInProof_4 k F X hg Q).1
  have isAlgebraicInProof_2 : ∀ (n : ℤ) (i0 : ℕ) s, s ∈ box ⊤ (X.R n 0) → s ∈ valuationBound_4 X.D i0 →
      Q.ι s ∈ pImpl Q.Φ (n • Q.Y.K + -Finsupp.single Δ (i0 : ℤ)) := by
    intro n i0 s hs hvImpl
    have h1 := (hC.placeCondition Q.Φ Q.G _ _).1 ((extInProof_4 k F X hg Q).2.1 n s hs)
    have h2 := ((hMem_2 k F X hg Q Δ hΔ i0).1 s).1 hvImpl
    refine (hC.placeCondition Q.Φ Q.G _ _).2 fun P' => ?_
    by_cases hP : P' = Δ
    · rw [hP]
      simpa [hMvPolynomialNeZero_3] using h2
    · have := h1 P'
      simpa [Finsupp.single_apply, Ne.symm hP] using this
  have hAddEqBy_114 : ∀ (n n' : ℤ) (f f' : F), f ∈ X.R n 0 → f' ∈ X.R n' 0 → f * f' ∈ X.R (n' + n) 0 := by
    intro n n' f f' hf hf'
    have := ((interCondition_5 k F X).2 (n • X.K + 0)).2.1 (n' • X.K + 0) f hf f' hf'
    have e : n • X.K + 0 + (n' • X.K + 0) = (n' + n) • X.K + 0 := by rw [add_smul]; abel
    rw [e] at this
    exact this
  have hTMemBox : ∀ s t, s ∈ box (X.R a' 0) (X.R b' 0) → t ∈ box (X.R a 0) (X.R b 0) →
      s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0) := by
    intro s t hs ht
    refine submoduleISupInduction (p := fun s => s * t ∈ box (X.R (a + a') 0) (X.R (b + b') 0))
      (fun u hu q hq => ?_) (fun s1 s2 h1 h2 => ?_) hs
    · exact mulMemBox (fun f hf => hAddEqBy_114 a' a u f hu hf) (fun f hf => hAddEqBy_114 b' b q f hq hf) ht
    · rw [add_mul]
      exact Submodule.add_mem _ h1 h2
  have hAddEqBy_223 : ∀ s t, s ∈ SSImpl X a' b' i' → t ∈ SSImpl X a b i → s * t ∈ SSImpl X (a + a') (b + b') (i + i') := by
    intro s t hs ht
    obtain ⟨hs1, hs2Impl⟩ := Submodule.mem_inf.1 hs
    obtain ⟨ht1Impl, ht2Impl⟩ := Submodule.mem_inf.1 ht
    refine Submodule.mem_inf.2 ⟨hTMemBox s t hs1 ht1Impl, ((hMem_2 k F X hg Q Δ hΔ _).1 _).2 ?_⟩
    have := Δ.algebraMapInProof_3 hC.unfoldVAdd (((hMem_2 k F X hg Q Δ hΔ i').1 s).1 hs2Impl) (((hMem_2 k F X hg Q Δ hΔ i).1 t).1 ht2Impl)
    rw [map_mul, Nat.cast_add, add_comm]
    exact this
  set A : EqnLocallyOpensToBaseData Q.Φ Q.G := b' • Q.Y.K + -Finsupp.single Δ (i' : ℤ) with hA
  set B : EqnLocallyOpensToBaseData Q.Φ Q.G := b • Q.Y.K + -Finsupp.single Δ (i : ℤ) with hB
  set M : Submodule Q.Φ Q.G := Submodule.span Q.Φ (Q.ι '' SSImpl X a' b' i') with hM
  have hCoeffEqMulPos : M ≤ pImpl Q.Φ A := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    exact isAlgebraicInProof_2 b' i' s (boxInclusion le_top le_rfl (Submodule.mem_inf.1 hs).1) (Submodule.mem_inf.1 hs).2
  have transcendentalAlgebraMap_9 : ∀ P' : PlaceImpl Q.Φ Q.G, ∃ s ∈ M, s ≠ 0 ∧ P'.valuationIdentity s + A P' = 0 := by
    intro P'
    obtain ⟨s, hs, hs0, he⟩ := hLinearIndependentGt P'
    exact ⟨Q.ι s, Submodule.subset_span ⟨s, hs, rfl⟩, fun h => hs0 (hinj (by rw [h, map_zero])), he⟩
  have hSubEqGenus : (B - A).asIdealEqP = (b - b') * (2 * genusImpl k F - 2) - i + i' := by
    rw [hA, hB, aevalLeTotalDegree, mLeAdd, mLeAdd, mulIdentity_59, mulIdentity_59, mapNegEq, mapNegEq, finsuppEqMul, finsuppEqMul,
      hC.ratFunc_7 Q.Φ Q.G Q.Y, Q.genusIdentity]
    ring
  have hGenusIdentityIdentity := arithmeticSubmoduleMatrix_87 Q.Φ Q.G Q.Y A B M hCoeffEqMulPos transcendentalAlgebraMap_9 (by rw [hSubEqGenus, Q.genusIdentity]; exact hdegImpl)
  have hupImpl := hSU k F X hg Q Δ hΔ a b i hb hSp
  have hAB : A + B = (b + b') • Q.Y.K + -Finsupp.single Δ ((i + i' : ℕ) : ℤ) := by
    rw [hA, hB, add_smul, Nat.cast_add, Finsupp.single_add]
    abel
  intro e he
  obtain ⟨he1, he2Impl⟩ := Submodule.mem_inf.1 he
  apply numInProof_5 k F X hg Q
  have h1 := isAlgebraicInProof_2 (b + b') (i + i') e he1 he2Impl
  rw [← hAB] at h1
  have h2 := (mul_le_mul' (le_refl M) hupImpl) (hGenusIdentityIdentity h1)
  rw [hM, Submodule.span_mul_span] at h2
  refine Submodule.span_le.2 ?_ h2
  rintro _ ⟨_, ⟨s, hs, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
  exact Submodule.subset_span ⟨s * t, hAddEqBy_223 s t hs ht, map_mul _ _ _⟩

end Arithmetic.FunctionFieldCurves.SlopeInequality
