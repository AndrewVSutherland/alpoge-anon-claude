import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData

noncomputable section

namespace Arithmetic.FunctionFieldCurves.FieldRangeOfNormalToNormalTheory

open IntermediateField
open scoped NNReal

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω} {r : ℕ}

theorem algEquivOfRingEquiv {N N' : GenElimCondition L t} (hle : N.1 ≤ N'.1) {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {e : Fin r → V}
    (hR : AlgOfSizeQuotOfSizeCondition N ν e) : AlgOfSizeQuotOfSizeCondition N' ν e := fun γ b b' hm a =>
  hR (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, hle x.2⟩) b b' hm a

theorem tensorProductMemAdjoin {N N' : GenElimCondition L t} (hG : IsGalois L⟮t⟯ N'.1) (γ : Ω ≃ₐ[N.1] Ω) {x : Ω}
    (hx : x ∈ N'.1) : γ x ∈ N'.1 := by
  have : Normal L⟮t⟯ N'.1 := hG.to_normal
  let σ : Ω ≃ₐ[L⟮t⟯] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun y =>
    γ.commutes ⟨algebraMap L⟮t⟯ Ω y, N.1.algebraMap_mem y⟩
  rw [← AlgHom.fieldRange_of_normal (E := N'.1) ((σ : Ω →ₐ[L⟮t⟯] Ω).comp N'.1.val)]
  exact ⟨⟨x, hx⟩, rfl⟩

theorem sumEqMulVec (a : Fin r → Ω) (G : Fin r → Fin r → Ω) (e : Fin r → V) :
    ∑ i, a i • ∑ j, G i j • e j = ∑ j, (∑ i, a i * G i j) • e j := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

theorem sumGt_23 {N : GenElimCondition L t} {ν : FieldPointAbsoluteValueStrictData L t → V → ℝ≥0} {e : Fin r → V} (hR : AlgOfSizeQuotOfSizeCondition N ν e)
    (γ : Ω ≃ₐ[N.1] Ω) {b b' : FieldPointAbsoluteValueStrictData L t} (hm : b.MatrixAlgCondition γ b') (G : Fin r → Fin r → Ω)
    (appendInProof_8 : UnivSupCondition b'.1 (ν b') fun i => ∑ j, G i j • e j) :
    UnivSupCondition b.1 (ν b) fun i => ∑ j, γ (G i j) • e j := by
  intro a
  have hsum : ∀ j, (∑ i, a i * γ (G i j)) = γ (∑ i, γ.symm (a i) * G i j) := fun j => by
    simp [map_sum, map_mul]
  rw [sumEqMulVec]
  simp only [hsum]
  rw [← hR γ b b' hm, ← sumEqMulVec, appendInProof_8]
  congr 1
  funext i
  rw [hm, AlgEquiv.apply_symm_apply]

end Arithmetic.FunctionFieldCurves.FieldRangeOfNormalToNormalTheory

namespace Arithmetic.FunctionFieldCurves

open IntermediateField

theorem finiteMatrix : ValuationConditionVSubmodule_9 := by
  intro _ hLabBoundIdentity _ hx'UInProof ofRingEquivInProof L Ω _ _ _ t hB V _ _ _ _ _ _ _ _ N ν r e he hR hA
  classical
  have hM := hLabBoundIdentity L Ω t hB
  obtain ⟨-, -, -, extraInProof⟩ := hx'UInProof L Ω t hB V V V ν r e hA he
  obtain ⟨s, hs⟩ := hM.finite N _ extraInProof
  have hD : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ (g : Matrix (Fin r) (Fin r) Ω) (c : Fin r → Ω), (∀ i j, g i j ∈ N.1) ∧
      UnivSupCondition b.1 (ν b) fun i => c i • ∑ j, g i j • e j :=
    fun b => ofRingEquivInProof L Ω t hB V V V N ν r e b he hR (hA.1 b)
  choose g c hg appendInProof_8 using hD
  obtain ⟨N', hle, hmem, schemeInProof_20⟩ := hM.level N (s.biUnion fun b => Finset.univ.image (c b))
  refine ⟨N', hle, FieldRangeOfNormalToNormalTheory.algEquivOfRingEquiv hle hR, fun b => ?_⟩
  rcases hs b with hb | ⟨b', hb', hValuationIff⟩
  · refine ⟨1, fun i j => ?_, ?_⟩
    · by_cases h : i = j <;> simp [Matrix.one_apply, h, N'.1.one_mem, N'.1.zero_mem]
    · simpa [Matrix.one_apply] using hb
  · obtain ⟨γ, hγ⟩ := hM.conj N b b' hValuationIff
    have hc : ∀ i, c b' i ∈ N'.1 := fun i =>
      hmem _ (Finset.mem_biUnion.2 ⟨b', hb', Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    refine ⟨fun i j => γ (c b' i * g b' i j),
      fun i j => FieldRangeOfNormalToNormalTheory.tensorProductMemAdjoin schemeInProof_20 γ (N'.1.mul_mem (hc i) (hle (hg b' i j))), ?_⟩
    refine FieldRangeOfNormalToNormalTheory.sumGt_23 hR γ hγ _ ?_
    simpa [Finset.smul_sum, smul_smul] using appendInProof_8 b'

end Arithmetic.FunctionFieldCurves
