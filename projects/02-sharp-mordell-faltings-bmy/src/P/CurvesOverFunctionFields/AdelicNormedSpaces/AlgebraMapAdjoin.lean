import P.CurvesOverFunctionFields.AdelicNormedSpaces.InjectiveLeMul

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open IntermediateField Module MapEqOfSubLtLevelTheory
open scoped NNReal

theorem algebraMapAdjoin : FinrankConditionCutOutInWeight_3 := by
  intro _ hA L Ω _ _ _ t hB N
  have hM := hA.mean L Ω t hB
  have hI := hM.vInProof
  refine ⟨fun σ hσ => arithmeticPair_2 hB hM N σ hσ, fun h1 => ?_, fun h1 => ?_⟩
  · have hN : N.1 = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    have h0 : (fun b : FieldPointAbsoluteValueStrictData L t => 1 - b.mvPolynomialIdentity N) = 0 :=
      funext fun b => by rw [oneIdentity_120 hB hM N hN b]; simp
    rw [GenElimCondition.overEqLift, h0, hI.aevalIff]
    norm_num
  classical
  have := isTorsionFreeInProof (L := L) (t := t)
  have := subEqSubmoduleSystem hB
  have := hB.alg
  have := hB.closed
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have := N.2
  have hnc : Nat.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed _ _ Ω, Field.finSepDegree_eq_finrank_of_isSeparable]
  have : Finite (N.1 →ₐ[L⟮t⟯] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hnc]; exact Module.finrank_pos.ne')
  let _ : Fintype (N.1 →ₐ[L⟮t⟯] Ω) := Fintype.ofFinite _
  have hcard : Fintype.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [Fintype.card_eq_nat_card, hnc]
  let lift : (N.1 →ₐ[L⟮t⟯] Ω) → (Ω ≃ₐ[L⟮t⟯] Ω) := fun τ =>
    AlgEquiv.ofBijective (τ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have hlift : ∀ τ (c : N.1), lift τ c = τ c := fun τ c => by
    have h := τ.liftNormal_commutes Ω c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  let incl : N.1 →ₐ[L⟮t⟯] Ω := N.1.val
  let T := (Finset.univ : Finset (N.1 →ₐ[L⟮t⟯] Ω)).erase incl
  have dirInProof_11 : ∀ τ ∈ T, ∃ c ∈ N.1, lift τ c ≠ c := by
    intro τ hτ
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (Finset.mem_erase.1 hτ).1 (AlgHom.ext fun c => (hlift τ c).symm.trans (h c c.2))
  have hAevalGtElim_2 : ∀ τ ∈ T, SubmoduleColIdentityCondition (arithmeticPair N (lift τ)) := fun τ hτ => arithmeticPair_2 hB hM N _ (dirInProof_11 τ hτ)
  let S : FieldPointAbsoluteValueStrictData L t → Finset (N.1 →ₐ[L⟮t⟯] Ω) := fun b =>
    Finset.univ.filter fun τ => ∀ c : N.1, b.1 (τ c) = b.1 c
  have hInjectiveGt : ∀ τ b, arithmeticPair N (lift τ) b = if τ ∈ S b then b.mvPolynomialIdentity N else 0 := by
    intro τ b
    have key : (∀ c ∈ N.1, b.1 (lift τ c) = b.1 c) ↔ τ ∈ S b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h c => by rw [← hlift]; exact h c c.2, fun h c hc => by
        have := h ⟨c, hc⟩
        rwa [← hlift] at this⟩
    by_cases h : τ ∈ S b
    · rw [iteEqLeftIffAbsurdEq N _ (key.2 h)]
      simp [h]
    · rw [valueEqZero_785 N _ (mt key.1 h)]
      simp [h]
  have hExpBound_13 : ∀ b, ∑ τ ∈ T, arithmeticPair N (lift τ) b = ((S b).card - 1 : ℝ) * b.mvPolynomialIdentity N := by
    intro b
    have hinImpl : incl ∈ S b := by simp [S, incl]
    simp only [hInjectiveGt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : T.filter (· ∈ S b) = (S b).erase incl := by
      ext τ
      simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem hinImpl, Nat.cast_sub (Finset.card_pos.2 ⟨incl, hinImpl⟩)]
    simp
  have hnInProof : ∀ b, 1 - b.mvPolynomialIdentity N ≤ ∑ τ ∈ T, arithmeticPair N (lift τ) b := by
    intro b
    obtain ⟨m, f, hf, hk, h1⟩ := injectiveLeMul hB hM N b
    have hmSImpl : m ≤ (S b).card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S b)
        (fun j _ => by simp [S, hk j]) (fun i _ j _ h => hf h)
      simpa using this
    have hu := (hM.valuationIdentity_2 N b).1
    rw [hExpBound_13 b]
    have : (m : ℝ) * b.mvPolynomialIdentity N ≤ (S b).card * b.mvPolynomialIdentity N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hmSImpl) hu.le
    linarith
  obtain ⟨hψ, spanUniv_33⟩ := hI.mprInProof hM.both T (fun τ => arithmeticPair N (lift τ)) hAevalGtElim_2
  have hφ : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => 1 - b.mvPolynomialIdentity N := by
    refine ⟨⟨N, fun b b' h => by show 1 - b.mvPolynomialIdentity N = 1 - b'.mvPolynomialIdentity N; rw [andCongrRightEq N h]⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := keyInductionOnGt hM T (fun τ b => arithmeticPair N (lift τ) b = 0)
      fun τ hτ => valueEqZero_450 hM N _ (dirInProof_11 τ hτ)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h0 : ∑ τ ∈ T, arithmeticPair N (lift τ) b = 0 := Finset.sum_eq_zero (hp b hb)
    have := hnInProof b
    have := oneBound_211 N b
    linarith
  have hle : N.overEqLift + 2 ≤ ∑ τ ∈ T, eNNRealLeBall (arithmeticPair N (lift τ)) := by
    rw [← spanUniv_33, GenElimCondition.overEqLift, sub_add_cancel]
    exact hI.mono hM.both hφ hψ fun b => by rw [Finset.sum_apply]; exact hnInProof b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have := Module.finrank_pos (R := L⟮t⟯) (M := N.1)
    omega
  obtain ⟨τ₀, isSymmInProof_32, hmax⟩ := T.exists_max_image (fun τ => eNNRealLeBall (arithmeticPair N (lift τ))) hT
  have h0 : 0 ≤ eNNRealLeBall (arithmeticPair N (lift τ₀)) :=
    hI.nonneg _ (hAevalGtElim_2 τ₀ isSymmInProof_32) fun b => valueNonneg_147 hM N _ b
  have isPreconnectedInProof_12 : (T.card : ℝ) ≤ finrank L⟮t⟯ N.1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    exact_mod_cast Nat.sub_le _ _
  refine ⟨lift τ₀, dirInProof_11 τ₀ isSymmInProof_32, ?_⟩
  calc N.overEqLift + 2 ≤ ∑ τ ∈ T, eNNRealLeBall (arithmeticPair N (lift τ)) := hle
    _ ≤ T.card • eNNRealLeBall (arithmeticPair N (lift τ₀)) := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = T.card * eNNRealLeBall (arithmeticPair N (lift τ₀)) := nsmul_eq_mul _ _
    _ ≤ finrank L⟮t⟯ N.1 * eNNRealLeBall (arithmeticPair N (lift τ₀)) := mul_le_mul_of_nonneg_right isPreconnectedInProof_12 h0

end Arithmetic.FunctionFieldCurves.Pair
