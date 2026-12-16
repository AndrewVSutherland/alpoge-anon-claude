import P.EffectiveAbelianVarieties.UniformTorsionBounds.HImageDisjoint

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.MatrixSymCondition
open Matrix
open Fintype (card)
open SiegelModularVarieties (submoduleInProof_3)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem inlIdentity_9 {c : ℝ} {Q : Matrix ι ι ℝ} {Q' : Matrix κ κ ℝ} {w : ι → ℝ} {w' : κ → ℝ}
    (h : submoduleInProof_3 c Q w) (h' : submoduleInProof_3 c Q' w') : submoduleInProof_3 c (fromBlocks Q 0 0 Q') (Sum.elim w w') := by
  obtain ⟨s, p, e, q⟩ := h
  obtain ⟨s', p', e', q'⟩ := h'
  refine ⟨s.fromBlocks (by simp) s', ?_, ?_, ?_⟩
  · rintro (i | i)
    · exact p i
    · exact p' i
  · rintro (i | i) (j | j)
    · simpa using e i j
    · simpa using (p i).le
    · simpa using (p' i).le
    · simpa using e' i j
  · intro m
    have hm := q (m ∘ Sum.inl)
    have hm' := q' (m ∘ Sum.inr)
    have key : m ⬝ᵥ fromBlocks Q 0 0 Q' *ᵥ m =
        (m ∘ Sum.inl) ⬝ᵥ Q *ᵥ (m ∘ Sum.inl) + (m ∘ Sum.inr) ⬝ᵥ Q' *ᵥ (m ∘ Sum.inr) := by
      simp only [dotProduct, fromBlocks_mulVec, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec,
        add_zero, zero_add, Function.comp_apply]
    rw [key, Fintype.sum_sum_type, mul_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    exact add_le_add hm hm'

theorem toBlocksIdentity_17 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (M : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (h : M * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * M) :
    M.toBlocks₂₁ * A = D' * M.toBlocks₂₁ := by
  have := congrArg toBlocks₂₁ h
  rw [← fromBlocks_toBlocks M] at this
  simpa [fromBlocks_multiply] using this

theorem fromBlocksIdentity_33 {R : Type} [Ring R] {A A' : Matrix ι ι R} {D D' : Matrix κ κ R}
    (C : Matrix κ ι R) (h : C * A = D' * C) :
    fromBlocks 0 0 C 0 * fromBlocks A 0 0 D = fromBlocks A' 0 0 D' * fromBlocks 0 0 C 0 := by
  simp [fromBlocks_multiply, h]

variable {Γ : Type} [Group Γ] {L : EvenAevalIdentityValuationData Γ ι} {L' : EvenAevalIdentityValuationData Γ κ} {Δ : Subgroup Γ}

theorem toBlocksIdentity_19 {R : Type} [Ring R] (b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) : adjoinEqA R b.toBlocks₂₁ = (adjoinEqA R b).toBlocks₂₁ := by
  ext; rfl

theorem fromBlocksIdentity_34 {R : Type} [Ring R] (a : Matrix κ ι ℤ) :
    adjoinEqA R (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = fromBlocks 0 0 (adjoinEqA R a) 0 := by
  simp [adjoinEqA, fromBlocks_map]

theorem toBlocksMembership {b : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ} (hb : b ∈ Hom (L.mprInProof L') (L.mprInProof L') Δ) :
    b.toBlocks₂₁ ∈ Hom L L' Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [toBlocksIdentity_19]; exact toBlocksIdentity_17 (adjoinEqA ℝ b) hb.1
  · rw [toBlocksIdentity_19]; exact toBlocksIdentity_17 (adjoinEqA subringZMod b) (hb.2 s hs)

theorem fromBlocksMembership_2 {a : Matrix κ ι ℤ} (ha : a ∈ Hom L L' Δ) :
    (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) ∈ Hom (L.mprInProof L') (L.mprInProof L') Δ := by
  refine ⟨?_, fun s hs => ?_⟩
  · rw [fromBlocksIdentity_34]; exact fromBlocksIdentity_33 (adjoinEqA ℝ a) ha.1
  · rw [fromBlocksIdentity_34]; exact fromBlocksIdentity_33 (adjoinEqA subringZMod a) (ha.2 s hs)

def low : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ →+ Matrix κ ι ℤ where
  toFun M := M.toBlocks₂₁
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

theorem fromBlocksIdentity_3 (E : Matrix ι ι ℤ) (E' : Matrix κ κ ℤ) :
    (L.mprInProof L').jᵀ * adjoinEqA ℝ (fromBlocks E 0 0 E') = fromBlocks (L.jᵀ * adjoinEqA ℝ E) 0 0 (L'.jᵀ * adjoinEqA ℝ E') := by
  simp [EvenAevalIdentityValuationData.mprInProof, adjoinEqA, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_map]

end TorsionPoints.P.MatrixSymCondition

open TorsionPoints Matrix in
theorem TorsionPoints.P.cardDistinct (torsionPoints_33 : TorsionPoints.IsSaturatedAddSubmonoidCondition) (torsionPoints_6 : TorsionPoints.OneTraceCondition) (torsionPoints_7 : TorsionPoints.MatrixAddSubgroupCondition_2) : TorsionPoints.PlaceGenusCondition := by
  unfold PlaceGenusCondition KeepKeepData
  intro Γ ι κ _ _ _ _ _ L L' R N c χ E E' w w' Δ hR hcard hc hc' hE hEImpl hw hw' hP
  have submoduleSpanInProof_53 := (torsionPoints_33 Γ ι κ L L').2.2.2.2 χ E E' hE hEImpl
  have hA := (torsionPoints_6 Γ (ι ⊕ κ) (L.mprInProof L') χ _ Δ submoduleSpanInProof_53).1
  have hS := torsionPoints_7 (ι ⊕ κ) R N c ((L.mprInProof L').jᵀ * adjoinEqA ℝ (fromBlocks E 0 0 E')) (Sum.elim w w')
    (Hom (L.mprInProof L') (L.mprInProof L') Δ) hR (by rw [Fintype.card_sum]; exact hcard) hc hc'
    (by rw [TorsionPoints.P.MatrixSymCondition.fromBlocksIdentity_3]; exact TorsionPoints.P.MatrixSymCondition.inlIdentity_9 hw hw') hA hP
  intro a ha
  have h2 := AddSubgroup.mem_map_of_mem TorsionPoints.P.MatrixSymCondition.low (hS (TorsionPoints.P.MatrixSymCondition.fromBlocksMembership_2 ha))
  rw [AddMonoidHom.map_closure] at h2
  have h3 : TorsionPoints.P.MatrixSymCondition.low (fromBlocks 0 0 a 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℤ) = a := toBlocks_fromBlocks₂₁ _ _ _ _
  rw [h3] at h2
  refine AddSubgroup.closure_mono ?_ h2
  rintro _ ⟨b, ⟨hb, hb'⟩, rfl⟩
  exact ⟨TorsionPoints.P.MatrixSymCondition.toBlocksMembership hb, fun i j => hb' (Sum.inr i) (Sum.inl j)⟩
