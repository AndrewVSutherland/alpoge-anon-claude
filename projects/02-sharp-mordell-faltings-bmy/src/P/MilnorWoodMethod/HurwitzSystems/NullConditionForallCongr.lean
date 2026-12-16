import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma mulIdentity_1467 [Fintype V] (hw : ForAllDataGenCondition) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.DualNumberInProof (d + 2)) : endInProof_2 ε v h = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma iffKeyMulIdentity_2 [Fintype V] (hw : ForAllDataGenCondition) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.DualNumberInProof (d + 2))} (hφ : NullCondition φ ε ε') (v : V) (g h : Order.DualNumberInProof (d + 2)) :
    endInProof_2 ε' v (φ g) = endInProof_2 ε' v (φ h) ↔ endInProof_2 ε v g = endInProof_2 ε v h := by
  have key := (hφ.2 (subalgebraMatrixInl ε v g) (g⁻¹ * h)).2.1
  rw [mulIdentity_1467 hw ε' v (φ g) (φ h), mulIdentity_1467 hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma nullCondition_9 (ε : Fin d → Sym2 V) : NullCondition 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma nullCondition_11 {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.DualNumberInProof d)}
    (hφ : NullCondition φ ε ε') : NullCondition φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma nullCondition_2 {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.DualNumberInProof d)}
    (hφ : NullCondition φ ε ε') (hψ : NullCondition ψ ε' ε'') : NullCondition (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change subalgebraMatrixInl ε'' v (ψ (φ g)) = _ ∧ (endInProof_2 ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.cardIdentity_7 Order.epsilonInProof (endInProof_2 ε'' v (ψ (φ g))) (endInProof_2 ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma eIdentity_20 {e e' : Sym2 V} (he : ¬e.IsDiag) (h : matrixGeneralLinearGroup e' = matrixGeneralLinearGroup e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem nullConditionForallCongr : ArithmeticCondition_151 := by
  intro hw d V _ _ ε
  refine ⟨nullCondition_9 ε, fun φ ε' hφ => ⟨nullCondition_11 hφ, fun ψ ε'' hψ => nullCondition_2 hφ hψ,
    fun v g => ⟨fun h => iffKeyMulIdentity_2 hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.cardLeAdd .univ ^ n) = Order.cardLeAdd .univ ^ n := by rw [map_zpow, hφ.1]
    have e := iffKeyMulIdentity_2 hw hφ v g (Order.cardLeAdd .univ ^ n)
    rwa [hc] at e
  · funext i
    exact eIdentity_20 (hd i) (hf i)

end Arithmetic.MilnorWood.TranspositionSystems
