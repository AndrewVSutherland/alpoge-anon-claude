import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

open Equiv

namespace Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.AppendCancelRightEqNilOrConcatTheory
open Arithmetic.MilnorWood.TranspositionSystems Arithmetic.MilnorWood.Order

private theorem genEqOrder_2 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.DualNumberInProof d) := by
  show (QuotientGroup.mk (FreeGroup.of i * FreeGroup.of i) : Order.DualNumberInProof d) = 1
  rw [QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure ⟨i, rfl⟩

private theorem mulIdentity_80 {d : ℕ} (l l' : List (Fin d)) : matrixNeNatAbs (l ++ l') = matrixNeNatAbs l * matrixNeNatAbs l' := by
  simp [matrixNeNatAbs]

private theorem reverseIdentity_2 {d : ℕ} (l : List (Fin d)) : matrixNeNatAbs l.reverse = (matrixNeNatAbs l)⁻¹ := by
  induction l with
  | nil => simp [matrixNeNatAbs]
  | cons a l ih =>
    rw [List.reverse_cons, mulIdentity_80, ih]
    have h : matrixNeNatAbs [a] = gen a := by simp [matrixNeNatAbs]
    have h' : matrixNeNatAbs (a :: l) = gen a * matrixNeNatAbs l := by simp [matrixNeNatAbs]
    rw [h, h', mul_inv_rev, inv_eq_of_mul_eq_one_right (genEqOrder_2 a)]

private theorem reverseIdentity_4 {d : ℕ} :
    ∀ (n : ℕ) (l : List (Fin d)), l.length = n → l ≠ [] → KillingFormToSubmoduleCondition l → l.reverse = l →
      ∃ u a, l = u ++ a :: u.reverse := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hn hNeInProof hr hp
    obtain ⟨b, sumMemSubmodule_2, rfl⟩ := List.exists_cons_of_ne_nil hNeInProof
    rcases List.eq_nil_or_concat sumMemSubmodule_2 with rfl | ⟨k, c, rfl⟩
    · exact ⟨[], b, rfl⟩
    simp only [List.concat_eq_append] at *
    have h1 : (b :: (k ++ [c])).reverse = c :: (k.reverse ++ [b]) := by simp
    rw [h1, List.cons.injEq] at hp
    obtain ⟨rfl, hp⟩ := hp
    have hk : k.reverse = k := List.append_cancel_right hp
    rcases k with _ | ⟨e, k⟩
    · exact absurd hr (by simp [KillingFormToSubmoduleCondition])
    · have hrk : KillingFormToSubmoduleCondition (e :: k) := by
        unfold KillingFormToSubmoduleCondition at hr ⊢
        exact hr.infix ⟨[c], [c], by simp⟩
      obtain ⟨u, a, hu⟩ := ih (e :: k).length (by simp at hn ⊢; omega) (e :: k) rfl (by simp) hrk hk
      refine ⟨c :: u, a, ?_⟩
      rw [hu]
      simp

theorem mulNeOne (hN : MvPolynomialHouseExpHouseData) (hW : ForAllDataGenCondition) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (hε : ∀ i, ¬(ε i).IsDiag) (v : V) (g : Order.DualNumberInProof (d + 2))
    (hdel : endInProof_2 ε v g = g) (hVIdentity : subalgebraMatrixInl ε v g = v) (hg : g ≠ 1) : g * g ≠ 1 := by
  intro hgg
  have hL := fun z => hW d V ε z
  have hmul : ∀ z (g h : Order.DualNumberInProof (d + 2)),
      subalgebraMatrixInl ε z (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε z g) h ∧ endInProof_2 ε z (g * h) = endInProof_2 ε z g * endInProof_2 ε (subalgebraMatrixInl ε z g) h :=
    fun z g h => ((hL z).2.2.2.2 g).1 h
  obtain ⟨l, ⟨hr, hw⟩, huniq⟩ := hN (d + 2) g
  have hAevalIdentity_8 : l.reverse = l := by
    apply huniq
    refine ⟨?_, ?_⟩
    · unfold KillingFormToSubmoduleCondition at hr ⊢
      rw [List.isChain_reverse]
      exact hr.imp fun a b h => Ne.symm h
    · rw [reverseIdentity_2, hw]
      exact inv_eq_of_mul_eq_one_right hgg
  have hNeInProof : l ≠ [] := by
    rintro rfl
    exact hg (by rw [← hw]; simp [matrixNeNatAbs])
  obtain ⟨u, a, hu⟩ := reverseIdentity_4 l.length l rfl hNeInProof hr hAevalIdentity_8
  have hg' : g = matrixNeNatAbs u * gen a * (matrixNeNatAbs u)⁻¹ := by
    rw [← hw, hu, mulIdentity_80, ← reverseIdentity_2]
    simp [matrixNeNatAbs, mul_assoc]
  set h := matrixNeNatAbs u
  set w := subalgebraMatrixInl ε v h
  have hinj : ∀ z z', subalgebraMatrixInl ε z h⁻¹ = subalgebraMatrixInl ε z' h⁻¹ → z = z' := by
    intro z z' hz
    have e1 : subalgebraMatrixInl ε (subalgebraMatrixInl ε z h⁻¹) h = z := by
      rw [← (hmul z _ _).1, inv_mul_cancel, (hL z).2.1]
    have e2 : subalgebraMatrixInl ε (subalgebraMatrixInl ε z' h⁻¹) h = z' := by
      rw [← (hmul z' _ _).1, inv_mul_cancel, (hL z').2.1]
    rw [← e1, ← e2, hz]
  have hgen := ((hL w).2.2.2.1 a)
  have hd1Impl : subalgebraMatrixInl ε v g = subalgebraMatrixInl ε (matrixGeneralLinearGroup (ε a) w) h⁻¹ := by
    rw [hg', (hmul _ _ _).1, (hmul _ _ _).1, hgen.1]
  have hd2Impl : subalgebraMatrixInl ε w h⁻¹ = v := by
    rw [← (hmul v _ _).1, mul_inv_cancel, (hL v).2.1]
  have hfix : matrixGeneralLinearGroup (ε a) w = w := hinj _ _ (by rw [← hd1Impl, hVIdentity, hd2Impl])
  by_cases hwa : w ∈ ε a
  · apply hε a
    obtain ⟨⟨p, q⟩, hpq⟩ := Quot.exists_rep (ε a)
    have hpq' : ε a = s(p, q) := hpq.symm
    rw [hpq'] at hwa hfix ⊢
    simp only [matrixGeneralLinearGroup, Sym2.lift_mk] at hfix
    rcases Sym2.mem_iff.1 hwa with rfl | rfl
    · rw [swap_apply_left] at hfix; simp [hfix]
    · rw [swap_apply_right] at hfix; simp [hfix]
  · apply hg
    have hDistBound_9 : endInProof_2 ε w (gen a) = 1 := by rw [hgen.2]; simp [hwa]
    rw [← hdel, hg', (hmul _ _ _).2, (hmul _ _ _).2, (hmul _ _ _).1, hgen.1, hfix, hDistBound_9, mul_one, ← (hmul v _ _).2, mul_inv_cancel, (hL v).2.2.1]

end Arithmetic.MilnorWood.TranspositionSystems.MetricBallTheory.IsDiagCardCondition.AppendCancelRightEqNilOrConcatTheory
