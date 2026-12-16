import P.ThetaNullHeights.SymmetricForms.CardValPowerset
import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5

open MvPolynomial Matrix Arithmetic.AbelianHeights Arithmetic.AbelianHeights.ThetaNullHeight ExplicitAbelianVarieties QExpansionSystems ThetaCharacteristics.K Arithmetic.V.EffectiveForm
open scoped Nat

variable {g M s D : ℕ}

section CoeffCondition
variable {G : ℕ → ℕ} {b : ℕ}

private theorem add_le' (h : ValuationCondition G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  h.add_memInProof (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem mul_le' (h : ValuationCondition G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  h.mulLeMax (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

private theorem powLeMax_56 (h : ValuationCondition G) {i j x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  h.derivIdealSheafIterate_pow_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem powBoundInProof_1830 (h : ValuationCondition G) (hg : g ≤ b) (hM : M ≤ b) :
    (M ^ g * M ^ g) ^ g ≤ G^[99] b ∧ cardInProof_29 g ≤ G^[99] b ∧
      g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have hM0Impl : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.powBoundInProof_7 b)
  have hσ := (cardLeMul_10 g).trans (mul_le' h hg0 hg0)
  have hMg := powLeMax_56 h hM0Impl hg0
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorialLeExp (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := powLeMax_56 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have ha := powLeMax_56 h (mul_le' h hMg hMg) hg0
  have hb : cardInProof_29 g ≤ _ := add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num))
    (mul_le' h (hc 2 (by norm_num)) hg0)) hσ)) (h.factorialLeExp hg0)
  have hd := mul_le' h (h.factorialLeExp hg0) (powLeMax_56 h (mul_le' h hM0Impl h12) hg0)
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

theorem powLeCard_18 (h : ValuationCondition G) (hg : g ≤ b) (hM : M ≤ b) (hs : s ≤ b) (hD : D ≤ b) :
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D ≤ G^[99] b ∧
      s * (cardInProof_41 g D + Fintype.card (Sym2 (Fin g))) ≤ G^[99] b ∧
      ((g + 1) ^ D * ((g ! * (M * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
        (2 ^ D * ((M * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2))) ^ s ≤ G^[99] b := by
  have hg0 : g ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hg
  have hM0Impl : M ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hM
  have hs0 : s ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hs
  have hD0 : D ≤ G^[0] b := by rw [Function.iterate_zero_apply]; exact hD
  have hc : ∀ c ≤ 1000, c ≤ G^[2] b := fun c hc => hc.trans (h.powBoundInProof_7 b)
  have hσ := (cardLeMul_10 g).trans (mul_le' h hg0 hg0)
  have hMg := powLeMax_56 h hM0Impl hg0
  have hMulEqOne_2 := mul_le' h hMg hMg
  have hK := mul_le' h (hc 4 (by norm_num)) (h.factorialLeExp (add_le' h hg0 (hc 1 (by norm_num))))
  have h12 := powLeMax_56 h (hc 12 (by norm_num)) (mul_le' h hK hg0)
  have hIdealEqTop_4 : cardInProof_29 g ≤ G^[7] b := by
    exact add_le' h (mul_le' h hg0 (add_le' h (add_le' h (hc 1 (by norm_num)) (mul_le' h (hc 2 (by norm_num)) hg0))
      hσ)) (h.factorialLeExp hg0)
  have hg1 := add_le' h hg0 (hc 1 (by norm_num))
  have hNBound_5 := mul_le' h (h.factorialLeExp hg0) (powLeMax_56 h (mul_le' h hM0Impl h12) hg0)
  have ha := mul_le' h (powLeMax_56 h (mul_le' h hMulEqOne_2 hMulEqOne_2) hs0) (powLeMax_56 h (mul_le' h (mul_le' h hs0
    (powLeMax_56 h hMulEqOne_2 hg0)) hg0) hD0)
  have hf : cardInProof_41 g D ≤ _ := add_le' h (add_le' h (add_le' h (mul_le' h hD0 (add_le' h hIdealEqTop_4 hσ))
      (add_le' h (add_le' h (mul_le' h (hc 2 (by norm_num)) (add_le' h hD0 (mul_le' h (hc 2 (by norm_num)) hg0))) hσ)
        (h.powLeExp hD0))) hσ) (powLeMax_56 h hg1 hD0)
  have hb := mul_le' h hs0 (add_le' h hf hσ)
  have hd := powLeMax_56 h (mul_le' h (powLeMax_56 h hg1 hD0) (mul_le' h (powLeMax_56 h hNBound_5 hD0)
      (mul_le' h (h.powLeExp hD0) (powLeMax_56 h (mul_le' h (powLeMax_56 h (add_le' h (mul_le' h hM0Impl hD0)
        (hc 1 (by norm_num))) hD0) h12) (hc 2 (by norm_num)))))) hs0
  exact ⟨h.up ha (by norm_num), h.up hb (by norm_num), h.up hd (by norm_num)⟩

end CoeffCondition

theorem powBoundInProof_1660 : Fintype.card (Fin g → EvenCarrier g M) ≤ (M ^ g * M ^ g) ^ g := by
  rw [Fintype.card_fun, Fintype.card_fin]
  exact Nat.pow_le_pow_left ((Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])) g

theorem powBoundInProof_1003 : Fintype.card ((Fin s → CharZeroDerivationRankGermData g M × CharZeroDerivationRankGermData g M) ×
    (Fin D → Fin s × (Fin g → EvenCarrier g M) × Fin g)) ≤
    ((M ^ g * M ^ g) * (M ^ g * M ^ g)) ^ s * (s * (M ^ g * M ^ g) ^ g * g) ^ D := by
  have hE : Nat.card (EvenCarrier g M) ≤ M ^ g * M ^ g := by
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_subtype_le _).trans_eq (by simp [Fintype.card_prod, Fintype.card_fun])
  rw [← Nat.card_eq_fintype_card]
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [show s * (M ^ g * M ^ g) ^ g * g = s * ((M ^ g * M ^ g) ^ g * g) by ring]
  gcongr

theorem powEqDet_3 (τ : Matrix (Fin g) (Fin g) ℂ) (E : Fin g → EvenCarrier g M) :
    (M : ℂ) ^ g * matrixDetSubtype M τ E = (of fun i k => (M : ℂ) * prodCexp_4 τ (E i) k).det := by
  have e : (of fun i k => (M : ℂ) * prodCexp_4 τ (E i) k) = (M : ℂ) • of fun i k => prodCexp_4 τ (E i) k := by
    ext i k
    rfl
  rw [e, det_smul, Fintype.card_fin]
  rfl

theorem powBoundLeAddRight {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    PosCardLeCardVectorData M (matrixDetSubtype (g := g) M) (M ^ g) (G' (g + M)) := by
  obtain ⟨h1, h2, h3⟩ := powBoundInProof_1830 hG.1 (b := g + M) (Nat.le_add_right g M) (Nat.le_add_left M g)
  refine ⟨pow_pos hM g, ?_, fun E => ?_, fun Ω _ mvPowerSeriesPderiv E => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (powBoundInProof_1660.trans (h1.trans (hG.2 _)))
  · have h := DegreeMvPowerSeriesCondition.det (H := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}) (A := 1 + 2 * g)
      (F := fun ξ => of fun i k => (M : ℂ) * prodCexp_4 (matrixInProof_94 M ξ) (E i) k) fun i k => matrixGt_62 (E i) k
    rw [Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ _ => ?_
    rw [Nat.cast_pow, powEqDet_3]
  · rw [Nat.cast_pow, powEqDet_3]
    refine (matrixLeFactorial _ fun i k => normLePow_20 (K := 4 * (g + 1)!) (by positivity) mvPowerSeriesPderiv _ _).trans ?_
    exact_mod_cast h3.trans (hG.2 _)

theorem powPosCardCongrGt (hH : MatrixSiegelCondition_96) {G G' : ℕ → ℕ} (hG : Lift G G') (hM : 0 < M) :
    PosCardLeCardVectorData M (fun τ => evalCexpMvPolynomial (g := g) (M := M) (s := s) (D := D) τ) (M ^ (g * D))
      (G' (g + M + s + D)) := by
  obtain ⟨h1, h2, h3⟩ := powLeCard_18 hG.1 (g := g) (M := M) (s := s) (D := D) (b := g + M + s + D) (by omega) (by omega) (by omega) (by omega)
  refine ⟨pow_pos hM _, ?_, fun q => ?_, fun Ω hIsOpenEqBy mvPowerSeriesPderiv q => ?_⟩
  · exact (Fintype.card_congr' rfl).trans_le (powBoundInProof_1003.trans (h1.trans (hG.2 _)))
  · have h := DegreeMvPowerSeriesCondition.inlMemInr (H := {ξ | subringMvPolynomial (matrixInProof_94 M ξ)}) (s := Finset.univ) fun j _ => matrixGtAdjugateUniv q j
    rw [Finset.card_univ, Fintype.card_fin] at h
    refine (h.mono (h2.trans (hG.2 _))).congr fun ξ hξ => ?_
    rw [Nat.cast_pow, powEqAdjugateUniv hH hξ]
  · rw [Nat.cast_pow, powEqAdjugateUniv hH hIsOpenEqBy, norm_prod]
    calc ∏ j, ‖adjugateUniv q j Ω‖ ≤ ∏ _j : Fin s, ((g : ℝ) + 1) ^ D * ((g ! * ((M : ℝ) * 12 ^ (4 * (g + 1)! * g)) ^ g) ^ D *
          (2 ^ D * (((M : ℝ) * D + 1) ^ D * 12 ^ (4 * (g + 1)! * g)) ^ 2)) := by
          gcongr with j
          exact adjugateUnivLePow hM (by positivity) (by exact_mod_cast mvPowerSeriesPderiv) q j
      _ ≤ _ := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact_mod_cast h3.trans (hG.2 _)

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5

namespace Arithmetic.AbelianHeights.ThetaNullHeight

open Arithmetic.AbelianHeights.ThetaNullHeight.LiftLiftConditionCondition_5

theorem arithmeticAbelianHeights_187 : LiftLiftConditionCondition_5 := fun hH _ _ hG _ _ hM =>
  ⟨powBoundLeAddRight hG hM, fun _ _ => powPosCardCongrGt hH hG hM⟩

end Arithmetic.AbelianHeights.ThetaNullHeight
