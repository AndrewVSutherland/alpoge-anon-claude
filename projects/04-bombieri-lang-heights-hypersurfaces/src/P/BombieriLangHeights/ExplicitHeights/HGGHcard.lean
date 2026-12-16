module
public import P.BombieriLangHeights.ExplicitHeights.Regular
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.BombieriLangHeights.ExplicitHeights.PiFinsetIcc

@[expose] public section

noncomputable section
namespace Arithmetic.ExplicitHeights

open NumberField Height Module Arithmetic.V.EffectiveForm

namespace ModelConditionCondition_2

theorem logHeightBound_35 {F : Type*} [Field F] [NumberField F] {n : ℕ}
    (y : Fin (n + 1) → F) (hy : y 0 = 1) (i : Fin (n + 1)) : logHeight₁ (y i) ≤ logHeight y := by
  rw [logHeight₁_eq_logHeight]
  have h : (![y i, 1] : Fin 2 → F) = y ∘ ![i, 0] := by
    ext j
    fin_cases j <;> simp [hy]
  rw [h]
  exact logHeight_comp_le _ _

theorem powBoundInProof_1076 {G : ℕ → ℕ} (hG : ValuationCondition G) {g d b M : ℕ} (hd : d ≤ g) (hb : b ≤ g)
    (hM : M ≤ g) :
    (3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d) ^ (M + 1) ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, hclImpl, h9Impl, -⟩ := iterateSuccPos G hG
  have up : ∀ {x i j}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g := fun h hij =>
    h.trans (hmono _ _ g g hij le_rfl)
  have base : ∀ {x}, x ≤ g → x ≤ G^[3] g := fun h => up (i := 0) h (by norm_num)
  have const : ∀ {x}, x ≤ 10 ^ 9 → x ≤ G^[3] g := fun h => h.trans (h9Impl g)
  have h3bImpl : 3 ^ b ≤ G^[4] g := (hclImpl 3 g 3 b (const (by norm_num)) (base hb)).2.2.1
  have h2InProof_3 : 2 ^ d ≤ G^[4] g := (hclImpl 3 g d d (base hd) (base hd)).2.2.2.1
  have hbdImpl : b * d ≤ G^[4] g := (hclImpl 3 g b d (base hb) (base hd)).2.1
  have hPowIdentity_541 : 9 ^ (b * d) ≤ G^[5] g :=
    (hclImpl 4 g 9 (b * d) (up (const (by norm_num)) (by norm_num)) hbdImpl).2.2.1
  have hprodImpl : 2 ^ d * 9 ^ (b * d) ≤ G^[6] g := (hclImpl 5 g _ _ (up h2InProof_3 (by norm_num)) hPowIdentity_541).2.1
  have htwo : 2 * (2 ^ d * 9 ^ (b * d)) ≤ G^[7] g :=
    (hclImpl 6 g 2 _ (up (const (by norm_num)) (by norm_num)) hprodImpl).2.1
  have honeImpl : 2 * (2 ^ d * 9 ^ (b * d)) + 1 ≤ G^[8] g :=
    (hclImpl 7 g _ 1 htwo (up (const (by norm_num)) (by norm_num))).1
  have hd1Impl : d + 1 ≤ G^[8] g := up (hclImpl 3 g d 1 (base hd) (const (by norm_num))).1 (by norm_num)
  have hpowImpl : (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[9] g := (hclImpl 8 g _ _ honeImpl hd1Impl).2.2.1
  have hmul : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) ≤ G^[10] g :=
    (hclImpl 9 g _ _ (up h3bImpl (by norm_num)) hpowImpl).2.1
  have hN : 3 ^ b * (2 * (2 ^ d * 9 ^ (b * d)) + 1) ^ (d + 1) * d ≤ G^[11] g :=
    (hclImpl 10 g _ _ hmul (up (base hd) (by norm_num))).2.1
  have hM1 : M + 1 ≤ G^[11] g := up (hclImpl 3 g M 1 (base hM) (const (by norm_num))).1 (by norm_num)
  exact up (hclImpl 11 g _ _ hN hM1).2.2.1 (by norm_num)

end ModelConditionCondition_2

open ModelConditionCondition_2 in
theorem hGGHcard_4 : ModelConditionCondition_2 := by
  intro G G' hGG' g M F _ _ hMdImpl
  classical
  obtain ⟨T, hT, hcard⟩ := logHeightLeFinrank_40 F g
  have hsub : {y : Fin (M + 1) → F | y 0 = 1 ∧ logHeight y ≤ g} ⊆
      ↑(Fintype.piFinset fun _ : Fin (M + 1) => T) :=
    fun y hy => Finset.mem_coe.2 <| Fintype.mem_piFinset.2 fun i =>
      hT ((logHeightBound_35 y hy.1 i).trans hy.2)
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  have hle := (Nat.pow_le_pow_left hcard (M + 1)).trans
    ((powBoundInProof_1076 hGG'.1 (by omega) le_rfl (by omega)).trans (hGG'.2 g))
  exact_mod_cast hle

end Arithmetic.ExplicitHeights
