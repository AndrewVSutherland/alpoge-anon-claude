module

public import P.Framework.DyadicCycleBound.EqualityGadgets.LoadState

@[expose] public section

namespace ArithmeticProofFramework.DyadicCycleBound.LevelReduction
open Finset hPowIdentity_7 Classical
open MulUnusedSectionVarsTheory (zMod)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D : Type} [Fintype D] {hyp : ZeroRelativeInequalityAtSubmodule_2 → AddMonoidAlgebraData → ℕ → Prop}

structure ResetLoadData (c q C : ℕ) : Prop where
  reset : 2 * c + 412 ≤ q
  eq : C = 2 * 2 ^ q + c * (c + 8)

namespace ResetLoadData
variable {c q C : ℕ} (h : ResetLoadData c q C)
include h

lemma derivIdealSheafIterate_pow_le : 2 * 2 ^ q ≤ C := by
  rw [h.eq]; exact Nat.le_add_right _ _
lemma sqrtLePow_5 : c * (c + 8) ≤ C := by
  rw [h.eq]; exact Nat.le_add_left _ _
lemma qLeC : q ≤ C := by
  have := h.derivIdealSheafIterate_pow_le; have : q < 2 ^ q := Nat.lt_two_pow_self; omega
lemma add_memInProof : c + 8 ≤ C := by
  have := h.qLeC; have := h.reset; omega
lemma powPos_8 (I : ℕ) : 0 < C ^ I :=
  Nat.pow_pos (by have := h.add_memInProof; omega)

lemma cardInlLeCard (K : ℕ) : c * (K + 1) + 2 ≤ C * (K + 2) := by
  have := h.add_memInProof; nlinarith

lemma finsuppLeCard (B : ℕ) : c * ((c + 8) * B) ≤ C * B := by
  rw [← mul_assoc]; exact Nat.mul_le_mul_right B h.sqrtLePow_5

lemma powBoundInProof_196 {z : ℕ} [Fact (2 ≤ z)] (Γ : RealDepData (Fin z) z) :
    (Γ.up q).S + z ^ C ≤ C * (Γ.S + z ^ C) := by
  show 2 ^ q * (Γ.S + z ^ q) + z ^ C ≤ _
  have h1 := Nat.mul_le_mul_left (2 ^ q) (Nat.add_le_add_left (powBoundInProof_46 (z := z) h.qLeC) Γ.S)
  have h2 : z ^ C ≤ 2 ^ q * (Γ.S + z ^ C) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have h3 := Nat.mul_le_mul_right (Γ.S + z ^ C) h.derivIdealSheafIterate_pow_le
  rw [mul_assoc] at h3; omega

lemma rangePolynomialIdentityLe {z : ℕ} [Fact (2 ≤ z)] (Γ : RealDepData (Fin z) z) : Γ.logHeightLeFinrank_2 c ≤ C * (Γ.S + z ^ C) :=
  (hPowIdentity_7.rangePolynomialIdentityLe (Γ := Γ) (by have := h.reset; omega : c ≤ q)).trans
    ((Nat.le_add_right _ _).trans (h.powBoundInProof_196 Γ))

end ResetLoadData

structure LoadNodesIndexLoadData_2 (𝒜 : SubmoduleFinAttributeCandData) (C e I nR K oneLeMulOfOneLeOfOneLe s B : ℕ) (x : ℝ) : Prop where
  hAddBound_13 : 𝒜.k + e * I ≤ 𝒜.km
  load : C ^ I * (K + 2) ≤ 𝒜.z
  mapsToMemRep : C ^ I * oneLeMulOfOneLeOfOneLe < 2 ^ s
  nodes : x ≤ B
  index : nR + C * I * B * 𝒜.z ≤ 𝒜.nb
  size : C ^ (I + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) ≤ 𝒜.nb
  inlInProof_11 : (C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) ≤ x

namespace LoadNodesIndexLoadData_2
variable {𝒜 : SubmoduleFinAttributeCandData} {c q C e I nR K oneLeMulOfOneLeOfOneLe s B : ℕ} {x : ℝ} (hc : ResetLoadData c q C)
  (sd : LoadNodesIndexLoadData_2 𝒜 C e (I + 1) nR K oneLeMulOfOneLeOfOneLe s B x)
include hc sd

omit sd in
lemma finiteDimensionalEqFinrank_2 (z : ℕ) :
    nR + c * ((c + 8) * B) * z + C * I * B * z ≤ nR + C * (I + 1) * B * z := by
  have := Nat.mul_le_mul_right z (hc.finsuppLeCard B)
  have e : C * (I + 1) * B * z = C * I * B * z + C * B * z := by ring
  omega

omit sd in
lemma powBoundInProof_531 : C ^ I * (c * oneLeMulOfOneLeOfOneLe) ≤ C ^ (I + 1) * oneLeMulOfOneLeOfOneLe := by
  rw [pow_succ, mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by have := hc.add_memInProof; omega))

lemma powBoundInProof_918 : C ^ I * (c * (K + 1) + 2) ≤ 𝒜.z :=
  calc _ ≤ C ^ I * (C * (K + 2)) := Nat.mul_le_mul_left _ (hc.cardInlLeCard K)
    _ = C ^ (I + 1) * (K + 2) := by ring
    _ ≤ _ := sd.load

lemma move (s' : ℕ) : LoadNodesIndexLoadData 𝒜 c nR K oneLeMulOfOneLeOfOneLe (s + s') ((c + 8) * B) x where
  load := lt_of_lt_of_le (by omega)
    ((Nat.le_mul_of_pos_left _ (hc.powPos_8 I)).trans (powBoundInProof_918 hc sd))
  mapsToMemRep := ((Nat.le_mul_of_pos_left _ (hc.powPos_8 I)).trans (powBoundInProof_531 hc)).trans_lt
    (sd.mapsToMemRep.trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))
  nodes := sd.nodes.trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (by omega)))
  index := (Nat.le_add_right _ _).trans ((finiteDimensionalEqFinrank_2 hc _).trans sd.index)
  size := calc _ ≤ C * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul (hc.finsuppLeCard B) (hc.rangePolynomialIdentityLe _)
      _ = C ^ 2 * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by
        have := hc.add_memInProof; gcongr <;> omega
      _ ≤ _ := sd.size
  inlInProof_11 := le_trans (by exact_mod_cast Nat.mul_le_mul_right _ ((Nat.le_add_right c 8).trans
    (hc.add_memInProof.trans (Nat.le_mul_of_pos_right _ (by positivity))))) sd.inlInProof_11

lemma polynomialIdentity_2 : LoadNodesIndexLoadData_2 ((𝒜.next e).up q) C e I (nR + c * ((c + 8) * B) * 𝒜.z) (c * (K + 1))
    (c * oneLeMulOfOneLeOfOneLe) s B (x / 2) where
  hAddBound_13 := by have := sd.hAddBound_13; rw [mul_add_one] at this; show 𝒜.k + e + e * I ≤ 𝒜.km; omega
  load := (powBoundInProof_918 hc sd).trans le_rfl
  mapsToMemRep := (powBoundInProof_531 hc).trans_lt sd.mapsToMemRep
  nodes := by have := (Nat.cast_nonneg _).trans sd.inlInProof_11; linarith [sd.nodes]
  index := (finiteDimensionalEqFinrank_2 hc _).trans sd.index
  size := calc _ ≤ C ^ (I + 1) * B * (C * (𝒜.Γ.S + 𝒜.z ^ C)) :=
        Nat.mul_le_mul_left _ (hc.powBoundInProof_196 _)
      _ = C ^ (I + 1 + 1) * B * (𝒜.Γ.S + 𝒜.z ^ C) := by ring
      _ ≤ _ := sd.size
  inlInProof_11 := by
    have := sd.inlInProof_11; show ((C * 2 ^ I * (𝒜.z * 𝒜.σ₁) : ℕ) : ℝ) ≤ x / 2
    rw [pow_succ] at this; push_cast at this ⊢; linarith

end LoadNodesIndexLoadData_2

private lemma powBoundInProof_535 {c : ℕ} {l x : ℝ} (hl : l ≤ 1 / 8) :
    l * ((c + 8) * x) ^ 2 + c * x ^ 2 ≤ ((c + 8) * (x / 2)) ^ 2 := by
  nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ((c + 8) * x)), sq_nonneg ((c : ℝ) * x),
    sq_nonneg x, c.cast_nonneg (α := ℝ)]

lemma OrderReductionHypothesesSubmodule.inlBound {c q C e f I : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : ResetLoadData c q C) {𝒜 : SubmoduleFinAttributeCandData} {nR N K oneLeMulOfOneLeOfOneLe s s' B : ℕ} {x : ℝ}
    (ok : 𝒜.SubringLamCondition) (hy : 𝒜.OrderReductionHypotheses hyp) (sd : LoadNodesIndexLoadData_2 𝒜 C e (I + 1) nR K oneLeMulOfOneLeOfOneLe s B x)
    (H : submoduleInProof_10 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + s' + f) x (((c + 8) * x) ^ 2)) :
    submoduleInProof_10 ((𝒜.next e).up q) 0 D (nR + c * ((c + 8) * B) * 𝒜.z) (N + c * ((c + 8) * B))
      (c * (K + 1)) (c * oneLeMulOfOneLeOfOneLe) (s + s') (x / 2) (((c + 8) * (x / 2)) ^ 2) := by
  have hx := H.valueNonneg_108
  have mv := LoadNodesIndexLoadData_2.move hc sd s'
  refine ((h 𝒜 nR N K oneLeMulOfOneLeOfOneLe (s + s') ((c + 8) * B) x _ ok hy ?_ mv ?_ H).up mv.load hc.reset).mono
    le_rfl le_rfl le_rfl le_rfl le_rfl (by nlinarith) (powBoundInProof_535 hl)
  · exact (Nat.add_le_add_left (Nat.le_mul_of_pos_right e I.succ_pos) _).trans sd.hAddBound_13
  · have h1 : (c + 8 : ℝ) * x ≤ (c + 8) * B := mul_le_mul_of_nonneg_left sd.nodes (by positivity)
    have h0 : 0 ≤ (c + 8 : ℝ) * x := mul_nonneg (by positivity) hx
    push_cast; nlinarith

lemma OrderReductionHypothesesSubmodule.inlStrictBound {c q C e f : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) (hc : ResetLoadData c q C) (I : ℕ) :
    ∀ (𝒜 : SubmoduleFinAttributeCandData) (nR N K oneLeMulOfOneLeOfOneLe s B k' : ℕ) (x : ℝ), 𝒜.SubringLamCondition → 𝒜.OrderReductionHypotheses hyp →
    k' = 𝒜.k + e * I → LoadNodesIndexLoadData_2 𝒜 C e I nR K oneLeMulOfOneLeOfOneLe s B x →
    submoduleInProof_10 𝒜 0 D nR N K oneLeMulOfOneLeOfOneLe (s + f * I) x (((c + 8) * x) ^ 2) →
    ∃ Γ : RealDepData (Fin 𝒜.z) 𝒜.z, Γ.S ≤ C ^ I * (𝒜.Γ.S + 𝒜.z ^ C) ∧
      submoduleInProof_10 { 𝒜 with k := k', Γ := Γ } 0 D (nR + C * I * B * 𝒜.z) (N + C * I * B) (𝒜.z - 1)
        (C ^ I * oneLeMulOfOneLeOfOneLe) s (x / 2 ^ I) (((c + 8) * x / 2 ^ I) ^ 2) := by
  induction I with
  | zero =>
    intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B k' x ok hy hk sd H
    subst hk
    refine ⟨𝒜.Γ, by rw [pow_zero, one_mul]; exact Nat.le_add_right _ _, ?_⟩
    have := sd.load
    simp only [mul_zero, add_zero, zero_mul, pow_zero, one_mul, div_one] at H this ⊢
    exact H.mono le_rfl le_rfl le_rfl (by omega) le_rfl le_rfl le_rfl
  | succ I ih =>
    intro 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B k' x ok hy hk sd H
    rw [mul_add_one, ← add_assoc] at H
    obtain ⟨Γ, hΓ, H2⟩ := ih ((𝒜.next e).up q) _ _ _ _ s B k' _ ok hy
      (by rw [hk, mul_add_one]; show _ = 𝒜.k + e + e * I; omega) (sd.polynomialIdentity_2 hc)
      (OrderReductionHypothesesSubmodule.inlBound h hl hw hc ok hy sd H)
    have hN := LoadNodesIndexLoadData_2.finiteDimensionalEqFinrank_2 (nR := N) (B := B) (I := I) hc 1
    simp only [mul_one] at hN
    refine ⟨Γ, hΓ.trans ((Nat.mul_le_mul_left _ (hc.powBoundInProof_196 _)).trans_eq (by ring)), ?_⟩
    exact H2.mono le_rfl (LoadNodesIndexLoadData_2.finiteDimensionalEqFinrank_2 hc _) hN le_rfl (LoadNodesIndexLoadData_2.powBoundInProof_531 hc)
      (le_of_eq (by ring)) (le_of_eq (by ring))

lemma OrderReductionHypothesesSubmodule.oneLtLog {c e f : ℕ} {l w : ℝ} (h : OrderReductionHypothesesSubmodule hyp D D e l w 0 c f) (hl : l ≤ 1 / 8)
    (hw : w ≤ 1 / 2) : ∃ C, InjInjectivePadicValNatData hyp D C f e := by
  obtain ⟨C, hc⟩ : ∃ C, ResetLoadData c (2 * c + 412) C := ⟨_, le_rfl, rfl⟩
  refine ⟨C, fun I 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B ok hy hk hK hY hR hS hH H => ?_⟩
  have hB : (0 : ℝ) ≤ B := B.cast_nonneg
  obtain ⟨Γ, hΓ, H'⟩ := OrderReductionHypothesesSubmodule.inlStrictBound h hl hw hc I 𝒜 nR N K oneLeMulOfOneLeOfOneLe s B _ B ok hy rfl
    ⟨hk, hK, hY, le_rfl, hR, hS, by exact_mod_cast hH⟩
    (H.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl
      (by gcongr; exact le_mul_of_one_le_left hB (by linarith [c.cast_nonneg (α := ℝ)])))
  refine ⟨Γ, hΓ, H'.mono le_rfl le_rfl le_rfl le_rfl le_rfl le_rfl ?_⟩
  gcongr
  exact_mod_cast hc.add_memInProof

end
end ArithmeticProofFramework.DyadicCycleBound.LevelReduction
