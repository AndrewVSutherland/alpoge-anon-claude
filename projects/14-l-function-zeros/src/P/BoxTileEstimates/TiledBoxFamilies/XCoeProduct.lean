module

public import P.GaloisPrimeEstimates.ResidueCoordinates.EvalEqZero

@[expose] public section

noncomputable section
namespace ZeroFreeHalfPlane
namespace DivModUniqueSetOfOrTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry MeasureTheory

variable (P Ω : ℕ) {q D : ℕ}

def zMod_106 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (zMod_114 P c.1 c.2, c.2)
  invFun c := (c.1 + ((P * c.2.val : ℕ) : ZMod q), c.2)
  left_inv c := by simp [zMod_114]
  right_inv c := by simp [zMod_114]

def zMod_160 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, zMod_97 P Ω c.1 c.2)
  invFun c := (c.1, c.2 + ((divAddMod P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp [zMod_97]
  right_inv c := by simp [zMod_97]

def zMod_108 : ZMod q × ZMod D ≃ ZMod q × ZMod D where
  toFun c := (c.1, c.2 + ((divAddMod P Ω c.1 : ℕ) : ZMod D))
  invFun c := (c.1, c.2 - ((divAddMod P Ω c.1 : ℕ) : ZMod D))
  left_inv c := by simp
  right_inv c := by simp

theorem ltOfLeOfLtDivLeSelfLt (mvPowerSeriesPderiv : 0 < Ω) (a : ZMod q) : divAddMod P Ω a < Ω :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ mvPowerSeriesPderiv)

theorem valuationConditionLeAdd_2 [NeZero q] [NeZero D] (hP : 1 ≤ P) (mvPowerSeriesPderiv : 1 ≤ Ω) {X'' : MixedSampleSpace → ZMod q} {Y₀ : MixedSampleSpace → ZMod D}
    (hU : IsUniformLocal (pairVariables X'' Y₀)) :
    eventProbability (fun ω => ¬ ValuationCondition P Ω (X'' ω) (Y₀ ω)) ≤ 10 * ((P : ℝ) * D / q + (Ω : ℝ) / D + (P : ℝ) / Ω) := by
  have hPp : 0 < P := hP
  have hXInProof_18 : 0 < Ω := mvPowerSeriesPderiv
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hD : (D : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne D
  have hqp : (0 : ℝ) < q := lt_of_le_of_ne (Nat.cast_nonneg _) hq.symm
  have hAdjoinMembership : (0 : ℝ) < D := lt_of_le_of_ne (Nat.cast_nonneg _) hD.symm
  have hFinrankIdentity_8 : (0 : ℝ) < Ω := by exact_mod_cast hXInProof_18
  have hOneBound_33 : (1 : ℝ) ≤ Ω := by exact_mod_cast mvPowerSeriesPderiv
  have coeffCondition_101 : ((Fintype.card (ZMod q × ZMod D) : ℕ) : ℝ) = (q : ℝ) * D := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]; push_cast; ring
  have hX : IsUniformLocal (pairVariables (fun ω => zMod_114 P (X'' ω) (Y₀ ω)) Y₀) := hU.comp (uniqueApplySymmApply (zMod_106 P))
  have hTendstoIdentity_2 : IsUniformLocal (fun ω => zMod_97 P Ω (X'' ω) (Y₀ ω)) :=
    ExportDependsOnTheory.submoduleHASubmodule (E := X'') (E' := fun ω => zMod_97 P Ω (X'' ω) (Y₀ ω))
      (hU.comp (uniqueApplySymmApply (zMod_160 P Ω)))
  have hA : eventProbability (fun ω => (X'' ω).val < P * (Y₀ ω).val) ≤ (P : ℝ) * D / q := by
    refine le_trans (cardBound_63 hU (fun c : ZMod q × ZMod D => c.1.val < P * c.2.val) (P * D * D) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.1.val < P * c.2.val).card
          ≤ (Finset.range (P * D) ×ˢ (Finset.univ : Finset (ZMod D))).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1.val, c.2))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, and_true, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_of_lt_of_le hc (Nat.mul_le_mul_left P (ZMod.val_lt _).le)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext (ZMod.val_injective _ h1) h2
        _ = P * D * D := by simp [Finset.card_product, ZMod.card]
    · rw [coeffCondition_101, div_le_div_iff₀ (mul_pos hqp hAdjoinMembership) hqp]; push_cast; nlinarith [hqp, hAdjoinMembership]
  have hB : eventProbability (fun ω => (Y₀ ω).val < divAddMod P Ω (X'' ω)) ≤ (Ω : ℝ) / D := by
    refine le_trans (cardBound_63 hU (fun c : ZMod q × ZMod D => c.2.val < divAddMod P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => c.2.val < divAddMod P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              exact lt_trans hc (ltOfLeOfLtDivLeSelfLt P Ω hXInProof_18 c.1)
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              exact Prod.ext h1 (ZMod.val_injective _ h2)
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [coeffCondition_101, div_le_div_iff₀ (mul_pos hqp hAdjoinMembership) hAdjoinMembership]; push_cast; nlinarith [hqp, hAdjoinMembership]
  have hC : eventProbability (fun ω => P * (zMod_97 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ≤ (P : ℝ) / Ω + (Ω : ℝ) / D := by
    refine le_trans (cardBound_63 hTendstoIdentity_2 (fun c : ZMod D => P * c.val % Ω < P) (P * D / Ω + 1) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod D => P * c.val % Ω < P).card
          ≤ (Finset.range (P * D / Ω + 1)).card := by
            apply Finset.card_le_card_of_injOn (fun c => P * c.val / Ω)
            · intro c _
              simp only [Finset.coe_range, Set.mem_Iio, Finset.mem_coe, Finset.mem_range]
              exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.mul_le_mul_left P (ZMod.val_lt c).le))
            · intro c hc c' hc' h
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc hc'
              have h' : P * c.val / Ω = P * c'.val / Ω := h
              have K := Nat.div_add_mod (P * c.val) Ω
              have K' := Nat.div_add_mod (P * c'.val) Ω
              rw [h'] at K
              apply ZMod.val_injective
              rcases lt_trichotomy c.val c'.val with hl | he | hg
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hl)
                rw [Nat.mul_succ] at this
                omega
              · exact he
              · have := Nat.mul_le_mul_left P (Nat.succ_le_of_lt hg)
                rw [Nat.mul_succ] at this
                omega
        _ = P * D / Ω + 1 := Finset.card_range _
    · rw [ZMod.card, div_le_iff₀ hAdjoinMembership]
      have h1 : ((P * D / Ω : ℕ) : ℝ) ≤ (P : ℝ) * D / Ω := by
        have := Nat.cast_div_le (α := ℝ) (m := P * D) (n := Ω)
        push_cast at this
        exact this
      have h2 : ((P : ℝ) / Ω + Ω / D) * D = P * D / Ω + Ω := by
        rw [add_mul, div_mul_cancel₀ (Ω : ℝ) hD, div_mul_eq_mul_div]
      push_cast
      rw [h2]
      linarith
  have hE : eventProbability (fun ω => D ≤ (Y₀ ω).val + divAddMod P Ω (zMod_114 P (X'' ω) (Y₀ ω))) ≤ (Ω : ℝ) / D := by
    refine le_trans (cardBound_63 hX (fun c : ZMod q × ZMod D => D ≤ c.2.val + divAddMod P Ω c.1) (q * Ω) ?_) ?_
    · intro inst
      calc (Finset.univ.filter fun c : ZMod q × ZMod D => D ≤ c.2.val + divAddMod P Ω c.1).card
          ≤ ((Finset.univ : Finset (ZMod q)) ×ˢ Finset.range Ω).card := by
            apply Finset.card_le_card_of_injOn (fun c => (c.1, D - 1 - c.2.val))
            · intro c hc
              simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq, Finset.mem_coe,
                Finset.mem_filter] at hc
              simp only [Finset.coe_product, Finset.coe_range, Finset.coe_univ, Set.mem_prod, Set.mem_Iio,
                Set.mem_univ, true_and, Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
              have := ltOfLeOfLtDivLeSelfLt P Ω hXInProof_18 c.1
              omega
            · intro c _ c' _ h
              obtain ⟨h1, h2⟩ := Prod.mk.inj h
              have hb := ZMod.val_lt c.2
              have hb' := ZMod.val_lt c'.2
              exact Prod.ext h1 (ZMod.val_injective _ (by omega))
        _ = q * Ω := by simp [Finset.card_product, ZMod.card]
    · rw [coeffCondition_101, div_le_div_iff₀ (mul_pos hqp hAdjoinMembership) hAdjoinMembership]; push_cast; nlinarith [hqp, hAdjoinMembership]
  have hsub : ∀ ω, ¬ ValuationCondition P Ω (X'' ω) (Y₀ ω) →
      ((((X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < divAddMod P Ω (X'' ω)) ∨
        P * (zMod_97 P Ω (X'' ω) (Y₀ ω)).val % Ω < P) ∨
        D ≤ (Y₀ ω).val + divAddMod P Ω (zMod_114 P (X'' ω) (Y₀ ω))) := by
    intro ω h
    simp only [ValuationCondition, not_and_or, not_le, not_lt] at h
    tauto
  have naturalInProof_47 := le_trans (unfoldMeasureRealMonoLe_2 hsub) (addBound_10 _ _)
  have hNormLeExp := addBound_10 (fun ω => (X'' ω).val < P * (Y₀ ω).val ∨ (Y₀ ω).val < divAddMod P Ω (X'' ω))
    (fun ω => P * (zMod_97 P Ω (X'' ω) (Y₀ ω)).val % Ω < P)
  have hU2Impl := addBound_10 (fun ω => (X'' ω).val < P * (Y₀ ω).val) (fun ω => (Y₀ ω).val < divAddMod P Ω (X'' ω))
  have h0 : (0 : ℝ) ≤ (P : ℝ) * D / q := by positivity
  have h0Impl : (0 : ℝ) ≤ (Ω : ℝ) / D := by positivity
  have hPowEqInjective_2 : (0 : ℝ) ≤ (P : ℝ) / Ω := by positivity
  linarith

end DivModUniqueSetOfOrTheory
end ZeroFreeHalfPlane
