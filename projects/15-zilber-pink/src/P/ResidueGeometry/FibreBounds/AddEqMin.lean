import P.ResidueGeometry.FibreBounds.ArithmeticAllDegreesFormCondition2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.AllDegreesForm

namespace ArithmeticAllDegreesFormCondition_67

variable {n : ℕ} {σ B : Type}

theorem subMembershipIdentity_13 (a : Fin n → ℝ≥0) (i : Fin n) : subMembership a i = a i + subMembership a ((i : ℕ) + 1) := by
  have h : ∀ j : Fin n, (if (i : ℕ) ≤ j then a j else 0) =
      (if i = j then a j else 0) + if (i : ℕ) + 1 ≤ j then a j else 0 := by
    intro j
    by_cases hij : i = j
    · subst hij
      simp
    · have hvImpl : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
      by_cases hle : (i : ℕ) ≤ j
      · rw [ite_eq_left hle, ite_eq_right hij, ite_eq_left (by omega), zero_add]
      · rw [ite_eq_right hle, ite_eq_right hij, ite_eq_right (by omega), zero_add]
  simp only [subMembership, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

theorem subMembershipEqZero_2 (a : Fin n → ℝ≥0) {l : ℕ} (h : n ≤ l) : subMembership a l = 0 :=
  Finset.sum_eq_zero fun j _ => ite_eq_right (by omega)

def subMembershipTop (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (β : B) (l : ℕ) : ℝ≥0 :=
  subMembership (fun j => a (top β, j)) l - subMembership (fun j => a (bot β, j)) l

def addEqMin [DecidableEq σ] [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  ∑ x : B × Fin n, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2

variable [DecidableEq σ] [Fintype B]

theorem topIdentity_44 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (top β, i) = subMembershipTop top bot a β i := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (β, i)]
  · simp [arithmeticAllDegreesForm_8]
  · rintro ⟨β', j⟩ _ hNeInProof
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right, ite_eq_right, mul_zero]
    · rintro ⟨h, _⟩
      exact Sum.inl_ne_inr (@hinj (.inl β) (.inr β') h)
    · rintro ⟨h, hj⟩
      have hb : β = β' := Sum.inl_injective (@hinj (.inl β) (.inl β') h)
      exact hNeInProof (by rw [← hb, ← hj])
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem topIdentity_53 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0) (β : B)
    (i : Fin n) : addEqMin top bot a (bot β, i) = subMembershipTop top bot a β ((i : ℕ) + 1) := by
  classical
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have htermImpl : ∀ x : B × Fin n, subMembershipTop top bot a x.1 x.2 * arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2 (bot β, i) =
      if x.1 = β ∧ (i : ℕ) + 1 = x.2 then subMembershipTop top bot a β ((i : ℕ) + 1) else 0 := by
    rintro ⟨β', j⟩
    simp only [arithmeticAllDegreesForm_8]
    rw [ite_eq_right (fun h => Sum.inl_ne_inr (@hinj (.inl β') (.inr β) h.1.symm))]
    by_cases h : β' = β ∧ (i : ℕ) + 1 = j
    · obtain ⟨rfl, hj⟩ := h
      simp [hj]
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      rintro ⟨hb, hj⟩
      exact h ⟨Sum.inr_injective (@hinj (.inr β') (.inr β) hb.symm), hj⟩
  simp only [htermImpl]
  by_cases hn : (i : ℕ) + 1 < n
  · rw [Finset.sum_eq_single (β, ⟨(i : ℕ) + 1, hn⟩)]
    · simp
    · rintro ⟨β', j⟩ _ hNeInProof
      rw [ite_eq_right]
      rintro ⟨rfl, hj⟩
      exact hNeInProof (by rw [Prod.mk.injEq]; exact ⟨rfl, Fin.ext hj.symm⟩)
    · intro h
      exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, subMembershipTop, subMembershipEqZero_2 _ (by omega), subMembershipEqZero_2 _ (by omega), tsub_zero]
    rintro ⟨β', j⟩ _
    rw [ite_eq_right]
    rintro ⟨_, hj⟩
    have := j.isLt
    omega

theorem topEqZero_6 (top bot : B → σ) (a : σ × Fin n → ℝ≥0) (r : σ) (hr : ∀ β, r ≠ top β ∧ r ≠ bot β)
    (i : Fin n) : addEqMin top bot a (r, i) = 0 := by
  simp only [addEqMin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [arithmeticAllDegreesForm_8]
  rw [ite_eq_right (fun h => (hr x.1).1 h.1), ite_eq_right (fun h => (hr x.1).2 h.1), mul_zero]

theorem completionIdentityLeSize {x y : Fin n → ℝ≥0} (hI : SubMembershipCondition x y) (i : Fin n) :
    subMembership x i - subMembership y i ≤ x i ∧ x i - (subMembership x i - subMembership y i) = subMembership y i - subMembership x ((i : ℕ) + 1) ∧
    subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) ≤ y i ∧
    y i - (subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1)) = subMembership y i - subMembership x ((i : ℕ) + 1) := by
  obtain ⟨h1, -, h3⟩ := hI i
  obtain ⟨h1Impl, -, -⟩ := hI ((i : ℕ) + 1)
  have hx := subMembershipIdentity_13 x i
  have hy := subMembershipIdentity_13 y i
  have r1 : ((subMembership x i - subMembership y i : ℝ≥0) : ℝ) = subMembership x i - subMembership y i := NNReal.coe_sub h1
  have r2 : ((subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) :=
    NNReal.coe_sub h1Impl
  have addBound : ((subMembership y i - subMembership x ((i : ℕ) + 1) : ℝ≥0) : ℝ) = subMembership y i - subMembership x ((i : ℕ) + 1) := NNReal.coe_sub h3
  have hx' : (subMembership x i : ℝ) = x i + subMembership x ((i : ℕ) + 1) := by rw [hx, NNReal.coe_add]
  have hy' : (subMembership y i : ℝ) = y i + subMembership y ((i : ℕ) + 1) := by rw [hy, NNReal.coe_add]
  have h3Impl : (subMembership x ((i : ℕ) + 1) : ℝ) ≤ subMembership y i := NNReal.coe_le_coe.mpr h3
  have hSubMembershipEqNNReal : (subMembership y ((i : ℕ) + 1) : ℝ) ≤ subMembership x ((i : ℕ) + 1) := NNReal.coe_le_coe.mpr h1Impl
  have l1 : subMembership x i - subMembership y i ≤ x i := by
    rw [← NNReal.coe_le_coe, r1]; linarith
  have expLeNorm : subMembership x ((i : ℕ) + 1) - subMembership y ((i : ℕ) + 1) ≤ y i := by
    rw [← NNReal.coe_le_coe, r2]; linarith
  refine ⟨l1, ?_, expLeNorm, ?_⟩
  · apply NNReal.eq
    rw [NNReal.coe_sub l1, r1, addBound]; linarith
  · apply NNReal.eq
    rw [NNReal.coe_sub expLeNorm, r2, addBound]; linarith

theorem topLeA (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMembershipCondition (fun i => a (top β, i)) fun i => a (bot β, i)) : addEqMin top bot a ≤ a := by
  rintro ⟨r, i⟩
  by_cases h : ∃ β, r = top β ∨ r = bot β
  · obtain ⟨β, rfl | rfl⟩ := h
    · rw [topIdentity_44 top bot hinj]
      exact (completionIdentityLeSize (hI β) i).1
    · rw [topIdentity_53 top bot hinj]
      exact (completionIdentityLeSize (hI β) i).2.2.1
  · push Not at h
    rw [topEqZero_6 top bot a r h]
    simp

theorem topIdentity_45 (top bot : B → σ) (hinj : Function.Injective (Sum.elim top bot)) (a : σ × Fin n → ℝ≥0)
    (hI : ∀ β, SubMembershipCondition (fun i => a (top β, i)) fun i => a (bot β, i)) (β : B) (i : Fin n) :
    (a - addEqMin top bot a) (top β, i) = (a - addEqMin top bot a) (bot β, i) := by
  rw [Pi.sub_apply, Pi.sub_apply, topIdentity_44 top bot hinj, topIdentity_53 top bot hinj]
  exact (completionIdentityLeSize (hI β) i).2.1.trans (completionIdentityLeSize (hI β) i).2.2.2.symm

end ArithmeticAllDegreesFormCondition_67

open ArithmeticAllDegreesFormCondition_67

theorem topBot_15 : ArithmeticAllDegreesFormCondition_67 := by
  intro botInProof_4 hFW shiftInProof_6 iSupConstZero_3 hOW aevalSubalgebraCoe_3 dvdTrans_2 hCoeffInProof_12 hNlt p _ _ W n ζ ξ κ hn hp2 hEx htraceInProof hTr hSubMemIdeal hAMembership
  refine botInProof_4 p W n ξ κ ζ hSubMemIdeal (hFW p W n ξ κ ζ hSubMemIdeal ?_)
  intro A σ B _ _ _ _ _ Z w a top bot k N s hU hF hinj hI hN hs
  classical
  have honeImpl : ∀ x : B × Fin n, ∃ c, SubmoduleZModMatrixBotData ξ κ Z w top bot N s a
      (subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2) c := by
    rintro ⟨β, j⟩
    have hNeInProof : top β ≠ bot β := fun h => Sum.inl_ne_inr (@hinj (.inl β) (.inr β) h)
    obtain ⟨c, hc⟩ := dvdTrans_2 hNlt p W n ζ ξ κ hn hp2 hEx htraceInProof hTr hSubMemIdeal
      (aevalSubalgebraCoe_3 hNlt hCoeffInProof_12 p W n ζ ξ κ hn hp2 hEx htraceInProof hTr hSubMemIdeal hAMembership) Z w (top β) (bot β) j
      (insert ((s.coeff 0 : ResidueGeometry.PrimeFieldClosure p)) (Finset.univ.image fun v => ((N v : WittVectorSubfieldCarrier p).coeff 0 : ResidueGeometry.PrimeFieldClosure p)))
      hNeInProof hU hF
    exact ⟨_, hOW p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a β j _ c hU hF hinj hI hc⟩
  choose c hc using honeImpl
  have hsum : ∀ S : Finset (B × Fin n), ∃ d, SubmoduleZModMatrixBotData ξ κ Z w top bot N s a
      (∑ x ∈ S, subMembershipTop top bot a x.1 x.2 • arithmeticAllDegreesForm_8 (top x.1) (bot x.1) x.2 + (a - addEqMin top bot a)) d := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty, zero_add]
      exact ⟨_, iSupConstZero_3 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ hU hF hinj (topIdentity_45 top bot hinj a hI)⟩
    | insert x S hx ih =>
      obtain ⟨d, hd⟩ := ih
      rw [Finset.sum_insert hx, add_assoc]
      exact ⟨_, shiftInProof_6 p W n ξ κ ζ hSubMemIdeal Z w top bot k N s a _ _ _ _ hU hF hinj hN (hc x) hd⟩
  obtain ⟨d, hd⟩ := hsum Finset.univ
  rw [← addEqMin, add_tsub_cancel_of_le (topLeA top bot hinj a hI)] at hd
  exact ⟨d, hd⟩

end Arithmetic.AllDegreesForm.ModFibreTransportBotData.InnerProductAndFibreBounds
