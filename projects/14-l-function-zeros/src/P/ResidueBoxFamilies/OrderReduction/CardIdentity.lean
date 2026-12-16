module

public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt

@[expose] public section

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.AddModMulAddDivTheory

open ArtinLSeries.BoxShearEstimates

theorem addIdentity_390 (L M a : ℕ) (ha : 0 < a) :
    (L + M) / a = L / a + M / a + (L % a + M % a) / a := by
  have h1 := Nat.div_add_mod L a
  have h2 := Nat.div_add_mod M a
  have h3 := Nat.div_add_mod (L % a + M % a) a
  have h : L + M = a * (L / a + M / a + (L % a + M % a) / a) + (L % a + M % a) % a := by
    rw [Nat.mul_add, Nat.mul_add]
    omega
  rw [h, Nat.mul_add_div ha, Nat.div_eq_of_lt (Nat.mod_lt _ ha), add_zero]

theorem addIdentity_945 (L M a : ℕ) : (L + M) % a + a * ((L % a + M % a) / a) = L % a + M % a := by
  rw [Nat.add_mod]
  exact Nat.mod_add_div _ _

theorem xIdentity_81 {a x y r s : ℕ} (ha : 0 < a) (hr : r < a) (hs : s < a)
    (h : a * x + r = a * y + s) : x = y ∧ r = s := by
  have h1 : (a * x + r) / a = x := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hr, add_zero]
  have h2 : (a * y + s) / a = y := by rw [Nat.mul_add_div ha, Nat.div_eq_of_lt hs, add_zero]
  have hxy : x = y := by rw [← h1, ← h2, h]
  subst hxy
  exact ⟨rfl, by omega⟩

theorem zModEqAdd_13 {σ : Type} {Q q : σ → ℕ} [∀ α, NeZero (Q α)] (X : Box Q) (D : Box q) (α : σ)
    (h : (X α).val + (D α).val < Q α) : (zMod_2 X D α).val = (X α).val + (D α).val := by
  have hD : (D α).val < Q α := by omega
  simp only [zMod_2]
  rw [ZMod.val_add_of_lt (by rwa [ZMod.val_natCast_of_lt hD]), ZMod.val_natCast_of_lt hD]

variable {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
  (e : InjectiveElimCondition Pl rInProof_4 σ)

theorem matrixEqMul_19 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrixInProof_10 a q (e.up π) = a * q (e.up π) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [InjectiveElimCondition.matrixInProof_10, h] <;> rfl

theorem matrixIdentity_190 (a : ℕ) (q : σ → ℕ) (π : Pl) : e.matrixInProof_10 a q (e.lo π) = q (e.lo π) / a := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [InjectiveElimCondition.matrixInProof_10, h] <;> rfl

theorem matrixEqInr_2 (a : ℕ) (q : σ → ℕ) (i : rInProof_4) : e.matrixInProof_10 a q (e (Sum.inr i)) = q (e (Sum.inr i)) := by
  simp only [InjectiveElimCondition.matrixInProof_10, Equiv.symm_apply_apply]

variable {q : σ → ℕ}

theorem expIdentity_8 (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.ex a w X' (e.up π) = ((e.boxInProof_8 a w X' π : ℤ) : ZMod (q (e.up π))) := by
  have h : e.symm (e.up π) = Sum.inl (π, 0) := Equiv.symm_apply_apply e _
  simp only [InjectiveElimCondition.ex, h] <;> rfl

theorem mulEqComap (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.ex a w X' (e.lo π) = ((e.boxInProof_2 a X' π : ℕ) : ZMod (q (e.lo π))) := by
  have h : e.symm (e.lo π) = Sum.inl (π, 1) := Equiv.symm_apply_apply e _
  simp only [InjectiveElimCondition.ex, h] <;> rfl

theorem inrIdentity_23 (a : ℕ) (w : ℤ) (X' : Box (e.matrixInProof_10 a q)) (i : rInProof_4) :
    e.ex a w X' (e (Sum.inr i)) = ((X' (e (Sum.inr i))).val : ZMod (q (e (Sum.inr i)))) := by
  simp only [InjectiveElimCondition.ex, Equiv.symm_apply_apply]

theorem zModValLtLt {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (X : Box (e.matrixInProof_10 a q)) (π : Pl) :
    e.boxInProof_2 a X π < q (e.lo π) := by
  have ha0 : 0 < a := ha.1
  have hx : (X (e.lo π)).val < q (e.lo π) / a := (ZMod.val_lt _).trans_eq (matrixIdentity_190 e a q π)
  have hdivImpl : a * (q (e.lo π) / a) = q (e.lo π) := Nat.mul_div_cancel' (ha.2 π)
  have hr := Nat.mod_lt (X (e.up π)).val ha0
  have hm : a * ((X (e.lo π)).val + 1) ≤ a * (q (e.lo π) / a) := Nat.mul_le_mul_left a hx
  rw [Nat.mul_add, hdivImpl] at hm
  unfold InjectiveElimCondition.boxInProof_2
  omega

theorem zModEqAdd_7 {Q q : σ → ℕ} {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a Q α)] (X' : Box (e.matrixInProof_10 a Q))
    (D : Box (e.matrixInProof_10 a q)) (π : Pl) (hupImpl : (X' (e.up π)).val + (D (e.up π)).val < e.matrixInProof_10 a Q (e.up π))
    (hlo : (X' (e.lo π)).val + (D (e.lo π)).val < e.matrixInProof_10 a Q (e.lo π)) :
    ((e.boxInProof_2 a (zMod_2 X' D) π : ℕ) : ℤ) = e.boxInProof_2 a X' π +
      ((e.boxInProof_2 a D π : ℤ) - a * ((((X' (e.up π)).val % a + (D (e.up π)).val % a) / a : ℕ) : ℤ)) := by
  have hm := congrArg (Nat.cast : ℕ → ℤ) (addIdentity_945 (X' (e.up π)).val (D (e.up π)).val a)
  push_cast at hm
  simp only [InjectiveElimCondition.boxInProof_2, zModEqAdd_13 X' D _ hupImpl, zModEqAdd_13 X' D _ hlo]
  push_cast
  linear_combination hm

variable [∀ α, NeZero (q α)]

theorem injectiveInProof_83 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) (w : ℤ) :
    Function.Injective (e.ex (q := q) a w) := by
  have ha0 : 0 < a := ha.1
  intro X Y hXY
  funext α
  obtain ⟨s, rfl⟩ := Equiv.surjective e α
  apply ZMod.val_injective
  rcases s with ⟨π, i⟩ | j
  · have hlo := congrFun hXY (e.lo π)
    have hupImpl := congrFun hXY (e.up π)
    rw [mulEqComap, mulEqComap] at hlo
    rw [expIdentity_8, expIdentity_8] at hupImpl
    have hlowImpl : e.boxInProof_2 a X π = e.boxInProof_2 a Y π := by
      have h := congrArg ZMod.val hlo
      rwa [ZMod.val_natCast_of_lt (zModValLtLt e ha X π), ZMod.val_natCast_of_lt (zModValLtLt e ha Y π)] at h
    have hLowIdentity_3 : a * (X (e.lo π)).val + (X (e.up π)).val % a =
        a * (Y (e.lo π)).val + (Y (e.up π)).val % a := hlowImpl
    obtain ⟨hxy, hmodImpl⟩ := xIdentity_81 ha0 (Nat.mod_lt _ ha0) (Nat.mod_lt _ ha0) hLowIdentity_3
    have e1 : (((X (e.up π)).val / a : ℕ) : ℤ) =
        e.boxInProof_8 a w X π + (X (e.lo π)).val + w * (e.boxInProof_2 a X π : ℤ) := by
      unfold InjectiveElimCondition.boxInProof_8; ring
    have e2 : (((Y (e.up π)).val / a : ℕ) : ℤ) =
        e.boxInProof_8 a w Y π + (Y (e.lo π)).val + w * (e.boxInProof_2 a Y π : ℤ) := by
      unfold InjectiveElimCondition.boxInProof_8; ring
    have key : ((((X (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) =
        ((((Y (e.up π)).val / a : ℕ) : ℤ) : ZMod (q (e.up π))) := by
      rw [e1, e2, hxy, hlowImpl]
      push_cast
      rw [hupImpl]
    rw [Int.cast_natCast, Int.cast_natCast] at key
    have hXLeExp : (X (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (matrixEqMul_19 e a q π)
    have hYLePow : (Y (e.up π)).val < a * q (e.up π) := (ZMod.val_lt _).trans_eq (matrixEqMul_19 e a q π)
    have hdivImpl := congrArg ZMod.val key
    rw [ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hXLeExp),
      ZMod.val_natCast_of_lt (Nat.div_lt_of_lt_mul hYLePow)] at hdivImpl
    have hL : (X (e.up π)).val = (Y (e.up π)).val := by
      calc (X (e.up π)).val = a * ((X (e.up π)).val / a) + (X (e.up π)).val % a :=
            (Nat.div_add_mod _ a).symm
        _ = a * ((Y (e.up π)).val / a) + (Y (e.up π)).val % a := by rw [hdivImpl, hmodImpl]
        _ = (Y (e.up π)).val := Nat.div_add_mod _ a
    fin_cases i
    · exact hL
    · exact hxy
  · have hidImpl := congrFun hXY (e (Sum.inr j))
    rw [inrIdentity_23, inrIdentity_23] at hidImpl
    have hX : (X (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (matrixEqInr_2 e a q j)
    have hY : (Y (e (Sum.inr j))).val < q (e (Sum.inr j)) := (ZMod.val_lt _).trans_eq (matrixEqInr_2 e a q j)
    have h := congrArg ZMod.val hidImpl
    rwa [ZMod.val_natCast_of_lt hX, ZMod.val_natCast_of_lt hY] at h

theorem cardIdentity_115 {a : ℕ} [∀ α, NeZero (e.matrixInProof_10 a q α)] (ha : e.SignIdentityWittVectorCondition a q) :
    Fintype.card (Box (e.matrixInProof_10 a q)) = Fintype.card (Box q) := by
  letI : Fintype rInProof_4 :=
    Fintype.ofInjective (fun j => e (Sum.inr j)) fun j k h => Sum.inr_injective (Equiv.injective e h)
  simp only [Fintype.card_pi, ZMod.card]
  rw [← Equiv.prod_comp e (e.matrixInProof_10 a q), ← Equiv.prod_comp e q, Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  · refine Finset.prod_congr rfl fun π _ => ?_
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    change e.matrixInProof_10 a q (e.up π) * e.matrixInProof_10 a q (e.lo π) = q (e.up π) * q (e.lo π)
    rw [matrixEqMul_19, matrixIdentity_190, mul_comm a, mul_assoc, Nat.mul_div_cancel' (ha.2 π)]
  · exact Finset.prod_congr rfl fun j _ => matrixEqInr_2 e a q j

end ArtinLSeries.BoxShearEstimates.AddModMulAddDivTheory
