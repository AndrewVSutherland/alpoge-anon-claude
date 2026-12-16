module
public import P.ResidueConePoints.PrimewiseSpans.MeasurableConditionCardCondition
public import P.ResidueConePoints.PrimewiseSpans.SrcCompatAevalIffTgtData

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {σ : Type} [Fintype σ] [DecidableEq σ]

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

private def zMod_67 (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

private def zMod_73 (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
private theorem addLtMul (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
private theorem zModEqAdd_2 (c : ZMod m × Fin (q / m)) : (zMod_73 c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold zMod_73
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((addLtMul c).trans_le (Nat.div_mul_le_self q m))]

private theorem zModIff_4 {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = zMod_73 c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [zModEqAdd_2, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have hvImpl := zModEqAdd_2 (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [hvImpl, ZMod.val_natCast, e1]
    · simp only [hvImpl, e2]

omit [NeZero m] in
private theorem univIdentity_8 : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
private theorem univEqMul : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [univIdentity_8, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

private theorem cardEqFilter (c : ZMod m × Fin (q / m)) : Fintype.card {p // zMod_67 p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if zMod_67 (x, u) = c then 1 else 0) =
      (if x = zMod_73 c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), zMod_67 (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [zMod_67, h]
      simp only [hx, zModIff_4 h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have hNeInProof : x ≠ zMod_73 c := by
        rintro rfl; exact h (by rw [zModEqAdd_2]; exact addLtMul c)
      have hx : ∀ u : ZMod m × Fin (q / m), zMod_67 (x, u) = u := fun u => by simp [zMod_67, h]
      simp [hx, hNeInProof, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, univEqMul, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

private def zMod_78 {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => zMod_67 (p.1 α, p.2 α)

private theorem zMod_79 {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    SubmoduleCondition_3 (zMod_78 (q := q) (m := m)) := by
  intro c
  let e : {p // zMod_78 (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // zMod_67 r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, cardEqFilter, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]


theorem expIdentityLePow {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun o α => X α o) {Δ : Type} {Z : MixedSampleSpace → Δ} (hZImpl : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {m : ℕ}
    [NeZero m] (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → MixedSampleSpace → ZMod m) (Q : (α : σ) → MixedSampleSpace → Fin (q α / m)),
      IsUniformLocal (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, eventProbability (fun o => lieLeNorm (X α) o ≠ lieLeNorm (E α) o + (m : ℤ) * ((Q α o : ℕ) : ℤ)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨idealInProof_10, hIX⟩ := hX.1
  obtain ⟨hDivLtIffLtMul, hIZ⟩ := hZImpl
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, hJImpl, hU, hLe_75⟩ := finsuppIdentity ((α : σ) → ZMod m × Fin (q α / m)) (idealInProof_10 ∪ hDivLtIffLtMul)
  have hUdImpl := ExportDependsOnTheory.dependsOnInProof_2 hLe_75
  have evalInProof_31 : Indep (fun o α => X α o) U :=
    indepInProof hIX hUdImpl (Finset.disjoint_of_subset_left Finset.subset_union_left hJImpl)
  have hIndepIdentity_23 : Indep U (pairVariables (fun o α => X α o) Z) :=
    indepInProof hUdImpl (ExportDependsOnTheory.dependsOnInProof hIX hIZ) hJImpl.symm
  have hIndepIdentity_21 : Indep (pairVariables U (fun o α => X α o)) Z := (Indep.elimInProof hIndepIdentity_23 hXZ).1
  have hF : IsUniformLocal (zMod_78 ∘ pairVariables (fun o α => X α o) U) := (indepIff.2 ⟨hX, hU, evalInProof_31⟩).comp zMod_79
  refine ⟨fun α o => (zMod_78 ((fun α => X α o), U o) α).1, fun α o => (zMod_78 ((fun α => X α o), U o) α).2,
    hF, ?_, ?_⟩
  · refine hIndepIdentity_21.mono ?_ (ExportDependsOnTheory.submoduleInjectiveSubmodule Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    simp only [h1, h2]
  · intro α
    have hsub : {o | lieLeNorm (X α) o ≠ lieLeNorm (fun o => (zMod_78 ((fun α => X α o), U o) α).1) o +
        (m : ℤ) * (((zMod_78 ((fun α => X α o), U o) α).2 : ℕ) : ℤ)} ⊆ {o | ¬ (X α o).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : zMod_78 ((fun α => X α o), U o) α =
          (((X α o).val : ZMod m), ⟨(X α o).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [zMod_78, zMod_67, hlt]
      simp only [lieLeNorm, he, ZMod.val_natCast]
      exact_mod_cast (Nat.mod_add_div (X α o).val m).symm
    have hOneStrictBound_4 : IsUniformLocal (X α) := ((iffCardSubmoduleIndep.1 hX).1 α)
    calc eventProbability (fun o => lieLeNorm (X α) o ≠ lieLeNorm (fun o => (zMod_78 ((fun α => X α o), U o) α).1) o +
          (m : ℤ) * (((zMod_78 ((fun α => X α o), U o) α).2 : ℕ) : ℤ))
        ≤ eventProbability (fun o => ¬ (X α o).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [ExportDependsOnTheory.filterIdentityUnivGt hOneStrictBound_4 (fun x => ¬ x.val < q α / m * m)]
        unfold ContinuousDifferentiableCondition.degreeOfEqMinpoly
        rw [ZMod.card]
        congr 2
        convert univEqMul (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

theorem lamMatrix {ω : TotalDegreeRegularCondition} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : MeasurableConditionCardCondition ω S n a) {q : σ → ℕ} [∀ α, NeZero (q α)] (hq : MatrixPosCardBitsData ω S n q) {X : (α : σ) → MixedSampleSpace → ZMod (q α)}
    (hX : IsUniformLocal fun o α => X α o) : lamInProof ω S n a fun α => lieLeNorm (X α) := by
  obtain ⟨hA, hcard, differentiableOnEqExp⟩ := hst
  obtain ⟨idealInProof_10, hIX⟩ := hX.1
  refine ⟨fun α => hX.1.rootSharpMordellConjecture (fun o o' h => by
    have h' : X α o = X α o' := congrFun h α
    simp only [lieLeNorm, h']), hcard,
    fun P hP => ⟨(hA P hP).1, (hA P hP).2, differentiableOnEqExp P hP, ?_⟩⟩
  have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := Nat.cast_pos.2 P.2.pos
  have hValueNonneg_28 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have hmqImpl : ∀ α, (P : ℕ) ^ n ≤ q α := by
    intro α
    have h := (hq α).2 P hP
    have hSumMemRange := pow_pos hP0 n
    have : ((P : ℕ) : ℝ) ^ n ≤ q α := by nlinarith
    exact_mod_cast this
  obtain ⟨E, Q, hGt_9, -, hpr⟩ := expIdentityLePow hX (Z := fun _ : MixedSampleSpace => ()) ⟨∅, fun _ _ _ => rfl⟩
    (indepInProof hIX (I' := ∅) (fun _ _ _ => rfl) (Finset.disjoint_empty_right _)) hmqImpl
  let e : ((α : σ) → ZMod ((P : ℕ) ^ n) × Fin (q α / (P : ℕ) ^ n)) ≃
      ((α : σ) → ZMod ((P : ℕ) ^ n)) × ((α : σ) → Fin (q α / (P : ℕ) ^ n)) :=
    { toFun := fun r => (fun α => (r α).1, fun α => (r α).2)
      invFun := fun r α => (r.1 α, r.2 α)
      left_inv := fun r => rfl
      right_inv := fun r => rfl }
  have hE : IsUniformLocal (pairVariables (fun o α => E α o) (fun o α => Q α o)) := ExportDependsOnTheory.submoduleIndep hGt_9 e
  refine ⟨E, ExportDependsOnTheory.submoduleSubmoduleHA hE, fun α => ?_⟩
  have hsub : {o | E α o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm (X α)) o} ⊆
      {o | lieLeNorm (X α) o ≠ lieLeNorm (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)} := by
    intro o ho heq
    apply ho
    simp only [submoduleInProof_2]
    rw [heq]
    simp only [lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_self,
      zero_mul, add_zero]
  have hq0Impl : (0 : ℝ) < q α := Nat.cast_pos.2 (NeZero.pos (q α))
  have elimSym_2 := (hq α).2 P hP
  calc eventProbability (fun o => E α o ≠ submoduleInProof_2 ((P : ℕ) ^ n) (lieLeNorm (X α)) o)
      ≤ eventProbability (fun o => lieLeNorm (X α) o ≠ lieLeNorm (E α) o + (((P : ℕ) ^ n : ℕ) : ℤ) * ((Q α o : ℕ) : ℤ)) := measureReal_mono hsub
    _ ≤ (((P : ℕ) ^ n : ℕ) : ℝ) / q α := hpr α
    _ ≤ rankLeMinpoly S := by
      rw [div_le_iff₀ hq0Impl, rankLeMinpoly, inv_pow]
      push_cast
      have hS0 : (0 : ℝ) < S ^ 20 := by linarith
      have hSumMemRange := pow_pos hP0 n
      calc ((P : ℕ) : ℝ) ^ n = (S ^ 20)⁻¹ * (((P : ℕ) : ℝ) ^ n * S ^ 20) := by field_simp
        _ ≤ (S ^ 20)⁻¹ * q α := by
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hS0.le)
          nlinarith

end ZeroFreeHalfPlane
