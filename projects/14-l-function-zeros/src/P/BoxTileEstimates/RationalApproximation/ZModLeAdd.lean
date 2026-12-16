module
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinLSeries.FullImpl.SubtypeProdEquivProdMulModLeftTheory
open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

private def zMod_67 (Q m : ℕ) (p : ZMod Q × ZMod m) : ZMod m :=
  if Q / m * m ≤ p.1.val then p.2 else (p.1.val : ZMod m)

private theorem zModIdentity_270 {Q m : ℕ} {a : ZMod Q} (z : ZMod m) (h : ¬ Q / m * m ≤ a.val) :
    zMod_67 Q m (a, z) = (a.val : ZMod m) := by
  simp [zMod_67, h]

private theorem univEqMul_3 (Q m : ℕ) [NeZero Q] :
    (Finset.univ.filter fun x : ZMod Q => Q / m * m ≤ x.val).card = Q - Q / m * m := by
  rw [← Nat.card_Ico (Q / m * m) Q]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_Ico] at hn
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hn.2⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ZMod.val_cast_of_lt hn.2]
    exact hn.1

private theorem univIdentity_8 (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun x : ZMod Q => ¬ Q / m * m ≤ x.val ∧ (x.val : ZMod m) = c).card = Q / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have injRingHom : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hc : ((Finset.range (Q / m * m)).filter fun n => n ≡ c.val [MOD m]).card = Q / m := by
    have h0 := Nat.count_modEq_card (Q / m * m) hm c.val
    rw [Nat.count_eq_card_filter_range] at h0
    rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
    simp
  refine Eq.trans ?_ hc
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hx
    refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
    exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
  · intro a _ b _ h
    exact ZMod.val_injective Q h
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    have hnq : n < Q := lt_of_lt_of_le hn.1 injRingHom
    refine ⟨(n : ZMod Q), ?_, ZMod.val_cast_of_lt hnq⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le, ZMod.val_cast_of_lt hnq]
    exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩

private theorem univEqQ (Q m : ℕ) [NeZero Q] [NeZero m] (c : ZMod m) :
    (Finset.univ.filter fun p : ZMod Q × ZMod m => zMod_67 Q m p = c).card = Q := by
  classical
  have injRingHom : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hinImpl : ∀ a : ZMod Q, (∑ z : ZMod m, if zMod_67 Q m (a, z) = c then 1 else 0) =
      (if Q / m * m ≤ a.val then 1 else 0) +
        m * (if ¬ Q / m * m ≤ a.val ∧ (a.val : ZMod m) = c then 1 else 0) := by
    intro a
    by_cases hb : Q / m * m ≤ a.val
    · simp [zMod_67, hb]
    · by_cases hc : (a.val : ZMod m) = c
      · simp [zMod_67, hb, hc, ZMod.card]
      · simp [zMod_67, hb]
  simp_rw [hinImpl]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.card_filter, ← Finset.card_filter, univEqMul_3,
    univIdentity_8 Q m c]
  rw [Nat.mul_comm m (Q / m)]
  omega

private theorem zMod_261 (Q m : ℕ) [NeZero Q] [NeZero m] : SubmoduleCondition_3 (zMod_67 Q m) := by
  classical
  intro c
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, univEqQ, Fintype.card_prod, ZMod.card,
    ZMod.card]

private theorem toFunInvFun_6 {Γ Δ Γ' Δ' : Type} [Fintype Γ] [Fintype Δ] [Fintype Γ'] [Fintype Δ']
    {f : Γ → Δ} {g : Γ' → Δ'} (hf : SubmoduleCondition_3 f) (hg : SubmoduleCondition_3 g) : SubmoduleCondition_3 (Prod.map f g) := by
  intro c
  have e : {p // Prod.map f g p = c} ≃ {a // f a = c.1} × {b // g b = c.2} :=
    (Equiv.subtypeEquivRight (q := fun p : Γ × Γ' => f p.1 = c.1 ∧ g p.2 = c.2) fun _ => Prod.ext_iff).trans
      (Equiv.subtypeProdEquivProd (p := fun a => f a = c.1) (q := fun b => g b = c.2))
  rw [Nat.card_congr e, Nat.card_prod, Fintype.card_prod, Fintype.card_prod, ← hf c.1, ← hg c.2]
  ring

private theorem equivSubtypeEquivRightGt {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, SubmoduleCondition_3 (f α)) :
    SubmoduleCondition_3 (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {x : ∀ α, Γ α // (fun α => f α (x α)) = c} ≃ ∀ α, {a // f α a = c α} :=
    (Equiv.subtypeEquivRight (q := fun x : ∀ α, Γ α => ∀ α, f α (x α) = c α) fun _ => funext_iff).trans
      (Equiv.subtypePiEquivPi (p := fun α a => f α a = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
private theorem mulBoundInProof_338 {Q m : ℕ} [NeZero Q] [NeZero m] {V : MixedSampleSpace → ZMod Q} (hV : IsUniformLocal V) :
    eventProbability (fun o => Q / m * m ≤ (V o).val) ≤ (m : ℝ) / Q := by
  classical
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have injRingHom : Q / m * m ≤ Q := Nat.div_mul_le_self Q m
  have hrm : Q - Q / m * m < m := by
    have h1 : m * (Q / m) + Q % m = Q := Nat.div_add_mod Q m
    have h2 : Q % m < m := Nat.mod_lt _ hm
    rw [Nat.mul_comm] at h1
    omega
  rw [filterIdentityUnivGt hV (fun x : ZMod Q => Q / m * m ≤ x.val), ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
  have hc := univEqMul_3 Q m
  calc _ = ((Q - Q / m * m : ℕ) : ℝ) / Q := by
        congr 2
        convert hc
    _ ≤ (m : ℝ) / Q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg Q)
        exact_mod_cast hrm.le

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
private theorem powBoundInProof_59 {Q m : ℕ} [NeZero Q] [NeZero m] {V : MixedSampleSpace → ZMod Q} (hV : IsUniformLocal V) (Z : MixedSampleSpace → ZMod m) :
    eventProbability (fun o => zMod_67 Q m (V o, Z o) ≠ submoduleInProof_2 m (fun o' => ((V o').val : ℤ)) o) ≤ (m : ℝ) / Q := by
  have hsub : {o | zMod_67 Q m (V o, Z o) ≠ submoduleInProof_2 m (fun o' => ((V o').val : ℤ)) o} ⊆
      {o | Q / m * m ≤ (V o).val} := by
    intro o ho
    by_contra hb
    apply ho
    rw [zModIdentity_270 _ hb]
    simp [submoduleInProof_2]
  calc eventProbability (fun o => zMod_67 Q m (V o, Z o) ≠ submoduleInProof_2 m (fun o' => ((V o').val : ℤ)) o)
      = productUniformMeasure.real {o | zMod_67 Q m (V o, Z o) ≠ submoduleInProof_2 m (fun o' => ((V o').val : ℤ)) o} := rfl
    _ ≤ productUniformMeasure.real {o | Q / m * m ≤ (V o).val} := measureReal_mono hsub
    _ ≤ (m : ℝ) / Q := mulBoundInProof_338 hV

private theorem univFilter_3 (Q : ℕ) [NeZero Q] (x : ℕ) :
    (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ x := by
  calc (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x).card ≤ (Finset.range x).card := by
        refine Finset.card_le_card_of_injOn (fun a => Q - 1 - a.val) ?_ ?_
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
          have := ZMod.val_lt a
          simp only [Finset.coe_range, Set.mem_Iio]
          omega
        · intro a _ b _ h
          have ha := ZMod.val_lt a
          have hb := ZMod.val_lt b
          simp only at h
          exact ZMod.val_injective Q (by omega)
    _ = x := Finset.card_range x

private theorem zModLeMul_6 (q : ℕ) [NeZero q] : (∑ x : ZMod q, x.val) * 2 ≤ q * q := by
  have himgImpl : Finset.univ.image (fun x : ZMod q => x.val) = Finset.range q := by
    ext n
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      exact ZMod.val_lt x
    · intro h
      exact ⟨(n : ZMod q), ZMod.val_cast_of_lt h⟩
  have hs : (∑ x : ZMod q, x.val) = ∑ n ∈ Finset.range q, n := by
    rw [← himgImpl, Finset.sum_image fun a _ b _ h => ZMod.val_injective q h]
  rw [hs, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left q (Nat.sub_le q 1)

open ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory in
private theorem addBound_128 {Q q : ℕ} [NeZero Q] [NeZero q] {V : MixedSampleSpace → ZMod Q × ZMod q} (hV : IsUniformLocal V) :
    eventProbability (fun o => Q ≤ (V o).1.val + (V o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  classical
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card * 2 ≤ q * q := by
    have hsplit : (Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card =
        ∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc (∑ x : ZMod q, (Finset.univ.filter fun a : ZMod Q => Q ≤ a.val + x.val).card) * 2
        ≤ (∑ x : ZMod q, x.val) * 2 :=
          Nat.mul_le_mul_right 2 (Finset.sum_le_sum fun x _ => univFilter_3 Q x.val)
      _ ≤ q * q := zModLeMul_6 q
  rw [filterIdentityUnivGt hV (fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val), ContinuousDifferentiableCondition.degreeOfEqMinpoly, Fintype.card_prod,
    ZMod.card, ZMod.card]
  have hc : ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast hcard
  calc _ = ((Finset.univ.filter fun p : ZMod Q × ZMod q => Q ≤ p.1.val + p.2.val).card : ℝ) /
        ((Q : ℝ) * q) := by
        congr 1
        · congr 1
          convert rfl
        · push_cast; ring
    _ ≤ (q : ℝ) / (2 * Q) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith

private theorem zModEqAdd_15 {Q q : ℕ} [NeZero Q] (a : ZMod Q) (x : ZMod q) (h : a.val + x.val < Q) :
    (a + (x.val : ZMod Q)).val = a.val + x.val := by
  rw [ZMod.val_add, ZMod.val_cast_of_lt (by omega), Nat.mod_eq_of_lt h]

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

theorem zModLeAdd_2 (m : ℕ) [NeZero m] {A : MixedSampleSpace → ∀ α, ZMod (Q α)} {X : MixedSampleSpace → ∀ α, ZMod (q α)}
    (h : IsUniformLocal fun o => (A o, X o)) :
    IsUniformLocal (fun o => zMod_2 (A o) (X o)) ∧ ∃ ContainsSpecialLinearCharZero SubmonoidSubmoduleCondition : MixedSampleSpace → σ → ZMod m, IsUniformLocal (fun o => (ContainsSpecialLinearCharZero o, SubmonoidSubmoduleCondition o)) ∧
      (∀ α, eventProbability (fun o => ContainsSpecialLinearCharZero o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α) ∧
      (∀ α, eventProbability (fun o => SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α) ∧
      ∀ α, eventProbability (fun o => ContainsSpecialLinearCharZero o α + SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((zMod_2 (A o') (X o') α).val : ℤ)) o) ≤
        (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) := by
  classical
  obtain ⟨hA, hX, modInProof⟩ := indepIff.1 h
  refine ⟨?_, ?_⟩
  · let e : (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) ≃ (∀ α, ZMod (Q α)) × (∀ α, ZMod (q α)) :=
      { toFun := fun p => (zMod_2 p.1 p.2, p.2)
        invFun := fun p => (fun α => p.1 α - ((p.2 α).val : ZMod (Q α)), p.2)
        left_inv := fun p => Prod.ext (funext fun α => by simp [zMod_2]) rfl
        right_inv := fun p => Prod.ext (funext fun α => by simp [zMod_2]) rfl }
    have h2 : IsUniformLocal (pairVariables (fun o => zMod_2 (A o) (X o)) X) := ExportDependsOnTheory.submoduleIndep h e
    exact ExportDependsOnTheory.submoduleSubmoduleHA h2
  · obtain ⟨Z, hZImpl, hZMod_29⟩ := isRatLeSqrt ((σ → ZMod m) × (σ → ZMod m)) h.1
    let ContainsSpecialLinearCharZero : MixedSampleSpace → σ → ZMod m := fun o α => zMod_67 (Q α) m (A o α, (Z o).1 α)
    let SubmonoidSubmoduleCondition : MixedSampleSpace → σ → ZMod m := fun o α => zMod_67 (q α) m (X o α, (Z o).2 α)
    have hW : IsUniformLocal (pairVariables (fun o => (A o, X o)) Z) := indepIff.2 ⟨h, hZImpl, hZMod_29.symm⟩
    let e : ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) × ((σ → ZMod m) × (σ → ZMod m)) ≃
        (∀ α, ZMod (Q α) × ZMod m) × (∀ α, ZMod (q α) × ZMod m) :=
      { toFun := fun p => ((fun α => (p.1.1 α, p.2.1 α)), fun α => (p.1.2 α, p.2.2 α))
        invFun := fun r => (((fun α => (r.1 α).1), fun α => (r.2 α).1),
          ((fun α => (r.1 α).2), fun α => (r.2 α).2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hV := ExportDependsOnTheory.submoduleIndep hW e
    have hB : SubmoduleCondition_3 (Prod.map (fun (x : ∀ α, ZMod (Q α) × ZMod m) α => zMod_67 (Q α) m (x α))
        (fun (x : ∀ α, ZMod (q α) × ZMod m) α => zMod_67 (q α) m (x α))) :=
      toFunInvFun_6 (equivSubtypeEquivRightGt fun α => zMod_261 (Q α) m)
        (equivSubtypeEquivRightGt fun α => zMod_261 (q α) m)
    have hE : IsUniformLocal (fun o => (ContainsSpecialLinearCharZero o, SubmonoidSubmoduleCondition o)) := hV.comp hB
    have hPowEqDrop : ∀ α, IsUniformLocal fun o => A o α := ((iffCardSubmoduleIndep (E := fun α o => A o α)).1 hA).1
    have hHyx_2 : ∀ α, IsUniformLocal fun o => X o α := ((iffCardSubmoduleIndep (E := fun α o => X o α)).1 hX).1
    have hEAImpl : ∀ α, eventProbability (fun o => ContainsSpecialLinearCharZero o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o) ≤ (m : ℝ) / Q α :=
      fun α => powBoundInProof_59 (V := fun o => A o α) (hPowEqDrop α) (fun o => (Z o).1 α)
    have hEX : ∀ α, eventProbability (fun o => SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o) ≤ (m : ℝ) / q α :=
      fun α => powBoundInProof_59 (V := fun o => X o α) (hHyx_2 α) (fun o => (Z o).2 α)
    refine ⟨ContainsSpecialLinearCharZero, SubmonoidSubmoduleCondition, hE, hEAImpl, hEX, fun α => ?_⟩
    have overIndep_2 : Indep (fun o => A o α) (fun o => X o α) :=
      modInProof.mono (ExportDependsOnTheory.dependsOnGt A fun a => a α) (ExportDependsOnTheory.dependsOnGt X fun x => x α)
    have hP : IsUniformLocal (pairVariables (fun o => A o α) (fun o => X o α)) := indepIff.2 ⟨hPowEqDrop α, hHyx_2 α, overIndep_2⟩
    have hsub : {o | ContainsSpecialLinearCharZero o α + SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((zMod_2 (A o') (X o') α).val : ℤ)) o} ⊆
        ({o | ContainsSpecialLinearCharZero o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val} := by
      intro o ho
      by_contra hc
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, not_le] at hc
      obtain ⟨⟨h1, h2⟩, h3⟩ := hc
      apply ho
      rw [h1, h2]
      simp only [submoduleInProof_2, zMod_2]
      rw [zModEqAdd_15 _ _ h3]
      push_cast
      rfl
    calc eventProbability (fun o => ContainsSpecialLinearCharZero o α + SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((zMod_2 (A o') (X o') α).val : ℤ)) o)
        = productUniformMeasure.real {o | ContainsSpecialLinearCharZero o α + SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((zMod_2 (A o') (X o') α).val : ℤ)) o} := rfl
      _ ≤ productUniformMeasure.real (({o | ContainsSpecialLinearCharZero o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o}) ∪
          {o | Q α ≤ (A o α).val + (X o α).val}) := measureReal_mono hsub
      _ ≤ productUniformMeasure.real ({o | ContainsSpecialLinearCharZero o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o} ∪
          {o | SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o}) +
          productUniformMeasure.real {o | Q α ≤ (A o α).val + (X o α).val} := measureReal_union_le _ _
      _ ≤ productUniformMeasure.real {o | ContainsSpecialLinearCharZero o α ≠ submoduleInProof_2 m (fun o' => ((A o' α).val : ℤ)) o} +
          productUniformMeasure.real {o | SubmonoidSubmoduleCondition o α ≠ submoduleInProof_2 m (fun o' => ((X o' α).val : ℤ)) o} +
          productUniformMeasure.real {o | Q α ≤ (A o α).val + (X o α).val} := by
        gcongr
        exact measureReal_union_le _ _
      _ ≤ (m : ℝ) / Q α + (m : ℝ) / q α + (q α : ℝ) / (2 * Q α) :=
        add_le_add (add_le_add (hEAImpl α) (hEX α)) (addBound_128 hP)

end ArtinLSeries.FullImpl.SubtypeProdEquivProdMulModLeftTheory
