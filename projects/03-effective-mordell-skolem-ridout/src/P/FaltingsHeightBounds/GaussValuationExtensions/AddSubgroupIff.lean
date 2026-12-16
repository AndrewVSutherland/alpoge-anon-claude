module
public import P.FaltingsHeightBounds.GaussValuationExtensions.ArithmeticAbelianHeightsCondition
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace Arithmetic.AbelianHeights.Dual
namespace AddSubgroupAddGtFaithfulRelIndexData
variable {E H : Type} [Field E] [Algebra AlgebraicClosureCarrier E] [AddCommGroup H] (Θ : AddSubgroupAddGtFaithfulRelIndexData E H)

private theorem constAlgEquivEq {l m : H} (hm : m ∈ Θ.H₀) : Θ.t l (Θ.r m) = Θ.r m := by
  obtain ⟨a, ha⟩ := Θ.const m hm
  rw [← ha, AlgEquiv.commutes]

private theorem algebraMapIdentity_69 (l m : H) :
    ∃ c : AlgebraicClosureCarrierˣ, l ∈ Θ.H₀ → Θ.t l (Θ.r m) = algebraMap AlgebraicClosureCarrier E c * Θ.r m := by
  by_cases hl : l ∈ Θ.H₀
  · obtain ⟨a, ha⟩ := Θ.const l hl
    obtain ⟨c, hc⟩ := Θ.hAddEqMul_3 m l
    obtain ⟨c', hc'⟩ := Θ.hAddEqMul_3 l m
    have ha0 : a ≠ 0 := by rintro rfl; exact Θ.valueNeZero_51 l (by simp [← ha])
    have hc0 : c ≠ 0 := by rintro rfl; exact Θ.valueNeZero_51 (m + l) (by simp [hc])
    have hValueNonneg_36 : c' ≠ 0 := by rintro rfl; exact Θ.valueNeZero_51 (l + m) (by simp [hc'])
    refine ⟨Units.mk0 (c' / c) (div_ne_zero hValueNonneg_36 hc0), fun _ => ?_⟩
    rw [add_comm, hc', ← ha, AlgEquiv.commutes] at hc
    simp only [Algebra.smul_def] at hc
    have hA : algebraMap AlgebraicClosureCarrier E a ≠ 0 := (map_ne_zero _).2 ha0
    have hC : algebraMap AlgebraicClosureCarrier E c ≠ 0 := (map_ne_zero _).2 hc0
    rw [Units.val_mk0, map_div₀, div_mul_eq_mul_div, eq_div_iff hC]
    apply mul_left_cancel₀ hA
    linear_combination -hc
  · exact ⟨1, fun h => absurd h hl⟩

private def conjIdentity (l m : H) : AlgebraicClosureCarrierˣ := (Θ.algebraMapIdentity_69 l m).choose

private theorem algebraMapIdentity_372 {l : H} (hl : l ∈ Θ.H₀) (m : H) :
    Θ.t l (Θ.r m) = algebraMap AlgebraicClosureCarrier E (Θ.conjIdentity l m) * Θ.r m :=
  (Θ.algebraMapIdentity_69 l m).choose_spec hl

private theorem conjIdentityEqInl {l m : H} (hl : l ∈ Θ.H₀) {c : AlgebraicClosureCarrier}
    (h : Θ.t l (Θ.r m) = algebraMap AlgebraicClosureCarrier E c * Θ.r m) : (Θ.conjIdentity l m : AlgebraicClosureCarrier) = c := by
  rw [Θ.algebraMapIdentity_372 hl] at h
  exact (algebraMap AlgebraicClosureCarrier E).injective (mul_right_cancel₀ (Θ.valueNeZero_51 m) h)

private theorem conjIdentityIff {l m : H} (hl : l ∈ Θ.H₀) :
    Θ.conjIdentity l m = 1 ↔ Θ.t l (Θ.r m) = Θ.r m := by
  constructor
  · intro h; rw [Θ.algebraMapIdentity_372 hl, h, Units.val_one, map_one, one_mul]
  · intro h; exact Units.val_eq_one.1 (Θ.conjIdentityEqInl hl (by rw [map_one, one_mul, h]))

private theorem conjIdentityIdentity_17 {l l' : H} (hl : l ∈ Θ.H₀) (hl' : l' ∈ Θ.H₀) (m : H) :
    Θ.conjIdentity (l + l') m = Θ.conjIdentity l m * Θ.conjIdentity l' m := by
  refine Units.ext (Θ.conjIdentityEqInl (add_mem hl hl') ?_)
  rw [Θ.addGt_5, Θ.algebraMapIdentity_372 hl', map_mul, AlgEquiv.commutes, Θ.algebraMapIdentity_372 hl]
  simp only [Units.val_mul, map_mul]
  ring

private theorem conjIdentityIdentity_21 {l : H} (hl : l ∈ Θ.H₀) (m m' : H) :
    Θ.conjIdentity l (m + m') = Θ.conjIdentity l m * Θ.conjIdentity l m' := by
  obtain ⟨c, hc⟩ := Θ.hAddEqMul_3 m m'
  refine Units.ext (Θ.conjIdentityEqInl hl ?_)
  have hcomm : Θ.t l (Θ.t m' (Θ.r m)) = Θ.t m' (Θ.t l (Θ.r m)) := by
    rw [← Θ.addGt_5, ← Θ.addGt_5, add_comm]
  rw [hc, Algebra.smul_def, map_mul, map_mul, AlgEquiv.commutes, hcomm, Θ.algebraMapIdentity_372 hl m, Θ.algebraMapIdentity_372 hl m',
    map_mul, AlgEquiv.commutes]
  simp only [Units.val_mul, map_mul]
  ring

private theorem conjIdentityIdentity_9 {l : H} (hl : l ∈ Θ.H₀) (m : H) (n : ℕ) :
    Θ.conjIdentity (n • l) m = Θ.conjIdentity l m ^ n := by
  induction n with
  | zero =>
    rw [zero_smul, pow_zero, Θ.conjIdentityIff Θ.H₀.zero_mem]
    have h0 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.addGt_5, add_zero])
    exact h0 _
  | succ n ih => rw [succ_nsmul, Θ.conjIdentityIdentity_17 (nsmul_mem hl n) hl, ih, pow_succ]

private def addSubgroupInProof_49 (G : AddSubgroup H) (hG : G ≤ Θ.H₀) : AddSubgroup H where
  carrier := {m | ∀ l ∈ G, Θ.t l (Θ.r m) = Θ.r m}
  zero_mem' := fun _ _ => Θ.constAlgEquivEq Θ.H₀.zero_mem
  add_mem' := fun {m m'} hm hm' l hl => by
    have h1 := (Θ.conjIdentityIff (hG hl)).2 (hm l hl)
    have h2 := (Θ.conjIdentityIff (hG hl)).2 (hm' l hl)
    exact (Θ.conjIdentityIff (hG hl)).1 (by rw [Θ.conjIdentityIdentity_21 (hG hl), h1, h2, one_mul])
  neg_mem' := fun {m} hm l hl => by
    have h1 := (Θ.conjIdentityIff (hG hl)).2 (hm l hl)
    have h0 : Θ.conjIdentity l (-m) * Θ.conjIdentity l m = 1 := by
      rw [← Θ.conjIdentityIdentity_21 (hG hl), neg_add_cancel, Θ.conjIdentityIff (hG hl)]
      exact Θ.constAlgEquivEq Θ.H₀.zero_mem
    exact (Θ.conjIdentityIff (hG hl)).1 (by rwa [h1, mul_one] at h0)

private def depInProof_26 (m : H) : Multiplicative Θ.H₀ →* AlgebraicClosureCarrierˣ :=
  MonoidHom.mk' (fun l : Multiplicative Θ.H₀ => Θ.conjIdentity ((Multiplicative.toAdd l : Θ.H₀) : H) m)
    (fun a b => Θ.conjIdentityIdentity_17 (Multiplicative.toAdd a).2 (Multiplicative.toAdd b).2 m)

private def additiveMultiplicativeInProof : H →+ Additive (Multiplicative Θ.H₀ →* AlgebraicClosureCarrierˣ) :=
  AddMonoidHom.mk' (fun m => Additive.ofMul (Θ.depInProof_26 m)) fun m m' =>
    congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      Θ.conjIdentityIdentity_21 (Multiplicative.toAdd l).2 m m')

private def multiplicativeInProof_8 (l : Θ.H₀) : Multiplicative H →* AlgebraicClosureCarrierˣ :=
  MonoidHom.mk' (fun m => Θ.conjIdentity l (Multiplicative.toAdd m)) (fun a b => Θ.conjIdentityIdentity_21 l.2 _ _)

private theorem kerIff_3 (m : H) : m ∈ Θ.additiveMultiplicativeInProof.ker ↔ m ∈ Θ.H₀ := by
  rw [AddMonoidHom.mem_ker]
  constructor
  · intro h
    refine Θ.right m fun l hl => (Θ.conjIdentityIff hl).1 ?_
    exact congrArg (fun f : Additive (Multiplicative Θ.H₀ →* AlgebraicClosureCarrierˣ) =>
      (Additive.toMul f) (Multiplicative.ofAdd (⟨l, hl⟩ : Θ.H₀))) h
  · intro hm
    exact congrArg Additive.ofMul (MonoidHom.ext fun l : Multiplicative Θ.H₀ =>
      (Θ.conjIdentityIff (Multiplicative.toAdd l).2).2 (Θ.constAlgEquivEq hm))

private theorem cardIdentity_154 (A : Type) [CommGroup A] [Finite A] :
    Nat.card (A →* AlgebraicClosureCarrierˣ) = Nat.card A := by
  haveI : NeZero (Monoid.exponent A : AlgebraicClosureCarrier) := ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity A AlgebraicClosureCarrier

private theorem cardIdentity_159 [Finite H] :
    Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ ∧ Function.Surjective Θ.additiveMultiplicativeInProof := by
  have hD : Nat.card (Additive (Multiplicative Θ.H₀ →* AlgebraicClosureCarrierˣ)) = Nat.card Θ.H₀ := by
    rw [Nat.card_congr Additive.toMul, cardIdentity_154, Nat.card_congr Multiplicative.toAdd]
  have hBMembershipEqLtOfLtOfLe : 0 < Nat.card Θ.H₀ := Nat.card_pos
  haveI : Finite (Additive (Multiplicative Θ.H₀ →* AlgebraicClosureCarrierˣ)) :=
    Nat.finite_of_card_ne_zero (by rw [hD]; exact hBMembershipEqLtOfLtOfLe.ne')
  have hkerImpl : Θ.additiveMultiplicativeInProof.ker = Θ.H₀ := AddSubgroup.ext Θ.kerIff_3
  have hH : Nat.card Θ.H₀ * Θ.H₀.index = Nat.card H := Θ.H₀.card_mul_index
  have hupImpl : Θ.H₀.index ≤ Nat.card Θ.H₀ := by
    have hk := AddSubgroup.index_ker Θ.additiveMultiplicativeInProof
    rw [hkerImpl] at hk
    rw [hk, ← hD]
    exact Nat.card_le_card_of_injective (fun x => x.1) Subtype.val_injective
  have hlowImpl : Nat.card Θ.H₀ ≤ Θ.H₀.index := by
    let K : Subgroup (Multiplicative H) := AddSubgroup.toSubgroup Θ.H₀
    haveI : NeZero (Monoid.exponent (Multiplicative H) : AlgebraicClosureCarrier) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    haveI : Finite (Multiplicative H →* AlgebraicClosureCarrierˣ) := Nat.finite_of_card_ne_zero (by
      rw [cardIdentity_154]; exact Nat.card_pos.ne')
    have hK : Nat.card (MonoidHom.domRestrictHom K AlgebraicClosureCarrierˣ).ker = Θ.H₀.index := by
      rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    have hmem : ∀ l : Θ.H₀, Θ.multiplicativeInProof_8 l ∈ (MonoidHom.domRestrictHom K AlgebraicClosureCarrierˣ).ker := fun l =>
      MonoidHom.mem_ker.2 (MonoidHom.ext fun x =>
        (Θ.conjIdentityIff l.2).2 (Θ.constAlgEquivEq x.2))
    have hinj : Function.Injective fun l : Θ.H₀ =>
        (⟨Θ.multiplicativeInProof_8 l, hmem l⟩ : (MonoidHom.domRestrictHom K AlgebraicClosureCarrierˣ).ker) := by
      intro l l' h
      have h' : ∀ m, Θ.conjIdentity l m = Θ.conjIdentity l' m := fun m =>
        DFunLike.congr_fun (congrArg Subtype.val h) (Multiplicative.ofAdd m)
      have hd : (l : H) - l' ∈ Θ.H₀ := sub_mem l.2 l'.2
      refine Subtype.ext (sub_eq_zero.1 (Θ.left _ hd fun m => (Θ.conjIdentityIff hd).1 ?_))
      have := Θ.conjIdentityIdentity_17 hd l'.2 m
      rw [sub_add_cancel, h' m] at this
      exact mul_eq_right.1 this.symm
    rw [← hK]
    exact Nat.card_le_card_of_injective _ hinj
  have hidx : Θ.H₀.index = Nat.card Θ.H₀ := le_antisymm hupImpl hlowImpl
  have hcard : Nat.card H = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by rw [← hH, hidx]
  refine ⟨hcard, AddMonoidHom.surjective_of_card_ker_le_div _ ?_⟩
  rw [hkerImpl, hcard, hD, Nat.mul_div_cancel _ hBMembershipEqLtOfLtOfLe]

private theorem cardIdentity_176 {G K : AddSubgroup H} (h : G ≤ K) :
    Nat.card G * G.relIndex K = Nat.card K := by
  rw [← Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe h).toEquiv]
  exact (G.addSubgroupOf K).card_mul_index

private theorem cardEqRelIndex [Finite H] {G G' : AddSubgroup H} (h : Θ.RelIndexCondition_6 G G') :
    Nat.card G' = G.relIndex Θ.H₀ ^ 2 * Nat.card G := by
  obtain ⟨hsq, hsurj⟩ := Θ.cardIdentity_159
  let subgroupZMod : Subgroup (Multiplicative Θ.H₀) := AddSubgroup.toSubgroup (G.addSubgroupOf Θ.H₀)
  haveI : NeZero (Monoid.exponent (Multiplicative Θ.H₀) : AlgebraicClosureCarrier) :=
    ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
  haveI : Finite (Multiplicative Θ.H₀ →* AlgebraicClosureCarrierˣ) := Nat.finite_of_card_ne_zero (by
    rw [cardIdentity_154]; exact Nat.card_pos.ne')
  let S := (MonoidHom.domRestrictHom subgroupZMod AlgebraicClosureCarrierˣ).ker
  have hG' : G' = (Subgroup.toAddSubgroup S).comap Θ.additiveMultiplicativeInProof := by
    ext m
    rw [h.2 m, AddSubgroup.mem_comap, Additive.mem_toAddSubgroup, MonoidHom.mem_ker]
    constructor
    · intro hm
      exact MonoidHom.ext fun x => (Θ.conjIdentityIff (Multiplicative.toAdd (x : Multiplicative Θ.H₀)).2).2
        (hm _ x.2)
    · intro hm l hl
      exact (Θ.conjIdentityIff (h.1 hl)).1
        (DFunLike.congr_fun hm ⟨Multiplicative.ofAdd ⟨l, h.1 hl⟩, hl⟩)
  have hS : Nat.card S = G.relIndex Θ.H₀ := by
    rw [CommGroup.card_domRestrictHom_ker, ← Subgroup.index_eq_card, AddSubgroup.index_toSubgroup]
    rfl
  have e₁ : G.relIndex Θ.H₀ * S.index = Nat.card Θ.H₀ := by
    rw [← hS, S.card_mul_index, cardIdentity_154, Nat.card_congr Multiplicative.toAdd]
  have e₂ : Nat.card G' * S.index = Nat.card Θ.H₀ * Nat.card Θ.H₀ := by
    rw [← hsq, ← G'.card_mul_index, hG', AddSubgroup.index_comap_of_surjective _ hsurj,
      Subgroup.index_toAddSubgroup]
  have e₃ := cardIdentity_176 h.1
  have hj : 0 < S.index := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, mul_zero] at e₁; exact Nat.card_pos.ne' e₁.symm
  apply Nat.eq_of_mul_eq_mul_right hj
  rw [e₂]
  nth_rw 1 [← e₃]
  rw [← e₁]
  ring

public theorem addSubgroupIff_13 : ArithmeticAbelianHeightsCondition_375 := by
  intro E H _ _ _ _ Θ
  refine ⟨fun G hG => ⟨Θ.addSubgroupInProof_49 G hG, hG, fun m => Iff.rfl⟩,
    ⟨le_rfl, fun m => ⟨fun hm l _ => Θ.constAlgEquivEq hm, Θ.right m⟩⟩,
    fun G G' h => ⟨fun m hm => (h.2 m).2 fun l _ => Θ.constAlgEquivEq hm, Θ.cardEqRelIndex h⟩, ?_⟩
  intro G₀ G₁ G₀' hScIdentity l hG₀ hG₁ hle hl hidx
  have hsub : hScIdentity ≤ G₀' := fun m hm => (hG₀.2 m).2 fun a ha => (hG₁.2 m).1 hm a (hle ha)
  have hIdealEqBy_13 : hScIdentity.relIndex G₀' = l := by
    have c₀ := Θ.cardEqRelIndex hG₀
    have c₁ := Θ.cardEqRelIndex hG₁
    have e₁ := AddSubgroup.relIndex_mul_relIndex G₀ G₁ Θ.H₀ hle hG₁.1
    have e₂ := cardIdentity_176 hle
    have e₃ := cardIdentity_176 hsub
    have hpos : 0 < Nat.card hScIdentity := Nat.card_pos
    rw [hidx] at e₁ e₂
    apply Nat.eq_of_mul_eq_mul_left hpos
    rw [e₃, c₀, c₁, ← e₁, ← e₂]
    ring
  refine ⟨hsub, hIdealEqBy_13, ?_⟩
  have hnle : ¬ G₀' ≤ hScIdentity := fun h' =>
    hl.one_lt.ne' (by rw [← hIdealEqBy_13]; exact AddSubgroup.relIndex_eq_one.2 h')
  obtain ⟨b, hb₀, hb₁⟩ := SetLike.not_le_iff_exists.1 hnle
  have hNeInProof : ¬ ∀ a ∈ G₁, Θ.t a (Θ.r b) = Θ.r b := fun h' => hb₁ ((hG₁.2 b).2 h')
  push_neg at hNeInProof
  obtain ⟨a, ha, hab⟩ := hNeInProof
  have haHImpl : a ∈ Θ.H₀ := hG₁.1 ha
  refine ⟨a, ha, b, hb₀, Θ.conjIdentity a b, ?_, by rw [Algebra.smul_def]; exact Θ.algebraMapIdentity_372 haHImpl b⟩
  rw [IsPrimitiveRoot.coe_units_iff, IsPrimitiveRoot.iff_orderOf]
  haveI := Fact.mk hl
  refine orderOf_eq_prime ?_ fun h1 => hab ((Θ.conjIdentityIff haHImpl).1 h1)
  have hmem : l • a ∈ G₀ := by
    have hi : (G₀.addSubgroupOf G₁).index = l := hidx
    have := AddSubgroup.nsmul_index_mem (G₀.addSubgroupOf G₁) ⟨a, ha⟩
    rw [hi] at this
    simpa using AddSubgroup.mem_addSubgroupOf.1 this
  rw [← Θ.conjIdentityIdentity_9 haHImpl]
  exact (Θ.conjIdentityIff (nsmul_mem haHImpl l)).2 ((hG₀.2 b).1 hb₀ _ hmem)

end AddSubgroupAddGtFaithfulRelIndexData
end Arithmetic.AbelianHeights.Dual
