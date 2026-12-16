module
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.PiFinsetIco

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
open Classical
namespace ZeroFreeHalfPlane.Field
namespace EquivFunApplyExtElemTheory

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

def reprInProof_4 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) {q MvPolynomialIsHomogeneousCondition_2 : ℕ} (x : expIdentity D q) (y : expIdentity D MvPolynomialIsHomogeneousCondition_2) : 𝓞 L :=
  lieLeNorm b x - π * lieLeNorm b y

def famBox_2 (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω : ℕ) {q MvPolynomialIsHomogeneousCondition_2 : ℕ} (x : expIdentity D q)
    (y : expIdentity D MvPolynomialIsHomogeneousCondition_2) : (D → ℤ) × (𝓞 L ⧸ 𝔫) :=
  (fun j => b.repr (reprInProof_4 b π x y) j / Ω, Ideal.Quotient.mk 𝔫 (reprInProof_4 b π x y))

def IdealQuotientCondition (b : Module.Basis D ℤ (𝓞 L)) (π : 𝓞 L) (𝔫 : Ideal (𝓞 L)) (Ω MvPolynomialIsHomogeneousCondition_2 t : ℕ) {q : ℕ} (x : expIdentity D q)
    (l : (D → ℤ) × (𝓞 L ⧸ 𝔫)) : Prop :=
  (∀ z : 𝓞 L, Ideal.Quotient.mk 𝔫 z = l.2 → lieLeNorm b x - z ∈ Ideal.span {π}) ∧
    ∀ z w : 𝓞 L, (∀ j, (Ω : ℤ) * l.1 j - t ≤ b.repr z j ∧ b.repr z j < (Ω : ℤ) * l.1 j + Ω + t) →
      lieLeNorm b x - z = π * w → ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < MvPolynomialIsHomogeneousCondition_2

namespace EdivEmodUniqueFilterNotTheory

theorem reprIff_3 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (v : D → ℤ) (Ω : ℕ) (z : O) :
    z ∈ piFinsetIco_2 b v Ω ↔ ∀ j, v j ≤ b.repr z j ∧ b.repr z j < v j + Ω := by
  unfold piFinsetIco_2
  simp only [Finset.mem_map, Fintype.mem_piFinset, Finset.mem_Ico, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨f, hf, rfl⟩ j
    have h : b.repr (b.equivFun.symm f) j = f j := by
      rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
    rw [h]
    exact hf j
  · intro h
    refine ⟨b.equivFun z, fun j => ?_, b.equivFun.symm_apply_apply z⟩
    rw [Module.Basis.equivFun_apply]
    exact h j

theorem addIff_33 {r v Ω : ℤ} (mvPowerSeriesPderiv : 0 < Ω) : r / Ω = v ↔ Ω * v ≤ r ∧ r < Ω * v + Ω := by
  constructor
  · rintro rfl
    obtain ⟨h1, h2, h3⟩ := (Int.ediv_emod_unique (a := r) (q := r / Ω) (r := r % Ω) mvPowerSeriesPderiv).mp ⟨rfl, rfl⟩
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    have hr : r = (r - Ω * v) + v * Ω := by ring
    rw [hr, Int.add_mul_ediv_right _ _ mvPowerSeriesPderiv.ne', Int.ediv_eq_zero_of_lt (by linarith) (by linarith), zero_add]

theorem reprNatAbs {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (j : D) :
    |((b.repr u j : ℤ) : ℝ)| ≤ univSup_2 b u := by
  have h : (b.repr u j).natAbs ≤ univSup_2 b u :=
    Finset.le_sup (f := fun j => (b.repr u j).natAbs) (Finset.mem_univ j)
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact_mod_cast h

theorem nBound_36 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) (u : O) (n : ℕ)
    (h : ∀ j, |b.repr u j| ≤ n) : univSup_2 b u ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  have hj := h j
  rw [Int.abs_eq_natAbs] at hj
  exact_mod_cast hj

theorem wIdentity_61 {O : Type} [CommRing O] (b : Module.Basis D ℤ O) {MvPolynomialIsHomogeneousCondition_2 : ℕ} [NeZero MvPolynomialIsHomogeneousCondition_2] (w : O)
    (h : ∀ j, 0 ≤ b.repr w j ∧ b.repr w j < MvPolynomialIsHomogeneousCondition_2) : lieLeNorm b (expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 w) = w := by
  refine b.ext_elem fun j => ?_
  rw [reprIdentity]
  simp only [expIdentity_2]
  rw [ZMod.val_intCast]
  exact Int.emod_eq_of_lt (h j).1 (h j).2

theorem univFilter_30 {MvPolynomialIsHomogeneousCondition_2 : ℕ} [NeZero MvPolynomialIsHomogeneousCondition_2] (j : D) (S : Finset (ZMod MvPolynomialIsHomogeneousCondition_2)) :
    (Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => y j ∈ S).card * MvPolynomialIsHomogeneousCondition_2 = S.card * MvPolynomialIsHomogeneousCondition_2 ^ Fintype.card D := by
  have e : (Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => y j ∈ S) =
      Fintype.piFinset (Function.update (fun _ : D => (Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2))) j S) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h k
      rw [Function.update_apply]
      split_ifs with hk
      · subst hk
        exact h
      · exact Finset.mem_univ _
    · intro h
      simpa using h j
  have h2 : ∀ k, (Function.update (fun _ : D => (Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2))) j S k).card =
      if k = j then S.card else MvPolynomialIsHomogeneousCondition_2 := by
    intro k
    rw [Function.update_apply]
    split_ifs
    · rfl
    · rw [Finset.card_univ, ZMod.card]
  rw [e, Fintype.card_piFinset, Finset.prod_congr rfl (fun k _ => h2 k), Finset.prod_ite,
    Finset.prod_const, Finset.prod_const]
  have hf1 : (Finset.univ.filter fun k : D => k = j) = {j} := by
    ext k
    simp
  have hf2 : (Finset.univ.filter fun k : D => ¬ k = j).card = Fintype.card D - 1 := by
    rw [Finset.filter_not, hf1, Finset.card_sdiff_of_subset (by simp), Finset.card_univ, Finset.card_singleton]
  rw [hf1, hf2, Finset.card_singleton, pow_one]
  have hd : 0 < Fintype.card D := Fintype.card_pos_iff.mpr ⟨j⟩
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hd]

theorem univLeAdd_6 (MvPolynomialIsHomogeneousCondition_2 : ℕ) [NeZero MvPolynomialIsHomogeneousCondition_2] {r : ℝ} (hr : 0 ≤ r) :
    (((Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2)).filter fun k => (k.val : ℝ) < r ∨ (MvPolynomialIsHomogeneousCondition_2 : ℝ) - r ≤ k.val).card : ℝ) ≤
      2 * r + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈r⌉₊ := ⟨_, rfl⟩
  have hm1 : (m : ℝ) < r + 1 := hm ▸ Nat.ceil_lt_add_one hr
  have hm2Impl : r ≤ (m : ℝ) := hm ▸ Nat.le_ceil r
  have hsub : ((Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2)).filter
      fun k => (k.val : ℝ) < r ∨ (MvPolynomialIsHomogeneousCondition_2 : ℝ) - r ≤ k.val).image ZMod.val ⊆
      Finset.range m ∪ Finset.Ico (MvPolynomialIsHomogeneousCondition_2 - m) MvPolynomialIsHomogeneousCondition_2 := by
    intro n hn
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hn
    obtain ⟨k, hk, rfl⟩ := hn
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    have hkv := ZMod.val_lt k
    rcases hk with h | h
    · left
      have : (k.val : ℝ) < m := lt_of_lt_of_le h hm2Impl
      exact_mod_cast this
    · right
      have h' : (MvPolynomialIsHomogeneousCondition_2 : ℝ) ≤ k.val + m := by linarith
      have h'' : MvPolynomialIsHomogeneousCondition_2 ≤ k.val + m := by exact_mod_cast h'
      omega
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (ZMod.val_injective MvPolynomialIsHomogeneousCondition_2)] at h1
  have h2 := Finset.card_union_le (Finset.range m) (Finset.Ico (MvPolynomialIsHomogeneousCondition_2 - m) MvPolynomialIsHomogeneousCondition_2)
  rw [Finset.card_range, Nat.card_Ico] at h2
  have h3 : ((Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2)).filter
      fun k => (k.val : ℝ) < r ∨ (MvPolynomialIsHomogeneousCondition_2 : ℝ) - r ≤ k.val).card ≤ 2 * m := by omega
  have h4 : (((Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2)).filter
      fun k => (k.val : ℝ) < r ∨ (MvPolynomialIsHomogeneousCondition_2 : ℝ) - r ≤ k.val).card : ℝ) ≤ 2 * m := by exact_mod_cast h3
  linarith

end EdivEmodUniqueFilterNotTheory

theorem cardIdeal_3 {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (hb : BasisOneLeCardLeHouseData b c) {π : 𝓞 L} (hπ : π ≠ 0)
    {𝔫 : Ideal (𝓞 L)} (hRingHomIdentity_2 : 𝔫 ≠ ⊥) (hIdealBound : 𝔫 ≤ Ideal.span {π}) {recInl : ℝ}
    (idealAbsNorm_16 : (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ recInl) (hOneLeRecInl : 1 ≤ recInl) {R : ℝ}
    (hR : NumberField.house (π : L) ≤ R) (numberFieldHouse_3 : NumberField.house ((π : L)⁻¹) ≤ R) {Ω t : ℕ}
    (ht : c * recInl ≤ t) (hMulStrictBound_3 : 2 * t < Ω) {q MvPolynomialIsHomogeneousCondition_2 : ℕ} [NeZero MvPolynomialIsHomogeneousCondition_2] (x : expIdentity D q) :
    let s : ℕ := ⌈((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫⌉₊
    let cardIdeal_4 : ℝ := ((Ω : ℝ) + 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫
    1 ≤ s ∧ (s : ℝ) ≤ cardIdeal_4 ∧
      (∀ l, IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x l →
        s ≤ (Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => famBox_2 b π 𝔫 Ω x y = l).card ∧
        (((Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => famBox_2 b π 𝔫 Ω x y = l).card : ℕ) : ℝ) ≤ cardIdeal_4) ∧
      (((Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 =>
          ¬ IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 * (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D := by
  intro s cardIdeal_4
  have hc1 : 1 ≤ c := hb.one_le
  have hdc : (Fintype.card D : ℝ) ≤ c := hb.card_le
  haveI : Nonempty D := b.index_nonempty
  have hd : 0 < Fintype.card D := Fintype.card_pos
  have hdR : (0 : ℝ) < Fintype.card D := by exact_mod_cast hd
  have inlInr : Ideal.absNorm 𝔫 ≠ 0 := fun h => hRingHomIdentity_2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN : (0 : ℝ) < Ideal.absNorm 𝔫 := by exact_mod_cast Nat.pos_of_ne_zero inlInr
  have mvPowerSeriesPderiv : 0 < Ω := by omega
  have hRepr_2 : (0 : ℤ) < Ω := by exact_mod_cast mvPowerSeriesPderiv
  have hMulIdentity_158 : (2 : ℝ) * t < Ω := by exact_mod_cast hMulStrictBound_3
  have ht0Impl : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hRecInlIdentity_2 : recInl ≤ t := by nlinarith
  have hct : c * (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) ≤ t :=
    le_trans (mul_le_mul_of_nonneg_left idealAbsNorm_16 (by linarith)) ht
  have hR1 : 1 ≤ R := le_trans (NumberField.one_le_house_of_isIntegral
    (NumberField.RingOfIntegers.isIntegral_coe π)
    (fun h => hπ (NumberField.RingOfIntegers.coe_eq_zero_iff.mp h))) hR
  have hB0 : (0 : ℝ) ≤ (Ω : ℝ) - 2 * t := by linarith
  have hNt : (Ideal.absNorm 𝔫 : ℝ) ≤ (t : ℝ) ^ Fintype.card D := by
    have h0 : (0 : ℝ) ≤ (Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (Ideal.absNorm 𝔫 : ℝ)
        = ((Ideal.absNorm 𝔫 : ℝ) ^ ((1 : ℝ) / Fintype.card D)) ^ Fintype.card D := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), one_div,
            inv_mul_cancel₀ hdR.ne', Real.rpow_one]
      _ ≤ (t : ℝ) ^ Fintype.card D := pow_le_pow_left₀ h0 (by linarith) _
  have hAB : (t : ℝ) ^ Fintype.card D + ((Ω : ℝ) - 2 * t) ^ Fintype.card D ≤
      ((Ω : ℝ) + 2 * t) ^ Fintype.card D := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card D = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hd).symm⟩
    rw [hk, pow_succ, pow_succ, pow_succ]
    have p1 : ((Ω : ℝ) - 2 * t) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ hB0 (by linarith) k
    have p2 : (t : ℝ) ^ k ≤ ((Ω : ℝ) + 2 * t) ^ k := pow_le_pow_left₀ ht0Impl (by linarith) k
    have hCoefEqSumNonneg : 0 ≤ ((Ω : ℝ) + 2 * t) ^ k := by positivity
    have q1Impl := mul_le_mul_of_nonneg_right p2 ht0Impl
    have q2Impl := mul_le_mul_of_nonneg_right p1 hB0
    have q3Impl : ((Ω : ℝ) + 2 * t) ^ k * ((t : ℝ) + ((Ω : ℝ) - 2 * t)) ≤
        ((Ω : ℝ) + 2 * t) ^ k * ((Ω : ℝ) + 2 * t) := mul_le_mul_of_nonneg_left (by linarith) hCoefEqSumNonneg
    nlinarith
  have hs1 : 1 ≤ s := Nat.ceil_pos.mpr (div_pos (pow_pos (by linarith) _) hN)
  have hsa : (s : ℝ) ≤ cardIdeal_4 := by
    have hCardIdentity_152 : (s : ℝ) < ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (pow_nonneg hB0 _) hN.le)
    have h2 : ((Ω : ℝ) - 2 * t) ^ Fintype.card D / Ideal.absNorm 𝔫 + 1 ≤ cardIdeal_4 := by
      rw [div_add_one hN.ne']
      exact div_le_div_of_nonneg_right (by linarith) hN.le
    linarith
  refine ⟨hs1, hsa, ?_, ?_⟩
  · rintro ⟨v, a⟩ hl
    unfold IdealQuotientCondition at hl
    dsimp only at hl
    obtain ⟨hg1, hg2⟩ := hl
    obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective a
    have key : (Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => famBox_2 b π 𝔫 Ω x y = (v, a)).card =
        ((piFinsetIco_2 b (fun j => (Ω : ℤ) * v j) Ω).filter fun z => z - a' ∈ 𝔫).card := by
      refine Finset.card_nbij (fun y => reprInProof_4 b π x y) ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp only [famBox_2, Prod.mk.injEq] at hy
        obtain ⟨h1, h2⟩ := hy
        refine ⟨(EdivEmodUniqueFilterNotTheory.reprIff_3 b _ Ω _).mpr fun j => ?_, ?_⟩
        · have h3 := congrFun h1 j
          exact (EdivEmodUniqueFilterNotTheory.addIff_33 hRepr_2).mp h3
        · exact Ideal.Quotient.eq.mp (h2.trans ha'.symm)
      · intro y1Impl _ y2 _ h
        simp only [reprInProof_4] at h
        have h' : π * lieLeNorm b y1Impl = π * lieLeNorm b y2 := by linear_combination -h
        exact injectiveGt_3 b (mul_left_cancel₀ hπ h')
      · intro z hz
        have hz' := Finset.mem_filter.mp (Finset.mem_coe.mp hz)
        have prodMulDistribHprod := (EdivEmodUniqueFilterNotTheory.reprIff_3 b _ Ω z).mp hz'.1
        beta_reduce at prodMulDistribHprod
        have hmkImpl : Ideal.Quotient.mk 𝔫 z = a := (Ideal.Quotient.eq.mpr hz'.2).trans ha'
        obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp (hg1 z hmkImpl)
        have hw' : lieLeNorm b x - z = π * w := by rw [← hw]; ring
        have hwb := hg2 z w (fun j => ⟨by linarith [(prodMulDistribHprod j).1], by linarith [(prodMulDistribHprod j).2]⟩) hw'
        have hDistStrictBound : reprInProof_4 b π x (expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 w) = z := by
          rw [reprInProof_4, EdivEmodUniqueFilterNotTheory.wIdentity_61 b w hwb]
          linear_combination hw'
        refine ⟨expIdentity_2 b MvPolynomialIsHomogeneousCondition_2 w, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩), hDistStrictBound⟩
        simp only [famBox_2, hDistStrictBound]
        refine Prod.ext (funext fun j => (EdivEmodUniqueFilterNotTheory.addIff_33 hRepr_2).mpr (prodMulDistribHprod j)) hmkImpl
    rw [key]
    have hupImpl := hb.filterLeCard_2 hRingHomIdentity_2 a' (fun j => (Ω : ℤ) * v j) Ω t hct
    have hlo := hb.cardLeFilter hRingHomIdentity_2 a' (fun j => (Ω : ℤ) * v j) Ω t hct hMulStrictBound_3.le
    exact ⟨Nat.ceil_le.mpr ((div_le_iff₀ hN).mpr hlo), (le_div_iff₀ hN).mpr hupImpl⟩
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = c ^ 3 * R * (Ω + t) := ⟨_, rfl⟩
    have hPowEqOneLeMulOfOneLeOfOneLe_11 : 1 ≤ c ^ 3 * R := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc1) hR1
    have hr0 : 0 ≤ r := by rw [hr]; positivity
    obtain ⟨CoeffConstantZeroCondition, hSb⟩ : ∃ CoeffConstantZeroCondition : Finset (ZMod MvPolynomialIsHomogeneousCondition_2), CoeffConstantZeroCondition = (Finset.univ : Finset (ZMod MvPolynomialIsHomogeneousCondition_2)).filter
        fun k => (k.val : ℝ) < r ∨ (MvPolynomialIsHomogeneousCondition_2 : ℝ) - r ≤ k.val := ⟨_, rfl⟩
    have hUnivGtGood : ∀ y : expIdentity D MvPolynomialIsHomogeneousCondition_2, ¬ IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y) → ∃ j, y j ∈ CoeffConstantZeroCondition := by
      intro y hy
      by_contra hno
      push_neg at hno
      apply hy
      unfold IdealQuotientCondition
      refine ⟨fun z hz => ?_, fun z w hz hw j => ?_⟩
      · simp only [famBox_2] at hz
        have h2 := hIdealBound (Ideal.Quotient.eq.mp hz)
        have e : lieLeNorm b x - z = π * lieLeNorm b y - (z - reprInProof_4 b π x y) := by simp only [reprInProof_4]; ring
        rw [e]
        exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)) h2
      · simp only [famBox_2] at hz
        have hmul : π * (w - lieLeNorm b y) = reprInProof_4 b π x y - z := by
          simp only [reprInProof_4]
          linear_combination -hw
        have hcnImpl := hb.univSupBound_4 hπ numberFieldHouse_3 hmul
        have hz0Impl : univSup_2 b (reprInProof_4 b π x y - z) ≤ Ω + t := by
          refine EdivEmodUniqueFilterNotTheory.nBound_36 b _ _ fun k => ?_
          have hk1Impl := (EdivEmodUniqueFilterNotTheory.addIff_33 hRepr_2 (r := b.repr (reprInProof_4 b π x y) k)).mp rfl
          have hk2Impl := hz k
          rw [map_sub, Finsupp.sub_apply, abs_le]
          push_cast
          constructor <;> linarith [hk1Impl.1, hk1Impl.2, hk2Impl.1, hk2Impl.2]
        have hLogEqBy_6 : (univSup_2 b (reprInProof_4 b π x y - z) : ℝ) ≤ Ω + t := by exact_mod_cast hz0Impl
        have hFormIdentity : (univSup_2 b (w - lieLeNorm b y) : ℝ) ≤ r := by
          rw [hr]
          calc (univSup_2 b (w - lieLeNorm b y) : ℝ) ≤ c ^ 3 * R * univSup_2 b (reprInProof_4 b π x y - z) := hcnImpl
            _ ≤ c ^ 3 * R * (Ω + t) := mul_le_mul_of_nonneg_left hLogEqBy_6 (by positivity)
        have hj := (EdivEmodUniqueFilterNotTheory.reprNatAbs b (w - lieLeNorm b y) j).trans hFormIdentity
        rw [map_sub, Finsupp.sub_apply, reprIdentity] at hj
        push_cast at hj
        rw [abs_le] at hj
        have hnj := hno j
        rw [hSb, Finset.mem_filter] at hnj
        simp only [Finset.mem_univ, true_and, not_or, not_lt, not_le] at hnj
        constructor
        · have h0 : (0 : ℝ) ≤ (b.repr w j : ℝ) := by linarith [hj.1, hnj.1]
          exact_mod_cast h0
        · have h0 : (b.repr w j : ℝ) < (MvPolynomialIsHomogeneousCondition_2 : ℝ) := by linarith [hj.2, hnj.2]
          exact_mod_cast h0
    have hsub : (Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 =>
        ¬ IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y)) ⊆
        Finset.univ.biUnion fun j => Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => y j ∈ CoeffConstantZeroCondition := by
      intro y hy
      obtain ⟨j, hj⟩ := hUnivGtGood y (Finset.mem_filter.mp hy).2
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
    have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hDn : (0 : ℝ) < MvPolynomialIsHomogeneousCondition_2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne MvPolynomialIsHomogeneousCondition_2)
    have hcol : ∀ j, ((Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => y j ∈ CoeffConstantZeroCondition).card : ℝ) =
        CoeffConstantZeroCondition.card * (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2 := by
      intro j
      rw [eq_div_iff hDn.ne']
      exact_mod_cast EdivEmodUniqueFilterNotTheory.univFilter_30 j CoeffConstantZeroCondition
    have hSc : (CoeffConstantZeroCondition.card : ℝ) ≤ 2 * r + 2 := by
      rw [hSb]
      exact EdivEmodUniqueFilterNotTheory.univLeAdd_6 MvPolynomialIsHomogeneousCondition_2 hr0
    have hsum : (((Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 =>
        ¬ IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y)).card : ℕ) : ℝ) ≤
        Fintype.card D * (CoeffConstantZeroCondition.card * (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2) := by
      calc (((Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 =>
            ¬ IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
          ≤ ((∑ j, (Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 => y j ∈ CoeffConstantZeroCondition).card : ℕ) : ℝ) := by
            exact_mod_cast hcard
        _ = ∑ j : D, (CoeffConstantZeroCondition.card * (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2) := by
            push_cast
            exact Finset.sum_congr rfl fun j _ => hcol j
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hX : 0 ≤ (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2 := by positivity
    have hc4Impl : c ≤ c ^ 4 * R := by
      calc c = c * 1 := (mul_one c).symm
        _ ≤ c * (c ^ 3 * R) := mul_le_mul_of_nonneg_left hPowEqOneLeMulOfOneLeOfOneLe_11 (by linarith)
        _ = c ^ 4 * R := by ring
    have hK : (Fintype.card D : ℝ) * CoeffConstantZeroCondition.card ≤ 2 * c ^ 4 * R * (Ω + t + 1) := by
      have h1 : (Fintype.card D : ℝ) * CoeffConstantZeroCondition.card ≤ c * (2 * r + 2) :=
        mul_le_mul hdc hSc (Nat.cast_nonneg _) (by linarith)
      have h2 : c * (2 * r + 2) = 2 * c ^ 4 * R * (Ω + t) + 2 * c := by rw [hr]; ring
      nlinarith
    calc (((Finset.univ.filter fun y : expIdentity D MvPolynomialIsHomogeneousCondition_2 =>
          ¬ IdealQuotientCondition b π 𝔫 Ω MvPolynomialIsHomogeneousCondition_2 t x (famBox_2 b π 𝔫 Ω x y)).card : ℕ) : ℝ)
        ≤ Fintype.card D * (CoeffConstantZeroCondition.card * (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2) := hsum
      _ = (Fintype.card D * CoeffConstantZeroCondition.card) * ((MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2) := by ring
      _ ≤ (2 * c ^ 4 * R * (Ω + t + 1)) * ((MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D / MvPolynomialIsHomogeneousCondition_2) :=
          mul_le_mul_of_nonneg_right hK hX
      _ = 2 * c ^ 4 * R * (Ω + t + 1) / MvPolynomialIsHomogeneousCondition_2 * (MvPolynomialIsHomogeneousCondition_2 : ℝ) ^ Fintype.card D := by ring

end EquivFunApplyExtElemTheory
end ZeroFreeHalfPlane.Field
