module
public import P.RationalPointApproximation.RationalPointSteps.NeZeroSubmoduleZModDigitsData
public import P.GaloisPrimeEstimates.ScaleParameters.ValCastOfLtReal

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory ZeroFreeHalfPlane.Field

namespace MulModLeftCountModEqCardTheory

private theorem univFilter_42 {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) [∀ t y, Decidable (F t y)] (K : ℕ)
    (hK : ∀ y, (Finset.univ.filter fun t => F t y).card = K) :
    (Finset.univ.filter fun x : D → ZMod q => F (x j) (fun i => x i)).card =
      K * Fintype.card ({i // i ≠ j} → ZMod q) := by
  have he : (∑ x : D → ZMod q, if F (x j) (fun i => x i) then 1 else 0) =
      ∑ p : ZMod q × ({i // i ≠ j} → ZMod q), if F p.1 p.2 then 1 else 0 :=
    Fintype.sum_equiv (Equiv.piSplitAt j fun _ => ZMod q) _ _ (fun x => rfl)
  rw [Finset.card_filter, he, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.card_filter, hK, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  ring

private theorem cardZMod_4 {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D) :
    Fintype.card (D → ZMod q) = q * Fintype.card ({i // i ≠ j} → ZMod q) := by
  rw [Fintype.card_congr (Equiv.piSplitAt j fun _ => ZMod q), Fintype.card_prod, ZMod.card]

private theorem zModIdentity_134 {D : Type} [Fintype D] [DecidableEq D] {q : ℕ} [NeZero q] (j : D)
    (F : ZMod q → ({i // i ≠ j} → ZMod q) → Prop) (K : ℕ)
    (hK : ∀ y, ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun t => F t y) = (K : ℝ) / q) :
    ContinuousDifferentiableCondition.degreeOfEqMinpoly (fun x : D → ZMod q => F (x j) (fun i => x i)) = (K : ℝ) / q := by
  classical
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hK' : ∀ y, (Finset.univ.filter fun t => F t y).card = K := by
    intro y
    have h := hK y
    simp only [ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card] at h
    rw [div_left_inj' hq] at h
    exact_mod_cast h
  have h1 := univFilter_42 j F K hK'
  have hC : (0 : ℝ) < Fintype.card ({i // i ≠ j} → ZMod q) := by exact_mod_cast Fintype.card_pos
  simp only [ContinuousDifferentiableCondition.degreeOfEqMinpoly]
  rw [cardZMod_4 j]
  rw [h1]
  push_cast
  field_simp

private theorem existsIsUnit {O : Type} [CommRing O] [Nontrivial O] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ O) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (ρ : O →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (ρ (b j)) := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · let π : ZMod (p ^ n) →+* ZMod p := ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)
    have hex : ∃ j, π (ρ (b j)) ≠ 0 := by
      by_contra h
      push_neg at h
      have h1 : π (ρ 1) = 0 := by
        rw [← b.sum_repr 1, map_sum, map_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_zsmul, map_zsmul, h j, smul_zero]
      rw [map_one, map_one] at h1
      exact one_ne_zero h1
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_⟩
    have hx : (((ρ (b j)).val : ℕ) : ZMod (p ^ n)) = ρ (b j) := ZMod.natCast_zmod_val _
    have hnd : ¬ p ∣ (ρ (b j)).val := by
      intro hd
      apply hj
      rw [← hx, map_natCast]
      exact (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [← hx, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right n ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd).symm

end MulModLeftCountModEqCardTheory

namespace PairMemDomUpperData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem DigitsCondition.mono {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) (hτ : τ ≤ τ') :
    w.DigitsCondition P n τ' E V :=
  ⟨h.1, h.2.trans hτ⟩

theorem DigitsCondition.valuationIdentity_2 {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ : ℝ}
    {E : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) : IsUniformLocal E :=
  h.1

theorem DigitsCondition.integralBoundEqZero {w : PairMemDomUpperData L} {P : Nat.Primes} {n : ℕ} [NeZero ((P : ℕ) ^ n)] {τ τ' : ℝ}
    {E E' : MixedSampleSpace → ZMod ((P : ℕ) ^ n)} {V : MixedSampleSpace → 𝓞 L} (h : w.DigitsCondition P n τ E V) (h' : w.DigitsCondition P n τ' E' V) :
    eventProbability (fun o => E o ≠ E' o) ≤ τ + τ' := by
  have hsub : {o | E o ≠ E' o} ⊆ {o | E o ≠ w.fractionRingAlgebraMap P n (V o)} ∪ {o | E' o ≠ w.fractionRingAlgebraMap P n (V o)} := by
    intro o ho
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact ho (hc.1.trans hc.2.symm)
  calc eventProbability (fun o => E o ≠ E' o) = productUniformMeasure.real {o | E o ≠ E' o} := rfl
    _ ≤ productUniformMeasure.real ({o | E o ≠ w.fractionRingAlgebraMap P n (V o)} ∪ {o | E' o ≠ w.fractionRingAlgebraMap P n (V o)}) := measureReal_mono hsub
    _ ≤ productUniformMeasure.real {o | E o ≠ w.fractionRingAlgebraMap P n (V o)} + productUniformMeasure.real {o | E' o ≠ w.fractionRingAlgebraMap P n (V o)} := measureReal_union_le _ _
    _ ≤ τ + τ' := add_le_add h.2 h'.2

theorem zModLePow (w : PairMemDomUpperData L) {P : Nat.Primes} (hP : P ∈ w.submoduleAddSubmonoid) {n : ℕ} [NeZero ((P : ℕ) ^ n)]
    {β : L ≃ₐ[ℚ] L} {q : ℕ} [NeZero q] {X : MixedSampleSpace → expIdentity w.D q} (hX : IsUniformLocal X) :
    ∃ E : MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.DigitsCondition P n ((((P : ℕ) ^ n : ℕ) : ℝ) / q) E (fun o => lieLeNorm (w.linearIndependentMemSubmodule β) (X o)) := by
  classical
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  set m := (P : ℕ) ^ n with hMEqAdd
  set b := w.linearIndependentMemSubmodule β
  set ρ := w.primesZMod P hP n
  have hrd : ∀ a, w.fractionRingAlgebraMap P n a = ρ a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hP]; rfl
  obtain ⟨j, hu⟩ := MulModLeftCountModEqCardTheory.existsIsUnit b (P : ℕ) n ρ
  set u := ρ (b j)
  let g : ({i // i ≠ j} → ZMod q) → ZMod m := fun y => ∑ i, ((y i).val : ZMod m) * ρ (b i)
  have hZModIdentity_46 : ∀ x : expIdentity w.D q, ρ (ZeroFreeHalfPlane.Field.lieLeNorm b x) = ((x j).val : ZMod m) * u + g (fun i => x i) := by
    intro x
    simp only [ZeroFreeHalfPlane.Field.lieLeNorm, map_sum, g]
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun c => ρ (((x c).val : ℤ) • b c)) j]
    simp only [map_zsmul, zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast, u]
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨Z, hZImpl, setoidInProof_19⟩ := isRatLeSqrt (ZMod m) hX.1
  have hXZ : Indep X Z := setoidInProof_19.symm
  set k := q / m with hk
  have injRingHom : k * m ≤ q := Nat.div_mul_le_self q m
  have hrm : q - k * m < m := by
    have h1 : m * k + q % m = q := Nat.div_add_mod q m
    have h2 : q % m < m := Nat.mod_lt _ hm
    rw [mul_comm] at h1
    generalize k * m = t at *
    omega
  let B : ZMod q → Prop := fun x => k * m ≤ x.val
  let E : MixedSampleSpace → ZMod m := fun o => if B (X o j) then Z o else ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o))
  have hcardB : (Finset.univ.filter B).card = q - k * m := by
    rw [← Nat.card_Ico (k * m) q]
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B] at hx
      exact Finset.mem_Ico.2 ⟨hx, ZMod.val_lt x⟩
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_Ico] at hn
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hn.2⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, ZMod.val_cast_of_lt hn.2]
      exact hn.1
  have hcountImpl : ∀ c : ZMod m, (Finset.univ.filter fun x : ZMod q => ¬ B x ∧ ((x.val : ZMod m) = c)).card = k := by
    intro c
    have hc : ((Finset.range (k * m)).filter fun n => n ≡ c.val [MOD m]).card = k := by
      have h0 := Nat.count_modEq_card (k * m) hm c.val
      rw [Nat.count_eq_card_filter_range] at h0
      rw [h0, Nat.mul_div_cancel _ hm, Nat.mul_mod_left]
      simp
    refine Eq.trans ?_ hc
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le] at hx
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 hx.1, ?_⟩
      exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (hx.2.trans (ZMod.natCast_zmod_val c).symm)
    · intro a _ b _ h
      exact ZMod.val_injective q h
    · intro n hn
      rw [Finset.mem_filter, Finset.mem_range] at hn
      have hnq : n < q := lt_of_lt_of_le hn.1 injRingHom
      refine ⟨(n : ZMod q), ?_, ZMod.val_cast_of_lt hnq⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, not_le, ZMod.val_cast_of_lt hnq]
      exact ⟨hn.1, ((ZMod.natCast_eq_natCast_iff _ _ _).2 hn.2).trans (ZMod.natCast_zmod_val c)⟩
  have hMulIdentity_37 : eventProbability (fun o => B (X o j)) = ((q - k * m : ℕ) : ℝ) / q := by
    rw [filterIdentityUnivGt hX (fun x => B (x j))]
    refine MulModLeftCountModEqCardTheory.zModIdentity_134 j (fun t _ => B t) (q - k * m) (fun _ => ?_)
    rw [ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
    congr 2
    convert hcardB
  have hZModIdentity_18 : ∀ c : ZMod m, eventProbability (fun o => ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c) = (k : ℝ) / q := by
    intro c
    have hfunImpl : (fun o => ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c) =
        fun o => (fun x : expIdentity w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c) (X o) := by
      funext o
      simp only [hZModIdentity_46]
    rw [hfunImpl]
    refine (filterIdentityUnivGt hX
      (fun x : expIdentity w.D q => ¬ B (x j) ∧ ((x j).val : ZMod m) * u + g (fun i => x i) = c)).trans ?_
    refine MulModLeftCountModEqCardTheory.zModIdentity_134 j (fun t y => ¬ B t ∧ (t.val : ZMod m) * u + g y = c) k (fun y => ?_)
    have hiff : ∀ t : ZMod q, (¬ B t ∧ (t.val : ZMod m) * u + g y = c) ↔
        (¬ B t ∧ (t.val : ZMod m) = (c - g y) * ↑hu.unit⁻¹) := by
      intro t
      refine and_congr_right fun _ => ?_
      constructor
      · intro h
        rw [← h, add_sub_cancel_right, mul_assoc, IsUnit.mul_val_inv, mul_one]
      · intro h
        rw [h, mul_assoc, IsUnit.val_inv_mul, mul_one, sub_add_cancel]
    have hc := hcountImpl ((c - g y) * ↑hu.unit⁻¹)
    rw [ContinuousDifferentiableCondition.degreeOfEqMinpoly, ZMod.card]
    congr 2
    rw [← hc]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff t
  have hloc : Loc E := (hX.1.evalEqZero hZImpl.1).rootSharpMordellConjecture fun o o' h => by
    simp only [Prod.mk.injEq] at h
    simp only [E, h.1, h.2]
  refine ⟨E, ⟨hloc, fun c => ?_⟩, ?_⟩
  · have hsplit : {o | E o = c} =
        {o | B (X o j) ∧ Z o = c} ∪ {o | ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c} := by
      ext o
      simp only [E, Set.mem_setOf_eq, Set.mem_union]
      by_cases hb : B (X o j) <;> simp [hb]
    have hdisj : Disjoint {o | B (X o j) ∧ Z o = c} {o | ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c} := by
      rw [Set.disjoint_left]
      intro o h1 h2
      exact h2.1 h1.1
    have hmeas : MeasurableSet {o | ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c} :=
      measurableSetInProof_2 (hX.1.rootSharpMordellConjecture (dependsOnGt X fun x => ¬ B (x j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b x) = c))
    have hind := mulIdentity_56 hXZ (fun x => B (x j)) (fun z => z = c)
    have hZc := hZImpl.2 c
    calc eventProbability (fun o => E o = c) = productUniformMeasure.real {o | E o = c} := rfl
      _ = productUniformMeasure.real {o | B (X o j) ∧ Z o = c} + productUniformMeasure.real {o | ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c} := by
        rw [hsplit, measureReal_union hdisj hmeas]
      _ = eventProbability (fun o => B (X o j)) * eventProbability (fun o => Z o = c) +
          eventProbability (fun o => ¬ B (X o j) ∧ ρ (ZeroFreeHalfPlane.Field.lieLeNorm b (X o)) = c) := by
        rw [← hind]; rfl
      _ = 1 / Fintype.card (ZMod m) := by
        rw [hMulIdentity_37, hZc, hZModIdentity_18 c, ZMod.card, Nat.cast_sub injRingHom, Nat.cast_mul]
        have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
        have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
        field_simp
        ring
  · have hsub : {o | E o ≠ w.fractionRingAlgebraMap P n (ZeroFreeHalfPlane.Field.lieLeNorm b (X o))} ⊆ {o | B (X o j)} := by
      intro o ho
      by_contra hb
      apply ho
      have hb' : ¬ B (X o j) := hb
      simp only [E, if_neg hb', hrd]
    calc eventProbability (fun o => E o ≠ w.fractionRingAlgebraMap P n (ZeroFreeHalfPlane.Field.lieLeNorm b (X o))) = productUniformMeasure.real {o | E o ≠ w.fractionRingAlgebraMap P n (ZeroFreeHalfPlane.Field.lieLeNorm b (X o))} := rfl
      _ ≤ productUniformMeasure.real {o | B (X o j)} := measureReal_mono hsub
      _ = ((q - k * m : ℕ) : ℝ) / q := hMulIdentity_37
      _ ≤ (m : ℝ) / q := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
        exact_mod_cast hrm.le

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
