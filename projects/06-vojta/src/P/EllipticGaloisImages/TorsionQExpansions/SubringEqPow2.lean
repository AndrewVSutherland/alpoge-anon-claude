module
public import P.EllipticGaloisImages.TorsionQExpansions.DetDetIdentityCondition
public import P.EllipticGaloisImages.TorsionQExpansions.PowerSeries2
public import P.EllipticGaloisImages.TorsionQExpansions.PrimeZModCondition

@[expose] public section

namespace Corollaries.GenElimCondition

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private lemma powEqZMod_4 {p : ℕ} [NeZero p] (x : ZMod p) :
    zModStdAddChar p ^ x.val = ZMod.stdAddChar x := by
  conv_rhs => rw [← ZMod.natCast_zmod_val x, ← nsmul_one]
  rw [AddChar.map_nsmul_eq_pow]
  rfl

private lemma zModMemSubring_2 {p : ℕ} [Fact (1 < p)] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) ∈ subringInProof_6 p := by
  rw [← powEqZMod_4]
  refine Subring.pow_mem _ ?_ _
  unfold subringInProof_6 zModStdAddChar
  exact Subring.subset_closure (Set.mem_singleton _)

private lemma zModEqOne_18 {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul,
    AddChar.map_zero_eq_one]

private lemma zModEqOne_9 {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar (-x) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private lemma rangeIdentity_136 (u : ℂ) (n : ℕ) :
    (1 - u) * ∑ j ∈ Finset.range (n + 1), (j : ℂ) * u ^ j =
      ∑ j ∈ Finset.range (n + 1), u ^ j - 1 - n * u ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun j => (j : ℂ) * u ^ j), mul_add, ih,
      Finset.sum_range_succ (fun j => u ^ j) (n + 1)]
    push_cast
    ring

private lemma zModEqP_2 {p : ℕ} [Fact (1 < p)] {x x' : ZMod p} (h : x ≠ x') :
    ∃ y ∈ subringInProof_6 p, ((ZMod.stdAddChar x : ℂ) - ZMod.stdAddChar x') * y = p := by
  have hp := (outInProof p)
  set u : ℂ := ZMod.stdAddChar (x' - x) with hu
  have hu1 : u ≠ 1 := by
    intro h1
    rw [hu, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)),
      ZMod.injective_stdAddChar.eq_iff] at h1
    exact h (sub_eq_zero.1 h1).symm
  have hupImpl : u ^ p = 1 := zModEqOne_18 _
  have hgeom : ∑ j ∈ Finset.range p, u ^ j = 0 := by
    have := geom_sum_mul u p
    rw [hupImpl, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hu1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_le
  have key := rangeIdentity_136 u (p - 1)
  rw [hp1, hgeom, hupImpl, Nat.cast_sub hp.one_le] at key
  refine ⟨ZMod.stdAddChar (-x) * -∑ j ∈ Finset.range p, (j : ℂ) * u ^ j, ?_, ?_⟩
  · refine Subring.mul_mem _ (zModMemSubring_2 _)
      (Subring.neg_mem _ (Subring.sum_mem _ fun j _ => ?_))
    exact Subring.mul_mem _ (natCast_mem _ j) (Subring.pow_mem _ (zModMemSubring_2 _) _)
  · have hx' : (ZMod.stdAddChar x' : ℂ) = ZMod.stdAddChar x * u := by
      rw [hu, ← AddChar.map_add_eq_mul, add_sub_cancel]
    rw [hx']
    calc _ = ((ZMod.stdAddChar x : ℂ) * ZMod.stdAddChar (-x)) *
          -((1 - u) * ∑ j ∈ Finset.range p, (j : ℂ) * u ^ j) := by ring
      _ = p := by rw [zModEqOne_9, key]; push_cast; ring

private lemma powerSeriesEqPow_3 (p a : ℕ) (w : ℂ) :
    PowerSeries.coeff 0 (powerSeries_4 p a w) =
      1 / 12 + (if a = 0 then w / (1 - w) ^ 2 else 0) := by
  simp [powerSeries_4]

private lemma powerSeriesEqAdd {p a N : ℕ} (w : ℂ) (hN : 0 < N) (hNa : N ≤ a)
    (hNLeP : N + a ≤ p) :
    PowerSeries.coeff N (powerSeries_4 p a w) =
      (if N = a then w else 0) + (if N + a = p then w⁻¹ else 0) := by
  rw [powerSeries_4, PowerSeries.coeff_mk, ite_eq_right hN.ne', zero_add]
  congr 1
  · by_cases h : N = a
    · subst h
      simp [hN, Nat.div_self hN]
    · rw [ite_eq_right h, ite_eq_right]
      rintro ⟨-, hd, -⟩
      exact h (le_antisymm hNa (Nat.le_of_dvd hN hd))
  · have htermImpl : ∀ n ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
        (k : ℂ) * ((if p * n * k + k * a = N then w ^ k else 0) +
          (if p * n * k = N + k * a then w⁻¹ ^ k else 0) - (if p * n * k = N then 2 else 0)) =
        if n = 1 ∧ k = 1 ∧ N + a = p then w⁻¹ else 0 := by
      intro n hn k hk
      rw [Finset.mem_Icc] at hn hk
      have hpn : p ≤ p * n * k :=
        calc p = p * 1 * 1 := by ring
          _ ≤ p * n * k := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn.1) hk.1
      rw [ite_eq_right (show ¬(p * n * k + k * a = N) by omega),
        ite_eq_right (show ¬(p * n * k = N) by omega), zero_add, sub_zero]
      by_cases h : n = 1 ∧ k = 1 ∧ N + a = p
      · obtain ⟨rfl, rfl, h3⟩ := h
        rw [ite_eq_left (by omega), ite_eq_left ⟨rfl, rfl, h3⟩]
        simp
      · rw [ite_eq_right h, ite_eq_right, mul_zero]
        intro he
        apply h
        have hap : a < p := by omega
        have hn1 : n = 1 := by
          by_contra hNeInProof
          have h2 : 2 ≤ n := by omega
          have e1 : p * n * k = n * (k * p) := by ring
          have e2 : 2 * (k * p) ≤ n * (k * p) := Nat.mul_le_mul_right _ h2
          have e3Impl : k * a + k ≤ k * p :=
            calc k * a + k = k * (a + 1) := by ring
              _ ≤ k * p := Nat.mul_le_mul_left _ hap
          have e4 : p ≤ k * p := Nat.le_mul_of_pos_left p (by omega)
          omega
        subst hn1
        have hk1Impl : k = 1 := by
          by_contra hNeInProof
          have h2 : 2 ≤ k := by omega
          have e1 : p * 1 * k = k * p := by ring
          have e2 := Nat.mul_le_mul_right (p - a) h2
          rw [Nat.mul_sub, Nat.mul_sub] at e2
          have e3Impl : k * a ≤ k * p := Nat.mul_le_mul_left _ hap.le
          omega
        subst hk1Impl
        exact ⟨rfl, rfl, by omega⟩
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => htermImpl n hn k hk]
    have h1 : (1 : ℕ) ∈ Finset.Icc 1 N := Finset.mem_Icc.2 ⟨le_rfl, hN⟩
    rw [Finset.sum_eq_single_of_mem 1 h1 fun n _ hn =>
        Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hn h.1,
      Finset.sum_eq_single_of_mem 1 h1 fun k _ hk => ite_eq_right fun h => hk h.2.1]
    simp

private lemma powerSeriesIdentity_35 {p a N : ℕ} (w : ℂ) (ha : a ≠ 0) (hNa : N < a)
    (hNLeP : N + a < p) :
    PowerSeries.coeff N (powerSeries_4 p a w) = if N = 0 then 1 / 12 else 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [powerSeriesEqPow_3, ite_eq_right ha, add_zero, ite_eq_left rfl]
  · rw [powerSeriesEqAdd w hN hNa.le hNLeP.le, ite_eq_right hNa.ne, ite_eq_right hNLeP.ne,
      add_zero, ite_eq_right hN.ne']

private lemma powerSeriesEqSub {p a : ℕ} (w : ℂ) (ha : a ≠ 0) (hap : a < p)
    (h2 : 2 * a ≠ p) :
    PowerSeries.coeff (min a (p - a)) (powerSeries_4 p a w) = if a < p - a then w else w⁻¹ := by
  rw [powerSeriesEqAdd w (by omega) (min_le_left _ _) (by omega)]
  by_cases h : a < p - a
  · rw [ite_eq_left h, min_eq_left h.le, ite_eq_left rfl, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right h, min_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
      zero_add]

private lemma zModIdentity_165 {p : ℕ} [NeZero p] (v : Fin 2 → ZMod p) :
    powerSeries_2 p v = powerSeries_4 p (v 1).val (ZMod.stdAddChar (-(v 0))) := by
  rw [powerSeries_2, powEqZMod_4, AddChar.map_neg_eq_inv]

private lemma zModIdentity_136 {p : ℕ} [NeZero p] (x : ZMod p) :
    (ZMod.stdAddChar (-x) : ℂ)⁻¹ = ZMod.stdAddChar x := by
  rw [← AddChar.map_neg_eq_inv, neg_neg]

private lemma zModNeZero_27 {p : ℕ} [NeZero p] {x : ZMod p} (hx : x ≠ 0) :
    (1 : ℂ) - ZMod.stdAddChar x ≠ 0 := by
  rw [sub_ne_zero, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p)), Ne,
    ZMod.injective_stdAddChar.eq_iff]
  exact fun h => hx h.symm

private lemma inlIdentityEqPow {p : ℕ} {v w : Fin 2 → ZMod p} (h0 : v 0 = w 0) (h1 : v 1 = w 1) : v = w :=
  funext_iff.2 (Fin.forall_fin_two.2 ⟨h0, h1⟩)

theorem subringEqPow (p : ℕ) [Fact (1 < p)] (a b : Fin 2 → ZMod p) (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ (r m : ℕ) (y : ℂ), y ∈ subringInProof_6 p ∧ r ≤ p ∧
      (∀ N < r, PowerSeries.coeff N (powerSeries_2 p a - powerSeries_2 p b) = 0) ∧
      PowerSeries.coeff r (powerSeries_2 p a - powerSeries_2 p b) * y = (p : ℂ) ^ m := by
  have hA := ZMod.val_lt (a 1)
  have hB := ZMod.val_lt (b 1)
  have hzeroImpl : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (v 1).val = 0 → v 0 ≠ 0 := fun v hvImpl h1 h0 =>
    hvImpl (inlIdentityEqPow h0 ((ZMod.val_eq_zero _).1 h1))
  have hmem : ∀ x : ZMod p, (1 : ℂ) - ZMod.stdAddChar x ∈ subringInProof_6 p := fun x =>
    Subring.sub_mem _ (Subring.one_mem _) (zModMemSubring_2 x)
  rw [zModIdentity_165 a, zModIdentity_165 b]
  by_cases hA0Impl : (a 1).val = 0
  · have ha1Impl := zModNeZero_27 (neg_ne_zero.2 (hzeroImpl a ha hA0Impl))
    by_cases hB0 : (b 1).val = 0
    ·
      have hb1 := zModNeZero_27 (neg_ne_zero.2 (hzeroImpl b hb hB0))
      have hOneBound_43 : a 1 = 0 := (ZMod.val_eq_zero _).1 hA0Impl
      have hIfPosIdentity : b 1 = 0 := (ZMod.val_eq_zero _).1 hB0
      obtain ⟨y1Impl, hy1, he1⟩ := zModEqP_2 (p := p) (x := -(a 0)) (x' := -(b 0))
        fun h => hab (inlIdentityEqPow (neg_inj.1 h) (hOneBound_43.trans hIfPosIdentity.symm))
      obtain ⟨y2, hy2, he2Impl⟩ := zModEqP_2 (p := p) (x := 0) (x' := -(a 0) + -(b 0))
        fun h => hab' (inlIdentityEqPow (by rw [Pi.neg_apply]; linear_combination h)
          (by rw [Pi.neg_apply, hOneBound_43, hIfPosIdentity, neg_zero]))
      rw [AddChar.map_zero_eq_one, AddChar.map_add_eq_mul] at he2Impl
      refine ⟨0, 2, (1 - ZMod.stdAddChar (-(a 0))) ^ 2 * (1 - ZMod.stdAddChar (-(b 0))) ^ 2 *
        y1Impl * y2, ?_, Nat.zero_le _, fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
      · exact Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (Subring.pow_mem _
          (hmem _) _) (Subring.pow_mem _ (hmem _) _)) hy1) hy2
      · rw [map_sub, powerSeriesEqPow_3, powerSeriesEqPow_3, ite_eq_left hA0Impl,
          ite_eq_left hB0]
        calc _ = ((ZMod.stdAddChar (-(a 0)) - ZMod.stdAddChar (-(b 0))) * y1Impl) *
              ((1 - ZMod.stdAddChar (-(a 0)) * ZMod.stdAddChar (-(b 0))) * y2) := by
              field_simp
              ring
          _ = (p : ℂ) ^ 2 := by rw [he1, he2Impl]; ring
    ·
      refine ⟨0, 0, ZMod.stdAddChar (a 0) * (1 - ZMod.stdAddChar (-(a 0))) ^ 2,
        Subring.mul_mem _ (zModMemSubring_2 _) (Subring.pow_mem _ (hmem _) _), Nat.zero_le _,
        fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
      rw [map_sub, powerSeriesEqPow_3, powerSeriesEqPow_3, ite_eq_left hA0Impl,
        ite_eq_right hB0]
      calc _ = (ZMod.stdAddChar (-(a 0)) : ℂ) * ZMod.stdAddChar (a 0) := by
            field_simp
            ring
        _ = (p : ℂ) ^ 0 := by rw [mul_comm, zModEqOne_9, pow_zero]
  by_cases hB0 : (b 1).val = 0
  ·
    have hb1 := zModNeZero_27 (neg_ne_zero.2 (hzeroImpl b hb hB0))
    refine ⟨0, 0, -(ZMod.stdAddChar (b 0) * (1 - ZMod.stdAddChar (-(b 0))) ^ 2),
      Subring.neg_mem _ (Subring.mul_mem _ (zModMemSubring_2 _) (Subring.pow_mem _ (hmem _) _)),
      Nat.zero_le _, fun N hN => absurd hN (Nat.not_lt_zero _), ?_⟩
    rw [map_sub, powerSeriesEqPow_3, powerSeriesEqPow_3, ite_eq_right hA0Impl,
      ite_eq_left hB0]
    calc _ = (ZMod.stdAddChar (-(b 0)) : ℂ) * ZMod.stdAddChar (b 0) := by
          field_simp
          ring
      _ = (p : ℂ) ^ 0 := by rw [mul_comm, zModEqOne_9, pow_zero]
  have hlowImpl : ∀ N < min (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)),
      PowerSeries.coeff N (powerSeries_4 p (a 1).val (ZMod.stdAddChar (-(a 0))) -
        powerSeries_4 p (b 1).val (ZMod.stdAddChar (-(b 0)))) = 0 := by
    intro N hN
    rw [map_sub, powerSeriesIdentity_35 _ hA0Impl (by omega) (by omega),
      powerSeriesIdentity_35 _ hB0 (by omega) (by omega), sub_self]
  rcases lt_trichotomy (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)) with
    hlt | heq | hgt
  ·
    have hExpIdentity_9 : 2 * (a 1).val ≠ p := by omega
    refine ⟨_, 0, if (a 1).val < p - (a 1).val then ZMod.stdAddChar (a 0)
      else ZMod.stdAddChar (-(a 0)), ?_, by omega, hlowImpl, ?_⟩
    · split_ifs <;> exact zModMemSubring_2 _
    · rw [min_eq_left hlt.le, map_sub, powerSeriesEqSub _ hA0Impl hA hExpIdentity_9,
        powerSeriesIdentity_35 _ hB0 (by omega) (by omega),
        ite_eq_right (show ¬(min (a 1).val (p - (a 1).val) = 0) by omega), sub_zero,
        zModIdentity_136, pow_zero]
      split_ifs
      · rw [mul_comm, zModEqOne_9]
      · exact zModEqOne_9 _
  · by_cases h2aImpl : 2 * (a 1).val = p
    ·
      have h11Impl : a 1 = b 1 := ZMod.val_injective p (by omega)
      have hAddIdentity_386 : (b 1) + b 1 = 0 := by
        have : ((2 * (b 1).val : ℕ) : ZMod p) = 0 := by
          rw [show 2 * (b 1).val = p by omega, ZMod.natCast_self]
        push_cast [ZMod.natCast_zmod_val] at this
        rw [← two_mul]; exact this
      have hneg : (-b) 1 = b 1 := by rw [Pi.neg_apply]; exact neg_eq_of_add_eq_zero_right hAddIdentity_386
      obtain ⟨y1Impl, hy1, he1⟩ := zModEqP_2 (p := p) (x := -(a 0)) (x' := -(b 0))
        fun h => hab (inlIdentityEqPow (neg_inj.1 h) h11Impl)
      obtain ⟨y2, hy2, he2Impl⟩ := zModEqP_2 (p := p) (x := 0) (x' := a 0 + b 0)
        fun h => hab' (inlIdentityEqPow (by rw [Pi.neg_apply]; linear_combination -h)
          (by rw [hneg]; exact h11Impl))
      rw [AddChar.map_zero_eq_one, AddChar.map_add_eq_mul, ← zModIdentity_136 (a 0),
        ← zModIdentity_136 (b 0)] at he2Impl
      have hw : (ZMod.stdAddChar (-(a 0)) : ℂ) * (ZMod.stdAddChar (-(a 0)))⁻¹ = 1 := by
        rw [zModIdentity_136, mul_comm, zModEqOne_9]
      have hw' : (ZMod.stdAddChar (-(b 0)) : ℂ) * (ZMod.stdAddChar (-(b 0)))⁻¹ = 1 := by
        rw [zModIdentity_136, mul_comm, zModEqOne_9]
      refine ⟨_, 2, y1Impl * y2, Subring.mul_mem _ hy1 hy2, by omega, hlowImpl, ?_⟩
      rw [show min (min (a 1).val (p - (a 1).val)) (min (b 1).val (p - (b 1).val)) = (a 1).val
          by omega, map_sub, powerSeriesEqAdd _ (by omega) le_rfl (by omega),
        powerSeriesEqAdd (a := (b 1).val) _ (by omega) (by omega) (by omega),
        ite_eq_left rfl, ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
      calc _ = ((ZMod.stdAddChar (-(a 0)) - ZMod.stdAddChar (-(b 0))) * y1Impl) *
            ((1 - (ZMod.stdAddChar (-(a 0)) : ℂ)⁻¹ * (ZMod.stdAddChar (-(b 0)))⁻¹) * y2) := by
            linear_combination (y1Impl * y2) * ((ZMod.stdAddChar (-(b 0)) : ℂ)⁻¹ * hw -
              (ZMod.stdAddChar (-(a 0)) : ℂ)⁻¹ * hw')
        _ = (p : ℂ) ^ 2 := by rw [he1, he2Impl]; ring
    ·
      have hExpIdentity_9 : 2 * (a 1).val ≠ p := h2aImpl
      have h2B : 2 * (b 1).val ≠ p := by omega
      obtain ⟨x, x', hxx, hx, hx'⟩ : ∃ x x' : ZMod p, x ≠ x' ∧
          (if (a 1).val < p - (a 1).val then (ZMod.stdAddChar (-(a 0)) : ℂ)
            else (ZMod.stdAddChar (-(a 0)))⁻¹) = ZMod.stdAddChar x ∧
          (if (b 1).val < p - (b 1).val then (ZMod.stdAddChar (-(b 0)) : ℂ)
            else (ZMod.stdAddChar (-(b 0)))⁻¹) = ZMod.stdAddChar x' := by
        have hValuationIff : (a 1).val = (b 1).val → a 1 = b 1 := fun h => ZMod.val_injective p h
        have ihInProof_2 : (a 1).val + (b 1).val = p → a 1 = -(b 1) := fun h => by
          have : (((a 1).val + (b 1).val : ℕ) : ZMod p) = 0 := by rw [h, ZMod.natCast_self]
          push_cast [ZMod.natCast_zmod_val] at this
          exact eq_neg_of_add_eq_zero_left this
        simp only [zModIdentity_136]
        by_cases hAs : (a 1).val < p - (a 1).val <;> by_cases hBs : (b 1).val < p - (b 1).val
        · exact ⟨-(a 0), -(b 0), fun h => hab (inlIdentityEqPow (neg_inj.1 h) (hValuationIff (by omega))),
            by simp [hAs], by simp [hBs]⟩
        · have h1 : a 1 = (-b) 1 := by rw [Pi.neg_apply]; exact ihInProof_2 (by omega)
          exact ⟨-(a 0), b 0, fun h => hab' (inlIdentityEqPow (by rw [Pi.neg_apply, ← h, neg_neg]) h1),
            by simp [hAs], by simp [hBs]⟩
        · have h1 : a 1 = (-b) 1 := by rw [Pi.neg_apply]; exact ihInProof_2 (by omega)
          exact ⟨a 0, -(b 0), fun h => hab' (inlIdentityEqPow (by rw [Pi.neg_apply, h]) h1),
            by simp [hAs], by simp [hBs]⟩
        · exact ⟨a 0, b 0, fun h => hab (inlIdentityEqPow h (hValuationIff (by omega))), by simp [hAs],
            by simp [hBs]⟩
      obtain ⟨y, hy, he⟩ := zModEqP_2 hxx
      refine ⟨_, 1, y, hy, by omega, hlowImpl, ?_⟩
      rw [min_eq_left heq.le, map_sub, powerSeriesEqSub _ hA0Impl hA hExpIdentity_9, heq,
        powerSeriesEqSub _ hB0 hB h2B, hx, hx', he, pow_one]
  ·
    have h2B : 2 * (b 1).val ≠ p := by omega
    refine ⟨_, 0, -(if (b 1).val < p - (b 1).val then ZMod.stdAddChar (b 0)
      else ZMod.stdAddChar (-(b 0))), ?_, by omega, hlowImpl, ?_⟩
    · split_ifs <;> exact Subring.neg_mem _ (zModMemSubring_2 _)
    · rw [min_eq_right hgt.le, map_sub, powerSeriesIdentity_35 _ hA0Impl (by omega) (by omega),
        ite_eq_right (show ¬(min (b 1).val (p - (b 1).val) = 0) by omega),
        powerSeriesEqSub _ hB0 hB h2B, zero_sub,
        zModIdentity_136, pow_zero, neg_mul_neg]
      split_ifs
      · rw [mul_comm, zModEqOne_9]
      · exact zModEqOne_9 _

end Corollaries.GenElimCondition
