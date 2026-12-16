module
public import P.SerreUniformityBounds.WeilRepresentationForms.CorollariesCondition2

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Real UpperHalfPlane Corollaries
open scoped Classical

namespace PrimeZModCondition_25

private lemma expBound_173 {x : ℝ} (hx : 1 ≤ x) : exp (-x) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp x
  have hpos := Real.exp_pos x
  rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num)]
  linarith

private lemma gaussianRealLeExp (κ : ℝ) (hκ : 0 < κ) (N : ℕ) (hr : exp (-(κ * N / 2)) ≤ 1 / 2) :
    Summable (fun m : ℤ => if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ∧
      ∑' m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ≤ 4 * exp (-(κ * N ^ 2 / 2)) := by
  set r := exp (-(κ * N / 2)) with aevalCoeff_6
  set C := exp (-(κ * N ^ 2 / 2)) with hvalidInProof
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by linarith
  have hC0Impl : 0 ≤ C := (Real.exp_pos _).le
  have hExpIdentity_4 : Summable (fun n : ℕ => C * r ^ n) := (summable_geometric_of_lt_one hr0 hr1).mul_left C
  have hSummableIdentity_12 : Summable (fun n : ℕ => C * r ^ (n + 1)) :=
    (hExpIdentity_4.comp_injective (add_left_injective 1) : _)
  have hh : Summable (fun m : ℤ => C * r ^ m.natAbs) := by
    apply Summable.of_nat_of_neg_add_one
    · simpa using hExpIdentity_4
    · refine hSummableIdentity_12.congr (fun n => ?_)
      congr 2
  have hle : ∀ m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) ≤ C * r ^ m.natAbs := by
    intro m
    split_ifs with hm
    · rw [aevalCoeff_6, hvalidInProof, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.2
      have ha : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [ha]
      have hN : (N : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
      have hsq : (m : ℝ) ^ 2 = |(m : ℝ)| ^ 2 := (sq_abs _).symm
      have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [hsq]
      nlinarith [mul_le_mul_of_nonneg_left hN hκ.le, mul_le_mul_of_nonneg_left hN inlInr,
        mul_le_mul_of_nonneg_left hN (abs_nonneg (m : ℝ))]
    · exact mul_nonneg hC0Impl (pow_nonneg hr0 _)
  have houseNonneg : ∀ m : ℤ, 0 ≤ (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0) := by
    intro m; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  have hs := Summable.of_nonneg_of_le houseNonneg hle hh
  refine ⟨hs, ?_⟩
  calc ∑' m : ℤ, (if (N : ℤ) ≤ |m| then exp (-κ * m ^ 2) else 0)
      ≤ ∑' m : ℤ, C * r ^ m.natAbs := hs.tsum_le_tsum hle hh
    _ = ∑' n : ℕ, C * r ^ n + ∑' n : ℕ, C * r ^ (n + 1) := by
        rw [tsum_of_nat_of_neg_add_one]
        · congr 1
        · simpa using hExpIdentity_4
        · exact hSummableIdentity_12.congr (fun n => by congr 2)
    _ ≤ ∑' n : ℕ, C * r ^ n + ∑' n : ℕ, C * r ^ n := by
        refine add_le_add le_rfl ?_
        exact hSummableIdentity_12.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hr0 hr1.le (Nat.le_succ n)) hC0Impl) hExpIdentity_4
    _ = 2 * (C * (1 - r)⁻¹) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1]; ring
    _ ≤ 4 * C := by
        have h1 : (1 - r)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
        nlinarith


private lemma termEqExp (p : ℕ) (τ : ℍ) (m : ℤ) :
    ‖Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p))‖ =
      exp (-(2 * π * τ.im / (48 * p)) * m ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  have h : (2 * π * Complex.I * τ * m ^ 2 / (48 * p) : ℂ) =
      ((2 * π * m ^ 2 / (48 * p) : ℝ) : ℂ) * (Complex.I * τ) := by
    push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.I_mul_re, UpperHalfPlane.coe_im]
  ring

private lemma mEqMul_4 {p : ℕ} (hp : p.Prime) (hmarkedImpl : 100 ≤ p) {m m' : ℤ}
    (zMod_269 : (m : ZMod 48) = m') (hpmImpl : (m : ZMod p) = m') : m = m' ∨ 48 * (p : ℤ) ≤ |m - m'| := by
  have hcop : IsCoprime (48 : ℤ) p := by
    have h : Nat.Coprime 48 p := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).2
      (fun hd => by have := Nat.le_of_dvd (by norm_num) hd; omega))
    exact_mod_cast Nat.isCoprime_iff_coprime.2 h
  have hSubEqZMod : (48 : ℤ) ∣ m' - m := by exact_mod_cast (ZMod.intCast_eq_intCast_iff_dvd_sub m m' 48).1 zMod_269
  have dp : (p : ℤ) ∣ m' - m := (ZMod.intCast_eq_intCast_iff_dvd_sub m m' p).1 hpmImpl
  obtain ⟨k, hk⟩ := hcop.mul_dvd hSubEqZMod dp
  rcases eq_or_ne k 0 with rfl | hk0Impl
  · left; linarith
  · right
    have h1 : 1 ≤ |k| := Int.one_le_abs hk0Impl
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rw [show m - m' = -(48 * p * k) by linarith, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℤ) ≤ 48 * p)]
    nlinarith

private lemma expLeZMod_2 {p : ℕ} [hpf : Fact p.Prime] (hmarkedImpl : 100 ≤ p) (c : ZMod 48) (τ : ℍ)
    (hy : 4 / 5 ≤ τ.im) (m₀ : ℤ) (hc : (m₀ : ZMod 48) = c) (hm : |m₀| ≤ 12 * p) :
    9 / 10 * exp (-(2 * π * τ.im / (48 * p)) * m₀ ^ 2) ≤ ‖zModExp_2 c τ (m₀ : ZMod p)‖ := by
  set β := 2 * π * τ.im / (48 * p) with hβ
  have hp1 : (100 : ℝ) ≤ p := by exact_mod_cast hmarkedImpl
  have filterInProof_54 : 0 < β := by rw [hβ]; have := Real.pi_pos; positivity
  have integerInProof_18 : β * p = π * τ.im / 24 := by rw [hβ]; field_simp; ring
  set f : ℤ → ℂ := fun m => if (m : ZMod 48) = c ∧ (m : ZMod p) = (m₀ : ZMod p) then
    Complex.exp (2 * π * Complex.I * τ * m ^ 2 / (48 * p)) else 0 with hf
  have hθ : zModExp_2 c τ (m₀ : ZMod p) = ∑' m, f m := rfl
  set g : ℤ → ℝ := fun m => if ((36 * p : ℕ) : ℤ) ≤ |m| then exp (-β * m ^ 2) else 0 with hg
  have hr : exp (-(β * ((36 * p : ℕ) : ℝ) / 2)) ≤ 1 / 2 := by
    apply expBound_173
    push_cast
    nlinarith [Real.pi_gt_three]
  obtain ⟨hgs, hgt⟩ := gaussianRealLeExp β filterInProof_54 (36 * p) hr
  have hbound : ∀ m, ‖(if m = m₀ then 0 else f m)‖ ≤ g m := by
    intro m
    have hg0 : 0 ≤ g m := by
      rw [hg]; dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
    by_cases hmm : m = m₀
    · simpa [hmm] using hg0
    simp only [hmm, ↓reduceIte]
    rw [hf]
    dsimp only
    split_ifs with hcondImpl
    · rcases mEqMul_4 hpf.out hmarkedImpl (hcondImpl.1.trans hc.symm) hcondImpl.2 with h | h
      · exact absurd h hmm
      · have pointsInProof_13 : ((36 * p : ℕ) : ℤ) ≤ |m| := by
          push_cast
          have h3 := abs_sub_le m 0 m₀
          simp only [sub_zero, zero_sub, abs_neg] at h3
          linarith
        rw [hg]
        dsimp only
        simp only [pointsInProof_13, ↓reduceIte]
        rw [termEqExp]
    · simpa using hg0
  have hsuImpl : Summable (Function.update f m₀ 0) := by
    refine Summable.of_norm_bounded hgs (fun m => ?_)
    rw [Function.update_apply]
    exact hbound m
  have hsplit := hsuImpl.tsum_eq_add_tsum_ite' m₀
  have hfm : f m₀ = Complex.exp (2 * π * Complex.I * τ * m₀ ^ 2 / (48 * p)) := by
    rw [hf]; dsimp only; simp only [hc, and_self, ↓reduceIte]
  have hExpEqBy_68 : ‖∑' m, (if m = m₀ then 0 else f m)‖ ≤ 4 * exp (-(β * ((36 * p : ℕ) : ℝ) ^ 2 / 2)) := by
    have hsn : Summable (fun m => ‖(if m = m₀ then 0 else f m)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hgs
    calc _ ≤ ∑' m, ‖(if m = m₀ then 0 else f m)‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' m, g m := hsn.tsum_le_tsum hbound hgs
      _ ≤ _ := hgt
  have hmainImpl : ‖f m₀‖ = exp (-β * m₀ ^ 2) := by rw [hfm, termEqExp]
  have hm2Impl : (m₀ : ℝ) ^ 2 ≤ 144 * (p : ℝ) ^ 2 := by
    have h' : |(m₀ : ℝ)| ≤ 12 * p := by exact_mod_cast hm
    have := sq_abs (m₀ : ℝ)
    nlinarith [abs_nonneg (m₀ : ℝ)]
  have htail : 4 * exp (-(β * ((36 * p : ℕ) : ℝ) ^ 2 / 2)) ≤ 1 / 10 * exp (-β * m₀ ^ 2) := by
    push_cast
    set X := β * (p : ℝ) ^ 2 with hX
    have hSubNeSubNeZero_6 : 10 ≤ X := by
      rw [hX, show β * (p : ℝ) ^ 2 = (β * p) * p by ring, integerInProof_18,
        show π * τ.im / 24 * p = π * (τ.im * p) / 24 by ring]
      have h1 : 80 ≤ τ.im * p := by nlinarith
      have h2 : 240 ≤ π * (τ.im * p) := by nlinarith [Real.pi_gt_three]
      linarith
    have e1 : exp (-(β * (36 * (p : ℝ)) ^ 2 / 2)) = exp (-(648 * X)) := by rw [hX]; ring_nf
    have e2 : exp (-(144 * X)) ≤ exp (-β * m₀ ^ 2) := by
      apply Real.exp_le_exp.2; rw [hX]; nlinarith
    have e3Impl : exp (-(144 * X)) = exp (504 * X) * exp (-(648 * X)) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := Real.add_one_le_exp (504 * X)
    have e5 := Real.exp_pos (-(648 * X))
    rw [e1]
    nlinarith
  rw [hθ, hsplit, ← hmainImpl]
  have htriImpl : ‖f m₀‖ ≤ ‖f m₀ + ∑' m, (if m = m₀ then 0 else f m)‖ +
      ‖∑' m, (if m = m₀ then 0 else f m)‖ := by
    simpa using norm_add_le (f m₀ + ∑' m, (if m = m₀ then 0 else f m))
      (-∑' m, (if m = m₀ then 0 else f m))
  rw [hmainImpl] at htriImpl ⊢
  linarith

end PrimeZModCondition_25

open PrimeZModCondition_25 in
theorem hmarkedModularGroup : PrimeZModCondition_25 := by
  intro p hpf c τ hmarkedImpl hτ
  have hy : 4 / 5 ≤ τ.im := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    have h0 := τ.im_pos
    nlinarith
  have hp1 : (100 : ℝ) ≤ p := by exact_mod_cast hmarkedImpl
  set β' := 4 * π * τ.im / (48 * p) with hβ'
  have hValueNeZero_48 : 0 < β' := by rw [hβ']; have := Real.pi_pos; have := τ.im_pos; positivity
  have hMulEqFieldSimp_16 : β' * p = π * τ.im / 12 := by rw [hβ']; field_simp; ring
  have hpy : 240 ≤ π * (τ.im * p) := by
    have h1 : 80 ≤ τ.im * p := by nlinarith
    nlinarith [Real.pi_gt_three]
  set S : Finset ℤ := (Finset.Icc (-(12 * p : ℤ)) (12 * p)).filter (fun m => (m : ZMod 48) = c)
    with hS
  set g : ℤ → ℝ := fun m => if ((12 * p : ℕ) : ℤ) ≤ |m| then exp (-β' * m ^ 2) else 0 with hg
  have hr : exp (-(β' * ((12 * p : ℕ) : ℝ) / 2)) ≤ 1 / 2 := by
    apply expBound_173
    push_cast
    rw [show β' * (12 * p) / 2 = 6 * (β' * p) by ring, hMulEqFieldSimp_16]
    nlinarith [Real.pi_gt_three]
  obtain ⟨hgs, hgt⟩ := gaussianRealLeExp β' hValueNeZero_48 (12 * p) hr
  have hg0 : ∀ m, 0 ≤ g m := fun m => by
    rw [hg]; dsimp only; split_ifs <;> [exact (Real.exp_pos _).le; exact le_rfl]
  set F : ℤ → ℝ := fun m => (if m ∈ S then exp (-β' * m ^ 2) else 0) + g m with hF
  have hSummableIdentity_11 : Summable (fun m : ℤ => if m ∈ S then exp (-β' * m ^ 2) else 0) :=
    summable_of_ne_finset_zero (s := S) (fun m hm => by simp [hm])
  have hFs : Summable F := hSummableIdentity_11.add hgs
  have hF0 : ∀ m, 0 ≤ F m := fun m => by
    rw [hF]; dsimp only
    have := hg0 m
    split_ifs <;> [have := Real.exp_pos (-β' * m ^ 2); skip] <;> linarith
  set i : ℤ → ℤ := fun k => (c.val : ℤ) + 48 * k with hi
  have hinj : Function.Injective i := fun a b h => by simp only [hi] at h; omega
  have hptImpl : ∀ k : ℤ, exp (-β' * ((c.val : ℝ) + 48 * k) ^ 2) ≤ F (i k) := by
    intro k
    have hcast : ((i k : ℤ) : ℝ) = (c.val : ℝ) + 48 * k := by simp [hi]
    have hmodImpl : ((i k : ℤ) : ZMod 48) = c := by
      have h1 : ((i k : ℤ) : ZMod 48) = ((c.val : ℤ) : ZMod 48) :=
        (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 48).2 ⟨-k, by simp only [hi]; push_cast; ring⟩
      rw [h1, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hF]
    dsimp only
    rw [← hcast]
    by_cases hk : |i k| ≤ 12 * p
    · have hmem : i k ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨abs_le.1 hk, hmodImpl⟩
      simp only [hmem, ↓reduceIte]
      linarith [hg0 (i k)]
    · have hgtImpl : ((12 * p : ℕ) : ℤ) ≤ |i k| := by push_cast; linarith
      have hgi : g (i k) = exp (-β' * ((i k : ℤ) : ℝ)  ^ 2) := by
        rw [hg]; dsimp only; simp only [hgtImpl, ↓reduceIte]
      rw [hgi]
      split_ifs <;> [have := Real.exp_pos (-β' * ((i   k : ℤ) : ℝ) ^ 2); skip] <;> linarith
  have mulIdentity_8 : Summable (fun k : ℤ => exp (-β' * ((c.val : ℝ) + 48 * k) ^ 2)) :=
    Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) hptImpl (hFs.comp_injective hinj)
  have hG : expInProof_41 c β' ≤ ∑ m ∈ S, exp (-β' * m ^ 2) + ∑' m, g m := by
    have h1 : expInProof_41 c β' ≤ ∑' m, F m :=
      Summable.tsum_le_tsum_of_inj i hinj (fun m _ => hF0 m) hptImpl mulIdentity_8 hFs
    have h2 : (∑ m ∈ S, if m ∈ S then exp (-β' * (m : ℝ) ^ 2) else 0) =
        ∑ m ∈ S, exp (-β' * (m : ℝ) ^ 2) :=
      Finset.sum_congr rfl (fun m hm => by simp only [hm, ↓reduceIte])
    rw [hF, hSummableIdentity_11.tsum_add hgs, tsum_eq_sum (s := S) (fun m hm => by simp [hm]), h2] at h1
    exact h1
  have hcSImpl : (c.val : ℤ) ∈ S := by
    have := ZMod.val_lt c
    rw [hS, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hA0Impl : ∀ m ∈ S, 0 ≤ exp (-β' * (m : ℝ) ^ 2) := fun m _ => (Real.exp_pos _).le
  have hcle : exp (-β' * ((c.val : ℤ) : ℝ) ^ 2) ≤ ∑ m ∈ S, exp (-β' * m ^ 2) :=
    Finset.single_le_sum hA0Impl hcSImpl
  have htail : ∑' m, g m ≤ 1 / 10 * exp (-β' * ((c.val : ℤ) : ℝ) ^ 2) := by
    refine hgt.trans ?_
    push_cast
    set X := β' * (p : ℝ) ^ 2 with hX
    have hByIdentity_707 : 20 ≤ X := by
      rw [hX, show β' * (p : ℝ) ^ 2 = (β' * p) * p by ring, hMulEqFieldSimp_16,
        show π * τ.im / 12 * p = π * (τ.im * p) / 12 by ring]
      linarith
    have hcvImpl : ((c.val : ℕ) : ℝ) ^ 2 ≤ (p : ℝ) ^ 2 := by
      have := ZMod.val_lt c
      have h' : ((c.val : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : c.val ≤ p)
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) h' 2
    have e1 : exp (-(β' * (12 * (p : ℝ)) ^ 2 / 2)) = exp (-(72 * X)) := by rw [hX]; ring_nf
    have e2 : exp (-X) ≤ exp (-β' * ((c.val : ℕ) : ℝ) ^ 2) := by
      apply Real.exp_le_exp.2; rw [hX]; nlinarith
    have e3Impl : exp (-X) = exp (71 * X) * exp (-(72 * X)) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := Real.add_one_le_exp (71 * X)
    have e5 := Real.exp_pos (-(72 * X))
    rw [e1]
    nlinarith
  have htermImpl : ∀ m ∈ S, 81 / 100 * exp (-β' * (m : ℝ) ^ 2) ≤
      ‖zModExp_2 c τ ((m : ℤ) : ZMod p)‖ ^ 2 := by
    intro m hm
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hm
    have h := expLeZMod_2 hmarkedImpl c τ hy m hm.2 (abs_le.2 hm.1)
    have hsq : 81 / 100 * exp (-β' * (m : ℝ) ^ 2) =
        (9 / 10 * exp (-(2 * π * τ.im / (48 * p)) * m ^ 2)) ^ 2 := by
      rw [mul_pow, sq (exp _), ← Real.exp_add, hβ']
      congr 1 <;> [norm_num; ring_nf]
    rw [hsq]
    exact pow_le_pow_left₀ (by positivity) h 2
  have hInjOnEqBy_3 : Set.InjOn (fun m : ℤ => (m : ZMod p)) S := by
    intro x hx y hy' hxy
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hx hy'
    rcases mEqMul_4 hpf.out hmarkedImpl (hx.2.trans hy'.2.symm) hxy with h | h
    · exact h
    · exfalso
      rcases le_abs'.1 h with h' | h' <;> omega
  have hA : 81 / 100 * ∑ m ∈ S, exp (-β' * (m : ℝ) ^ 2) ≤
      ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ m ∈ S, 81 / 100 * exp (-β' * (m : ℝ) ^ 2)
        ≤ ∑ m ∈ S, ‖zModExp_2 c τ ((m : ℤ) : ZMod p)‖ ^ 2 := Finset.sum_le_sum htermImpl
      _ = ∑ x ∈ S.image (fun m : ℤ => (m : ZMod p)), ‖zModExp_2 c τ x‖ ^ 2 :=
          (Finset.sum_image (f := fun x => ‖zModExp_2 c τ x‖ ^ 2) hInjOnEqBy_3).symm
      _ ≤ ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun x => by positivity)
  have hsum : 0 ≤ ∑ x : ZMod p, ‖zModExp_2 c τ x‖ ^ 2 := by positivity
  linarith


end Arithmetic.Variants.ModularFormHeights
