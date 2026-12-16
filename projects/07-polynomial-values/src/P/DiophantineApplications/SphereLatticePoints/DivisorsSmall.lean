module

public import P.DiophantineApplications.SphereLatticePoints.FactorialCardConditionCondition

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
open Arithmetic.IntegerPointCounting.Pair

private theorem univGcdDivisibility (x : Fin 3 → ℤ) (i : Fin 3) : univGcd x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

private theorem univGcdPos {x : Fin 3 → ℤ} (hx : x ≠ 0) : 0 < univGcd x := by
  have h0 : 0 ≤ univGcd x := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  refine lt_of_le_of_ne h0 (Ne.symm fun h => hx ?_)
  unfold univGcd at h
  funext i
  simpa using Finset.gcd_eq_zero_iff.1 h i (Finset.mem_univ i)

private theorem univGcdIdentity_2 (x : Fin 3 → ℤ) (i : Fin 3) :
    univGcd x * univGcd_2 x i = x i :=
  Int.mul_ediv_cancel' (univGcdDivisibility x i)

private theorem univGcdEqOne {x : Fin 3 → ℤ} (hx : x ≠ 0) : univGcd (univGcd_2 x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

private theorem univGcdIdentity (x : Fin 3 → ℤ) :
    arithmeticInProof_14 x = univGcd x ^ 2 * arithmeticInProof_14 (univGcd_2 x) := by
  have h : x = univGcd x • univGcd_2 x := funext fun i => (univGcdIdentity_2 x i).symm
  unfold arithmeticInProof_14
  conv_lhs => rw [h]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

private theorem unfoldDotProductLe (x : Fin 3 → ℤ) (i : Fin 3) : |x i| ≤ arithmeticInProof_14 x := by
  have h1 : x i * x i ≤ arithmeticInProof_14 x := by
    unfold arithmeticInProof_14 dotProduct
    exact Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j)) (Finset.mem_univ i)
  calc |x i| ≤ |x i| ^ 2 := Int.le_self_sq _
    _ = x i * x i := by rw [sq, abs_mul_abs_self]
    _ ≤ arithmeticInProof_14 x := h1

private theorem cardLeAdd_15 {m : ℕ} (T : Finset (Fin 3 → ℤ)) (hT : ∀ x ∈ T, arithmeticInProof_14 x = m) :
    (T.card : ℝ) ≤ (2 * m + 1) ^ 3 := by
  have hsub : T ⊆ Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-(m : ℤ)) m := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    have h := unfoldDotProductLe x i
    rw [hT x hx] at h
    exact Finset.mem_Icc.2 (abs_le.1 h)
  have hc := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Int.card_Icc] at hc
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hc
  have h2 : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
  rw [h2] at hc
  exact_mod_cast hc

private theorem cardLePow_74 (measurableSetLeVolume : IteratedPreimageCondition) {m₀ : ℝ → ℕ} (small : CardCondition_47 m₀) {δ : ℝ}
    (hδ : 0 < δ) {n m : ℕ} {g r : ℝ} (hg : 1 ≤ g) (hn : (n : ℝ) = g ^ 2 * m) (hm : 0 < m) (hr : 0 ≤ r)
    (T : Finset (Fin 3 → ℤ)) (hT : ∀ x ∈ T, arithmeticInProof_14 x = m ∧ univGcd x = 1)
    (hd : ∀ x ∈ T, ∀ y ∈ T, ∀ i, |((x i - y i : ℤ) : ℝ)| ≤ r / g) :
    (T.card : ℝ) ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hg2 : 1 ≤ g ^ 2 := one_le_pow₀ hg
  have hmn : (m : ℝ) ≤ n := by rw [hn]; nlinarith
  have hn0Impl : (0 : ℝ) < n := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have h : 0 < n := by exact_mod_cast hn0Impl
    exact_mod_cast h
  have hX : 1 ≤ 1 + r ^ 2 / √(n : ℝ) := le_add_of_nonneg_right (by positivity)
  have hB : (1 : ℝ) ≤ (2 * m₀ δ + 1) ^ 3 :=
    one_le_pow₀ (by linarith [(Nat.cast_nonneg (m₀ δ) : (0 : ℝ) ≤ m₀ δ)])
  have hPowBound_4 : 1 ≤ (n : ℝ) ^ (3 * δ) := Real.one_le_rpow hn1 (by positivity)
  rcases lt_or_ge m (m₀ δ) with hlt | hgeImpl
  · have hmM : (m : ℝ) ≤ m₀ δ := by exact_mod_cast hlt.le
    calc (T.card : ℝ) ≤ (2 * m + 1) ^ 3 := cardLeAdd_15 T fun x hx => (hT x hx).1
      _ ≤ (2 * m₀ δ + 1) ^ 3 := by gcongr
      _ = 1 * (2 * m₀ δ + 1) ^ 3 * 1 * 1 := by ring
      _ ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by gcongr; norm_num
  · set t : ℝ := (m : ℝ) ^ (1 / 4 - δ) with adicAbvAddLeMax_2
    have ht : 0 < t := Real.rpow_pos_of_pos hm' _
    have idealMembershipAddBound : t ^ 4 * (m : ℝ) ^ (4 * δ) = m := by
      rw [adicAbvAddLeMax_2, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm',
        show (1 / 4 - δ) * ((4 : ℕ) : ℝ) + 4 * δ = 1 by push_cast; ring, Real.rpow_one]
    have ht2Impl : t ^ 2 * (m : ℝ) ^ (2 * δ) = √(m : ℝ) := by
      rw [adicAbvAddLeMax_2, ← Real.rpow_natCast, ← Real.rpow_mul hm'.le, ← Real.rpow_add hm', Real.sqrt_eq_rpow]
      congr 1
      push_cast
      ring
    obtain ⟨iteratedPreimage, finsuppSingle_53, hcountImpl⟩ := measurableSetLeVolume m (t / 4) (by positivity)
    have hSLeUniv : ∀ p ∈ T.image iteratedPreimage, (({x ∈ T | iteratedPreimage x = p}).card : ℝ) ≤ (n : ℝ) ^ δ := by
      intro p _
      have hcap := small δ hδ m hgeImpl {x ∈ T | iteratedPreimage x = p} (fun x hx => hT x (Finset.mem_filter.1 hx).1) (by
        intro x hx y hy i
        obtain ⟨hxTImpl, hxp⟩ := Finset.mem_filter.1 hx
        obtain ⟨hyT, hyp⟩ := Finset.mem_filter.1 hy
        have h4 : |((x i - y i : ℤ) : ℝ)| ≤ t := by
          have h := finsuppSingle_53 x y (hT x hxTImpl).1 (hT y hyT).1 (hxp.trans hyp.symm) i
          linarith
        calc ((x i - y i : ℤ) : ℝ) ^ 4 * (m : ℝ) ^ (4 * δ)
            = |((x i - y i : ℤ) : ℝ)| ^ 4 * (m : ℝ) ^ (4 * δ) := by rw [Even.pow_abs ⟨2, rfl⟩]
          _ ≤ t ^ 4 * (m : ℝ) ^ (4 * δ) := by gcongr
          _ = m := idealMembershipAddBound)
      calc _ ≤ (m : ℝ) ^ δ := hcap
        _ ≤ (n : ℝ) ^ δ := Real.rpow_le_rpow hm'.le hmn hδ.le
    have hsum : (T.card : ℝ) ≤ ((T.image iteratedPreimage).card : ℝ) * (n : ℝ) ^ δ := by
      rw [Finset.card_eq_sum_card_image iteratedPreimage T, Nat.cast_sum]
      calc ∑ p ∈ T.image iteratedPreimage, (({x ∈ T | iteratedPreimage x = p}).card : ℝ) ≤ ∑ p ∈ T.image iteratedPreimage, (n : ℝ) ^ δ :=
            Finset.sum_le_sum hSLeUniv
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hg0 : 0 < g := by linarith
    have hpc := hcountImpl (r / g) T (div_nonneg hr hg0.le) (fun x hx => (hT x hx).1) hd
    set a : ℝ := r / g / (t / 4) with mvPowerSeriesSlice
    have hMulIdentity_261 : a * (g * t) = 4 * r := by
      rw [mvPowerSeriesSlice]
      field_simp
    have hNNRealEqBy : √(n : ℝ) = g * √(m : ℝ) := by
      rw [hn, Real.sqrt_mul (by positivity), Real.sqrt_sq hg0.le]
    have hkeyImpl : a ^ 2 * √(n : ℝ) ≤ 16 * r ^ 2 * (n : ℝ) ^ (2 * δ) := by
      have hPowEqRpowLeRpow : (m : ℝ) ^ (2 * δ) ≤ (n : ℝ) ^ (2 * δ) := Real.rpow_le_rpow hm'.le hmn (by positivity)
      have h1 : √(n : ℝ) ≤ g ^ 2 * t ^ 2 * (n : ℝ) ^ (2 * δ) := by
        calc √(n : ℝ) = g * (t ^ 2 * (m : ℝ) ^ (2 * δ)) := by rw [hNNRealEqBy, ht2Impl]
          _ ≤ g ^ 2 * (t ^ 2 * (m : ℝ) ^ (2 * δ)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
          _ ≤ g ^ 2 * (t ^ 2 * (n : ℝ) ^ (2 * δ)) := by gcongr
          _ = _ := by ring
      calc a ^ 2 * √(n : ℝ) ≤ a ^ 2 * (g ^ 2 * t ^ 2 * (n : ℝ) ^ (2 * δ)) := by gcongr
        _ = (a * (g * t)) ^ 2 * (n : ℝ) ^ (2 * δ) := by ring
        _ = 16 * r ^ 2 * (n : ℝ) ^ (2 * δ) := by rw [hMulIdentity_261]; ring
    have hSqrtEqMulNonneg : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn0Impl
    have hN2 : 1 ≤ (n : ℝ) ^ (2 * δ) := Real.one_le_rpow hn1 (by positivity)
    have ha2Impl : a ^ 2 ≤ 16 * (n : ℝ) ^ (2 * δ) * (r ^ 2 / √(n : ℝ)) := by
      rw [mul_div_assoc', le_div_iff₀ hSqrtEqMulNonneg]
      linarith
    have hq : 0 ≤ r ^ 2 / √(n : ℝ) := by positivity
    have hIsIntegralEqBy_6 : ((T.image iteratedPreimage).card : ℝ) ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
      calc ((T.image iteratedPreimage).card : ℝ) ≤ 6 * (a + 2) ^ 2 := hpc
        _ ≤ 12 * a ^ 2 + 48 := by nlinarith [sq_nonneg (a - 2)]
        _ ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by nlinarith
    have hMulBound_47 : (192 : ℝ) ≤ 204 * (2 * m₀ δ + 1) ^ 3 := by linarith
    calc (T.card : ℝ) ≤ ((T.image iteratedPreimage).card : ℝ) * (n : ℝ) ^ δ := hsum
      _ ≤ 192 * (n : ℝ) ^ (2 * δ) * (1 + r ^ 2 / √(n : ℝ)) * (n : ℝ) ^ δ := by gcongr
      _ = 192 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by
        rw [show 3 * δ = 2 * δ + δ by ring, Real.rpow_add hn0Impl]
        ring
      _ ≤ 204 * (2 * m₀ δ + 1) ^ 3 * (n : ℝ) ^ (3 * δ) * (1 + r ^ 2 / √(n : ℝ)) := by gcongr

theorem divisorsSmall : CardConditionFactorialCondition_3 := by
  intro divisors measurableSetLeVolume m₀ small ε hε n hn r hr S hS hd
  have hδ : 0 < ε / 8 := by positivity
  have hn0Impl : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : ∀ x ∈ S, x ≠ 0 := by
    intro x hx h0
    have h : (n : ℤ) = 0 := by rw [← hS x hx, h0]; simp [arithmeticInProof_14]
    omega
  have hper : ∀ g ∈ S.image univGcd, (({x ∈ S | univGcd x = g}).card : ℝ) ≤
      204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) := by
    intro g hg
    obtain ⟨x₀, hx₀, hMemImage_5⟩ := Finset.mem_image.1 hg
    have hGPos : 0 < g := hMemImage_5 ▸ univGcdPos (hx0 x₀ hx₀)
    have hnorm : ∀ x ∈ S, univGcd x = g → (n : ℤ) = g ^ 2 * arithmeticInProof_14 (univGcd_2 x) := fun x hx hxg => by
      rw [← hS x hx, univGcdIdentity x, hxg]
    have hs0 : 0 ≤ arithmeticInProof_14 (univGcd_2 x₀) := by
      unfold arithmeticInProof_14 dotProduct
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
    set m : ℕ := (arithmeticInProof_14 (univGcd_2 x₀)).toNat
    have mulRightInProof : (m : ℤ) = arithmeticInProof_14 (univGcd_2 x₀) := Int.toNat_of_nonneg hs0
    have hnm : (n : ℤ) = g ^ 2 * m := by rw [mulRightInProof]; exact hnorm x₀ hx₀ hMemImage_5
    have hm : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hnm
        simp at hnm
        omega
      · exact h
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hGPos.ne'
    have hsq : ∀ x ∈ S, univGcd x = g → arithmeticInProof_14 (univGcd_2 x) = m := fun x hx hxg =>
      mul_left_cancel₀ hg2 ((hnorm x hx hxg).symm.trans hnm)
    have hinj : Set.InjOn univGcd_2
        (({x ∈ S | univGcd x = g} : Finset (Fin 3 → ℤ)) : Set (Fin 3 → ℤ)) := by
      intro x hx y hy hxy
      obtain ⟨-, hxg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hx)
      obtain ⟨-, hyg⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
      funext i
      calc x i = univGcd x * univGcd_2 x i := (univGcdIdentity_2 x i).symm
        _ = univGcd y * univGcd_2 y i := by rw [hxg, hyg, hxy]
        _ = y i := univGcdIdentity_2 y i
    rw [← Finset.card_image_of_injOn hinj]
    have hMulBound_24 : (0 : ℝ) < g := by exact_mod_cast hGPos
    refine cardLePow_74 measurableSetLeVolume small hδ (g := (g : ℝ)) (by exact_mod_cast hGPos) ?_ hm hr _ ?_ ?_
    · have h := congrArg (Int.cast : ℤ → ℝ) hnm
      push_cast at h
      exact h
    · intro x' hx'
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨hxS, hxg⟩ := Finset.mem_filter.1 hx
      exact ⟨hsq x hxS hxg, univGcdEqOne (hx0 x hxS)⟩
    · intro x' hx' y' hy' i
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hx'
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hy'
      obtain ⟨hxS, hxg⟩ := Finset.mem_filter.1 hx
      obtain ⟨hyS, hyg⟩ := Finset.mem_filter.1 hy
      have he : ((x i - y i : ℤ) : ℝ) = (g : ℝ) * ((univGcd_2 x i - univGcd_2 y i : ℤ) : ℝ) := by
        rw [← univGcdIdentity_2 x i, ← univGcdIdentity_2 y i, hxg, hyg]
        push_cast
        ring
      have h := hd x hxS y hyS i
      rw [he, abs_mul, abs_of_pos hMulBound_24] at h
      rw [le_div_iff₀ hMulBound_24]
      linarith
  have hG : ((S.image univGcd).card : ℝ) ≤ factorialInProof_8 (ε / 8) * (n : ℝ) ^ (ε / 8) := by
    have hle : (S.image univGcd).card ≤ n.divisors.card := by
      apply Finset.card_le_card_of_injOn Int.toNat
      · intro g hg
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have hpos := univGcdPos (hx0 x hx)
        rw [Finset.mem_coe, Nat.mem_divisors]
        refine ⟨?_, hn.ne'⟩
        have hdvd : univGcd x ∣ (n : ℤ) := by
          rw [← hS x hx, univGcdIdentity x]
          exact Dvd.intro (univGcd x * arithmeticInProof_14 (univGcd_2 x)) (by ring)
        rw [← Int.natCast_dvd_natCast, Int.toNat_of_nonneg hpos.le]
        exact hdvd
      · intro a ha b hb hab
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
        have hxp := univGcdPos (hx0 x hx)
        have hyp := univGcdPos (hx0 y hy)
        omega
    calc ((S.image univGcd).card : ℝ) ≤ n.divisors.card := by exact_mod_cast hle
      _ ≤ _ := divisors _ hδ n hn
  have hD : 0 ≤ factorialInProof_8 (ε / 8) := by
    unfold factorialInProof_8
    positivity
  have hX : 0 ≤ 1 + r ^ 2 / √(n : ℝ) := by positivity
  have hC : 0 ≤ factorialInProof_91 m₀ ε := by
    unfold factorialInProof_91
    positivity
  have hpowImpl : (n : ℝ) ^ (4 * (ε / 8)) ≤ (n : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc (S.card : ℝ) = ∑ g ∈ S.image univGcd, (({x ∈ S | univGcd x = g}).card : ℝ) := by
        rw [Finset.card_eq_sum_card_image univGcd S, Nat.cast_sum]
    _ ≤ ∑ g ∈ S.image univGcd,
          204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) :=
        Finset.sum_le_sum hper
    _ = ((S.image univGcd).card : ℝ) *
          (204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ factorialInProof_8 (ε / 8) * (n : ℝ) ^ (ε / 8) *
          (204 * (2 * m₀ (ε / 8) + 1) ^ 3 * (n : ℝ) ^ (3 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ))) := by
        gcongr
    _ = factorialInProof_91 m₀ ε * (n : ℝ) ^ (4 * (ε / 8)) * (1 + r ^ 2 / √(n : ℝ)) := by
        rw [factorialInProof_91, show 4 * (ε / 8) = ε / 8 + 3 * (ε / 8) by ring, Real.rpow_add hn0Impl]
        ring
    _ ≤ factorialInProof_91 m₀ ε * (n : ℝ) ^ ε * (1 + r ^ 2 / √(n : ℝ)) := by gcongr

end Arithmetic.IntegerPointCounting.OrderLinearOrderCondition
