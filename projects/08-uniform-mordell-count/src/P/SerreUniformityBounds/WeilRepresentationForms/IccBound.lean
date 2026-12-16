import Mathlib

open Finset Real

namespace Corollaries.DvdOfDvdMulRightOfGcdOneIocFilterTheory

lemma filterIdentity_45 {α β M : Type*} [Fintype M] [DecidableEq M]
    (S : Finset α) (T : Finset β) (F : α → M) (G : β → M) :
    ((S ×ˢ T).filter fun z => F z.1 = G z.2).card =
      ∑ c, (S.filter fun a => F a = c).card * (T.filter fun b => G b = c).card := by
  rw [card_eq_sum_card_fiberwise (f := fun z => F z.1) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun c _ => ?_
  rw [← card_product]
  congr 1
  ext ⟨a, b⟩
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨⟨ha, hb⟩, h⟩, rfl⟩
    exact ⟨⟨ha, rfl⟩, hb, h.symm⟩
  · rintro ⟨⟨ha, rfl⟩, hb, h⟩
    exact ⟨⟨⟨ha, hb⟩, h.symm⟩, rfl⟩

lemma filterBound_11 {α β M : Type*} [Fintype M] [DecidableEq M]
    (S : Finset α) (T : Finset β) (F : α → M) (G : β → M) :
    2 * ((S ×ˢ T).filter fun z => F z.1 = G z.2).card ≤
      ((S ×ˢ S).filter fun z => F z.1 = F z.2).card + ((T ×ˢ T).filter fun z => G z.1 = G z.2).card := by
  rw [filterIdentity_45, filterIdentity_45, filterIdentity_45, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun c _ => ?_
  set x := (S.filter fun a => F a = c).card
  set y := (T.filter fun b => G b = c).card
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

lemma cardLeAdd_12 (S : Finset ℤ) (b m : ℤ) (hb : 0 ≤ b) (hm : 0 < m)
    (hS : ∀ u ∈ S, -b ≤ u ∧ u ≤ b) (hd : ∀ u ∈ S, ∀ u' ∈ S, m ∣ u - u') :
    (S.card : ℝ) ≤ 2 * b / m + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hNeInProof
  · have : (0 : ℝ) ≤ 2 * b / m := div_nonneg (by exact_mod_cast (by linarith : (0 : ℤ) ≤ 2 * b))
      (by exact_mod_cast hm.le)
    simp only [card_empty, Nat.cast_zero]
    linarith
  · set u₀ := S.min' hNeInProof
    have minimalPeriodInProof := S.min'_mem hNeInProof
    set N := 2 * b / m
    have hcard : S.card ≤ (Icc 0 N).card := by
      refine card_le_card_of_injOn (fun u => (u - u₀) / m) (fun u hu => ?_)
        (fun u hu u' hu' h => ?_)
      · have h0 : u₀ ≤ u := S.min'_le u hu
        have h1 := hS u hu
        have h2 := hS u₀ minimalPeriodInProof
        simp only [coe_Icc, Set.mem_Icc]
        exact ⟨Int.ediv_nonneg (by linarith) hm.le, Int.ediv_le_ediv hm (by linarith)⟩
      · have e1 := Int.ediv_mul_cancel (hd u hu u₀ minimalPeriodInProof)
        have e2 := Int.ediv_mul_cancel (hd u' hu' u₀ minimalPeriodInProof)
        simp only at h
        rw [h] at e1
        linarith
    have hN : ((N * m : ℤ) : ℝ) ≤ ((2 * b : ℤ) : ℝ) := by exact_mod_cast Int.ediv_mul_le (2 * b) hm.ne'
    push_cast at hN
    have hN' : (N : ℝ) ≤ 2 * b / m := by rw [le_div_iff₀ (by exact_mod_cast hm)]; exact hN
    rw [Int.card_Icc] at hcard
    have inlInr : 0 ≤ N := Int.ediv_nonneg (by linarith) hm.le
    have h3 : (S.card : ℤ) ≤ N + 1 := by omega
    have h4 : (S.card : ℝ) ≤ N + 1 := by exact_mod_cast h3
    linarith

lemma iccLeGcd (x y N b : ℤ) (hx : x ≠ 0) (hb : 0 ≤ b) :
    (((Icc (-b) b ×ˢ Icc (-b) b).filter fun w => x * w.2 - y * w.1 = N).card : ℝ) ≤
      2 * b * Int.gcd x y / |(x : ℝ)| + 1 := by
  set W := (Icc (-b) b ×ˢ Icc (-b) b).filter fun w => x * w.2 - y * w.1 = N
  have hg : 0 < Int.gcd x y := Int.gcd_pos_of_ne_zero_left y hx
  have hgzImpl : ((Int.gcd x y : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hxg := Int.ediv_mul_cancel (Int.gcd_dvd_left x y)
  have hyg := Int.ediv_mul_cancel (Int.gcd_dvd_right x y)
  have hcop := Int.gcd_div_gcd_div_gcd hg
  set g : ℤ := ((Int.gcd x y : ℕ) : ℤ) with hgdef
  set x' := x / g
  set y' := y / g
  have hx' : x' ≠ 0 := by rintro h; rw [h, zero_mul] at hxg; exact hx hxg.symm
  have himgImpl : (W.image Prod.fst).card = W.card := by
    refine card_image_of_injOn fun w hw w' hw' h => ?_
    simp only [W, coe_filter, Set.mem_ofPred_eq] at hw hw'
    replace h : w.1 = w'.1 := h
    have : x * w.2 = x * w'.2 := by rw [h] at hw; linarith [hw.2, hw'.2]
    exact Prod.ext h (mul_left_cancel₀ hx this)
  have hres := cardLeAdd_12 (W.image Prod.fst) b |x'| hb (abs_pos.2 hx') (fun u hu => ?_)
    (fun u hu u' hu' => ?_)
  · rw [himgImpl] at hres
    have hxr : (x : ℝ) = x' * g := by exact_mod_cast hxg.symm
    have hg0 : (0 : ℝ) < g := by rw [hgdef]; exact_mod_cast hg
    have hgr : ((Int.gcd x y : ℕ) : ℝ) = g := by rw [hgdef]; push_cast; rfl
    rw [hgr, hxr, abs_mul, abs_of_pos hg0]
    have : (2 * b / |(x' : ℝ)| : ℝ) = 2 * b * g / (|(x' : ℝ)| * g) := by field_simp
    push_cast at hres
    linarith
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    simp only [W, mem_filter, mem_product, mem_Icc] at hw
    exact hw.1.1
  · obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
    obtain ⟨w', hw', rfl⟩ := mem_image.1 hu'
    simp only [W, mem_filter] at hw hw'
    have h1 : x' * g * (w.2 - w'.2) = y' * g * (w.1 - w'.1) := by rw [hxg, hyg]; linarith [hw.2, hw'.2]
    have h2 : x' * (w.2 - w'.2) = y' * (w.1 - w'.1) := by
      apply mul_right_cancel₀ hgzImpl; linarith [h1]
    have h3 : x' ∣ y' * (w.1 - w'.1) := ⟨_, h2.symm⟩
    exact (abs_dvd _ _).2 (Int.dvd_of_dvd_mul_right_of_gcd_one h3 hcop)

lemma iccBound_5 (a : ℕ) (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) :
    ∑ x ∈ (Icc (-(a : ℤ)) a).filter (· ≠ 0), g x.natAbs ≤ 2 * ∑ n ∈ Icc 1 a, g n := by
  rw [sum_comp, mul_sum]
  calc _ ≤ ∑ n ∈ ((Icc (-(a : ℤ)) a).filter (· ≠ 0)).image Int.natAbs, 2 * g n := by
        refine sum_le_sum fun n _ => ?_
        rw [nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hg n)
        have hsub : ((Icc (-(a : ℤ)) a).filter (· ≠ 0)).filter (fun x => x.natAbs = n) ⊆
            {(n : ℤ), -(n : ℤ)} := by
          intro x hx
          simp only [mem_filter] at hx
          rcases Int.natAbs_eq x with h | h <;> rw [h, hx.2] <;> simp
        have := (card_le_card hsub).trans (card_insert_le _ _)
        simp only [card_singleton] at this
        exact_mod_cast this
    _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) (fun n _ _ => by linarith [hg n])
        obtain ⟨x, hx, rfl⟩ := mem_image.1 hn
        simp only [mem_filter, mem_Icc] at hx
        simp only [mem_Icc]
        omega

lemma iccLeLog_8 (a : ℕ) : ∑ d ∈ Icc 1 a, (1 / (d : ℝ)) ≤ 1 + log a := by
  have h := harmonic_le_one_add_log a
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

lemma iccBound_17 (a d : ℕ) :
    (((Icc 1 a).filter fun m => d ∣ m).card : ℝ) ≤ a / d := by
  have : Icc 1 a = Ioc 0 a := by ext; simp only [mem_Icc, mem_Ioc]; omega
  rw [this, Nat.Ioc_filter_dvd_card_eq_div]
  exact Nat.cast_div_le

lemma iccBound_18 (a d : ℕ) (hd : 0 < d) :
    ∑ n ∈ (Icc 1 a).filter (fun n => d ∣ n), (1 / (n : ℝ)) ≤ (∑ e ∈ Icc 1 a, (1 / (e : ℝ))) / d := by
  have hsub : (Icc 1 a).filter (fun n => d ∣ n) ⊆ (Icc 1 a).image (fun e => d * e) := by
    intro n hn
    simp only [mem_filter, mem_Icc] at hn
    obtain ⟨⟨h1, h2⟩, e, rfl⟩ := hn
    refine mem_image.2 ⟨e, ?_, rfl⟩
    simp only [mem_Icc]
    refine ⟨?_, le_trans (Nat.le_mul_of_pos_left e hd) h2⟩
    rcases Nat.eq_zero_or_pos e with rfl | h
    · simp at h1
    · exact h
  calc _ ≤ ∑ n ∈ (Icc 1 a).image (fun e => d * e), (1 / (n : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ∑ e ∈ Icc 1 a, (1 / ((d * e : ℕ) : ℝ)) :=
        sum_image (fun e _ e' _ h => Nat.eq_of_mul_eq_mul_left hd h)
    _ = _ := by
        rw [sum_div]
        refine sum_congr rfl fun e _ => ?_
        push_cast
        ring

lemma iccLeLog_6 (a : ℕ) :
    ∑ n ∈ Icc 1 a, ∑ m ∈ Icc 1 a, (Nat.gcd n m : ℝ) / n ≤
      a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2 := by
  set H := ∑ d ∈ Icc 1 a, (1 / (d : ℝ))
  have step1Impl : ∀ n ∈ Icc 1 a, ∀ m ∈ Icc 1 a, (Nat.gcd n m : ℝ) / n ≤
      ∑ d ∈ Icc 1 a, if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0 := by
    intro n hn m _
    simp only [mem_Icc] at hn
    have hpos : 0 < Nat.gcd n m := Nat.gcd_pos_of_pos_left m (by omega)
    have hle : Nat.gcd n m ≤ a := (Nat.gcd_le_left m (by omega)).trans hn.2
    have := single_le_sum (f := fun d => if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0)
      (fun d _ => by split_ifs <;> positivity) (mem_Icc.2 ⟨hpos, hle⟩)
    simpa [Nat.gcd_dvd_left, Nat.gcd_dvd_right] using this
  have step2Impl : ∀ d ∈ Icc 1 a,
      ∑ n ∈ Icc 1 a, ∑ m ∈ Icc 1 a, (if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0) ≤ a * H * (1 / d) := by
    intro d hd
    have hd0Impl : 0 < d := (mem_Icc.1 hd).1
    have hdr : (0 : ℝ) < d := by exact_mod_cast hd0Impl
    have e1 : ∀ n m, (if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0) =
        (if d ∣ n then (d : ℝ) / n else 0) * (if d ∣ m then 1 else 0) := by
      intro n m
      by_cases h1 : d ∣ n <;> by_cases h2 : d ∣ m <;> simp [h1, h2]
    have e2 : ∑ n ∈ Icc 1 a, (if d ∣ n then (d : ℝ) / n else 0) =
        d * ∑ n ∈ (Icc 1 a).filter (fun n => d ∣ n), (1 / (n : ℝ)) := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    simp_rw [e1, ← sum_mul_sum, sum_boole, e2]
    have h3 := iccBound_18 a d hd0Impl
    have h4 := iccBound_17 a d
    have hH : 0 ≤ ∑ n ∈ (Icc 1 a).filter (fun n => d ∣ n), (1 / (n : ℝ)) :=
      sum_nonneg fun _ _ => by positivity
    calc _ ≤ (d * (H / d)) * (a / d) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hdr.le) h4 (by positivity) (by positivity)
      _ = a * H * (1 / d) := by field_simp
  calc _ ≤ ∑ n ∈ Icc 1 a, ∑ m ∈ Icc 1 a, ∑ d ∈ Icc 1 a,
        (if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0) :=
        sum_le_sum fun n hn => sum_le_sum fun m hm => step1Impl n hn m hm
    _ = ∑ n ∈ Icc 1 a, ∑ d ∈ Icc 1 a, ∑ m ∈ Icc 1 a,
        (if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0) := sum_congr rfl fun n _ => sum_comm
    _ = ∑ d ∈ Icc 1 a, ∑ n ∈ Icc 1 a, ∑ m ∈ Icc 1 a,
        (if d ∣ n ∧ d ∣ m then (d : ℝ) / n else 0) := sum_comm
    _ ≤ ∑ d ∈ Icc 1 a, a * H * (1 / d) := sum_le_sum step2Impl
    _ = a * H ^ 2 := by rw [← mul_sum]; ring


lemma filterIdentity_12 {α β : Type*} (S : Finset α) (T : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ((S ×ˢ T).filter fun z => P z.1 z.2).card = ∑ a ∈ S, (T.filter fun b => P a b).card := by
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]

lemma iccBound_14 (a : ℕ) :
    ∑ x ∈ (Icc (-(a : ℤ)) a).filter (· ≠ 0), ∑ y ∈ (Icc (-(a : ℤ)) a).filter (· ≠ 0),
      (Int.gcd x y : ℝ) / |(x : ℝ)| ≤ 4 * (a * (∑ d ∈ Icc 1 a, (1 / (d : ℝ))) ^ 2) := by
  have habs : ∀ x : ℤ, |(x : ℝ)| = (x.natAbs : ℝ) := fun x => by rw [Nat.cast_natAbs, Int.cast_abs]
  have hinImpl : ∀ x : ℤ, ∑ y ∈ (Icc (-(a : ℤ)) a).filter (· ≠ 0), (Int.gcd x y : ℝ) / |(x : ℝ)| ≤
      2 * ∑ m ∈ Icc 1 a, (Nat.gcd x.natAbs m : ℝ) / x.natAbs := by
    intro x
    calc _ = ∑ y ∈ (Icc (-(a : ℤ)) a).filter (· ≠ 0),
          (fun m => (Nat.gcd x.natAbs m : ℝ) / x.natAbs) y.natAbs :=
          sum_congr rfl fun y _ => by rw [Int.gcd_eq_natAbs, habs]
      _ ≤ _ := iccBound_5 a (fun m => (Nat.gcd x.natAbs m : ℝ) / x.natAbs) fun m => by positivity
  calc _ ≤ ∑ x ∈ (Icc (-(a : ℤ)) a).filter (· ≠ 0),
        (fun n => 2 * ∑ m ∈ Icc 1 a, (Nat.gcd n m : ℝ) / n) x.natAbs := sum_le_sum fun x _ => hinImpl x
    _ ≤ 2 * ∑ n ∈ Icc 1 a, 2 * ∑ m ∈ Icc 1 a, (Nat.gcd n m : ℝ) / n :=
        iccBound_5 a (fun n => 2 * ∑ m ∈ Icc 1 a, (Nat.gcd n m : ℝ) / n) fun n => by positivity
    _ ≤ _ := by rw [← mul_sum]; linarith [iccLeLog_6 a]


end Corollaries.DvdOfDvdMulRightOfGcdOneIocFilterTheory
