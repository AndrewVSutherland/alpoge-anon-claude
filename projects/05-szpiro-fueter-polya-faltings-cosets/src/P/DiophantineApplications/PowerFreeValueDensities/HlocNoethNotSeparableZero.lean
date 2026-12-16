module

public import P.DiophantineApplications.PowerFreeValueDensities.PowerFreeShortIntervalBound

@[expose] public section

noncomputable section

namespace Corollaries.PowerFreeValues

open Polynomial Finset

private theorem evalLeNatDegree_2 (f : ℤ[X]) (hf : f ≠ 0) (s : Finset ℤ) (l J : ℕ)
    [DecidablePred fun m : ℤ => ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0] :
    #{m ∈ s | ∃ i < J, f.eval (m + ((i * l : ℕ) : ℤ)) = 0} ≤ f.natDegree * J := by
  classical
  calc _ ≤ #((f.roots.toFinset ×ˢ range J).image
          (fun x : ℤ × ℕ => x.1 - ((x.2 * l : ℕ) : ℤ))) := by
        apply card_le_card
        intro m hm
        obtain ⟨-, i, hi, h0⟩ := mem_filter.mp hm
        rw [mem_image]
        refine ⟨(m + ((i * l : ℕ) : ℤ), i), ?_, by simp⟩
        rw [mem_product, Multiset.mem_toFinset, mem_roots hf, mem_range]
        exact ⟨by simpa using h0, hi⟩
    _ ≤ #(f.roots.toFinset ×ˢ range J) := card_image_le
    _ = #f.roots.toFinset * J := by rw [card_product, card_range]
    _ ≤ f.natDegree * J :=
        Nat.mul_le_mul_right _ ((Multiset.toFinset_card_le _).trans (card_roots' f))

private theorem addLeL {s L J j l d b : ℕ}
    (hJImpl : J = 12 * (j + 1) * (b + 1)) (hL : 12 * (b + 1) * (j * l + d * J) ≤ L)
    (hs : J * s ≤ j * (L + J * l) + J * (d * J)) : 6 * (b + 1) * s ≤ L := by
  have hJ0Impl : 0 < J := by rw [hJImpl]; positivity
  have h2 : J * (12 * (b + 1) * s) ≤ J * (2 * L) := by
    calc J * (12 * (b + 1) * s) = 12 * (b + 1) * (J * s) := by ring
      _ ≤ 12 * (b + 1) * (j * (L + J * l) + J * (d * J)) := Nat.mul_le_mul_left _ hs
      _ = 12 * (b + 1) * j * L + J * (12 * (b + 1) * (j * l + d * J)) := by ring
      _ ≤ 12 * (b + 1) * j * L + J * L := Nat.add_le_add_left (Nat.mul_le_mul_left _ hL) _
      _ ≤ J * (2 * L) := by
          have : 12 * (b + 1) * j * L ≤ J * L := by
            rw [hJImpl]
            exact Nat.mul_le_mul_right _ (by nlinarith)
          linarith
  have h3 := Nat.le_of_mul_le_mul_left h2 hJ0Impl
  linarith

private theorem powBoundInProof_1881 {m : ℤ} {N L idealMvPowerSeries_7 : ℕ} (hJlImpl : idealMvPowerSeries_7 ≤ N) (hlocNoeth : L ≤ N)
    (hN : 1 ≤ N) (hm1 : (N : ℤ) - (idealMvPowerSeries_7 : ℤ) < m) (hm2Impl : m ≤ (N : ℤ) + L) :
    (|(m : ℝ)| + 1) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
  have hHzpos : (idealMvPowerSeries_7 : ℤ) ≤ N := by exact_mod_cast hJlImpl
  have hLN' : (L : ℤ) ≤ N := by exact_mod_cast hlocNoeth
  have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast (by omega : (0 : ℤ) ≤ m)
  have hm : (m : ℝ) ≤ 2 * N := by exact_mod_cast (by omega : m ≤ 2 * (N : ℤ))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [abs_of_nonneg hm0]
  nlinarith

private theorem mulLeMulOfNonnegRightPowNonneg {L N z C a : ℕ} (hz : 0 < z) (hL : 1 ≤ L)
    (hNlt : N ≤ L ^ (a + 1)) (hNCImpl : 9 * C * z ^ (4 * a + 5) < N)
    (h : ((L : ℝ) / z) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2)) : False := by
  have hzr : (0 : ℝ) < z := by exact_mod_cast hz
  have h1 : (L : ℝ) ^ (4 * a + 5) ≤ C * (9 * (N : ℝ) ^ 2) * (z : ℝ) ^ (4 * a + 5) := by
    have := mul_le_mul_of_nonneg_right h (pow_nonneg hzr.le (4 * a + 5))
    rwa [← mul_pow, div_mul_cancel₀ _ hzr.ne'] at this
  have h2 : L ^ (4 * a + 5) ≤ C * (9 * N ^ 2) * z ^ (4 * a + 5) := by exact_mod_cast h1
  have h3 : N ^ 4 ≤ L ^ (4 * a + 5) :=
    calc N ^ 4 ≤ (L ^ (a + 1)) ^ 4 := Nat.pow_le_pow_left hNlt 4
      _ = L ^ (4 * a + 4) := by rw [← pow_mul]; ring_nf
      _ ≤ L ^ (4 * a + 5) := Nat.pow_le_pow_right hL (by omega)
  have hN1 : 1 ≤ N := by omega
  have h4 : 9 * C * z ^ (4 * a + 5) * N ^ 2 < N * N ^ 2 :=
    Nat.mul_lt_mul_of_pos_right hNCImpl (by positivity)
  have h5 : N * N ^ 2 ≤ N ^ 4 := by
    calc N * N ^ 2 = N ^ 3 := by ring
      _ ≤ N ^ 4 := Nat.pow_le_pow_right hN1 (by omega)
  have h6Impl : C * (9 * N ^ 2) * z ^ (4 * a + 5) = 9 * C * z ^ (4 * a + 5) * N ^ 2 := by ring
  omega

open scoped Classical in
theorem hlocNoethNotSeparableZero : CorollariesUpdateConditionCondition_5 := by
  intro hDerivativeIdentity_7 separableInProof_20 argumentInProof_19 cardCondition_62 K hK f hf H hH a b N L hN hNlt hlocNoeth
  obtain ⟨u, v, D, hD, hDle, huv⟩ := hDerivativeIdentity_7 f hf H hH
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact not_separable_zero (by simpa using hf)
  have hT : corollariesUpdateCondition_32 f.natDegree H a b ^ (a + 1) ≤ N :=
    le_trans (by unfold corollariesUpdateCondition_7; omega) hN
  have hNLeJ : corollariesUpdateCondition_30 a b * corollariesUpdateCondition_8 H ≤ N :=
    le_trans (by unfold corollariesUpdateCondition_7; omega) hN
  have hNCImpl : 9 * corollariesUpdateCondition_18 K f.natDegree H (corollariesUpdateCondition_30 a b) *
      corollariesUpdateCondition_17 f.natDegree H b ^ (4 * a + 5) < N :=
    lt_of_lt_of_le (by unfold corollariesUpdateCondition_7; omega) hN
  have hAddOrderOfEqN : corollariesUpdateCondition_32 f.natDegree H a b ≤ L :=
    (Nat.pow_le_pow_iff_left (by omega)).mp (hT.trans hNlt)
  have hLz : corollariesUpdateCondition_17 f.natDegree H b ≤ L := le_trans (by unfold corollariesUpdateCondition_32; omega) hAddOrderOfEqN
  have frameInProof_20 : 12 * (b + 1) * (corollariesUpdateCondition_34 a * corollariesUpdateCondition_8 H +
      f.natDegree * corollariesUpdateCondition_30 a b) ≤ L := le_trans (by unfold corollariesUpdateCondition_32; omega) hAddOrderOfEqN
  have hNatDegreeEqBy_10 : 18 * (f.natDegree + 1) * (b + 1) ≤ corollariesUpdateCondition_17 f.natDegree H b := by
    unfold corollariesUpdateCondition_17; omega
  have hzDImpl : D.natAbs ≤ corollariesUpdateCondition_17 f.natDegree H b := by
    have h1 : ((D.natAbs : ℕ) : ℤ) ≤ corollariesUpdateCondition_3 f.natDegree H := by
      rw [Int.natCast_natAbs]; exact hDle
    have h2 : D.natAbs ≤ corollariesUpdateCondition_3 f.natDegree H := by exact_mod_cast h1
    unfold corollariesUpdateCondition_17; omega
  have hj1 : corollariesUpdateCondition_34 a + 1 = 4 * a + 5 := by unfold corollariesUpdateCondition_34; ring
  set d := f.natDegree with hd
  set z := corollariesUpdateCondition_17 d H b with hz
  set l := corollariesUpdateCondition_8 H with hl
  set j := corollariesUpdateCondition_34 a with hj
  set J := corollariesUpdateCondition_30 a b with hJImpl
  set C := corollariesUpdateCondition_18 K d H J with hC
  have hAlgebraMapNeZero : 0 < l := by rw [hl]; unfold corollariesUpdateCondition_8; omega
  have hDisjointIdentity : J = 12 * (j + 1) * (b + 1) := by rw [hJImpl, hj]; rfl
  have hz1Impl : 1 ≤ z := le_trans (Nat.succ_le_of_lt (by positivity)) hNatDegreeEqBy_10
  have hN1 : 1 ≤ N := by omega
  have hzpos : (0 : ℝ) < z := by exact_mod_cast hz1Impl
  set P : ℝ := (L : ℝ) / z with hP
  have hP1 : 1 ≤ P := by
    rw [hP, le_div_iff₀ hzpos, one_mul]
    exact_mod_cast hLz
  set B1Impl := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ p * z ≤ L ∧
      ¬ (p : ℤ) ∣ D ∧ (p : ℤ) ^ 2 ∣ f.eval m} with hB1
  set S := {m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ P < p ∧ (p : ℤ) ^ 2 ∣ f.eval m}
    with hS
  have hsplit : #{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ f.eval m} ≤ #B1Impl + #S := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro m hm
    obtain ⟨hm, p, hp, hPowEqPolynomial_2, hdvd⟩ := mem_filter.mp hm
    rw [mem_union]
    by_cases hpz : p * z ≤ L
    · left
      refine mem_filter.mpr ⟨hm, p, hp, hPowEqPolynomial_2, hpz, fun hD' => ?_, hdvd⟩
      have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hD) (Int.natCast_dvd.mp hD')
      omega
    · right
      refine mem_filter.mpr ⟨hm, p, hp, ?_, hdvd⟩
      rw [hP, div_lt_iff₀ hzpos]
      exact_mod_cast not_le.mp hpz
  have hAddEqBy_57 : (#B1Impl : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    refine (separableInProof_20 f u v D huv N L z hz1Impl).trans ?_
    rw [div_le_div_iff₀ hzpos (by positivity)]
    have memComplSingletonIff_4 : (18 * ((d : ℝ) + 1) * ((b : ℝ) + 1)) ≤ z := by exact_mod_cast hNatDegreeEqBy_10
    have hL0Impl : (0 : ℝ) ≤ L := by positivity
    have hb0Impl : (0 : ℝ) ≤ b := by positivity
    have hd0Impl : (0 : ℝ) ≤ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_right memComplSingletonIff_4 hL0Impl, mul_nonneg hb0Impl hL0Impl]
  have hE := argumentInProof_19 S N L l J j hAlgebraMapNeZero (filter_subset _ _)
  have hEle : #{m ∈ Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ)) |
      j < #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S}} ≤ d * J := by
    refine le_trans (card_le_card fun m hm => ?_) (evalLeNatDegree_2 f rEqZero
      (Ioc ((N : ℤ) - ((J * l : ℕ) : ℤ)) ((N : ℤ) + (L : ℤ))) l J)
    obtain ⟨hmI, hmjImpl⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨hmI, ?_⟩
    by_contra hzeroImpl
    push Not at hzeroImpl
    obtain ⟨hm1, hm2Impl⟩ := mem_Ioc.mp hmI
    have hk := cardCondition_62 K hK f hf H hH J m P hP1 hzeroImpl
    have hsub : #{i ∈ range J | m + ((i * l : ℕ) : ℤ) ∈ S} ≤
        #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
          (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} := by
      refine card_le_card fun i hi => ?_
      obtain ⟨hi, hiS⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_filter.mp hiS).2⟩
    have hpowImpl : P ^ (4 * a + 5) ≤ P ^ #{i ∈ range J | ∃ p : ℕ, p.Prime ∧ P < p ∧
        (p : ℤ) ^ 2 ∣ f.eval (m + ((i * l : ℕ) : ℤ))} :=
      pow_le_pow_right₀ hP1 (by omega)
    have hsq := powBoundInProof_1881 hNLeJ hlocNoeth hN1 hm1 hm2Impl
    have hC0Impl : (0 : ℝ) ≤ C := by positivity
    exact mulLeMulOfNonnegRightPowNonneg (by omega) (by omega) hNlt hNCImpl
      (hpowImpl.trans (hk.trans (mul_le_mul_of_nonneg_left hsq hC0Impl)))
  have hSLeMul : (#S : ℝ) ≤ L / (6 * ((b : ℝ) + 1)) := by
    have h := addLeL hDisjointIdentity frameInProof_20
      (hE.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hEle) _))
    rw [le_div_iff₀ (by positivity)]
    have h' : ((6 * (b + 1) * #S : ℕ) : ℝ) ≤ L := by exact_mod_cast h
    push_cast at h'
    linarith
  calc (#{m ∈ Ioc (N : ℤ) (N + L) | ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ f.eval m} : ℝ)
      ≤ #B1Impl + #S := by exact_mod_cast hsplit
    _ ≤ L / (6 * ((b : ℝ) + 1)) + L / (6 * ((b : ℝ) + 1)) := add_le_add hAddEqBy_57 hSLeMul
    _ = L / (3 * ((b : ℝ) + 1)) := by field_simp; ring

end Corollaries.PowerFreeValues
