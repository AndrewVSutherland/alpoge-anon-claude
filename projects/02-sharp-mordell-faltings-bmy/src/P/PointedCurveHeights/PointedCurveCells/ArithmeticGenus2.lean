import P.PointedCurveHeights.PointedCurveCells.CellsTrunc
import P.PointedCurveHeights.PointedCurveCells.PowerSeries
import P.PointedCurveHeights.PointedCurveCells.SupportHouseBound

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
open Arithmetic.MilnorWood.GenusImpl HahnSeries HPQHsuccTheory SumIcoIcoCommCoeffZeroXMulTheory_2 RingSeminormHineqTheory

variable {R : Type} [CommRing R]

private theorem yEqSingle (x : R⸨X⸩) (k : ℤ) (hx : ∀ n < k, x.coeff n = 0) :
    x = single k 1 * ofPowerSeries ℤ R (PowerSeries.mk fun n : ℕ => x.coeff (n + k)) := by
  ext n
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul]
  rcases lt_or_ge m 0 with hm | hm
  · rw [hx _ (by omega), ofPowerSeries_apply, embDomain_of_notMem_range]
    rintro ⟨j, hj⟩
    simp at hj
    omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    rw [ofPowerSeries_apply_coeff, PowerSeries.coeff_mk]

private theorem singleEqPowerSeries_2 (k : ℤ) (Q : PowerSeries R) (n : ℕ) :
    (single k 1 * ofPowerSeries ℤ R Q).coeff ((n : ℤ) + k) = PowerSeries.coeff n Q := by
  rw [coeff_single_mul_add, one_mul, ofPowerSeries_apply_coeff]

private theorem singleEqZero_9 (k : ℤ) (Q : PowerSeries R) {n : ℤ} (hn : n < k) :
    (single k 1 * ofPowerSeries ℤ R Q).coeff n = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + k := ⟨n - k, by ring⟩
  rw [coeff_single_mul_add, one_mul, ofPowerSeries_apply, embDomain_of_notMem_range]
  rintro ⟨j, hj⟩
  simp at hj
  omega

private theorem singleEqOne_2 (a : ℕ) :
    (single (1 : ℤ) (1 : R)) ^ a * single (-(a : ℤ)) 1 = 1 := by
  rw [single_pow, single_mul_single]
  simp

private theorem ofPowerSeriesEqSingle {a b : ℕ} {y z : R⸨X⸩} {F : MvPolynomial (Fin 2) R} {Y Z : PowerSeries R}
    (hYEqSingle : y = single (-(a : ℤ)) 1 * ofPowerSeries ℤ R Y) (hzZ : z = single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Z)
    (hF : SupportCondition a b F) :
    ofPowerSeries ℤ R (Z ^ a - Y ^ b + ∑ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support,
      PowerSeries.C ((F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m) *
        PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      single (1 : ℤ) 1 ^ (a * b) * MvPolynomial.aeval ![y, z] F := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set s := single (1 : ℤ) (1 : R) with hs
  have hY : ofPowerSeries ℤ R Y = s ^ a * y := by
    rw [hYEqSingle, ← mul_assoc, singleEqOne_2, one_mul]
  have hZImpl : ofPowerSeries ℤ R Z = s ^ b * z := by
    rw [hzZ, ← mul_assoc, singleEqOne_2, one_mul]
  have hX : ofPowerSeries ℤ R PowerSeries.X = s := ofPowerSeries_X
  have hFH : F = MvPolynomial.X 1 ^ a - MvPolynomial.X 0 ^ b + H := by rw [hH]; ring
  have hComapAlgebraMap : MvPolynomial.aeval ![y, z] F =
      z ^ a - y ^ b + ∑ m ∈ H.support, algebraMap R R⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1) := by
    conv_lhs => rw [hFH]
    rw [map_add, map_sub, map_pow, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    simp [Fin.prod_univ_two]
  rw [map_add, map_sub, map_sum, map_pow, map_pow, hY, hZImpl]
  have htermImpl : ∀ m ∈ H.support, ofPowerSeries ℤ R (PowerSeries.C (H.coeff m) *
      PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) * Y ^ m 0 * Z ^ m 1) =
      s ^ (a * b) * (algebraMap R R⸨X⸩ (H.coeff m) * (y ^ m 0 * z ^ m 1)) := by
    intro m hm
    have hlt := hF m hm
    rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hX, hY, hZImpl, ofPowerSeries_C, algebraMapEqHahnSeries,
      HahnSeries.C_apply]
    obtain ⟨d, hd⟩ : ∃ d, a * b = d + (m 0 * a + m 1 * b) := ⟨a * b - (m 0 * a + m 1 * b), by omega⟩
    rw [hd, Nat.add_sub_cancel, _root_.pow_add]
    ring
  rw [Finset.sum_congr rfl htermImpl, ← Finset.mul_sum, hComapAlgebraMap, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm b a]
  ring

private theorem mvPolynomialIffPowerSeries {a b : ℕ} {t : R} (hat : a * t = 1) {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : CoeffCondition_2 a y) (hz : CoeffCondition_2 b z) (hF : SupportCondition a b F) :
    MvPolynomial.aeval ![y, z] F = 0 ↔
      powerSeries_33 a b t (PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)))
        (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff
        (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0) (fun m => m 1)
        (PowerSeries.mk (fun n : ℕ => z.coeff (n + -(b : ℤ))) - 1) =
        PowerSeries.mk (fun n : ℕ => z.coeff (n + -(b : ℤ))) - 1 := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with hAlgebraMapEqAeval
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with spaceInProof_38
  have hYEqSingle := yEqSingle y (-(a : ℤ)) hy.2
  have hzZ := yEqSingle z (-(b : ℤ)) hz.2
  have hrel := ofPowerSeriesEqSingle hYEqSingle hzZ hF
  set S := ∑ m ∈ H.support, PowerSeries.C (H.coeff m) * PowerSeries.X ^ (a * b - (m 0 * a + m 1 * b)) *
    Y ^ m 0 * Z ^ m 1 with hS
  have hunit : single (-((a * b : ℕ) : ℤ)) (1 : R) * single (1 : ℤ) 1 ^ (a * b) = 1 := by
    rw [mul_comm, singleEqOne_2]
  have hzeroImpl : MvPolynomial.aeval ![y, z] F = 0 ↔ Z ^ a - Y ^ b + S = 0 := by
    constructor
    · intro h
      apply ofPowerSeries_injective (Γ := ℤ)
      rw [hrel, h, mul_zero, map_zero]
    · intro h
      rw [h, map_zero] at hrel
      calc MvPolynomial.aeval ![y, z] F
          = single (-((a * b : ℕ) : ℤ)) (1 : R) * (single (1 : ℤ) 1 ^ (a * b) * MvPolynomial.aeval ![y, z] F) := by
            rw [← mul_assoc, hunit, one_mul]
        _ = 0 := by rw [← hrel, mul_zero]
  rw [hzeroImpl]
  unfold powerSeries_33
  rw [add_sub_cancel]
  set P := Z - 1 with hP
  set T := ∑ j ∈ Finset.range a, (Z ^ j - 1) with hT
  set Q := (Y ^ b - 1) - P * T - S with hQ
  have hgeom : Z ^ a - 1 = P * ((a : PowerSeries R) + T) := by
    rw [hT, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, hP,
      add_sub_cancel, mul_comm]
    exact (geom_sum_mul Z a).symm
  have hE : Z ^ a - Y ^ b + S = (a : PowerSeries R) * P - Q := by
    rw [hQ]
    linear_combination hgeom
  have addBoundCls : PowerSeries.C t * (a : PowerSeries R) = 1 := by
    rw [← map_natCast PowerSeries.C, ← map_mul, mul_comm, hat, map_one]
  rw [hE]
  constructor
  · intro h
    have hQa : Q = (a : PowerSeries R) * P := (sub_eq_zero.mp h).symm
    rw [hQa, ← mul_assoc, addBoundCls, one_mul]
  · intro h
    rw [sub_eq_zero]
    calc (a : PowerSeries R) * P = (a : PowerSeries R) * (PowerSeries.C t * Q) := by rw [h]
      _ = (PowerSeries.C t * (a : PowerSeries R)) * Q := by ring
      _ = Q := by rw [addBoundCls, one_mul]

private theorem existsCoeffCondition_5 {a b : ℕ} {t : R} (hat : a * t = 1) {y : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : CoeffCondition_2 a y) (hF : SupportCondition a b F) :
    ∃! z, CoeffCondition_2 b z ∧ MvPolynomialAevalCondition_4 a b y z F := by
  set H := F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b with hH
  set Y := PowerSeries.mk fun n : ℕ => y.coeff (n + -(a : ℤ)) with hAlgebraMapEqAeval
  have hY : PowerSeries.constantCoeff Y = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hAlgebraMapEqAeval, PowerSeries.coeff_mk]
    simpa using hy.1
  have he : ∀ m ∈ H.support, 1 ≤ a * b - (m 0 * a + m 1 * b) := by
    intro m hm
    have := hF m hm
    omega
  obtain ⟨P, ⟨hP0, hSubmoduleMatrixEqFam⟩, huniq⟩ := constantCoeffEqPowerSeries a b t hY H.support H.coeff
    (fun m => a * b - (m 0 * a + m 1 * b)) (fun m => m 0) (fun m => m 1) he
  have hmonic : ∀ Q : PowerSeries R, PowerSeries.constantCoeff Q = 1 →
      CoeffCondition_2 b (single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Q) := by
    intro Q hQ
    refine ⟨?_, fun n hn => singleEqZero_9 _ Q hn⟩
    have := singleEqPowerSeries_2 (-(b : ℤ)) Q 0
    rw [Nat.cast_zero, zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ] at this
    exact this
  have hmkImpl : ∀ Q : PowerSeries R,
      PowerSeries.mk (fun n : ℕ => (single (-(b : ℤ)) 1 * ofPowerSeries ℤ R Q).coeff (n + -(b : ℤ))) = Q := by
    intro Q
    ext n
    rw [PowerSeries.coeff_mk, singleEqPowerSeries_2]
  have h1P : PowerSeries.constantCoeff (1 + P) = 1 := by simp [hP0]
  refine ⟨single (-(b : ℤ)) 1 * ofPowerSeries ℤ R (1 + P), ⟨hmonic _ h1P, ?_, hF⟩, ?_⟩
  · rw [mvPolynomialIffPowerSeries hat hy (hmonic _ h1P) hF, hmkImpl, add_sub_cancel_left]
    exact hSubmoduleMatrixEqFam
  · rintro z ⟨hz, hrel⟩
    have hzZ := yEqSingle z (-(b : ℤ)) hz.2
    set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with spaceInProof_38
    have hZ0 : PowerSeries.constantCoeff (Z - 1) = 0 := by
      rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, spaceInProof_38, PowerSeries.coeff_mk]
      simp [hz.1]
    have hfix := (mvPolynomialIffPowerSeries hat hy hz hF).mp hrel.1
    have hZP : Z - 1 = P := huniq _ ⟨hZ0, hfix⟩
    rw [hzZ, ← hZP, add_sub_cancel]

private theorem nBound_16 (n : ℕ) : n ≤ ex n := by
  unfold ex
  calc n ≤ n + 2 := by omega
    _ = (n + 2) ^ 1 := (pow_one _).symm
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem powBoundInProof_121 (n : ℕ) : (n + 2) ^ 2 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem addLePow_163 (s : ℕ) : s * (s + 9) + 5 ≤ ex^[3] s := by
  have h1 := powBoundInProof_121 s
  have h2 := powBoundInProof_121 (ex s)
  have h3 := nBound_16 (ex (ex s))
  have h4 : ex^[3] s = ex (ex (ex s)) := rfl
  have h5 : s + 4 ≤ ex s := by nlinarith
  have h6Impl : (s + 6) ^ 2 ≤ (ex s + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  nlinarith

private theorem notLtLt {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : SupportCondition a b F)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support) : m 0 < b ∧ m 1 < a := by
  have h := hF m hm
  constructor
  · by_contra hc
    have hc := not_lt.mp hc
    nlinarith
  · by_contra hc
    have hc := not_lt.mp hc
    nlinarith

private theorem mvPolynomialEqCoeff_24 {a b : ℕ} {F : MvPolynomial (Fin 2) R}
    (hF : SupportCondition a b F) {m : Fin 2 →₀ ℕ} (hm : m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support) :
    (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).coeff m = F.coeff m := by
  have h := hF m hm
  have h1 : Finsupp.single (1 : Fin 2) a ≠ m := by
    rintro rfl
    simp at h
  have h0 : Finsupp.single (0 : Fin 2) b ≠ m := by
    rintro rfl
    simp at h
    nlinarith [mul_comm a b]
  simp [MvPolynomial.coeff_X_pow, h1, h0]

private theorem supportLeTotalDegree {a b : ℕ} {F : MvPolynomial (Fin 2) R} (hF : SupportCondition a b F) :
    (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support.card ≤ a * b := by
  calc (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support.card ≤ (Finset.range b ×ˢ Finset.range a).card := by
        refine Finset.card_le_card_of_injOn (fun m => (m 0, m 1)) (fun m hm => ?_) (fun m _ m' _ h => ?_)
        · have := notLtLt hF hm
          simp [this.1, this.2]
        · simp only [Prod.mk.injEq] at h
          ext i
          fin_cases i
          · exact h.1
          · exact h.2
    _ = a * b := by rw [Finset.card_product, Finset.card_range, Finset.card_range, mul_comm]

private theorem powBoundInProof_1103 {u k : ℝ} (hu : 1 ≤ u) (hk0Impl : 0 ≤ k) (hk : k ≤ u) (n : ℕ) :
    u * (k * u * (1 / (8 * u ^ 7)) + 1 / (2 * u ^ 4) * (k * (k * u * (1 / (2 * u ^ 4)))) +
      k * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ 1 / (2 * u ^ 4) := by
  have hu0 : 0 < u := by linarith
  have hmono : u * (k * u * (1 / (8 * u ^ 7)) + 1 / (2 * u ^ 4) * (k * (k * u * (1 / (2 * u ^ 4)))) +
      k * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ u * (u * u * (1 / (8 * u ^ 7)) +
      1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4)))) + u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) := by
    gcongr
  have e1 : u * (u * u * (1 / (8 * u ^ 7))) = 1 / (8 * u ^ 4) := by field_simp
  have e2 : u * (1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4))))) = 1 / (4 * u ^ 4) := by field_simp; norm_num
  have e3Impl : u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) ≤ 1 / (32 * u ^ 4) := by
    rw [show u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) = u ^ 5 / (32 * u ^ (n + 9)) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc u ^ 5 * (32 * u ^ 4) = 32 * u ^ 9 := by ring
      _ ≤ 32 * u ^ (n + 9) := by
        have := pow_le_pow_right₀ hu (show 9 ≤ n + 9 by omega)
        linarith
      _ = 1 * (32 * u ^ (n + 9)) := by ring
  have e4 : 1 / (8 * u ^ 4) + 1 / (4 * u ^ 4) + 1 / (32 * u ^ 4) = 13 / 16 * (1 / (2 * u ^ 4)) := by
    field_simp; ring
  have hpos : 0 < 1 / (2 * u ^ 4) := by positivity
  calc _ ≤ _ := hmono
    _ = u * (u * u * (1 / (8 * u ^ 7))) + u * (1 / (2 * u ^ 4) * (u * (u * u * (1 / (2 * u ^ 4))))) +
        u * (u * (u * (1 / (32 * u ^ (n + 9))) * u * u)) := by ring
    _ ≤ 1 / (8 * u ^ 4) + 1 / (4 * u ^ 4) + 1 / (32 * u ^ 4) := by rw [e1, e2]; linarith
    _ ≤ 1 / (2 * u ^ 4) := by rw [e4]; linarith

private theorem supportHouseLePow_6 {a s : ℕ} {y : R⸨X⸩} {ν : RingSeminorm R} (hy : CoeffCondition_2 a y) (hasImpl : a ≤ s)
    (hysImpl : Bd ν s y) (W : ℕ) :
    supportHouse_2 ν (1 / (32 * ((2 : ℝ) ^ s) ^ (s + 9))) W
      (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1) ≤ 1 / (8 * ((2 : ℝ) ^ s) ^ 7) := by
  set u : ℝ := 2 ^ s with hu
  have hu1 : 1 ≤ u := one_le_pow₀ (by norm_num)
  have hu0 : 0 < u := by linarith
  set r : ℝ := 1 / (32 * u ^ (s + 9)) with hr
  have hr0 : 0 ≤ r := by positivity
  have hq : u * r = 1 / (32 * u ^ (s + 8)) := by rw [hr]; field_simp; ring
  have hq0Impl : 0 ≤ u * r := by positivity
  have hq2Impl : u * r ≤ 1 / 2 := by
    rw [hq, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := one_le_pow₀ hu1 (n := s + 8)
    linarith
  have hq3 : u ^ (s + 1) * (u * r) = 1 / (32 * u ^ 7) := by rw [hq]; field_simp; ring
  have key : ∀ k : ℕ, ν (PowerSeries.coeff k (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1)) * r ^ k ≤
      1 / (16 * u ^ 7) * (1 / 2) ^ k := by
    intro k
    rcases k with _ | j
    · simp [hy.1]
      positivity
    · have hc : PowerSeries.coeff (j + 1) (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1) =
          y.coeff (((j + 1 + s - a : ℕ) : ℤ) - s) := by
        rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, sub_zero]
        congr 1
        push_cast [Nat.cast_sub (show a ≤ j + 1 + s by omega)]
        ring
      have hb := hysImpl.2 (j + 1 + s - a)
      rw [← hc] at hb
      have hb' : ν (PowerSeries.coeff (j + 1) (PowerSeries.mk (fun n : ℕ => y.coeff (n + -(a : ℤ))) - 1)) ≤
          u ^ (j + s + 2) := by
        refine hb.trans ?_
        rw [hu, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ (by omega))
      calc _ ≤ u ^ (j + s + 2) * r ^ (j + 1) := by gcongr
        _ = u ^ (s + 1) * (u * r) * (u * r) ^ j := by ring
        _ ≤ 1 / (32 * u ^ 7) * (1 / 2) ^ j := by rw [hq3]; gcongr
        _ = 1 / (16 * u ^ 7) * (1 / 2) ^ (j + 1) := by field_simp; ring
  unfold supportHouse_2
  calc _ ≤ ∑ k ∈ Finset.range (W + 1), 1 / (16 * u ^ 7) * (1 / 2) ^ k := Finset.sum_le_sum fun k _ => key k
    _ = 1 / (16 * u ^ 7) * ∑ k ∈ Finset.range (W + 1), (1 / 2 : ℝ) ^ k := by rw [Finset.mul_sum]
    _ ≤ 1 / (16 * u ^ 7) * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 1 / (8 * u ^ 7) := by field_simp; ring

private theorem leTransLeMulOfPosRight {a b : ℕ} {t : R} (ha : 0 < a) (hb : 0 < b) (hat : a * t = 1) {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (hy : CoeffCondition_2 a y) (hF : SupportCondition a b F) (hz : CoeffCondition_2 b z) (hr : MvPolynomialAevalCondition_4 a b y z F)
    (ν : RingSeminorm R) (s : ℕ) (hν : ν 1 ≤ 1) (ht : ν t ≤ 2 ^ s) (hysImpl : Bd ν s y) (hs : a * b ≤ s)
    (hFs : ∀ m, ν (F.coeff m) ≤ 2 ^ s) : Bd ν (ex^[3] s) z := by
  set S := ex^[3] s with hS
  have hBallMembership := addLePow_163 s
  have hasImpl : a ≤ s := le_trans (Nat.le_mul_of_pos_right a hb) hs
  have hbs : b ≤ s := le_trans (Nat.le_mul_of_pos_left b ha) hs
  have hsS : s ≤ S := by nlinarith
  have hu1 : (1 : ℝ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  have hsuImpl : (s : ℝ) ≤ 2 ^ s := by exact_mod_cast Nat.lt_two_pow_self.le
  set u : ℝ := 2 ^ s with hu
  have hu0 : 0 < u := by linarith
  set Z := PowerSeries.mk fun n : ℕ => z.coeff (n + -(b : ℤ)) with hZImpl
  have hfix := (mvPolynomialIffPowerSeries hat hy hz hF).1 hr.1
  have hZ0 : PowerSeries.coeff 0 Z = 1 := by simp [hZImpl, hz.1]
  have hP0 : PowerSeries.constantCoeff (Z - 1) = 0 := by
    rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hZ0, map_one, sub_self]
  have hr0 : (0 : ℝ) ≤ 1 / (32 * u ^ (s + 9)) := by positivity
  have hr1 : 1 / (32 * u ^ (s + 9)) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ hu1 (n := s + 9)
    linarith
  have hW := supportHouseBound_36 (K := s) (A := u) (x := 1 / (8 * u ^ 7)) (δ := 1 / (2 * u ^ 4)) hν hr0 hr1
    (by positivity) (by rw [div_le_one (by positivity)]; have := one_le_pow₀ hu1 (n := 7); linarith)
    (by positivity) (by rw [div_le_one (by positivity)]; have := one_le_pow₀ hu1 (n := 4); linarith) hu0.le hP0 hfix
    (supportHouseLePow_6 hy hasImpl hysImpl) ht
    (fun m hm => by rw [mvPolynomialEqCoeff_24 hF hm]; exact hFs m)
    (fun m hm => by have := hF m hm; omega)
    (fun m hm => by have := notLtLt hF hm; omega)
    (fun m hm => by have := notLtLt hF hm; omega) hasImpl hbs
    ((supportLeTotalDegree hF).trans hs) (powBoundInProof_1103 hu1 (Nat.cast_nonneg s) hsuImpl s)
  refine ⟨fun n hn => hz.2 n (by omega), fun w => ?_⟩
  by_cases hn : (w : ℤ) - S < -(b : ℤ)
  · rw [hz.2 _ hn, map_zero]
    positivity
  have hk : (w : ℤ) - S = ((w + b - S : ℕ) : ℤ) + -(b : ℤ) := by
    push_cast [Nat.cast_sub (show S ≤ w + b by omega)]
    ring
  have complexInProof_8 : w + b - S ≤ w := by omega
  set k := w + b - S with hLogHeight_12
  have hzkImpl : z.coeff ((k : ℤ) + -(b : ℤ)) = PowerSeries.coeff k Z := by rw [hZImpl, PowerSeries.coeff_mk]
  rw [hk, hzkImpl]
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · rw [h0, hZ0]
    exact hν.trans (one_le_pow₀ (by norm_num))
  have hcoeff : PowerSeries.coeff k Z = PowerSeries.coeff k (Z - 1) := by
    have hk0Impl : k ≠ 0 := hpos.ne'
    simp [PowerSeries.coeff_one, hk0Impl]
  rw [hcoeff]
  have h1 := (coeffLeSupportHouse hr0 (le_refl k) (Z - 1)).trans (hW k)
  have h2 : (32 * u ^ (s + 9)) = (2 : ℝ) ^ (s * (s + 9) + 5) := by
    rw [hu, ← pow_mul, _root_.pow_add]
    norm_num
    ring
  have h3 : (1 / (32 * u ^ (s + 9))) ^ k * (32 * u ^ (s + 9)) ^ k = 1 := by
    rw [← mul_pow, one_div, inv_mul_cancel₀ (by positivity), one_pow]
  have h4 : 1 / (2 * u ^ 4) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    have := one_le_pow₀ hu1 (n := 4)
    linarith
  calc ν (PowerSeries.coeff k (Z - 1))
      = ν (PowerSeries.coeff k (Z - 1)) * (1 / (32 * u ^ (s + 9))) ^ k * (32 * u ^ (s + 9)) ^ k := by
        rw [mul_assoc, h3, mul_one]
    _ ≤ 1 * (32 * u ^ (s + 9)) ^ k := by gcongr; exact h1.trans h4
    _ = (2 : ℝ) ^ ((s * (s + 9) + 5) * k) := by rw [one_mul, h2, ← pow_mul]
    _ ≤ 2 ^ (S * (w + 1)) := pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hBallMembership (by omega))


theorem arithmeticGenus_3 : ArithmeticGenusCondition_9 := by
  intro _ R _ a b t y F ha hb hat hy hF
  exact ⟨existsCoeffCondition_5 hat hy hF, fun z ν s hz hr hν ht hysImpl hs hFs =>
    leTransLeMulOfPosRight ha hb hat hy hF hz hr ν s hν ht hysImpl hs hFs⟩

end Arithmetic.MilnorWood.GenusImpl.PointedCurveCells
