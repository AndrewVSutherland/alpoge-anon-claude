module
public import P.DiophantineApplications.BinaryPolynomialValues.Slice2

@[expose] public section

noncomputable section
namespace Arithmetic.Deduction.BinaryValues.SliceMulRpowTheory
open MvPolynomial
open scoped Polynomial

theorem rangePolynomialIdentityLe {a κ : ℝ} (hκ : 0 < κ) (hLtInProof_12 : κ < a / 2) (z : ℤ × ℤ)
    (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hvImpl : 1 ≤ (z.2 : ℝ)) :
    logHeightLeFinrank_2 z ≤ (2 + a + κ) * z.2 := by
  have ha : 0 < a := by linarith
  have hl : (z.2 : ℝ) ^ (2 / 3 : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hvImpl (show (2 / 3 : ℝ) ≤ 1 by norm_num)
  have hAlgebraMapNeZero : 0 ≤ (z.2 : ℝ) ^ (2 / 3 : ℝ) := by positivity
  have h1 := abs_sub_abs_le_abs_sub (z.1 : ℝ) (a * (z.2 : ℝ) ^ (2 / 3 : ℝ))
  rw [abs_of_nonneg (by positivity : 0 ≤ a * (z.2 : ℝ) ^ (2 / 3 : ℝ))] at h1
  unfold logHeightLeFinrank_2; rw [abs_of_pos (by linarith : (0 : ℝ) < z.2)]; nlinarith

theorem mulLeAdd_22 {a κ Y u v : ℝ} (hκ : 0 < κ) (hLtInProof_12 : κ < a / 2) (hY : 1 ≤ Y)
    (h : |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ)) (hv1 : Y ^ (3 / 2 : ℝ) ≤ v)
    (hv2Impl : v ≤ 2 * Y ^ (3 / 2 : ℝ)) : a / 2 * Y ≤ u ∧ u ≤ 2 * (a + κ) * Y := by
  have hY0Impl : 0 ≤ Y := by linarith
  have hp : (Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) = Y := by rw [← Real.rpow_mul hY0Impl]; norm_num
  have hB0 : 0 ≤ Y ^ (3 / 2 : ℝ) := by positivity
  have p1 : Y ≤ v ^ (2 / 3 : ℝ) := hp ▸ Real.rpow_le_rpow hB0 hv1 (by norm_num)
  have p2 : v ^ (2 / 3 : ℝ) ≤ 2 * Y := by
    calc v ^ (2 / 3 : ℝ) ≤ (2 * Y ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (hB0.trans hv1) hv2Impl (by norm_num)
      _ = (2 : ℝ) ^ (2 / 3 : ℝ) * Y := by rw [Real.mul_rpow (by norm_num) hB0, hp]
      _ ≤ 2 * Y := by
          gcongr
          simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2 / 3 : ℝ) ≤ 1)
  have hA := abs_sub_le_iff.1 h
  have m1 := mul_le_mul_of_nonneg_left p1 (by linarith : 0 ≤ a - κ)
  have prodEqMul := mul_le_mul_of_nonneg_left p2 (by linarith : 0 ≤ a + κ)
  have maxLeMaxRightMap := mul_nonneg (by linarith : 0 ≤ a / 2 - κ) hY0Impl
  constructor <;> nlinarith

theorem logHeightLePow {f H : BinaryPolynomial} {C0 a κ c1 e1 : ℝ} (hκ : 0 < κ) (hLtInProof_12 : κ < a / 2) (hc1 : 1 ≤ c1)
    (pderivInProof_11 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (hT : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hzcImpl : c1 < z.2) (hH : val H z ≠ 0) :
    e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)| := by
  have hv1 : (1 : ℝ) < z.2 := by linarith
  have hv0Impl : (0 : ℝ) < z.2 := by linarith
  have hC : |aeval ![(z.1 : ℝ), (z.2 : ℝ)] ((pderiv 0)^[2] f)| ≤
      (C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ)) ^ 2 * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by
    have := pderivInProof_11 z hH 2 0
    rw [zModIdentity_39 ((pderiv 0)^[2] ((pderiv 1)^[0] f))] at this
    simpa using this
  have ha : 0 < a := by linarith
  have hUnfoldIdentity_4 : 0 ≤ logHeightLeFinrank_2 z := by unfold logHeightLeFinrank_2; positivity
  have heightLeFinrank := rangePolynomialIdentityLe hκ hLtInProof_12 z hz hv1.le
  have hpowImpl : (C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ)) ^ 2 = C0 ^ 2 * logHeightLeFinrank_2 z ^ (1 / 30 : ℝ) := by
    rw [mul_pow, ← Real.rpow_natCast (logHeightLeFinrank_2 z ^ _), ← Real.rpow_mul hUnfoldIdentity_4]; norm_num
  have hsz' : logHeightLeFinrank_2 z ^ (1 / 30 : ℝ) ≤ (2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ) := by
    rw [← Real.mul_rpow (by positivity) hv0Impl.le]
    exact Real.rpow_le_rpow hUnfoldIdentity_4 heightLeFinrank (by norm_num)
  have hsplit : (z.2 : ℝ) ^ (8 / 3 : ℝ) =
      (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hv0Impl, ← Real.rpow_add hv0Impl]; norm_num
  have hAddEqOneMem : (1 + |(z.2 : ℝ)|) ^ 2 ≤ 4 * (z.2 : ℝ) ^ 2 := by rw [abs_of_pos hv0Impl]; nlinarith
  have key : e1 * (z.2 : ℝ) ^ (19 / 30 : ℝ) * ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) ≤
      (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) * |(val f z : ℝ)|) *
        ((z.2 : ℝ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (2 : ℕ)) := by
    calc _ = e1 * (z.2 : ℝ) ^ (8 / 3 : ℝ) := by rw [hsplit]; ring
      _ ≤ _ := hT _ _ hz hzcImpl
      _ ≤ _ := hC
      _ = C0 ^ 2 * logHeightLeFinrank_2 z ^ (1 / 30 : ℝ) * (1 + |(z.2 : ℝ)|) ^ 2 * |(val f z : ℝ)| := by rw [hpowImpl]
      _ ≤ C0 ^ 2 * ((2 + a + κ) ^ (1 / 30 : ℝ) * (z.2 : ℝ) ^ (1 / 30 : ℝ)) * (4 * (z.2 : ℝ) ^ 2) *
          |(val f z : ℝ)| := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_right key (by positivity)

theorem logLeFinrank_12 {f : BinaryPolynomial} {C2Impl a κ c1 e1 N B : ℝ} (hκ : 0 < κ) (hLtInProof_12 : κ < a / 2) (he1 : 0 < e1)
    (hB : 1 ≤ B) (hN : 0 ≤ N)
    (submoduleMatrix_8 : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[2] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
      (T.card : ℝ) ≤ C2Impl * (1 + (N / L) ^ (1 / 2 : ℝ)))
    (hT2Impl : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)|)
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧
      c1 < z.2 ∧ |(val f z : ℝ)| ≤ N ∧ B ≤ z.2) (u₀ : ℤ) :
    ((T.filter (fun z => z.1 = u₀)).card : ℝ) ≤ C2Impl * (1 + (N / (e1 * B ^ 2)) ^ (1 / 2 : ℝ)) := by
  classical
  set F := T.filter (fun z => z.1 = u₀)
  set V := F.image Prod.snd
  have hcard : F.card = V.card := (Finset.card_image_of_injOn fun x hx y hy h =>
    Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) h).symm
  have hV : ∀ n ∈ V, (u₀, n) ∈ T := by
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    have h := Finset.mem_filter.1 hz
    have hz' : z = (u₀, z.2) := Prod.ext h.2 rfl
    exact hz' ▸ h.1
  have hL : 0 < e1 * B ^ 2 := by positivity
  rw [hcard]
  rcases V.eq_empty_or_nonempty with hVEqNatDegree | hVneImpl
  · have h0 := submoduleMatrix_8 (slice f u₀) 1 0 (e1 * B ^ 2) N ∅ hL hN
      (fun t ht => absurd (ht.1.trans ht.2) (by norm_num)) (by simp)
    rw [hVEqNatDegree]; simpa using h0
  · have hlo := hT _ (hV _ (V.min'_mem hVneImpl))
    have hhi := hT _ (hV _ (V.max'_mem hVneImpl))
    simp only at hlo hhi
    apply submoduleMatrix_8 (slice f u₀) (V.min' hVneImpl) (V.max' hVneImpl) (e1 * B ^ 2) N V hL hN
    · intro t ht
      rw [polynomialEqSlice, mvPolynomialIdentity_41]
      have hLoNonneg_2 : (0 : ℝ) ≤ (V.min' hVneImpl : ℤ) := by linarith [hlo.2.2.2]
      have ht0Impl : (0 : ℝ) ≤ t := hLoNonneg_2.trans ht.1
      have hp1 : ((V.min' hVneImpl : ℤ) : ℝ) ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hLoNonneg_2 ht.1 (by norm_num)
      have hp2 : t ^ (2 / 3 : ℝ) ≤ ((V.max' hVneImpl : ℤ) : ℝ) ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow ht0Impl ht.2 (by norm_num)
      have hA := abs_sub_le_iff.1 hlo.1
      have hB' := abs_sub_le_iff.1 hhi.1
      have hValueNonneg_22 : 0 ≤ a - κ := by linarith
      have hLamEqBy : |(u₀ : ℝ) - a * t ^ (2 / 3 : ℝ)| ≤ κ * t ^ (2 / 3 : ℝ) := by
        have m1 := mul_le_mul_of_nonneg_left hp1 (by linarith : (0 : ℝ) ≤ a + κ)
        have prodEqMul := mul_le_mul_of_nonneg_left hp2 hValueNonneg_22
        rw [abs_sub_le_iff]; constructor <;> linarith [hA.1, hB'.2]
      have hBt : B ≤ t := hlo.2.2.2.trans ht.1
      calc e1 * B ^ 2 ≤ e1 * t ^ (2 : ℝ) := by
            rw [Real.rpow_two]; gcongr
        _ ≤ _ := hT2Impl _ _ hLamEqBy (hlo.2.1.trans_le ht.1)
    · intro n hn
      refine ⟨⟨Int.cast_le.2 (V.min'_le n hn), Int.cast_le.2 (V.le_max' n hn)⟩, ?_⟩
      rw [mvPolynomialIdentity_41]
      have := (hT _ (hV n hn)).2.2.1
      rwa [zModIdentity_39] at this

theorem evalPderiv {f H G : BinaryPolynomial} {cs : ℚ} {C0 : ℝ} (hfv : pderiv 1 f = C cs * G)
    (pderivInProof_11 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hH : val H z ≠ 0) :
    |(cs : ℝ)| * |(val G z : ℝ)| ≤
      C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| := by
  have h := pderivInProof_11 z hH 0 1
  simp only [Function.iterate_zero, id, Function.iterate_one, zero_add, pow_zero, pow_one,
    mul_one] at h
  rw [hfv] at h
  have e : (val (C cs * G) z : ℝ) = cs * val G z := by simp [val, ev]
  rwa [e, abs_mul] at h

theorem arithmeticDeduction_5 {f H G : BinaryPolynomial} {cs : ℚ} {C0 a κ N Y : ℝ} (hcs : cs ≠ 0) (hC0Impl : 1 ≤ C0) (hκ : 0 < κ)
    (hLtInProof_12 : κ < a / 2) (hY : 1 ≤ Y) (hfv : pderiv 1 f = C cs * G)
    (pderivInProof_11 : ∀ z, val H z ≠ 0 → ∀ i j : ℕ, |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
      (C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ)) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j *
        |(val f z : ℝ)|)
    (z : ℤ × ℤ) (hz : |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ))
    (hH : val H z ≠ 0) (hfz : |(val f z : ℝ)| ≤ N) (hv1 : Y ^ (3 / 2 : ℝ) ≤ z.2)
    (hv2Impl : (z.2 : ℝ) ≤ 2 * Y ^ (3 / 2 : ℝ)) (hNLePow_3 : N ≤ Y ^ (11 / 10 : ℝ))
    (hbig : (C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)|) ^ 8 ≤ Y) :
    |(val G z : ℝ)| ≤ Y ^ (9 / 4 : ℝ) := by
  set IdealValuationSubringCondition_2 := C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) / |(cs : ℝ)| with hKG
  have ha : 0 < a := by linarith
  have hY0Impl : 0 < Y := by linarith
  have hcs' : 0 < |(cs : ℝ)| := abs_pos.2 (by exact_mod_cast hcs)
  have hMulEqMulNonneg_23 : 0 ≤ IdealValuationSubringCondition_2 := by positivity
  have hPowEqBy_769 : IdealValuationSubringCondition_2 ≤ Y ^ (1 / 8 : ℝ) := by
    calc IdealValuationSubringCondition_2 = (IdealValuationSubringCondition_2 ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hMulEqMulNonneg_23]; norm_num
      _ ≤ Y ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hbig (by norm_num)
  have hB1 : 1 ≤ Y ^ (3 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have heightLeFinrank := rangePolynomialIdentityLe hκ hLtInProof_12 z hz (by linarith)
  have hUnfoldIdentity_4 : 0 ≤ logHeightLeFinrank_2 z := by unfold logHeightLeFinrank_2; positivity
  have hu := mulLeAdd_22 hκ hLtInProof_12 hY hz hv1 hv2Impl
  have hPowIdentity_110 : logHeightLeFinrank_2 z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ) := by
    calc logHeightLeFinrank_2 z ^ (1 / 60 : ℝ) ≤ (2 * (2 + a + κ) * Y ^ (3 / 2 : ℝ)) ^ (1 / 60 : ℝ) :=
          Real.rpow_le_rpow hUnfoldIdentity_4 (by nlinarith) (by norm_num)
      _ = _ := by
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hY0Impl.le]; norm_num
  have hUnitsGt : 1 + |(z.1 : ℝ)| ≤ (1 + 2 * (a + κ)) * Y := by
    rw [abs_of_pos (by nlinarith)]; nlinarith
  have hMulEqPow_5 : |(cs : ℝ)| * IdealValuationSubringCondition_2 = C0 * (2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * (1 + 2 * (a + κ)) := by
    rw [hKG]; field_simp
  have hexpImpl : Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) = Y ^ (9 / 4 : ℝ) := by
    rw [show (9 / 4 : ℝ) = 1 / 8 + (1 / 40 + 1 + 11 / 10) by norm_num, Real.rpow_add hY0Impl,
      Real.rpow_add hY0Impl, Real.rpow_add hY0Impl, Real.rpow_one]
  have key : |(cs : ℝ)| * |(val G z : ℝ)| ≤ |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by
    calc |(cs : ℝ)| * |(val G z : ℝ)|
        ≤ C0 * logHeightLeFinrank_2 z ^ (1 / 60 : ℝ) * (1 + |(z.1 : ℝ)|) * |(val f z : ℝ)| :=
          evalPderiv hfv pderivInProof_11 z hH
      _ ≤ C0 * ((2 * (2 + a + κ)) ^ (1 / 60 : ℝ) * Y ^ (1 / 40 : ℝ)) * ((1 + 2 * (a + κ)) * Y) *
          Y ^ (11 / 10 : ℝ) := by gcongr; exact hfz.trans hNLePow_3
      _ = (|(cs : ℝ)| * IdealValuationSubringCondition_2) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by rw [hMulEqPow_5]; ring
      _ ≤ |(cs : ℝ)| * Y ^ (1 / 8 : ℝ) * (Y ^ (1 / 40 : ℝ) * Y * Y ^ (11 / 10 : ℝ)) := by gcongr
      _ = |(cs : ℝ)| * Y ^ (9 / 4 : ℝ) := by rw [mul_assoc, hexpImpl]
  exact le_of_mul_le_mul_left key hcs'

theorem imageLeAdd (T : Finset (ℤ × ℤ)) (P Q : ℤ × ℤ → Prop) (M W : ℝ) (hW : 0 < W)
    (hM : 0 ≤ M) (hU : ∀ z ∈ T, 0 ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ M) (hPQ : ∀ z ∈ T, P z ∧ ¬ Q z)
    (h3 : ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
      (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ W) → (∀ i, P (z i)) → ∃ i, Q (z i)) :
    ((T.image Prod.fst).card : ℝ) ≤ 2 * (M / W + 1) := by
  classical
  apply cardAbsSubLtOneOfFloorEqFloor _ M W hW hM
  · intro u hu
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    exact hU z hz
  · intro x hx y hy w hw hxy hxw hyw h1 h2 h4
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hw
    have a1 := abs_sub_lt_iff.1 h1
    have a2 := abs_sub_lt_iff.1 h2
    have a4Impl := abs_sub_lt_iff.1 h4
    obtain ⟨i, hi⟩ := h3 ![p, q, s]
      (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all)
      (by intro i j; fin_cases i <;> fin_cases j <;> simp <;> linarith)
      (by intro i; fin_cases i <;> simp [(hPQ p hp).1, (hPQ q hq).1, (hPQ s hs).1])
    fin_cases i
    · exact (hPQ p hp).2 (by simpa using hi)
    · exact (hPQ q hq).2 (by simpa using hi)
    · exact (hPQ s hs).2 (by simpa using hi)

end Arithmetic.Deduction.BinaryValues.SliceMulRpowTheory
