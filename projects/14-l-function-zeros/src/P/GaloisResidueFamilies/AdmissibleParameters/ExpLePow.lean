module

public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.ResidueBoxFamilies.GaloisShiftParameters.AntitoneIco
public import P.GaloisPrimeEstimates.ArithmeticDegree.GaloisPrimeEstimateInputs
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.CardBound
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ArithmeticDegree.AlgebraMapIdentity
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.AlgebraMapBound

@[expose] public section

namespace ArtinLSeries.SubTranscendentalCondition.IsLittleOLogIdAtTopFloorNatCastTheory

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field.QuantitativeImpl

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

namespace IsLittleOLogIdAtTopFloorNatCastTheory_2

theorem logLeX_6 (B : ℝ) : ∀ᶠ x : ℝ in Filter.atTop, 2 * |B| * Real.log x ≤ x := by
  have h2 : (0 : ℝ) < 2 * |B| + 1 := by positivity
  have h := Real.isLittleO_log_id_atTop.bound (c := 1 / (2 * |B| + 1)) (by positivity)
  filter_upwards [h, Filter.eventually_ge_atTop 1] with x hx hx1
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx1
  simp only [Real.norm_eq_abs, id, abs_of_nonneg hl, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at hx
  have h3 : (2 * |B| + 1) * Real.log x ≤ x := by
    calc (2 * |B| + 1) * Real.log x ≤ (2 * |B| + 1) * (1 / (2 * |B| + 1) * x) :=
          mul_le_mul_of_nonneg_left hx h2.le
      _ = x := by field_simp
  nlinarith

theorem spanBound_2 {T : ℝ} (hT : 1 ≤ T) {i j : ℕ} (h : i ≤ j) : T ^ i ≤ T ^ j := pow_le_pow_right₀ hT h

theorem primesENNRealIdentity (T : ℝ) (c : ℕ) : ((T ^ c)⁻¹ / T) ^ 4 = (T ^ ((c + 1) * 4))⁻¹ := by
  rw [div_eq_mul_inv, ← mul_inv, ← pow_succ, inv_pow, ← pow_mul]

theorem mulLePow_31 {T x v : ℝ} (hT : 1 ≤ T) (hxTImpl : x ≤ T) (a : ℕ) (hvImpl : v ≤ T ^ a * x) :
    v * T ≤ T ^ (a + 2) := by
  have h1 : T ^ a * x ≤ T ^ a * T := mul_le_mul_of_nonneg_left hxTImpl (by positivity)
  calc v * T ≤ T ^ a * T * T := mul_le_mul_of_nonneg_right (hvImpl.trans h1) (by linarith)
    _ = T ^ (a + 2) := by ring

end IsLittleOLogIdAtTopFloorNatCastTheory_2

theorem expLePow_8 (w₀ : PairMemDomUpperData L) (c c' : ℕ) (hc : 2 ≤ c) :
    ∃ B : ℝ, ∀ᶠ x : ℝ in Filter.atTop, ∃ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (h : ℝ),
      w.toSubmoduleMaskElimMaskData = w₀.toSubmoduleMaskElimMaskData ∧ sc.T = x ^ c ∧ sc.e = (sc.T ^ c)⁻¹ ∧ sc.τ = (sc.e / sc.T) ^ 4 ∧
      1 ≤ h ∧ h ≤ x ^ B ∧ (∀ h' : ℝ, h ≤ h' → h' ≤ h * x → IndepConditionNumberFieldIsGalois w c B x sc h') ∧
      ∀ g : TendstoFinsetSumCondition, h ≤ g.β → g.β ≤ h * x → (g.K : ℝ) ≤ sc.T → Real.exp (g.K * g.η) ≤ sc.T →
        w.AlgebraMapCondition_4 c' sc g sc.T ∧ (g.β * sc.T) ^ c' ≤ sc.G ∧ g.β⁻¹ ≤ sc.τ := by
  classical
  obtain ⟨d, hd⟩ : ∃ n : ℕ, n = Module.finrank ℚ L := ⟨_, rfl⟩
  have hd1Impl : 1 ≤ d := hd ▸ Module.finrank_pos
  obtain ⟨a, ha⟩ : ∃ n : ℕ, n = 5 * c + c' + 4 := ⟨_, rfl⟩
  obtain ⟨cm, hcmImpl⟩ : ∃ n : ℕ, n = c + c' := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ n : ℕ, n = (a + 2) * cm := ⟨_, rfl⟩
  obtain ⟨Lx, hOneLeLog⟩ : ∃ n : ℕ, n = (W + c) * 20 + W * c := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ n : ℕ, n = Lx + cm * (d + 1) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ n : ℕ, n = c * (E + 3 * d * cm) + 1 := ⟨_, rfl⟩
  have hW1Impl : 1 ≤ W := by
    have : 0 < (a + 2) * cm := Nat.mul_pos (by omega) (by omega)
    omega
  have memComplSingletonIff : (W + c) * 20 ≤ Lx := by rw [hOneLeLog]; exact le_add_right le_rfl
  have hWcImpl : W * c ≤ Lx := by rw [hOneLeLog]; exact le_add_left le_rfl
  have withTopInProof_5 : W ≤ Lx := (by omega : W ≤ (W + c) * 20).trans memComplSingletonIff
  have hLE : Lx ≤ E := by rw [hE]; exact le_add_right le_rfl
  have hPowPos : W ≤ E := withTopInProof_5.trans hLE
  have hA3 : c * cm * (3 * d) ≤ A := by rw [hA]; nlinarith [Nat.zero_le (c * E)]
  obtain ⟨B', C, hC0Impl, consValFinOne⟩ := algebraMapIdentity_71 L (A := (A : ℝ)) (by exact_mod_cast (by omega : 0 < A))
  obtain ⟨hPowPos_12, hPowPos_10, hPowPos_9, hframesInProof⟩ := w₀.toSubmoduleMaskElimMaskData.algebraMapBound_3 C
  let w₁ : PairMemDomUpperData L := { w₀ with algebraMapInProof := hPowPos_12, m0 := hPowPos_10, algebraMapInProof_5 := hframesInProof }
  have hw₁ : C ≤ w₁.algebraMapInProof := hPowPos_9
  obtain ⟨BtImpl, hBt⟩ : ∃ r : ℝ, r = |B'| + 1 + ((c * a : ℕ) : ℝ) := ⟨_, rfl⟩
  have hValueNonneg_119 : 0 ≤ BtImpl := by rw [hBt]; positivity
  refine ⟨BtImpl, ?_⟩
  filter_upwards [consValFinOne w₁ hw₁, IsLittleOLogIdAtTopFloorNatCastTheory_2.logLeX_6 BtImpl, Filter.eventually_ge_atTop (max 100 C),
    Real.tendsto_log_atTop.eventually_ge_atTop (max (w₁.algebraMapInProof ^ 10) (Real.log 2))] with x hx differentiableOnEqExp hHxpos_7 hLogIdentity_8
  have hLeTransIdentity_6 : (100 : ℝ) ≤ x := (le_max_left _ _).trans hHxpos_7
  have hxC : C ≤ x := (le_max_right _ _).trans hHxpos_7
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hAlgebraMapLeLog : w₁.algebraMapInProof ^ 10 ≤ Real.log x := (le_max_left _ _).trans hLogIdentity_8
  have hl2Impl : Real.log 2 ≤ Real.log x := (le_max_right _ _).trans hLogIdentity_8
  have hAlgebraMapNeZero : 0 ≤ Real.log x := Real.log_nonneg hx1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = x ^ c := ⟨_, rfl⟩
  have hxTImpl : x ≤ T := by rw [hT]; exact le_self_pow₀ hx1 (by omega)
  have coefficientNormInProof : 1 ≤ T := hx1.trans hxTImpl
  have hT0Impl : 0 < T := by linarith
  have hTBound_2 : 100 ≤ T := hLeTransIdentity_6.trans hxTImpl
  have hScEqPowNonneg : x ^ 2 ≤ T := by rw [hT]; exact pow_le_pow_right₀ hx1 hc
  obtain ⟨ζ, hζ⟩ : ∃ z : ℝ, z = (T ^ cm)⁻¹ := ⟨_, rfl⟩
  have hζ1 : ζ ≤ 1 := by rw [hζ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
  have hValueNonneg_2 : 0 ≤ ζ := by rw [hζ]; exact inv_nonneg.2 (pow_pos hT0Impl _).le
  have hFinrankEqBy_18 : x ^ (-((A : ℝ) / (3 * (Module.finrank ℚ L : ℝ)))) ≤ ζ := by
    rw [← hd]
    have hd0Impl : (0 : ℝ) < 3 * d := by positivity
    have hexpImpl : ((c * cm : ℕ) : ℝ) ≤ (A : ℝ) / (3 * d) := by
      rw [le_div_iff₀ hd0Impl]; exact_mod_cast hA3
    calc x ^ (-((A : ℝ) / (3 * d))) ≤ x ^ (-((c * cm : ℕ) : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hexpImpl)
      _ = ζ := by rw [Real.rpow_neg hx0.le, Real.rpow_natCast, hζ, hT, pow_mul]
  obtain ⟨w', ω, Y, hH, hAlgebraMapLeT, -, hPowEqLeMulOfOneLeRight, hDepthLe_11, hDepthLe_12, floorNatCast, hΛ⟩ := hx ζ hFinrankEqBy_18 hζ1
  rw [Real.rpow_natCast] at hPowEqLeMulOfOneLeRight
  rw [← hd] at hΛ
  have hxA : x ^ A = T ^ (E + 3 * d * cm) * x := by rw [hA, hT, ← pow_mul, pow_succ]
  have zeroRe : T ^ E ≤ T ^ (E + 3 * d * cm) := IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof (by omega)
  have hYE : T ^ E ≤ (Y : ℝ) :=
    calc T ^ E ≤ T ^ (E + 3 * d * cm) * x := zeroRe.trans (le_mul_of_one_le_right (pow_pos hT0Impl _).le hx1)
      _ = x ^ A := hxA.symm
      _ ≤ Y := hPowEqLeMulOfOneLeRight
  have hPowIdentity_909 : C * T ^ E ≤ (Y : ℝ) :=
    calc C * T ^ E ≤ x * T ^ (E + 3 * d * cm) := mul_le_mul hxC zeroRe (pow_pos hT0Impl _).le hx0.le
      _ = x ^ A := by rw [hxA]; ring
      _ ≤ Y := hPowEqLeMulOfOneLeRight
  have hHahnSeriesIdentity : (1 : ℝ) ≤ Y := (one_le_pow₀ coefficientNormInProof).trans hYE
  have hY0Impl : (0 : ℝ) < Y := by linarith
  have hValueNonneg_27 : T ^ Lx ≤ ω.Λ := by
    have hz : ζ ^ (d + 1) * T ^ E = T ^ Lx := by
      rw [hζ, hE, inv_pow, ← pow_mul, pow_add, mul_comm (T ^ Lx), ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ hT0Impl.ne'), one_mul]
    calc T ^ Lx = ζ ^ (d + 1) * (C * T ^ E) / C := by
          rw [← hz, mul_div_assoc, mul_div_cancel_left₀ _ hC0Impl.ne']
      _ ≤ ζ ^ (d + 1) * Y / C :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPowIdentity_909 (pow_nonneg hValueNonneg_2 _)) hC0Impl.le
      _ ≤ ω.Λ := hΛ
  have hce : (T ^ c)⁻¹ ≤ 1 / T := by
    rw [one_div]
    exact inv_anti₀ hT0Impl (by simpa using IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof (by omega : 1 ≤ c))
  have hLogBound_41 : Real.log (2 * (Y : ℝ)) ≤ BtImpl * Real.log x := by
    rw [Real.log_mul (by norm_num) hY0Impl.ne']
    have h1 : Real.log Y ≤ B' * Real.log x := by
      have := Real.log_le_log hY0Impl hDepthLe_11
      rwa [Real.log_rpow hx0] at this
    have h2 : B' * Real.log x ≤ |B'| * Real.log x := mul_le_mul_of_nonneg_right (le_abs_self _) hAlgebraMapNeZero
    have h3 : 0 ≤ ((c * a : ℕ) : ℝ) * Real.log x := mul_nonneg (Nat.cast_nonneg _) hAlgebraMapNeZero
    have h4 : BtImpl * Real.log x = |B'| * Real.log x + Real.log x + ((c * a : ℕ) : ℝ) * Real.log x := by
      rw [hBt]; ring
    linarith
  have hn : ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * x := by have := Nat.ceil_lt_add_one hx0.le; linarith
  have naturalInProof_40 : ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ T := by
    have hLogEqLogNonneg_148 : 0 ≤ Real.log (2 * (Y : ℝ)) := Real.log_nonneg (by linarith)
    calc ((⌈x⌉₊ : ℕ) : ℝ) * Real.log (2 * (Y : ℝ)) ≤ (2 * x) * (BtImpl * Real.log x) :=
          mul_le_mul hn hLogBound_41 hLogEqLogNonneg_148 (by linarith)
      _ = x * (2 * |BtImpl| * Real.log x) := by rw [abs_of_nonneg hValueNonneg_119]; ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left differentiableOnEqExp hx0.le
      _ = x ^ 2 := by ring
      _ ≤ T := hScEqPowNonneg
  let sc : UltrafilterTendstoAtTopRepData :=
    { ω := ω, n := ⌈x⌉₊, T := T, e := (T ^ c)⁻¹, τ := ((T ^ c)⁻¹ / T) ^ 4, G := T ^ W, lo := Y,
      Y := 2 * Y, existsComputableEffectiveCase := floorNatCast, nBound := Nat.ceil_pos.2 hx0, hLogLeT := naturalInProof_40, tEqLeSelfPowLe := hTBound_2,
      maxBound := by simpa using IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof hW1Impl, valuePos := inv_pos.2 (pow_pos hT0Impl c), addLeLog := hce,
      valuePos_2 := pow_pos (div_pos (inv_pos.2 (pow_pos hT0Impl c)) hT0Impl) 4, hPowBound_2 := le_rfl,
      hPowBound := by
        rw [div_inv_eq_mul, ← pow_add, ← pow_mul]
        exact (IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof memComplSingletonIff).trans hValueNonneg_27 }
  have hvT : ∀ v : ℝ, T ^ a ≤ v → v ≤ T ^ a * x → ∀ k : ℕ, k ≤ cm → (v * T) ^ k ≤ T ^ W := by
    intro v hv1 hv2Impl k hk
    have hv0Impl : 0 ≤ v := (pow_pos hT0Impl a).le.trans hv1
    calc (v * T) ^ k ≤ (T ^ (a + 2)) ^ k :=
          pow_le_pow_left₀ (mul_nonneg hv0Impl hT0Impl.le) (IsLittleOLogIdAtTopFloorNatCastTheory_2.mulLePow_31 coefficientNormInProof hxTImpl a hv2Impl) k
      _ = T ^ ((a + 2) * k) := by rw [← pow_mul]
      _ ≤ T ^ W := IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof (by rw [hW]; exact Nat.mul_le_mul_left _ hk)
  have hAddSubCancelRightIdentity : ∀ v : ℝ, T ^ a ≤ v → 100 * T * v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := by
    intro v hv1
    rw [IsLittleOLogIdAtTopFloorNatCastTheory_2.primesENNRealIdentity]
    have hp : 100 * T * T ^ ((c + 1) * 4) ≤ v := by
      calc 100 * T * T ^ ((c + 1) * 4) ≤ T * T * T ^ ((c + 1) * 4) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hTBound_2 hT0Impl.le) (pow_pos hT0Impl _).le
        _ = T ^ ((c + 1) * 4 + 2) := by ring
        _ ≤ T ^ a := IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof (by omega)
        _ ≤ v := hv1
    have hv0Impl : 0 < v := lt_of_lt_of_le (pow_pos hT0Impl a) hv1
    rw [← div_eq_mul_inv, div_le_iff₀ hv0Impl, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hT0Impl _)]
    linarith
  have hByIdentity_72 : ∀ v : ℝ, T ^ a ≤ v → v⁻¹ ≤ ((T ^ c)⁻¹ / T) ^ 4 := fun v hv1 => by
    have := hAddSubCancelRightIdentity v hv1
    have hv0Impl : 0 ≤ v⁻¹ := inv_nonneg.2 ((pow_pos hT0Impl a).le.trans hv1)
    have h2 : v⁻¹ ≤ 100 * T * v⁻¹ := by nlinarith
    linarith
  have hPowIdentity_197 : ∀ k : ℕ, k ≤ cm → ζ ≤ (T ^ k)⁻¹ := fun k hk => by
    rw [hζ]; exact inv_anti₀ (pow_pos hT0Impl k) (IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof hk)
  have hfl : ⌊(Y : ℝ)⌋₊ = Y := Nat.floor_natCast Y
  have hPowIdentity_68 : ∀ k : ℕ, k ≤ cm → w'.SubalgebraIdealCondition ω ⌊(Y : ℝ)⌋₊ (T ^ k)⁻¹ := fun k hk => by
    rw [hfl]; exact PairMemDomUpperData.SubalgebraIdealCondition.mono w' (hPowIdentity_197 k hk) hDepthLe_12
  have hToPairIdentity_2 : w'.algebraMapInProof ^ 10 ≤ Real.log x := by rw [hAlgebraMapLeT]; exact hAlgebraMapLeLog
  have hlo : (Y : ℝ) = ((⌊(Y : ℝ)⌋₊ : ℕ) : ℝ) := by rw [hfl]
  refine ⟨w', sc, T ^ a, hH, hT, rfl, rfl, one_le_pow₀ coefficientNormInProof, ?_, ?_, ?_⟩
  · rw [hT, ← pow_mul, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hBt]; linarith [abs_nonneg B'])
  · intro h' hh1Impl hh2Impl
    have hpowImpl := hvT h' hh1Impl hh2Impl c (by omega)
    exact
      { tEqLeSelfPowLe := le_of_eq hT.symm
        n_eq := rfl
        addLeLog := le_rfl
        hLe_13 := hByIdentity_72 h' hh1Impl
        hMulBound_14 := hAddSubCancelRightIdentity h' hh1Impl
        hPowLeH := (IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof (by omega : c ≤ a)).trans hh1Impl
        mulBoundInProof_2 := hpowImpl.trans ((IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof hPowPos).trans hYE)
        hPowBound := hpowImpl.trans ((IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof withTopInProof_5).trans hValueNonneg_27)
        realInProof_7 := hlo
        thin := PairMemDomUpperData.SubalgebraIdealCondition.totalDegreeEqZero w' (hPowIdentity_68 c (by omega))
        powBoundInProof_17 := le_rfl
        hLogBound_5 := hLogBound_41
        hPowBound_5 := hpowImpl
        hPowBound_15 := by
          show (T ^ W) ^ c ≤ ω.Λ
          rw [← pow_mul]
          exact (IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof hWcImpl).trans hValueNonneg_27
        thinInProof := hPowIdentity_68 c (by omega)
        algebraMapLeS := hToPairIdentity_2 }
  · intro g hg1 hg2 hK hexpImpl
    have hpowImpl := hvT g.β hg1 hg2 c' (by omega)
    refine ⟨⟨⟨hK, hexpImpl, (IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof (by omega : c' ≤ a)).trans hg1,
        hpowImpl.trans ((IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof hPowPos).trans hYE),
        hpowImpl.trans ((IsLittleOLogIdAtTopFloorNatCastTheory_2.spanBound_2 coefficientNormInProof withTopInProof_5).trans hValueNonneg_27), hlo,
        PairMemDomUpperData.SubalgebraIdealCondition.totalDegreeEqZero w' (hPowIdentity_68 c' (by omega)), le_rfl⟩, hPowIdentity_68 c' (by omega), ?_⟩,
      hpowImpl, hByIdentity_72 g.β hg1⟩
    calc w'.algebraMapInProof ^ 10 ≤ Real.log x := hToPairIdentity_2
      _ ≤ x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
      _ ≤ T := hxTImpl

end ArtinLSeries.SubTranscendentalCondition.IsLittleOLogIdAtTopFloorNatCastTheory
