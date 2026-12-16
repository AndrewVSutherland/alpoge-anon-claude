module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.BoxPlaceSplittings.MulIdentityLeMatrix
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistBound4
public import P.ResidueBoxFamilies.BoxPlaceSplittings.DistLeMul
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Surjective

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem actInProof_14 {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : FamImpl w Γ} {y y' : FamImpl w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V hstrictImpl => by rw [← hy V]; exact h.2 A V hstrictImpl⟩

theorem logBound_444 {Q' : ℕ} [NeZero Q'] (J : w.AtTopMeasureCondition sc Q' a) (hX : ∃ X : MixedSampleSpace → ZMod Q', IsUniformLocal X) :
    rangeIoi sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, errInProof_14, _⟩ := TotalDegreeRegularCondition.EvalGtNcardCondition.exists sc.ω (J.names X hX) sc.oneStrictBound_3
  have h7 := sc.ω.naturalInProof P errInProof_14
  have hlo : sc.lo ≤ (P : ℝ) := (sc.existsComputableEffectiveCase P errInProof_14).1
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P errInProof_14).2
  have hHahnSeriesIdentity : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity hs

theorem zModGt_98 {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    SubmoduleCondition_3 fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, hvImpl⟩ := v
        ext <;> simp [← hvImpl]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem powIdentity_257 {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem powBoundInProof_1473 {X' : Type*} [MetricSpace X'] [RadialMetricAction X'] [IsCompleteCAT0 X'] {x F : X'} {θ : ℝ≥0}
    (hOneLeExp : θ ≤ 1) (hip : conePairing x F = 0) {N T : ℝ} (hT : 0 < T) (hx : radius x ^ 2 ≤ N) (hF : radius F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : radius (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have hValuePos_26 : (0 : ℝ) ≤ θ := θ.2
  have hNNRealIdentity_6 : (θ : ℝ) ≤ 1 := by exact_mod_cast hOneLeExp
  have hIsNonarchimedeanBound : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have stdAddCharInProof_13 := mul_le_mul hIsNonarchimedeanBound hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have hs2Impl : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [powIdentity_257 hT]; norm_num
  have hsq : radius (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [hs2Impl, powEqMatrix, valuationIdentity_3, matrixIdentity_2, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (valueNonneg _) hs0 two_ne_zero).1 hsq

theorem powBoundInProof_809 (hT : TendstoNhdsCondition sc) :
    2 / sc.T + 2 * oneInProof sc 1 + 80 * (oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ oneInProof sc 2 ^ 2 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have he1 : oneInProof sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [oneInProof]; norm_num
  have he2Impl : oneInProof sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [oneInProof]; norm_num
  have hE : oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add hLtOfLtOfLeIdentity]
  have hSqrtEqOneLeSqrt : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hPowEqBy_345 : 1 / sc.T ≤ oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hPowIdentity_614 : oneInProof sc 1 ≤ oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _) hSqrtEqOneLeSqrt
  have hPrimrecSuccEqTotalDegree : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans hT0Impl)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have hPowIdentity_679 : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [hPowIdentity_679] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num))
  have hsplit : oneInProof sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add hLtOfLtOfLeIdentity, he2Impl, powIdentity_257 hLtOfLtOfLeIdentity]; norm_num
  have hEpos : 0 ≤ oneInProof sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  rw [hsplit]
  have hPowEqLeTrans_3 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [hPowEqLeTrans_3, hPowEqBy_345, hPowIdentity_614, mul_le_mul_of_nonneg_right hPrimrecSuccEqTotalDegree hEpos]

theorem distBound_91 {θ : ℝ≥0} (hLe_117 : ∀ m μ, a m μ ≤ θ) (hOneLeExp : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (_J : w.AtTopMeasureCondition sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (indepInProof_51 : w.AtTopMeasureCondition sc Q₂ a) {ζ : NeZeroFamZModCellData w sc q a} (hζ : NeZeroSubmoduleZModData ζ)
    {Δ : Type} [Fintype Δ] {β : MixedSampleSpace → Δ} (hβ : Loc β) (hEposInProof : IsUniformLocal β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X)
    (indepInProof_53 : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (mvPolynomialPolynomial_2 X (κ ∘ β)) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry β) (ζ.Y X ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry β) ≤
      oneInProof sc 2 := by
  have hT0Impl : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT0Impl
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hExpBound_10 : 1 ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
  have hq0Impl : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hqQ : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right hq0Impl hExpBound_10) hQ
  have hPowIdentity_376 : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans hqQ
  have hsizeInProof_3 := Indep.mvPolynomialDvdAeval hX indepInProof_53 fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have hIndepIffIdentity : IsUniformLocal (mvPolynomialPolynomial_2 X (κ ∘ β)) := hsizeInProof_3.1
  have hIndepIdentity_160 : Indep (mvPolynomialPolynomial_2 X (κ ∘ β)) β := hsizeInProof_3.2
  set F := entropyFiltration w.A.toGaussianGeometry β with hArgIdentity
  set u := ζ.Y X with hudef
  set u' := ζ.Y (mvPolynomialPolynomial_2 X (κ ∘ β)) with maxInProof_126
  let y : FamImpl w (ZMod q × Δ) :=
    add (comapSubmodule Prod.fst toFunInvFunMap_2 ζ.toFamImpl) (distDistBound θ Prod.snd (aevalIff : FamImpl w (ZMod q × Δ)))
  have hYEqSingle : ∀ V : MixedSampleSpace → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)) = _
    rw [boxMidIdentityEq (0 : w.A.M.F), boxEqTop]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => zMod_29 Q q b v.1) _J.toNeZeroSubmoduleZModDigitsData.toFamImpl y (oneInProof sc 1) :=
    actInProof_6 (actGt (zMod_52 (fun m μ => le_refl (a m μ)) _J _J hQ₂ hLogLePow_18 indepInProof_51 hζ hQ hLogLePow_11 hT)
      (toFunInvFunMap_2 (Γ := ZMod q) (Φ := Δ))) _
  have hZModGt_4 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toNeZeroSubmoduleZModDigitsData.toFamImpl
      (distDistBound θ Prod.snd (aevalIff : FamImpl w (ZMod q × Δ))) (oneInProof sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V hstrictImpl => ?_⟩
    obtain ⟨hA, hV, hHstrictIdentity⟩ := (indepIff (E := A) (E' := V)).1 hstrictImpl
    obtain ⟨hV1, hV2, -⟩ := (indepIff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have hIndepEqMono_28 : Indep A (fun o => (V o).2) := hHstrictIdentity.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have hH2 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [IsUniformLocal.H hV2]; rw [IsUniformLocal.H hEposInProof] at hH; exact hH
    have h := ResNeZeroTheory.distBound_188 hT hLogLePow_11 _J hLe_117 hA hV2.1 hIndepEqMono_28 hH2 κ hPowIdentity_376
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry (fun o => (V o).2))) ≤ oneInProof sc 1
    rw [boxMidIdentityEq (0 : w.A.M.F), boxEqTop, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toNeZeroSubmoduleZModDigitsData.toFamImpl y
      (oneInProof sc 1) :=
    actInProof_14 (actInProof_6 hZModGt_4 (comapSubmodule Prod.fst toFunInvFunMap_2 ζ.toFamImpl))
      (fun V => boxMidIdentityEq _ _)
  have IsOpenIsConnectedCondition := actGt_4 L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.toNeZeroSubmoduleZModDigitsData.toFamImpl y
      (4 * oneInProof sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V hstrictImpl => ?_⟩
    obtain ⟨hA, hV, hHstrictIdentity⟩ := (indepIff (E := A) (E' := V)).1 hstrictImpl
    obtain ⟨hV1, hV2, hPowEqBy_184⟩ := (indepIff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := IsOpenIsConnectedCondition.2 A V hstrictImpl
    have h2 := ResNeZeroTheory.distLeMul_51 hT hLogLePow_11 hQ _J hA hV1 hV2.1 hHstrictIdentity hPowEqBy_184 κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (oneInProof sc 1 + oneInProof sc 1) + (2 * oneInProof sc 1 + 0) := by
          refine add_le_add h1 (le_trans (distBound _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * oneInProof sc 1 := by ring
  have hG : rangeIoi sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (logBound_444 _J ⟨_, (ResidueGeometry.isRatLeSqrt (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set mulIdentity : ℝ := sc.T ^ (1 / 2000 : ℝ) with mulIdentitySqrt
  have hSqrtEqOneLeSqrt : 1 ≤ mulIdentity := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have hMulIdentityLePow : mulIdentity ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hMulIdentityEqLog : mulIdentity ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [mulIdentitySqrt, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]; norm_num
  have hga : rangeIoi sc.n a a ≤ mulIdentity ^ 2 := hMulIdentityEqLog ▸ hG
  have hOneIdentity_15 : IsUniformLocal (pairVariables X β) := indepIff.2 ⟨hX, hEposInProof, indepInProof_53⟩
  have hynImpl : ∀ V : MixedSampleSpace → ZMod q × Δ, IsUniformLocal V → radius (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, hPowEqBy_184⟩ := (indepIff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [hYEqSingle]
    have hMatrixIdentity_6 : conePairing (ζ.Y fun o => (V o).1) (entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) = 0 :=
      (matrixIdentity_19 (W := w.A.toGaussianGeometry) hPowEqBy_184 (ζ.fix _ hV1)).2
    have hAddBound_16 : radius (entropyFiltration w.A.toGaussianGeometry fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [radius_sq_entropyFiltration_eq_entropy hV2.1, IsUniformLocal.H hV2]; rw [IsUniformLocal.H hEposInProof] at hH; exact hH
    have hnx := abs_le.1 (hζ.powEqFinrank _ hV1)
    have hMulBound_26 : 1 / sc.T ≤ 1 := by rw [div_le_one hLtOfLtOfLeIdentity]; exact coefficientNormInProof
    have htsImpl : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    have hs2Impl : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [powIdentity_257 hLtOfLtOfLeIdentity]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
    have hPowLeT_3 : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT0Impl
    have hEquivIdentity : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [hs2Impl, hPowLeT_3, hs0]
    refine powBoundInProof_1473 hOneLeExp hMatrixIdentity_6 hLtOfLtOfLeIdentity (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, hMulBound_26]) (by linarith only [hAddBound_16]) ?_
    nlinarith only [htsImpl, hs2Impl, hEquivIdentity, hs0]
  have hip := mulIdentityLeMatrix hT hSqrtEqOneLeSqrt hMulIdentityLePow hga hga χ (zModGt_98 κ) _J y hynImpl L hQ hLogLePow_11 _J hζ hOneIdentity_15
  rw [hYEqSingle] at hip
  change rangeIoi sc.n a a - oneInProof sc 1 - 10 * (4 * oneInProof sc 1) * mulIdentity ≤ conePairing (u ⊞₂ θ • F) u' at hip
  have hnuImpl := abs_le.1 (hζ.powEqFinrank X hX)
  have hIsUnitEqMapNonunit := abs_le.1 (hζ.powEqFinrank _ hIndepIffIdentity)
  have h0 : conePairing u F = 0 := (matrixIdentity_19 (W := w.A.toGaussianGeometry) indepInProof_53 (ζ.fix X hX)).2
  have h0Impl : conePairing u' F = 0 := (matrixIdentity_19 (W := w.A.toGaussianGeometry) hIndepIdentity_160 (ζ.fix _ hIndepIffIdentity)).2
  set f := θ • F with hfdefImpl
  have rEqZero : conePairing u f = 0 := by rw [hfdefImpl, matrixIdentity_2, h0, mul_zero]
  have hValueEqZero_26 : conePairing u' f = 0 := by rw [hfdefImpl, matrixIdentity_2, h0Impl, mul_zero]
  have hn1 : radius (u ⊞₂ f) ^ 2 = radius u ^ 2 + radius f ^ 2 := by rw [powEqMatrix, rEqZero]; ring
  have hn2 : radius (u' ⊞₂ f) ^ 2 = radius u' ^ 2 + radius f ^ 2 := by rw [powEqMatrix, hValueEqZero_26]; ring
  have hsup : conePairing (u ⊞₂ f) u' + conePairing (u ⊞₂ f) f ≤ conePairing (u ⊞₂ f) (u' ⊞₂ f) := matrixBound _ _ _
  have hff : radius f ^ 2 ≤ conePairing (u ⊞₂ f) f := by
    have h := matrixBound f u f
    rw [matrixIdentity f u, rEqZero, matrixEqPow, zero_add] at h
    rwa [matrixIdentity]
  have hd2Impl : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * oneInProof sc 1 + 80 * (oneInProof sc 1 * mulIdentity) := by
    rw [integrableOnEqIoi, hn1, hn2, matrixIdentity (u' ⊞₂ f)]
    have hPowEqLeTrans_3 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, hnuImpl.2, hIsUnitEqMapNonunit.2, hPowEqLeTrans_3]
  have hRpowNonnegIdentity_7 : 0 ≤ oneInProof sc 2 := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg hRpowNonnegIdentity_7 two_ne_zero).1 (hd2Impl.trans (mulIdentitySqrt ▸ powBoundInProof_809 hT))

end ArtinLSeries.ResidueFamilyEstimates
