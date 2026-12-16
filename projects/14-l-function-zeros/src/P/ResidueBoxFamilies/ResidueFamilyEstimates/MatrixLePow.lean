module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.FamilyClosenessBounds.LogBound2
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ArtinLSeries.ResidueFamilyEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ContinuousCoeContinuousOnInvTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem matrixLePow_5 (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : TendstoNhdsCondition sc) (hXInProof_5 : w.AtTopMeasureCondition sc Q a)
    (indepInProof_52 : w.AtTopMeasureCondition sc Q b)
    (hMinGt_4 : w.AtTopMeasureCondition sc Q ((1 / 2 : ℝ≥0) • (a + b))) {hMinGt : NeZeroFamZModCellData w sc q ((1 / 2 : ℝ≥0) • (a + b))} (hPowEqOne : NeZeroSubmoduleZModData hMinGt)
    {ζ : NeZeroFamZModCellData w sc q a} {ζ' : NeZeroFamZModCellData w sc q b} (hζ : NeZeroSubmoduleZModData ζ) (hζ' : NeZeroSubmoduleZModData ζ')
    {X : MixedSampleSpace → ZMod q} (hX : IsUniformLocal X) : |conePairing (ζ.Y X) (ζ'.Y X) - rangeIoi sc.n a b| ≤ oneInProof sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨hT0Impl, logInProof_151, he⟩ := hT
  have hLeTransIdentity_9 := sc.tEqLeSelfPowLe
  have hLtOfLtOfLeIdentity : 0 < sc.T := lt_of_lt_of_le (by norm_num) hLeTransIdentity_9
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (by norm_num) hLeTransIdentity_9
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have frameInProof_12 : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) hT0Impl (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hSdef]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) frameInProof_12
  have hPowEqBy_203 : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT0Impl
  clear hT0Impl
  have hPowEqLeSelfPow_32 : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, hPowEqLeSelfPow_32]
  have extInProof_4 : S ^ 2 ≤ sc.T := by
    rw [hSdef, ← Real.rpow_two, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have ht0Impl : 0 < t := by rw [htdef]; exact Real.rpow_pos_of_pos hLtOfLtOfLeIdentity _
  have ht1Impl : t ≤ 1 := by rw [htdef]; exact Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num)
  have idealMembershipAddBound : sc.T⁻¹ = t ^ 4 := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hLtOfLtOfLeIdentity.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hBlockTriangularEqMatrix : 1 / sc.T = t ^ 4 := by rw [one_div, idealMembershipAddBound]
  have httImpl : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one ht0Impl.le ht1Impl (by norm_num)
  have ht2Impl : t ^ 2 ≤ t := by nlinarith
  have hPowIdentity_715 : t ^ 4 ≤ 1 := by linarith
  have hLogEqHSdef : Real.log Q ≤ S := by rw [hSdef]; exact hLogLePow_11
  have hPowEqLeRfl : 2 * S ≤ S ^ 2 := by nlinarith
  have hLogLePow_12 : Real.log Q ≤ sc.T / 2 := by linarith
  have hLogEqHSdef_2 : sc.n * Real.log sc.Y ≤ S := by rw [hSdef]; exact logInProof_151
  have hEBound : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have hpowImpl : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg hLtOfLtOfLeIdentity.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans hpowImpl.le) hLtOfLtOfLeIdentity.le
    have memComplSingletonIff_6 : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ coefficientNormInProof (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ hLtOfLtOfLeIdentity (by nlinarith)
    rw [memComplSingletonIff_6] at h1
    have hMulEqMulNonneg_2 : 0 ≤ sc.e * sc.T := mul_nonneg sc.valuePos.le hLtOfLtOfLeIdentity.le
    constructor <;> linarith
  obtain ⟨hmarkedImpl, hHmarked_2⟩ := hEBound
  obtain ⟨B, hBuImpl, hBX⟩ := ResidueGeometry.isRatLeSqrt (ZMod Q) hX.1
  have pairInProof_27 : IsUniformLocal (fun o => (B o, X o)) := indepIff.2 ⟨hBuImpl, hX, hBX⟩
  have hB' : IsUniformLocal (mvPolynomialPolynomial_2 B (lieLeNorm X)) := by
    have h := Indep.mvPolynomialDvdAeval hBuImpl hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have hbasisInl : Loc B := hBuImpl.1
  have linkInProof_3 : IsPolarToInvariants (entropyFiltration w.A.toGaussianGeometry B) := matrixCondition hbasisInl
  have hFf : IsFixedByStabilizer B (entropyFiltration w.A.toGaussianGeometry B) := submoduleMatrix_3 hbasisInl
  have hH : radius (entropyFiltration w.A.toGaussianGeometry B) ^ 2 = Real.log Q := by
    rw [radius_sq_entropyFiltration_eq_entropy hbasisInl, IsUniformLocal.H hBuImpl, ZMod.card]
  have hSpanIdentity_2 : ∀ p : w.A.M.F, IsFixedByStabilizer X p → conePairing p (entropyFiltration w.A.toGaussianGeometry B) = 0 := fun p hp => by
    have h := LevelLift.matrixIdentity_27 hBX linkInProof_3 hFf (submoduleMatrix_41 (w := w) X) hp
    rw [boxEqTop, matrixEqZero_2] at h
    rw [matrixIdentity]; exact h
  have isAdicCompleteIdeal_2 := ζ.cell Q hQ hLogLePow_12 hXInProof_5 B X pairInProof_27
  have cBImpl := ζ'.cell Q hQ hLogLePow_12 indepInProof_52 B X pairInProof_27
  have countableMvPolynomial := hMinGt.cell Q hQ hLogLePow_12 hMinGt_4 B X pairInProof_27
  have fx : IsFixedByStabilizer X (ζ.Y X) := ζ.fix X hX
  have xEqZero : IsFixedByStabilizer X (ζ'.Y X) := ζ'.fix X hX
  have isHomogeneousIdentity : IsFixedByStabilizer X (hMinGt.Y X) := hMinGt.fix X hX
  have hAuxBnd := hXInProof_5.rangeIoiLeMul w hB'
  have powBoundInProof_14 := indepInProof_52.rangeIoiLeMul w hB'
  have powBoundInProof_57 := hMinGt_4.rangeIoiLeMul w hB'
  have hHBIdentity := hXInProof_5.matrixLeDist_2 w indepInProof_52 hB'
  have hHBIdentity_4 := hXInProof_5.matrixLeDist_2 w hMinGt_4 hB'
  have iBM := indepInProof_52.matrixLeDist_2 w hMinGt_4 hB'
  have xA := hζ.powEqFinrank X hX
  have ofApplyExtIffEq := hζ'.powEqFinrank X hX
  have mM := hPowEqOne.powEqFinrank X hX
  have gAImpl := (logBound_81 hXInProof_5 hB').trans hLogEqHSdef_2
  have gBImpl := (logBound_81 indepInProof_52 hB').trans hLogEqHSdef_2
  have intermediateFieldInProof_7 := (logBound_81 hMinGt_4 hB').trans hLogEqHSdef_2
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.AtTopMeasureCondition sc Q c) (_ : w.AtTopMeasureCondition sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun MatrixSuccCondition JdImpl k => integrableGtVolume_2 MatrixSuccCondition.of_applyInProof.1 JdImpl.of_applyInProof.1 MatrixSuccCondition.le_one JdImpl.le_one MatrixSuccCondition.supp k
  have hAddIdentityIdentity_13 := addIdentity_568 (n := sc.n) (I hXInProof_5 hXInProof_5) (I hXInProof_5 indepInProof_52)
  have hAddIdentityIdentity_9 := addIdentity_568 (n := sc.n) (I indepInProof_52 hXInProof_5) (I indepInProof_52 indepInProof_52)
  have hAddIdentityIdentity_5 := addIdentity_568 (n := sc.n) (I hMinGt_4 hXInProof_5) (I hMinGt_4 indepInProof_52)
  have hIBM := unfoldSumCongrEq sc.n b a
  have hAddIdentity_373 := unfoldSumCongrEq sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have hAddIdentity_440 := unfoldSumCongrEq sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := entropyFiltration w.A.toGaussianGeometry B with hF
  set u := hXInProof_5.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) with hu
  set v := indepInProof_52.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) with hvImpl
  set z := hMinGt_4.Y (mvPolynomialPolynomial_2 B (lieLeNorm X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set matrixInProof_8 := hMinGt.Y X with hmcImpl
  rw [hBlockTriangularEqMatrix] at xA ofApplyExtIffEq mM
  have nu : radius u ≤ 2 * S := hsq _ (valueNonneg _) (by rw [abs_le] at hAuxBnd; linarith only [hAuxBnd.2, gAImpl, hmarkedImpl, hPowIdentity_715])
  have normedFieldEqNorm : radius v ≤ 2 * S := hsq _ (valueNonneg _) (by rw [abs_le] at powBoundInProof_14; linarith only [powBoundInProof_14.2, gBImpl, hmarkedImpl, hPowIdentity_715])
  have nz : radius z ≤ 2 * S := hsq _ (valueNonneg _) (by rw [abs_le] at powBoundInProof_57; linarith only [powBoundInProof_57.2, intermediateFieldInProof_7, hmarkedImpl, hPowIdentity_715])
  have casesZero : radius x ≤ 2 * S := hsq _ (valueNonneg _) (by rw [abs_le] at xA; linarith only [xA.2, gAImpl, hPowIdentity_715])
  have ny : radius y ≤ 2 * S := hsq _ (valueNonneg _) (by rw [abs_le] at ofApplyExtIffEq; linarith only [ofApplyExtIffEq.2, gBImpl, hPowIdentity_715])
  have nm : radius matrixInProof_8 ≤ 2 * S := hsq _ (valueNonneg _) (by rw [abs_le] at mM; linarith only [mM.2, intermediateFieldInProof_7, hPowIdentity_715])
  have hLamEqLamSubmodule : radius F ≤ 2 * S := hsq _ (valueNonneg _) (by rw [hH]; linarith only [hLogEqHSdef])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have filterLocal : ∀ j c : w.A.M.F, IsFixedByStabilizer X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → radius j ≤ 2 * S →
      radius c ≤ 2 * S → |radius j ^ 2 - radius c ^ 2| ≤ 2 * t ^ 4 → |conePairing j F| ≤ 5 * S * t ^ 4 := by
    intro j c traceEqZero d1 hj hc hq
    rw [hBlockTriangularEqMatrix] at d1
    have h := matrixDist_2 j c F (hSpanIdentity_2 c traceEqZero)
    have s1 : radius (j ⊞₂ F) + radius (c ⊞₂ F) ≤ 8 * S := by
      have := addBound_119 j F; have := addBound_119 c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (radius (j ⊞₂ F) + radius (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (valueNonneg _) (valueNonneg _)) (by positivity)
    calc |conePairing j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := filterLocal u x fx isAdicCompleteIdeal_2 nu casesZero (by
    rw [abs_le] at hAuxBnd xA ⊢; constructor <;> linarith only [hAuxBnd.1, hAuxBnd.2, xA.1, xA.2, hmarkedImpl])
  have hβ := filterLocal v y xEqZero cBImpl normedFieldEqNorm ny (by
    rw [abs_le] at powBoundInProof_14 ofApplyExtIffEq ⊢; constructor <;> linarith only [powBoundInProof_14.1, powBoundInProof_14.2, ofApplyExtIffEq.1, ofApplyExtIffEq.2, hmarkedImpl])
  have hμ := filterLocal z matrixInProof_8 isHomogeneousIdentity countableMvPolynomial nz nm (by
    rw [abs_le] at powBoundInProof_57 mM ⊢; constructor <;> linarith only [powBoundInProof_57.1, powBoundInProof_57.2, mM.1, mM.2, hmarkedImpl])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : radius ((2 : ℝ≥0) • z) ^ 2 = 4 * radius z ^ 2 := by rw [valuationIdentity_3]; push_cast; ring
    have e2 : conePairing (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * conePairing z (u ⊞₂ v) := by
      rw [matrixIdentity_2, matrixIdentity (u ⊞₂ v) z]; push_cast; ring
    have ib := matrixBound z u v
    have c1 := matrixIdentity z u
    have c2 := matrixIdentity z v
    have n1 := powEqMatrix u v
    rw [integrableOnEqIoi, e1, e2, n1]
    rw [abs_le] at hAuxBnd powBoundInProof_14 powBoundInProof_57 hHBIdentity hHBIdentity_4 iBM
    linarith only [hAuxBnd.1, hAuxBnd.2, powBoundInProof_14.1, powBoundInProof_14.2, powBoundInProof_57.1, powBoundInProof_57.2, hHBIdentity.1, hHBIdentity.2, hHBIdentity_4.1, hHBIdentity_4.2, iBM.1, iBM.2, ib, c1, c2,
      hAddIdentityIdentity_13, hAddIdentityIdentity_9, hAddIdentityIdentity_5, hIBM, hAddIdentity_373, hAddIdentity_440]
  have hDistGt : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, hHmarked_2]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 hLtOfLtOfLeIdentity.le) two_ne_zero).1 h
  have hγ : |conePairing (u ⊞₂ v) F - 2 * conePairing z F| ≤ 2 * S * t ^ 4 := by
    have h := matrixLeDist_2 F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [matrixIdentity F (u ⊞₂ v), matrixIdentity F ((2 : ℝ≥0) • z), matrixIdentity_4] at h
    push_cast at h
    calc _ ≤ radius F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← idealMembershipAddBound]; exact mul_le_mul hLamEqLamSubmodule hDistGt dist_nonneg (by linarith)
  have hValueNonneg : conePairing (u ⊞₂ v) F - conePairing u F - conePairing v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have comapInProof_11 := matrixValueNonneg u v F nu normedFieldEqNorm hLamEqLamSubmodule hValueNonneg
  have nextCoeffInProof := matrixValueNonneg x y F casesZero ny hLamEqLamSubmodule (δ := 0) (by
    rw [hSpanIdentity_2 x fx, hSpanIdentity_2 y xEqZero, hSpanIdentity_2 (x ⊞₂ y) (ShareDistSmulTheory.submoduleMatrixGt fx xEqZero)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at nextCoeffInProof
  have detLaw : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← hBlockTriangularEqMatrix]; exact cBImpl
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← hBlockTriangularEqMatrix]; exact isAdicCompleteIdeal_2
  have t1 := matrixLeDist_2 (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := matrixLeDist_2 (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have toExtInProof : radius (x ⊞₂ F) ≤ 4 * S := by have := addBound_119 x F; linarith
  have nV : radius (v ⊞₂ F) ≤ 4 * S := by have := addBound_119 v F; linarith
  have p1 : radius (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul toExtInProof detLaw dist_nonneg (by linarith)
  have p2 : radius (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul nV dX dist_nonneg (by linarith)
  have c1 := matrixIdentity (x ⊞₂ F) (v ⊞₂ F)
  have c2 := matrixIdentity (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right hPowEqLeSelfPow_32 (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul hPowEqLeSelfPow_32 httImpl (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left ht2Impl (by positivity)
  have q1Impl : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [q1Impl, hA1]
  have addBound : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have q2Impl : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have q3Impl : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left addBound (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ oneInProof sc 2 ^ 2 := by
    have hPowIdentity_875 : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add hLtOfLtOfLeIdentity, Real.rpow_mul hLtOfLtOfLeIdentity.le, Real.rpow_two, hSdef, htdef]
    have cardInProof_2 : oneInProof sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold oneInProof
      rw [← Real.rpow_add hLtOfLtOfLeIdentity, ← Real.rpow_two, ← Real.rpow_mul hLtOfLtOfLeIdentity.le]
      congr 1
      norm_num
    have pointsInProof_17 : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [hSdef]; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [cardInProof_2, ← hPowIdentity_875]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have memComplSingletonIff_5 : (25000 : ℝ) ≤ S := le_trans (by norm_num) frameInProof_12
    linarith only [mul_le_mul_of_nonneg_left pointsInProof_17 h0, mul_le_mul_of_nonneg_left memComplSingletonIff_5 h0]
  have hx0 := hSpanIdentity_2 x fx
  have hy0 := hSpanIdentity_2 y xEqZero
  rw [abs_le] at comapInProof_11 nextCoeffInProof hHBIdentity hα hβ t1 t2 ⊢
  constructor <;> linarith only [comapInProof_11.1, comapInProof_11.2, nextCoeffInProof.1, nextCoeffInProof.2, hHBIdentity.1, hHBIdentity.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, hmarkedImpl, q1Impl, q2Impl, q3Impl, hA1, hA2, hSt, fin]

end ArtinLSeries.ResidueFamilyEstimates
