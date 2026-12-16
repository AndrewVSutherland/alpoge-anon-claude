module

public import P.ResidueBoxFamilies.OrderReduction.LogBound3
public import P.BoxTileEstimates.ShearedBoxEstimates.ScBound
public import P.ResidueBoxFamilies.OrderReduction.BoxValCastOfLt
public import P.ResidueBoxFamilies.OrderReduction.ArtinLSeries
public import P.BoxTileEstimates.ShearedBoxEstimates.Exact
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZero
public import P.ResidueBoxFamilies.ProductApproximation.HUSqrtNonneg
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.GaloisPrimeEstimates.ScaleParameters.CardBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

def artinLSeries_47 (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem powLeLog_29 (hS : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl rInProof_4 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype rInProof_4] [Nonempty σ]
    {e : InjectiveElimCondition Pl rInProof_4 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : OrderReductionHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    padicAlgCl c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : mvPolynomialInProof_2 w sc h η (matrixInProof_118 A f) q D R o ε),
    ∀ X₀ : MixedSampleSpace → Box q, IsUniformLocal X₀ →
      ∃ D' : BinaryForms.Data w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.subalgebraMvPolynomial ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, ZeroFreeHalfPlane.ValuationLamCondition ℓ D'.saturatedFiltration u p ≤
          artinLSeries_47 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.famBox_2 (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.saturatedFiltration.fiber ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (artinLSeries_47 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨ofRealIdentity, hcx⟩ := scBound hS
  obtain ⟨ce, hce⟩ := BoxTileEstimates.exact hS
  obtain ⟨cn, hcnImpl⟩ := PowLePowIffLeftCardCongrTheory.existsNeZero hS
  obtain ⟨cs, hcs⟩ := logBound_248 (ofRealIdentity + ce + cn + 1)
  refine ⟨5 * (ofRealIdentity + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl rInProof_4 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz submoduleFrame_36 hMBound_6 submoduleFrame_37 s X₀ hValuationIdentity_3
  set c' := ofRealIdentity + ce + cn + 1 with hc'
  have coefficientNormInProof_3 : (10 : ℝ) ^ 5000 ≤ sc.T := hH.subfieldIdentity_2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) coefficientNormInProof_3
  have hT0Impl : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hh1Impl : 1 ≤ h := le_trans isPreconnectedInProof_12 hE.maxBound
  have hh : 0 < h := lt_of_lt_of_le one_pos hh1Impl
  have ht1Impl : (1 : ℝ) ≤ (t : ℝ) := le_trans isPreconnectedInProof_12 htc
  have hCoeffEqAlgebraMap : (1 : ℝ≥0) ≤ t := by exact_mod_cast ht1Impl
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogIdentity_35 : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) coefficientNormInProof_3
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have hTBound_2 : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) coefficientNormInProof_3 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have hG3 : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans coefficientNormInProof_3 sc.maxBound)
  clear coefficientNormInProof_3
  have hByIdentity_708 : 12 ≤ Θ := by
    have h10Impl : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.logBound_22
    linarith
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    have h3 := hH.powLeCur
    have hvImpl := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast hvImpl.1) hvImpl.2
  have hLeTransIdentity_68 : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) hLogBound_37
  have hLogIdentity_126 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, invLeInv, hG, hCS, hQb, hJImpl⟩ :=
    hcs hH (padicAlgCl.mono (by omega) hE) hSup hLogIdentity_126 hlo hU' hUT hOneLeHn
  haveI := hQ
  let matrixMorGt : ∀ α, w.AtTopMeasureCondition sc (Q α) (ofApply h η (matrixInProof_118 A f) α) := fun α => (hJImpl α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have hk3 : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hTBound_2)
  have hPowEqFloorLe : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    exact_mod_cast Nat.le_floor (hH.submoduleMatrixBound.trans h1)
  have hValueNonneg_89 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, ofApply h η (matrixInProof_118 A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ hNeInProof
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ hNeInProof
    rw [Finset.mem_Ico] at hi
    have hb := MemIocLeFloorTheory.mulBoundInProof_177 (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have hJ0Impl : (0 : ℝ) ≤ J := by linarith [hH.powBoundInProof_9]
  have hMatrixBound : BoxTileEstimates.ArtinLSeriesCondition_2 e q 1 J := fun π => by
    have h1 := hH.completionIdentity π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hOneLeHn hJ0Impl) (Nat.cast_nonneg _)
    linarith
  have hLogIdentity_268 : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) submoduleFrame_37
  have hFrameIdentity_4 : 0 ≤ Θ := by linarith
  have hLogIdentity_389 : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have hZModDistinct_2 : (m : ℝ) ≤ 12 * Θ := by linarith
  have hLogIdentity_285 : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.hLogBound_7]
  have hLogEqBy_314 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) hTBound_2
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) hOneLeHn
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hT0Impl] at h1
    have := hE.logBound_22
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have hLogEqBy_128 : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have hAevalGtElim := hCS.hPowBound_17 α₀
    have hHahnSeriesIdentity : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.logBound_36 sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) hHahnSeriesIdentity) hAevalGtElim
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have hAlgebraMapNeZero : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left hAlgebraMapNeZero (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [hLogIdentity_389 α₀]
  have hWeierstrassP : ∀ u : Fin k', MemIocLeFloorTheory.artinLSeries_55 Hn u ≠ 0 ∧ MemIocLeFloorTheory.artinLSeries_55 Hn u ≠ 1 :=
    fun u => by
      have := MemIocLeFloorTheory.unfoldLeFloorLe hOneLeHn u
      omega
  have hMulEqBy_129 : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.powBoundInProof_15
    rw [hH.univIdentity] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have hG1Impl : 1 ≤ sc.G := le_trans coefficientNormInProof sc.maxBound
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
    have hFInProof_3 : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le coefficientNormInProof) (le_self_pow₀ hhT (by omega))) hE.hPowBound_5
    have realInProof_49 : (t : ℝ) ≤ sc.G := le_trans hH.wLeV hFInProof_3
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.maxBound
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ hG1Impl (by omega)
      _ ≤ sc.ω.Λ := hE.hPowBound_16
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with castAddInProof_7
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [castAddInProof_7]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have hR2Impl : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have realInProof_49 : (t : ℝ) ≤ sc.G := by
      have hhT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hh1Impl coefficientNormInProof
      exact le_trans hH.wLeV (le_trans (le_trans (le_mul_of_one_le_right hh.le coefficientNormInProof)
        (le_self_pow₀ hhT (by omega))) hE.hPowBound_5)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right realInProof_49 (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans hG3 (le_self_pow₀ hG1Impl (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left hG3 (by positivity)
    rw [castAddInProof_7]
    push_cast
    linarith
  obtain ⟨rangeNatDegree_2, hCastSuccIdentity, hRMembership, hDz⟩ := hcx c' (by omega) w sc g invLeInv hG e (ofApply h η (matrixInProof_118 A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS matrixMorGt (MemIocLeFloorTheory.artinLSeries_55 Hn) (MemIocLeFloorTheory.injectiveInProof_126 Hn)
    (fun u => MemIocLeFloorTheory.absOfNonnegUnfold hOneLeHn u) t hCoeffEqAlgebraMap Rx hR1 hR2Impl X₀ hValuationIdentity_3
  obtain ⟨hordImpl, hSLeUniv⟩ := hce c' (by omega) w sc g invLeInv hG e (ofApply h η (matrixInProof_118 A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.powBoundInProof_9]) hMatrixBound (12 * Θ) hZModDistinct_2
    hLogIdentity_389 hLogIdentity_285 hLogEqBy_314 hLogEqBy_128 matrixMorGt (MemIocLeFloorTheory.artinLSeries_55 Hn) (MemIocLeFloorTheory.injectiveInProof_126 Hn) hk3 hPowEqFloorLe
    (fun u => MemIocLeFloorTheory.absOfNonnegUnfold hOneLeHn u) hWeierstrassP t hCoeffEqAlgebraMap hH.wLeV hMulEqBy_129 hΛ X₀ hValuationIdentity_3 rangeNatDegree_2 hCastSuccIdentity
    (fun u => by rw [hRMembership u]; exact ⟨hR1, hR2Impl⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.hPowEqLog_2]
    exact Real.sqrt_sq hH.hValueNonneg_7
  have hErrBound : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ artinLSeries_47 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (MemIocLeFloorTheory.logLeMax hByIdentity_708 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.hValueNonneg_7 hT0Impl)
  refine ⟨rangeNatDegree_2, fun v => ?_, fun ℓ p => hErrBound _ (hordImpl ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (MemIocLeFloorTheory.artinLSeries_55 Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (MemIocLeFloorTheory.hnStrictBound Hn u)
    have hNeInProof : ν v ≠ MemIocLeFloorTheory.artinLSeries_55 Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hArtinLSeriesDistinct : ((ν v : ℤ) : ℚ) - (MemIocLeFloorTheory.artinLSeries_55 Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast hNeInProof
    simp only [BinaryForms.Data.natDegreeNeEval, hCastSuccIdentity u]
    simp [zMod_9]
    first
      | exact hNeInProof
      | (intro h0; apply hArtinLSeriesDistinct; linarith)
      | (intro h0; apply hNeInProof; linarith)
      | (intro h0; apply hNeInProof; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (MemIocLeFloorTheory.artinLSeries_55 Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have hCastNonnegIdentity_36 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have hAddEqBy_222 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have hNeInProof : ∀ u : Fin k', ν v ≠ MemIocLeFloorTheory.artinLSeries_55 Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (MemIocLeFloorTheory.hnStrictBound Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := hErrBound _ (hSLeUniv (ν v) hAddEqBy_222 hNeInProof)
    have d1 : dist ((e.famBox_2 (ν v) s.y).Y X₀) ((e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (FamilyOperations.CondSuccCondition.distDistBound 1 _ (FamilyOperations.CondSuccCondition.comapSubmodule _ s.isOpenMemTarget)) X₀ hValuationIdentity_3
    have d2 := hcnImpl c' (by omega) w sc g invLeInv hG e (ofApply h η (matrixInProof_118 A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS matrixMorGt
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.powBoundInProof_9 hH.completionIdentity hH.hPowEqLog_2 hH.hValueNonneg_7 X₀ hValuationIdentity_3
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have hNodes_2 : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (BoxTileEstimates.subInProof_30 e (fun α => (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (BoxTileEstimates.subInProof_30 e (fun α => (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ hNodes_2, one_mul]
    have triImpl := dist_triangle4 (t • (e.famBox_2 (ν v) s.y).Y X₀)
      (t • (e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X₀)
      (t • (BoxTileEstimates.subInProof_30 e (fun α => (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • rangeNatDegree_2.saturatedFiltration.fiber ((ν v : ℚ), (1 : ℚ)))
    have e1 := ArithmeticProofFramework.RadialMetricAction.distIdentity t ((e.famBox_2 (ν v) s.y).Y X₀)
      ((e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X₀)
    have e2 := ArithmeticProofFramework.RadialMetricAction.distIdentity t ((e.famBox_2 (ν v) (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X₀)
      ((BoxTileEstimates.subInProof_30 e (fun α => (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q).Y X₀)
    have e3Impl : dist (t • (BoxTileEstimates.subInProof_30 e (fun α => (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • rangeNatDegree_2.saturatedFiltration.fiber ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (rangeNatDegree_2.saturatedFiltration.fiber ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (BoxTileEstimates.subInProof_30 e (fun α => (matrixMorGt α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ν v) q).Y X₀) := by
      rw [hC, ArithmeticProofFramework.RadialMetricAction.distIdentity, dist_comm]
      simp
    rw [e1, e2, e3Impl] at triImpl
    have ht0Impl : (0 : ℝ) ≤ t := t.2
    have b1Impl := mul_le_mul_of_nonneg_left d1 ht0Impl
    have b2Impl := mul_le_mul_of_nonneg_left d2 ht0Impl
    have b3Impl := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 hCastNonnegIdentity_36)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (artinLSeries_47 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (artinLSeries_47 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end ArtinLSeries.BoxShearEstimates.EtaleCoordinatesGenusCondition
