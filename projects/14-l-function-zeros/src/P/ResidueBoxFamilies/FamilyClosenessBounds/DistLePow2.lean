module

public import P.ResidueBoxFamilies.ResidueFamilyEstimates.EtaleCoordinatesCondition
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.SqrtLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
  {a : ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}

theorem distLePow_23 (hOneLeExp : θ ≤ 1) (hT : TendstoNhdsCondition sc) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : (q' : ℝ) * sc.T ^ 4 ≤ q)
    (hMinGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => min (a m μ) θ)) (hSubGt_4 : w.AtTopMeasureCondition sc Q (fun m μ => a m μ - θ))
    {hMinGt : NeZeroFamZModCellData w sc q (fun m μ => min (a m μ) θ)} {minInProof_12 : NeZeroFamZModCellData w sc q' (fun m μ => a m μ - θ)} (hPowEqOne : NeZeroSubmoduleZModData hMinGt) (minInProof_13 : NeZeroSubmoduleZModData minInProof_12)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (hMinGt.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') (minInProof_12.Y X') ≤ sc.T ^ (1 / 100 : ℝ) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  have hs1 : 1 ≤ s := Real.one_le_rpow coefficientNormInProof (by norm_num)
  have transvectionInProof_6 : ∀ {b : ℕ → ℝ → ℝ≥0} {Q₀ : ℕ} [NeZero Q₀], w.AtTopMeasureCondition sc Q₀ b → rangeIoi sc.n b b ≤ s := by
    intro b Q₀ _ J
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h1 := sc.ω.expLeAdd
      rw [h] at h1
      simp at h1
    have hw := sc.existsComputableEffectiveCase P hP
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
    calc rangeIoi sc.n b b ≤ sc.n * Real.log sc.Y :=
          rangeIoiLeLog J.of_applyInProof.1 J.le_one hHahnSeriesIdentity
            (fun m μ h => ⟨(J.supp m μ h).1, (J.supp m μ h).2.trans_le (hw.1.trans hw.2)⟩)
      _ ≤ s := hT.2.1
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : NeZeroFamZModCellData w sc q₀ b), NeZeroSubmoduleZModData ζ →
      rangeIoi sc.n b b ≤ s → ∀ X : MixedSampleSpace → ZMod q₀, IsUniformLocal X → radius (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.powEqFinrank X hX)).2
    have powLePowIffRightOfLtOne : 1 / sc.T ≤ 1 := (div_le_one hT0Impl).2 coefficientNormInProof
    have hn := valueNonneg (ζ.Y X)
    nlinarith
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E := Z) (E' := X') setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd (E := Z) (E' := X') setoidInProof_19
  have hLogEqLogNatCastNonneg_5 : Real.log q' ≤ s := by
    have hPosOfNeZeroIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have hcoordEach_2 : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have hCastPosIdentity : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    have h1 : (q' : ℝ) ≤ Q := by nlinarith
    exact (Real.log_le_log hPosOfNeZeroIdentity_2 h1).trans hLogLePow_11
  have hF : radius (θ • entropyFiltration w.A.toGaussianGeometry X') ≤ s := by
    rw [valuationIdentity_3]
    have h1 : radius (entropyFiltration w.A.toGaussianGeometry X') ≤ √s :=
      ZeroFreeHalfPlane.locPowIdentityLe w.A.toGaussianGeometry hX' id hLogEqLogNatCastNonneg_5
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hθ : (θ : ℝ) ≤ 1 := by exact_mod_cast hOneLeExp
    have h5 := valueNonneg (entropyFiltration w.A.toGaussianGeometry X')
    have h6Impl := θ.2
    nlinarith
  have hm := hcell hMinGt hPowEqOne (transvectionInProof_6 hMinGt_4) Z hZImpl
  have hr := hcell minInProof_12 minInProof_13 (transvectionInProof_6 hSubGt_4) X' hX'
  have prodMulDistribHprod := ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 (hMinGt.Y Z) (θ • entropyFiltration w.A.toGaussianGeometry X')
  have hd := ZeroFreeHalfPlane.distLeAdd_12 (hMinGt.Y Z ⊞₂ θ • entropyFiltration w.A.toGaussianGeometry X') (minInProof_12.Y X')
  have hfin : 5 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hsplit : sc.T ^ (1 / 100 : ℝ) = s * sc.T ^ (9 / 1000 : ℝ) := by
      rw [hs, ← Real.rpow_add hT0Impl]
      norm_num
    have h10Impl : (10 : ℝ) ^ (45 : ℝ) ≤ sc.T ^ (9 / 1000 : ℝ) := by
      have e1 : (10 : ℝ) ^ (45 : ℝ) = ((10 : ℝ) ^ (5000 : ℝ)) ^ (9 / 1000 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        norm_num
      have e2 : (10 : ℝ) ^ (5000 : ℝ) = (10 : ℝ) ^ (5000 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 5000
      rw [e1, e2]
      exact Real.rpow_le_rpow (by positivity) hT.1 (by norm_num)
    have hPowEqPowLePowRight_2 : (5 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have e3Impl : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [e3Impl]
      norm_num
    rw [hsplit]
    nlinarith
  linarith

end ArtinLSeries.ResidueFamilyEstimates.TilesHXTheory
