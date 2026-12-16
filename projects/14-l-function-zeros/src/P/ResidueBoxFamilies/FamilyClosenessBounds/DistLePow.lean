module
public import P.ResidueBoxFamilies.FamilyClosenessBounds.IndepCondition
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.GaloisPrimeEstimates.TruncatedTowers.InlMemCone
public import P.GaloisPrimeEstimates.ScaleParameters.SpanLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.SqrtLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {grImpl : TendstoFinsetSumCondition} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem distLePow_41 (H : IndepCondition w sc grImpl q q' p g g' top lam)
    {finiteIndexInProof_22 : NeZeroFamZModCellData w sc q p} {lamInProof_99 : NeZeroFamZModCellData w sc q' ((1 - lam) • g')} {lamInProof_98 : NeZeroFamZModCellData w sc q ((1 - lam) • g)}
    (rpowLeRpowOfExponentLe : ResidueFamilyEstimates.NeZeroSubmoduleZModData finiteIndexInProof_22) (tmInProof_4 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_99) (tmInProof_3 : ResidueFamilyEstimates.NeZeroSubmoduleZModData lamInProof_98)
    {Z : MixedSampleSpace → ZMod q} {X' : MixedSampleSpace → ZMod q'} (setoidInProof_19 : IsUniformLocal fun o => (Z o, X' o)) :
    dist (finiteIndexInProof_22.Y Z ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') (lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z) ≤ sc.T ^ (1 / 100 : ℝ) := by
  have hT := H.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  set s := sc.T ^ (1 / 1000 : ℝ) with hs
  set x := sc.T ^ (1 / 2000 : ℝ) with hx
  have hxs : x ≤ s := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hx0 : 0 ≤ x := Real.rpow_nonneg hT0Impl.le _
  have hLogBound_37 : 1 ≤ Real.log sc.T := by
    have he : Real.exp 1 ≤ sc.T := by linarith [Real.exp_one_lt_d9, sc.tEqLeSelfPowLe]
    have h := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at h
  have hx1 : x + 1 ≤ s := by linarith [H.logBound]
  set Q : ℕ := ⌈Real.exp x⌉₊ with hQEqAdd
  have hQPos : 0 < Q := Nat.ceil_pos.mpr (Real.exp_pos x)
  haveI : NeZero Q := ⟨hQPos.ne'⟩
  have hQ1Impl : Real.exp x ≤ (Q : ℝ) := Nat.le_ceil _
  have hQ2Impl : (Q : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  have hPosOfNeZeroIdentity : x ≤ Real.log Q :=
    calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
      _ ≤ Real.log Q := Real.log_le_log (Real.exp_pos x) hQ1Impl
  have hLogIdentity_16 : Real.log Q ≤ s := by
    have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast hQPos
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h1 : (1 : ℝ) ≤ Real.exp x := Real.one_le_exp hx0
    have h3 : (Q : ℝ) ≤ Real.exp (x + 1) := by
      rw [Real.exp_add]
      nlinarith
    have h4 : Real.log Q ≤ x + 1 := by
      have h5 := Real.log_le_log hAevalGtElim h3
      rwa [Real.log_exp] at h5
    linarith
  obtain ⟨J⟩ := (H.logInProof_10 top H.of_applyInProof.2.2.2 H.tiles.2.2.2 fun _ _ => le_rfl).1 Q hPosOfNeZeroIdentity hLogIdentity_16
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.expLeAdd
    rw [h] at h1
    simp at h1
  have hw := sc.existsComputableEffectiveCase P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.naturalInProof P hP
  have hHahnSeriesIdentity : (1 : ℝ) ≤ sc.Y := by linarith [hw.2]
  have transvectionInProof_6 : ∀ b : ℕ → ℝ → ℝ≥0, (∀ m, Measurable (b m)) → (∀ m μ, b m μ ≤ top m μ) →
      rangeIoi sc.n b b ≤ s := by
    intro b hbmImpl hbt
    calc rangeIoi sc.n b b ≤ sc.n * Real.log sc.Y :=
          rangeIoiLeLog hbmImpl (fun m μ => (hbt m μ).trans (J.le_one m μ)) hHahnSeriesIdentity fun m μ h => by
            have h' : top m μ ≠ 0 := fun h0 => h (le_antisymm ((hbt m μ).trans h0.le) zero_le)
            obtain ⟨h1, h2⟩ := J.supp m μ h'
            exact ⟨h1, h2.trans_le (hw.1.trans hw.2)⟩
      _ ≤ s := hT.2.1
  have hft : ∀ m μ, (1 - lam) * g' m μ ≤ top m μ := fun m μ => le_trans le_add_self (H.le_top m μ)
  have hgp := transvectionInProof_6 p H.of_applyInProof.1.1 fun m μ => le_trans le_self_add (H.le_top m μ)
  have hgf := transvectionInProof_6 ((1 - lam) • g') (fun m => (H.of_applyInProof.2.2.1.1 m).const_smul (1 - lam)) fun m μ => hft m μ
  have hgh := transvectionInProof_6 ((1 - lam) • g) (fun m => (H.of_applyInProof.2.1.1 m).const_smul (1 - lam)) fun m μ =>
    le_trans (mul_le_mul_of_nonneg_left (H.subalgebraBound_2 m μ) zero_le) (hft m μ)
  have hcell : ∀ {b : ℕ → ℝ → ℝ≥0} {q₀ : ℕ} [NeZero q₀] (ζ : NeZeroFamZModCellData w sc q₀ b), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ →
      rangeIoi sc.n b b ≤ s → ∀ X : MixedSampleSpace → ZMod q₀, IsUniformLocal X → radius (ζ.Y X) ≤ 2 * s := by
    intro b q₀ _ ζ hζ hg X hX
    have h1 := (abs_le.mp (hζ.powEqFinrank X hX)).2
    have powLePowIffRightOfLtOne : 1 / sc.T ≤ 1 := (div_le_one hT0Impl).2 coefficientNormInProof
    have hs1 : 1 ≤ s := Real.one_le_rpow coefficientNormInProof (by norm_num)
    have hn := valueNonneg (ζ.Y X)
    nlinarith
  have hZImpl : IsUniformLocal Z := IsUniformLocal.computableGt (E := Z) (E' := X') setoidInProof_19
  have hX' : IsUniformLocal X' := IsUniformLocal.snd (E := Z) (E' := X') setoidInProof_19
  have hLogEqLogNatCastNonneg_5 : Real.log q' ≤ s := by
    have hPosOfNeZeroIdentity_2 : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
    have hExpBound_10 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ coefficientNormInProof
    have h1 : (q' : ℝ) ≤ q := by nlinarith [H.qq]
    exact (Real.log_le_log hPosOfNeZeroIdentity_2 h1).trans (H.inrInProof.trans hxs)
  have hF : radius (lam • entropyFiltration w.A.toGaussianGeometry X') ≤ s := by
    rw [valuationIdentity_3]
    have h1 : radius (entropyFiltration w.A.toGaussianGeometry X') ≤ √s := ZeroFreeHalfPlane.locPowIdentityLe w.A.toGaussianGeometry hX' id hLogEqLogNatCastNonneg_5
    have hs1 : 1 ≤ s := Real.one_le_rpow coefficientNormInProof (by norm_num)
    have h2 : √s ≤ s := by
      have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ s by linarith)
      have h4 := Real.sqrt_nonneg s
      nlinarith
    have hl : (lam : ℝ) ≤ 1 := by exact_mod_cast H.lamLeExp
    have h5 := valueNonneg (entropyFiltration w.A.toGaussianGeometry X')
    have h6Impl := lam.2
    nlinarith
  have hp := hcell finiteIndexInProof_22 rpowLeRpowOfExponentLe hgp Z hZImpl
  have hf := hcell lamInProof_99 tmInProof_4 hgf X' hX'
  have hh := hcell lamInProof_98 tmInProof_3 hgh Z hZImpl
  have hA := ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 (finiteIndexInProof_22.Y Z) (lam • entropyFiltration w.A.toGaussianGeometry X')
  have hB := ZeroFreeHalfPlane.SqrtLeLeftSqrtNonnegTheory.addBound_19 (lamInProof_99.Y X') (lamInProof_98.Y Z)
  have hd := ZeroFreeHalfPlane.distLeAdd_12 (finiteIndexInProof_22.Y Z ⊞₂ lam • entropyFiltration w.A.toGaussianGeometry X') (lamInProof_99.Y X' ⊞₂ lamInProof_98.Y Z)
  have hfin : 7 * s ≤ sc.T ^ (1 / 100 : ℝ) := by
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
    have hPowEqPowLePowRight_2 : (7 : ℝ) ≤ (10 : ℝ) ^ (45 : ℝ) := by
      have e3Impl : (10 : ℝ) ^ (45 : ℝ) = (10 : ℝ) ^ (45 : ℕ) := by
        exact_mod_cast Real.rpow_natCast (10 : ℝ) 45
      rw [e3Impl]
      norm_num
    have hs0 : 0 ≤ s := Real.rpow_nonneg hT0Impl.le _
    rw [hsplit]
    nlinarith
  linarith

end ArtinLSeries.CoefficientNets.TilesHXTheory.TilesConstSmulTheory
