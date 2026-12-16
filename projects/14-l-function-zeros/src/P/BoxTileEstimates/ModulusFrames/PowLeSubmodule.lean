module

public import P.BoxTileEstimates.ModulusFrames.Frame
public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.BoxTileEstimates.ModulusFrames.SubmoduleMemCoprime
public import P.GaloisReductionEstimates.EquivariantFamilies.XIdentity
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
import P.GaloisPrimeEstimates.ScaleParameters.RangeIoiLeMul

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.PrimeFiveProdAssocTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries

private theorem coefficientNormLeTrans_3 {c c' : ℕ} (hcc : c ≤ c') {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (h : ParWidthFactorialBoundTestData c' sc g) : ParWidthFactorialBoundTestData c sc g := by
  obtain ⟨⟨he, hτ⟩, hK, expInProof_150, hPowBound_72, hLoBound_3, hLatticeEqBy_2, hlo, consValFinOne, hY⟩ := h
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hpowImpl : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ coefficientNormInProof hcc
  have hBaseIdentity_4 : (1 : ℝ) ≤ g.β * sc.T := by
    have : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
    nlinarith
  have hPrimeFactorsIdentity : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ c' := pow_le_pow_right₀ hBaseIdentity_4 hcc
  have hpos : 0 < sc.T ^ c := pow_pos (by linarith) c
  refine ⟨⟨le_trans he (inv_anti₀ hpos hpowImpl), hτ⟩, hK, expInProof_150, le_trans hpowImpl hPowBound_72, le_trans hPrimeFactorsIdentity hLoBound_3,
    le_trans hPrimeFactorsIdentity hLatticeEqBy_2, hlo, ?_, hY⟩
  intro P hP
  obtain ⟨h1, h2⟩ := consValFinOne P hP
  refine ⟨h1, le_trans h2 ?_⟩
  have hl : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  have : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ := inv_anti₀ hpos hpowImpl
  nlinarith

private theorem addBound_568 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    (2 / T + 10 / T * (6 * r + 10 / T)) / 2 ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : (2 / s ^ 2 + 10 / s ^ 2 * (6 * r + 10 / s ^ 2)) / 2 = (s ^ 2 + 30 * r * s ^ 2 + 50) / s ^ 4 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  have h3 : 0 ≤ s ^ 3 := by positivity
  have h1 := mul_le_mul_of_nonneg_right hr h3
  nlinarith [mul_le_mul_of_nonneg_right hs h3, mul_le_mul_of_nonneg_left hs (le_of_lt hs0)]

private theorem addBound_606 {T s r : ℝ} (hs : 10 ≤ s) (hT : T = s ^ 2) (hr : r ≤ 3 / 2 * s) :
    2 / T + 4 * (10 / T) * r ≤ 100 / s := by
  subst hT
  have hs0 : 0 < s := by linarith
  have he : 2 / s ^ 2 + 4 * (10 / s ^ 2) * r = (2 + 40 * r) / s ^ 2 := by
    field_simp
    ring
  rw [he, div_le_div_iff₀ (by positivity) hs0]
  nlinarith [mul_le_mul_of_nonneg_right hr (le_of_lt hs0)]

private theorem xLeSqrt_5 {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ 8 * T) : x ≤ 2 * Real.sqrt (2 * T) := by
  calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx).symm
    _ ≤ Real.sqrt (8 * T) := Real.sqrt_le_sqrt h
    _ = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

theorem powLeSubmodule_3 (hH : NeZeroMeasurableConditionCondition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : PairMemDomUpperData), ValuationSubringDistCondition w.A →
    ∀ (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (S z : ℝ), SubmoduleSubmoduleConditionCondition c sc g S z →
    ∀ (a : ℕ → ℝ → ℝ≥0), g.LamCondition a → ∀ (q : ℕ) [NeZero q], Real.log q ≤ z →
    ∀ (J : w.AtTopMeasureCondition sc q a) (M : ℕ), (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log M + z ≤ sc.T / 2 →
      (∀ (Q : ℕ) [NeZero Q], M ≤ Q → Q ≤ M * q → Nonempty (w.AtTopMeasureCondition sc Q a)) →
    ∀ (q' : ℕ) [NeZero q'], (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' →
    ∀ ζ' : NeZeroFamZModCellData w sc q' a,
      (∀ X : MixedSampleSpace → ZMod q', IsUniformLocal X → |radius (ζ'.Y X) ^ 2 - rangeIoi sc.n a a| ≤ 1 / sc.T) →
    ∀ (submoduleInProof_35 : ℕ) [NeZero submoduleInProof_35], (∀ P ∈ sc.ω.S, Nat.Coprime submoduleInProof_35 P) →
      (submoduleInProof_35 : ℝ) * q' * (g.β * sc.T) ^ (2 * c) ≤ q →
    ∀ (X₁ : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod submoduleInProof_35) (X' : MixedSampleSpace → ZMod q'), IsUniformLocal (fun o => (X₁ o, E o, X' o)) →
      |conePairing (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q))
               (entropyFiltration w.A.toGaussianGeometry (pairVariables X₁ E))| ≤ 100 / Real.sqrt sc.T ∧
      ∀ ρ : ℝ≥0, 1 ≤ ρ →
        dist ((J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q)) ⊞₂
            ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables X₁ E))
          (ζ'.Y X' ⊞₂ ρ • entropyFiltration w.A.toGaussianGeometry (pairVariables X₁ E)) ^ 2 ≤ 100 / Real.sqrt sc.T := by
  obtain ⟨cd, hcd⟩ := ArtinLSeries.MatrixDimDimData.submoduleMemCoprime hH
  refine ⟨cd + 3, ?_⟩
  intro c hc w hI sc g S z separableInProof_20 a ht q _ hqz J M hM cardInProof_128 hFLeM_2 q' _ hq' ζ' hζ' submoduleInProof_35 _ hNBound_4 hLogBound_45 X₁ E X' hU
  have hTBound_2 : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowBound_72 : sc.T ^ c ≤ g.β := separableInProof_20.logBound.2.2.2.1
  have hScEqHT_2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hSBound_3 : (100 : ℝ) ≤ S := le_trans separableInProof_20.hOneLeZ separableInProof_20.mulLeDim
  have hS2 : S ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) separableInProof_20.hPowBound_19
  have hzT : z ≤ sc.T / 100 := by nlinarith [separableInProof_20.mulLeDim]
  have hq1Impl : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeIffNeZeroIdentity_2 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hSubmoduleEqOneLeIffNeZero : (1 : ℝ) ≤ submoduleInProof_35 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne submoduleInProof_35)
  have hpowImpl : (g.β * sc.T) ^ cd ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 (by omega)
  have hpow2 : (g.β * sc.T) ^ c ≤ (g.β * sc.T) ^ (2 * c) := pow_le_pow_right₀ logInProof_149 (by omega)
  have hRangeEqOneLePow : (1 : ℝ) ≤ (g.β * sc.T) ^ c := one_le_pow₀ logInProof_149
  have hSubmoduleEqBy_3 : (submoduleInProof_35 : ℝ) ≤ q := by
    have h1 : (submoduleInProof_35 : ℝ) ≤ submoduleInProof_35 * q' * (g.β * sc.T) ^ (2 * c) := by
      have : (1 : ℝ) ≤ q' * (g.β * sc.T) ^ (2 * c) := one_le_mul_of_one_le_of_one_le hOneLeIffNeZeroIdentity_2 (one_le_pow₀ logInProof_149)
      nlinarith
    linarith
  have hSubmoduleIdentity_115 : submoduleInProof_35 ≤ q := by exact_mod_cast hSubmoduleEqBy_3
  have hMPos : (1 : ℝ) ≤ M := le_trans (one_le_mul_of_one_le_of_one_le hq1Impl hRangeEqOneLePow) hM
  haveI : NeZero M := ⟨by intro h; rw [h] at hMPos; norm_num at hMPos⟩
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.mpr (NeZero.ne M)
  have hOneLeIffNeZeroIdentity_13 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hSubmoduleEqOneLeIffNeZero_3 : 1 ≤ submoduleInProof_35 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne submoduleInProof_35)
  have labOfApply : w.AtTopMeasureCondition sc M a := (hFLeM_2 M le_rfl (Nat.le_mul_of_pos_right M hOneLeIffNeZeroIdentity_13)).some
  have Jst : w.AtTopMeasureCondition sc (submoduleInProof_35 * M) a :=
    (hFLeM_2 (submoduleInProof_35 * M) (Nat.le_mul_of_pos_left M hSubmoduleEqOneLeIffNeZero_3) (by rw [mul_comm M q]; exact Nat.mul_le_mul_right M hSubmoduleIdentity_115)).some
  have hLogEqBy_179 : Real.log ((submoduleInProof_35 * M : ℕ) : ℝ) ≤ sc.T / 2 := by
    rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) hSubmoduleEqBy_3
    linarith
  have hsupp : ∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico 0 (0 + g.K), μ ∈ g.tendstoGtElimDistinct i := by
    intro j μ hj
    by_contra hno
    apply hj
    refine ht.2 j μ fun i hi hμ => hno ⟨i, ?_, hμ⟩
    simp [hi]
  have expInProof_150 : (g.K : ℝ) * g.η ≤ 1 := by
    have := Real.add_one_le_exp ((g.K : ℝ) * g.η)
    linarith [separableInProof_20.expBound_4]
  have hexpImpl : Real.exp (((g.K : ℕ) : ℝ) * g.η) ≤ ((5 : ℕ) : ℝ) * (1 - 1 / sc.T) := by
    have : 1 / sc.T ≤ 1 / 100 := by gcongr
    have := separableInProof_20.expBound_4
    push_cast
    linarith
  have hd := hcd w sc g (coefficientNormLeTrans_3 (by omega) separableInProof_20.logBound) (hpowImpl.trans separableInProof_20.hPowBound_5) 5 Nat.prime_five
    (by push_cast; linarith) 0 g.K (by simp) (by simpa using hexpImpl) a sc.n le_rfl J.of_applyInProof J.le_one ht hsupp q'
    (by
      have : sc.T ^ cd ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
      have h5 : (0 : ℝ) ≤ ((5 : ℕ) : ℝ) ^ sc.n := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left this h5) (by exact_mod_cast hq'))
    ζ' submoduleInProof_35 hNBound_4 q
    (by
      have h0 : (0 : ℝ) ≤ submoduleInProof_35 * q' := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left (hpowImpl.trans hpow2) h0) hLogBound_45)
    (by linarith) M
    (by
      have h0 : (0 : ℝ) ≤ q := by positivity
      exact le_trans (mul_le_mul_of_nonneg_left hpowImpl h0) hM)
    hLogEqBy_179 labOfApply Jst J X₁ E X' hU
  have hU0Impl : IsUniformLocal (pairVariables X₁ (pairVariables E X')) := hU
  have hU' : IsUniformLocal (pairVariables (pairVariables X₁ E) X') := ExportDependsOnTheory.submoduleIndep hU0Impl (Equiv.prodAssoc _ _ _).symm
  obtain ⟨hc2Impl, hX', hind⟩ := indepIff.mp hU'
  obtain ⟨hX₁, -, hIndepEqBy⟩ := indepIff.mp hU0Impl
  have hXLeExp : IsUniformLocal fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q) := by
    have h := (Indep.mvPolynomialDvdAeval hX₁ hIndepEqBy fun v : ZMod submoduleInProof_35 × ZMod q' =>
      Equiv.addRight (((v.1).val : ZMod q) + ((submoduleInProof_35 * v.2.val : ℕ) : ZMod q))).1
    convert h using 2 with o
    simp [pairVariables, add_assoc]
  have ha : (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q)).firstMoment = 0 := J.mean _ hXLeExp
  have hMeanIdentity_3 : (ζ'.Y X').firstMoment = 0 := ζ'.mean _ hX'
  have hfix : IsFixedByStabilizer X' (ζ'.Y X') := ζ'.fix _ hX'
  have hH2 : H (pairVariables X₁ E) ≤ 2 * sc.T := by
    rw [hc2Impl.H, Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    have := Real.log_le_log (by positivity) hSubmoduleEqBy_3
    linarith
  have hExpIdentity_2 : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have qIdentity : sc.e ≤ (sc.T ^ c)⁻¹ := separableInProof_20.logBound.1.1
    have h3 : sc.T ^ 3 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h3Impl : (sc.T ^ c)⁻¹ ≤ (sc.T ^ 3)⁻¹ := inv_anti₀ (by positivity) h3
    have hee : sc.e * sc.T ≤ (sc.T ^ 3)⁻¹ * sc.T := mul_le_mul_of_nonneg_right (qIdentity.trans h3Impl) hT0Impl.le
    have hidImpl : (sc.T ^ 3)⁻¹ * sc.T * 100 ≤ 1 / sc.T := by
      rw [show (sc.T ^ 3)⁻¹ * sc.T * 100 = 100 / sc.T ^ 2 by field_simp, div_le_div_iff₀ (by positivity) hT0Impl]
      nlinarith
    nlinarith
  have hg : rangeIoi sc.n a a ≤ z := by
    have h1 := rangeIoiLeMul_2 (n := sc.n) ht J.le_one J.of_applyInProof.1
    have h2 : (sc.n : ℝ) * ((g.K : ℝ) * g.η) ≤ z * 1 :=
      mul_le_mul separableInProof_20.addBound_6 expInProof_150 (by have := g.hValuePos_2; positivity) (by linarith [separableInProof_20.hOneLeZ])
    linarith
  have hJn := abs_le.mp (PairMemDomUpperData.AtTopMeasureCondition.rangeIoiLeMul w J hXLeExp)
  have hIsPrimitiveRootEqPowOfCoprime := abs_le.mp (hζ' X' hX')
  have hMulBound_26 : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
  have hna : radius (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q)) ≤
      2 * Real.sqrt (2 * sc.T) := xLeSqrt_5 (valueNonneg _) (by linarith [hJn.1, hJn.2, hIsPrimitiveRootEqPowOfCoprime.1, hIsPrimitiveRootEqPowOfCoprime.2])
  have hnx : radius (ζ'.Y X') ≤ 2 * Real.sqrt (2 * sc.T) := xLeSqrt_5 (valueNonneg _) (by linarith [hJn.1, hJn.2, hIsPrimitiveRootEqPowOfCoprime.1, hIsPrimitiveRootEqPowOfCoprime.2])
  have hn : |radius (J.Y fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q)) ^ 2 -
      radius (ζ'.Y X') ^ 2| ≤ 2 / sc.T := by
    have hPowEqLeTrans_3 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    rw [abs_le, hPowEqLeTrans_3]; constructor <;> linarith [hJn.1, hJn.2, hIsPrimitiveRootEqPowOfCoprime.1, hIsPrimitiveRootEqPowOfCoprime.2]
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt sc.T := ⟨_, rfl⟩
  have hValueNeZero_23 : 10 ≤ s := by
    rw [hs, show (10 : ℝ) = Real.sqrt (10 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsTImpl : sc.T = s ^ 2 := by rw [hs, Real.sq_sqrt hT0Impl.le]
  have hr : Real.sqrt (2 * sc.T) ≤ 3 / 2 * s := by
    have hPowEqPowLePowOfLeOne_2 : 2 * sc.T ≤ (3 / 2 * s) ^ 2 := by
      rw [show (3 / 2 * s) ^ 2 = 9 / 4 * s ^ 2 by ring, ← hsTImpl]
      linarith
    calc Real.sqrt (2 * sc.T) ≤ Real.sqrt ((3 / 2 * s) ^ 2) := Real.sqrt_le_sqrt hPowEqPowLePowOfLeOne_2
      _ = 3 / 2 * s := Real.sqrt_sq (by linarith)
  rw [← hs]
  refine ⟨?_, fun ρ hρ => ?_⟩
  · have h := ArtinLSeries.MatrixDimDimData.RationalPointInProof.matrixSqrt w.A hc2Impl.1 hX'.1 hind.symm ha hMeanIdentity_3 hfix hH2 hna hnx hd hn
    exact h.trans (addBound_568 hValueNeZero_23 hsTImpl hr)
  · have h := ArtinLSeries.MatrixDimDimData.RationalPointInProof.distLeSqrt_4 w.A hc2Impl.1 hX'.1 hind.symm ha hMeanIdentity_3 hfix hH2 hna hnx hd hn hρ
    exact h.trans (addBound_606 hValueNeZero_23 hsTImpl hr)

end ArtinLSeries.PrimeFiveProdAssocTheory
