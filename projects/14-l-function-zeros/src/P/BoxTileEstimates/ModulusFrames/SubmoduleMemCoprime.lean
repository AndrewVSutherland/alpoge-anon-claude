module

public import P.BoxTileEstimates.TiledBoxFamilies.NeZeroFamZModCellData
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.PowLeMatrix
public import P.EntropyEstimates.ScaleWindowEstimates.DistLeMul
public import P.EntropyEstimates.ScaleWindowEstimates.ExistsPrimeExp
public import P.GaloisReductionEstimates.UniformModularVariables.BValLt
public import P.GaloisReductionEstimates.EquivariantFamilies.DistLeB
public import P.BoxTileEstimates.ModulusFrames.CardBound2
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.GaloisPrimeEstimates.ResidueVariableSplitting.SubmoduleElimZMod

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.MatrixDimDimData

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

set_option maxHeartbeats 800000 in
theorem submoduleMemCoprime (hS : NeZeroMeasurableConditionCondition) :
    ∃ c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ q₀ : ℕ, q₀.Prime → (q₀ : ℝ) ≤ sc.T →
    ∀ l L : ℕ, l + L ≤ g.K → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (m : ℕ), m ≤ sc.n → MeasurableCondition m a → (∀ j μ, a j μ ≤ 1) → g.LamCondition a →
      (∀ j μ, a j μ ≠ 0 → ∃ i ∈ Finset.Ico l (l + L), μ ∈ g.tendstoGtElimDistinct i) →
    ∀ (q' : ℕ) [NeZero q'], (q₀ : ℝ) ^ m * sc.T ^ c ≤ q' → ∀ ζ' : ArtinLSeries.NeZeroFamZModCellData w sc q' a,
    ∀ (submoduleInProof_35 : ℕ) [NeZero submoduleInProof_35], (∀ P ∈ sc.ω.S, Nat.Coprime submoduleInProof_35 P) →
    ∀ (q : ℕ) [NeZero q], (submoduleInProof_35 : ℝ) * q' * (g.β * sc.T) ^ c ≤ q → Real.log q ≤ sc.T / 4 →
    ∀ (M : ℕ) [NeZero M], (q : ℝ) * (g.β * sc.T) ^ c ≤ M → Real.log ((submoduleInProof_35 * M : ℕ) : ℝ) ≤ sc.T / 2 →
    ∀ (bInProof_5 : w.AtTopMeasureCondition sc M a) (submoduleInProof_695 : w.AtTopMeasureCondition sc (submoduleInProof_35 * M) a),
    ∀ (J : w.AtTopMeasureCondition sc q a) (X₁ : MixedSampleSpace → ZMod q) (E : MixedSampleSpace → ZMod submoduleInProof_35) (X' : MixedSampleSpace → ZMod q'),
      IsUniformLocal (fun o => (X₁ o, E o, X' o)) →
      dist (J.Y (fun o => X₁ o + ((E o).val : ZMod q) + ((submoduleInProof_35 * (X' o).val : ℕ) : ZMod q)) ⊞₂
          entropyFiltration w.A.toGaussianGeometry (pairVariables X₁ E))
        (ζ'.Y X' ⊞₂ entropyFiltration w.A.toGaussianGeometry (pairVariables X₁ E)) ≤ 10 / sc.T := by
  obtain ⟨cF, hF⟩ := existsPrimeExp hS 10
  refine ⟨cF + 30, ?_⟩
  intro w sc g hR hG q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q' _ hq' ζ' submoduleInProof_35 _ hcop q _ hq logInProof_150 M _ hM
    hMeasureLeAdd labOfApply Jst J X₁ E X' hU
  have hT : 100 ≤ sc.T := sc.tEqLeSelfPowLe
  have hT0Impl : 0 < sc.T := by linarith
  have coefficientNormInProof : 1 ≤ sc.T := by linarith
  have qIdentity : sc.e ≤ (sc.T ^ (cF + 30))⁻¹ := hR.1.1
  have hArithmeticActionMemSubmodule : g.β⁻¹ ≤ sc.τ := hR.1.2
  have hPowBound_72 : sc.T ^ (cF + 30) ≤ g.β := hR.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have filterInProof_54 : 0 < g.β := by linarith
  have logInProof_149 : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left hT0Impl.le hAddBound_15
  have hMulEqLeTrans_5 : 1 ≤ g.β * sc.T := le_trans coefficientNormInProof logInProof_149
  have hD1 : 1 ≤ (g.β * sc.T) ^ (cF + 30) := one_le_pow₀ hMulEqLeTrans_5
  have hD0 : 0 < (g.β * sc.T) ^ (cF + 30) := by linarith
  have hPowIdentity_916 : sc.T ^ 10 ≤ (g.β * sc.T) ^ (cF + 30) :=
    (pow_le_pow_left₀ (by linarith) logInProof_149 10).trans (pow_le_pow_right₀ hMulEqLeTrans_5 (by omega))
  have hSubmoduleEqOneLeIffNeZero : 1 ≤ submoduleInProof_35 := Nat.one_le_iff_ne_zero.mpr (NeZero.ne submoduleInProof_35)
  have hSubmoduleIdentity_156 : (1 : ℝ) ≤ submoduleInProof_35 := by exact_mod_cast hSubmoduleEqOneLeIffNeZero
  have hOneLeIffNeZeroIdentity_9 : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hMulLeM : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have naturalInProof_41 : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have realInProof_54 : (q' : ℝ) * (g.β * sc.T) ^ (cF + 30) ≤ q := by
    refine le_trans ?_ hq
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hSubmoduleIdentity_156
  have hMStrictBound : (q : ℝ) ≤ M := le_trans (le_mul_of_one_le_right hMulLeM.le hD1) hM
  have hMaxEqBy_16 : (q' : ℝ) * sc.T ^ 10 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_left hPowIdentity_916 (by positivity)) (realInProof_54.trans hMStrictBound)
  have hNM : ((submoduleInProof_35 * M : ℕ) : ℝ) = submoduleInProof_35 * M := by push_cast; ring
  have hSubmoduleEqLeMulOfOneLeLeft : (M : ℝ) ≤ ((submoduleInProof_35 * M : ℕ) : ℝ) := by rw [hNM]; exact le_mul_of_one_le_left naturalInProof_41.le hSubmoduleIdentity_156
  have hSubmoduleEqBy_65 : (submoduleInProof_35 : ℝ) ≤ ((submoduleInProof_35 * M : ℕ) : ℝ) := by
    rw [hNM]; exact le_mul_of_one_le_right (by linarith) (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne M))
  have hLogEqLeTrans_9 : Real.log M ≤ sc.T / 2 := le_trans (Real.log_le_log naturalInProof_41 hSubmoduleEqLeMulOfOneLeLeft) hMeasureLeAdd
  have hLogEqLeTrans_14 : Real.log submoduleInProof_35 ≤ sc.T / 2 := le_trans (Real.log_le_log (by linarith) hSubmoduleEqBy_65) hMeasureLeAdd
  have hLogEqBy_179 : Real.log submoduleInProof_35 + Real.log M ≤ sc.T / 2 := by
    rw [← Real.log_mul (by positivity) naturalInProof_41.ne', ← hNM]; exact hMeasureLeAdd
  have hSubmoduleIdentity_114 : ((submoduleInProof_35 * M : ℕ) : ℝ) ≤ Real.exp (sc.T / 2) :=
    (Real.log_le_iff_le_exp (by rw [hNM]; positivity)).1 hMeasureLeAdd
  have hexpImpl : Real.exp (sc.T / 2) ≤ Real.exp sc.T := Real.exp_le_exp.2 (by linarith)
  have hConstantCoeffEqZero_2 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) (by positivity)) hq'
  have injectiveAlgebraMap_26 : ParWidthFactorialBoundTestData cF sc g := ParWidthFactorialBoundTestData.mono (by omega) hR
  have errInProof_15 : (g.β * sc.T) ^ cF ≤ sc.G := le_trans (pow_le_pow_right₀ hMulEqLeTrans_5 (by omega)) hG
  have hEBound : sc.e * sc.T ^ 20 ≤ 1 := by
    have memComplSingletonIff : (sc.T ^ (cF + 30))⁻¹ ≤ (sc.T ^ 20)⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof (by omega))
    have := mul_le_mul_of_nonneg_right (qIdentity.trans memComplSingletonIff) (by positivity : (0 : ℝ) ≤ sc.T ^ 20)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨r, B'', hMinGt_2⟩ := BSubRightTheory.finsuppIdentity (M := M) X₁ E X' hU
  obtain ⟨naturalInProof_47, hOneIdentity_15, hVr, hIsUnitEqBy, hWcImpl, hXLeExp, hXB, indepInProof_55, bInProof_3⟩ := BSubRightTheory.bGt hMinGt_2
  let e4 : ZMod submoduleInProof_35 × ZMod M × ZMod q' × (ZMod q × ZMod submoduleInProof_35) ≃
      (ZMod M × ZMod q') × (ZMod submoduleInProof_35 × (ZMod q × ZMod submoduleInProof_35)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, t.2.2.2))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hBX : IsUniformLocal (pairVariables B'' X') := (indepIff.1 (ExportDependsOnTheory.submoduleIndep naturalInProof_47 e4)).1
  have hIndepIffIdentity_26 := indepIff.1 hBX
  have hIndepIffIdentity : IsUniformLocal X' := hIndepIffIdentity_26.2.1
  have hLr : Loc r := hVr.2.1
  have hLocIdentity_39 : Loc (BSubRightTheory.submoduleZMod_100 r B'' X₁ E) := indepInProof_55.1
  have hLc : Loc (pairVariables X₁ E) := hWcImpl.2.1
  have hLocEqIdealCondition : Loc B'' := hIndepIffIdentity_26.1.1
  have hLocEqLocGt : Loc (pairVariables B'' (pairVariables X₁ E)) := AbsSubLeExpectEqSumDivCardTheory.locGt hLocEqIdealCondition hLc Prod.mk
  have hBaseChangeIdentity_2 : Loc (pairVariables r (pairVariables B'' (pairVariables X₁ E))) := AbsSubLeExpectEqSumDivCardTheory.locGt hLr hLocEqLocGt Prod.mk
  have hlq : Real.log q ≤ sc.T / 4 := logInProof_150
  have hHc : H (pairVariables X₁ E) ≤ sc.T := by
    refine (logBound_3 hLc).trans ?_
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul hMulLeM.ne' (by positivity)]
    linarith
  have hTBound_11 : H (BSubRightTheory.submoduleZMod_100 r B'' X₁ E) ≤ sc.T := by
    refine (logBound_3 hLocIdentity_39).trans ?_
    rw [ZMod.card]; linarith
  have carrierInProof_20 : H (pairVariables B'' (pairVariables X₁ E)) ≤ sc.T := by
    refine (logBound_3 hLocEqLocGt).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, Nat.cast_mul, Nat.cast_mul,
      Real.log_mul naturalInProof_41.ne' (by positivity), Real.log_mul hMulLeM.ne' (by positivity)]
    linarith
  have hHs : H (pairVariables r (pairVariables B'' (pairVariables X₁ E))) ≤ 2 * sc.T := by
    refine (logBound_3 hBaseChangeIdentity_2).trans ?_
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      Real.log_mul naturalInProof_41.ne' (by positivity), Real.log_mul hMulLeM.ne' (by positivity)]
    linarith
  have bInProof_4 : IsDeterminedBy (BSubRightTheory.submoduleZMod_100 r B'' X₁ E) (pairVariables r (pairVariables B'' (pairVariables X₁ E))) := by
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    simp only [BSubRightTheory.submoduleZMod_100, h1, h2, h3, h4]
  have hFDivisibility : IsDeterminedBy (BSubRightTheory.submoduleZMod_101 X₁ E X') (pairVariables X' (pairVariables X₁ E)) := by
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    simp only [BSubRightTheory.submoduleZMod_101, h1, h2, h3]
  have hVfImpl : IsDeterminedBy (mvPolynomialPolynomial_2 B'' (lieLeNorm X')) (pairVariables B'' X') := by
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [mvPolynomialPolynomial_2, lieLeNorm, h1, h2]
  have hCardEqBy_123 : (Fintype.card (ZMod submoduleInProof_35) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact hSubmoduleEqBy_65.trans (hSubmoduleIdentity_114.trans hexpImpl)
  have h2 := distLeMul_10 w Jst labOfApply hSubmoduleEqOneLeIffNeZero hcop hLr hCardEqBy_123 hOneIdentity_15 hVr
    (fun d : ZMod submoduleInProof_35 => ((d.val : ℕ) : ℤ)) hIsUnitEqBy
    (by rw [AbsSubLeExpectEqSumDivCardTheory.valueEqZero_28 (fun o ho => ho (BSubRightTheory.submoduleZModEqSubmodule o))]; linarith [sc.valuePos_2])
  have hcardB : (Fintype.card (ZMod (submoduleInProof_35 * M)) : ℝ) ≤ Real.exp sc.T := by
    rw [ZMod.card]; exact hSubmoduleIdentity_114.trans hexpImpl
  have hAlgebraMapIdentity_39 : 2 * submoduleInProof_35 * q' / q + q' / M + q / (submoduleInProof_35 * M) ≤ sc.τ / 4 := by
    have a1 : (submoduleInProof_35 : ℝ) * q' / q ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ hMulLeM hD0]; linarith
    have a2 : (q' : ℝ) / M ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ naturalInProof_41 hD0]
      have : (q' : ℝ) ≤ q := le_trans (le_mul_of_one_le_right (by linarith) hD1) realInProof_54
      nlinarith [le_mul_of_one_le_right (by linarith : (0 : ℝ) ≤ q) hD1]
    have a3 : (q : ℝ) / (submoduleInProof_35 * M) ≤ 1 / (g.β * sc.T) ^ (cF + 30) := by
      rw [div_le_div_iff₀ (by positivity) hD0]
      nlinarith
    have hD2Impl : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ (cF + 30) := pow_le_pow_right₀ hMulEqLeTrans_5 (by omega)
    have a4Impl : 16 / (g.β * sc.T) ^ (cF + 30) ≤ sc.τ := by
      refine le_trans ?_ hArithmeticActionMemSubmodule
      rw [div_le_iff₀ hD0, inv_mul_eq_div, le_div_iff₀ filterInProof_54]
      nlinarith
    have e2 : 2 * (submoduleInProof_35 : ℝ) * q' / q = 2 * ((submoduleInProof_35 : ℝ) * q' / q) := by ring
    rw [e2]
    have : 1 / (g.β * sc.T) ^ (cF + 30) = (16 / (g.β * sc.T) ^ (cF + 30)) / 16 := by ring
    linarith
  have h1 := distLeMul_10 w Jst J (submoduleInProof_35 := 1) le_rfl (fun P _ => Nat.coprime_one_left _) hLocIdentity_39 hcardB hXLeExp hXB
    (fun b : ZMod (submoduleInProof_35 * M) => ((b.val : ℕ) : ℤ)) hIsUnitEqBy ((BSubRightTheory.submoduleZModLeSubmodule hMinGt_2).trans hAlgebraMapIdentity_39)
  have h3 := hF w sc g injectiveAlgebraMap_26 errInProof_15 q₀ hq₀ hMulLeMulOfNonnegLeftIdentity_3 l L hAlgebraMapEqLL hL a m hm hst hle hon hIcoInclusion q' hConstantCoeffEqZero_2 M hMaxEqBy_16 hLogEqLeTrans_9 labOfApply B'' X' hBX
  have hC := ζ'.cell M hMaxEqBy_16 hLogEqLeTrans_9 labOfApply B'' X' hBX
  have hlowImpl := PairMemDomUpperData.AtTopMeasureCondition.mulLeMatrix w Jst hIsUnitEqBy hLocEqLocGt carrierInProof_20
  have key := SqrtSqBTheory.distLeB_3 w.A naturalInProof_47 bInProof_4 bInProof_3 indepInProof_55 hFDivisibility hVfImpl hWcImpl (Jst.mean _ hIsUnitEqBy) (labOfApply.mean _ hOneIdentity_15)
    (J.mean _ hXLeExp) (ζ'.mean _ hIndepIffIdentity) (Jst.fix _ hIsUnitEqBy) (labOfApply.fix _ hOneIdentity_15) (J.fix _ hXLeExp) (ζ'.fix _ hIndepIffIdentity)
    (by linarith [sc.valuePos] : (0 : ℝ) ≤ 50 * sc.e) (by positivity : (0 : ℝ) ≤ (sc.T ^ 10)⁻¹)
    (one_le_pow₀ coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ 3) hHc hTBound_11 h1 h2 h3 hC hlowImpl
  exact key.trans (SqrtSqBTheory.cardBound_18 hT sc.valuePos.le hEBound hHs (by linarith) (by linarith))

end ArtinLSeries.MatrixDimDimData
