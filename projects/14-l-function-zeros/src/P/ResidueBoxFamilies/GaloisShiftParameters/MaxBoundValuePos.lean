module

public import P.ResidueBoxFamilies.RampProfiles.ThinNEq
public import P.GaloisPrimeEstimates.ScaleParameters.LamCondition
public import P.GaloisReductionEstimates.UniformModularVariables.NatCastZmodValZMod
public import P.LogMeasureWeights.WeightFamilyBounds.DistEqFinrankZMod
public import P.GaloisPrimeEstimates.ParameterInequalities.EvalGtNcardConditionMono

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries

open ZeroFreeHalfPlane ArithmeticProofFramework.ResidueGeometry

def _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.maxBoundValuePos_4 (sc : UltrafilterTendstoAtTopRepData) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := sc.e
  τ := sc.τ / 2
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT
  tEqLeSelfPowLe := sc.tEqLeSelfPowLe
  maxBound := sc.maxBound
  valuePos := sc.valuePos
  addLeLog := sc.addLeLog
  valuePos_2 := by have := sc.valuePos_2; positivity
  hPowBound_2 := by have := sc.valuePos_2; have := sc.hPowBound_2; linarith
  hPowBound := sc.hPowBound

def _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.rootInProof_11 (sc : UltrafilterTendstoAtTopRepData) : UltrafilterTendstoAtTopRepData := sc.maxBoundValuePos_4.maxBoundValuePos_4

theorem AddBoundThinThinData_2.logBound {c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : AddBoundThinThinData_2 c B x sc h) (g : TendstoFinsetSumCondition)
    (hβ : g.β = h) (hK : (g.K : ℝ) ≤ sc.T) (expInProof_150 : Real.exp (g.K * g.η) ≤ sc.T) (m : ℕ) (h1 : 1 ≤ m)
    (hm : m ≤ sc.n) : ParWidthFactorialBoundTestData c (sc.logBound_114 m h1 hm) g := by
  subst hβ
  exact ⟨⟨hs.addLeLog, hs.hLe_13⟩, hK, expInProof_150, hs.hPowLeH, hs.mulBoundInProof_2, hs.hPowBound, hs.realInProof_7, hs.thin, hs.powBoundInProof_17⟩

theorem _root_.ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.existsLogBound (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc q a) (m : ℕ) (h1 : 1 ≤ m) (hm : m < sc.n) (ha : MeasurableCondition m a) (hY : 4 ≤ sc.Y) :
    ∃ J' : w.AtTopMeasureCondition (sc.logBound_114 m h1 hm.le).rootInProof_11 q a, J'.Y = J.Y := by
  have hτ := sc.valuePos_2
  have hY0Impl : (0 : ℝ) ≤ sc.Y := by linarith
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have prodMulDistribHprod : 10 * sc.Y ^ sc.n ≤ sc.τ * q := J.hat
  have hPowEqBy_541 : 4 * sc.Y ^ m ≤ sc.Y ^ sc.n := by
    obtain ⟨d, hd⟩ : ∃ d, sc.n = m + 1 + d := ⟨sc.n - m - 1, by omega⟩
    rw [hd, pow_add, pow_succ]
    have h1 : 1 ≤ sc.Y ^ d := one_le_pow₀ (by linarith)
    have h2 : 0 ≤ sc.Y ^ m := pow_nonneg hY0Impl m
    have h3 : 4 * sc.Y ^ m ≤ sc.Y ^ m * sc.Y := by nlinarith
    have h4 : sc.Y ^ m * sc.Y ≤ sc.Y ^ m * sc.Y * sc.Y ^ d := le_mul_of_one_le_right (mul_nonneg h2 hY0Impl) h1
    linarith
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩, ha, J.le_one, J.supp, ?_,
    J.hCardBound⟩, rfl⟩
  · have h := J.names X hX
    refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
    obtain ⟨E', hEImpl, hred⟩ := ArtinLSeries.DivLtOfLtMulAddMulDivLeftTheory.zModIdentity_179 hX P hm.le hE
    have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
    have hSumMemRange : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPY _
    have hErrBound : 2 * (sc.τ / 2 / 2) + 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ sc.τ := by
      have h3 : 3 * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / q ≤ 3 * sc.τ / 10 := by
        rw [div_le_iff₀ hq]
        nlinarith
      linarith
    have hE'' : ZModCondition_2 sc.τ E' (lieLeNorm X) := hEImpl.mono hErrBound
    have hd := hQ E' hE''
    have hcone : w.coneImpl P sc.n a E' = w.coneImpl P m a E := by
      unfold PairMemDomUpperData.coneImpl
      split_ifs with h7
      · rw [(Cone.submoduleMatrixEqSpanRange (w.sys P h7) ha hm.le hE''.valuationIdentity_2).2]
        rw [show (lowDigits (P : ℕ) m ∘ E') = E from funext hred]
      · rfl
    rw [hcone] at hd
    exact hd
  · show 10 * sc.Y ^ m ≤ sc.τ / 2 / 2 * q
    nlinarith

theorem _root_.ZeroFreeHalfPlane.PairMemDomUpperData.AtTopMeasureCondition.matrixInProof_42 (w : PairMemDomUpperData) {sc : UltrafilterTendstoAtTopRepData} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0}
    (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) (J : w.AtTopMeasureCondition (sc.logBound_114 m h1 hm) q a) (ha : MeasurableCondition m a)
    (prodMulDistribHprod : 10 * sc.Y ^ sc.n ≤ sc.τ / 2 * q) : ∃ J' : w.AtTopMeasureCondition sc.maxBoundValuePos_4 q a, J'.Y = J.Y := by
  have hτ := sc.valuePos_2
  refine ⟨⟨⟨J.Y, J.eqv, J.mean, J.fix, fun X hX => J.approx X hX, fun X hX => ?_⟩,
    Cone.CoeMaxCoeMinTheory.measurableCondition_4 ha hm, J.le_one, J.supp, prodMulDistribHprod, J.hCardBound⟩, rfl⟩
  have h := J.names X hX
  refine TotalDegreeRegularCondition.EvalGtNcardCondition.mono sc.ω h le_rfl fun P hP hQ E hE => ?_
  have distInProof_12 : ZModCondition_2 sc.τ (fun ω => lowDigits (P : ℕ) m (E ω)) (lieLeNorm X) := by
    refine ⟨PrimeCharPCondition_3.polynomialIdentity_4 hm hE.valuationIdentity_2, le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe ?_) (le_trans hE.2 (by show sc.τ / 2 ≤ sc.τ; linarith))⟩
    intro ω hNeInProof heq
    apply hNeInProof
    simp only [submoduleInProof_2] at heq ⊢
    rw [heq]
    exact polynomialIdentityEqZMod_3 hm _
  have hd := hQ _ distInProof_12
  have hcone : w.coneImpl P sc.n a E = w.coneImpl P m a (fun ω => lowDigits (P : ℕ) m (E ω)) := by
    unfold PairMemDomUpperData.coneImpl
    split_ifs with h7
    · rw [(Cone.submoduleMatrixEqSpanRange (w.sys P h7) ha hm hE.valuationIdentity_2).2]
      rfl
    · rfl
  show dist (w.A.reduceFiltration P (J.Y X)) (w.coneImpl P sc.n a E) ≤ sc.e
  rw [hcone]
  exact hd


theorem IndepCondition.differentialEqAevalAeval {c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h h' : ℝ} (hs : IndepCondition (c + 1) B x sc h) (hx : 1 ≤ x)
    (hh1Impl : h / 3 ≤ h') (hh2Impl : h' ≤ h) (m : ℕ) (h1 : 1 ≤ m) (hm : m ≤ sc.n) :
    AddBoundThinThinData_2 c B x (sc.logBound_114 m h1 hm).rootInProof_11 h' := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : sc.T ^ c ≤ sc.T ^ (c + 1) := pow_le_pow_right₀ coefficientNormInProof (Nat.le_succ c)
  have hLtOfLtOfLeIdentity : 0 < sc.T ^ c := by positivity
  have hh : sc.T ^ (c + 1) ≤ h := hs.hPowLeH
  have hPowEqOneLePow_21 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ coefficientNormInProof
  have hLtOfLtOfLeIdentity_3 : 0 < h := by linarith
  have hHcone_5 : 0 < h' := by linarith
  have hhT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) coefficientNormInProof
  have hmono : (h' * sc.T) ^ c ≤ (h * sc.T) ^ (c + 1) :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hh2Impl (by linarith)) c).trans
      (pow_le_pow_right₀ hhT (Nat.le_succ c))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show x ^ c ≤ sc.T
    exact (pow_le_pow_right₀ hx (Nat.le_succ c)).trans hs.tEqLeSelfPowLe
  · show m ≤ ⌈x⌉₊
    exact hm.trans hs.n_eq.le
  · show sc.e ≤ (sc.T ^ c)⁻¹
    exact hs.addLeLog.trans (inv_anti₀ hLtOfLtOfLeIdentity isPreconnectedInProof_12)
  · show h'⁻¹ ≤ sc.τ / 2 / 2
    have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) hh1Impl
    have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
    have h5 : 0 < h⁻¹ := inv_pos.mpr hLtOfLtOfLeIdentity_3
    have h6Impl := hs.hMulBound_14
    have h7 : 100 * h⁻¹ ≤ 100 * sc.T * h⁻¹ := by nlinarith
    linarith
  · show sc.T ^ c ≤ h'
    have h7 : sc.T ^ (c + 1) = sc.T ^ c * sc.T := pow_succ _ _
    nlinarith
  · show (h' * sc.T) ^ c ≤ sc.lo
    exact hmono.trans hs.mulBoundInProof_2
  · show (h' * sc.T) ^ c ≤ sc.ω.Λ
    exact hmono.trans hs.hPowBound
  · exact hs.realInProof_7
  · show sc.ω.ValFrameCondition ⌊sc.lo⌋₊ (sc.T ^ c)⁻¹
    intro P hP
    obtain ⟨ha, hb⟩ := hs.thin P hP
    refine ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
    linarith [inv_anti₀ hLtOfLtOfLeIdentity isPreconnectedInProof_12]
  · exact hs.powBoundInProof_17
  · exact hs.hLogBound_5
  · show (h' * sc.T) ^ c ≤ sc.G
    exact hmono.trans hs.hPowBound_5
  · show sc.G ^ c ≤ sc.ω.Λ
    have hG : (1 : ℝ) ≤ sc.G := by linarith [sc.maxBound]
    exact (pow_le_pow_right₀ hG (Nat.le_succ c)).trans hs.hPowBound_15


theorem IndepCondition.mulBoundInProof_223 {c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h h' : ℝ} (hs : IndepCondition (c + 1) B x sc h)
    (hh1Impl : h / 3 ≤ h') : sc.T * h'⁻¹ ≤ sc.τ / 2 / 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hPowEqOneLePow_21 : (1 : ℝ) ≤ sc.T ^ (c + 1) := one_le_pow₀ coefficientNormInProof
  have hLtOfLtOfLeIdentity_3 : 0 < h := by linarith [hs.hPowLeH]
  have h3 : h'⁻¹ ≤ (h / 3)⁻¹ := inv_anti₀ (by positivity) hh1Impl
  have h4 : (h / 3)⁻¹ = 3 * h⁻¹ := by field_simp
  have h5 : 0 < h⁻¹ := inv_pos.mpr hLtOfLtOfLeIdentity_3
  have h6Impl := hs.hMulBound_14
  have h8Impl : sc.T * h'⁻¹ ≤ sc.T * (3 * h⁻¹) := by rw [← h4]; exact mul_le_mul_of_nonneg_left h3 (by linarith)
  nlinarith

def _root_.ZeroFreeHalfPlane.UltrafilterTendstoAtTopRepData.maxBoundValuePos (sc : UltrafilterTendstoAtTopRepData) (e' : ℝ) (h0 : 0 < e') (h1 : e' ≤ 1 / sc.T)
    (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ) : UltrafilterTendstoAtTopRepData where
  ω := sc.ω
  n := sc.n
  T := sc.T
  e := e'
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  existsComputableEffectiveCase := sc.existsComputableEffectiveCase
  nBound := sc.nBound
  hLogLeT := sc.hLogLeT
  tEqLeSelfPowLe := sc.tEqLeSelfPowLe
  maxBound := sc.maxBound
  valuePos := h0
  addLeLog := h1
  valuePos_2 := sc.valuePos_2
  hPowBound_2 := h2
  hPowBound := h3

theorem IndepCondition.maxBoundValuePos {c : ℕ} {B x : ℝ} {sc : UltrafilterTendstoAtTopRepData} {h : ℝ} (hs : IndepCondition c B x sc h) (e' : ℝ) (h0 : 0 < e')
    (h1 : e' ≤ 1 / sc.T) (h2 : sc.τ ≤ (e' / sc.T) ^ 4) (h3 : (sc.G / e') ^ 20 ≤ sc.ω.Λ)
    (he : e' ≤ (sc.T ^ c)⁻¹) : IndepCondition c B x (sc.maxBoundValuePos e' h0 h1 h2 h3) h :=
  ⟨hs.tEqLeSelfPowLe, hs.n_eq, he, hs.hLe_13, hs.hMulBound_14, hs.hPowLeH, hs.mulBoundInProof_2, hs.hPowBound, hs.realInProof_7, hs.thin, hs.powBoundInProof_17,
    hs.hLogBound_5, hs.hPowBound_5, hs.hPowBound_15⟩

end ArtinLSeries
