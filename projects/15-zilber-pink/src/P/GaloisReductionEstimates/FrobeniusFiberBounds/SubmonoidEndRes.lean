module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.PowBound
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.MvPolynomial
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.Swap
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ValuationBoundEqOnePoint
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.MeasurableConditionAlgebraic
public import P.GaloisReductionEstimates.LiftingModels.ResTop
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.LogIdentity
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.AdjoinEqPow
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.BindLeSubmoduleZMod
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.LogLePow
public import P.GaloisReductionEstimates.AlgebraicWitnessBounds.Quantitative

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.OrderLinearOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroAlgebraicNumbersResData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

def submonoidEndRes_2 : submonoidEnd (haveIPrime_2 p.1.P) (w.A.res p.1.P).M :=
  (submonoidEnd.valuationBound_3 (Λ := haveIPrime_2 p.1.P) (M := (w.A.res p.1.P).M))^[logIdealRingHom p - 1] S.D.submonoidEndRes

namespace XEqTsubPosOfLtTheory

include S in
theorem tEqLeSelfPowLe : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.hRealBound.trans (le_self_pow₀ (by linarith [S.hRealBound]) (by norm_num))

include S in
theorem oneBound_186 : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.logBound
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [tEqLeSelfPowLe S])).trans h3

include S in
theorem cardEqCardLe : quantitativeInProof_2 p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := KerNeTopDvdPrimePowTheory.logIdentity_12 p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (quantitativeInProof p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (quantitativeInProof_2 p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem pullEqMul (s : OnePoint (AlgebraicClosureZMod p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    submonoidEnd.isIntegralToSubring s (r • z) S.submonoidEndRes_2 =
      quantitativeInProof_2 p * submonoidEnd.isIntegralToSubring ((haveIPrime_2 p.1.P).up (logIdealRingHom p - 1) s) ((r / quantitativeInProof_4 p) • z) S.D.submonoidEndRes :=
  InftyZeroPowTheory.subIdentity_13 _ _ _ _ _

theorem onePointIdentity_26 (hτ : S.D.divisorsImage.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.divisorsImage.τ • a) ^ ((p.1.P : ℕ) ^ (logIdealRingHom p - 1)) = p.1.ι a) (v : C) :
    (haveIPrime_2 p.1.P).up (logIdealRingHom p - 1) (S.E.mvPolynomialEqAeval v) = S.D.mvPolynomialEqAeval v := by
  unfold NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval
  rw [InftyZeroPowTheory.onePointIdentity_26, hQ, hτ, one_smul, S.hEqInProof_2]

theorem onePointIdentity_7 : S.D.mvPolynomialEqAeval S.D.c₀ = ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) := by
  unfold NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval
  rw [S.D.hValueEqZero, _root_.smul_zero, map_zero]

end XEqTsubPosOfLtTheory

theorem toNNRealInProof_19 (hτ : S.D.divisorsImage.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.divisorsImage.τ • a) ^ ((p.1.P : ℕ) ^ (logIdealRingHom p - 1)) = p.1.ι a) (IntermediateFieldFiniteDimensional_2 : ℝ≥0)
    (coeEvalRingHom : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ S.D.lo) (realInProof_109 : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ g.β * S.realInProof ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.SubmonoidEndOnePointCondition_2 S.submonoidEndRes_2 IntermediateFieldFiniteDimensional_2 (quantitativeInProof_2 p * S.D.hi).toNNReal S.D.gMemIdeal S.D.divisorsImageInr := by
  have hT := XEqTsubPosOfLtTheory.tEqLeSelfPowLe S
  have hβ := XEqTsubPosOfLtTheory.oneBound_186 S
  have hQ1Impl := XEqTsubPosOfLtTheory.oneBound_36 p
  have hLogLePow_11 := XEqTsubPosOfLtTheory.cardEqCardLe S
  have hAevalGtElim : 0 < quantitativeInProof_2 p := by linarith
  have hQne : quantitativeInProof_2 p ≠ 0 := hAevalGtElim.ne'
  have isOpenInProof_32 := S.hRealBound
  have hTT := S.T_eq
  have hIsOpenEqErase : quantitativeInProof_2 p * S.D.o ≤ S.resInProof_5 := InvMulEqDivZpowMulTheory.powLeSubmoduleZMod isOpenInProof_32 hTT g.hValuePos hAevalGtElim.le hLogLePow_11
  have hx0 := valueNonneg (w.resInProof p (S.xs S.D.c₀))
  have hxs : radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 ≤ S.realInProof ^ 6 := S.resLePow
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    InvMulEqDivZpowMulTheory.logLePow_7 hT (NumberField.house_nonneg _) (S.D.normLeHeight v)
  have hHiNonneg : 0 < S.D.hi := lt_of_lt_of_le g.hValuePos (S.D.mulBoundInProof_2.trans S.D.lo_le)
  have hLtOfLtOfLeIdentity_10 : 0 ≤ quantitativeInProof_2 p * S.D.hi := mul_nonneg hAevalGtElim.le hHiNonneg.le
  have hToNNRealEqCoeToNNReal_7 : (((quantitativeInProof_2 p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = quantitativeInProof_2 p * S.D.hi := Real.coe_toNNReal _ hLtOfLtOfLeIdentity_10
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.hValuePos.le) (zpow_nonneg (by linarith) _)
  refine ⟨InftyZeroPowTheory.transNeENNReal _ S.D.transNeENNReal, ?_, ?_, ?_, ?_, ?_⟩
  · have matrixInProof_52 : radius S.submonoidEndRes_2 = radius S.D.submonoidEndRes := InftyZeroPowTheory.addMonoidAlgebraEqSupport _ _
    obtain ⟨V₀, locInl, hpr, hx⟩ := S.toExtInProof_3 S.D.c₀
    have h1 := S.D.powLeRes (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ locInl hpr _ hx
    have h2 := InvMulEqDivZpowMulTheory.powLeSubmoduleZMod_2 isOpenInProof_32 hTT hx0 hxs
    rw [matrixInProof_52]
    show radius S.D.submonoidEndRes ^ 2 ≤ radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 + S.realInProof ^ (-200 : ℤ)
    linarith
  · have eD : S.submonoidEndRes_2.ringHomEqSupport = quantitativeInProof_2 p * S.D.submonoidEndRes.ringHomEqSupport := InftyZeroPowTheory.adjoinEqPow _ S.D.transNeENNReal
    have hInlIdentity_8 : S.E.repEqZero S.E.Y = S.D.repEqZero S.D.Y := congrArg (entropyFiltration (w.A.res p.1.P)) S.prodSingleGt
    rw [hInlIdentity_8, XEqTsubPosOfLtTheory.pullEqMul, eD, InftyZeroPowTheory.onePointIdentity_15, hToNNRealEqCoeToNNReal_7]
    set r : ℝ≥0 := (quantitativeInProof_2 p * S.D.hi).toNNReal / XEqTsubPosOfLtTheory.quantitativeInProof_4 p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, XEqTsubPosOfLtTheory.quantitativeIdentity, hToNNRealEqCoeToNNReal_7]
      field_simp
    have h := S.D.mulLeSubmonoidEnd r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.lamBound_5)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h hAevalGtElim.le
    linarith
  · intro v
    have hXv : S.E.submoduleZMod_4 v = S.D.submoduleZMod_4 v := by simp only [NeZeroAlgebraicNumbersCurData.submoduleZMod_4, S.X_eq, S.hEqInProof_2, S.prodSingleGt]
    have hF : S.E.repEqZero (fun o => (S.E.submoduleZMod_4 v o, S.E.divisorsImage.T₀ o)) = S.D.repEqZero (fun o => (S.D.submoduleZMod_4 v o, S.D.divisorsImage.T₀ o)) := by
      rw [hXv, S.hDivisorsImageIdentity]
    rw [hF, XEqTsubPosOfLtTheory.pullEqMul, XEqTsubPosOfLtTheory.onePointIdentity_26 S hτ hQ]
    set r : ℝ≥0 := IntermediateFieldFiniteDimensional_2 / XEqTsubPosOfLtTheory.quantitativeInProof_4 p with hr'
    have hr : (r : ℝ) = IntermediateFieldFiniteDimensional_2 / quantitativeInProof_2 p := by rw [hr', NNReal.coe_div, XEqTsubPosOfLtTheory.quantitativeIdentity]
    have h := S.D.mulLeSubmonoidEnd_2 v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg IntermediateFieldFiniteDimensional_2) hQ1Impl).trans coeEvalRingHom)
    have h' := mul_le_mul_of_nonneg_left h hAevalGtElim.le
    have e : quantitativeInProof_2 p * ((r : ℝ) * S.D.gMemIdeal) = IntermediateFieldFiniteDimensional_2 * S.D.gMemIdeal := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.toExtInProof_3 v
    rw [XEqTsubPosOfLtTheory.pullEqMul, XEqTsubPosOfLtTheory.onePointIdentity_26 S hτ hQ]
    have hδ : (S.δ : ℝ) = S.realInProof ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * IntermediateFieldFiniteDimensional_2 / XEqTsubPosOfLtTheory.quantitativeInProof_4 p with hr'
    have hr : (r : ℝ) = S.realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 / quantitativeInProof_2 p := by
      rw [hr', NNReal.coe_div, XEqTsubPosOfLtTheory.quantitativeIdentity, NNReal.coe_mul, hδ]
    have hOrderBound : S.realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 ≤ g.β := by
      have e : S.realInProof ^ (-40 : ℤ) * S.realInProof ^ 2 = S.realInProof ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have coreCondition_54 : S.realInProof ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 ≤ S.realInProof ^ (-40 : ℤ) * (g.β * S.realInProof ^ 2) :=
            mul_le_mul_of_nonneg_left realInProof_109 (zpow_nonneg (by linarith) _)
        _ = g.β * (S.realInProof ^ (-40 : ℤ) * S.realInProof ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left coreCondition_54 g.hValuePos.le
        _ = g.β := mul_one _
    have hDivisorsImageEqBy_3 : (r : ℝ) ≤ S.D.divisorsImage.matrixInProof_19 := by
      rw [hr, S.hDivisorsImageIdentity_2]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg IntermediateFieldFiniteDimensional_2)) hQ1Impl).trans hOrderBound
    have h := S.D.polynomialIdentityLeSubmonoidEnd (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r hDivisorsImageEqBy_3
    rw [S.resIdentity_12 v] at h
    have hErrBound := InvMulEqDivZpowMulTheory.submoduleZModBound isOpenInProof_32 hTT g.hValuePos (NNReal.coe_nonneg IntermediateFieldFiniteDimensional_2) realInProof_109 hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h hAevalGtElim.le
    have key : quantitativeInProof_2 p * ((r : ℝ) * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 -
        r * (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 -
        S.realInProof ^ (-40 : ℤ) * IntermediateFieldFiniteDimensional_2 * ((radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * IntermediateFieldFiniteDimensional_2 : ℝ≥0) : ℝ) * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 - g.β * S.realInProof ^ (-140 : ℤ) ≤
      quantitativeInProof_2 p * submonoidEnd.isIntegralToSubring (S.D.mvPolynomialEqAeval v) (r • w.resInProof p (S.xs v)) S.D.submonoidEndRes
    rw [NNReal.coe_mul, hδ]
    linarith
  · have equivRefl : conePairing S.submonoidEndRes_2 (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (w.resInProof p (S.B.existsCharZeroIsAlgClosed w.W))) =
        conePairing S.D.submonoidEndRes (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (w.resInProof p (S.B.existsCharZeroIsAlgClosed w.W))) := InftyZeroPowTheory.elimIdentity_15 _ _ _
    rw [equivRefl, hToNNRealEqCoeToNNReal_7]
    have h := S.D.powLeMatrix_4 S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h hLtOfLtOfLeIdentity_10
    have logInProof_149 : 0 < g.β * sc.T ^ 2 := mul_pos g.hValuePos (pow_pos (by linarith) 2)
    have coneInProof_47 : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.lamBound_5 logInProof_149.le
    have key : quantitativeInProof_2 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ quantitativeInProof_2 p * S.D.o := by
      calc quantitativeInProof_2 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = quantitativeInProof_2 p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ quantitativeInProof_2 p * S.D.o * 1 := mul_le_mul_of_nonneg_left coneInProof_47 (mul_nonneg hAevalGtElim.le ho)
        _ = quantitativeInProof_2 p * S.D.o := mul_one _
    linarith

theorem matrixBound_75 (hτ : S.D.divisorsImage.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.divisorsImage.τ • a) ^ ((p.1.P : ℕ) ^ (logIdealRingHom p - 1)) = p.1.ι a)
    (hη : S.realInProof⁻¹ ≤ g.η) (hOneBound_22 : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * quantitativeInProof_2 p)
    (hOneLeExp : 1 ≤ Real.exp (-g.η) * S.D.lo * quantitativeInProof_2 p) (expInProof_156 : Real.exp (-g.η) * S.D.lo * quantitativeInProof_2 p ≤ g.β * S.realInProof ^ 3) :
    conePairing S.submonoidEndRes_2 S.E.submonoidEndRes ≤ conePairing (w.resInProof p S.u') (S.Φ S.D.c₀) + S.realInProof ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := XEqTsubPosOfLtTheory.tEqLeSelfPowLe S
  have hβ := XEqTsubPosOfLtTheory.oneBound_186 S
  have hQ1Impl := XEqTsubPosOfLtTheory.oneBound_36 p
  have hAevalGtElim : 0 < quantitativeInProof_2 p := by linarith
  have hQne : quantitativeInProof_2 p ≠ 0 := hAevalGtElim.ne'
  have isOpenInProof_32 := S.hRealBound
  have hTT := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.mulBoundInProof_2
  have hValueNonneg_21 := g.hValuePos_2
  obtain ⟨hExp_10, hToNNRealEqNNReal⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← hToNNRealEqNNReal] at hθ hOneLeExp expInProof_156
  have hExpPosIdentity_4 : 0 < hExp_10 := hToNNRealEqNNReal ▸ Real.exp_pos _
  have hNNRealDistinct : hExp_10 ≠ 0 := hExpPosIdentity_4.ne'
  have hByIdentity_179 : hExp_10 < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← hToNNRealEqNNReal] at this
  have hByIdentity_178 : 1 / 3 ≤ hExp_10 := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ hExp_10 := hToNNRealEqNNReal ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have hMulEqMulNonneg_37 : 0 ≤ S.D.lo * quantitativeInProof_2 p := mul_nonneg (g.hValuePos.le.trans hlo) hAevalGtElim.le
  have hLogEqLeTrans_3 : S.D.lo * quantitativeInProof_2 p ≤ 3 * g.β * S.realInProof ^ 3 := by
    have := mul_le_mul_of_nonneg_right hByIdentity_178 hMulEqMulNonneg_37
    linarith
  have hPowBound_80 : quantitativeInProof_2 p ≤ 3 * S.realInProof ^ 3 := by
    have : g.β * quantitativeInProof_2 p ≤ g.β * (3 * S.realInProof ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo hAevalGtElim.le
      linarith
    exact le_of_mul_le_mul_left this g.hValuePos
  obtain ⟨θ, hPolynomialEqZero_3⟩ : ∃ t : ℝ≥0, (t : ℝ) = hExp_10 := ⟨⟨hExp_10, hExpPosIdentity_4.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.hValuePos.le⟩, rfl⟩
  obtain ⟨matrixGt_3, hNormEqLtOfLeOfLt⟩ : ∃ t : ℝ≥0, (t : ℝ) = hExp_10 * S.D.lo * quantitativeInProof_2 p :=
    ⟨⟨hExp_10 * S.D.lo * quantitativeInProof_2 p, by have := mul_nonneg hExpPosIdentity_4.le hMulEqMulNonneg_37; linarith⟩, rfl⟩
  rw [← hNormEqLtOfLeOfLt] at hθ hOneLeExp expInProof_156
  have hValuePos_26 : 0 < θ := NNReal.coe_pos.mp (hPolynomialEqZero_3 ▸ hExpPosIdentity_4)
  have hNNRealIdentity_6 : θ < 1 := NNReal.coe_lt_coe.mp (by rw [hPolynomialEqZero_3, NNReal.coe_one]; exact hByIdentity_179)
  obtain ⟨ε, hDerivativeIdentity_5⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have hInfinitePlace : (ε : ℝ) = (1 - hExp_10) * g.β := by
    rw [hDerivativeIdentity_5, NNReal.coe_mul, NNReal.coe_sub hNNRealIdentity_6.le, NNReal.coe_one, hPolynomialEqZero_3, hbc]
  have hSubringEqMulLeMulOfNonnegRight : g.β / (2 * S.realInProof) ≤ (ε : ℝ) := by
    rw [hInfinitePlace, hToNNRealEqNNReal]
    exact mulLeExp_2 (by linarith) hη hOneBound_22 g.hValuePos.le
  have hLtOfLtOfLeIdentity_18 : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.hValuePos (by linarith)) hSubringEqMulLeMulOfNonnegRight
  have hε0 : 0 < ε := NNReal.coe_pos.mp hLtOfLtOfLeIdentity_18
  have he2Impl : ε / (1 - θ) = b := by
    rw [hDerivativeIdentity_5]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt hNNRealIdentity_6).ne'
  obtain ⟨V₀, locInl, hpr, hx⟩ := S.toExtInProof_3 S.D.c₀
  have hh := InvMulEqDivZpowMulTheory.logLePow_7 hT (NumberField.house_nonneg _) (S.D.normLeHeight S.D.c₀)
  have hAddZeroIdentity := XEqTsubPosOfLtTheory.onePointIdentity_7 S
  have hCoeffEqBy_3 := InftyZeroPowTheory.onePointIdentity_2 (P := p.1.P) (logIdealRingHom p - 1)
  have hbx : w.resInProof p (S.TrdegSubmoduleCondition.top w.W) = S.D.repEqZero S.D.divisorsImage.X := (resEqTop w.toSubmoduleMaskElimMaskData p S.TrdegSubmoduleCondition).trans S.hBX.top
  have hDerivIdentity : S.E.repEqZero S.E.divisorsImage.X = S.D.repEqZero S.D.divisorsImage.X := congrArg (entropyFiltration (w.A.res p.1.P)) S.X_eq
  have hx0 := valueNonneg (w.resInProof p (S.xs S.D.c₀))
  have hxs : radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 ≤ S.realInProof ^ 6 := S.resLePow
  have hRealIdentity_6 : (0 : ℝ) ≤ S.realInProof := by linarith
  have hxTImpl : radius (w.resInProof p (S.xs S.D.c₀)) ≤ S.realInProof ^ 3 :=
    XEqTsubPosOfLtTheory.xLeSqrt hx0 (pow_nonneg hRealIdentity_6 3) (hxs.trans_eq (by ring))
  have hF0 := valueNonneg (S.D.repEqZero S.D.divisorsImage.X)
  have onePointZMod_41 : radius (S.D.repEqZero S.D.divisorsImage.X) ≤ S.realInProof :=
    XEqTsubPosOfLtTheory.xLeSqrt hF0 hRealIdentity_6 (S.divisorsImageBound.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.hValuePos.le) (zpow_nonneg (by linarith) _)
  have hderivPowAt : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨rationalPointAlgebraicNumbersMem, subringIdentity_58⟩ : ∃ o : ℝ, o = S.D.lo * quantitativeInProof_2 p * S.bindInProof + quantitativeInProof_2 p * S.D.o +
      g.β * (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (matrixGt_3 : ℝ) * (S.D.rangeIoiDivisorsImage + S.bindInProof) := ⟨_, rfl⟩
  have hInrIdentity_9 : 0 ≤ g.β * (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.hValuePos.le (by linarith)) hderivPowAt
  have hBindEqMulNonneg : 0 ≤ S.D.lo * quantitativeInProof_2 p * S.bindInProof := mul_nonneg hMulEqMulNonneg_37 S.hBindNonneg
  have hMulEqMulNonneg_13 := mul_nonneg hAevalGtElim.le ho
  have h1 : m / θ - rationalPointAlgebraicNumbersMem ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (θ⁻¹ • (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X)) S.submonoidEndRes_2 := by
    rw [_root_.smul_smul, XEqTsubPosOfLtTheory.pullEqMul, hCoeffEqBy_3]
    have hr : ((θ⁻¹ * matrixGt_3 / XEqTsubPosOfLtTheory.quantitativeInProof_4 p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, XEqTsubPosOfLtTheory.quantitativeIdentity, hPolynomialEqZero_3, hNormEqLtOfLeOfLt, div_eq_iff hQne,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hNNRealDistinct, one_mul]
    have hc := S.D.isConstructibleMemAsIdeal _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hAevalGtElim.le
    have em : m / (θ : ℝ) = S.D.lo * quantitativeInProof_2 p * (S.D.rangeIoiDivisorsImage + S.bindInProof) := by
      rw [hm, hNormEqLtOfLeOfLt, hPolynomialEqZero_3, div_eq_iff hNNRealDistinct]
      ring
    rw [em, subringIdentity_58]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 - rationalPointAlgebraicNumbersMem ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) ((ε / (1 - θ)) • w.resInProof p (S.xs S.D.c₀)) S.submonoidEndRes_2 := by
    rw [he2Impl, XEqTsubPosOfLtTheory.pullEqMul, hCoeffEqBy_3, ← hAddZeroIdentity, hbc]
    have hr : ((b / XEqTsubPosOfLtTheory.quantitativeInProof_4 p : ℝ≥0) : ℝ) = g.β / quantitativeInProof_2 p := by
      rw [NNReal.coe_div, XEqTsubPosOfLtTheory.quantitativeIdentity, hbc]
    have hDivisorsImageEqBy_3 : ((b / XEqTsubPosOfLtTheory.quantitativeInProof_4 p : ℝ≥0) : ℝ) ≤ S.D.divisorsImage.matrixInProof_19 := by
      rw [hr, S.hDivisorsImageIdentity_2]
      exact div_le_self g.hValuePos.le hQ1Impl
    have hc := S.D.polynomialIdentityLeSubmonoidEnd (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ locInl hpr (S.xs S.D.c₀) hx _ hDivisorsImageEqBy_3
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc hAevalGtElim.le
    have key : quantitativeInProof_2 p * (g.β / quantitativeInProof_2 p * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 - g.β / quantitativeInProof_2 p * (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 - g.β * (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [subringIdentity_58]
    linarith
  have h3 : conePairing (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) (w.resInProof p (S.xs S.D.c₀)) ≤ m := by
    rw [matrixIdentity_4, matrixIdentity, hm]
    exact mul_le_mul_of_nonneg_left S.matrixLePow_3 (NNReal.coe_nonneg matrixGt_3)
  have h4 : dist (S.submonoidEndRes_2.ringHomBound ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P))) (w.resInProof p (S.xs S.D.c₀)) ≤ S.D.curInProof := by
    have e : S.submonoidEndRes_2.ringHomBound ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) = S.D.submonoidEndRes.ringHomBound ((haveIPrime_2 p.1.P).up (logIdealRingHom p - 1) ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P))) := InftyZeroPowTheory.ringHomBound _ _ _
    rw [e, hCoeffEqBy_3, ← hAddZeroIdentity]
    exact S.D.distBound_32 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ locInl hpr _ hx
  have G : (ε : ℝ) * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 - rationalPointAlgebraicNumbersMem - radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) * S.D.curInProof ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X ⊞₂ ε • w.resInProof p (S.xs S.D.c₀)) S.submonoidEndRes_2 - submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) S.submonoidEndRes_2 :=
    mvPolynomialInProof_4 (p.1.P : ℕ) ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) θ ε hValuePos_26 hNNRealIdentity_6 hε0 h1 h2 h3 h4
  have ihInProof_2 : L2Filtration.IsOpposite (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) (matrixGt_3 • w.resInProof p (S.TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) := by
    rw [← hbx]
    exact XEqTsubPosOfLtTheory.valueEqZero_12 S.resTop_3 matrixGt_3
  have hk : L2Filtration.PairingsCancelOnSteps (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) (matrixGt_3 • w.resInProof p (S.TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) (w.resInProof p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact XEqTsubPosOfLtTheory.smulStep S.topInProof_12 matrixGt_3
  have hSphereMembership : (ε : ℝ) * radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 - (rationalPointAlgebraicNumbersMem + radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) * S.D.curInProof) ≤
      submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X ⊞₂ ε • w.resInProof p (S.xs S.D.c₀)) S.submonoidEndRes_2 - submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) S.submonoidEndRes_2 := by
    linarith [G]
  have matrixInProof_52 : radius S.submonoidEndRes_2 = radius S.D.submonoidEndRes := InftyZeroPowTheory.addMonoidAlgebraEqSupport _ _
  have hζ : radius S.submonoidEndRes_2 ^ 2 ≤ radius (w.resInProof p (S.xs S.D.c₀)) ^ 2 + (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [matrixInProof_52]
    exact S.D.powLeRes (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ locInl hpr _ hx
  have htT : (matrixGt_3 : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine expInProof_156.trans (mul_le_mul_of_nonneg_left ?_ g.hValuePos.le)
    rw [hTT, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hNotMemEraseIdentity : -S.E.o ≤ submonoidEnd.isIntegralToSubring ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) S.E.submonoidEndRes - S.E.submonoidEndRes.ringHomEqSupport := by
    have := S.E.submonoidEndBound matrixGt_3 (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact hOneLeExp) hθ htT
    rwa [hDerivIdentity] at this
  have hSLeUniv := S.E.distLeHyyHy S.existsValuationSubringAlgebraic S.u' S.toExtInProof_5
  have hβ' : -((matrixGt_3 : ℝ) * S.bindInProof) ≤ conePairing (w.resInProof p S.u') (matrixGt_3 • w.resInProof p (S.TrdegSubmoduleCondition.existsCharZeroIsAlgClosed w.W)) := by
    rw [matrixIdentity_2]
    have := mul_le_mul_of_nonneg_left S.hBindLeMatrix (NNReal.coe_nonneg matrixGt_3)
    linarith
  have submoduleSubgroup_2 : (ε : ℝ) * conePairing S.submonoidEndRes_2 S.E.submonoidEndRes ≤ (ε : ℝ) * conePairing (w.resInProof p S.u') (w.resInProof p (S.xs S.D.c₀)) + (matrixGt_3 : ℝ) * S.bindInProof - -S.E.o +
      (S.E.curInProof + √(2 * S.E.hyyHy (6 * S.E.curInProof * √sc.T) / S.E.cur.k) / S.E.divisorsImage.matrixInProof_19) *
        (radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) + (ε : ℝ) * radius (w.resInProof p (S.xs S.D.c₀))) +
      radius S.E.submonoidEndRes * √((ε : ℝ) ^ 2 *
        ((radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (rationalPointAlgebraicNumbersMem + radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) * S.D.curInProof)) :=
    swap (p.1.P : ℕ) ((0 : AlgebraicClosureZMod p.1.P) : OnePoint (AlgebraicClosureZMod p.1.P)) OnePoint.infty ε ihInProof_2 hk hSphereMembership hζ S.E.transNeENNReal hNotMemEraseIdentity hSLeUniv hβ'
  have hz0Impl := valueNonneg (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X)
  have hz : radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) ≤ g.β * S.realInProof ^ 4 := by
    rw [valuationIdentity_3]
    calc (matrixGt_3 : ℝ) * radius (S.D.repEqZero S.D.divisorsImage.X) ≤ (g.β * S.realInProof ^ 3) * S.realInProof :=
          mul_le_mul expInProof_156 onePointZMod_41 hF0 (mul_nonneg g.hValuePos.le (pow_nonneg hRealIdentity_6 3))
      _ = g.β * S.realInProof ^ 4 := by ring
  have hValueNeZero_18 := valueNonneg S.E.submonoidEndRes
  have hMatrixIdentity_66 : radius S.E.submonoidEndRes ≤ 2 * S.realInProof ^ 3 := by
    have h1 := S.E.powLeRes_2 S.u' S.toExtInProof_5
    have h2 := InvMulEqDivZpowMulTheory.powLeSubmoduleZMod_2 isOpenInProof_32 hTT (valueNonneg (w.resInProof p S.u')) S.resLePow_2
    have h3 : S.realInProof ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.realInProof ^ 6 := one_le_pow₀ (by linarith)
    refine XEqTsubPosOfLtTheory.xLeSqrt hValueNeZero_18 (by have := pow_nonneg hRealIdentity_6 3; linarith) ?_
    have e : (2 * S.realInProof ^ 3) ^ 2 = 4 * S.realInProof ^ 6 := by ring
    rw [e]
    linarith [S.resLePow_2]
  have hk0Impl : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.curInProof + √(2 * S.E.hyyHy (6 * S.E.curInProof * √sc.T) / S.E.cur.k) / S.E.divisorsImage.matrixInProof_19 ≤
      9 * sc.T ^ (-3 : ℤ) :=
    ReduceAddZpowOfNatTheory.matrixLePow_16 hT hβ S.E.divisorsImage.hMatrixBound_3 hk0Impl
  have hValueNonneg_129 : 0 ≤ S.E.curInProof + √(2 * S.E.hyyHy (6 * S.E.curInProof * √sc.T) / S.E.cur.k) / S.E.divisorsImage.matrixInProof_19 :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.hValuePos.le.trans S.E.divisorsImage.hMatrixBound_3))
  have hE := ReduceAddZpowOfNatTheory.bindLeSubmoduleZMod (submoduleZMod_30 := S.realInProof) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (matrixGt_3 : ℝ))
    (nz := radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X)) (resInProof_6 := radius (w.resInProof p (S.xs S.D.c₀))) (hNormIdentity_5 := radius S.E.submonoidEndRes)
    (o₂ := S.E.curInProof + √(2 * S.E.hyyHy (6 * S.E.curInProof * √sc.T) / S.E.cur.k) / S.E.divisorsImage.matrixInProof_19) (bindInProof := S.bindInProof)
    (quantitativeRes_2 := S.D.lo * quantitativeInProof_2 p) (Q := quantitativeInProof_2 p) (quantitativeRes := S.E.o) (o₁ := (radius (w.resInProof p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := rationalPointAlgebraicNumbersMem + radius (matrixGt_3 • S.D.repEqZero S.D.divisorsImage.X) * S.D.curInProof) isOpenInProof_32 hTT hβ hSubringEqMulLeMulOfNonnegRight (NNReal.coe_nonneg matrixGt_3) expInProof_156 hz0Impl hz hx0 hxTImpl hValueNeZero_18 hMatrixIdentity_66
    hValueNonneg_129 ho₂ S.hBindNonneg S.hBindLePow hAevalGtElim.le hPowBound_80 hMulEqMulNonneg_37 hLogEqLeTrans_3 rfl (mul_nonneg (by linarith) hderivPowAt) le_rfl
    (add_nonneg (by rw [subringIdentity_58]; linarith) (mul_nonneg hz0Impl (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst subringIdentity_58; rfl))
  have hfin : (ε : ℝ) * conePairing S.submonoidEndRes_2 S.E.submonoidEndRes ≤ (ε : ℝ) * (conePairing (w.resInProof p S.u') (w.resInProof p (S.xs S.D.c₀)) + S.realInProof ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [submoduleSubgroup_2, hE]
  exact le_of_mul_le_mul_left hfin hLtOfLtOfLeIdentity_18

end NeZeroAlgebraicNumbersResData

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
