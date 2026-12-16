module
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ResXEq
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.PowBound
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.ELeMatrix
public import P.GaloisReductionEstimates.FrobeniusFiberBounds.SubmoduleZModEqRes

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.XEqZpowLeOneOfNonposTheory

theorem powIdentity_406 (t : ℝ) (k : ℤ) : (t ^ 30) ^ k = t ^ (30 * k) := by
  rw [← zpow_natCast, ← zpow_mul]
  norm_num

theorem castMatrix_2 {t : ℝ} (ht : 0 < t) (a b : ℤ) : t ^ a * t ^ b = t ^ (a + b) :=
  (zpow_add₀ ht.ne' a b).symm

theorem powBoundInProof_46 {t : ℝ} (ht : 1 ≤ t) {a b : ℤ} (h : a ≤ b) : t ^ a ≤ t ^ b :=
  zpow_le_zpow_right₀ ht h

theorem sMemEval {t : ℝ} (ht : 100 ≤ t) : 20 * t ^ (-600 : ℤ) + t ^ (-142 : ℤ) ≤ t ^ (-140 : ℤ) := by
  have ht0Impl : 0 < t := by linarith
  have h1 : t ^ (-600 : ℤ) ≤ t ^ (-142 : ℤ) := powBoundInProof_46 (by linarith) (by norm_num)
  have h2 : t ^ (2 : ℤ) * t ^ (-142 : ℤ) = t ^ (-140 : ℤ) := by rw [castMatrix_2 ht0Impl]; norm_num
  have h3 : (21 : ℝ) ≤ t ^ (2 : ℤ) := by
    have : t ^ (2 : ℤ) = t ^ 2 := by exact_mod_cast zpow_natCast t 2
    rw [this]; nlinarith
  have h4 : 0 ≤ t ^ (-142 : ℤ) := by positivity
  nlinarith

theorem powBoundInProof_901 {t x : ℝ} (ht : 100 ≤ t) (hx : 0 ≤ x) (hx2 : x ^ 2 ≤ t ^ 6) :
    (x + 1) * (t ^ 30) ^ (-8 : ℤ) ≤ t ^ (-200 : ℤ) := by
  have ht0Impl : 0 < t := by linarith
  rw [powIdentity_406]
  have e3Impl : t ^ (3 : ℤ) = t ^ 3 := by exact_mod_cast zpow_natCast t 3
  have hx3 : x ≤ t ^ 3 := by
    have hp : 0 < x + t ^ 3 := by positivity
    nlinarith
  have h1 : 1 ≤ t ^ 3 := one_le_pow₀ (by linarith)
  have h3 : x + 1 ≤ 2 * t ^ (3 : ℤ) := by rw [e3Impl]; linarith
  have h4 : (2 : ℝ) ≤ t ^ (37 : ℤ) := by
    have : t ^ (37 : ℤ) = t ^ 37 := by exact_mod_cast zpow_natCast t 37
    rw [this]; nlinarith [le_self_pow₀ (show (1 : ℝ) ≤ t by linarith) (show (37 : ℕ) ≠ 0 by norm_num)]
  have ha : 0 ≤ t ^ ((30 : ℤ) * (-8 : ℤ)) := by positivity
  calc (x + 1) * t ^ ((30 : ℤ) * (-8 : ℤ)) ≤ (2 * t ^ (3 : ℤ)) * t ^ ((30 : ℤ) * (-8 : ℤ)) :=
        mul_le_mul_of_nonneg_right h3 ha
    _ = 2 * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) := by ring
    _ ≤ t ^ (37 : ℤ) * (t ^ (3 : ℤ) * t ^ ((30 : ℤ) * (-8 : ℤ))) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = t ^ (-200 : ℤ) := by rw [castMatrix_2 ht0Impl, castMatrix_2 ht0Impl]; norm_num

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.XEqZpowLeOneOfNonposTheory

namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NeZeroAlgebraicNumbersResData

variable {w : PairMemDomUpperData L} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
  {AlgebraicNumbersImpl : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] {C : Type} [Fintype C] [DecidableEq C] {p : valuationSubringInProof L}
  (S : NeZeroAlgebraicNumbersResData w sc g c σ₀ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl C p)

set_option maxHeartbeats 800000 in
theorem jumpImpl (ζ : submonoidEnd (haveIPrime_2 p.1.P) (w.A.res p.1.P).M) (IntermediateFieldFiniteDimensional_2 HI : ℝ≥0) (gMemIdeal divisorsImageInr : ℝ)
    (hJImpl : S.SubmonoidEndOnePointCondition_2 ζ IntermediateFieldFiniteDimensional_2 HI gMemIdeal divisorsImageInr) (hLe_126 : g.β ≤ IntermediateFieldFiniteDimensional_2) (realInProof_109 : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ g.β * S.realInProof ^ 2)
    (realInProof_143 : (IntermediateFieldFiniteDimensional_2 : ℝ) = S.E.divisorsImage.matrixInProof_19) (realInProof_165 : (IntermediateFieldFiniteDimensional_2 : ℝ) ≤ S.E.lo) (hOneLeHI : 1 ≤ HI) (hHIBound : S.E.hi ≤ HI)
    (realInProof_129 : (HI : ℝ) ≤ g.β * sc.T ^ 2) (realInProof_147 : (HI : ℝ) ≤ g.β * S.realInProof ^ 3) (realInProof_125 : (HI : ℝ) ≤ Fintype.card C * IntermediateFieldFiniteDimensional_2 / 2) :
    conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing ζ S.E.submonoidEndRes + S.realInProof ^ (-31 : ℤ) := by
  classical
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  haveI : Nonempty C := ⟨S.D.c₀⟩
  obtain ⟨hJ0Impl, hJn, hJ1, hJ2, idealCondition, extInProof_18⟩ := hJImpl
  have hTBound_2 : (100 : ℝ) ≤ S.realInProof := S.hRealBound
  have hT0Impl : 0 < S.realInProof := by linarith
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hCardEqCardImageLe_2 : (1 : ℝ) ≤ sc.T := by rw [S.T_eq]; exact one_le_pow₀ (by linarith)
  have hAddBound_15 : 1 ≤ g.β := by
    obtain ⟨-, ⟨⟨-, -, h3, -⟩, -⟩⟩ := S.E.logBound
    exact (one_le_pow₀ hCardEqCardImageLe_2).trans h3
  have hValueNonneg_90 : (0 : ℝ) ≤ IntermediateFieldFiniteDimensional_2 := IntermediateFieldFiniteDimensional_2.2
  have hLtOfLtOfLeIdentity_10 : (0 : ℝ) ≤ HI := HI.2
  have hNNRealIdentity_9 : 0 < IntermediateFieldFiniteDimensional_2 := by
    have : (0 : ℝ) < IntermediateFieldFiniteDimensional_2 := lt_of_lt_of_le filterInProof_54 hLe_126
    exact_mod_cast this
  have hNNRealIdentity_10 : 0 < HI := lt_of_lt_of_le one_pos hOneLeHI
  have algebraMapInProof_163 : ((S.δ : ℝ≥0) : ℝ) = S.realInProof ^ (-40 : ℤ) := Real.coe_toNNReal _ (by positivity)
  have hδ : 0 < S.δ := Real.toNNReal_pos.2 (by positivity)
  have hδ1 : S.δ ≤ 1 := by
    have : S.realInProof ^ (-40 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    exact Real.toNNReal_le_one.2 this
  have hUnfoldIdentity_15 : 0 ≤ S.resInProof_5 := by unfold resInProof_5; positivity
  have ho₁ : (0 : ℝ) ≤ S.realInProof ^ (-200 : ℤ) := by positivity
  have hPowIdentity_19 : S.E.o = 20 * g.β * S.realInProof ^ (-600 : ℤ) := by
    unfold NeZeroAlgebraicNumbersCurData.o; rw [S.T_eq, XEqZpowLeOneOfNonposTheory.powIdentity_406]; norm_num
  have polynomialPadicAlgCl_2 := XEqZpowLeOneOfNonposTheory.sMemEval hTBound_2
  have hPowEqPowBound_19 : S.realInProof ^ (-143 : ℤ) ≤ S.realInProof ^ (-142 : ℤ) := XEqZpowLeOneOfNonposTheory.powBoundInProof_46 (by linarith) (by norm_num)
  have hPowEqPowBound_29 : S.realInProof ^ (-198 : ℤ) ≤ S.realInProof ^ (-142 : ℤ) := XEqZpowLeOneOfNonposTheory.powBoundInProof_46 (by linarith) (by norm_num)
  have e2 : S.realInProof ^ 2 * S.realInProof ^ (-145 : ℤ) = S.realInProof ^ (-143 : ℤ) := by
    rw [← zpow_natCast, XEqZpowLeOneOfNonposTheory.castMatrix_2 hT0Impl]; norm_num
  have e3Impl : S.realInProof ^ 3 * S.realInProof ^ (-145 : ℤ) = S.realInProof ^ (-142 : ℤ) := by
    rw [← zpow_natCast, XEqZpowLeOneOfNonposTheory.castMatrix_2 hT0Impl]; norm_num
  have e2' : S.realInProof ^ 2 * S.realInProof ^ (-200 : ℤ) = S.realInProof ^ (-198 : ℤ) := by
    rw [← zpow_natCast, XEqZpowLeOneOfNonposTheory.castMatrix_2 hT0Impl]; norm_num
  have hResEqReal : S.resInProof_5 = g.β * S.realInProof ^ (-140 : ℤ) := rfl
  have hinj : Function.Injective S.E.mvPolynomialEqAeval := fun a b h => S.E.inj (OnePoint.coe_injective h)
  obtain ⟨g0Impl, hleft⟩ : ∃ g0Impl : OnePoint (AlgebraicClosureZMod p.1.P) → C, ∀ v, g0Impl (S.E.mvPolynomialEqAeval v) = v :=
    ⟨Function.invFun S.E.mvPolynomialEqAeval, Function.leftInverse_invFun hinj⟩
  set V : Finset (OnePoint (AlgebraicClosureZMod p.1.P)) := Finset.univ.image S.E.mvPolynomialEqAeval with hVdef
  have hOnePointEqBy_3 : (OnePoint.infty : OnePoint (AlgebraicClosureZMod p.1.P)) ∉ V := by
    simp [hVdef, NeZeroAlgebraicNumbersCurData.mvPolynomialEqAeval]
  have hcard : V.card = Fintype.card C := by
    rw [hVdef, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hq : 1 ≤ V.card := by rw [hcard]; exact Fintype.card_pos
  have hCardEqHcard : (HI : ℝ) ≤ V.card * IntermediateFieldFiniteDimensional_2 / 2 := by rw [hcard]; exact realInProof_125
  have hoff : ∀ v v', S.E.divisorsImage.τ • S.D.ul v ≠ (S.E.cur.cN v' : 𝓞 L) := by
    intro v v'; have := S.E.off v v'; rwa [S.hEqInProof_2] at this
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := by
    intro v
    have hH := S.E.normLeHeight v
    rw [S.hEqInProof_2] at hH
    have hH0 : 0 ≤ NumberField.house (S.D.ul v : L) := NumberField.house_nonneg _
    have hByIdentity_286 : (100 : ℝ) ≤ sc.T := by
      rw [S.T_eq]; exact hTBound_2.trans (le_self_pow₀ (by linarith) (by norm_num))
    have hLogIdentity_14 : 1 ≤ sc.T ^ 62 := one_le_pow₀ hCardEqCardImageLe_2
    have h1 : 1 + NumberField.house (S.D.ul v : L) ≤ sc.T ^ 63 := by
      have : sc.T ^ 63 = sc.T * sc.T ^ 62 := by ring
      rw [this]; nlinarith
    have h2 : Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ 63 * Real.log sc.T := by
      have e : Real.log (sc.T ^ 63) = 63 * Real.log sc.T := by rw [Real.log_pow]; norm_num
      rw [← e]; exact Real.log_le_log (by linarith) h1
    have h3 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos (show 0 < sc.T by linarith); linarith
    nlinarith
  have hRealEqBy_2 : 20 * (g.β * S.realInProof ^ (-600 : ℤ)) + g.β * S.realInProof ^ (-142 : ℤ) ≤ g.β * S.realInProof ^ (-140 : ℤ) := by
    have := mul_le_mul_of_nonneg_left polynomialPadicAlgCl_2 filterInProof_54.le
    linarith
  have hPowEqMulLeMulOfNonnegLeft_9 : g.β * S.realInProof ^ (-143 : ℤ) ≤ g.β * S.realInProof ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left hPowEqPowBound_19 filterInProof_54.le
  have hPowEqMulLeMulOfNonnegLeft_10 : g.β * S.realInProof ^ (-198 : ℤ) ≤ g.β * S.realInProof ^ (-142 : ℤ) := mul_le_mul_of_nonneg_left hPowEqPowBound_29 filterInProof_54.le
  have hPowEqPowLePowRight_10 : 0 ≤ g.β * S.realInProof ^ (-600 : ℤ) := by positivity
  have hRealIdentity_9 : 0 ≤ g.β * S.realInProof ^ (-142 : ℤ) := by positivity
  have hx0 : 0 ≤ radius (w.resInProof p (S.us S.D.c₀)) := dist_nonneg
  have hs := XEqZpowLeOneOfNonposTheory.powBoundInProof_901 hTBound_2 hx0 S.resLePow_3
  have isNilpotentCoeff_2 : radius S.E.submonoidEndRes ^ 2 ≤ S.instIsUltrametricDistMatrix + S.realInProof ^ (-200 : ℤ) := by
    obtain ⟨V₀, locInl, hpr, htrImpl⟩ := S.toExtInProof_6 S.D.c₀
    have h := S.E.powLeRes (S.D.ul S.D.c₀) (hoff S.D.c₀) (hh S.D.c₀) V₀ locInl hpr _ htrImpl
    rw [S.T_eq] at h
    unfold NeZeroAlgebraicNumbersResData.instIsUltrametricDistMatrix NeZeroAlgebraicNumbersResData.u
    linarith
  have hMBound_7 : 0 ≤ S.E.divisorsImageInr := by
    unfold NeZeroAlgebraicNumbersCurData.divisorsImageInr rangeIoi_2
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      setIntegral_nonneg measurableSet_Ioi fun _ hμ => div_nonneg (NNReal.coe_nonneg _) (le_of_lt hμ)
  have hFs : ∀ z ∈ V, S.E.repEqZero S.E.Y ⊞₂ (fun z => S.E.repEqZero fun o => (S.E.submoduleZMod_4 (g0Impl z) o, S.E.divisorsImage.T₀ o)) z =
      w.resInProof p (S.B.top w.W) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact XEqAddLeftInjTheory.submoduleZModEqRes S v
  have hΦ : ∀ z ∈ V, radius ((fun z => S.Φ (g0Impl z)) z) ^ 2 = S.resInProof_6 := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, NeZeroAlgebraicNumbersResData.Φ, NeZeroAlgebraicNumbersResData.resInProof_6, S.resIdentity_12 v]
  have hu : ∀ z ∈ V, radius ((fun z => S.u (g0Impl z)) z) ^ 2 = S.instIsUltrametricDistMatrix := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, NeZeroAlgebraicNumbersResData.u, NeZeroAlgebraicNumbersResData.instIsUltrametricDistMatrix, S.resIdentity_15 v]
  have he : ∀ z ∈ V, conePairing (S.Φ S.D.c₀) (S.u S.D.c₀) ≤ conePairing ((fun z => S.Φ (g0Impl z)) z) ((fun z => S.u (g0Impl z)) z) := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft, NeZeroAlgebraicNumbersResData.Φ, NeZeroAlgebraicNumbersResData.u]
    exact le_of_eq (S.lowIdentity v).symm
  have hMYLeSubmonoidEnd : -S.resInProof_5 ≤ submonoidEnd.isIntegralToSubring OnePoint.infty (HI • S.E.repEqZero S.E.Y) S.E.submonoidEndRes - S.E.submonoidEndRes.ringHomEqSupport := by
    have h := S.E.mulLeSubmonoidEnd HI hOneLeHI hHIBound realInProof_129
    have : (0 : ℝ) ≤ HI * S.E.divisorsImageInr := mul_nonneg hLtOfLtOfLeIdentity_10 hMBound_7
    rw [hResEqReal]
    linarith
  have hMulLeSubmonoidEnd_2 : ∀ z ∈ V, (IntermediateFieldFiniteDimensional_2 : ℝ) * gMemIdeal - S.resInProof_5 ≤
      submonoidEnd.isIntegralToSubring z (IntermediateFieldFiniteDimensional_2 • (fun z => S.E.repEqZero fun o => (S.E.submoduleZMod_4 (g0Impl z) o, S.E.divisorsImage.T₀ o)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact hJ2 v
  have hMXLeSubmonoidEnd : ∀ z ∈ V, (IntermediateFieldFiniteDimensional_2 : ℝ) * S.instIsUltrametricDistMatrix - S.resInProof_5 ≤
      submonoidEnd.isIntegralToSubring z (IntermediateFieldFiniteDimensional_2 • (fun z => S.E.repEqZero fun o => (S.E.submoduleZMod_4 (g0Impl z) o, S.E.divisorsImage.T₀ o)) z) S.E.submonoidEndRes := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    have h := S.E.mulLeSubmonoidEnd_2 v IntermediateFieldFiniteDimensional_2 realInProof_165
    have h1 : (IntermediateFieldFiniteDimensional_2 : ℝ) * S.instIsUltrametricDistMatrix ≤ IntermediateFieldFiniteDimensional_2 * (S.E.gMemIdeal + S.bindInProof) := mul_le_mul_of_nonneg_left S.rangeLeAdd hValueNonneg_90
    have h2 : (IntermediateFieldFiniteDimensional_2 : ℝ) * S.bindInProof ≤ g.β * S.realInProof ^ 2 * S.realInProof ^ (-145 : ℤ) :=
      mul_le_mul realInProof_109 S.hBindLePow S.hBindNonneg (by positivity)
    rw [mul_assoc, e2] at h2
    rw [hResEqReal]
    linarith
  have hMulGeZero : ∀ z ∈ V, ((S.δ * IntermediateFieldFiniteDimensional_2 : ℝ≥0) : ℝ) * S.resInProof_6 - S.resInProof_5 ≤
      submonoidEnd.isIntegralToSubring z ((S.δ * IntermediateFieldFiniteDimensional_2) • (fun z => S.Φ (g0Impl z)) z) ζ := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    exact idealCondition v
  have hMulLeSubmonoidEnd : ∀ z ∈ V, (IntermediateFieldFiniteDimensional_2 : ℝ) * S.instIsUltrametricDistMatrix - S.resInProof_5 ≤ submonoidEnd.isIntegralToSubring z (IntermediateFieldFiniteDimensional_2 • (fun z => S.u (g0Impl z)) z) S.E.submonoidEndRes := by
    intro z hz
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [hleft]
    obtain ⟨V₁, hV₁, hElimBound, hDen_3⟩ := S.toExtInProof_6 v
    have h := S.E.polynomialIdentityLeSubmonoidEnd (S.D.ul v) (hoff v) (hh v) v (by rw [S.hEqInProof_2]) V₁ hV₁ hElimBound (S.us v) hDen_3 IntermediateFieldFiniteDimensional_2 realInProof_143.le
    rw [S.resIdentity_15 v, S.T_eq] at h
    have h3 : (IntermediateFieldFiniteDimensional_2 : ℝ) * ((radius (w.resInProof p (S.us S.D.c₀)) + 1) * (S.realInProof ^ 30) ^ (-8 : ℤ)) ≤
        g.β * S.realInProof ^ 2 * S.realInProof ^ (-200 : ℤ) := mul_le_mul realInProof_109 hs (by positivity) (by positivity)
    rw [mul_assoc, e2'] at h3
    unfold NeZeroAlgebraicNumbersResData.instIsUltrametricDistMatrix NeZeroAlgebraicNumbersResData.u
    rw [hResEqReal]
    linarith
  have mXMY : -(HI : ℝ) * S.instIsUltrametricDistMatrix - S.resInProof_5 ≤ HI * conePairing S.E.submonoidEndRes (submonoidEnd.coeffEqSupport (haveIPrime_2 p.1.P) (w.resInProof p (S.B.existsCharZeroIsAlgClosed w.W))) := by
    have hB' : S.B.Is fun o => (S.E.divisorsImage.X o, S.E.divisorsImage.T₀ o, S.E.Y o) := by
      rw [S.X_eq, S.hDivisorsImageIdentity, S.prodSingleGt]; exact S.hB
    have h := S.E.powLeMatrix_4 S.B hB'
    have h1 := mul_le_mul_of_nonneg_left h hLtOfLtOfLeIdentity_10
    have hm := mul_le_mul_of_nonneg_left S.addLeRes hLtOfLtOfLeIdentity_10
    have hUnfoldIdentity_11 : 0 ≤ S.E.o := by rw [hPowIdentity_19]; positivity
    have hr : (HI : ℝ) / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ realInProof_129 (by positivity)
    have h2 : (HI : ℝ) * (S.E.o / (g.β * sc.T ^ 2)) ≤ S.E.o := by
      rw [← mul_div_assoc, mul_comm, mul_div_assoc]
      exact mul_le_of_le_one_right hUnfoldIdentity_11 hr
    have h3 : (HI : ℝ) * S.bindInProof ≤ g.β * S.realInProof ^ 3 * S.realInProof ^ (-145 : ℤ) :=
      mul_le_mul realInProof_147 S.hBindLePow S.hBindNonneg (by positivity)
    rw [mul_assoc, e3Impl] at h3
    unfold NeZeroAlgebraicNumbersResData.instIsUltrametricDistMatrix NeZeroAlgebraicNumbersResData.u
    rw [hResEqReal]
    linarith
  have key := ZeroFreeHalfPlane.Field.OrderLinearOrderCondition.eLeMatrix_2 (K := AlgebraicClosureZMod p.1.P) (M := (w.A.res p.1.P).M) (p.1.P : ℕ) V hOnePointEqBy_3 hq IntermediateFieldFiniteDimensional_2 HI S.δ
    hNNRealIdentity_9 hNNRealIdentity_10 hCardEqHcard hδ hδ1 hUnfoldIdentity_15 ho₁ (T := w.resInProof p (S.B.top w.W)) (T' := w.resInProof p (S.B.existsCharZeroIsAlgClosed w.W))
    (modularFormAdjoin := S.E.repEqZero S.E.Y) S.resTop_2 (fun z => S.E.repEqZero fun o => (S.E.submoduleZMod_4 (g0Impl z) o, S.E.divisorsImage.T₀ o))
    (fun z => S.Φ (g0Impl z)) (fun z => S.u (g0Impl z)) hFs gMemIdeal divisorsImageInr S.resInProof_6 S.instIsUltrametricDistMatrix (conePairing (S.Φ S.D.c₀) (S.u S.D.c₀)) hΦ hu he
    (ξ := ζ) (η := S.E.submonoidEndRes) hJ0Impl S.E.transNeENNReal hJn isNilpotentCoeff_2 hJ1 hMYLeSubmonoidEnd hMulLeSubmonoidEnd_2 hMXLeSubmonoidEnd hMulGeZero hMulLeSubmonoidEnd extInProof_18 mXMY
  rw [algebraMapInProof_163, hResEqReal] at key
  have hnum := powBoundInProof_496 (nN := S.resInProof_6) (instIsUltrametricDistMatrix := S.instIsUltrametricDistMatrix) hTBound_2 hAddBound_15 hLe_126 (sq_nonneg _) S.resLePow (sq_nonneg _) S.resLePow_3
  refine key.trans ?_
  show conePairing ζ S.E.submonoidEndRes + S.realInProof ^ (-40 : ℤ) * (S.resInProof_6 + S.instIsUltrametricDistMatrix) / 2 + 12 * (g.β * S.realInProof ^ (-140 : ℤ)) / ((S.realInProof ^ (-40 : ℤ)) ^ 2 * IntermediateFieldFiniteDimensional_2) +
    2 * S.realInProof ^ (-200 : ℤ) / S.realInProof ^ (-40 : ℤ) ≤ conePairing ζ S.E.submonoidEndRes + S.realInProof ^ (-31 : ℤ)
  linarith

end NeZeroAlgebraicNumbersResData

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
