module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DistLePow
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.PowLePowDvdPowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finrankBoundEqZMod (E : LocalResolutionData L) (r : ℕ) {q : ℕ} (X : MixedSampleSpace → expIdentity E.w.D q) (o : MixedSampleSpace) (j : E.w.D) :
    E.finrankBound r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [LocalResolutionData.finrankBound, expIdentity_2, QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, reprIdentity]

theorem finrankBound_14 (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : MixedSampleSpace → expIdentity E.w.D E.top) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : IsUniformLocal (pairVariables Y H)) :
    IsUniformLocal (pairVariables (E.finrankBound r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let explicitBounds_11 : expIdentity E.w.D E.top →+ expIdentity E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have hDiscrEqOne : Function.Surjective explicitBounds_11 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : expIdentity E.w.D E.top × expIdentity E.w.D (E.localResolutionData r) →+ expIdentity E.w.D (E.P ^ r) × expIdentity E.w.D (E.localResolutionData r) :=
    explicitBounds_11.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := hDiscrEqOne y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := IsUniformLocal.comp h (cardEqFintypeCardCardSubtype f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.finrankBound r Y o j = ZMod.cast (Y o j)
  rw [finrankBoundEqZMod, ZMod.cast_eq_val, Int.cast_natCast]

theorem finrankBoundKey (E : LocalResolutionData L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : MixedSampleSpace → expIdentity E.w.D E.top) (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) (h : IsUniformLocal (pairVariables Y H)) :
    IsUniformLocal (E.zModIdentity_15 r Y H) := by
  have hp := finrankBound_14 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.localResolutionData r = N →
      IsUniformLocal (fun o (j : E.w.D) => ((((E.finrankBound r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (QuantitativeNeZeroSubmoduleDepthData.zModIdentity_15 (E.finrankBound r Y) H hp).1
  exact key E.top (by simp only [LocalResolutionData.localResolutionData, LocalResolutionData.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem topInProof_61 (E : LocalResolutionData L) (hE : E.SubringLamCondition 7) {m r : ℕ} (hs : E.NumberFieldCloseLogHeightSetupData m r E.top) : IntegralIdentityLogCondition E.w E.sc m E.top := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hW := E.logBound.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof)) hW.2.2.2.1
  have ncardInProof_6 : 5 ≤ E.P := E.mBound
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [LocalResolutionData.Υ, Nat.cast_pow]; exact E.hPowBound_9
  have hOneLeIffNeZeroIdentity : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have hLeSelfPowIdentity : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ hOneLeIffNeZeroIdentity (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left hLeSelfPowIdentity hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have hNatDegreeLeN : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hNatDegreeLeN
    have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [LocalResolutionData.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hZ1 (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.hZBound]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans hCardEqBy_3) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem finrankBoundLeDist : ∀ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.NumberFieldCloseLogHeightSetupData m r E.top → ∀ δ : ℝ, E.TopSubmoduleCondition m r δ a → ∀ (Y Y' : MixedSampleSpace → expIdentity E.w.D E.top), IsUniformLocal Y → IsUniformLocal Y' →
        eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r Y' o) ≤ E.sc.τ / 4 →
        dist (E.rangeInclusion a E.top Y) (E.rangeInclusion a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm realInProof_34 hmn ha hr hs δ hT Y Y' hY hY' hres
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hRLePow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have dualCondition_5 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    exact_mod_cast hr.trans (dualCondition_5.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := QuantitativeNeZeroSubmoduleDepthData.indepGt_9 (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (expIdentity E.w.D (E.localResolutionData r))
  have hfunImpl : ∀ i : Fin 2, IsDeterminedBy (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have hIndepIdentity_22 : IsUniformLocal (pairVariables Y H) := ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hY hH (Indep.mono hind (hfunImpl 0) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule H))
  have hTopInProof_18 : IsUniformLocal (pairVariables Y' H) :=
    ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hY' hH (Indep.mono hind (hfunImpl 1) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule H))
  have h1 := hT hs Y H hIndepIdentity_22
  have h2 := hT hs Y' H hTopInProof_18
  have hU := finrankBoundKey E r hRLePow Y H hIndepIdentity_22
  have hU' := finrankBoundKey E r hRLePow Y' H hTopInProof_18
  have hsub : eventProbability (fun o => E.w.submoduleInProof_5 1 (E.zModIdentity_15 r Y H) o ≠ E.w.submoduleInProof_5 1 (E.zModIdentity_15 r Y' H) o) ≤
      eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r Y' o) :=
    ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (fun o hNeInProof heq => hNeInProof (by
      have hx : E.zModIdentity_15 r Y H o = E.zModIdentity_15 r Y' H o := by
        funext j
        show ((((E.finrankBound r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.finrankBound r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show lieLeNorm (E.w.linearIndependentMemSubmodule 1) (E.zModIdentity_15 r Y H o) = lieLeNorm (E.w.linearIndependentMemSubmodule 1) (E.zModIdentity_15 r Y' H o)
      rw [hx]))
  have hagreeImpl : eventProbability (fun o => E.w.submoduleInProof_5 1 (E.zModIdentity_15 r Y H) o ≠ E.w.submoduleInProof_5 1 (E.zModIdentity_15 r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.valuePos_2]
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm, hmn, E.g, E.logBound, E.hMulLeB, ha⟩
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have hadm := topInProof_61 E (hE.mono (by omega)) hs
  have valuationAlgebraMap_5 := E.ℛ.distLePow_10 hc1 addBoundCls hadm hadm hU hU' hagreeImpl
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ := E.logBound.1.1.1
    have hcR : k + 2 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
    have hLtOfLtOfLeIdentity : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.matrixInProof_11)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ coefficientNormInProof hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.rangeInclusion a E.top (E.zModIdentity_15 r Y H)) (E.rangeInclusion a E.top (E.zModIdentity_15 r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.distBound_9 _ _).trans valuationAlgebraMap_5
  calc dist (E.rangeInclusion a E.top Y) (E.rangeInclusion a E.top Y')
      ≤ dist (E.rangeInclusion a E.top Y) (E.rangeInclusion a E.top (E.zModIdentity_15 r Y H)) +
          dist (E.rangeInclusion a E.top (E.zModIdentity_15 r Y H)) (E.rangeInclusion a E.top (E.zModIdentity_15 r Y' H)) +
          dist (E.rangeInclusion a E.top (E.zModIdentity_15 r Y' H)) (E.rangeInclusion a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.rangeInclusion a E.top (E.zModIdentity_15 r Y' H))]
        linarith

end ArtinLSeries.LocalResolutionData.PowLePowDvdPowTheory

end
