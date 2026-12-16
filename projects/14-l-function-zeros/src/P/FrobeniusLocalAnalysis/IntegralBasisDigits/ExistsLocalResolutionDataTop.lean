module

public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.AppStep
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.InfinitePlaceLeCard
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.BasisOneLeCardLeHouseData

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.RingHomSurjectiveCastEqValTheory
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

theorem rLePow_10 (E : LocalResolutionData L) {m r : ℕ} (hs : E.NumberFieldCloseLogHeightSetupData m r E.top) : r ≤ ⌈E.Z ^ 5⌉₊ := by
  have hP : 1 < E.P := lt_of_lt_of_le (by norm_num) E.mBound
  have hOneBound_29 : 0 < E.Υ ^ 2 := pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2
  have h1 : E.P ^ r ≤ E.P ^ ⌈E.Z ^ 5⌉₊ := le_trans (Nat.le_mul_of_pos_right _ hOneBound_29) hs.2.1
  exact (Nat.pow_le_pow_iff_right hP).mp h1

theorem locIdentity_36 (E : LocalResolutionData L) (r : ℕ) (g : mixedRenamingGroup) (X : MixedSampleSpace → expIdentity E.w.D E.top)
    (H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)) : E.zModIdentity_15 r (moveVar g X) (moveVar g H) = moveVar g (E.zModIdentity_15 r X H) := by
  funext o j
  simp only [LocalResolutionData.zModIdentity_15, finrankBoundEqZMod, moveVar, Function.comp]

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory.RingHomSurjectiveCastEqValTheory

namespace ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem existsLocalResolutionDataTop_2 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (δ : ℝ) (a : MeasurableBddAboveCarrier L), E.MatrixPosCardBitsData m a E.top →
      ∀ (X₀ : MixedSampleSpace → expIdentity E.w.D E.top) (H₀ : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r)), IsUniformLocal (fun ω => (X₀ ω, H₀ ω)) →
        dist (E.rangeInclusion a E.top X₀) (E.rangeInclusion a E.top (E.zModIdentity_15 r X₀ H₀)) ≤ δ → E.TopSubmoduleCondition m r δ a := by
  refine ⟨0, ?_⟩
  intro E _ m r δ a elimSym_2 X₀ H₀ hU₀ hd hs X H hU
  have hr := RingHomSurjectiveCastEqValTheory.rLePow_10 E hs
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  obtain ⟨g, rfl, rfl⟩ := IsUniformLocal.residualByPowEqDecayLog (E₀ := X₀) (schemeIdealSheafData_4 := H₀) (E := X) (E' := H) hU₀ hU
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨elimSym_2.1, elimSym_2.2.1, E.g, E.logBound, E.hMulLeB, elimSym_2.2.2.2.1⟩
  have heqv := E.ℛ.eqv addBoundCls elimSym_2.2.2.2.2
  have hValuationIdentity_3 : IsUniformLocal X₀ := IsUniformLocal.computableGt hU₀
  have hR₀ : IsUniformLocal (E.zModIdentity_15 r X₀ H₀) := RingHomSurjectiveCastEqValTheory.finrankBoundKey E r hr X₀ H₀ hU₀
  rw [RingHomSurjectiveCastEqValTheory.locIdentity_36]
  simp only [LocalResolutionData.rangeInclusion] at hd ⊢
  rw [← heqv g X₀ hValuationIdentity_3, ← heqv g _ hR₀, E.S.polynomialIdentityEqRes, E.S.polynomialIdentityEqRes, _root_.dist_smul]
  exact hd

end ArtinLSeries.LocalResolutionData.NeZeroMeasureTheoryTheory

end
