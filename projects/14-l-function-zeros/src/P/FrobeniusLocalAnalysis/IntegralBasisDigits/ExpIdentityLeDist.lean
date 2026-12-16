module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.Lift
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity3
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
namespace ArtinLSeries.LocalResolutionData.HstopMulNonposIffTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RingHomSurjectiveValCastOfLtTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


theorem lamBound_14 (E : LocalResolutionData L) (hcR : 2 ≤ E.matrixInProof_11) (hZT : E.Z ≤ E.sc.T) :
    16 * (Fintype.card E.w.D : ℝ) ≤ E.sc.τ * E.Υ ∧ (100 : ℝ) ≤ E.Υ ∧ E.sc.lo ≤ (E.Υ : ℝ) ∧ 1 ≤ E.sc.lo := by
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hW := E.logBound.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ coefficientNormInProof) hW.2.2.1
  have logInProof_149 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ coefficientNormInProof
  have hLogEqBy_2 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo := (pow_le_pow_right₀ logInProof_149 hcR).trans hW.2.2.2.1
  have hOneLeLo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ logInProof_149) hLogEqBy_2
  have hPowEqLocalResolutionData : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [LocalResolutionData.Υ, Nat.cast_pow]; exact E.hPowBound_9
  have hLeSelfPowIdentity : E.sc.lo ≤ (E.Υ : ℝ) := (le_self_pow₀ hOneLeLo (by norm_num)).trans hPowEqLocalResolutionData
  have hsq : E.g.β * E.sc.T ≤ (E.g.β * E.sc.T) ^ 2 := le_self_pow₀ logInProof_149 (by norm_num)
  have hPowBound_72 : E.sc.T ≤ E.g.β * E.sc.T := le_mul_of_one_le_left (by linarith) hβ
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.mBound) _
    exact_mod_cast (h1.le.trans h2)
  have hdT : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans hZT
  have hAlgebraMapIdentity_9 : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have filterInProof_54 : 0 < E.g.β := by linarith
  have h1 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 ≤ E.sc.τ * E.Υ :=
    mul_le_mul hAlgebraMapIdentity_9 (hLogEqBy_2.trans hLeSelfPowIdentity) (by positivity) E.sc.valuePos_2.le
  have h2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 2 = E.g.β * E.sc.T ^ 2 := by field_simp
  have h3 : E.sc.T ^ 2 ≤ E.g.β * E.sc.T ^ 2 := le_mul_of_one_le_left (by positivity) hβ
  have h4 : 16 * E.sc.T ≤ E.sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith [E.sc.tEqLeSelfPowLe]) (by linarith)
  exact ⟨by linarith, by linarith [E.sc.tEqLeSelfPowLe], hLeSelfPowIdentity, hOneLeLo⟩

theorem mulBoundInProof_336 {d τ Υ q Ω p : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (hMulBound_37 : 16 * d ≤ τ * Υ) (hOneBound_29 : 1 ≤ Υ)
    (hq : 0 < q) (hQEqMul : q - Ω ≤ p) (hp : 0 ≤ p) (hPowLeQ_4 : p * Υ ^ 2 ≤ q) : d * (q - Ω) / q ≤ τ / 16 := by
  rw [div_le_iff₀ hq]
  have e1 : d * (q - Ω) ≤ d * p := mul_le_mul_of_nonneg_left hQEqMul hd
  have e2 : 16 * d * p ≤ τ * Υ * p := mul_le_mul_of_nonneg_right hMulBound_37 hp
  have e3Impl : 0 ≤ τ * p * (Υ * (Υ - 1)) := mul_nonneg (mul_nonneg hτ.le hp) (mul_nonneg (by linarith) (by linarith))
  have e4 : τ * (p * Υ ^ 2) ≤ τ * q := mul_le_mul_of_nonneg_left hPowLeQ_4 hτ.le
  linear_combination e1 + e2 / 16 + e3Impl / 16 + e4 / 16

theorem mulBoundInProof_468 {d τ Υ q t s : ℝ} (hd : 0 ≤ d) (hτ : 0 < τ) (hMulBound_37 : 16 * d ≤ τ * Υ) (hq : 0 ≤ q)
    (ht : 0 < t) (htsImpl : t - s ≤ q) (hqt : q * Υ ≤ t) : d * (t - s) / t ≤ τ / 16 := by
  rw [div_le_iff₀ ht]
  have e1 : d * (t - s) ≤ d * q := mul_le_mul_of_nonneg_left htsImpl hd
  have e2 : 16 * d * q ≤ τ * Υ * q := mul_le_mul_of_nonneg_right hMulBound_37 hq
  have e4 : τ * (q * Υ) ≤ τ * t := mul_le_mul_of_nonneg_left hqt hτ.le
  linear_combination e1 + e2 / 16 + e4 / 16

theorem lowBound {y lo Υ q Ω p : ℝ} (hlo : lo ≤ Υ) (hLoNonneg_2 : 0 ≤ lo) (hOneBound_29 : 100 ≤ Υ) (hyqImpl : y * Υ ^ 2 ≤ q)
    (hQEqMul : q - Ω ≤ p) (hPowLeQ_4 : p * Υ ^ 2 ≤ q) (hq : 0 < q) (hValuePos_34 : 0 ≤ Ω) : y * lo ≤ Ω := by
  rcases le_or_gt 0 y with hy | hy
  · have hLtOfLtOfLeIdentity_6 : 0 ≤ Υ := by linarith
    have hMulEqBy_256 : y * lo * Υ ≤ q := by
      have : y * lo * Υ ≤ y     * Υ ^ 2 := by
        rw [mul_assoc, sq];     exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo hLtOfLtOfLeIdentity_6) hy
      exact this.trans hyqImpl
    have hPowEqPowLePowRight_11 : 0 < Υ ^ 2 := by positivity
    have e1 : y * lo * Υ ^ 2    ≤ q * Υ := by
      rw [sq, ← mul_assoc];     exact mul_le_mul_of_nonneg_right hMulEqBy_256 hLtOfLtOfLeIdentity_6
    have f1 : (q - Ω) * Υ ^     2 ≤ p * Υ ^ 2 := mul_le_mul_of_nonneg_right hQEqMul (sq_nonneg _)
    have f2 : 0 ≤ q * (Υ ^ 2    - Υ - 1) := mul_nonneg hq.le (by nlinarith)
    have e2 : q * Υ ≤ Ω * Υ     ^ 2 := by linear_combination f1 + hPowLeQ_4 + f2
    exact le_of_mul_le_mul_right (e1.trans e2) hPowEqPowLePowRight_11
  · have : y * lo ≤ 0 := mul_nonpos_iff.mpr (Or.inr ⟨hy.le, hLoNonneg_2⟩)
    linarith

end ArtinLSeries.LocalResolutionData.HstopMulNonposIffTheory

namespace ArtinLSeries.LocalResolutionData.PowLePowDvdPowTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field RingHomSurjectiveValCastOfLtTheory HstopMulNonposIffTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem expIdentityLeDist : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ (m r : ℕ) (a : MeasurableBddAboveCarrier L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → MeasurableBddAboveCarrier.subringInProof_3 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.TopSubmoduleCondition m r (E.Z ^ k')⁻¹ a → ∀ (q : ℕ) [NeZero q] (X : MixedSampleSpace → expIdentity E.w.D q), E.NumberFieldCloseLogHeightSetupData m r q →
        q * E.Υ ≤ E.top → IsUniformLocal X →
        ∃ Y : MixedSampleSpace → expIdentity E.w.D E.top, IsUniformLocal Y ∧ eventProbability (fun o => E.finrankBound r Y o ≠ E.finrankBound r X o) ≤ E.sc.τ / 16 ∧
          dist (E.rangeInclusion a q X) (E.rangeInclusion a E.top Y) ≤ (E.Z ^ k)⁻¹ := by
  intro k
  obtain ⟨k₁, c₁, hC⟩ := MulInvLeIffHceilTheory.equivEqZero (L := L) (k + 1)
  refine ⟨k₁ + 1, c₁ + k + k₁ + 10, ?_⟩
  intro E hE m r a hm realInProof_34 hmn ha hr hRT q _ X hs hTopIdentity_3 hX
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ hZ1 (by omega : c₁ + k + k₁ + 10 ≠ 0)).trans hE.2.1
  have hcR : c₁ + k + k₁ + 10 ≤ E.matrixInProof_11 := hE.1
  have hMonoIdentity_14 : E.SubringLamCondition 7 := hE.mono (by omega)
  have hPowEqPowPos_19 : 0 < E.P ^ r := pow_pos (lt_of_lt_of_le (by norm_num) E.mBound) r
  haveI : NeZero (E.P ^ r) := ⟨hPowEqPowPos_19.ne'⟩
  have hRLePow : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have dualCondition_5 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
    exact_mod_cast hr.trans (dualCondition_5.trans (Nat.le_ceil _))
  obtain ⟨hMulBound_37, hLamBound_13, hLeSelfPowIdentity, hOneLeLo⟩ := lamBound_14 E (by omega) hZT
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := by exact_mod_cast (by linarith : (1 : ℝ) ≤ E.Υ)
  have hPowEqLeTrans_68 : E.P ^ r ≤ q := le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) 2)) hs.2.1
  have hTopEqLeTrans : q ≤ E.top := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hTopIdentity_3
  obtain ⟨Ω, spaceBall⟩ : ∃ Ω, Ω = E.P ^ r * (q / E.P ^ r) := ⟨_, rfl⟩
  have hAevalIdentity_12 : Ω ≤ q := spaceBall ▸ Nat.mul_div_le q _
  have hQEqMul : q < Ω + E.P ^ r := by
    have h1 := Nat.div_add_mod q (E.P ^ r)
    have h2 := Nat.mod_lt q hPowEqPowPos_19
    rw [spaceBall]; linarith
  have hValuePos_34 : 0 < Ω := spaceBall ▸ Nat.mul_pos hPowEqPowPos_19 (Nat.div_pos hPowEqLeTrans_68 hPowEqPowPos_19)
  have hPowEqDvd_2 : E.P ^ r ∣ Ω := spaceBall ▸ Dvd.intro _ rfl
  have hTopIdentity_53 : Ω ≤ E.top := hAevalIdentity_12.trans hTopEqLeTrans
  obtain ⟨M, hMdefImpl⟩ : ∃ M, M = E.top / Ω := ⟨_, rfl⟩
  have hTopEqHMdef : Ω * M ≤ E.top := hMdefImpl ▸ Nat.mul_div_le _ _
  have hTopEqBy_10 : E.top < Ω * M + Ω := by
    have h1 := Nat.div_add_mod E.top Ω
    have h2 := Nat.mod_lt E.top hValuePos_34
    rw [hMdefImpl]; linarith
  have hM0Impl : 0 < M := hMdefImpl ▸ Nat.div_pos hTopIdentity_53 hValuePos_34
  haveI : NeZero Ω := ⟨hValuePos_34.ne'⟩
  haveI : NeZero M := ⟨hM0Impl.ne'⟩
  haveI : NeZero (Ω * M) := ⟨(Nat.mul_pos hValuePos_34 hM0Impl).ne'⟩
  have hTopEqPowDvdPow : E.P ^ r ∣ E.top := pow_dvd_pow _ hRLePow
  have hqr : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne q))
  have hPowEqBy_430 : (q : ℝ) - Ω ≤ ((E.P ^ r : ℕ) : ℝ) := by
    have : (q : ℝ) < Ω + ((E.P ^ r : ℕ) : ℝ) := by exact_mod_cast hQEqMul
    linarith
  have hPowIdentity_725 : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hs.2.1
  have hTopIdentity_35 : (q : ℝ) * E.Υ ≤ E.top := by exact_mod_cast hTopIdentity_3
  have hFinrankIdentity_8 : (Ω : ℝ) ≤ q := by exact_mod_cast hAevalIdentity_12
  have hTopEqBy_18 : (E.top : ℝ) - ((Ω * M : ℕ) : ℝ) ≤ Ω := by
    have : (E.top : ℝ) < ((Ω * M : ℕ) : ℝ) + Ω := by exact_mod_cast hTopEqBy_10
    linarith
  have hTopEqPosOfNeZero : (0 : ℝ) < E.top := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne E.top))
  have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have hLtOfLtOfLeIdentity_6 : (0 : ℝ) ≤ E.Υ := Nat.cast_nonneg _
  have hPowEqCastNonneg_5 : (0 : ℝ) ≤ ((E.P ^ r : ℕ) : ℝ) := Nat.cast_nonneg _
  have hA : (Fintype.card E.w.D : ℝ) * ((q : ℝ) - Ω) / q ≤ E.sc.τ / 16 :=
    mulBoundInProof_336 hd0Impl E.sc.valuePos_2 hMulBound_37 (by linarith) hqr hPowEqBy_430 hPowEqCastNonneg_5 hPowIdentity_725
  have hB : (Fintype.card E.w.D : ℝ) * ((E.top : ℝ) - ((Ω * M : ℕ) : ℝ)) / E.top ≤ E.sc.τ / 16 :=
    mulBoundInProof_468 hd0Impl E.sc.valuePos_2 hMulBound_37 hqr.le hTopEqPosOfNeZero (hTopEqBy_18.trans hFinrankIdentity_8) hTopIdentity_35
  have hWittVectorEqBy_5 : E.sc.Y ^ m * E.sc.lo ≤ (Ω : ℝ) :=
    lowBound hLeSelfPowIdentity (by linarith) hLamBound_13 hs.1 hPowEqBy_430 hPowIdentity_725 hqr (Nat.cast_nonneg _)
  have hALeAdd : IntegralIdentityLogCondition E.w E.sc m q :=
    leTransCard_2 E hMonoIdentity_14 (Nat.pos_of_ne_zero (NeZero.ne q)) hTopEqLeTrans (hWittVectorEqBy_5.trans hFinrankIdentity_8)
  have hInjectiveEqFaithfulSMul : IntegralIdentityLogCondition E.w E.sc m Ω := leTransCard_2 E hMonoIdentity_14 hValuePos_34 hTopIdentity_53 hWittVectorEqBy_5
  have hMulEqLeMulOfPosRight_6 : Ω ≤ Ω * M := Nat.le_mul_of_pos_right _ hM0Impl
  have hMulIdentity_468 : IntegralIdentityLogCondition E.w E.sc m (Ω * M) :=
    leTransCard_2 E hMonoIdentity_14 (Nat.mul_pos hValuePos_34 hM0Impl) hTopEqHMdef (hWittVectorEqBy_5.trans (by exact_mod_cast hMulEqLeMulOfPosRight_6))
  have hAtop : IntegralIdentityLogCondition E.w E.sc m E.top :=
    leTransCard_2 E hMonoIdentity_14 (Nat.pos_of_ne_zero (NeZero.ne _)) le_rfl (hWittVectorEqBy_5.trans (by exact_mod_cast hTopIdentity_53))
  obtain ⟨carrierInProof_14, _, _, f₁, hf₁⟩ := QuantitativeNeZeroSubmoduleDepthData.cardBound_120 (D := E.w.D) hAevalIdentity_12
  obtain ⟨hOneNeZero, _, _, f₂, hf₂⟩ := QuantitativeNeZeroSubmoduleDepthData.cardBound_140 (D := E.w.D) hTopEqHMdef
  obtain ⟨G, hG, hind⟩ := QuantitativeNeZeroSubmoduleDepthData.indepGt_9 (fun _ : Fin 1 => X) (fun _ => hX.1)
    (carrierInProof_14 × (expIdentity E.w.D M × (hOneNeZero × expIdentity E.w.D (E.localResolutionData r))))
  have hMvPolynomialEqDegree : IsUniformLocal (pairVariables X G) :=
    ENNRealIsDenseTheory.finTwoArrowEquivLinearIndependent hX hG (Indep.mono hind (fun ω ω' h => congrFun h 0) (ENNRealIsDenseTheory.submoduleInjectiveSubmodule G))
  have hHstop_2 : IsUniformLocal (pairVariables (pairVariables X (fun o => (G o).1)) (fun o => (G o).2)) :=
    ExportDependsOnTheory.submoduleIndep hMvPolynomialEqDegree (Equiv.prodAssoc _ _ _).symm
  obtain ⟨hHstop_6, hDist_5⟩ := hf₁ X (fun o => (G o).1) (fun o => (G o).2) hHstop_2
  set submoduleExpIdentity_2 : MixedSampleSpace → expIdentity E.w.D Ω := fun o => f₁ (X o) (G o).1 with hPrimrecSuccEqZero_3
  set V : MixedSampleSpace → expIdentity E.w.D M := fun o => (G o).2.1 with hV
  set H : MixedSampleSpace → expIdentity E.w.D (E.localResolutionData r) := fun o => (G o).2.2.2 with hH
  have hLiftIdentity_11 : IsUniformLocal (pairVariables (pairVariables (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V) (fun o => (G o).2.2.1)) H) :=
    ExportDependsOnTheory.submoduleIndep hHstop_6 ((Equiv.prodAssoc _ _ _).symm.trans
      ((Equiv.prodCongr (expIdentity_146 E.w.D Ω M) (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _).symm))
  obtain ⟨hLift_16, hDist_6⟩ := hf₂ (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V) (fun o => (G o).2.2.1) H hLiftIdentity_11
  set ratFuncSubmodule_2 : MixedSampleSpace → expIdentity E.w.D E.top := fun o => f₂ (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V o) (G o).2.2.1 with hMvPolynomialIdentity_7
  have hByIdentity_437 : IsUniformLocal (pairVariables V (pairVariables submoduleExpIdentity_2 H)) := by
    let e : expIdentity E.w.D Ω × (expIdentity E.w.D M × (hOneNeZero × expIdentity E.w.D (E.localResolutionData r))) ≃
        (expIdentity E.w.D M × (expIdentity E.w.D Ω × expIdentity E.w.D (E.localResolutionData r))) × hOneNeZero :=
      { toFun := fun x => ((x.2.1, (x.1, x.2.2.2)), x.2.2.1)
        invFun := fun y => (y.1.2.1, (y.1.1, (y.2, y.1.2.2)))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o => (G o).2.2.1) (ExportDependsOnTheory.submoduleIndep hHstop_6 e)
  have hHstop_3 : IsUniformLocal (pairVariables submoduleExpIdentity_2 H) := ExportDependsOnTheory.submoduleHASubmodule hByIdentity_437
  have hHstop_5 : IsUniformLocal submoduleExpIdentity_2 := ExportDependsOnTheory.submoduleSubmoduleHA hHstop_3
  have hLU : IsUniformLocal (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V) := ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleSubmoduleHA hLiftIdentity_11)
  have hHstop_4 : IsUniformLocal ratFuncSubmodule_2 := ExportDependsOnTheory.submoduleSubmoduleHA hLift_16
  set elimInProof_4 : MixedSampleSpace → expIdentity E.w.D E.top := E.submoduleExpIdentity_3 r submoduleExpIdentity_2 H E.top with hXs
  have hElimIdentity_21 : IsUniformLocal elimInProof_4 := topInProof_20 E r hRLePow hPowEqDvd_2 submoduleExpIdentity_2 H hHstop_3
  have hElimEqBy_14 : IsDeterminedBy elimInProof_4 (pairVariables submoduleExpIdentity_2 H) := by
    intro ω ω' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have hres : ∀ j, E.finrankBound r submoduleExpIdentity_2 ω j = E.finrankBound r submoduleExpIdentity_2 ω' j := fun j => by rw [isLocalRingIffValuation_2, isLocalRingIffValuation_2, h1]
    funext j
    simp only [elimInProof_4, LocalResolutionData.submoduleExpIdentity_3, hres j, h2]
  have hres : eventProbability (fun o => E.finrankBound r elimInProof_4 o ≠ E.finrankBound r X o) ≤ E.sc.τ / 16 := by
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (fun o hNeInProof => ?_)).trans (hDist_5.trans hA)
    by_contra hc
    push_neg at hc
    exact hNeInProof ((finrankBoundIdentity_19 E r hRLePow submoduleExpIdentity_2 H o).trans (finrankBoundIdentity_46 E r submoduleExpIdentity_2 X o hc))
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B m a := ⟨hm, hmn, E.g, E.logBound, E.hMulLeB, ha⟩
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have hτ2 : E.sc.τ / 16 ≤ E.sc.τ / 2 := by linarith [E.sc.valuePos_2]
  have detNeNorm : dist (E.rangeInclusion a q X) (E.rangeInclusion a Ω submoduleExpIdentity_2) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.distBound_9 _ _).trans (E.ℛ.distLePow_10 hc1 addBoundCls hALeAdd hInjectiveEqFaithfulSMul hX hHstop_5 ?_)
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (fun o hNeInProof => ?_)).trans (hDist_5.trans (hA.trans hτ2))
    by_contra hc
    push_neg at hc
    exact hNeInProof (submoduleIdentity_180 E X submoduleExpIdentity_2 o (fun j => (hc j).symm))
  have algebraicNumbersEqAlgebraic : dist (E.rangeInclusion a (Ω * M) (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V)) (E.rangeInclusion a E.top ratFuncSubmodule_2) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.distBound_9 _ _).trans (E.ℛ.distLePow_10 hc1 addBoundCls hMulIdentity_468 hAtop hLU hHstop_4 ?_)
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (fun o hNeInProof => ?_)).trans (hDist_6.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    exact hNeInProof (submoduleIdentity_180 E _ ratFuncSubmodule_2 o (fun j => (hc j).symm))
  have hstop : E.NumberFieldCloseLogHeightSetupData m r E.top := ⟨hs.1.trans (by exact_mod_cast hTopEqLeTrans), hs.2.1.trans hTopEqLeTrans, Or.inr rfl⟩
  have flagInProof := hRT hstop ratFuncSubmodule_2 H hLift_16
  have hSubmoduleIndepIdentity : IsUniformLocal (E.zModIdentity_15 r ratFuncSubmodule_2 H) := topInProof_20 E r hRLePow hTopEqPowDvdPow ratFuncSubmodule_2 H hLift_16
  have hDistEqBy_34 : dist (E.rangeInclusion a E.top (E.zModIdentity_15 r ratFuncSubmodule_2 H)) (E.rangeInclusion a E.top elimInProof_4) ≤ E.sc.e * E.sc.T ^ 2 := by
    refine (E.S.res.distBound_9 _ _).trans (E.ℛ.distLePow_10 hc1 addBoundCls hAtop hAtop hSubmoduleIndepIdentity hElimIdentity_21 ?_)
    refine (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (fun o hNeInProof => ?_)).trans (hDist_6.trans (hB.trans hτ2))
    by_contra hc
    push_neg at hc
    have hr' : E.finrankBound r ratFuncSubmodule_2 o = E.finrankBound r submoduleExpIdentity_2 o :=
      (finrankBoundIdentity_46 E r ratFuncSubmodule_2 (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V) o hc).trans (finrankBoundIdentity_30 E r hPowEqDvd_2 submoduleExpIdentity_2 V o)
    have hValuationIff : E.zModIdentity_15 r ratFuncSubmodule_2 H o = elimInProof_4 o := by
      funext j
      simp only [elimInProof_4, LocalResolutionData.zModIdentity_15, LocalResolutionData.submoduleExpIdentity_3, hr']
    exact hNeInProof (by simp only [QuantitativeImpl.PairMemDomUpperData.submoduleInProof_5, hValuationIff])
  have he1 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k₁ + 1))⁻¹ := powBoundInProof_209 E (by omega) hZT
  have he2Impl : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + 1))⁻¹ := powBoundInProof_209 E (by omega) hZT
  have hPowEqLeTrans_7 : (3 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have aevalInProof_80 : dist (E.rangeInclusion a (Ω * M) (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V)) (E.rangeInclusion a E.top elimInProof_4) ≤ (E.Z ^ k₁)⁻¹ := by
    calc dist (E.rangeInclusion a (Ω * M) (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V)) (E.rangeInclusion a E.top elimInProof_4)
        ≤ dist (E.rangeInclusion a (Ω * M) (MulInvLeIffHceilTheory.lift submoduleExpIdentity_2 V)) (E.rangeInclusion a E.top ratFuncSubmodule_2) +
            dist (E.rangeInclusion a E.top ratFuncSubmodule_2) (E.rangeInclusion a E.top (E.zModIdentity_15 r ratFuncSubmodule_2 H)) +
            dist (E.rangeInclusion a E.top (E.zModIdentity_15 r ratFuncSubmodule_2 H)) (E.rangeInclusion a E.top elimInProof_4) := dist_triangle4 _ _ _ _
      _ ≤ 3 * (E.Z ^ (k₁ + 1))⁻¹ := by linarith
      _ ≤ (E.Z ^ k₁)⁻¹ := powBoundInProof_795 hPowEqLeTrans_7 k₁
  have hcan := hC E (hE.mono (by omega)) m a hm realInProof_34 hmn ha Ω M E.top hInjectiveEqFaithfulSMul hMulIdentity_468 hAtop hTopEqHMdef submoduleExpIdentity_2 V H elimInProof_4 hByIdentity_437 hElimEqBy_14
    hElimIdentity_21 aevalInProof_80
  refine ⟨elimInProof_4, hElimIdentity_21, hres, ?_⟩
  have h3 := powBoundInProof_795 hPowEqLeTrans_7 k
  have hpos : 0 ≤ (E.Z ^ (k + 1))⁻¹ := by positivity
  calc dist (E.rangeInclusion a q X) (E.rangeInclusion a E.top elimInProof_4) ≤ dist (E.rangeInclusion a q X) (E.rangeInclusion a Ω submoduleExpIdentity_2) + dist (E.rangeInclusion a Ω submoduleExpIdentity_2) (E.rangeInclusion a E.top elimInProof_4) :=
        dist_triangle _ _ _
    _ ≤ (E.Z ^ k)⁻¹ := by linarith

end ArtinLSeries.LocalResolutionData.PowLePowDvdPowTheory

end
