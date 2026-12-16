module
public import P.ResidueConePoints.DigitShiftInvariance.ZModEqIndicatorIdentity
public import P.GaloisPrimeEstimates.BumpProfiles.MaxMin
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.MulIdentity
public import P.GaloisPrimeEstimates.ProjectiveLineWindows.AddMonoidAlgebraCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

theorem iooInclusion {η l p : ℝ} (hValueNonneg_21 : 0 < η) (hη : η ≤ 1 / 5) (hl : 2 ≤ l) (hp : 2 * l ≤ p) :
    ResidueGeometry.window η l ⊆ Set.Ioo 1 p := by
  intro μ hμ
  simp only [ResidueGeometry.window, ResidueGeometry.lo, ResidueGeometry.hiEnd, Set.mem_Ioo] at hμ
  constructor <;> nlinarith [hμ.1, hμ.2]

theorem injectiveGt_18 (K : Type) [Field K] (p : ℕ) [CharP K p] (hp : 7 ≤ p) :
    Function.Injective fun i : Fin 3 => (((toNNRealSubmodule i : ℕ) : ℤ) : K) := by
  intro i j h
  simp only [Int.cast_natCast] at h
  rw [CharP.natCast_eq_natCast K p] at h
  have hi : toNNRealSubmodule i < p := by fin_cases i <;> simp [toNNRealSubmodule] <;> omega
  have hj : toNNRealSubmodule j < p := by fin_cases j <;> simp [toNNRealSubmodule] <;> omega
  have := Nat.ModEq.eq_of_lt_of_lt h hi hj
  fin_cases i <;> fin_cases j <;> simp_all [toNNRealSubmodule]

theorem PairMemDomUpperData.zModEqRes (w : PairMemDomUpperData) {P : Nat.Primes} (hP : 7 ≤ (P : ℕ))
    (hIooIdentity : ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ) = Set.Ioo 1 ((P : ℕ) : ℝ)) {η l : ℝ} (hValueNonneg_21 : 0 < η) (hη : η ≤ 1 / 5)
    (hl : 2 ≤ l) (hValueNonneg_30 : 2 * l ≤ ((P : ℕ) : ℝ)) {U : ℝ → ℝ≥0} (measurableSetInProof_34 : Measurable U) (extInProof : ∀ μ, U μ ≤ 1)
    (hIccMembership : ∀ μ ∈ Set.Icc (l / 2) (2 * l), U μ = 1) :
    ∃ hZeroGe_3 γ₂ : ℝ → ℝ≥0, Measurable hZeroGe_3 ∧ Measurable γ₂ ∧ (∀ μ, (hZeroGe_3 μ : ℝ) ≤ 3 * l) ∧
      (∀ μ, (γ₂ μ : ℝ) ≤ 3 * l) ∧
      (∀ μ ∈ Set.Ico 1 ((P : ℕ) : ℝ), hZeroGe_3 μ - ResidueGeometry.aevalIdentity_4 η l = ResidueGeometry.windowTent η l μ) ∧
      ∀ e₁ e₂ : MixedSampleSpace → ZMod (P : ℕ), IsUniformLocal (pairVariables e₁ e₂) →
        hZImpl (P : ℕ) (fun i => ((toNNRealSubmodule i : ℕ) : ℤ))
                 (fun v => l.toNNReal • w.indicatorIdentity P U fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) 6 =
          w.resInProof_8 P hZeroGe_3 (fun ω => e₁ ω + 6 * e₂ ω) ⊞₂ w.resInProof_8 P γ₂ (fun ω => e₁ ω + 2 * e₂ ω) := by
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hIcoInclusion := iooInclusion hValueNonneg_21 hη hl hValueNonneg_30
  have hAlgebraMapNeZero : (0 : ℝ) < l := by linarith
  set U' : ℝ → ℝ≥0 := aevalEqRange (P : ℕ) U with hU'
  have hMeasurableEqBy_4 : Measurable U' := by
    rw [hU']
    unfold aevalEqRange
    rw [hIooIdentity]
    exact measurableSetInProof_34.indicator measurableSet_Ioo
  have hByIdentity_230 : ∀ μ, U' μ ≤ 1 := by
    intro μ
    rw [hU']
    unfold aevalEqRange
    by_cases h : μ ∈ ArithmeticProofFramework.PrimePowerModules.windowRange (P : ℕ)
    · rw [Set.indicator_of_mem h]; exact extInProof μ
    · rw [Set.indicator_of_notMem h]; exact zero_le_one
  have hDigits_2 : IsBoundedWeight (P : ℕ) U' := ⟨hMeasurableEqBy_4, ⟨1, by rintro _ ⟨μ, -, rfl⟩; exact hByIdentity_230 μ⟩⟩
  have hDigits : ∀ μ ∈ ResidueGeometry.window η l, U' μ = 1 := by
    intro μ hμ
    rw [hU']
    unfold aevalEqRange
    rw [hIooIdentity, Set.indicator_of_mem (hIcoInclusion hμ)]
    exact hIccMembership μ (iccInclusion hValueNonneg_21 hη hAlgebraMapNeZero hμ)
  obtain ⟨hZeroGe_3, γ₂, hIcoIdentity_2, hMulLtN, mvPowerSeries_48, h2b, h6Impl, hPolynomialMembership⟩ :=
    zModEqIndicatorIdentity_2 (w.digits P) hP hValueNonneg_21 hη hAlgebraMapNeZero (fun μ hμ => ⟨(hIcoInclusion hμ).1.le, (hIcoInclusion hμ).2⟩) hDigits_2 hByIdentity_230 hDigits
  refine ⟨hZeroGe_3, γ₂, hIcoIdentity_2, hMulLtN, mvPowerSeries_48, h2b, h6Impl, fun e₁ e₂ he => ?_⟩
  have hlab : ∀ v : Fin 3, l.toNNReal • w.indicatorIdentity P U (fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
      (w.core P).evalEqZero_2 ((w.digits P).weightedFiltration (l.toNNReal • U')
        (fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω)) := by
    intro v
    have hu : IsUniformLocal (fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) := by
      have h2 : (fun ω => e₁ ω + ((toNNRealSubmodule v : ℕ) : ZMod (P : ℕ)) * e₂ ω) =
          ArithmeticProofFramework.ResidueGeometry.isHomogeneousMemAlgebraMap e₁ e₂ ((toNNRealSubmodule v : ℕ) : ℤ) := by
        funext ω
        simp [ArithmeticProofFramework.ResidueGeometry.isHomogeneousMemAlgebraMap]
      rw [h2]
      exact TranscendentalAevalCondition.shiftZMod he _
    unfold PairMemDomUpperData.indicatorIdentity
    rw [(w.digits P).smul hDigits_2 hu, (w.core P).isometryDistEqEq]
  simp_rw [hlab]
  unfold Core.evalEqZero_2
  rw [appInProof, hPolynomialMembership e₁ e₂ he]
  · unfold PairMemDomUpperData.resInProof_8
    exact (w.core P).coneIdentityMatrixEq _ _
  · exact injectiveGt_18 _ (P : ℕ) hP

end ZeroFreeHalfPlane
