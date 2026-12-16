module
public import P.ResidueConePoints.ProfileLinks.OnePointZMod
public import P.ResidueConePoints.ProfileLinks.IntegrableLeDoubleFactorial
public import P.PrimeDigitModels.DigitModelConstruction.Chart
public import P.GaloisReductionEstimates.LiftingModels.EqvPiFinTwoEquiv
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {D : PrimeDigitModel W}

def spanRange_20 (D : PrimeDigitModel W) (n : ℕ) (a c : ℕ → ℝ → ℝ≥0) (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (v : OnePoint (ZMod p)) :
    W.M.F :=
  boxSum (Finset.range n) (fun i => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (a i)) (onePointZMod (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)) ⊞₂
    boxSum (Finset.range n) fun i => D.weightedFiltration (ZeroFreeHalfPlane.aevalEqRange p (c i)) (onePointZMod_2 (digitAt p i ∘ E₁) (digitAt p i ∘ E₂) v)

theorem indicatorMeasurableSetIoo {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (i : ℕ) : IsBoundedWeight p (ZeroFreeHalfPlane.aevalEqRange p (a i)) := by
  obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := ha
  refine ⟨(hm i).indicator measurableSet_Ioo, ⟨B, ?_⟩⟩
  rintro _ ⟨μ, -, rfl⟩
  unfold ZeroFreeHalfPlane.aevalEqRange
  by_cases h : μ ∈ windowRange p
  · rw [Set.indicator_of_mem h]; exact hB i μ
  · rw [Set.indicator_of_notMem h]; exact zero_le

variable [W.IsDense] (S : PrimePowerFiltrationSystem D)

theorem polynomialIdentityEqX {n : ℕ} (E : MixedSampleSpace → ZMod (p ^ n)) : lowDigits p n ∘ E = E := by
  funext ω
  simp [lowDigits, ZMod.natCast_zmod_val]

theorem submoduleMatrixSpanRange {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) {E : MixedSampleSpace → ZMod (p ^ n)} (hE : IsUniformLocal E) :
    IsFixedByStabilizer E (spanRange S n a E) := by
  have h := (submoduleMatrixEqSpanRange S ha le_rfl hE).1
  rwa [polynomialIdentityEqX] at h

theorem spanUnivSpanRange {n : ℕ} {a c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition (n + 1) a) (hc : MeasurableCondition (n + 1) c)
    {E₁ E₂ : MixedSampleSpace → ZMod (p ^ (n + 1))} (hE : IsUniformLocal (pairVariables E₁ E₂)) (v : OnePoint (ZMod p)) :
    ResidueGeometry.IsAsymptotic (spanUniv_4 W (n + 1) ![E₁, E₂]) (labSpanRange S (n + 1) a c E₁ E₂ v) (spanRange_20 D (n + 1) a c E₁ E₂ v) := by
  have squarefreeInProof_10 : IsUniformLocal fun ω α => ![E₁, E₂] α ω := IsUniformLocal.finTwoArrowEquivFinCasesGt hE
  have hl := (zModInfty (p := p) hE v).1
  have hp : 3 ≤ p := le_trans (by norm_num) S.seven_le
  let γ : Fin 2 → ℕ → ℝ → ℝ≥0 := ![fun i => ZeroFreeHalfPlane.aevalEqRange p (a i), fun i => ZeroFreeHalfPlane.aevalEqRange p (c i)]
  let x : Fin 2 → W.M.F := ![spanRange S (n + 1) a (onePointZMod E₁ E₂ v), spanRange S (n + 1) c (onePointZMod_2 E₁ E₂ v)]
  have hγ : ∀ α i, IsBoundedWeight p (γ α i) := by
    intro α i
    fin_cases α
    · exact indicatorMeasurableSetIoo ha i
    · exact indicatorMeasurableSetIoo hc i
  have hx : ∀ α, IsFixedByStabilizer (natDegreeNeEval (onePointZMod_32 (n + 1) v α) ![E₁, E₂]) (x α) := by
    intro α
    fin_cases α
    · simpa [x, inftyEq_4] using submoduleMatrixSpanRange S ha hl.computableGt
    · simpa [x, inftyEq_3] using submoduleMatrixSpanRange S hc hl.snd
  have valuationAlgebraMap_5 : ∀ α, ResidueGeometry.IsAsymptotic (truncEntropySum W (n + 1) (natDegreeNeEval (onePointZMod_32 (n + 1) v α) ![E₁, E₂])) (x α)
      (digitFiltration D (n + 1) (γ α) (natDegreeNeEval (onePointZMod_32 (n + 1) v α) ![E₁, E₂])) := by
    intro α
    fin_cases α
    · simpa [x, γ, inftyEq_4] using matrixGt_8 S ha hl.computableGt
    · simpa [x, γ, inftyEq_3] using matrixGt_8 S hc hl.snd
  have key := chartImpl squarefreeInProof_10 (onePointZMod_32 (n + 1) v) (isUnitInProof_22 _ v) γ hγ x hx valuationAlgebraMap_5 hp
  rw [LevelLift.spanIdentity_6, LevelLift.spanIdentity_6] at key
  simpa [x, γ, labSpanRange, lab, spanRange_20, submoduleZModEqZMod_2 (Nat.succ_pos n),
    submoduleZModEqZMod_3 (Nat.succ_pos n)] using key

end ZeroFreeHalfPlane.Cone.NatCastZmodValOnePointTheory
