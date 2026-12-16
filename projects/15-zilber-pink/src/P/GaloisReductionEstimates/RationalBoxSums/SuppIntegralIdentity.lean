module
public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound3
public import P.GaloisReductionEstimates.RationalBoxSums.IsRatLeSuppLog
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.GaloisReductionEstimates.RationalBoxSums.LogIsRat
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DistMeasureIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.BinEntropyLogCondition

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework RadialMetricAction ArithmeticProofFramework.ResidueGeometry ZeroFreeHalfPlane.Field


namespace HundredSubsetBiUnionOfMemTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem submoduleSystem_16 {R : Type} [CommRing R] {M : SubmoduleSystem R} {𝒰 𝒱 : Set (M.Sub Unit)} (h𝒰 : 𝒰 ⊆ 𝒱) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : SubmoduleSystem.GeneratedBy 𝒰 ι S) : SubmoduleSystem.GeneratedBy 𝒱 ι S := by
  induction hS with
  | gen hU => exact .gen (h𝒰 hU)
  | bot ι => exact .bot ι
  | inf _ _ ih1 ih2 => exact .inf ih1 ih2
  | sup _ _ ih1 ih2 => exact .sup ih1 ih2
  | map t _ ih => exact .map t ih
  | comap t _ ih => exact .comap t ih

theorem existsSubToFinset (h : Ext L) {y : h.W.M.F} (hy : h.RangeStepCondition y) : ∃ I : Finset MixedAlphabetIndex, RenamingDisjointCondition I y := by
  classical
  let f : h.W.M.Sub Unit → Finset MixedAlphabetIndex := fun S =>
    if hS : h.W.IsStepGenerated S then (existsSubmoduleSystem (W := h.W) hS).choose else ∅
  refine ⟨hy.1.toFinset.biUnion f, moveIdentity_3 fun t => FiniteMassSubmoduleSystem.aMembership_7 ?_⟩
  have hw : h.W.IsStepGenerated (y.step t) := hy.2 t
  have hf : SubmoduleSystem.GeneratedBy (stepSubspacesOn PartitionPath.IsFinitelySupportedFiltration h.W.F (f (y.step t))) Unit (y.step t) := by
    simp only [f, hw, ↓reduceDIte]; exact (existsSubmoduleSystem (W := h.W) hw).choose_spec
  exact submoduleSystem_16 (moveSubset (W := h.W) (Finset.subset_biUnion_of_mem f
    (hy.1.mem_toFinset.mpr ⟨t, rfl⟩))) hf

theorem isRatLeAlgebraMap (w : PairMemDomUpperData L) {x : w.W.M.F} (hx : IsPolarToInvariants x) {R D ε' δ : ℝ}
    (hy : ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ x ≤ ε') (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ y₁, w.IsRat y₁ (w.algebraMapInProof * R) (D + w.algebraMapInProof * R * Real.log (2 * R / δ)) ∧
      dist y₁ x ≤ (w.algebraMapInProof + 1) * ε' + δ ∧ radius (polynomialIff y₁) ≤ δ := by
  obtain ⟨y₀, hyR, distInProof_13⟩ := hy
  obtain ⟨I, hI⟩ := existsSubToFinset w.toExt hyR.fin
  obtain ⟨y₁, J, -, -, hBallEqBy, lamInProof_83, hIcoEqLeRfl, -⟩ := w.algebraMapInProof_5.algebraMapInProof_18 y₀ R D δ I ∅ hyR hI hR hδ hδ1
  refine ⟨y₁, hBallEqBy, ?_, hIcoEqLeRfl⟩
  have hc : (0 : ℝ) ≤ w.algebraMapInProof := by linarith [w.algebraMapInProof_5.hundred]
  have hx0 : polynomialIff x = 0 := (ArithmeticProofFramework.ResidueGeometry.matrixConditionIffPolynomialIff x).1 hx
  have hp : radius (polynomialIff y₀) ≤ ε' := by
    have h0 := ShareDistSmulTheory.distBound_16 y₀ x
    rw [hx0, valueEqZero_8, zero_add] at h0
    exact h0.trans distInProof_13
  calc dist y₁ x ≤ dist y₁ y₀ + dist y₀ x := dist_triangle _ _ _
    _ ≤ (w.algebraMapInProof * radius (polynomialIff y₀) + δ) + ε' := add_le_add lamInProof_83 distInProof_13
    _ ≤ (w.algebraMapInProof + 1) * ε' + δ := by nlinarith [mul_le_mul_of_nonneg_left hp hc]

def suppIntegralIdentity_4 (h : SubmoduleMaskElimMaskData L) (ν : h.CharZeroInjectiveCondition) (g : renamingGroup MixedAlphabetIndex) : h.CharZeroInjectiveCondition :=
  ⟨ν.supp, fun p => (h.aevalEqValuationSubring p).shiftBoundSubtype g (ν.n p), fun p => ((h.aevalEqValuationSubring p).integralIdentity g (ν.n p).pt.2).trans (ν.integralIdentity p)⟩

theorem suppLogIdentity_5 (h : SubmoduleMaskElimMaskData L) (ν : h.CharZeroInjectiveCondition) (g : renamingGroup MixedAlphabetIndex) {y : h.W.M.F} (hy : h.RangeStepCondition y) :
    h.suppLog (suppIntegralIdentity_4 h ν g) (h.W.actFiltration g y) = h.suppLog ν y := by
  unfold SubmoduleMaskElimMaskData.suppLog
  rw [Ext.heightIdentity_2 h.toExt g hy]
  refine congrArg (h.heightImpl y - ·) (Finset.sum_congr rfl fun p _ => ?_)
  exact congrArg (h.logCard p * ·) (SubmoduleMaskElimMaskData.sumCongrEq h p g y (ν.n p))

end HundredSubsetBiUnionOfMemTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : PairMemDomUpperData L)

theorem ncardCard (hI : ValuationSubringDistCondition w.toSubmoduleMaskElimMaskData) {Γ castAddSubmodule : Type} [Fintype Γ] [Fintype castAddSubmodule] (Θ : valuationSubringInProof L → Type)
    [∀ p, Fintype (Θ p)] [∀ p, Nonempty (Θ p)] (Ps : Finset (valuationSubringInProof L))
    (castAddInProof : (MixedSampleSpace → Γ) → w.W.M.F) (hBj : Eqv castAddInProof) (castAddInProof_8 : ∀ X, IsUniformLocal X → IsPolarToInvariants (castAddInProof X))
    {R D ε' ζ δ : ℝ} (hR : 1 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hy₀ : ∀ X, IsUniformLocal X → ∃ y₀, w.IsRat y₀ R D ∧ dist y₀ (castAddInProof X) ≤ ε') (hζ : ∀ X, IsUniformLocal X → radius (castAddInProof X) ≤ ζ)
    (t : valuationSubringInProof L → (MixedSampleSpace → Γ × castAddSubmodule) → w.W.M.F) (ht : ∀ p, IsCenteredEquivariant (t p))
    (htp : ∀ p E, IsUniformLocal E → QuantitativeCondition w.toSubmoduleMaskElimMaskData (t p E))
    (r : (p : valuationSubringInProof L) → (MixedSampleSpace → Θ p) → w.W.M.F) (hr : ∀ p, Eqv (r p))
    (hr0 : ∀ p G, IsUniformLocal G → IsPolarToInvariants (r p G)) (γ ϱ : valuationSubringInProof L → ℝ)
    (hγ : ∀ p ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ p), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      γ p ≤ (w.surjectiveIffValuation p).b (castAddInProof X) ((w.surjectiveIffValuation p).isUnitIffEval (t p (pairVariables X Rx) ⊞₂ r p G)))
    (hLamBound_3 : ∀ p ∈ Ps, ∀ (X : MixedSampleSpace → Γ) (Rx : MixedSampleSpace → castAddSubmodule) (G : MixedSampleSpace → Θ p), IsUniformLocal (pairVariables (pairVariables X Rx) G) →
      radius (t p (pairVariables X Rx) ⊞₂ r p G) ≤ ϱ p ∧ radius (r p G) ≤ ϱ p)
    {N : ℕ} (hN : 1 ≤ N) (elimInProof_4 : Fin N → MixedSampleSpace → Γ) (submoduleInProof_680 : Fin N → MixedSampleSpace → castAddSubmodule)
    (hU : IsUniformLocal fun ω i => (elimInProof_4 i ω, submoduleInProof_680 i ω)) (ν : w.CharZeroInjectiveCondition) (hν : ν.supp = Ps)
    (hMem_29 : ∀ p ∈ Ps, ν.n p = (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun i => t p (pairVariables (elimInProof_4 i) (submoduleInProof_680 i)))) :
    let ε'' : ℝ := (w.algebraMapInProof + 1) * ε' + δ
    let S : ℝ := N * (w.algebraMapInProof * R + 2)
    let powLeAdd : ℝ := 2 * N * w.algebraMapInProof * S * Real.log (2 * S / δ)
    ∃ y : w.W.M.F, w.IsRat y (2 * S) (N * D + powLeAdd) ∧
      dist y (boxSum Finset.univ fun i => castAddInProof (elimInProof_4 i)) ≤ √N * ε'' + 5 * N * δ ∧
      w.suppLog ν y ≤ N * D - ∑ p ∈ Ps, w.logCard p *
        (N * (γ p - ε'' * ϱ p) - (√N * (ζ + ε'') + 32 * N ^ 2 * δ) * ϱ p) + powLeAdd := by
  intro ε'' S powLeAdd
  have hc : (100 : ℝ) ≤ w.algebraMapInProof := w.algebraMapInProof_5.hundred
  have hR₁ : 1 ≤ w.algebraMapInProof * R := by nlinarith
  have hy₁ : ∀ X, IsUniformLocal X → ∃ y₁, w.IsRat y₁ (w.algebraMapInProof * R) (D + w.algebraMapInProof * R * Real.log (2 * R / δ)) ∧
      dist y₁ (castAddInProof X) ≤ ε'' ∧ radius (polynomialIff y₁) ≤ δ :=
    fun X hX => HundredSubsetBiUnionOfMemTheory.isRatLeAlgebraMap w (castAddInProof_8 X hX) (hy₀ X hX) hR hδ hδ1
  obtain ⟨hIndepEqAlgebraicIndependent, hENNRealBound⟩ := (iffCardSubmoduleIndep (E := fun i => pairVariables (elimInProof_4 i) (submoduleInProof_680 i))).mp hU
  obtain ⟨g, I, hId, hIn⟩ := hENNRealBound.pairwiseGtDisjoint
  have hU' : IsUniformLocal fun ω i => (moveVar g (elimInProof_4 i) ω, moveVar g (submoduleInProof_680 i) ω) := hU.locInProof g
  have hMoveIdentity_4 : ∀ p ∈ Ps, (HundredSubsetBiUnionOfMemTheory.suppIntegralIdentity_4 w.toSubmoduleMaskElimMaskData ν g).n p =
      (w.surjectiveIffValuation p).isUnitIffEval (boxSum Finset.univ fun i => t p (pairVariables (moveVar g (elimInProof_4 i)) (moveVar g (submoduleInProof_680 i)))) := by
    intro p hp
    show (w.aevalEqValuationSubring p).shiftBoundSubtype g (ν.n p) = _
    rw [hMem_29 p hp, ← SubmoduleMaskElimMaskData.artinLSeriesEq, ← GaussianGeometry.arithmeticActionLeftMulMatrix, spanIdentity_2]
    congr 2
    funext i
    exact (ht p).eqv g _ (hIndepEqAlgebraicIndependent i)
  obtain ⟨y', hToExt_16, hCastAdd_6, hCastAdd_5⟩ := logIsRat w hI Θ Ps castAddInProof hBj castAddInProof_8 hR₁ hδ hδ1 hy₁ hζ t ht htp r hr hr0 γ ϱ
    hγ hLamBound_3 hN (fun i => moveVar g (elimInProof_4 i)) (fun i => moveVar g (submoduleInProof_680 i)) hU' I hIn hId (HundredSubsetBiUnionOfMemTheory.suppIntegralIdentity_4 w.toSubmoduleMaskElimMaskData ν g) hν hMoveIdentity_4
  have inlInr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hS : S = N * (w.algebraMapInProof * R + 2) := rfl
  have hRS : R ≤ S := by rw [hS]; nlinarith
  have hLogNonneg : 0 ≤ Real.log (2 * R / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have differentiableOnEqExp : Real.log (2 * R / δ) ≤ Real.log (2 * S / δ) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith) hδ.le)
  have homogeneousComponentMemMove : N * (w.algebraMapInProof * R * Real.log (2 * R / δ)) ≤ N * w.algebraMapInProof * S * Real.log (2 * S / δ) := by
    have h1 : w.algebraMapInProof * R * Real.log (2 * R / δ) ≤ w.algebraMapInProof * S * Real.log (2 * S / δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hRS (by linarith)) differentiableOnEqExp hLogNonneg (by nlinarith)
    nlinarith
  have hmgImpl : powLeAdd = 2 * (N * w.algebraMapInProof * S * Real.log (2 * S / δ)) := by
    show 2 * N * w.algebraMapInProof * S * Real.log (2 * S / δ) = _; ring
  rw [hS] at homogeneousComponentMemMove hmgImpl
  have hIsRatEqMono : w.IsRat y' (2 * S) (N * D + powLeAdd) := hToExt_16.mono le_rfl (by rw [hmgImpl]; linarith)
  refine ⟨g⁻¹ • y', by rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact hIsRatEqMono.valuationStrictBound g⁻¹, ?_, ?_⟩
  · have hB : g • boxSum Finset.univ (fun i => castAddInProof (elimInProof_4 i)) = boxSum Finset.univ fun i => castAddInProof (moveVar g (elimInProof_4 i)) := by
      rw [spanIdentity_2]
      congr 1
      funext i
      exact hBj g (elimInProof_4 i) (indepIff.mp (hIndepEqAlgebraicIndependent i)).1
    rw [← dist_smul g, smul_inv_smul, hB]
    exact hCastAdd_6
  · have hfin : w.RangeStepCondition (g⁻¹ • y') := by rw [GaussianGeometry.arithmeticActionLeftMulMatrix]; exact (hToExt_16.valuationStrictBound g⁻¹).fin
    have he := HundredSubsetBiUnionOfMemTheory.suppLogIdentity_5              w.toSubmoduleMaskElimMaskData ν g hfin
    rw [← GaussianGeometry.arithmeticActionLeftMulMatrix, smul_inv_smul]   at he
    change w.toSubmoduleMaskElimMaskData.suppLog ν (g⁻¹ • y') ≤ _
    rw [← he]
    rw [hmgImpl]
    linarith

end ZeroFreeHalfPlane.Field.QuantitativeImpl
