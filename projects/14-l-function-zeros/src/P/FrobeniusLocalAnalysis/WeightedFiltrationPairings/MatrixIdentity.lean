module

public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleExpIdentity
public import P.FrobeniusLocalAnalysis.FrameWeightProfiles.LocalResolutionDataNeZero2
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.EquivProdAssoc
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.SubmoduleMatrixGtElim
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixBound4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrixIdentity_377 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.NeZeroSubmoduleExpIdentityMLeNData, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ (w : Fin F.M → ℝ≥0) (j : Fin F.M), w ≤ 1 → w j = 0 →
      conePairing (E.S.polynomialIdentity (F.matrixInProof_23 j)) (E.S.polynomialIdentity (F.CastCharZeroIntegerData w)) ≤ (E.Z ^ k)⁻¹ ∧ -(E.Z ^ k)⁻¹ ≤ conePairing (F.matrixInProof_23 j) (F.CastCharZeroIntegerData w) := by
  intro κ k
  obtain ⟨k', c₁, hAintInProof⟩ := localResolutionDataNeZero_3 (L := L) (κ + 1) k
  obtain ⟨c₂, hInsertNotMem⟩ := localResolutionData_4 hH k'
  obtain ⟨c₃, hSubalgebraIdentity_5⟩ := residueIdentityLeTop (L := L)
  obtain ⟨c₄, hCwImpl⟩ := valuationPrimesEqPow (L := L) κ
  obtain ⟨diagonalInProof_6, hLinearIndependentGt⟩ := IsGaloisMLeNTheory.localResolutionDataNeZero_4 (L := L)
  obtain ⟨c₆, hIcoMembership_2⟩ := IsGaloisMLeNTheory.matrixBound_101 hH κ k
  refine ⟨max c₁ (max c₂ (max c₃ (max c₄ (max diagonalInProof_6 c₆)))), ?_⟩
  intro E hE F hM w j hw1 hwjImpl
  refine ⟨?_, hIcoMembership_2 E (SubringLamCondition.mono (by simp) hE) F hM w j hw1 hwjImpl⟩
  obtain ⟨elimSym_2, hCardBound_12, -, -⟩ := hSubalgebraIdentity_5 E (SubringLamCondition.mono (by simp) hE) F
  obtain ⟨hMonoInProof_11, -⟩ := hInsertNotMem E (SubringLamCondition.mono (by simp) hE) F
  obtain ⟨depCondition_7, -, sqrtLog_7⟩ := hCwImpl E (SubringLamCondition.mono (by simp) hE) F hM w hw1
  obtain ⟨Ê, hHX, hMonoInProof_7⟩ := hLinearIndependentGt E (SubringLamCondition.mono (by simp) hE) F j
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hm1 : (1 : ℝ) ≤ F.m := by exact_mod_cast F.hOneLeM
  have hrm : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have realInProof_34 : (F.m : ℝ) ≤ E.Z := F.realInProof_10
  have hcard : (Fintype.card Unit : ℝ) ≤ E.Z ^ (κ + 1) := by
    simp only [Fintype.card_unit, Nat.cast_one]
    exact one_le_pow₀ (by linarith)
  have hr3Impl : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h4 : (4 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have hPowEqLeTrans_7 : 2 * E.Z ≤ E.Z ^ 3 := by
      have : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
      rw [this]
      nlinarith
    push_cast
    linarith
  have hjuImpl : E.LocalResolutionDataCondition (fun _ : Unit => E.coeffIdentity F.X (F.elimInProof_4 j)) :=
    ExportDependsOnTheory.submoduleIndep ((elimCoeffIdentity F).2.2.1 j) (Equiv.funUnique Unit _).symm
  have key := hAintInProof E (SubringLamCondition.mono (by simp) hE) (ν := Unit) F.m (2 * F.r) (fun _ => F.c) (fun _ => F.q)
    (fun _ => E.coeffIdentity F.X (F.elimInProof_4 j)) (fun _ => Ê) (fun ω => (F.X ω, fun i : {i : Fin F.M // i ≠ j} => F.elimInProof_4 i.1 ω))
    (F.CastCharZeroIntegerData w) hcard realInProof_34 hr3Impl (fun _ => elimSym_2 F.c (by simp) F.q (by simp)) (fun _ => hMonoInProof_11)
    (fun _ => hCardBound_12 F.q (by simp)) hjuImpl hHX (fun _ => hMonoInProof_7) depCondition_7 sqrtLog_7 (IsGaloisMLeNTheory.submoduleMatrixGtElim E F w j hwjImpl)
  have hsum : E.spanUniv (fun _ : Unit => F.c) (fun _ => F.q) (fun _ => E.coeffIdentity F.X (F.elimInProof_4 j)) = F.matrixInProof_23 j := by
    simp only [spanUniv, Finset.univ_unique, spanIdentity_8, NeZeroSubmoduleExpIdentityMLeNData.matrixInProof_23]
  rw [hsum] at key
  exact key

end ArtinLSeries.LocalResolutionData

end
