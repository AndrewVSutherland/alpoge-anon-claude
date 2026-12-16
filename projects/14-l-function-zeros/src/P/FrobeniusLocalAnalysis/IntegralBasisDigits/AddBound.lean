module

public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.ExpIdentity2
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.DisjointUnion
public import P.GaloisPrimeEstimates.WitnessUpdates.SubmoduleBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory
open ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.IsGaloisNeZeroTheory.SubOneLtFloorTEqTheory ArtinLSeries.LocalResolutionData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : LocalResolutionData L)

theorem addBound_407 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, MixedSampleSpace → expIdentity E.w.D (q z)} (hX : E.LocalResolutionDataCondition X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    eventProbability (fun o => E.w.submoduleInProof_5 1 (E.w.submoduleSubfieldZMod 1 (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o) o ≠
      E.w.submoduleInProof_5 1 (X x) o + u * E.w.submoduleInProof_5 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := by linarith
  have hAlgebraMapLeT : E.w.algebraMapInProof ^ 10 ≤ E.sc.T := E.logBound.2.2.2
  have hRestrictNormalEqPowOrderOfEqOne : E.w.algebraMapInProof ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.algebraMapInProof| 1 with h | h
    · have : E.w.algebraMapInProof ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.algebraMapInProof ^ 2 = |E.w.algebraMapInProof| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.algebraMapInProof| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.algebraMapInProof ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := hAlgebraMapLeT
  set r : ℝ := E.w.algebraMapInProof ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, univSup_2 (E.w.linearIndependentMemSubmodule 1) (u * E.w.submoduleInProof_5 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold univSup_2
    refine Finset.sup_le fun i _ => ?_
    have h := ValuationSubringAlgebraicNumbersNe_2.PowAbsLoTheory.reprLeAlgebraMap_3 E.w u hu (X y o) i
    have h' : (((E.w.linearIndependentMemSubmodule 1).repr (u * E.w.submoduleInProof_5 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : IsUniformLocal (pairVariables (X x) fun o => ((fun γ : TopGoodCutEqnData x y => X γ.1 o), X y o)) := zModGt_3 hX hxy
  have hi : ArithmeticProofFramework.ResidueGeometry.Indep (X x) fun o => u * E.w.submoduleInProof_5 1 (X y) o := by
    refine AbsSubLeExpectEqSumDivCardTheory.indepInProof_2 h.pEqZero fun o o' hIsOpenIdentity => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd hIsOpenIdentity
    simp only [PairMemDomUpperData.submoduleInProof_5, h1]
  have hmainImpl := addLeCard_2 (E.w.linearIndependentMemSubmodule 1) h.computableGt hi hB
  refine le_trans (le_of_eq ?_) (hmainImpl.trans ?_)
  · rfl
  have hq1Impl : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have hq0Impl : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.algebraMapInProof ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) coefficientNormInProof
      _ = E.sc.T ^ 65 * q y := by ring
  have hPowEqOneLeMulOfOneLeOfOneLe : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ coefficientNormInProof) hq1Impl
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hAlgebraMapIdentity_9 : E.g.β⁻¹ ≤ E.sc.τ := E.logBound.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have inlInProof_57 : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.valuePos_2]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq inlInProof_57

end ArtinLSeries.IsGaloisNonemptyOfSumNeZeroTheory

end
