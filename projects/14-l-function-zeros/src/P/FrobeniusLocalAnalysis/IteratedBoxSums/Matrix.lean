module
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NumberFieldIsGalois
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.HIIndep
public import P.GaloisReductionEstimates.LocalResidueTowers.MatrixZModZModGt
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.Framework.GaussianModelRealization.PartitionPaths.BlockCopies
public import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : LocalResolutionData L}

section hconeInProof_4

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D]

theorem injEqInProof_5 (X : RedData S D) : IsDeterminedBy (X.X 0) (pairVariables X.submoduleExpIdentity_2 X.V) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  funext c
  simp [RedData.X, RedData.posOfNeZero, RedData.T, h.1, h.2]

theorem succEq_2 (X : RedData S D) {ω ω' : MixedSampleSpace} (hPrimrecSuccEqZero_3 : X.submoduleExpIdentity_2 ω = X.submoduleExpIdentity_2 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.posOfNeZero j ω = X.posOfNeZero j ω' := by
  have haZ : ∀ j, X.posOfNeZero j ω = X.posOfNeZero j ω' := by
    intro j
    funext c
    simp only [RedData.posOfNeZero, hV, hA]
  intro j
  refine ⟨?_, haZ j⟩
  induction j with
  | zero =>
    funext c
    simp only [RedData.T, hPrimrecSuccEqZero_3]
  | succ j ih =>
    funext c
    simp only [RedData.T, ih, haZ j]

theorem succEqCoefficientNormEq (X : RedData S D) {ω ω' : MixedSampleSpace} (hPrimrecSuccEqZero_3 : X.submoduleExpIdentity_2 ω = X.submoduleExpIdentity_2 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨hT0Impl, ha0⟩ := succEq_2 X hPrimrecSuccEqZero_3 hV hA j
  obtain ⟨coefficientNormInProof, ha1Impl⟩ := succEq_2 X hPrimrecSuccEqZero_3 hV hA (j + 1)
  funext c
  simp only [RedData.X', RedData.X, hT0Impl, ha0, coefficientNormInProof, ha1Impl]

end hconeInProof_4

theorem matrixInProof_15 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    ∀ j < F.S.r, OrderDualCondition E.w.toExt {artinLSeriesLocalResolutionData_7 F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let j0Impl : Fin F.S.r := ⟨j, hj⟩
  let T : MixedSampleSpace → expIdentity E.w.D F.S.ForAllDataFrameCondition := fun ω => F.X.U ω j0Impl
  let T' : MixedSampleSpace → expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ j0Impl} → expIdentity E.w.D F.S.ForAllDataFrameCondition) :=
    fun ω => (F.X.submoduleExpIdentity_2 ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt j0Impl (fun _ : Fin F.S.r => expIdentity E.w.D F.S.ForAllDataFrameCondition)
  let e : (expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint × ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition)) ≃ (expIdentity E.w.D F.S.ForAllDataFrameCondition × (expIdentity E.w.D F.S.Ω × expIdentity E.w.D F.S.cardOnePoint ×
      ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ j0Impl} → expIdentity E.w.D F.S.ForAllDataFrameCondition))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : IsUniformLocal (pairVariables T T') := ExportDependsOnTheory.submoduleIndep F.X.valuationIdentity_2 e
  obtain ⟨-, hT', -⟩ := indepIff.1 hP
  have hU : IsUniformLocal F.X.U := by
    obtain ⟨-, hIndepIff_9, -⟩ := indepIff.1 (F.X.valuationIdentity_2 : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 (pairVariables F.X.V (pairVariables F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := indepIff.1 hIndepIff_9
    exact (indepIff.1 hAU).2.1
  have hUkImpl : ∀ k (hk : k < F.S.r), IsUniformLocal fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (iffCardSubmoduleIndep.1 hU).1 ⟨k, hk⟩
  have primeFactorsInProof_6 : ∀ k, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e k) := fun k =>
    ⟨F.hOneLeM.trans F.natAbsLeSubgroup, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F k⟩
  have hcone := (submoduleMatrixIsClosed (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → IsFixedByStabilizer T' (artinLSeriesLocalResolutionData_7 F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have hfunImpl : IsDeterminedBy (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have hNeInProof : (⟨k, hk⟩ : Fin F.S.r) ≠ j0Impl := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, hNeInProof⟩) h
      rw [artinLSeriesLocalResolutionData_7, dif_pos hk]
      exact IsFixedByStabilizer.mono (E.ℛ.fix _ (primeFactorsInProof_6 k) F.topLe (hUkImpl k hk)) hfunImpl
    · rw [artinLSeriesLocalResolutionData_7, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, IsDeterminedBy (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact succEqCoefficientNormEq F.X h.1 h.2.1 h.2.2.1 i
  have hUnfoldIdentity : IsFixedByStabilizer T' F.spanUniv_14 := by
    refine hcone.spanInProof fun i _ => hcone.smul _ _ ?_
    exact IsFixedByStabilizer.mono (submoduleMatrix_3 (hT'.1.rootSharpMordellConjecture (hX' i))) (hX' i)
  have htlImpl : IsFixedByStabilizer T' (tendstoGtCoeff F (j + 1)) := hcone.spanInProof fun i _ => hoff _ (by omega)
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h0 := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    have h1 := (indepIff.1 (indepIff.1 h0).2.1).1
    exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have hLamIdentity_42 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hfB : IsDeterminedBy (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact injEqInProof_5 F.X ω ω' (by simp only [pairVariables, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : IsFixedByStabilizer T' F.B := IsFixedByStabilizer.mono (E.ℛ.fix (F.X.X 0) hLamIdentity_42 F.topBound_2.2.2.2.2 hClosedBallMembership) hfB
  have hR : IsFixedByStabilizer T (artinLSeriesLocalResolutionData_7 F j) := by
    rw [artinLSeriesLocalResolutionData_7, dif_pos hj]
    exact E.ℛ.fix _ (primeFactorsInProof_6 j) F.topLe (hUkImpl j hj)
  refine ArtinLSeries.LamDenseIsDenseLamData.hIIndep hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ htlImpl _ (hcone.smul _ _ hUnfoldIdentity)

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory

end
