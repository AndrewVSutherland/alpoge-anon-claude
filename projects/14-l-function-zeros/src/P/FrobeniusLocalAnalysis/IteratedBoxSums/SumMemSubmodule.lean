module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.GaloisReductionEstimates.LocalResidueTowers.PolynomialIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.Framework.PrimePowerFiltrations.EquivariantRules.GeneralPosition

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArtinLSeries.LocalImpl.ZeroEmodSubEmodTheory ExportDependsOnTheory

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace FoldrNilNodupConsTheory

theorem foldrMemK {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (foldrMemK h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section RedData

variable {S : LogCondition_3} {D : Type} [Fintype D] [DecidableEq D]

theorem redDataEq (X : RedData S D) {ω ω' : MixedSampleSpace} (h0 : X.submoduleExpIdentity_2 ω = X.submoduleExpIdentity_2 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [RedData.T, h0]
  | j + 1 => by
    have ih := redDataEq X h0 h1 h2 j
    have ha : X.posOfNeZero j ω = X.posOfNeZero j ω' := by funext c; simp [RedData.posOfNeZero, h1, h2]
    funext c
    simp only [RedData.T]
    rw [ih, ha]

theorem redDataEq_2 (X : RedData S D) {ω ω' : MixedSampleSpace} (h0 : X.submoduleExpIdentity_2 ω = X.submoduleExpIdentity_2 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.posOfNeZero i ω = X.posOfNeZero i ω' := by funext c; simp [RedData.posOfNeZero, h1, h2]
    funext c
    simp only [RedData.X]
    rw [ha, redDataEq X h0 h1 h2 i]
  funext c
  simp only [RedData.X']
  rw [hX j, hX (j + 1)]

def sumMemSubmodule_2 (X : RedData S D) (k : Fin S.r) :=
  pairVariables (pairVariables X.submoduleExpIdentity_2 (pairVariables X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem valuationIdentityKeyGt (X : RedData S D) (k : Fin S.r) : IsUniformLocal (pairVariables (fun ω => X.U ω k) (sumMemSubmodule_2 X k)) := by
  have hU : IsUniformLocal (pairVariables X.submoduleExpIdentity_2 (pairVariables X.V (pairVariables X.A X.U))) := X.valuationIdentity_2
  have key := LevelLift.equivOfBijective hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have hdd : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [hdd]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem injEqGt_2 (X : RedData S D) {j k : Fin S.r} (hj : j ≠ k) : IsDeterminedBy (fun ω => X.U ω j) (sumMemSubmodule_2 X k) := by
  intro ω ω' h
  simp only [sumMemSubmodule_2, pairVariables, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem injEqInProof_7 (X : RedData S D) (k : Fin S.r) (j : ℕ) : IsDeterminedBy (X.X' j) (sumMemSubmodule_2 X k) := by
  intro ω ω' h
  simp only [sumMemSubmodule_2, pairVariables, Prod.mk.injEq] at h
  exact redDataEq_2 X h.1.1 h.1.2.1 h.1.2.2 j

theorem injEqInProof_6 (X : RedData S D) (k : Fin S.r) : IsDeterminedBy (pairVariables X.submoduleExpIdentity_2 X.V) (sumMemSubmodule_2 X k) := by
  intro ω ω' h
  simp only [sumMemSubmodule_2, pairVariables, Prod.mk.injEq] at h
  simp only [pairVariables, h.1.1, h.1.2.1]

theorem injEqGt_3 (X : RedData S D) (k : Fin S.r) : IsDeterminedBy (fun ω => X.U ω k) (pairVariables X.A X.U) := by
  intro ω ω' h
  simp only [pairVariables, Prod.mk.injEq] at h
  simp only [h.2]

end RedData

variable {E : LocalResolutionData L}

theorem valuationIdentityIndepIffEq (F : E.LocalLogConditionRLeTopLeData) :
    E.S.b F.B (E.S.isUnitIffEval ((spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂ spanUniv_18 F)) = E.S.b F.B (E.S.isUnitIffEval (spanUniv_9 F ⊞₂ F.spanUniv_14)) := by
  have hU : IsUniformLocal (pairVariables F.X.submoduleExpIdentity_2 (pairVariables F.X.V (pairVariables F.X.A F.X.U))) := F.X.valuationIdentity_2
  obtain ⟨hPrimrecSuccEqZero_3, hIndepIff_9, hIndepIff_35⟩ := indepIff.1 hU
  obtain ⟨hV, hAU, hIndepIff_41⟩ := indepIff.1 hIndepIff_9
  obtain ⟨-, hAddGt, -⟩ := indepIff.1 hAU
  have hIndepIdentity_66 : ArithmeticProofFramework.ResidueGeometry.Indep (pairVariables F.X.submoduleExpIdentity_2 F.X.V) (pairVariables F.X.A F.X.U) := (Indep.elimInProof hIndepIff_35 hIndepIff_41).1
  have hPullEqCover : ∀ j : Fin F.S.r, IsUniformLocal fun ω => F.X.U ω j :=
    ((iffCardSubmoduleIndep (E := fun j ω => F.X.U ω j)).1 hAddGt).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (hPullEqCover j).1
  have hLocEqBy_12 : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.rootSharpMordellConjecture ?_
    intro ω ω' h
    simp only [pairVariables, Prod.mk.injEq] at h
    exact redDataEq_2 F.X h.1 h.2.1 h.2.2.1 j
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h0 := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    have h1 := (indepIff.1 (indepIff.1 h0).2.1).1
    exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have primeFactorsInProof_6 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m (E.coneAckMembershipNe F.v) :=
    ⟨F.topBound_2.1, F.topBound_2.2.1, E.g, E.logBound, E.hMulLeB, F.topBound_2.2.2.2.1⟩
  have hBN : IsPolarToInvariants F.B := E.ℛ.topInProof_2 (F.X.X 0) primeFactorsInProof_6 F.topBound_2.2.2.2.2 hClosedBallMembership
  have uniformPoints_4 : IsFixedByStabilizer (pairVariables F.X.submoduleExpIdentity_2 F.X.V) F.B :=
    IsFixedByStabilizer.mono (E.ℛ.fix (F.X.X 0) primeFactorsInProof_6 F.topBound_2.2.2.2.2 hClosedBallMembership) (IsGaloisBigOperatorsTheory_2.injEqInProof_2 F.X)
  have cardInProof_126 := Ext.isClosedMatrixCondition E.w.toExt
  have hMatrixConditionIdentity_3 : SmulBoxSpanDisjointUnionRightData {x : E.w.W.M.F | IsPolarToInvariants x} := ⟨by
      have h0 := matrixCondition (W := E.w.W) (Loc.rootSharpMordellConjecture hPrimrecSuccEqZero_3.1 (Z' := fun _ : MixedSampleSpace => ()) (fun _ _ _ => rfl))
      rwa [valueEqZero_20] at h0, fun c x hx => cardInProof_126.2.2 c x hx, fun x hx y hy => cardInProof_126.2.1 x y hx hy⟩
  have hLamIdentity_31 : ∀ j : Fin F.S.r, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.hOneLeM F.natAbsLeSubgroup, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have commuteInProof_56 : ∀ j : Fin F.S.r, IsPolarToInvariants (E.ℛ.fractionRingAlgebraMap (F.e j) F.S.ForAllDataFrameCondition fun ω => F.X.U ω j) := fun j =>
    E.ℛ.topInProof_2 _ (hLamIdentity_31 j) F.topLe (hPullEqCover j)
  have injectiveAlgebraMap_26 : ∀ j : Fin F.S.r, IsFixedByStabilizer (fun ω => F.X.U ω j) (E.ℛ.fractionRingAlgebraMap (F.e j) F.S.ForAllDataFrameCondition fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (hLamIdentity_31 j) F.topLe (hPullEqCover j)
  have hMatrixConditionIdentity_26 : IsPolarToInvariants (spanUniv_9 F ⊞₂ F.spanUniv_14) :=
    hMatrixConditionIdentity_3.box _ (hMatrixConditionIdentity_3.smul _ _ (hMatrixConditionIdentity_3.spanInProof fun j _ => commuteInProof_56 j)) _
      (hMatrixConditionIdentity_3.spanInProof fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLocEqBy_12 j)))
  have : E.w.W.IsDense := Ext.isDense E.w.toExt
  have binaryPolynomialLam : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.isUnitIffEval ((spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.isUnitIffEval (spanUniv_9 F ⊞₂ F.spanUniv_14)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, boxEqTop]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, IsGaloisBigOperatorsTheory_2.valueEqZero_736, xIdentity]
        exact ih
      have pairInProof_27 := valuationIdentityKeyGt F.X k
      obtain ⟨u', hu', ihInProof_2, hRingHomIdentity_3, hkN⟩ := ArtinLSeries.LamDenseIsDenseLamData.algebraMapMemCardIdentity (h := E.w.toSubmoduleMaskElimMaskData) pairInProof_27 (F.σ k).toNNReal
      have hu : QuantitativeImpl.QuantitativeCondition E.w.toSubmoduleMaskElimMaskData ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k) :=
        ⟨(PartitionPath.F (Setoid.ker fun ω => F.X.U ω k)).dilate (F.σ k).toNNReal,
          aevalIffImpMap.scale (setoidKer (hPullEqCover k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (setoidKer (hPullEqCover k).1)⟩
      have hToNNReal_10 := (submoduleMatrixIsClosed (X := E.w.W.M.F) (sumMemSubmodule_2 F.X k)).1
      have hK : SmulBoxSpanDisjointUnionRightData {y : E.w.W.M.F | L2Filtration.PairingsCancelOnSteps ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨hkN 0 hMatrixConditionIdentity_3.zero hToNNReal_10.zero, fun c x hx => ihInProof_2.smulStep hx c,
          fun x hx y hy => ihInProof_2.stepInProof hx hy⟩
      have hToNNRealEqBy_5 : L2Filtration.PairingsCancelOnSteps ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k) u' (spanUniv_9 F ⊞₂ F.spanUniv_14) := by
        refine hK.box _ (hK.smul _ _ (hK.spanInProof fun j _ => ?_)) _ (hK.spanInProof fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact hRingHomIdentity_3 _ (injectiveAlgebraMap_26 k)
          · exact hkN _ (commuteInProof_56 j) (IsFixedByStabilizer.mono (injectiveAlgebraMap_26 j) (injEqGt_2 F.X hj))
        · exact hkN _ (hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLocEqBy_12 j)))
            (hToNNReal_10.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hLocEqBy_12 j)) (injEqInProof_7 F.X k j)))
      have hTK : L2Filtration.PairingsCancelOnSteps ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine foldrMemK hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact hkN _ (hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLU j)))
          (hToNNReal_10.smul _ _ (IsFixedByStabilizer.mono (submoduleMatrix_3 (hLU j)) (injEqGt_2 F.X hjk)))
      have hadmImpl : IsPolarToInvariants ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        foldrMemK hMatrixConditionIdentity_3 _ t fun j _ => hMatrixConditionIdentity_3.smul _ _ (matrixCondition (hLU j))
      have hxNImpl : IsPolarToInvariants ((spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        hMatrixConditionIdentity_3.box _ hMatrixConditionIdentity_26 _ hadmImpl
      have hBK : L2Filtration.PairingsCancelOnSteps ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k) u' F.B :=
        hkN _ hBN (IsFixedByStabilizer.mono uniformPoints_4 (injEqInProof_6 F.X k))
      have hIndepIdentity_110 : ArithmeticProofFramework.ResidueGeometry.Indep (pairVariables F.X.submoduleExpIdentity_2 F.X.V) fun ω => F.X.U ω k :=
        hIndepIdentity_66.mono (submoduleInjectiveSubmodule _) (injEqGt_3 F.X k)
      have hip : conePairing F.B ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [ZeroSmulMetricSpaceTheory.matrixIdentity_2, (matrixIdentity_19 hIndepIdentity_110 uniformPoints_4).2, mul_zero]
      rw [boxMidIdentityEq ((F.σ k).toNNReal • entropyFiltration E.w.W fun ω => F.X.U ω k), ← ihInProof_2.elimShiftEq hToNNRealEqBy_5 hTK,
        ArtinLSeries.LamDenseIsDenseLamData.matrixBound_7 E.S hu hu' ihInProof_2 (ihInProof_2.stepInProof hToNNRealEqBy_5 hTK) hBK hxNImpl.eNNRealLeBall hBN.eNNRealLeBall, hip, add_zero]
      exact ih
  exact binaryPolynomialLam _ (Finset.nodup_toList _)

end FoldrNilNodupConsTheory

theorem localResolutionDataBound_4 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval ((REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ F.spanUniv_14) ⊞₂ REqIsGaloisTheory_2.spanUniv_18 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (REqIsGaloisTheory_2.spanUniv_9 F ⊞₂ F.spanUniv_14)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [FoldrNilNodupConsTheory.valuationIdentityIndepIffEq F]
  have hβ := E.g.hValuePos
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2

end
