module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NormLeBoundedContinuousFunction
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.SpanIdentity
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.Coord
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.MatrixLePow
public import P.FrobeniusLocalAnalysis.WeightedFiltrationPairings.DistIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.TelescopingSums.DistLeAdd

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem submoduleMatrix_147 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) {Γ : Type} (Z : MixedSampleSpace → Γ) : IsFixedByStabilizer Z (0 : w.W.M.F) :=
  fun g _ => valueEqZero_4 g

private theorem matrixCondition_86 (w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L) : IsPolarToInvariants (0 : w.W.M.F) :=
  ZeroFreeHalfPlane.Field.QuantitativeImpl.ModModOfDvdNatCastModTheory.matrixCondition_3 w

private theorem matrixEqZero_133 {w : ZeroFreeHalfPlane.Field.QuantitativeImpl.PairMemDomUpperData L} (x : w.W.M.F) : conePairing (0 : w.W.M.F) x = 0 := by
  simp [conePairing, radius, dist_comm]

theorem existsLocalResolutionData_3 (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    |conePairing F.B (normLeBoundedContinuousFunction F 0) - rangeIoi_5 F.m' (E.coneAckMembershipNe F.v) (F.e 0)| ≤ E.sc.e * E.sc.T ^ 2 := by
  classical
  refine ⟨2, fun E epInProof_3 F => ?_⟩
  have hc2Impl : 2 ≤ E.matrixInProof_11 := epInProof_3.1
  have hc : 1 ≤ E.matrixInProof_11 := le_trans (by norm_num) hc2Impl
  have hm' : 1 ≤ F.m' := le_trans F.hOneLeM F.natAbsLeSubgroup
  have hdiscInProof_2 : MeasurableBddAboveCarrier.subringInProof_3 E.g F.m' (E.coneAckMembershipNe F.v) := fun τ => by
    obtain ⟨h1, h2, h3⟩ := F.topBound_2.2.2.2.1 τ
    exact ⟨⟨h1.1, h1.2.1, h1.2.2.1, fun k hk => h1.2.2.2 k (le_trans F.natAbsLeSubgroup hk)⟩, h2, h3⟩
  have addBoundCls : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (E.coneAckMembershipNe F.v) :=
    ⟨hm', F.hLe_17, E.g, E.logBound, E.hMulLeB, hdiscInProof_2⟩
  have hte : ∀ j, lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) := fun j =>
    ⟨hm', F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have hq0Impl : IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N 0) := F.adm 0 (Nat.zero_le _)
  have hClosedBallMembership : IsUniformLocal (F.X.X 0) := by
    have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
    have h1 := ((indepIff.1 h).2.1)
    have h2 := (indepIff.1 h1).1
    exact (iffCardSubmoduleIndep (E := fun (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)))).1 h2 |>.1 ⟨0, by omega⟩
  have key : conePairing F.B (normLeBoundedContinuousFunction F 0) = conePairing F.B (E.ℛ.fractionRingAlgebraMap (F.e 0) (F.S.N 0) (F.X.X 0)) := by
    rcases Nat.eq_zero_or_pos F.r with hr | hr
    · have hS : F.S.r = 0 := F.r_eq.trans hr
      have hMatrixGt_2 : normLeBoundedContinuousFunction F 0 = 0 := by
        have : IsEmpty (Fin F.S.r) := by rw [hS]; infer_instance
        simp [normLeBoundedContinuousFunction, LocalResolutionData.spanUniv, Finset.univ_eq_empty, boxSum]
      have he : F.e 0 = 0 := REqIsGaloisTheory_3.valueEqZero_328 F (by omega)
      rw [hMatrixGt_2, he, E.ℛ.zero]
    · rw [REqIsGaloisTheory_3.spanIdentity_36 F (k := 0) (kkImpl := 0) hr (Or.inl rfl)]
      set submoduleExpIdentity_4 : ∀ α : Option (REqIsGaloisTheory_3.Spec 0 F.S.r ⊕ Unit), MixedSampleSpace → expIdentity E.w.D (F.S.N (REqIsGaloisTheory_3.aIdentity 0 F.S.r α)) :=
        fun α => REqIsGaloisTheory_3.eisensteinSeriesUpperHalfPlane F 0 (REqIsGaloisTheory_3.aIdentity 0 F.S.r α) with hFDivisibility
      have hJImpl : IsUniformLocal (fun o α => submoduleExpIdentity_4 α o) := by
        have h3 := REqIsGaloisTheory_3.posGt_2 F hr
        have hp := indepIff.1 h3
        have hN := REqIsGaloisTheory_3.coordInProof_6 F hr
        have hind := hp.2.2.mono (Y' := fun ω (γ : REqIsGaloisTheory_3.Spec 0 F.S.r ⊕ Unit) => REqIsGaloisTheory_3.sizeInProof_5 F 0 γ ω)
          (ExportDependsOnTheory.submoduleInjectiveSubmodule _) (by
          intro ω ω' h
          have h1 : REqIsGaloisTheory_3.T₀ F 0 ω = REqIsGaloisTheory_3.T₀ F 0 ω' := congrArg Prod.fst h
          have h2 : F.X.X (0 + 1) ω = F.X.X (0 + 1) ω' := congrArg Prod.snd h
          funext γ
          beta_reduce
          rcases γ with (i | i) | ⟨⟩
          · exact i.elim0
          · rw [REqIsGaloisTheory_3.sizeEqAdd_2]
            exact congrFun (congrArg Prod.snd h1) i
          · rw [REqIsGaloisTheory_3.sizeEqAdd]
            exact h2)
        have pairInProof_27 := indepIff.2 ⟨hp.1, hN, hind⟩
        have h := ExportDependsOnTheory.submoduleIndep pairInProof_27
          (Equiv.piOptionEquivProd (β := fun α => expIdentity E.w.D (F.S.N (REqIsGaloisTheory_3.aIdentity 0 F.S.r α)))).symm
        convert h using 2 with ω
        funext α
        cases α with
        | none =>
          simp only [hFDivisibility, REqIsGaloisTheory_3.eisensteinSeriesUpperHalfPlane, REqIsGaloisTheory_3.aIdentity]
          rfl
        | some γ => rfl
      have hU : ∀ α, IsUniformLocal (submoduleExpIdentity_4 α) := fun α => ((iffCardSubmoduleIndep (E := submoduleExpIdentity_4)).1 hJImpl).1 α
      have hadm : ∀ α, IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N (REqIsGaloisTheory_3.aIdentity 0 F.S.r α)) := fun α =>
        F.adm _ (REqIsGaloisTheory_3.aIdentityLeCard F hr α)
      set y : ∀ α : Option (REqIsGaloisTheory_3.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        E.ℛ.fractionRingAlgebraMap (F.e (REqIsGaloisTheory_3.aIdentity 0 F.S.r α)) (F.S.N (REqIsGaloisTheory_3.aIdentity 0 F.S.r α)) (submoduleExpIdentity_4 α) with hy
      set y' : ∀ α : Option (REqIsGaloisTheory_3.Spec 0 F.S.r ⊕ Unit), E.w.W.M.F := fun α =>
        if α = none then F.B else 0 with hy'
      have hAbsNonnegIdentity_2 : submoduleExpIdentity_4 none = F.X.X 0 := by simp [hFDivisibility, REqIsGaloisTheory_3.eisensteinSeriesUpperHalfPlane, REqIsGaloisTheory_3.aIdentity]
      have hB : F.B = boxSum Finset.univ y' := by
        rw [ZeroFreeHalfPlane.spanIdentity_47 Finset.univ y' (j := none) (Finset.mem_univ _)]
        · simp [hy']
        · intro i _ hi; simp [hy', hi]
      have minpolyInProof_4 : ∀ α, IsPolarToInvariants (y α) := fun α => E.ℛ.topInProof_2 (submoduleExpIdentity_4 α) (hte _) (hadm α) (hU α)
      have nonnegativeGt : ∀ α, IsFixedByStabilizer (submoduleExpIdentity_4 α) (y α) := fun α => E.ℛ.fix (submoduleExpIdentity_4 α) (hte _) (hadm α) (hU α)
      have hBN : IsPolarToInvariants F.B := E.ℛ.topInProof_2 (F.X.X 0) addBoundCls hq0Impl hClosedBallMembership
      have uniformPoints_4 : IsFixedByStabilizer (submoduleExpIdentity_4 none) F.B := by rw [hAbsNonnegIdentity_2]; exact E.ℛ.fix (F.X.X 0) addBoundCls hq0Impl hClosedBallMembership
      have hMatrixConditionIdentity_17 : ∀ α, IsPolarToInvariants (y' α) := fun α => by
        by_cases h : α = none
        · simp only [hy', h, if_true]; exact hBN
        · simp only [hy', h, if_false]; exact matrixCondition_86 E.w
      have hSubmoduleMatrixIdentity_19 : ∀ α, IsFixedByStabilizer (submoduleExpIdentity_4 α) (y' α) := fun α => by
        by_cases h : α = none
        · subst h; simp only [hy', if_true]; exact uniformPoints_4
        · simp only [hy', h, if_false]; exact submoduleMatrix_147 E.w _
      have hsum := ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixIdentity_40 hJImpl y' y hMatrixConditionIdentity_17 minpolyInProof_4 hSubmoduleMatrixIdentity_19 nonnegativeGt
      have hSpanGt : (boxSum Finset.univ fun α : Option (REqIsGaloisTheory_3.Spec 0 F.S.r ⊕ Unit) =>
          E.ℛ.fractionRingAlgebraMap (F.e (REqIsGaloisTheory_3.aIdentity 0 F.S.r α)) (F.S.N (REqIsGaloisTheory_3.aIdentity 0 F.S.r α))
            (REqIsGaloisTheory_3.eisensteinSeriesUpperHalfPlane F 0 (REqIsGaloisTheory_3.aIdentity 0 F.S.r α))) = boxSum Finset.univ y := rfl
      rw [hSpanGt]
      conv_lhs => rw [hB]
      rw [hsum, Fintype.sum_option]
      have hrestImpl : ∑ a : REqIsGaloisTheory_3.Spec 0 F.S.r ⊕ Unit, conePairing (y' (some a)) (y (some a)) = 0 := by
        apply Finset.sum_eq_zero
        intro a _
        simp only [hy', Option.some_ne_none, if_false]
        exact matrixEqZero_133 _
      rw [hrestImpl, add_zero]
      simp only [hy', if_true, hy]
      rw [hAbsNonnegIdentity_2]
      rfl
  rw [key]
  exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.matrixLePow (R := E.ℛ) hc hc2Impl addBoundCls (hte 0) hq0Impl hClosedBallMembership

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory.IsGaloisPiOptionEquivProdTheory

end
