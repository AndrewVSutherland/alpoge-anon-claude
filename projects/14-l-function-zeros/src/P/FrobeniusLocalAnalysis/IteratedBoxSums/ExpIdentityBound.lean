module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.MulPosCoeZero
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.LeOfNotLtEvalAddMonoidHom
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.FinrankBoundIdentity
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.PrimePowerFiltrations.LiftingModels.EqvPerm
public import P.Framework.PrimePowerFiltrations.EquivariantRules.DisjointBound

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory.IsGaloisREqTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem leRflExpIdentityGt_2 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) :
    IsUniformLocal fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => Zd F j ω) := by
  have h := F.X.matrixZModZModGt F.S.r le_rfl
  let e : ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) ≃
      ((Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) × ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N j))) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => ((p.2.2, fun j => p.1 j - LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (p.2.2 j)), p.2.1)
      invFun := fun q => (fun j => q.1.2 j + LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (q.1.1 j), q.2, q.1.1)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨⟨a, b⟩, d⟩ := q
        simp }
  have h2 : IsUniformLocal (pairVariables (fun ω => ((fun j : Fin F.S.r => F.X.U ω j), fun j : Fin F.S.r => Zd F j ω))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    ExportDependsOnTheory.submoduleIndep h e
  exact IsUniformLocal.computableGt h2

theorem powDivisibility_52 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) : E.P ^ F.r ∣ F.S.N j := by
  rw [← F.intermediateFieldIdentity_5, ← F.r_eq]
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right dvd_rfl _) _

theorem finrankBoundEqZMod_12 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) (ω : MixedSampleSpace) :
    E.finrankBound F.r (F.X.X' j) ω = (fun c => (((Zd F j ω c).val : ℕ) : ZMod (E.P ^ F.r))) +
      E.finrankBound F.r (fun ω => F.X.U ω j) ω := by
  have d := powDivisibility_52 F j
  funext c
  rw [Pi.add_apply, NatCastZmodValPropTheory.finrankBoundEqZMod, NatCastZmodValPropTheory.finrankBoundEqZMod, NatCastZmodValPropTheory.zModIdentity_70 d,
    NatCastZmodValPropTheory.zModIdentity_70 d]
  simp only [Zd, LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12, Pi.sub_apply, map_sub, map_natCast, sub_add_cancel]

theorem expIdentityBound : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    ∃ Ê : Fin F.S.r → MixedSampleSpace → expIdentity E.w.D (E.P ^ F.r),
      IsUniformLocal (fun ω => ((fun j => Ê j ω), fun j : Fin F.S.r => Zd F j ω)) ∧
        ∀ j, eventProbability (fun ω => Ê j ω ≠ E.finrankBound F.r (F.X.X' j) ω) ≤ E.sc.τ / 8 := by
  obtain ⟨c, hc⟩ := LocalResolutionData.expIdentityBound_7 (L := L)
  refine ⟨c, fun E hE F => ?_⟩
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    obtain ⟨P, hP⟩ : E.sc.ω.S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have := E.sc.ω.expLeAdd
      rw [h, Finset.sum_empty] at this
      norm_num at this
    have h7 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast E.sc.ω.naturalInProof P hP
    linarith [(E.sc.existsComputableEffectiveCase P hP).2]
  have hq : ∀ _ : Fin F.S.r, E.P ^ F.r * E.Υ ^ 2 ≤ F.S.ForAllDataFrameCondition := by
    intro _
    have h1 : (1 : ℝ) ≤ E.sc.Y ^ F.m' := one_le_pow₀ hY
    have h0 : (0 : ℝ) ≤ (E.P : ℝ) ^ F.r * (E.Υ : ℝ) ^ 2 := by positivity
    have h2 := F.arithmeticAllDegreesFormLe
    have h3 : ((E.P ^ F.r * E.Υ ^ 2 : ℕ) : ℝ) ≤ F.S.ForAllDataFrameCondition := by
      push_cast
      nlinarith
    exact_mod_cast h3
  obtain ⟨Û, hExpIdentity_117, hpr⟩ := hc E hE (ι := Fin F.S.r) (Γ := (j : Fin F.S.r) → expIdentity E.w.D (F.S.N j)) F.r
    (fun _ => F.S.ForAllDataFrameCondition) (fun j ω => F.X.U ω j) (fun ω j => Zd F j ω) (leRflExpIdentityGt_2 F) hq
  let κ : ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N j)) → Fin F.S.r → expIdentity E.w.D (E.P ^ F.r) :=
    fun z j c => (((z j c).val : ℕ) : ZMod (E.P ^ F.r))
  refine ⟨fun j ω => Û j ω + κ (fun i => Zd F i ω) j, ?_, fun j => ?_⟩
  · exact IsUniformLocal.addGt hExpIdentity_117 κ
  · refine (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun ω hω => ?_).trans ((hpr j).trans ?_)
    · intro h
      apply hω
      rw [finrankBoundEqZMod_12, ← h]
      exact add_comm _ _
    · linarith [E.sc.valuePos_2]

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqRLeTheory.IsGaloisREqTheory

end
