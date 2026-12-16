module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.DistLePow3
public import P.FrobeniusLocalAnalysis.IntegralBasisDigits.LeOfNotLtEvalAddMonoidHom
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Reindex

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ResNeZeroTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section RedData

variable {E : LocalResolutionData L}

theorem localIdentity_2 (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r) (ω : MixedSampleSpace) :
    F.X.X' j ω = Zd F j ω + LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (F.X.U ω j) := by
  unfold Zd
  exact (sub_add_cancel _ _).symm

theorem computableGtLeRflGt (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => F.X.X' j ω :=
  IsUniformLocal.computableGt (F.X.matrixZModZModGt F.S.r le_rfl)

theorem leRflExpIdentityGt (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j) := by
  have h := F.X.matrixZModZModGt F.S.r le_rfl
  let e : ((i : Fin F.S.r) → expIdentity E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → expIdentity E.w.D F.S.ForAllDataFrameCondition) ≃
      ((j : Fin F.S.r) → expIdentity E.w.D (F.S.N j) × expIdentity E.w.D F.S.ForAllDataFrameCondition) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → expIdentity E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : IsUniformLocal (pairVariables (fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    ExportDependsOnTheory.submoduleIndep h e
  exact IsUniformLocal.computableGt h2

theorem addBound_648 (F : E.LocalLogConditionRLeTopLeData) (j : ℕ) : ∀ k : ℕ, j + k ≤ F.S.r → F.S.N (j + k) ≤ F.S.N j := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := F.S.powIdentity_26 (j + k) (by omega)
    have hNeInProof : F.S.N (j + k) ≠ 0 := NeZero.ne _
    have hP : 0 < F.S.P * F.S.P ^ F.S.υ := by
      rcases Nat.eq_zero_or_pos (F.S.P * F.S.P ^ F.S.υ) with h | h
      · rw [h2, h, zero_mul] at hNeInProof
        exact absurd rfl hNeInProof
      · exact h
    have h3 : F.S.N (j + k + 1) ≤ F.S.N (j + k) := by
      rw [h2]
      exact Nat.le_mul_of_pos_left _ hP
    rw [← add_assoc]
    exact le_trans h3 h1

end RedData

theorem distLePow_43 : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ (F : E.LocalLogConditionRLeTopLeData) (j : Fin F.S.r),
    dist (E.ℛ.fractionRingAlgebraMap (F.e j) (F.S.N j) (F.X.X' j) ⊞₂ (F.σ j / E.A).toNNReal • entropyFiltration E.w.W (Zd F j))
      (E.ℛ.fractionRingAlgebraMap (F.e j) F.S.ForAllDataFrameCondition (fun ω => F.X.U ω j) ⊞₂ (F.σ j / E.A).toNNReal • entropyFiltration E.w.W (Zd F j)) ≤
      3 * (E.sc.e * E.sc.T ^ 2) := by
  obtain ⟨c₁, h₁⟩ := mulLeSubmodule_3 (L := L)
  refine ⟨c₁ + 10, ?_⟩
  intro E hE F j
  have hCoeffMemExpBound : E.SubringLamCondition c₁ := hE.mono (by omega)
  obtain ⟨hcR, -, -⟩ := hE
  have hr := F.r_eq
  have hj := j.isLt
  have coefficientNormInProof : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.tEqLeSelfPowLe
  have hZ0 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.hZBound
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [LocalResolutionData.A, Real.coe_toNNReal _ (mul_nonneg filterInProof_54.le hZ0.le)]
  have hA0Impl : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hc1 : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hcR
  have hm1 : 1 ≤ F.m' := F.hOneLeM.trans F.natAbsLeSubgroup
  have initInProof_2 : lamInProof E.w E.sc E.matrixInProof_11 E.B F.m' (F.e j) :=
    ⟨hm1, F.hLe_17, E.g, E.logBound, E.hMulLeB, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j⟩
  have hAdm : IntegralIdentityLogCondition E.w E.sc F.m' (F.S.N j) := F.adm j (by omega)
  have hIndepEqAlgebraicIndependent : IsUniformLocal fun ω => (Zd F j ω, F.X.U ω j) :=
    (iffCardSubmoduleIndep.1 (leRflExpIdentityGt F)).1 j
  have hCardEqCardLeUniv_2 : IsUniformLocal (Zd F j) := IsUniformLocal.computableGt hIndepEqAlgebraicIndependent
  have hXZ : IsUniformLocal (pairVariables (fun ω => F.X.U ω j) (Zd F j)) :=
    ExportDependsOnTheory.submoduleIndep hIndepEqAlgebraicIndependent (Equiv.prodComm _ _)
  have hX' : IsUniformLocal (F.X.X' j) := (iffCardSubmoduleIndep.1 (computableGtLeRflGt F)).1 j
  have hH : H (Zd F j) ≤ E.sc.T ^ 2 := by
    rw [IsUniformLocal.H hCardEqCardLeUniv_2]
    have hcard : Real.log (Fintype.card (expIdentity E.w.D (F.S.N j))) =
        (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j) := by
      have : (Fintype.card (expIdentity E.w.D (F.S.N j)) : ℝ) = ((F.S.N j : ℕ) : ℝ) ^ Fintype.card E.w.D := by
        simp [expIdentity, Fintype.card_pi, ZMod.card]
      rw [this, Real.log_pow]
    rw [hcard]
    exact hAdm.2.trans (le_self_pow₀ coefficientNormInProof (by norm_num))
  have hasImpl : ∀ τ k μ, F.e j τ k μ ≤ (F.σ j / E.A).toNNReal := by
    intro τ k μ
    simp only [LocalLogConditionRLeTopLeData.e, toNNRealFramePre]
    split_ifs
    · have hind : (E.framePre_2 F.i).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := by
        unfold Set.indicator
        split_ifs <;> simp
      calc (F.α (k + j) / (E.A : ℝ)).toNNReal * (E.framePre_2 F.i).indicator 1 μ
          ≤ (F.α (k + j) / (E.A : ℝ)).toNNReal * 1 := mul_le_mul_of_nonneg_left hind (by positivity)
        _ = (F.α (k + j) / (E.A : ℝ)).toNNReal := mul_one _
        _ ≤ (F.σ j / E.A).toNNReal := Real.toNNReal_le_toNNReal
            (div_le_div_of_nonneg_right ((F.oneBound_32 _).trans (F.antitoneInProof (Nat.le_add_left _ _))) hA0Impl.le)
    · positivity
  have hs : (F.σ j / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one, div_le_one hA0Impl, hA]
    exact F.hMulBound j
  have hNUImpl : F.S.ForAllDataFrameCondition * E.Υ ≤ F.S.N j := by
    have h1 := addBound_648 F j (F.S.r - j) (by omega)
    rw [show (j : ℕ) + (F.S.r - j) = F.S.r by omega] at h1
    have h2 := F.monotoneLe
    rw [← hr] at h2
    rw [mul_comm]
    exact le_trans h2 h1
  have hw := (h₁ E hCoeffMemExpBound 0 (F.S.N j) F.S.ForAllDataFrameCondition (Zd F j) (fun ω => F.X.U ω j) hIndepEqAlgebraicIndependent hNUImpl).1
  have hc : E.coeffIdentity (Zd F j) (fun ω => F.X.U ω j) = F.X.X' j := by
    funext ω
    rw [localIdentity_2 F j ω]
    rfl
  rw [hc] at hw
  have logHeightLeFinrank : (fun o => E.w.submoduleInProof_5 1 (F.X.X' j) o ≠
        1 * E.w.submoduleInProof_5 1 (fun ω => F.X.U ω j) o + lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Zd F j o)) =
      (fun o => E.w.submoduleInProof_5 1 (F.X.X' j) o ≠ E.w.submoduleInProof_5 1 (Zd F j) o + E.w.submoduleInProof_5 1 (fun ω => F.X.U ω j) o) := by
    funext o
    rw [one_mul, add_comm]
  have hpr : eventProbability (fun o => E.w.submoduleInProof_5 1 (F.X.X' j) o ≠
      1 * E.w.submoduleInProof_5 1 (fun ω => F.X.U ω j) o + lieLeNorm (E.w.linearIndependentMemSubmodule 1) (Zd F j o)) ≤ E.sc.τ / 8 := by
    rw [logHeightLeFinrank]
    linarith [E.sc.valuePos_2]
  exact ArtinLSeries.QuantitativeNeZeroSubmoduleDepthData.distLePow_28 E.ℛ hc1 initInProof_2 F.topLe hAdm hXZ hX' hH hasImpl hs 1 (Or.inl rfl)
    (lieLeNorm (E.w.linearIndependentMemSubmodule 1)) hpr

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ResNeZeroTheory

end
