module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.NumberFieldIsGalois
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.SumPiEquivProdPiHm
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.FrobeniusLocalAnalysis.LowDigitEstimates.ToExtNeZero
public import P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.Matrix

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory.BoxDepthTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem topBound_8 {E : LocalResolutionData L} (F : E.LocalLogConditionRLeTopLeData) : ∀ k ≤ F.S.r, F.S.N k ≤ F.S.N 0 := by
  have hP0 : 0 < F.S.P := Nat.pos_of_ne_zero (NeZero.ne _)
  intro k
  induction k with
  | zero => intro _; exact le_rfl
  | succ k ih =>
    intro hk
    refine le_trans ?_ (ih (by omega))
    rw [LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.powIdentity_26 F.S k (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hP0 (Nat.pow_pos hP0))

theorem logBound_35 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) (k : ℕ) (hk : k ≤ F.S.r) :
    Real.log (Fintype.card (expIdentity E.w.D (F.S.N k))) ≤ E.Z ^ 8 := by
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have hP2 : (2 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.two_le
  have hNatDegreeLeN : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hOneBound_29 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hNtop : F.S.N k ≤ E.top :=
    (topBound_8 F k hk).trans ((Nat.le_mul_of_pos_right _ hOneBound_29).trans F.top_le)
  have inlInr : (0 : ℝ) < F.S.N k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (F.S.N k))
  have hcard : (Fintype.card (expIdentity E.w.D (F.S.N k)) : ℝ) = (F.S.N k : ℝ) ^ Fintype.card E.w.D := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  rw [hcard, Real.log_pow]
  have hLogBound_38 : Real.log (F.S.N k) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P := by
    rw [← Real.log_pow]
    apply Real.log_le_log inlInr
    calc (F.S.N k : ℝ) ≤ (E.top : ℝ) := by exact_mod_cast hNtop
      _ = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [LocalResolutionData.top]
  have hCardEqBy_124 : (Fintype.card E.w.D : ℝ) * Real.log E.P ≤ E.Z := by
    rw [← Real.log_pow]
    exact (Real.log_le_log (by positivity) hNatDegreeLeN).trans
      ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hLogEqLogNonneg_15 : 0 ≤ Real.log E.P := Real.log_nonneg (by linarith)
  have hPowEqPowMul_3 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ hZ1 (by norm_num)
  have hPowIdentity_69 : 2 * E.Z ^ 6 ≤ E.Z ^ 8 := by
    have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith [E.hZBound]
    have h6Impl : 0 ≤ E.Z ^ 6 := by positivity
    have : E.Z ^ 8 = E.Z ^ 6 * E.Z ^ 2 := by ring
    rw [this]
    nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N k)
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log E.P) := by gcongr
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log E.P) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by gcongr
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 8 := by linarith

theorem toExtStrictBound (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∃ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    ∀ j < F.S.r, MatrixDerivationCondition E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := ToExtBigOperatorsTheory.flat (L := L) hH
  obtain ⟨c₂, h₂⟩ := LocalResolutionData.valuationPrimesBound (L := L) 8
  refine ⟨max c₁ c₂, fun E hE F j hj => ?_⟩
  obtain ⟨𝒦, spanInProof_19, hR, -⟩ := h₁ E (hE.mono (le_max_left _ _)) F
  have hZ1 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hZBound
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z ^ 8 := by
    have : (F.S.r : ℝ) ≤ E.Z := by
      rw [F.r_eq]
      exact le_trans (by exact_mod_cast F.r_le) F.realInProof_11
    exact this.trans (le_self_pow₀ hZ1 (by norm_num))
  have hu := F.X.matrixZModZModGt F.S.r le_rfl
  have hToNNReal_14 : IsUniformLocal fun ω (i : Fin F.S.r) => F.X.X' i ω := ExportDependsOnTheory.submoduleSubmoduleHA hu
  have hUV := ExportDependsOnTheory.submoduleHASubmodule hu
  have hU : IsUniformLocal fun ω => F.X.U ω := ExportDependsOnTheory.submoduleHASubmodule hUV
  have hidx : ∀ i : Fin (F.S.r - (j + 1)), (i : ℕ) + (j + 1) < F.S.r := fun i => by
    have := i.isLt
    omega
  have ht1Impl : ∀ k : Fin F.S.r, (E.A)⁻¹ * (F.σ k).toNNReal ≤ 1 := by
    intro k
    have hσ : (F.σ k).toNNReal ≤ E.A := Real.toNNReal_le_toNNReal (F.hMulBound k)
    rcases eq_or_ne E.A 0 with h0 | h0
    · simp [h0]
    · calc (E.A)⁻¹ * (F.σ k).toNNReal ≤ (E.A)⁻¹ * E.A := by gcongr
        _ = 1 := inv_mul_cancel₀ h0
  have ht := h₂ E (hE.mono (le_max_right _ _)) (ν := Fin (F.S.r - (j + 1))) (μ := Fin F.S.r) F.m'
    (fun i => F.e ((i : ℕ) + (j + 1))) (fun _ => F.S.ForAllDataFrameCondition)
    (fun i ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)
    (fun k => expIdentity E.w.D (F.S.N k)) (fun k ω => F.X.X' k ω)
    (fun _ => 1) (fun k => (E.A)⁻¹ * (F.σ k).toNNReal)
    (by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast Nat.sub_le _ _) realInProof_42)
    (by rw [Fintype.card_fin]; exact realInProof_42)
    (fun i => ⟨le_trans F.hOneLeM F.natAbsLeSubgroup, F.hLe_17, F.realInProof_11, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F _, F.topLe⟩)
    (fun i => ((iffCardSubmoduleIndep (E := fun (i : Fin F.S.r) ω => F.X.U ω i)).1 hU).1 ⟨_, hidx i⟩)
    (fun k => ((iffCardSubmoduleIndep (E := fun (i : Fin F.S.r) ω => F.X.X' i ω)).1 hToNNReal_14).1 k)
    (fun k => logBound_35 E F k k.isLt.le) (fun _ => le_rfl) ht1Impl
  have heq : wt F j = (boxSum Finset.univ fun i : Fin (F.S.r - (j + 1)) =>
        (1 : ℝ≥0) • E.ℛ.fractionRingAlgebraMap (F.e ((i : ℕ) + (j + 1))) F.S.ForAllDataFrameCondition (fun ω => F.X.U ω ⟨(i : ℕ) + (j + 1), hidx i⟩)) ⊞₂
      boxSum Finset.univ fun k : Fin F.S.r => ((E.A)⁻¹ * (F.σ k).toNNReal) • entropyFiltration E.w.W (F.X.X' k) := by
    unfold wt tendstoGtCoeff
    congr 1
    · rw [IndepIsDenseTheory.spanIdentity_31 spanInProof_19 (fun i hi => hR _ (by omega))]
      refine IndepIsDenseTheory.spanIdentity (fun i _ => ?_)
      rw [one_smul, artinLSeriesLocalResolutionData_7, dif_pos (hidx i)]
    · rw [LocalLogConditionRLeTopLeData.spanUniv_14, IndepIsDenseTheory.spanIdentity_3]
      refine IndepIsDenseTheory.spanIdentity (fun k _ => ?_)
      rw [smul_smul]
  rw [heq]
  exact ht.1

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.ToExtBigOperatorsTheory.BoxDepthTheory

end
