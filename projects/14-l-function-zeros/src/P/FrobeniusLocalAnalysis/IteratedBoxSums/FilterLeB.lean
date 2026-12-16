module

public import P.FrobeniusLocalAnalysis.IteratedBoxSums.ToNNRealUniv
public import P.FrobeniusLocalAnalysis.MixedRadixResidues.PowEqLog
public import P.FrobeniusLocalAnalysis.IteratedBoxSums.LogPos
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqToNNRealPosTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace REqToNNRealPosTheory_2

variable {E : LocalResolutionData L}

theorem spanLeCard (x y : E.w.W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by
  have h := distBound x y (0 : E.w.W.M.F) 0
  have h0 : (0 : E.w.W.M.F) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem foldrLeSum (M : ℝ) : ∀ l : List E.w.W.M.F, (∀ x ∈ l, radius x ≤ M) →
    radius (l.foldr (· ⊞₂ ·) 0) ≤ l.length * M
  | [], _ => by
    show dist (0 : E.w.W.M.F) 0 ≤ ((0 : ℕ) : ℝ) * M
    simp
  | x :: l, h => by
    have h1 := h x (by simp)
    have h2 := foldrLeSum M l (fun y hy => h y (by simp [hy]))
    have h3 := spanLeCard (E := E) x (l.foldr (· ⊞₂ ·) 0)
    simp only [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

theorem spanLeCard_3 {σ : Type} (s : Finset σ) (u : σ → E.w.W.M.F) (M : ℝ) (h : ∀ i ∈ s, radius (u i) ≤ M) :
    radius (boxSum s u) ≤ s.card * M := by
  have h1 := foldrLeSum (E := E) M (s.toList.map u) (by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
    exact h i (Finset.mem_toList.1 hi))
  rw [List.length_map, Finset.length_toList] at h1
  exact h1

theorem zeroLeComputableGt (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal (F.X.X 0) := by
  have h := F.X.matrixZModZModGt 0 (Nat.zero_le _)
  have h1 := IsUniformLocal.computableGt (IsUniformLocal.snd h)
  exact (iffCardSubmoduleIndep.1 h1).1 ⟨0, by omega⟩

theorem lamSubmoduleInd (F : E.LocalLogConditionRLeTopLeData) : IsUniformLocal fun ω (j : Fin F.S.r) => (Zd F j ω, F.X.U ω j) := by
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

theorem logBound_221 (E : LocalResolutionData L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) :
    Real.log (Fintype.card (expIdentity E.w.D q)) ≤ E.Z ^ 8 := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hcard : (Fintype.card (expIdentity E.w.D q) : ℝ) = (q : ℝ) ^ Fintype.card E.w.D := by
    simp [expIdentity, Fintype.card_pi, ZMod.card]
  have ncardInProof_6 : (5 : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) := by exact_mod_cast E.mBound
  have hLogLeS : 0 ≤ Real.log ((E.p.1.P : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hCardEqBy_90 : (Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ 2 * E.Z ^ 5 := by
    have := Nat.ceil_lt_add_one (pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 5)
    have h1 : (1 : ℝ) ≤ E.Z ^ 5 := one_le_pow₀ hZ1
    linarith
  have htopc : ((E.top : ℕ) : ℝ) = ((E.p.1.P : ℕ) : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by
    simp [LocalResolutionData.top]
  have hqt : (q : ℝ) ≤ ((E.top : ℕ) : ℝ) := by exact_mod_cast hq
  have hlq : Real.log q ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ) := by
    rw [← Real.log_pow, ← htopc]; exact Real.log_le_log hq0Impl hqt
  rw [hcard, Real.log_pow]
  have hd0Impl : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h2 : (2 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  calc (Fintype.card E.w.D : ℝ) * Real.log q
      ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hlq hd0Impl
    _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log ((E.p.1.P : ℕ) : ℝ)) := by ring
    _ ≤ 2 * E.Z ^ 5 * E.Z :=
        mul_le_mul hceil (hCardEqBy_90.trans hCardEqBy_3) (mul_nonneg hd0Impl hLogLeS) (by positivity)
    _ ≤ E.Z ^ 2 * E.Z ^ 5 * E.Z := by gcongr
    _ = E.Z ^ 8 := by ring

theorem sqrtBound_7 (E : LocalResolutionData L) (q : ℕ) [NeZero q] (hq : q ≤ E.top) (V : MixedSampleSpace → expIdentity E.w.D q)
    (hV : IsUniformLocal V) : radius (entropyFiltration E.w.W V) ≤ E.Z ^ 4 := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have h := LocalResolutionData.powEqLog E V hV
  have h2 : radius (entropyFiltration E.w.W V) ^ 2 ≤ (E.Z ^ 4) ^ 2 := by
    rw [h, ← pow_mul]; exact logBound_221 E q hq
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 h2

theorem spanLePow_3 (E : LocalResolutionData L) (F : E.LocalLogConditionRLeTopLeData) (q : Fin F.S.r → ℕ) [∀ j, NeZero (q j)]
    (hq : ∀ j, q j ≤ E.top) (V : ∀ j, MixedSampleSpace → expIdentity E.w.D (q j)) (hV : ∀ j, IsUniformLocal (V j)) :
    radius (E.A⁻¹ • boxSum Finset.univ fun j : Fin F.S.r => (F.σ j).toNNReal • entropyFiltration E.w.W (V j)) ≤ E.Z ^ 5 := by
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have filterInProof_54 : 0 < E.g.β := E.g.hValuePos
  have hA0Impl : E.A ≠ 0 := by
    unfold LocalResolutionData.A; exact (Real.toNNReal_pos.2 (mul_pos filterInProof_54 hZ0)).ne'
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.realInProof_11
  rw [ZeroFreeHalfPlane.spanIdentity_3]
  have htermImpl : ∀ j ∈ (Finset.univ : Finset (Fin F.S.r)),
      radius (E.A⁻¹ • ((F.σ j).toNNReal • entropyFiltration E.w.W (V j))) ≤ E.Z ^ 4 := by
    intro j _
    have hle : (F.σ j).toNNReal ≤ E.A := by
      unfold LocalResolutionData.A; exact Real.toNNReal_le_toNNReal (F.hMulBound j)
    have h1 : E.A⁻¹ * (F.σ j).toNNReal ≤ 1 :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (inv_mul_cancel₀ hA0Impl).le
    have h1Impl : ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast h1
    rw [smul_smul, RadialMetricAction.valuationIdentity_3]
    have hF := sqrtBound_7 E (q j) (hq j) (V j) (hV j)
    calc ((E.A⁻¹ * (F.σ j).toNNReal : ℝ≥0) : ℝ) * radius (entropyFiltration E.w.W (V j)) ≤ 1 * E.Z ^ 4 :=
          mul_le_mul h1Impl hF dist_nonneg zero_le_one
      _ = E.Z ^ 4 := one_mul _
  have h := spanLeCard_3 Finset.univ _ (E.Z ^ 4) htermImpl
  rw [Finset.card_univ, Fintype.card_fin] at h
  calc _ ≤ (F.S.r : ℝ) * E.Z ^ 4 := h
    _ ≤ E.Z * E.Z ^ 4 := by gcongr
    _ = E.Z ^ 5 := by ring

end REqToNNRealPosTheory_2

open REqToNNRealPosTheory_2 in
theorem filterLeB : ∃ κ c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c → ∀ F : E.LocalLogConditionRLeTopLeData,
    radius F.B ≤ E.Z ^ κ ∧
      radius (E.spanUniv (fun j : Fin F.S.r => F.e j) (fun _ => F.S.ForAllDataFrameCondition) (fun j ω => F.X.U ω j) ⊞₂
        E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_12 F) ≤ E.Z ^ κ ∧
      radius (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F) ≤ E.Z ^ κ := by
  obtain ⟨c₂, h₂⟩ := LocalResolutionData.powBoundInProof_44 (L := L)
  obtain ⟨c₃, h₃⟩ := LocalResolutionData.powBoundInProof_42 (L := L) 1
  refine ⟨10, c₂ + c₃, ?_⟩
  intro E hE F
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have realInProof_42 : (F.S.r : ℝ) ≤ E.Z := by rw [F.r_eq]; exact (Nat.cast_le.2 F.r_le).trans F.realInProof_11
  have hUBound_4 := lamSubmoduleInd F
  have hIndepEqAlgebraicIndependent : ∀ i : Fin F.S.r, IsUniformLocal fun ω => (Zd F i ω, F.X.U ω i) := fun i => (iffCardSubmoduleIndep.1 hUBound_4).1 i
  have hOneLeIffNeZeroIdentity : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
  have hNtop : ∀ j, j ≤ F.r → F.S.N j ≤ E.top := by
    intro j hj
    rcases (F.side j hj).2.2 with h | h
    · exact (Nat.le_mul_of_pos_right _ hOneLeIffNeZeroIdentity).trans h
    · exact h.le
  have hTopIdentity_34 : F.S.ForAllDataFrameCondition ≤ E.top :=
    ((Nat.le_mul_of_pos_left _ hOneLeIffNeZeroIdentity).trans F.monotoneLe).trans (hNtop F.r le_rfl)
  have hPowBound_108 : E.Z ≤ E.Z ^ 10 := le_self_pow₀ hZ1 (by norm_num)
  have hPowEqPowLePowRight_6 : E.Z ^ 5 ≤ E.Z ^ 10 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hB := h₂ E (hE.mono (by omega)) F.m (F.S.N 0) (E.coneAckMembershipNe F.v) (F.X.X 0) F.topBound_2 (zeroLeComputableGt F)
  have hnB : radius F.B ≤ E.Z := (pow_le_pow_iff_left₀ dist_nonneg hZ0.le two_ne_zero).1 hB
  have hS := h₃ E (hE.mono (by omega)) F.m' (fun j : Fin F.S.r => F.e j) (fun _ => F.S.ForAllDataFrameCondition)
    (fun j ω => F.X.U ω j) (by rw [Fintype.card_fin, pow_one]; exact realInProof_42)
    (fun j => ⟨F.hOneLeM.trans F.natAbsLeSubgroup, F.hLe_17, F.realInProof_11, REqIsGaloisTheory.REqIsGaloisTheory_3.subringInProof_47 F j, F.topLe⟩)
    (fun j => IsUniformLocal.snd (hIndepEqAlgebraicIndependent j))
  have hArithmeticActionIdentity : radius (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_12 F) ≤ E.Z ^ 5 :=
    spanLePow_3 E F (fun j => F.S.N j)
      (fun j => hNtop j (by have := j.isLt; have := F.r_eq; omega)) (Zd F) (fun j => IsUniformLocal.computableGt (hIndepEqAlgebraicIndependent j))
  have integerInProof_30 : radius (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_18 F) ≤ E.Z ^ 5 :=
    spanLePow_3 E F (fun _ => F.S.ForAllDataFrameCondition) (fun _ => hTopIdentity_34) (fun j ω => F.X.U ω j)
      (fun j => IsUniformLocal.snd (hIndepEqAlgebraicIndependent j))
  refine ⟨hnB.trans hPowBound_108, ?_, integerInProof_30.trans hPowEqPowLePowRight_6⟩
  have h := spanLeCard (E := E) (E.spanUniv (fun j : Fin F.S.r => F.e j) (fun _ => F.S.ForAllDataFrameCondition) (fun j ω => F.X.U ω j))
    (E.A⁻¹ • REqIsGaloisTheory_2.spanUniv_12 F)
  have memComplSingletonIff_5 : E.Z ^ (1 + 1) ≤ E.Z ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
  have h2 : (2 : ℝ) ≤ E.Z ^ 5 := by linarith [le_self_pow₀ hZ1 (by norm_num : (5 : ℕ) ≠ 0)]
  have h6Impl : 2 * E.Z ^ 5 ≤ E.Z ^ 10 := by
    calc 2 * E.Z ^ 5 ≤ E.Z ^ 5 * E.Z ^ 5 := by gcongr
      _ = E.Z ^ 10 := by ring
  linarith

end ArtinLSeries.LocalResolutionData.REqIsGaloisTheory_2.REqToNNRealPosTheory

end
