module

public import P.GaloisReductionEstimates.LocalResidueTowers.ToNNReal
public import P.GaloisReductionEstimates.LocalResidueTowers.DistIdentity
public import P.GaloisReductionEstimates.EquivariantFamilies.YIdentity
public import P.GaloisPrimeEstimates.TelescopingSums.PowBound
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.MvPolynomialLog2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction IsCompleteCAT0 ZeroFreeHalfPlane ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace REqDivLtIffLtMulTheory

theorem xEqY_95 {D : Type} [Fintype D] [DecidableEq D] {P M N : ℕ} [NeZero N] (hN : N = P * M)
    {x y : expIdentity D N} (h1 : LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 P x = LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12 P y)
    (h2 : LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq P M x = LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq P M y) : x = y := by
  funext c
  have e1 := congrFun h1 c
  have e2 := congrFun h2 c
  simp only [LocalImpl.ZeroEmodSubEmodTheory.expIdentity_12, LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq] at e1 e2
  rw [ZMod.natCast_eq_natCast_iff'] at e1 e2
  have inlInr : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hP : 0 < P := by
    rcases Nat.eq_zero_or_pos P with h | h
    · rw [h, zero_mul] at hN; omega
    · exact h
  have hx : (x c).val < M * P := by rw [mul_comm, ← hN]; exact (x c).val_lt
  have hy : (y c).val < M * P := by rw [mul_comm, ← hN]; exact (y c).val_lt
  have qx : (x c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hx
  have qy : (y c).val / P < M := (Nat.div_lt_iff_lt_mul hP).2 hy
  rw [Nat.mod_eq_of_lt qx, Nat.mod_eq_of_lt qy] at e2
  apply ZMod.val_injective
  rw [← Nat.div_add_mod (x c).val P, ← Nat.div_add_mod (y c).val P, e1, e2]

theorem unfoldSetoidEq (E : LocalResolutionData L) {Γ Δ : Type} (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') : entropyFiltration E.w.W Z = entropyFiltration E.w.W Z' := by
  unfold entropyFiltration
  congr 2
  exact Setoid.ext fun ω ω' => h ω ω'

theorem distBound_60 {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (boxSum s u) (boxSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold boxSum
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (distBound _ _ _ _).trans (add_le_add le_rfl ih)

theorem distLeMul_93 (E : LocalResolutionData L) {S : LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3}
    (X : LocalImpl.ZeroEmodSubEmodTheory.RedData S E.w.D) {j : ℕ} (hj : j < S.r) {τ T : ℝ}
    (hτ : 2 * (Fintype.card E.w.D : ℝ) * S.Ω / S.N (j + 1) ≤ τ) (hτ2 : τ ≤ 1 / 2)
    (hT : Real.log (Fintype.card (expIdentity E.w.D S.P × expIdentity E.w.D (S.AlgSpanBoundCondition j))) ≤ T) :
    dist (entropyFiltration E.w.W (X.X' j)) (entropyFiltration E.w.W fun ω => (X.δ j ω, X.H j ω)) ≤ 2 * ZeroFreeHalfPlane.binEntropyBound τ T := by
  have hsplit : entropyFiltration E.w.W (X.X' j) =
      entropyFiltration E.w.W fun ω => (X.δ j ω, LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (X.X' j ω)) := by
    apply unfoldSetoidEq E
    intro ω ω'
    beta_reduce
    rw [← X.expIdentityIdentity_7 j ω, ← X.expIdentityIdentity_7 j ω']
    constructor
    · intro e
      rw [e]
    · intro e
      exact xEqY_95 (S.mulIdentity_180 j) (Prod.mk.inj e).1 (Prod.mk.inj e).2
  have hLocEqBy_12 : Loc (X.X' j) := by
    refine (X.matrixZModZModGt (j + 1) (by omega)).1.rootSharpMordellConjecture ?_
    intro ω ω' e
    have h := congrArg (fun t => t.1 ⟨j, by omega⟩) e
    simpa using h
  have hLogDerivIdealSheafIterateLePow : Loc fun ω => (X.δ j ω, LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (X.X' j ω)) := by
    refine hLocEqBy_12.rootSharpMordellConjecture ?_
    intro ω ω' e
    beta_reduce
    rw [← X.expIdentityIdentity_7 j ω, ← X.expIdentityIdentity_7 j ω', e]
  have hLocEqBy_15 : Loc fun ω => (X.V ω, X.A ω) := by
    refine X.valuationIdentity_2.1.rootSharpMordellConjecture ?_
    intro ω ω' e
    simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.2.1, e.2.2.1⟩
  have logDiscr_22 : Loc (X.H j) := by
    refine (hLocEqBy_15.rootSharpMordellConjecture X.redDataGt).rootSharpMordellConjecture ?_
    intro ω ω' e
    exact congrFun e ⟨j, hj⟩
  have hLocEqBy_13 : Loc (X.δ j) := by
    refine hLocEqBy_12.rootSharpMordellConjecture ?_
    intro ω ω' e
    rw [← X.expIdentityIdentity_7 j ω, ← X.expIdentityIdentity_7 j ω', e]
  have hBaseVariants : Loc fun ω => (X.δ j ω, X.H j ω) := hLocEqBy_13.evalEqZero logDiscr_22
  have hpr : eventProbability (fun ω => (X.δ j ω, LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (X.X' j ω)) ≠
      (X.δ j ω, X.H j ω)) ≤ τ := by
    have he : (fun ω => (X.δ j ω, LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (X.X' j ω)) ≠
        (X.δ j ω, X.H j ω)) = fun ω => LocalImpl.ZeroEmodSubEmodTheory.mapDivAlgebraMapEq S.P (S.AlgSpanBoundCondition j) (X.X' j ω) ≠ X.H j ω := by
      funext ω
      simp only [ne_eq, Prod.mk.injEq, true_and]
    rw [he]
    exact (X.cardBound_109 j hj).trans hτ
  rw [hsplit]
  exact distLeMul_3 E.w.W hLogDerivIdealSheafIterateLePow hBaseVariants hpr hτ2 hT

end REqDivLtIffLtMulTheory

open REqDivLtIffLtMulTheory in
theorem binEntropyBound (hH : QuantitativeImpl.NeZeroMeasurableConditionCondition L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : LocalResolutionData L, E.SubringLamCondition c →
    ∀ F : E.LocalLogConditionRLeTopLeData, E.NeZeroSubmoduleCondition F.m F.r (E.Z ^ k')⁻¹ (E.coneAckMembershipNe F.v) →
      E.S.b F.B (E.S.isUnitIffEval F.spanUniv_14) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.isUnitIffEval (spanUniv_19 F)) := by
  intro k
  obtain ⟨c₀, hc₀⟩ := IsGaloisLtOfLtOfLeTheory.EvalAddMonoidHomProdMapTheory.distIdentity_78 (L := L)
  refine ⟨0, c₀ + 10 * k + 51, ?_⟩
  intro E hE F _
  have hZImpl : (100 : ℝ) ≤ E.Z := E.hZBound
  have hZ0 : (0 : ℝ) < E.Z := by linarith
  have hZ1 : (1 : ℝ) ≤ E.Z := by linarith
  have hβ : 0 < E.g.β := E.g.hValuePos
  have hB : radius F.B ≤ E.Z := (hc₀ E (hE.mono (by omega)) F).2.1
  have hTBound_2 : (100 : ℝ) ≤ E.sc.T := E.sc.tEqLeSelfPowLe
  have hcR : 1 ≤ E.matrixInProof_11 := le_trans (by omega) hE.1
  have logInProof_149 : E.sc.T ^ E.matrixInProof_11 ≤ E.g.β := E.logBound.1.2.2.2.1
  have hMatrixEqLogBound : (E.g.β * E.sc.T) ^ E.matrixInProof_11 ≤ E.sc.lo := E.logBound.1.2.2.2.2.1
  have hAddBound_15 : 1 ≤ E.g.β := le_trans (one_le_pow₀ (by linarith)) logInProof_149
  have hPowBound_72 : E.sc.T ≤ E.g.β * E.sc.T := by nlinarith
  have hlo : E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.lo :=
    calc E.Z ^ (c₀ + 10 * k + 51) ≤ E.sc.T := hE.2.1
      _ ≤ E.g.β * E.sc.T := hPowBound_72
      _ ≤ (E.g.β * E.sc.T) ^ E.matrixInProof_11 := le_self_pow₀ (by nlinarith) (by omega)
      _ ≤ E.sc.lo := hMatrixEqLogBound
  have hOneBound_29 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    unfold LocalResolutionData.Υ LocalResolutionData.P
    push_cast
    exact E.hPowBound_9
  have hPowEqPowLePowRight_11 : 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ (E.Υ : ℝ) ^ 2 :=
    calc 2 * E.Z * (E.Z ^ (k + 5)) ^ 40 ≤ E.Z * E.Z * (E.Z ^ (k + 5)) ^ 40 := by
          gcongr; linarith
      _ = E.Z ^ (40 * k + 202) := by ring
      _ ≤ E.Z ^ (4 * (c₀ + 10 * k + 51)) := pow_le_pow_right₀ hZ1 (by omega)
      _ = ((E.Z ^ (c₀ + 10 * k + 51)) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := by gcongr
      _ ≤ (E.Υ : ℝ) ^ 2 := by gcongr
  have ncardInProof_6 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.mBound
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have h2 : (Fintype.card E.w.D : ℝ) < 2 ^ Fintype.card E.w.D := by
      exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℝ) ^ Fintype.card E.w.D ≤ (E.P : ℝ) ^ Fintype.card E.w.D :=
      pow_le_pow_left₀ (by norm_num) (by linarith) _
    exact le_trans (h2.le.trans h3) E.pow_le
  have polynomialInProof_117 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) _) E.pow_le
  have hCardEqBy_3 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos hZ0).trans (by linarith)
  have hLogEqLogNonneg_15 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by linarith)
  have hEqInProof_35 : (100 : ℝ) ≤ E.Z ^ (k + 5) := hZImpl.trans (le_self_pow₀ hZ1 (by omega))
  have hτ2 : ((E.Z ^ (k + 5)) ^ 40)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (hEqInProof_35.trans (le_self_pow₀ (by linarith) (by norm_num))))
  have hCardEqBy : ZeroFreeHalfPlane.binEntropyBound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) ≤ 2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ :=
    ZeroFreeHalfPlane.Field.QuantitativeImpl.AbsLeOfSqLeSqScTheory.powBoundInProof_178 hEqInProof_35 (by positivity) le_rfl
  have hd : ∀ j : Fin F.S.r, dist (entropyFiltration E.w.W (F.X.X' j)) (entropyFiltration E.w.W fun ω => (F.X.δ j ω, F.X.H j ω)) ≤
      2 * ZeroFreeHalfPlane.binEntropyBound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) := by
    intro j
    have hJNeR : (j : ℕ) < F.r := F.r_eq ▸ j.2
    refine distLeMul_93 E F.X j.2 ?_ hτ2 ?_
    · have hN : F.S.Ω * E.Υ ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by
        have a3 : F.S.N F.r ≤ F.S.N ((j : ℕ) + 1) := by
          rw [← F.r_eq]
          unfold LocalImpl.ZeroEmodSubEmodTheory.LogCondition_3.N
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne _))
            (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _))
        calc F.S.Ω * E.Υ ^ 2 = E.Υ * (E.Υ * F.S.Ω) := by ring
          _ ≤ E.Υ * F.S.ForAllDataFrameCondition := Nat.mul_le_mul_left _ F.hMulBound_22
          _ ≤ F.S.N F.r := F.monotoneLe
          _ ≤ F.S.N ((j : ℕ) + 1) := a3
      have hN' : (F.S.Ω : ℝ) * (E.Υ : ℝ) ^ 2 ≤ F.S.N ((j : ℕ) + 1) := by exact_mod_cast hN
      have hNpos : (0 : ℝ) < F.S.N ((j : ℕ) + 1) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hT0Impl : ((E.Z ^ (k + 5)) ^ 40) ≠ 0 := by positivity
      rw [div_le_iff₀ hNpos]
      calc 2 * (Fintype.card E.w.D : ℝ) * F.S.Ω ≤ 2 * E.Z * F.S.Ω := by gcongr
        _ = ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (2 * E.Z * (E.Z ^ (k + 5)) ^ 40)) := by
          field_simp
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * (F.S.Ω * (E.Υ : ℝ) ^ 2) := by gcongr
        _ ≤ ((E.Z ^ (k + 5)) ^ 40)⁻¹ * F.S.N ((j : ℕ) + 1) := by gcongr
    · have hcard : Fintype.card (expIdentity E.w.D F.S.P × expIdentity E.w.D (F.S.AlgSpanBoundCondition j)) =
          F.S.N j ^ Fintype.card E.w.D := by
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card, ZMod.card,
          F.S.mulIdentity_180 j, mul_pow]
      have hNtop : F.S.N j ≤ E.top := by
        rcases (F.side j hJNeR.le).2.2 with h | h
        · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
        · exact h.le
      have hNpos : (0 : ℝ) < F.S.N j := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
      have hGLeLamIdentity : Real.log (F.S.N j : ℝ) ≤ (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
        calc Real.log (F.S.N j : ℝ) ≤ Real.log (E.top : ℝ) :=
              Real.log_le_log hNpos (by exact_mod_cast hNtop)
          _ = (⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ) := by
              unfold LocalResolutionData.top
              push_cast
              rw [Real.log_pow]
      have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      rw [hcard]
      push_cast
      rw [Real.log_pow]
      calc (Fintype.card E.w.D : ℝ) * Real.log (F.S.N j : ℝ)
          ≤ (Fintype.card E.w.D : ℝ) * ((⌈E.Z ^ 5⌉₊ : ℝ) * Real.log (E.P : ℝ)) :=
            mul_le_mul_of_nonneg_left hGLeLamIdentity (Nat.cast_nonneg _)
        _ = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
        _ ≤ (E.Z ^ 5 + 1) * Real.log E.Z :=
            mul_le_mul hceil polynomialInProof_117 (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_15) (by positivity)
        _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul_of_nonneg_left hCardEqBy_3 (by positivity)
        _ ≤ (E.Z ^ 5 + E.Z ^ 5) * E.Z := by gcongr; exact one_le_pow₀ hZ1
        _ = 2 * E.Z ^ 6 := by ring
        _ ≤ E.Z * E.Z ^ 6 := by gcongr; linarith
        _ = E.Z ^ 7 := by ring
        _ ≤ E.Z ^ ((k + 5) * 20) := pow_le_pow_right₀ hZ1 (by omega)
        _ = (E.Z ^ (k + 5)) ^ 20 := pow_mul _ _ _
  have hσ : ∀ j : Fin F.S.r, ((F.σ j).toNNReal : ℝ) ≤ E.g.β * E.Z := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (F.hMulBound j) (mul_pos hβ hZ0).le
  have rEqZero : 0 ≤ 2 * ZeroFreeHalfPlane.binEntropyBound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20) :=
    mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  have hD1 : dist F.spanUniv_14 (spanUniv_19 F) ≤ ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * ZeroFreeHalfPlane.binEntropyBound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) := by
    unfold LocalLogConditionRLeTopLeData.spanUniv_14 spanUniv_19
    refine (distBound_60 _ _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [RadialMetricAction.distIdentity]
    exact mul_le_mul_of_nonneg_left (hd j) (NNReal.coe_nonneg _)
  have hD2Impl : ∑ j : Fin F.S.r,
      ((F.σ j).toNNReal : ℝ) * (2 * ZeroFreeHalfPlane.binEntropyBound ((E.Z ^ (k + 5)) ^ 40)⁻¹ ((E.Z ^ (k + 5)) ^ 20)) ≤
      ∑ _j : Fin F.S.r, E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) :=
    Finset.sum_le_sum fun j _ => mul_le_mul (hσ j) (by linarith) rEqZero (mul_pos hβ hZ0).le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hD2Impl
  have hr : (F.S.r : ℝ) ≤ E.Z := by
    rw [F.r_eq]
    exact le_trans (by exact_mod_cast F.r_le) F.realInProof_11
  have hx0 : 0 ≤ E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)) := by
    have : 0 ≤ ((E.Z ^ (k + 5)) ^ 10)⁻¹ := by positivity
    have := (mul_pos hβ hZ0).le
    positivity
  have hD : dist F.spanUniv_14 (spanUniv_19 F) ≤ E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹))) :=
    hD1.trans (hD2Impl.trans (mul_le_mul_of_nonneg_right hr hx0))
  have hSpanUnivBound : E.S.b F.B (E.S.isUnitIffEval F.spanUniv_14) - E.S.b F.B (E.S.isUnitIffEval (spanUniv_19 F)) ≤
      dist F.B F.B * radius F.spanUniv_14 + radius F.B * dist F.spanUniv_14 (spanUniv_19 F) :=
    E.S.surjectiveIffValuation.subLeDist_20 F.B F.B F.spanUniv_14 (spanUniv_19 F)
  rw [dist_self, zero_mul, zero_add] at hSpanUnivBound
  have hkeyImpl : 4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    have hpos : (0 : ℝ) < (E.Z ^ (k + 5)) ^ 10 := by positivity
    have hPowEqPowAdd : (0 : ℝ) < E.Z ^ k := by positivity
    rw [← div_eq_mul_inv, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hPowEqPowAdd]
    calc 4 * E.Z ^ 3 * E.Z ^ k ≤ E.Z * E.Z ^ 3 * E.Z ^ k := by gcongr; linarith
      _ = E.Z ^ (k + 4) := by ring
      _ ≤ E.Z ^ ((k + 5) * 10) := pow_le_pow_right₀ hZ1 (by omega)
      _ = (E.Z ^ (k + 5)) ^ 10 := pow_mul _ _ _
  have homogeneousComponentMemMove : radius F.B * dist F.spanUniv_14 (spanUniv_19 F) ≤ E.g.β * (E.Z ^ k)⁻¹ :=
    calc radius F.B * dist F.spanUniv_14 (spanUniv_19 F)
        ≤ E.Z * (E.Z * (E.g.β * E.Z * (2 * (2 * ((E.Z ^ (k + 5)) ^ 10)⁻¹)))) :=
          mul_le_mul hB hD dist_nonneg hZ0.le
      _ = E.g.β * (4 * E.Z ^ 3 * ((E.Z ^ (k + 5)) ^ 10)⁻¹) := by ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left hkeyImpl hβ.le
  linarith

end ArtinLSeries.LocalResolutionData.IsGaloisBigOperatorsTheory_2

end
