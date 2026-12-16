module

public import P.BoxTileEstimates.ShearedBoxEstimates.BoxNeZero
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.ResidueGeometry.UnipotentAveraging.ExpMemC
public import P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
public import P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Setoid
public import P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CardEqZeroIffUnivEqEmptyTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.BoxShearEstimates ArtinLSeries.BoxTileEstimates

theorem sumBound_58 {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) {p : ℚ × ℚ} (hp : p ≠ 0) :
    radius (D.saturatedFiltration.fiber p) ≤ ∑ v, radius (D.z v) := by
  let D' : BinaryForms.Data A.M k :=
    { g := D.g, det := D.det, pairwise_point_ne := D.pairwise_point_ne, z := fun _ => 0, R := fun _ => 0,
      int := fun _ => ResidueGeometry.ExpectSumCommExpectConstTheory.ceilNonpos }
  have hCardLeR : D'.sumR = 0 := by simp [BinaryForms.Data.sumR, D']
  have hm : totalRank (A.M.Sub Unit) = 1 := ResidueGeometry.subEqOne A
  have hctr : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment ≤ 0 := by
    have h := IsCoprimePadicValIntTheory.rBound_2 (D'.onePointInfty hp)
    rwa [hCardLeR, Nat.cast_zero] at h
  have spanUniv_33 : (D'.saturatedFiltration.fiber p).firstMoment = 0 := by
    rw [D'.sumIdentity_3 hp]
    simp [D', L2Filtration.valueEqZero_6]
  have hsq := L2Filtration.powIdentity_3 hm (D'.saturatedFiltration.fiber p)
  have h0 : radius (D'.saturatedFiltration.fiber p) = 0 := by
    have hc0 : radius (D'.saturatedFiltration.fiber p).shiftByNegFirstMoment = 0 := le_antisymm hctr (valueNonneg _)
    rw [hc0, spanUniv_33] at hsq
    have h2 : radius (D'.saturatedFiltration.fiber p) ^ 2 = 0 := by linarith only [hsq]
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
  have hd := BinaryForms.distBound_11 D D' rfl p hp
  calc radius (D.saturatedFiltration.fiber p) ≤ dist (D.saturatedFiltration.fiber p) (D'.saturatedFiltration.fiber p) + radius (D'.saturatedFiltration.fiber p) := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 _ _
    _ ≤ ∑ v, dist (D.z v) (D'.z v) := by rw [h0]; linarith only [hd]
    _ = ∑ v, radius (D.z v) := rfl

theorem sumLeMatrix_6 {A : ArithmeticGaussianGeometry} {k : ℕ} (D : BinaryForms.Data A.M k) (s : ℤ) (x : A.M.F) :
    -((∑ v, radius (D.z v)) * radius x) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) x := by
  have hp : ((s : ℚ), (1 : ℚ)) ≠ 0 := by
    intro h
    have := congrArg Prod.snd h
    simp at this
  have h1 := matrixLeMul (D.saturatedFiltration.fiber ((s : ℚ), 1)) x
  have h2 := sumBound_58 D hp
  have h3 := valueNonneg x
  have h4 : radius (D.saturatedFiltration.fiber ((s : ℚ), 1)) * radius x ≤ (∑ v, radius (D.z v)) * radius x :=
    mul_le_mul_of_nonneg_right h2 h3
  have h5 := neg_abs_le (conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) x)
  linarith

theorem addBound_216 {X : Type*} [MetricSpace X] [RadialMetricAction X] {z y : X} {a : ℝ≥0} {e₀ ε : ℝ}
    (hz : dist z (a • y) ≤ e₀) (hy : radius y ≤ ε) : radius z ≤ e₀ + a * ε := by
  have h1 := ResidueGeometry.InjInjectivePadicValNatData.distBound_65 z (a • y)
  rw [valuationIdentity_3] at h1
  have h2 : (a : ℝ) * radius y ≤ a * ε := mul_le_mul_of_nonneg_left hy a.2
  linarith


theorem valueEqZero_1007 {c : ℕ} (hc : 1 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (isLtInProof_6 : ParWidthFactorialBoundTestData c sc g)
    (hG : (g.β * sc.T) ^ c ≤ sc.G) {Pl rInProof_4 σ : Type} [Fintype σ] {e : InjectiveElimCondition Pl rInProof_4 σ}
    {st : σ → ℕ → ℝ → ℝ≥0} {m l L q₀ : ℕ} {N Q : σ → ℕ} {H : ℝ} (hC : PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H)
    {lo hi : ℝ} (hs : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hhi : hi ≤ 19 / 10 * lo) {σ' : ℝ}
    (realInProof_65 : σ' ≤ lo) (hbig : sc.G ^ 3 < (σ' + hi) * sc.G + 3) : ∀ α j μ, st α j μ = 0 := by
  intro α j μ
  by_contra hNeInProof
  obtain ⟨i, hi', hμ⟩ := hC.supp α j μ hNeInProof
  obtain ⟨hlo, hLtOfLtOfLeIdentity_2⟩ := hs α j μ hNeInProof
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hβ : sc.T ^ c ≤ g.β := isLtInProof_6.2.2.2.1
  have hOneLeMul_2 : Real.exp (g.K * g.η) ≤ sc.T := isLtInProof_6.2.2.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ (by linarith)
  have hAddBound_15 : 1 ≤ g.β := coefficientNormInProof.trans hβ
  have hILeK : ((i : ℝ) + 1) ≤ g.K := by
    have h1 := (Finset.mem_Ico.1 hi').2
    have h2 := hC.logPos
    have : i + 1 ≤ g.K := by omega
    exact_mod_cast this
  have hμB : μ ≤ g.β * sc.T := by
    have h1 : μ ≤ g.β * Real.exp ((i + 1) * g.η) := hμ.2
    have h2 : Real.exp ((i + 1) * g.η) ≤ Real.exp (g.K * g.η) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hILeK g.hValuePos_2.le)
    have h3 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * sc.T :=
      mul_le_mul_of_nonneg_left (h2.trans hOneLeMul_2) g.hValuePos.le
    linarith
  set B := g.β * sc.T with hB
  have hLeTransIdentity_49 : 100 ≤ B := by nlinarith
  have hbasisApply : B ≤ sc.G := (le_self_pow₀ (by linarith) (by omega)).trans hG
  have hScEqLeTrans : 100 ≤ sc.G := by linarith
  have hsum : σ' + hi ≤ 3 * sc.G := by linarith
  have h1 : (σ' + hi) * sc.G ≤ 3 * sc.G * sc.G := mul_le_mul_of_nonneg_right hsum (by linarith)
  have h2 : 3 * sc.G * sc.G + 3 ≤ sc.G ^ 3 := by
    have liftInProof_38 : 100 * (sc.G * sc.G) ≤ sc.G * (sc.G * sc.G) :=
      mul_le_mul_of_nonneg_right hScEqLeTrans (mul_nonneg (by linarith) (by linarith))
    have hG2Impl : 1 ≤ sc.G * sc.G := by nlinarith
    have : sc.G ^ 3 = sc.G * (sc.G * sc.G) := by ring
    rw [this]
    nlinarith
  linarith

theorem rangeIoiEq {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) (n : ℕ) {st : σ → ℕ → ℝ → ℝ≥0} (h : ∀ α j μ, st α j μ = 0) :
    rangeIoi_4 n st = 0 ∧ rangeIoi_10 e n st = 0 ∧ rangeIoi_13 e n st = 0 ∧ rangeIoiInr_2 e n st = 0 := by
  have hst : st = fun _ _ _ => 0 := by
    funext α j μ
    exact h α j μ
  subst hst
  simp [rangeIoi_4, rangeIoi_10, rangeIoi_13, rangeIoiInr_2, rangeIoi, rangeIoi_8, rangeIoi_2]

theorem valueEqZero_638 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Pl rInProof_4 σ : Type} [Fintype σ] [DecidableEq σ] [IsEmpty σ]
    (e : InjectiveElimCondition Pl rInProof_4 σ) {Q N : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (N α)] (J : ∀ α, FamImpl w (ZMod (Q α)))
    (u : ℤ) (Z : MixedSampleSpace → Box N) : (subInProof_30 e J u N).Y Z = 0 := by
  have hQ : Subsingleton (Box Q) := ⟨fun a b => funext fun α => isEmptyElim α⟩
  show FamImpl.submoduleInProof_179 _ Z = 0
  unfold FamImpl.submoduleInProof_179
  split_ifs with h
  · have h1 : (fun o => (pairVariables h.choose Z o).1) = fun _ => (fun α => isEmptyElim α : Box Q) := by
      funext o
      exact Subsingleton.elim _ _
    have hy : (FamilyOperations.distDistBound 1 Prod.fst (FamilyOperations.comapSubmodule (fun V : Box Q × Box N => zMod_2 V.1 V.2) boxGtZMod
        (famBox e J u))).Y (pairVariables h.choose Z) = 0 := by
      show (FamilyOperations.comapSubmodule (fun V : Box Q × Box N => zMod_2 V.1 V.2) boxGtZMod (famBox e J u)).Y (pairVariables h.choose Z) ⊞₂
        (1 : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun o => (pairVariables h.choose Z o).1) = 0
      rw [h1, valueEqZero_20, RadialMetricAction.valueEqZero_10, boxEqTop]
      show FamImpl.spanUniv_5 J _ = 0
      simp [FamImpl.spanUniv_5, boxSum, Finset.univ_eq_empty]
    rw [hy]
    exact InjInjectivePadicValNatData.vIdentity_5 (FamilyOperations.submoduleMatrix_41 Z)
  · rfl

theorem tBound_12 (w : ZeroFreeHalfPlane.PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {N : σ → ℕ} [∀ α, NeZero (N α)]
    {Z : MixedSampleSpace → Box N} (hZImpl : IsUniformLocal Z) {Γ : Type} (f : Box N → Γ) {T : ℝ} (hT0Impl : 0 ≤ T)
    (hT : Real.log (Fintype.card (Box N)) ≤ T ^ 2) : radius (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o)) ≤ T := by
  have hL : Loc Z := hZImpl.1
  have hLogDerivIdealSheafIterateLePow : Loc fun o => f (Z o) := by
    obtain ⟨I, hI⟩ := hL
    refine ⟨I, ?_⟩
    intro x y h
    exact congrArg f (hI h)
  have hfunImpl : IsDeterminedBy (fun o => f (Z o)) Z := fun o o' h => by simp only [h]
  have h2 := conePairing_eq_entropy_of_isDeterminedBy (W := w.A.toGaussianGeometry) hL hfunImpl
  have h1 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hLogDerivIdealSheafIterateLePow
  have h3 := radius_sq_entropyFiltration_eq_entropy (W := w.A.toGaussianGeometry) hL
  have hcs := matrixLeMul (entropyFiltration w.A.toGaussianGeometry Z) (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o))
  have hZModDistinct : radius (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o)) ≤ radius (entropyFiltration w.A.toGaussianGeometry Z) := by
    rcases (valueNonneg (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o))).eq_or_lt with h | h
    · rw [← h]; exact valueNonneg _
    · nlinarith [le_abs_self (conePairing (entropyFiltration w.A.toGaussianGeometry Z) (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o))),
        valueNonneg (entropyFiltration w.A.toGaussianGeometry Z)]
  have h4 : radius (entropyFiltration w.A.toGaussianGeometry Z) ^ 2 ≤ T ^ 2 := by rw [h3, hZImpl.H]; exact hT
  have h5 : radius (entropyFiltration w.A.toGaussianGeometry Z) ≤ T :=
    (pow_le_pow_iff_left₀ (valueNonneg _) hT0Impl two_ne_zero).1 h4
  linarith

theorem mulLeAdd_70 {k e₀ σ' hi T x ε₀ b S A : ℝ} (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ')
    (hT : 100 ≤ T) (hε : ε₀ * T = A) (hSubMemPow : ε₀ ≤ 1) (hx0 : 0 ≤ x) (hXBound_4 : x ≤ ε₀) (hxb : x ≤ b)
    (hHiNonneg : 0 ≤ hi) (hMulBound_45 : 4 * hi ≤ k * σ') (hS : S ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    S * x ≤ (k + 1) * e₀ * b + k * σ' * A := by
  have hε0 : 0 ≤ ε₀ := hx0.trans hXBound_4
  have hMulLeCard : 0 ≤ k * σ' := mul_nonneg hk hσ
  have h1 : S * x ≤ (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x := mul_le_mul_of_nonneg_right hS hx0
  have h2 : (k + 1) * e₀ * x ≤ (k + 1) * e₀ * b := mul_le_mul_of_nonneg_left hxb (by positivity)
  have h3 : k * σ' * ε₀ * x ≤ k * σ' * ε₀ * ε₀ := mul_le_mul_of_nonneg_left hXBound_4 (mul_nonneg hMulLeCard hε0)
  have h4 : k * σ' * ε₀ * ε₀ ≤ k * σ' * ε₀ := by
    have := mul_le_mul_of_nonneg_left hSubMemPow (mul_nonneg hMulLeCard hε0)
    linarith
  have h5 : 100 * ε₀ ≤ A := by rw [← hε]; nlinarith
  have h6Impl : k * σ' * ε₀ ≤ k * σ' * A := by
    have := mul_le_mul_of_nonneg_left (show ε₀ ≤ A by linarith) hMulLeCard
    linarith
  have h7 : hi * T * x ≤ hi * A := by
    rw [← hε]
    have := mul_le_mul_of_nonneg_left hXBound_4 (mul_nonneg hHiNonneg (by linarith : (0 : ℝ) ≤ T))
    nlinarith
  have h8Impl : hi * A ≤ k * σ' * A / 4 := by
    have hA : 0 ≤ A := by rw [← hε]; nlinarith
    nlinarith
  have hexpImpl : (k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) * x =
      (k + 1) * e₀ * x + k * σ' * ε₀ * x + hi * T * x := by ring
  nlinarith

theorem powBoundInProof_684 (hS : NeZeroMeasurableConditionCondition) (c₁ : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl rInProof_4 σ : Type} [Fintype Pl] [Fintype rInProof_4] [Fintype σ] [DecidableEq σ] (e : InjectiveElimCondition Pl rInProof_4 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      PrimePrimeLogPosTilesData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo →
    ∀ Θ : ℝ, (∀ α, Real.log (Q α) ≤ Θ) → ∀ (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (st α)) (σ' : ℝ), σ' ≤ lo →
    sc.G ^ 3 < (σ' + hi) * sc.G + 3 → ∀ (Z : MixedSampleSpace → Box N), IsUniformLocal Z →
      (∀ α j μ, st α j μ = 0) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹) ∧
      (∀ u : ℤ, (|u| : ℝ) ≤ H →
        radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ c * Θ ^ 2 * √(Fintype.card σ : ℝ)) ∧
      (∀ {Γ : Type} (f : Box N → Γ), radius (entropyFiltration w.A.toGaussianGeometry fun o => f (Z o)) ≤ sc.T) := by
  obtain ⟨tagInProof_10, hL⟩ := boxGt_2 hS (2 * c₁ + 2)
  refine ⟨max tagInProof_10 1, le_max_right _ _, ?_⟩
  intro c hc w sc g isLtInProof_6 hG Pl rInProof_4 σ _ _ _ _ e st m l L q₀ N Q _ _ H hC lo hi hs hhi Θ hHconst_2 J σ' realInProof_65 hbig Z hZu
  have hc1 : 1 ≤ c := (le_max_right _ _).trans hc
  have hc0 : tagInProof_10 ≤ c := (le_max_left _ _).trans hc
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have hzeroImpl := valueEqZero_1007 hc1 isLtInProof_6 hG hC hs hhi realInProof_65 hbig
  have hsq := (rangeIoiEq e sc.n hzeroImpl).1
  have hSubMemPow : (sc.T ^ (c₁ + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  have hε : ∀ u : ℤ, (|u| : ℝ) ≤ H →
      radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ≤ (sc.T ^ (c₁ + 1))⁻¹ := by
    intro u hu
    have h2 := (hL c hc0 w sc g isLtInProof_6 hG e st m l L q₀ N Q H hC J u hu).2.1 Z hZu
    rw [hsq, sub_zero] at h2
    have h3 : radius ((subInProof_30 e (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) u N).Y Z) ^ 2 ≤ ((sc.T ^ (c₁ + 1))⁻¹) ^ 2 := by
      have h4 := (le_abs_self _).trans h2
      rw [inv_pow, ← pow_mul]
      have h5 : (c₁ + 1) * 2 = 2 * c₁ + 2 := by ring
      rw [h5]
      exact h4
    exact (pow_le_pow_iff_left₀ (valueNonneg _) (by positivity) two_ne_zero).1 h3
  refine ⟨hzeroImpl, hε, ?_, ?_⟩
  · intro u hu
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
    · have : IsEmpty σ := Fintype.card_eq_zero_iff.1 h0
      rw [valueEqZero_638]
      simp
    · obtain ⟨α⟩ : Nonempty σ := Fintype.card_pos_iff.1 hpos
      have hN1 : (1 : ℝ) ≤ N α := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (N α))
      have isPreconnectedInProof_12 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
      have hQ : sc.T ≤ Q α := by
        have h1 := hC.hLe_4 α
        have h2 : sc.T ^ c ≤ (N α : ℝ) * sc.T ^ c := le_mul_of_one_le_left (by positivity) hN1
        linarith
      have hexpImpl : Real.exp 1 ≤ Q α := by
        have := Real.exp_one_lt_d9
        linarith
      have hOneStrictBound_2 : 1 ≤ Θ := by
        have h1 : Real.log (Real.exp 1) ≤ Real.log (Q α) := Real.log_le_log (Real.exp_pos 1) hexpImpl
        rw [Real.log_exp] at h1
        exact h1.trans (hHconst_2 α)
      have hM1 : 1 ≤ √(Fintype.card σ : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast hpos)
      have hcR : (1 : ℝ) ≤ c := by exact_mod_cast hc1
      have hTBound_3 : 1 ≤ Θ ^ 2 := one_le_pow₀ hOneStrictBound_2
      have h1 : 1 ≤ (c : ℝ) * Θ ^ 2 * √(Fintype.card σ : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hcR hTBound_3) hM1
      exact (hε u hu).trans (hSubMemPow.trans h1)
  · intro Γ f
    refine tBound_12 w hZu f (by linarith) ?_
    have hcard : ((Fintype.card (Box N) : ℕ) : ℝ) = ∏ α, (N α : ℝ) := by
      simp only [BoxShearEstimates.Box, Fintype.card_pi, ZMod.card]
      push_cast
      rfl
    rw [hcard, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (N α))]
    have hScEqHT_2 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith)
    have hLogBound_38 : ∀ α, Real.log (N α) ≤ sc.T / 100 := by
      intro α
      have inlInr : (0 : ℝ) < N α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N α))
      have h1 := hC.hLe_4 α
      have h2 : (N α : ℝ) ≤ Q α := by nlinarith
      exact (Real.log_le_log inlInr h2).trans (hC.hLogBound_3 α)
    have hsum : ∑ α, Real.log (N α) ≤ Fintype.card σ * (sc.T / 100) := by
      have := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hLogBound_38 α
      simpa [Finset.sum_const, nsmul_eq_mul] using this
    have hM : (Fintype.card σ : ℝ) ≤ sc.T := by
      have h1 := hC.card_le
      have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [Real.rpow_one] at h2
      linarith
    have h3 : (Fintype.card σ : ℝ) * (sc.T / 100) ≤ sc.T * (sc.T / 100) :=
      mul_le_mul_of_nonneg_right hM (by linarith)
    nlinarith

theorem addLeMatrix_7 {A' : ArithmeticGaussianGeometry} {n : ℕ} (D : BinaryForms.Data A'.M n) (s : ℤ) (y : A'.M.F) {k e₀ σ' hi T ε₀ b A : ℝ}
    (hk : 0 ≤ k) (he₀ : 0 ≤ e₀) (hσ : 0 ≤ σ') (hT : 100 ≤ T) (hε : ε₀ * T = A) (hSubMemPow : ε₀ ≤ 1)
    (hXBound_4 : radius y ≤ ε₀) (hxb : radius y ≤ b) (hHiNonneg : 0 ≤ hi) (hMulBound_45 : 4 * hi ≤ k * σ')
    (hS : ∑ v, radius (D.z v) ≤ k * (e₀ + σ' * ε₀) + (e₀ + hi * T)) :
    -((k + 1) * e₀ * b + k * σ' * A) ≤ conePairing (D.saturatedFiltration.fiber ((s : ℚ), 1)) y := by
  have h1 := mulLeAdd_70 hk he₀ hσ hT hε hSubMemPow (valueNonneg y) hXBound_4 hxb hHiNonneg hMulBound_45 hS
  have h2 := sumLeMatrix_6 D s y
  linarith

theorem powIdentity_283 {T : ℝ} (hT : 0 < T) (c₁ : ℕ) : (T ^ (c₁ + 1))⁻¹ * T = (T ^ c₁)⁻¹ := by
  rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ hT.ne', mul_one]

end ArtinLSeries.CardEqZeroIffUnivEqEmptyTheory
