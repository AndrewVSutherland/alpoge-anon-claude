module
public import P.ResidueBoxProfiles.RampProfileBounds.EnvRLe
public import P.ResidueBoxProfiles.RampProfileBounds.MulLeMatrix
public import P.ResidueBoxProfiles.RampProfileBounds.SumIdentity
public import P.ResidueBoxProfiles.RampProfileBounds.ValuationSubring
public import P.ResidueBoxProfiles.RampProfileBounds.UnivLeCard2
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsNeZeroLog
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.OrderReduction.LogBound
public import P.BoxTileEstimates.TiledBoxFamilies.SpanIdentity
public import P.ResidueConePoints.ProjectiveLinePoints.HPHcomm
public import P.ResidueBoxProfiles.RationalPointProperty.DistEqCone

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ProjectiveLineCones ArtinLSeries.CutOutInWeightImpl

def NeZeroMatrixCondition_2 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q₁' : ℕ} [NeZero q] [NeZero q₁] [NeZero q₁'] {finiteIndexInProof_18 : Φ × Fin (r + 1) → MatrixInProof} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e : ℝ} {Θ z envInProof US zc : ℝ},
    PowBoundAddBoundLamSqLeData h η β r k₀ →
    ∀ s : RampProfiles.NeZeroMatrixToNNRealData w sc h η β r Φ q q₁ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e,
    ParWidthFactorialBoundTestData c Θ w sc h η β r Φ k₀ z lo U envInProof US zc δ δ₁ o e Λ →
    Real.log q ≤ z → (q₁' : ℝ) * sc.T ^ c ≤ q₁ → zc ≤ Real.log q₁' →
    Real.log (∏ _x : SubringOrderExponentTestData Φ β r, (q : ℝ)) ≤ S →
    ∀ sideMatrix : ∀ x : SubringOrderExponentTestData Φ β r, NeZeroFamZModCellData w sc q₁' ((matrixInProof_93 (β := β) h η k₀ x).of_applyInProof h η), (∀ x, ResidueFamilyEstimates.NeZeroSubmoduleZModData (sideMatrix x)) →
      Le zMod_2 (valuationSubringInProof_9 (β := β) s.y) (FamImpl.productSubmodules fun x => (sideMatrix x).toFamImpl)
        ((2 * δ₁ + C * ResidueFamilyEstimates.oneInProof sc 8 + C * (artinLSeriesCutOutInWeight β r + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S)) *
          Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)))

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

private theorem oneBound_407 {β : ℝ} {r : ℕ} (l : Fin (artinLSeriesCutOutInWeight β r + 1)) : artinLSeriesCutOutInWeight_4 β r l ≤ 1 := by
  unfold artinLSeriesCutOutInWeight_4 artinLSeriesCutOutInWeight_2
  apply div_le_one_of_le₀ _ (by positivity)
  exact Nat.cast_le.mpr (by omega)

private theorem zModValuationSubring {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q]
    [NeZero q] {ξ : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => Q)}
    {y : FamImpl w (BoxShearEstimates.Box fun _ : Φ × Fin (r + 1) => q)} {δ : ℝ} (hδ : 0 ≤ δ) (h : Le zMod_2 ξ y δ) :
    Le zMod_2 (valuationSubringInProof_9 (β := β) ξ) (valuationSubringInProof_9 (β := β) y) (δ * Real.sqrt (artinLSeriesCutOutInWeight β r + 1)) := by
  have hl : ∀ l : Fin (artinLSeriesCutOutInWeight β r + 1), Le zMod_2 (ξ.smul (artinLSeriesCutOutInWeight_4 β r l)) (y.smul (artinLSeriesCutOutInWeight_4 β r l)) δ := by
    intro l
    refine FamilyOperations.actInProof (FamilyOperations.actSmul h _) ?_
    have h1 : ((artinLSeriesCutOutInWeight_4 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast oneBound_407 l
    have h0 : (0 : ℝ) ≤ artinLSeriesCutOutInWeight_4 β r l := (artinLSeriesCutOutInWeight_4 β r l).2
    nlinarith
  have hc := FamilyOperations.actGt_3 (FamilyOperations.actGt (FamilyOperations.actGt_2 hl)
    (FamilyOperations.uniqueApplySymmApply (boxInProof_16 (Φ := Φ) (β := β) (r := r) q))) (boxInProof_16 (Φ := Φ) (β := β) (r := r) Q)
  refine FamilyOperations.actInProof hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf

private theorem valuationSubringInProof_102 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q : ℕ} [NeZero Q]
    (F : Φ × Fin (r + 1) → FamImpl w (ZMod Q)) :
    CondSuccCondition (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules F)) (FamImpl.productSubmodules fun x : SubringOrderExponentTestData Φ β r => (F x.1).smul (artinLSeriesCutOutInWeight_4 β r x.2)) 0 := by
  classical
  intro X hX
  have hXIdentity_6 : ∀ x : SubringOrderExponentTestData Φ β r, IsUniformLocal fun o => X o x := fun x =>
    volumeIco (q := fun _ => Q) (X := fun x o => X o x) hX x
  have hind : MutuallyIndependent fun (x : SubringOrderExponentTestData Φ β r) (o : MixedSampleSpace) => X o x := (iffCardSubmoduleIndep.mp hX).2
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership hind
    (x := fun x : SubringOrderExponentTestData Φ β r => artinLSeriesCutOutInWeight_4 β r x.2 • (F x.1).Y fun o => X o x) fun x =>
      ⟨matrixCondition_2 (((F x.1).smul (artinLSeriesCutOutInWeight_4 β r x.2)).mean _ (hXIdentity_6 x)),
        ((F x.1).smul (artinLSeriesCutOutInWeight_4 β r x.2)).fix _ (hXIdentity_6 x)⟩
  have heq : (valuationSubringInProof_9 (β := β) (FamImpl.productSubmodules F)).Y X =
      (FamImpl.productSubmodules fun x : SubringOrderExponentTestData Φ β r => (F x.1).smul (artinLSeriesCutOutInWeight_4 β r x.2)).Y X := by
    show boxSum Finset.univ (fun l => artinLSeriesCutOutInWeight_4 β r l • boxSum Finset.univ fun α => (F α).Y fun o => X o (α, l)) =
      boxSum Finset.univ fun x : SubringOrderExponentTestData Φ β r => artinLSeriesCutOutInWeight_4 β r x.2 • (F x.1).Y fun o => X o x
    rw [spanIdentity_35 hK _ hmem]
    simp only [spanIdentity_65]
  rw [heq, dist_self]

private theorem distCommTransLe {Γ : Type} [Fintype Γ] {y y' : FamImpl w Γ} {e : ℝ} (h : CondSuccCondition y y' e) :
    CondSuccCondition y' y e := fun X hX => (dist_comm _ _).trans_le (h X hX)

private theorem matrixEqOfApply_9 (P : MatrixInProof) (c : ℝ≥0) (h η : ℝ) :
    MatrixInProof.of_applyInProof (fun j k => c * P j k) h η = c • P.of_applyInProof h η := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem matrixGtMul_4 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) :
    MatrixInProof.SubringLamCondition (fun j k => c * P j k) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · exact mul_le_mul_of_nonneg_left (h1 k hab) (by positivity)
  · calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [h3 j k hj]
  · exact h4 j k fun h0 => hNeInProof (by simp [h0])

private theorem smulInProof_4 {c₀ : ℕ}
    (hcc : ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a b : ℕ → ℝ → ℝ≥0},
      (∀ m μ, a m μ ≤ b m μ) → ∀ {q q' Q : ℕ} [NeZero q] [NeZero q'] [NeZero Q] (_J : w.AtTopMeasureCondition sc Q a)
      (_J' : w.AtTopMeasureCondition sc Q b) {Q₂ : ℕ} [NeZero Q₂] (indepInProof_51 : w.AtTopMeasureCondition sc Q₂ a) {ζ : NeZeroFamZModCellData w sc q a}
      {ζ' : NeZeroFamZModCellData w sc q' b}, ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ → ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' →
      (q' : ℝ) * sc.T ^ c₀ ≤ q → (q : ℝ) * sc.T ^ 10 ≤ Q → (Q : ℝ) * sc.T ^ 10 ≤ Q₂ →
      Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ResidueFamilyEstimates.TendstoNhdsCondition sc →
      Le (ResidueFamilyEstimates.zMod_29 q q') ζ.toFamImpl ζ'.toFamImpl (ResidueFamilyEstimates.oneInProof sc 2))
    {sc : UltrafilterTendstoAtTopRepData} (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc) {h η lo U zc : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    (hS : BoxShearEstimates.NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo U zc) {P PbImpl : MatrixInProof} (hP : P.SubringLamCondition m k₀ k₁) (hPb : PbImpl.SubringLamCondition m k₀ k₁)
    {c : ℝ≥0} (hc : c ≤ 1) (hle : ∀ j k, c * P j k ≤ PbImpl j k)
    {q q' Q Q₂ : ℕ} [NeZero q] [NeZero q'] [NeZero Q] [NeZero Q₂]
    (hZcLeLog_2 : zc ≤ Real.log q) (hLogLeU : Real.log q ≤ U) (hlo : lo ≤ Real.log Q) (hAddBound_19 : Q ≤ Q₂)
    (hLogLeU_2 : Real.log Q₂ ≤ U) (hUT : U ≤ sc.T ^ (1 / 1000 : ℝ))
    (hq' : (q' : ℝ) * sc.T ^ c₀ ≤ q) (hqQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (ofApply_8 : NeZeroFamZModCellData w sc q (P.of_applyInProof h η)) (hQQ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ofApply_8)
    (hMinGt_3 : NeZeroFamZModCellData w sc q' (PbImpl.of_applyInProof h η)) (hValueNeZero_28 : ResidueFamilyEstimates.NeZeroSubmoduleZModData hMinGt_3) :
    Le (ResidueFamilyEstimates.zMod_29 q q') (ofApply_8.toFamImpl.smul c) hMinGt_3.toFamImpl (5 * ResidueFamilyEstimates.oneInProof sc 2) := by
  have hPc : MatrixInProof.SubringLamCondition (fun j k => c * P j k) m k₀ k₁ := matrixGtMul_4 hP hc
  have hSubringGtMvPolynomial : MatrixInProof.SubringLamCondition (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) m k₀ k₁ := MeanFixTheory.matrixGtMin hP hPc
  have hscImpl : MatrixInProof.of_applyInProof (fun j k => c * P j k) h η = c • P.of_applyInProof h η := matrixEqOfApply_9 P c h η
  have hsmImpl : MatrixInProof.of_applyInProof (fun j k => (1 / 2 : ℝ≥0) * (P j k + c * P j k)) h η =
      (1 / 2 : ℝ≥0) • (P.of_applyInProof h η + c • P.of_applyInProof h η) := by
    rw [MeanFixTheory.matrixEqOfApply P (fun j k => c * P j k), hscImpl]
  have hQPos : (0 : ℝ) < Q := Nat.cast_pos.2 (NeZero.pos Q)
  have hQQ' : (Q : ℝ) ≤ Q₂ := by exact_mod_cast hAddBound_19
  have mvPowerSeriesPderiv_2 : Real.log Q ≤ U := (Real.log_le_log hQPos hQQ').trans hLogLeU_2
  have hLogEqLogLeLog_3 : lo ≤ Real.log Q₂ := hlo.trans (Real.log_le_log hQPos hQQ')
  obtain ⟨lab_2⟩ := (hS P hP).1 Q hlo mvPowerSeriesPderiv_2
  obtain ⟨Jb⟩ := (hS PbImpl hPb).1 Q hlo mvPowerSeriesPderiv_2
  have hHQQ_4 := (hS _ hPc).1 Q hlo mvPowerSeriesPderiv_2
  rw [hscImpl] at hHQQ_4
  obtain ⟨hHQQ_7⟩ := hHQQ_4
  have hEqInProof_41 := (hS _ hPc).1 Q₂ hLogEqLogLeLog_3 hLogLeU_2
  rw [hscImpl] at hEqInProof_41
  obtain ⟨J₂⟩ := hEqInProof_41
  have hJLeIsLocalRing := (hS _ hSubringGtMvPolynomial).1 Q hlo mvPowerSeriesPderiv_2
  rw [hsmImpl] at hJLeIsLocalRing
  obtain ⟨Jm⟩ := hJLeIsLocalRing
  have hHQQ_3 := (hS _ hPc).2 q hZcLeLog_2 hLogLeU
  rw [hscImpl] at hHQQ_3
  obtain ⟨powLePowOfLeOne, hca⟩ := hHQQ_3
  have hPowEqOne := (hS _ hSubringGtMvPolynomial).2 q hZcLeLog_2 hLogLeU
  rw [hsmImpl] at hPowEqOne
  obtain ⟨hMinGt, hm⟩ := hPowEqOne
  have hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := mvPowerSeriesPderiv_2.trans hUT
  have hLogLePow_18 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := hLogLeU_2.trans hUT
  have hn := ResidueFamilyEstimates.famSmul c hqQ hLogLePow_11 hT lab_2 hHQQ_7 Jm hm hQQ hca
  have hab : ∀ j μ, (c • P.of_applyInProof h η) j μ ≤ PbImpl.of_applyInProof h η j μ := by
    intro j μ
    simp only [MatrixInProof.of_applyInProof, Pi.smul_apply, smul_eq_mul]
    split_ifs
    · exact hle _ _
    · simp
  have hl := hcc hab hHQQ_7 Jb J₂ hca hValueNeZero_28 hq' hqQ hQ₂ hLogLePow_18 hLogLePow_11 hT
  refine FamilyOperations.actInProof (FamilyOperations.actInProof_3 hl (distCommTransLe hn)) ?_
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have he : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hc' : ((c : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast hc
  have hc0 : (0 : ℝ) ≤ c := c.2
  nlinarith

private theorem unfoldSqrtLeSqrtLe {τ τ' S : ℝ} (h0 : 0 ≤ τ) (h : τ ≤ τ') (hS : 0 ≤ S) :
    ZeroFreeHalfPlane.toFunToLex τ S ≤ ZeroFreeHalfPlane.toFunToLex τ' S := by
  unfold ZeroFreeHalfPlane.toFunToLex
  apply Real.sqrt_le_sqrt
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 3 / 4)
  have h2 := mul_le_mul_of_nonneg_right h hS
  linarith

private theorem actInProof_11 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {q q' : ℕ} [NeZero q] [NeZero q']
    (hE : ¬ Nonempty (SubringOrderExponentTestData Φ β r)) (ξ : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q))
    (y : FamImpl w (BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q')) {δ : ℝ} (hδ : 0 ≤ δ) : Le zMod_2 ξ y δ := by
  have hidImpl : ∀ (a : BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q) (d : BoxShearEstimates.Box fun _ : SubringOrderExponentTestData Φ β r => q'),
      zMod_2 a d = a := fun a d => funext fun x => (hE ⟨x⟩).elim
  refine ⟨fun d => ?_, fun A X _ => ?_⟩
  · have hf : (fun a => zMod_2 a d) = id := funext fun a => hidImpl a d
    rw [hf]; exact Function.bijective_id
  · have hf : (fun o => zMod_2 (A o) (X o)) = A := funext fun o => hidImpl _ _
    rw [hf, dist_self]
    exact hδ

private theorem bijectiveGt_3 {σ : Type} {Q q : σ → ℕ} (d : ∀ α, ZMod (q α)) :
    Function.Bijective fun a : (∀ α, ZMod (Q α)) => zMod_2 a d := by
  have hf : (fun a : (∀ α, ZMod (Q α)) => zMod_2 a d) = fun a => a + fun α => ((d α).val : ZMod (Q α)) :=
    rfl
  rw [hf]; exact (Equiv.addRight _).bijective

private theorem neZeroLeLog_2 {T lo : ℝ} (hT : 1 ≤ T) (q₁ : ℕ) [NeZero q₁] :
    ∃ Q Q₂ : ℕ, NeZero Q ∧ NeZero Q₂ ∧ Q ≤ Q₂ ∧ (q₁ : ℝ) * T ^ 10 ≤ Q ∧ (Q : ℝ) * T ^ 10 ≤ Q₂ ∧
      lo ≤ Real.log Q ∧ Real.log Q₂ ≤ Real.log q₁ + max 0 lo + 20 * Real.log T + 2 := by
  have hLtOfLtOfLeIdentity : (0 : ℝ) < T := lt_of_lt_of_le one_pos hT
  have hLogBound_42 : 0 ≤ Real.log T := Real.log_nonneg hT
  have hx₁ : 0 ≤ max 0 lo + 10 * Real.log T := add_nonneg (le_max_left _ _) (by positivity)
  obtain ⟨N₁, hN₁, hHQQ_13, hHQQ_14⟩ := MeanFixTheory.oneLeExp_5 hx₁
  obtain ⟨N₂, hN₂, hLogInProof_21, hLogInProof_23⟩ := MeanFixTheory.oneLeExp_5 (x := 10 * Real.log T) (by positivity)
  have hq₁ : (1 : ℝ) ≤ q₁ := Nat.one_le_cast.2 (NeZero.pos q₁)
  have hN₁' : (1 : ℝ) ≤ N₁ := Nat.one_le_cast.2 hN₁
  have hN₂' : (1 : ℝ) ≤ N₂ := Nat.one_le_cast.2 hN₂
  have hExpBound_10 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = Real.log (T ^ 10) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  have hCoeffMemExpBound : T ^ 10 ≤ (N₁ : ℝ) := by
    rw [← hExpBound_10]
    exact (Real.exp_le_exp.2 (by linarith [le_max_left 0 lo])).trans hHQQ_13
  have monicInProof_35 : T ^ 10 ≤ (N₂ : ℝ) := by rw [← hExpBound_10]; exact hLogInProof_21
  have hl₁ : max 0 lo + 10 * Real.log T ≤ Real.log N₁ := by
    rw [← Real.log_exp (max 0 lo + 10 * Real.log T)]
    exact Real.log_le_log (Real.exp_pos _) hHQQ_13
  refine ⟨q₁ * N₁, q₁ * N₁ * N₂, ⟨Nat.mul_ne_zero (NeZero.ne q₁) (by omega)⟩,
    ⟨Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne q₁) (by omega)) (by omega)⟩,
    Nat.le_mul_of_pos_right _ (by omega), ?_, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left hCoeffMemExpBound (by positivity)
  · push_cast
    exact mul_le_mul_of_nonneg_left monicInProof_35 (by positivity)
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity)]
    have := Real.log_nonneg hq₁
    linarith [le_max_right 0 lo]
  · push_cast
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    linarith

theorem envSubfieldIdentity_3 : NeZeroMatrixCondition_2 := by
  obtain ⟨c₀, hcc⟩ := ResidueFamilyEstimates.ValAddOfLtRpowAddOneTheory.existsNeZeroLog_6
  refine ⟨c₀ + 4, 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q₁' _ _ _ finiteIndexInProof_18 k₀ D R o ν lo U δ δ₁ S Λ e Θ z envInProof US zc hN s hR hqz realInProof_85 hzcImpl
    hS sideMatrix hSubfieldIdentity
  have hT := hR.env.subfieldIdentity_2
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLtOfLtOfLeIdentity : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hLogBound_37 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hLtOfLtOfLeIdentity]
    have h3 := Real.exp_one_lt_d9
    have h5 : (3 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
    linarith
  have he2Impl : 0 ≤ ResidueFamilyEstimates.oneInProof sc 2 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hByIdentity_489 : ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 8 := by
    unfold ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hS0 : 0 ≤ S := by
    refine le_trans (Real.log_nonneg ?_) hS
    rw [Finset.prod_const]
    exact one_le_pow₀ (Nat.one_le_cast.2 (NeZero.pos q))
  have hk0Impl : 0 ≤ ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S := by unfold ZeroFreeHalfPlane.toFunToLex; exact Real.sqrt_nonneg _
  have hbase : 0 ≤ 2 * δ₁ + 10 * ResidueFamilyEstimates.oneInProof sc 8 +
      10 * (artinLSeriesCutOutInWeight β r + 1) * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S) := by
    have := hR.hValueNonneg_10; have := hR.eNonneg; have := hR.hValueNonneg_13
    have : 0 ≤ ResidueFamilyEstimates.oneInProof sc 8 := by unfold ResidueFamilyEstimates.oneInProof; exact Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
    positivity
  by_cases hNe : Nonempty (SubringOrderExponentTestData Φ β r)
  swap
  · exact actInProof_11 (w := w) (Φ := Φ) (β := β) (r := r) (q := q) (q' := q₁') hNe (valuationSubringInProof_9 (β := β) s.y)
      (FamImpl.productSubmodules fun x => (sideMatrix x).toFamImpl) (mul_nonneg hbase (Real.sqrt_nonneg _))
  have hM1 : (1 : ℝ) ≤ Fintype.card (SubringOrderExponentTestData Φ β r) := by exact_mod_cast Fintype.card_pos
  have hA1 : 1 ≤ Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := Real.one_le_sqrt.2 hM1
  have hCastPosIdentity_5 : (0 : ℝ) < q₁ := Nat.cast_pos.2 (NeZero.pos q₁)
  have hCastPosIdentity_10 : (0 : ℝ) < q₁' := Nat.cast_pos.2 (NeZero.pos q₁')
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ (c₀ + 4) := one_le_pow₀ coefficientNormInProof
  have hLeTransIdentity_65 : (q₁' : ℝ) ≤ q₁ := le_trans (le_mul_of_one_le_right hCastPosIdentity_10.le isPreconnectedInProof_12) realInProof_85
  have hLeTransIdentity_10 : (q₁ : ℝ) ≤ q :=
    le_trans (le_mul_of_one_le_right hCastPosIdentity_5.le (one_le_pow₀ coefficientNormInProof)) s.hPowLeQ
  have hLogEqLogLeLog_24 : zc ≤ Real.log q₁ := hzcImpl.trans (Real.log_le_log hCastPosIdentity_10 hLeTransIdentity_65)
  have hLogEqLogLeLog_18 : Real.log q₁ ≤ z := (Real.log_le_log hCastPosIdentity_5 hLeTransIdentity_10).trans hqz
  have hPowEqRpowNonneg_4 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.rpow_nonneg hLtOfLtOfLeIdentity.le _
  have hHQQ := hR.arithmeticAllDegreesFormLe; have hHQQ_10 := hR.hPowLeSide
  have hLogIdentity_408 : Real.log q₁ ≤ US := by linarith
  have hq₀ : (q₁' : ℝ) * sc.T ^ c₀ ≤ q₁ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by omega)) hCastPosIdentity_10.le) realInProof_85
  obtain ⟨Q, Q₂, hAevalGtElim, hCastPosIdentity_3, hAddBound_19, hqQ, hQ₂, hlo, hCoefficientNorm_3⟩ := neZeroLeLog_2 (lo := envInProof) coefficientNormInProof q₁
  have hLogLeU_2 : Real.log Q₂ ≤ US := by
    have := max_le hPowEqRpowNonneg_4 hR.hPowBound_36
    linarith
  have hcell : ∀ α : Φ × Fin (r + 1), ∃ ζ : NeZeroFamZModCellData w sc q₁ ((RampProfiles.logbPrimeSmul r η k₀ α.2).of_applyInProof h η),
      ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := fun α => (hR.logInProof_10 _ (ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN α.2)).2 q₁ hLogEqLogLeLog_24 hLogIdentity_408
  choose finiteIndexInProof_22 rpowLeRpowOfExponentLe using hcell
  have h₁ := zModValuationSubring (β := β) (mul_nonneg hR.hValueNonneg_10 (Real.sqrt_nonneg _)) (s.upper finiteIndexInProof_22 rpowLeRpowOfExponentLe)
  have hx : ∀ x : SubringOrderExponentTestData Φ β r, Le (ResidueFamilyEstimates.zMod_29 q₁ q₁') ((finiteIndexInProof_22 x.1).toFamImpl.smul (artinLSeriesCutOutInWeight_4 β r x.2))
      (sideMatrix x).toFamImpl (5 * ResidueFamilyEstimates.oneInProof sc 2) := fun x =>
    smulInProof_4 hcc hT hR.logInProof_10 (ToNNRealOneToNNRealLeToNNRealTheory.castPosUnfold hN x.1.2) (matrixLog_5 hN x.1.2 (Nat.lt_succ_iff.1 x.2.2))
      (oneBound_407 x.2) (fun j k => mulLeMatrix_14 hN x.1.2 x.2 j k) hLogEqLogLeLog_24 hLogIdentity_408 hlo hAddBound_19 hLogLeU_2 hR.hUSLePow
      hq₀ hqQ hQ₂ (finiteIndexInProof_22 x.1) (rpowLeRpowOfExponentLe x.1) (sideMatrix x) (hSubfieldIdentity x)
  have h₂ := FamilyOperations.actInProof_3 (FamilyOperations.actGt_2 hx)
    (distCommTransLe (valuationSubringInProof_102 (β := β) fun α => (finiteIndexInProof_22 α).toFamImpl))
  have hmodImpl := valuationSubringInProof_50 (β := β) hR.hValueNonneg_13 hR.eNonneg s.mod
  have hτ := univLeCard_8 (σ := SubringOrderExponentTestData Φ β r) (Q := fun _ => q) (q := fun _ => q₁) (p := fun _ => q₁')
  have inlInProof_57 : (0 : ℝ) ≤ ∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁ := by positivity
  have hsum : ∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁ = Fintype.card (SubringOrderExponentTestData Φ β r) * ((q₁' : ℝ) / q₁) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have infinitePlaceInProof_41 : (q₁' : ℝ) / q₁ ≤ (sc.T ^ (c₀ + 4))⁻¹ := by
    rw [div_le_iff₀ hCastPosIdentity_5, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact realInProof_85
  have hcardTImpl : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) ≤ sc.T := by
    refine hR.card_le.trans ?_
    calc sc.T ^ (1 / 100000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hpowImpl : sc.T * sc.T ^ 3 ≤ sc.T ^ (c₀ + 4) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hkeyImpl : sc.T * (sc.T ^ (c₀ + 4))⁻¹ ≤ (sc.T ^ 3)⁻¹ := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    exact hpowImpl
  have coefficientNormMvPolynomial : sc.T ^ (-3 : ℝ) = (sc.T ^ 3)⁻¹ := by
    rw [Real.rpow_neg hLtOfLtOfLeIdentity.le]
    norm_cast
  have hAddEqLeTrans : ∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁ ≤ sc.T ^ (-3 : ℝ) := by
    rw [hsum, coefficientNormMvPolynomial]
    refine le_trans ?_ hkeyImpl
    exact mul_le_mul hcardTImpl infinitePlaceInProof_41 (by positivity) hLtOfLtOfLeIdentity.le
  have hτ1 : ∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁ ≤ 1 :=
    hAddEqLeTrans.trans (Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof (by norm_num))
  refine FamilyOperations.actInProof (FamilyOperations.actMemRange (hMap_295 := zMod_2) h₁ h₂ (fun d => bijectiveGt_3 d) inlInProof_57 hτ1 ?_ hmodImpl) ?_
  · convert hτ using 3
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · have hMultisetEqNatDegree : (Fintype.card (SubringOrderExponentTestData Φ β r) : ℝ) =
        Fintype.card (Φ × Fin (r + 1)) * ((artinLSeriesCutOutInWeight β r : ℝ) + 1) := by
      simp only [SubringOrderExponentTestData, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have hSqrtIdentity_4 : Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt ((artinLSeriesCutOutInWeight β r : ℝ) + 1) =
        Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
      rw [hMultisetEqNatDegree, Real.sqrt_mul (Nat.cast_nonneg _)]
    have absDiv : Real.sqrt (∑ _x : SubringOrderExponentTestData Φ β r, (5 * ResidueFamilyEstimates.oneInProof sc 2) ^ 2) =
        5 * ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
        Real.sqrt_sq (by positivity), mul_comm]
    have realInProof_51 := unfoldSqrtLeSqrtLe inlInProof_57 hAddEqLeTrans hS0
    have hk1Impl : 0 ≤ ZeroFreeHalfPlane.toFunToLex (∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁) S := by
      unfold ZeroFreeHalfPlane.toFunToLex; exact Real.sqrt_nonneg _
    rw [mul_assoc δ₁, hSqrtIdentity_4, absDiv]
    set A := Real.sqrt (Fintype.card (SubringOrderExponentTestData Φ β r))
    set b : ℝ := (artinLSeriesCutOutInWeight β r : ℝ) + 1
    have hb : 1 ≤ b := by simp only [b]; linarith [(Nat.cast_nonneg (artinLSeriesCutOutInWeight β r) : (0 : ℝ) ≤ artinLSeriesCutOutInWeight β r)]
    have he := hR.eNonneg; have hΛ := hR.hValueNonneg_13
    have h1 : b * e ≤ 10 * b * e * A := by
      have hX : 0 ≤ b * e := by positivity
      calc b * e = (b * e) * 1 := by ring
        _ ≤ (b * e) * (10 * A) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * e * A := by ring
    have h2 : b * Λ * ZeroFreeHalfPlane.toFunToLex (∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁) S ≤
        10 * b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S * A := by
      have hArithmeticFunctionBound : 0 ≤ b * Λ := by positivity
      have hX : 0 ≤ b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S := by positivity
      calc b * Λ * ZeroFreeHalfPlane.toFunToLex (∑ _x : SubringOrderExponentTestData Φ β r, (q₁' : ℝ) / q₁) S
          ≤ b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S := mul_le_mul_of_nonneg_left realInProof_51 hArithmeticFunctionBound
        _ = (b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S) * 1 := by ring
        _ ≤ (b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S) * (10 * A) :=
          mul_le_mul_of_nonneg_left (by linarith) hX
        _ = 10 * b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S * A := by ring
    have h3 : 5 * ResidueFamilyEstimates.oneInProof sc 2 * A ≤ 5 * ResidueFamilyEstimates.oneInProof sc 8 * A := by
      have := mul_le_mul_of_nonneg_right hByIdentity_489 (by positivity : (0 : ℝ) ≤ 5 * A)
      linarith
    have hfin : (2 * δ₁ + 10 * ResidueFamilyEstimates.oneInProof sc 8 + 10 * b * (e + Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S)) * A =
        2 * (δ₁ * A) + 2 * (5 * ResidueFamilyEstimates.oneInProof sc 8 * A) + 10 * b * e * A +
          10 * b * Λ * ZeroFreeHalfPlane.toFunToLex (sc.T ^ (-3 : ℝ)) S * A := by ring
    rw [hfin]
    linarith

end ArtinLSeries.CutOutInWeightImpl.EnvBoxTheory_3
