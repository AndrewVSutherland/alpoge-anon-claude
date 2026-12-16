module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.ExistsOneDivInvAnti
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
public import P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.BoxShearEstimates

section sumPiEquivProdPiInProof_7

variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem existsArtinLSeriesCutOutInWeight {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (ζ : NeZeroFamZModCellData w sc n a) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) : ∃ ζ' : NeZeroFamZModCellData w sc n b, ζ'.toFamImpl = ζ.toFamImpl ∧ ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' := by
  subst hab
  exact ⟨ζ, rfl, hζ⟩

private theorem comapSubmoduleGtZMod {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Q : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] (F : ∀ s, FamImpl w (ZMod (Q s))) :
    CondSuccCondition (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (ResidueGeometry.uniqueApplySymmApply _)
        (FamImpl.box (FamImpl.productSubmodules fun i => F (Sum.inl i)) (FamImpl.productSubmodules fun i => F (Sum.inr i)))) (FamImpl.productSubmodules F) 0 := by
  intro X hX
  have hZ' := (iffCardSubmoduleIndep (E := fun s o => X o s)).1 hX
  obtain ⟨K, hK, hmem, -⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hZ'.2
    (x := fun s => (F s).Y fun o => X o s)
    (fun s => ⟨matrixCondition_2 ((F s).mean _ (hZ'.1 s)), (F s).fix _ (hZ'.1 s)⟩)
  have hsplit := spanIdentity_30 hK hmem
  have hL : (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)) (ResidueGeometry.uniqueApplySymmApply _)
        (FamImpl.box (FamImpl.productSubmodules fun i => F (Sum.inl i)) (FamImpl.productSubmodules fun i => F (Sum.inr i)))).Y X =
      boxSum Finset.univ (fun i => (F (Sum.inl i)).Y fun o => X o (Sum.inl i)) ⊞₂
        boxSum Finset.univ (fun i => (F (Sum.inr i)).Y fun o => X o (Sum.inr i)) := rfl
  have hR : (FamImpl.productSubmodules F).Y X = boxSum Finset.univ (fun s => (F s).Y fun o => X o s) := rfl
  rw [hL, hR, hsplit, dist_self]

end sumPiEquivProdPiInProof_7

section sumPiEquivProdPiInProof_3

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem matrixEqMin_14 (K : σ → MatrixInProof) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (matrixInProof_131 θ K α).of_applyInProof h η = fun m μ => min (ofApply h η K α m μ) θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_131, ofApply]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem ofApplyIdentity_18 {K P : σ → MatrixInProof} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).of_applyInProof h η = fun m μ => ofApply h η K α m μ - θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, ofApply]
  split_ifs
  · exact (hKP α j _).symm
  · simp

private lemma matrixGt_67 {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.SubringLamCondition m k₀ k₁) (f : ℝ≥0 → ℝ≥0) (hf : Monotone f)
    (rEqZero : f 0 = 0) (hf1 : ∀ x, x ≤ 1 → f x ≤ 1) : MatrixInProof.SubringLamCondition (fun j k => f (P j k)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k => hf.comp_antitone (h1 k), fun j k => hf1 _ (h2 j k), fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp [h3 j k hj, rEqZero]
  · exact h4 j k fun h => hNeInProof (by simp [h, rEqZero])

private lemma matrixIdentity_910 (P : MatrixInProof) (h η : ℝ) (f : ℝ≥0 → ℝ≥0) (rEqZero : f 0 = 0) :
    MatrixInProof.of_applyInProof (fun j k => f (P j k)) h η = fun j μ => f (MatrixInProof.of_applyInProof P h η j μ) := by
  funext j μ
  unfold MatrixInProof.of_applyInProof
  split_ifs <;> simp [rEqZero]

private lemma expPos_27 (t : ℝ) (ht : 0 ≤ t) :
    ∃ Q : ℕ, 0 < Q ∧ Real.exp t ≤ Q ∧ Real.log Q ≤ t + Real.log 2 := by
  refine ⟨⌈Real.exp t⌉₊, Nat.ceil_pos.mpr (Real.exp_pos t), Nat.le_ceil _, ?_⟩
  have h1 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
  have h2 : (⌈Real.exp t⌉₊ : ℝ) ≤ 2 * Real.exp t := by
    have := Nat.ceil_lt_add_one (Real.exp_pos t).le
    linarith
  have h3 : (0 : ℝ) < ⌈Real.exp t⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr (Real.exp_pos t)
  calc Real.log ⌈Real.exp t⌉₊ ≤ Real.log (2 * Real.exp t) := Real.log_le_log h3 h2
    _ = t + Real.log 2 := by
      rw [Real.log_mul two_ne_zero (Real.exp_pos t).ne', Real.log_exp]; ring

private lemma sqrtBound_59 {x n : ℝ} (hn : 0 ≤ n) (h : 0 ≤ x * Real.sqrt n) :
    x * Real.sqrt n ≤ x * Real.sqrt (n + n) := by
  rcases (Real.sqrt_nonneg n).eq_or_lt with h0 | h0
  · have hn0Impl : n = 0 := (Real.sqrt_eq_zero hn).1 h0.symm
    simp [hn0Impl]
  · have hx : 0 ≤ x := by
      by_contra hx
      have := mul_neg_of_neg_of_pos (not_le.1 hx) h0
      linarith
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) hx

end sumPiEquivProdPiInProof_3

theorem existsMatrixNeZero_6 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {K P' P : σ → MatrixInProof} {q qx q₁ q₁' q₃ Q : σ → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (qx α)] [∀ α, NeZero (q₁ α)] [∀ α, NeZero (q₁' α)] [∀ α, NeZero (q₃ α)] [∀ α, NeZero (Q α)]
    {R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s : ℝ} (θ : ℝ≥0) (u : FamImpl w (∀ α, ZMod (q α))),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (K α).SubringLamCondition m k₀ k₁) → (∀ α, (P' α).SubringLamCondition m k₀ k₁) → (∀ α, (P α).SubringLamCondition m k₀ k₁) → (sc.T)⁻¹ ≤ θ → θ ≤ 1 →
    (∀ α j k, K α j k - θ = P α j k) → (∀ α j k, P' α j k - θ = P α j k) →
    2 * (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    lo + 30 * Real.log sc.T ≤ U → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) → (∀ α, zc ≤ Real.log (q₃ α)) →
    (∀ α, (qx α : ℝ) * sc.T ^ 10 ≤ q α) → (∀ α, (q₁ α : ℝ) * sc.T ^ 10 ≤ q α) →
    (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ qx α) → (∀ α, (q₁' α : ℝ) * sc.T ^ 10 ≤ q₁ α) →
    (∀ α, (q₃ α : ℝ) * sc.T ^ c ≤ q₁' α) → (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α) →
    (∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) →
    (∀ J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η K α),
      CondSuccCondition u (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ε * Real.sqrt (Fintype.card σ))) →
    (∀ α, lo ≤ Real.log (q α)) →
    RationalPointInProof u R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η K) u lo U δ →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₁ α) (ofApply h η P' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))) →
    distLeAdd u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → R + 200 * (θ + 2) * s * (1 + Real.log (s / realInProof_39)) + 20 ≤ S₁ → D ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    ∃ st : mvPolynomialInProof_2 w sc h η (Sum.elim (matrixInProof_131 θ K) P) (Sum.elim q qx) (D + 20 * S₁ ^ 6 * Real.log SubmoduleSystemMatrixCondition)
        (R + 200 * (θ + 2) * s * (1 + Real.log (s / realInProof_39)) + 20) (o + (20 + 4 * θ) * realInProof_39) (ε + ResidueFamilyEstimates.artinLSeries_4 sc),
      st.y = ResidueFamilyEstimates.famZMod_8 θ qx u := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s θ u
    hT _ hSup hK _ hP hValuePos_26 hOneLeExp hKP _ hcard hUT hlo _ hz1Impl hLogLeU hzcImpl evalDerivative_2 _ sumPiEquivProdPiInProof _ hValueNonneg_42 _ _ valuationAlgebraMap_5 hLogIdentity_92 logHeightLeNum _ _ _ _ _
    hAddLeFoldl hs1 hsS logInProof_155 hRS hR' hDS
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hLogIdentity_3 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have pos : ∀ (n : ℕ) [NeZero n], (0 : ℝ) < n := fun n _ => Nat.cast_pos.mpr (NeZero.pos n)
  have hpowImpl : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ coefficientNormInProof
  have hPowIdentity_358 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [evalDerivative_2 α]
  have hxq : ∀ α, (qx α : ℝ) ≤ q α := fun α => by nlinarith [pos (qx α), evalDerivative_2 α, hpowImpl 10]
  have hValuationEqBy_5 : ∀ α, (q₃ α : ℝ) ≤ qx α := fun α => by
    have a1 : (q₃ α : ℝ) ≤ q₁' α := by nlinarith [pos (q₃ α), hValueNonneg_42 α, hpowImpl c]
    have a2 : (q₁' α : ℝ) ≤ qx α := by nlinarith [pos (q₁' α), sumPiEquivProdPiInProof α, hpowImpl 10]
    linarith
  have hLogIdentity_158 : ∀ α, zc ≤ Real.log (qx α) := fun α => (hzcImpl α).trans (Real.log_le_log (pos _) (hValuationEqBy_5 α))
  have hLogEqBy_100 : ∀ α, zc ≤ Real.log (q α) := fun α => (hLogIdentity_158 α).trans (Real.log_le_log (pos _) (hxq α))
  have hDifferentiableAtIdentity : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have hUx : ∀ α, Real.log (qx α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (pos _) (hxq α)).trans (hDifferentiableAtIdentity α)
  have hLogLePow_13 : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => by linarith [hLogLeU α]
  have hMonotoneNeZero_2 : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      lo ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      Nonempty (w.AtTopMeasureCondition sc n fun j μ => f (ofApply h η K α j μ)) := by
    intro f hf rEqZero hf1 α n _ h1 h2
    have := (hSup _ (matrixGt_67 (hK α) f hf rEqZero hf1)).1 n h1 h2
    rwa [matrixIdentity_910 _ _ _ f rEqZero] at this
  have hMonotoneNeZero : ∀ (f : ℝ≥0 → ℝ≥0), Monotone f → f 0 = 0 → (∀ x, x ≤ 1 → f x ≤ 1) → ∀ α (n : ℕ) [NeZero n],
      zc ≤ Real.log n → Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : NeZeroFamZModCellData w sc n (fun j μ => f (ofApply h η K α j μ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro f hf rEqZero hf1 α n _ h1 h2
    have := (hSup _ (matrixGt_67 (hK α) f hf rEqZero hf1)).2 n h1 h2
    rwa [matrixIdentity_910 _ _ _ f rEqZero] at this
  have hExpEqPow_3 : ∀ x : ℝ, 0 < x → Real.exp (Real.log x + 10 * Real.log sc.T) = x * sc.T ^ 10 := fun x hx => by
    rw [Real.exp_add, Real.exp_log hx, show (10 : ℝ) * Real.log sc.T = ((10 : ℕ) : ℝ) * Real.log sc.T by norm_num,
      Real.exp_nat_mul, Real.exp_log hT0Impl]
  choose Q₀ hPosOfNeZeroIdentity_5 expPosMax expPosMax_2 using fun α => expPos_27 (max lo (Real.log (q α) + 10 * Real.log sc.T))
    (le_max_of_le_right (by have := Real.log_natCast_nonneg (q α); linarith))
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hPosOfNeZeroIdentity_5 α).ne'⟩
  have hExpBound_15 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => by
    rw [← hExpEqPow_3 _ (pos _)]
    exact (Real.exp_le_exp.mpr (le_max_right _ _)).trans (expPosMax α)
  have hLogIdentity_132 : ∀ α, lo ≤ Real.log (Q₀ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (expPosMax α)
    rw [Real.log_exp] at this
    exact (le_max_left _ _).trans this
  have hLogIdentity_260 : ∀ α, Real.log (Q₀ α) ≤ U - 20 * Real.log sc.T + Real.log 2 := fun α => by
    have h1 := expPosMax_2 α
    have h2 : max lo (Real.log (q α) + 10 * Real.log sc.T) ≤ U - 20 * Real.log sc.T :=
      max_le (by linarith) (by linarith [hLogLeU α])
    linarith
  choose Q₂ hPosOfNeZeroIdentity_4 expPosLog expPosLog_2 using fun α => expPos_27 (Real.log (Q₀ α) + 10 * Real.log sc.T)
    (by have := Real.log_natCast_nonneg (Q₀ α); linarith)
  have : ∀ α, NeZero (Q₂ α) := fun α => ⟨(hPosOfNeZeroIdentity_4 α).ne'⟩
  have hLeCeilIdentity_6 : ∀ α, (Q₀ α : ℝ) * sc.T ^ 10 ≤ Q₂ α := fun α => by
    rw [← hExpEqPow_3 _ (pos _)]; exact expPosLog α
  have hExpEqCastPow : ∀ α, lo ≤ Real.log (Q₂ α) := fun α => by
    have := Real.log_le_log (Real.exp_pos _) (expPosLog α)
    rw [Real.log_exp] at this
    linarith [hLogIdentity_132 α]
  have hLogIdentity_61 : ∀ α, Real.log (Q₀ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogIdentity_260 α]
  have hLogLeU_2 : ∀ α, Real.log (Q₂ α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [expPosLog_2 α, hLogIdentity_260 α]
  have logInProof_167 : ∀ α, Real.log (Q₀ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogIdentity_61 α).trans hUT
  have hLogLePow_18 : ∀ α, Real.log (Q₂ α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogLeU_2 α).trans hUT
  have hMonotoneEqMinLeMinRight : Monotone fun x : ℝ≥0 => min x θ := fun x y hxy => min_le_min_right θ hxy
  have hMonotoneEqTsubLeTsubRight : Monotone fun x : ℝ≥0 => x - θ := fun x y hxy => tsub_le_tsub_right hxy θ
  have hMonotoneEqDsimp : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * x := fun x y hxy => mul_le_mul_of_nonneg_left hxy zero_le
  have kappa10Impl : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + min x θ) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (min_le_min_right θ hxy)) zero_le
  have hMonotoneIdentity_3 : Monotone fun x : ℝ≥0 => (1 / 2 : ℝ≥0) * (x + (x - θ)) := fun x y hxy =>
    mul_le_mul_of_nonneg_left (add_le_add hxy (tsub_le_tsub_right hxy θ)) zero_le
  have hMinEqMinLeLeft_2 : ∀ x : ℝ≥0, x ≤ 1 → min x θ ≤ 1 := fun x hx => (min_le_left _ _).trans hx
  have limUnderAtTop_2 : ∀ x : ℝ≥0, x ≤ 1 → x - θ ≤ 1 := fun x hx => tsub_le_self.trans hx
  have hMulIdentity_124 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * x ≤ 1 := fun x hx =>
    (mul_le_of_le_one_left zero_le (by norm_num)).trans hx
  have kappa6Impl : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + min x θ) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + min x θ) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx ((min_le_left _ _).trans hx)) zero_le
      _ = 1 := by norm_num
  have hAddIdentity_110 : ∀ x : ℝ≥0, x ≤ 1 → (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ 1 := fun x hx =>
    calc (1 / 2 : ℝ≥0) * (x + (x - θ)) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hx (tsub_le_self.trans hx)) zero_le
      _ = 1 := by norm_num
  let J : ∀ α, w.AtTopMeasureCondition sc (q α) (ofApply h η K α) := fun α =>
    (hMonotoneNeZero_2 id monotone_id rfl (fun _ hx => hx) α (q α) (hLogIdentity_92 α) (hDifferentiableAtIdentity α)).some
  choose sideMatrix sumPiEquivProdPiInProof_10 hSubfieldIdentity using fun α => ResidueFamilyEstimates.existsOneDivInvAnti hT (hLogLePow_13 α) (J α)
  choose hMinGt hPowEqOne using fun α => hMonotoneNeZero _ hMonotoneEqMinLeMinRight (by simp) hMinEqMinLeLeft_2 α (q α) (hLogEqBy_100 α) (hDifferentiableAtIdentity α)
  choose minInProof_12 minInProof_13 using fun α => hMonotoneNeZero _ hMonotoneEqTsubLeTsubRight (by simp) limUnderAtTop_2 α (qx α) (hLogIdentity_158 α) (hUx α)
  choose minInProof_14 minInProof_15 using fun α => hMonotoneNeZero _ hMonotoneEqTsubLeTsubRight (by simp) limUnderAtTop_2 α (q α) (hLogEqBy_100 α) (hDifferentiableAtIdentity α)
  choose minInProof_17 minInProof_16 using fun α => hMonotoneNeZero _ hMonotoneEqDsimp (by simp) hMulIdentity_124 α (q α) (hLogEqBy_100 α) (hDifferentiableAtIdentity α)
  choose minInProof_18 minInProof_19 using fun α => hMonotoneNeZero _ kappa10Impl (by simp) kappa6Impl α (q α) (hLogEqBy_100 α) (hDifferentiableAtIdentity α)
  choose minInProof_20 minInProof_21 using fun α => hMonotoneNeZero _ hMonotoneIdentity_3 (by simp) hAddIdentity_110 α (q α) (hLogEqBy_100 α) (hDifferentiableAtIdentity α)
  have hCutEqMin := ResidueFamilyEstimates.neZeroCard_2 (a := ofApply h η K) hValuePos_26 hOneLeExp hT hσ sideMatrix hMinGt minInProof_12 minInProof_14 hSubfieldIdentity hPowEqOne minInProof_13 minInProof_15 minInProof_17 minInProof_18 minInProof_20
    minInProof_16 minInProof_19 minInProof_21 hPowIdentity_358 hExpBound_15 logInProof_167
    (fun α => ⟨hMonotoneNeZero_2 id monotone_id rfl (fun _ hx => hx) α (Q₀ α) (hLogIdentity_132 α) (hLogIdentity_61 α),
      hMonotoneNeZero_2 _ hMonotoneEqMinLeMinRight (by simp) hMinEqMinLeLeft_2 α (Q₀ α) (hLogIdentity_132 α) (hLogIdentity_61 α),
      hMonotoneNeZero_2 _ hMonotoneEqTsubLeTsubRight (by simp) limUnderAtTop_2 α (Q₀ α) (hLogIdentity_132 α) (hLogIdentity_61 α)⟩)
    (fun α => ⟨hMonotoneNeZero_2 _ hMonotoneEqDsimp (by simp) hMulIdentity_124 α (Q₀ α) (hLogIdentity_132 α) (hLogIdentity_61 α),
      hMonotoneNeZero_2 _ kappa10Impl (by simp) kappa6Impl α (Q₀ α) (hLogIdentity_132 α) (hLogIdentity_61 α),
      hMonotoneNeZero_2 _ hMonotoneIdentity_3 (by simp) hAddIdentity_110 α (Q₀ α) (hLogIdentity_132 α) (hLogIdentity_61 α)⟩)
    Q₂ hLeCeilIdentity_6 hLogLePow_18 (fun α => hMonotoneNeZero_2 _ hMonotoneEqMinLeMinRight (by simp) hMinEqMinLeLeft_2 α (Q₂ α) (hExpEqCastPow α) (hLogLeU_2 α))
  have hFamEqBy_11 : CondSuccCondition u (FamImpl.productSubmodules fun α => (sideMatrix α).toFamImpl) (ε * Real.sqrt (Fintype.card σ)) := by
    have e : (fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) = fun α => (sideMatrix α).toFamImpl := funext fun α => (sumPiEquivProdPiInProof_10 α).symm
    have := valuationAlgebraMap_5 J
    rwa [e] at this
  have h1 := ArtinLSeries.ResidueFamilyEstimates.CondSuccCondition.famZMod_4 (q' := qx) θ hFamEqBy_11
  have hSLImpl : ∀ i, ∃ ζ' : NeZeroFamZModCellData w sc (q i) ((matrixInProof_131 θ K i).of_applyInProof h η), ζ'.toFamImpl = (hMinGt i).toFamImpl ∧ ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' :=
    fun i => existsArtinLSeriesCutOutInWeight (matrixEqMin_14 K θ h η i).symm (hMinGt i) (hPowEqOne i)
  have hSR : ∀ i, ∃ ζ' : NeZeroFamZModCellData w sc (qx i) ((P i).of_applyInProof h η), ζ'.toFamImpl = (minInProof_12 i).toFamImpl ∧ ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ' :=
    fun i => existsArtinLSeriesCutOutInWeight (ofApplyIdentity_18 hKP h η i).symm (minInProof_12 i) (minInProof_13 i)
  choose hAddValuation_19 sumPiEquivProdPiInProof_8 sumPiEquivProdPiInProof_11 using hSLImpl
  choose minInProof_28 sumPiEquivProdPiInProof_9 sumPiEquivProdPiInProof_4 using hSR
  let elimOfApply : ∀ s, NeZeroFamZModCellData w sc (Sum.elim q qx s) ((Sum.elim (matrixInProof_131 θ K) P s).of_applyInProof h η) := fun s =>
    match s with
    | Sum.inl i => hAddValuation_19 i
    | Sum.inr i => minInProof_28 i
  have hAlgebraMapEqIntermediateField : (θ : ℝ) ≤ S₁ := by
    have : (θ : ℝ) ≤ 1 := by exact_mod_cast hOneLeExp
    linarith
  have hRationalPointUnivCard := ResidueFamilyEstimates.rationalPointFamZMod_2 (q' := qx) hAddLeFoldl θ hAlgebraMapEqIntermediateField hs1 hsS logInProof_155 hRS hR' hDS logHeightLeNum
  have h3 := comapSubmoduleGtZMod (Q := Sum.elim q qx) (fun s => (elimOfApply s).toFamImpl)
  have eL : (FamImpl.productSubmodules fun i => (elimOfApply (Sum.inl i)).toFamImpl : FamImpl w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) = (FamImpl.productSubmodules fun i => (hMinGt i).toFamImpl : FamImpl w (∀ i, ZMod (Sum.elim q qx (Sum.inl i)))) :=
    congrArg FamImpl.productSubmodules (funext fun i => sumPiEquivProdPiInProof_8 i)
  have eRImpl : (FamImpl.productSubmodules fun i => (elimOfApply (Sum.inr i)).toFamImpl : FamImpl w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) = (FamImpl.productSubmodules fun i => (minInProof_12 i).toFamImpl : FamImpl w (∀ i, ZMod (Sum.elim q qx (Sum.inr i)))) :=
    congrArg FamImpl.productSubmodules (funext fun i => sumPiEquivProdPiInProof_9 i)
  refine ⟨⟨elimOfApply, fun s => ?_, ResidueFamilyEstimates.famZMod_8 θ qx u, rationalPointComapSubmodule _ hRationalPointUnivCard, fun X hX => ?_⟩, rfl⟩
  · cases s with
    | inl i => exact sumPiEquivProdPiInProof_11 i
    | inr i => exact sumPiEquivProdPiInProof_4 i
  · have a1 := CondSuccCondition.comapSubmodule (ResidueGeometry.uniqueApplySymmApply (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) h1 X hX
    have a2 := CondSuccCondition.comapSubmodule (ResidueGeometry.uniqueApplySymmApply (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q qx s))) hCutEqMin X hX
    have a3 := h3 X hX
    rw [eL, eRImpl] at a3
    have t := (dist_triangle _ _ _).trans (add_le_add a1 ((dist_triangle _ _ _).trans (add_le_add a2 a3)))
    refine t.trans ?_
    rw [Fintype.card_sum, Nat.cast_add, add_zero, ← add_mul]
    exact sqrtBound_59 (Nat.cast_nonneg _) (by rw [add_mul]; linarith [dist_nonneg.trans t])

end ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory
