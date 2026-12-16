module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
public import P.ResidueBoxFamilies.RationalPointProperty.ZModRpowNonneg
public import P.ResidueBoxFamilies.OrderReduction.ExistsNeZeroLog
public import P.ResidueBoxFamilies.OrderReduction.ZModInr
public import P.ResidueBoxFamilies.RampProfiles.HjjMulLeMul
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff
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

section Helpers

variable {σ : Type} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
private theorem ofApplyEqMin_3 (K : σ → MatrixInProof) (θ : ℝ≥0) (h η : ℝ) (α : σ) :
    (matrixInProof_131 θ K α).of_applyInProof h η = fun m μ => min (ofApply h η K α m μ) θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_131, ofApply]
  split_ifs <;> simp

omit [Fintype σ] [DecidableEq σ] in
private theorem matrixEqOfApply_3 {K P : σ → MatrixInProof} {θ : ℝ≥0} (hKP : ∀ α j k, K α j k - θ = P α j k) (h η : ℝ) (α : σ) :
    (P α).of_applyInProof h η = fun m μ => ofApply h η K α m μ - θ := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, ofApply]
  split_ifs
  · exact (hKP α j _).symm
  · simp

omit [Fintype σ] [DecidableEq σ] in
private theorem matrixInProof_952 {K : σ → MatrixInProof} {θ : ℝ≥0} {m : ℕ} {k₀ k₁ : ℤ} (hK : ∀ α, (K α).SubringLamCondition m k₀ k₁) (α : σ) :
    (matrixInProof_131 θ K α).SubringLamCondition m k₀ k₁ := by
  obtain ⟨ha, hle, hz, hs⟩ := hK α
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => ?_⟩
  · simp only [matrixInProof_131]
    exact min_le_min_right θ (ha k hij)
  · simp only [matrixInProof_131]
    exact (min_le_left _ _).trans (hle j k)
  · simp [matrixInProof_131, hz j k hj]
  · refine hs j k fun h0 => hNeInProof ?_
    simp [matrixInProof_131, h0]

omit [Fintype σ] [DecidableEq σ] in
private theorem neZeroLeLog_2 {T lo U : ℝ} (hT : 10 ≤ T) {q : σ → ℕ} [∀ α, NeZero (q α)]
    (hlo : lo + 30 * Real.log T ≤ U) (hLogLeU : ∀ α, Real.log (q α) + 30 * Real.log T ≤ U) :
    ∃ Q : σ → ℕ, (∀ α, NeZero (Q α)) ∧ ∀ α, (q α : ℝ) * T ^ 10 ≤ Q α ∧ lo ≤ Real.log (Q α) ∧
      Real.log (Q α) ≤ U - 10 * Real.log T := by
  have hT0Impl : 0 < T := by linarith
  have hLogBound_42 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
  have hl2Impl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hExpBound_10 : Real.exp (10 * Real.log T) = T ^ 10 := by
    rw [show (10 : ℝ) * Real.log T = ((10 : ℕ) : ℝ) * Real.log T by norm_num, Real.exp_nat_mul,
      Real.exp_log hT0Impl]
  refine ⟨fun α => ⌈Real.exp (max lo (Real.log (q α) + 10 * Real.log T))⌉₊,
    fun α => ⟨(Nat.ceil_pos.2 (Real.exp_pos _)).ne'⟩, fun α => ?_⟩
  set L := max lo (Real.log (q α) + 10 * Real.log T) with hL
  show (q α : ℝ) * T ^ 10 ≤ (⌈Real.exp L⌉₊ : ℝ) ∧ lo ≤ Real.log (⌈Real.exp L⌉₊ : ℝ) ∧
    Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ U - 10 * Real.log T
  have hq0Impl : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hlq : 0 ≤ Real.log (q α) :=
    Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have hE1 : Real.exp L ≤ ⌈Real.exp L⌉₊ := Nat.le_ceil _
  have hE2Impl : (⌈Real.exp L⌉₊ : ℝ) < Real.exp L + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hLogEqLogLeLog_7 : Real.log (q α) + 10 * Real.log T ≤ L := le_max_right _ _
  have hLeMaxLeftIdentity_38 : lo ≤ L := le_max_left _ _
  have hL0Impl : 0 ≤ L := le_trans (by linarith) hLogEqLogLeLog_7
  have hWithZeroIdentity : 1 ≤ Real.exp L := Real.one_le_exp hL0Impl
  have hLU : L ≤ U - 10 * Real.log T - Real.log 2 := max_le (by linarith) (by linarith [hLogLeU α])
  refine ⟨?_, ?_, ?_⟩
  · calc (q α : ℝ) * T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log T) := by
          rw [Real.exp_add, Real.exp_log hq0Impl, hExpBound_10]
      _ ≤ Real.exp L := Real.exp_le_exp.2 hLogEqLogLeLog_7
      _ ≤ _ := hE1
  · calc lo ≤ L := hLeMaxLeftIdentity_38
      _ = Real.log (Real.exp L) := (Real.log_exp L).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos _) hE1
  · calc Real.log (⌈Real.exp L⌉₊ : ℝ) ≤ Real.log (2 * Real.exp L) :=
          Real.log_le_log (lt_of_lt_of_le (Real.exp_pos _) hE1) (by linarith)
      _ = Real.log 2 + L := by rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      _ ≤ U - 10 * Real.log T := by linarith

private theorem castIdentity_14 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {Q : ℕ} [NeZero Q] {a b : ℕ → ℝ → ℝ≥0} (hab : a = b)
    (J : w.AtTopMeasureCondition sc Q a) : (hab ▸ J : w.AtTopMeasureCondition sc Q b).toNeZeroSubmoduleZModDigitsData.toFamImpl = J.toNeZeroSubmoduleZModDigitsData.toFamImpl := by
  subst hab
  rfl

private def zModInr (Q : σ ⊕ σ → ℕ) :
    (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) ≃ ∀ s, ZMod (Q s) :=
  (Equiv.prodComm _ _).trans (Equiv.sumPiEquivProdPi fun s => ZMod (Q s)).symm

private theorem zMod_208 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Q P : σ ⊕ σ → ℕ} [∀ s, NeZero (Q s)] [∀ s, NeZero (P s)]
    (F : ∀ s, FamImpl w (ZMod (Q s))) (hN : ∀ s (X : MixedSampleSpace → ZMod (Q s)), IsUniformLocal X → IsPolarToInvariants ((F s).Y X))
    {y : FamImpl w (∀ s, ZMod (P s))} {δ : ℝ} (h : Le zMod_2 (FamImpl.productSubmodules F) y δ) :
    Le (zMod_192 (Q := fun i => Q (Sum.inr i)) (P := P)) (FamImpl.productSubmodules fun i => F (Sum.inr i)) y δ := by
  classical
  have hBijectiveEqBy : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a => zMod_192 (Q := fun i => Q (Sum.inr i)) (P := P) a d := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inr i)).val : ZMod (Q (Sum.inr i))), ?_⟩⟩
    · funext i
      have := congrFun hab i
      simp only [zMod_192] at this
      exact add_right_cancel this
    · funext i
      simp [zMod_192]
  have hZMod_16 : ∀ d : (∀ s, ZMod (P s)),
      Function.Bijective fun a : (∀ i, ZMod (Q (Sum.inl i))) =>
        fun i => a i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))) := by
    intro d
    refine ⟨fun a b hab => ?_, fun b => ⟨fun i => b i - ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))), ?_⟩⟩
    · funext i
      exact add_right_cancel (congrFun hab i)
    · funext i
      simp
  let act' : (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) → (∀ s, ZMod (P s)) →
      (∀ i, ZMod (Q (Sum.inr i))) × (∀ i, ZMod (Q (Sum.inl i))) := fun a d =>
    (zMod_192 (Q := fun i => Q (Sum.inr i)) (P := P) a.1 d,
      fun i => a.2 i + ((d (Sum.inl i)).val : ZMod (Q (Sum.inl i))))
  have hBijectiveEqProdMap : ∀ d, Function.Bijective fun a => act' a d := fun d => (hBijectiveEqBy d).prodMap (hZMod_16 d)
  have hcomm : ∀ a d, zModInr Q (act' a d) = zMod_2 (zModInr Q a) d := by
    intro a d
    funext s
    cases s <;> rfl
  have h2 := ActHcommTheory.actComapSubmodule h (ResidueGeometry.uniqueApplySymmApply (zModInr Q)) hBijectiveEqProdMap hcomm
  have h3 := pushInProof (hMap_290 := zMod_192 (Q := fun i => Q (Sum.inr i)) (P := P)) hBijectiveEqBy (fun _ _ => rfl) h2
  have h4 : CondSuccCondition (push (comapSubmodule (zModInr Q) (ResidueGeometry.uniqueApplySymmApply (zModInr Q)) (FamImpl.productSubmodules F)))
      (FamImpl.productSubmodules fun i => F (Sum.inr i)) 0 := by
    intro A hA
    obtain ⟨U, hU, hSuppLogBound⟩ := isRatLeSqrt (∀ i, ZMod (Q (Sum.inl i))) hA.1
    have hAU : IsUniformLocal (pairVariables A U) := indepIff.2 ⟨hA, hU, hSuppLogBound.symm⟩
    rw [pushIdentity _ A U hAU]
    have hZImpl : IsUniformLocal fun o => zModInr Q (pairVariables A U o) :=
      ExportDependsOnTheory.submoduleIndep hAU (zModInr Q)
    have hZ' := (iffCardSubmoduleIndep (E := fun s o => zModInr Q (pairVariables A U o) s)).1 hZImpl
    obtain ⟨K, hK, hmem, hKN⟩ := matrixConditionMembership (W := w.A.toGaussianGeometry) hZ'.2
      (x := fun s => (F s).Y fun o => zModInr Q (pairVariables A U o) s)
      (fun s => ⟨hN s _ (hZ'.1 s), (F s).fix _ (hZ'.1 s)⟩)
    have hsplit := spanIdentity_30 hK hmem
    have hL : (FamImpl.productSubmodules fun i => F (Sum.inl i)).Y U ∈ K := spanMembership_8 hK _ fun i => hmem (Sum.inl i)
    have hFamIdentity_6 := (FamImpl.productSubmodules fun i => F (Sum.inl i)).fix U hU
    have hSubmoduleMatrixEqBy := (FamImpl.productSubmodules fun i => F (Sum.inr i)).fix A hA
    have hY : (comapSubmodule (zModInr Q) (ResidueGeometry.uniqueApplySymmApply (zModInr Q)) (FamImpl.productSubmodules F)).Y (pairVariables A U) =
        (FamImpl.productSubmodules fun i => F (Sum.inl i)).Y U ⊞₂ (FamImpl.productSubmodules fun i => F (Sum.inr i)).Y A := hsplit
    rw [hY, projectionToBaseCongrMatrixEq hSuppLogBound (ExportDependsOnTheory.submoduleInjectiveSubmodule A) (hKN _ hL) hFamIdentity_6 hSubmoduleMatrixEqBy, InjInjectivePadicValNatData.vIdentity_5 hSubmoduleMatrixEqBy,
      dist_self]
  simpa using actInProof_3 h3 h4

end Helpers

theorem existsMatrixNeZero_3 : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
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
    RationalPointInProof u R D o → ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η K) u lo U δ →
    (∀ ζ : ∀ α, NeZeroFamZModCellData w sc (q₁ α) (ofApply h η P' α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le zMod_2 u (FamImpl.productSubmodules fun α => (ζ α).toFamImpl) (δ₁ * Real.sqrt (Fintype.card σ))) →
    distLeAdd u S Λ e₀ → (∑ α, Real.log (q α) ≤ S) → (∑ α, Real.log (qx α) ≤ S) →
    ElimBoundHRData SubmoduleSystemMatrixCondition S₁ realInProof_39 → 1 ≤ s → s ≤ S₁ → Real.log ((∏ α, (q α : ℝ)) * ∏ α, (qx α : ℝ)) ≤ s ^ 2 →
    R ≤ S₁ → D ≤ SubmoduleSystemMatrixCondition / 10 ^ 9 →
    (∀ (naturalInProof_43 : σ → ℕ) [∀ i, NeZero (naturalInProof_43 i)], (∀ i, (qx i : ℝ) * sc.T ^ 10 ≤ naturalInProof_43 i) →
        (∀ i, lo ≤ Real.log (naturalInProof_43 i) ∧ Real.log (naturalInProof_43 i) ≤ U - 10 * Real.log sc.T) → ∀ J : ∀ i, w.AtTopMeasureCondition sc (naturalInProof_43 i) (ofApply h η P i),
          Le zMod_192 (FamImpl.productSubmodules fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl) (ResidueFamilyEstimates.famZMod_8 θ qx u)
            ((δ + ResidueFamilyEstimates.oneInProof sc 4) * Real.sqrt (Fintype.card (σ ⊕ σ)))) := by
  refine ⟨0, fun c _ => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ K P' P q qx q₁ q₁' q₃ Q _ _ _ _ _ _ R D o ε δ δ₁ S Λ e₀ SubmoduleSystemMatrixCondition S₁ realInProof_39 s θ u
    hT _ hSup hK _ hP expInProof_156 hOneLeExp hKP _ hcard hUT hlo _ hz1Impl hLogLeU hzcImpl evalDerivative_2 _ sumPiEquivProdPiInProof _ hValueNonneg_42 _ _ _ _ hAlgebraMapIffValuation _ _ _ _ _ _ _ _ _ _ naturalInProof_43 _ realInProof_53
    hQInProof_8 J
  have hExpBound_10 : (10 : ℝ) ≤ sc.T := le_trans (le_self_pow₀ (by norm_num) (by norm_num)) hT.1
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  have hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
    nlinarith
  have hpowImpl : ∀ k : ℕ, (1 : ℝ) ≤ sc.T ^ k := fun k => one_le_pow₀ coefficientNormInProof
  have hPowIdentity_358 : ∀ α, (qx α : ℝ) * sc.T ^ 4 ≤ q α := fun α => by
    have h4 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have h0 : (0 : ℝ) ≤ qx α := Nat.cast_nonneg _
    nlinarith [evalDerivative_2 α]
  have hp : ∀ α m μ, ofApply h η K α m μ ≤ 1 := by
    intro α j μ
    simp only [ofApply, MatrixInProof.of_applyInProof]
    split_ifs
    · exact (hK α).2.1 _ _
    · exact zero_le_one
  have hex : ∀ (Q' : σ → ℕ) [∀ α, NeZero (Q' α)], (∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q' α) →
      (∀ α, lo ≤ Real.log (Q' α) ∧ Real.log (Q' α) ≤ U + 30 * Real.log sc.T) →
      ∀ α, Nonempty (w.AtTopMeasureCondition sc (Q' α) (ofApply h η K α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => min (ofApply h η K α m μ) θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) (fun m μ => ofApply h η K α m μ - θ)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) ((1 / 2 : ℝ≥0) • ofApply h η K α)) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) ((1 / 2 : ℝ≥0) • (ofApply h η K α + fun m μ => min (ofApply h η K α m μ) θ))) ∧
        Nonempty (w.AtTopMeasureCondition sc (Q' α) ((1 / 2 : ℝ≥0) • (ofApply h η K α + fun m μ => ofApply h η K α m μ - θ))) := by
    intro Q' _ _ hQ' α
    refine ⟨(hSup (K α) (hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← ofApplyEqMin_3 K θ h η α]
      exact (hSup _ (matrixInProof_952 hK α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · rw [← matrixEqOfApply_3 hKP h η α]
      exact (hSup (P α) (hP α)).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [ofApply]
      rw [← RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_5]
      exact (hSup _ (RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.hjjMulLeMul (hK α) (by norm_num))).1 (Q' α) (hQ' α).1 (hQ' α).2
    · simp only [ofApply]
      rw [← RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_7]
      exact (hSup _ (RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (hK α) (RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.hjjMinLeMin (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
    · simp only [ofApply]
      rw [← RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.ofApplyIdentity_6]
      exact (hSup _ (RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.h1H2 (hK α) (RampProfiles.PowLeNamesTheory.HjjMinLeMinTheory.hjjTsubLeTsubRight (hK α) θ))).1 (Q' α)
        (hQ' α).1 (hQ' α).2
  have hcell : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (qx α) (fun m μ => ofApply h η K α m μ - θ), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α
    rw [← matrixEqOfApply_3 hKP h η α]
    have hq3 : (0 : ℝ) < q₃ α := Nat.cast_pos.2 (NeZero.pos _)
    have hValuationEqBy_5 : (q₃ α : ℝ) ≤ qx α :=
      calc (q₃ α : ℝ) ≤ q₃ α * sc.T ^ c := le_mul_of_one_le_right hq3.le (hpowImpl c)
        _ ≤ q₁' α := hValueNonneg_42 α
        _ ≤ q₁' α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (hpowImpl 10)
        _ ≤ qx α := sumPiEquivProdPiInProof α
    have hxq : (qx α : ℝ) ≤ q α :=
      calc (qx α : ℝ) ≤ qx α * sc.T ^ 10 := le_mul_of_one_le_right (Nat.cast_nonneg _) (hpowImpl 10)
        _ ≤ q α := evalDerivative_2 α
    have l1 := Real.log_le_log hq3 hValuationEqBy_5
    have l2Impl := Real.log_le_log (hq3.trans_le hValuationEqBy_5) hxq
    exact (hSup (P α) (hP α)).2 (qx α) ((hzcImpl α).trans l1) (by linarith [hLogLeU α])
  have hA := ResidueFamilyEstimates.elimGtFamZMod hT hσ hUT hOneLeExp expInProof_156 hp hPowIdentity_358 hLogLeU u hex hcell hAlgebraMapIffValuation
  obtain ⟨QL, hHQ_5, hLogLeJ⟩ := neZeroLeLog_2 hExpBound_10 hlo hLogLeU
  have hHQ_2 := hex QL (fun i => (hLogLeJ i).1) (fun i => ⟨(hLogLeJ i).2.1, by linarith [(hLogLeJ i).2.2]⟩)
  have hPe : ∀ i, ofApply h η P i = fun m μ => ofApply h η K i m μ - θ := fun i => matrixEqOfApply_3 hKP h η i
  let hSubGt_5 : ∀ i, w.AtTopMeasureCondition sc (naturalInProof_43 i) (fun m μ => ofApply h η K i m μ - θ) := fun i => hPe i ▸ J i
  let J' : ∀ s, w.AtTopMeasureCondition sc (Sum.elim QL naturalInProof_43 s) (Sum.elim (fun α m μ => min (ofApply h η K α m μ) θ)
      (fun α m μ => ofApply h η K α m μ - θ) s) := fun s =>
    match s with
    | Sum.inl i => (hHQ_2 i).2.1.some
    | Sum.inr i => hSubGt_5 i
  have h1 := hA (Sum.elim QL naturalInProof_43)
    (fun s => match s with
      | Sum.inl i => (hLogLeJ i).1
      | Sum.inr i => realInProof_53 i)
    (fun s => match s with
      | Sum.inl i => (hLogLeJ i).2
      | Sum.inr i => hQInProof_8 i) J'
  have hN : ∀ s (X : MixedSampleSpace → ZMod (Sum.elim QL naturalInProof_43 s)), IsUniformLocal X → IsPolarToInvariants ((J' s).toNeZeroSubmoduleZModDigitsData.toFamImpl.Y X) := by
    intro s X hX
    exact matrixCondition_2 ((J' s).toNeZeroSubmoduleZModDigitsData.toFamImpl.mean X hX)
  have h2 := zMod_208 (fun s => (J' s).toNeZeroSubmoduleZModDigitsData.toFamImpl) hN h1
  have hfam : (fun i => (J' (Sum.inr i)).toNeZeroSubmoduleZModDigitsData.toFamImpl) = fun i => (J i).toNeZeroSubmoduleZModDigitsData.toFamImpl :=
    funext fun i => castIdentity_14 (hPe i) (J i)
  rw [hfam] at h2
  refine actInProof h2 (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  have ltTransPolynomialIdentityLt : ResidueFamilyEstimates.artinLSeries_4 sc ≤ ResidueFamilyEstimates.oneInProof sc 4 := by
    unfold ResidueFamilyEstimates.artinLSeries_4 ResidueFamilyEstimates.oneInProof
    exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  linarith

end ArtinLSeries.CutOutInWeightImpl.SumPiEquivProdPiMinLeMinRightTheory
