module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.RampProfiles.FamZMod
import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
import P.ResidueBoxFamilies.UniformVariables.ActGt
import P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition
import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp
import P.GaloisPrimeEstimates.DigitExpansions.SpanIdentity
import P.ResidueBoxFamilies.OrderReduction.LogBound

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private def MonotoneCondition_7 (f : ℝ≥0 → ℝ≥0) : Prop := f 0 = 0 ∧ Monotone f ∧ ∀ x ≤ 1, f x ≤ 1

private def matrixInProof_652 (f : ℝ≥0 → ℝ≥0) (P : MatrixInProof) : MatrixInProof := fun j k => f (P j k)

private theorem matrixEqOfApply_5 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : MatrixInProof) (h η : ℝ) :
    (matrixInProof_652 f P).of_applyInProof h η = fun j μ => f (P.of_applyInProof h η j μ) := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_652]; split_ifs <;> simp [hf]

private theorem matrixInProof_564 {f : ℝ≥0 → ℝ≥0} (hf : MonotoneCondition_7 f) {P : MatrixInProof} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : P.SubringLamCondition m k₀ k₁) : (matrixInProof_652 f P).SubringLamCondition m k₀ k₁ := by
  obtain ⟨rEqZero, hfm, hf1⟩ := hf
  obtain ⟨ha, hl, hz, hs⟩ := hP
  refine ⟨fun k => hfm.comp_antitone (ha k), fun j k => hf1 _ (hl j k), fun j k hj => ?_,
    fun j k hNeInProof => hs j k fun h0 => hNeInProof ?_⟩
  · simp [matrixInProof_652, hz j k hj, rEqZero]
  · simp [matrixInProof_652, h0, rEqZero]

private theorem monotoneConditionGtMin (θ : ℝ≥0) : MonotoneCondition_7 fun x => min x θ :=
  ⟨by simp, fun _ _ h => min_le_min_right θ h, fun x hx => (min_le_left x θ).trans hx⟩

private theorem monotoneConditionGtSub (θ : ℝ≥0) : MonotoneCondition_7 fun x => x - θ :=
  ⟨by simp, fun _ _ h => tsub_le_tsub_right h θ, fun x hx => tsub_le_self.trans hx⟩

private theorem monotoneConditionGtMul : MonotoneCondition_7 fun x => (1 / 2 : ℝ≥0) * x := by
  refine ⟨by simp, fun a b hab => mul_le_mul_of_nonneg_left hab zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * x ≤ (1 / 2) * 1 := mul_le_mul_of_nonneg_left hx zero_le
    _ ≤ 1 := by norm_num

private theorem monotoneConditionGtAdd {g : ℝ≥0 → ℝ≥0} (hg : MonotoneCondition_7 g) :
    MonotoneCondition_7 fun x => (1 / 2 : ℝ≥0) * (x + g x) := by
  obtain ⟨h0, hm, h1⟩ := hg
  refine ⟨by simp [h0], fun a b hab => mul_le_mul_of_nonneg_left (add_le_add hab (hm hab)) zero_le, fun x hx => ?_⟩
  calc (1 / 2 : ℝ≥0) * (x + g x) ≤ (1 / 2) * (1 + 1) := mul_le_mul_of_nonneg_left (add_le_add hx (h1 x hx)) zero_le
    _ = 1 := by norm_num

private def expInProof_80 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem expPos_18 (x : ℝ) : 0 < expInProof_80 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem expBound_144 (x : ℝ) : Real.exp x ≤ expInProof_80 x := Nat.le_ceil _

private theorem xLeLog_2 (x : ℝ) : x ≤ Real.log (expInProof_80 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast expPos_18 x)]
  exact expBound_144 x

private theorem expBound_148 {x : ℝ} (hx : 0 ≤ x) : (expInProof_80 x : ℝ) ≤ Real.exp (x + 1) := by
  rw [Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((expInProof_80 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

private theorem logLeAdd_16 {x : ℝ} (hx : 0 ≤ x) : Real.log (expInProof_80 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast expPos_18 x)]
  exact expBound_148 hx

private theorem castIdentity_14 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : NeZeroFamZModCellData w sc n a) : (cast (congrArg (NeZeroFamZModCellData w sc n) e) ζ).toFamImpl = ζ.toFamImpl := by
  subst e; rfl

private theorem castInProof_32 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : NeZeroFamZModCellData w sc n a) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) :
    ResidueFamilyEstimates.NeZeroSubmoduleZModData (cast (congrArg (NeZeroFamZModCellData w sc n) e) ζ) := by
  subst e; exact hζ

private theorem comapSubmoduleEqFam {w : ZeroFreeHalfPlane.PairMemDomUpperData} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (F : ∀ s : σ ⊕ σ, FamImpl w (ZMod (Sum.elim q q' s)))
    (X : MixedSampleSpace → ∀ s : σ ⊕ σ, ZMod (Sum.elim q q' s)) (hX : IsUniformLocal X) :
    (comapSubmodule (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (ResidueGeometry.uniqueApplySymmApply _)
      (FamImpl.box (FamImpl.productSubmodules fun α => F (Sum.inl α)) (FamImpl.productSubmodules fun α => F (Sum.inr α)))).Y X =
        (FamImpl.productSubmodules F).Y X := by
  obtain ⟨hZImpl, overIndep_2⟩ := iffCardSubmoduleIndep.1 (show IsUniformLocal fun ω s => X ω s from hX)
  have hxNImpl : ∀ s, IsPolarToInvariants ((F s).Y fun o => X o s) ∧ IsFixedByStabilizer (fun o => X o s) ((F s).Y fun o => X o s) :=
    fun s => ⟨matrixCondition_4 w.A.prod ((F s).mean _ (hZImpl s)), (F s).fix _ (hZImpl s)⟩
  obtain ⟨K, hK, hxK, -⟩ := matrixConditionMembership overIndep_2 hxNImpl
  exact (spanIdentity_30 hK hxK).symm

theorem rLeCard : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (Sum.elim (matrixInProof_131 θ P) (matrixInProof_194 θ P)) (Sum.elim q q')
          (D + 20 * S₁ ^ 6 * Real.log S) (R + 2000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁)
          (o + 30 * realInProof_39) (ε + o₁ sc),
        s'.y = ResidueFamilyEstimates.famZMod_8 θ q' s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (Sum.elim (matrixInProof_131 θ P) (matrixInProof_194 θ P))) s'.y lo (U - 10 * Real.log sc.T)
            (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 θ q' _ hT _ hS hP hzcImpl hz hz1Impl hcz hr hR
    hMulBound_46 hD hLogLeU hLoNonneg_2 _ hNormLeExp hMulEqBy_27 hOneLeExp hqqImpl hZModEqSpan hσ1 hRS s
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogBound_37 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    have := Real.exp_one_lt_d9
    have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have hZeroLeIdentity_2 : (10 : ℝ) ≤ sc.T := h10Impl.trans hT.1
    linarith
  have hlo : lo + 30 * Real.log sc.T ≤ U := by have := hLoNonneg_2; push_cast at this; linarith
  have hNNRealIdentity_6 : (θ : ℝ) ≤ 1 := by exact_mod_cast hOneLeExp
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hz1Impl) hcz
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hOneLeIffNeZeroIdentity_2 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have logInProof_150 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have realInProof_54 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof
    have := hqqImpl α
    nlinarith [hOneLeIffNeZeroIdentity_2 α]
  have hLogEqLogNatCastNonneg_5 : ∀ α, Real.log (q' α) ≤ U + 30 * Real.log sc.T := fun α =>
    (Real.log_le_log (by linarith [hOneLeIffNeZeroIdentity_2 α]) (realInProof_54 α)).trans (logInProof_150 α)
  have hLoLeLog : ∀ f, MonotoneCondition_7 f → ∀ α (n : ℕ) [NeZero n], lo ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T → Nonempty (w.AtTopMeasureCondition sc n fun j μ => f ((P α).of_applyInProof h η j μ)) := by
    intro f hf α n _ h1 h2
    rw [← matrixEqOfApply_5 hf.1 (P α) h η]; exact (hS _ (matrixInProof_564 hf (hP α))).1 n h1 h2
  have matrixSubmoduleSubmodule : ∀ f, MonotoneCondition_7 f → ∀ α (n : ℕ) [NeZero n], zc ≤ Real.log n →
      Real.log n ≤ U + 30 * Real.log sc.T →
      ∃ ζ : NeZeroFamZModCellData w sc n (fun j μ => f ((P α).of_applyInProof h η j μ)), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro f hf α n _ h1 h2
    rw [← matrixEqOfApply_5 hf.1 (P α) h η]; exact (hS _ (matrixInProof_564 hf (hP α))).2 n h1 h2
  have hcmImpl : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q α) ((matrixInProof_131 θ P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ :=
    fun α => (hS _ (matrixInProof_564 (monotoneConditionGtMin θ) (hP α))).2 (q α) (hzcImpl α) (logInProof_150 α)
  have hcc : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q' α) ((matrixInProof_194 θ P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ :=
    fun α => (hS _ (matrixInProof_564 (monotoneConditionGtSub θ) (hP α))).2 (q' α) (hZModEqSpan α) (hLogEqLogNatCastNonneg_5 α)
  choose hMinGt hPowEqOne using hcmImpl
  choose hZeroGe_5 hXInProof using hcc
  have hstm : ∀ α, (matrixInProof_131 θ P α).of_applyInProof h η = fun j μ => min ((P α).of_applyInProof h η j μ) θ :=
    fun α => matrixEqOfApply_5 (f := fun x => min x θ) (by simp) (P α) h η
  have hOfApplyIdentity_6 : ∀ α, (matrixInProof_194 θ P α).of_applyInProof h η = fun j μ => (P α).of_applyInProof h η j μ - θ :=
    fun α => matrixEqOfApply_5 (f := fun x => x - θ) (by simp) (P α) h η
  let hXInProof_4 : ∀ s : σ ⊕ σ, NeZeroFamZModCellData w sc (Sum.elim q q' s) ((Sum.elim (matrixInProof_131 θ P) (matrixInProof_194 θ P) s).of_applyInProof h η) :=
    fun s => Sum.rec (motive := fun s =>
      NeZeroFamZModCellData w sc (Sum.elim q q' s) ((Sum.elim (matrixInProof_131 θ P) (matrixInProof_194 θ P) s).of_applyInProof h η)) hMinGt hZeroGe_5 s
  have hSumPiEquivProdPi : ∀ s, ResidueFamilyEstimates.NeZeroSubmoduleZModData (hXInProof_4 s) := fun s =>
    Sum.rec (motive := fun s => ResidueFamilyEstimates.NeZeroSubmoduleZModData (hXInProof_4 s)) hPowEqOne hXInProof s
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hM0Impl : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hq1Impl α)) (by linarith))
  have hLeMaxLeftIdentity_21 : ∀ α, lo ≤ M α := fun α => by rw [hM]; exact le_max_left _ _
  have hMU : ∀ α, M α + 10 * Real.log sc.T + 2 ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hLogLeU α]
    · rw [max_eq_left hle]; linarith
  obtain ⟨matrixInProof_56, hQf⟩ : ∃ matrixInProof_56 : σ → ℕ, ∀ α, matrixInProof_56 α = expInProof_80 (M α) := ⟨_, fun _ => rfl⟩
  obtain ⟨hExpLog, hExpLog_2⟩ : ∃ hExpLog : σ → ℕ, ∀ α, hExpLog α = expInProof_80 (M α + 10 * Real.log sc.T + 1) :=
    ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (matrixInProof_56 α) := fun α => ⟨by rw [hQf]; exact (expPos_18 _).ne'⟩
  have : ∀ α, NeZero (hExpLog α) := fun α => ⟨by rw [hExpLog_2]; exact (expPos_18 _).ne'⟩
  have hExpBound_10 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hT0Impl]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ matrixInProof_56 α := fun α => by
    rw [hQf]
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [hq1Impl α]), hExpBound_10]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ expInProof_80 (M α) := expBound_144 _
  have hLogIdentity_121 : ∀ α, M α ≤ Real.log (matrixInProof_56 α) := fun α => by rw [hQf]; exact xLeLog_2 _
  have hLogIdentity_141 : ∀ α, Real.log (matrixInProof_56 α) ≤ M α + 1 := fun α => by rw [hQf]; exact logLeAdd_16 (hM0Impl α)
  have hQ₂ : ∀ α, (matrixInProof_56 α : ℝ) * sc.T ^ 10 ≤ hExpLog α := fun α => by
    rw [hQf, hExpLog_2]
    calc (expInProof_80 (M α) : ℝ) * sc.T ^ 10 ≤ Real.exp (M α + 1) * Real.exp (10 * Real.log sc.T) := by
          rw [hExpBound_10]; exact mul_le_mul_of_nonneg_right (expBound_148 (hM0Impl α)) (by positivity)
      _ = Real.exp (M α + 10 * Real.log sc.T + 1) := by rw [← Real.exp_add]; ring_nf
      _ ≤ expInProof_80 (M α + 10 * Real.log sc.T + 1) := expBound_144 _
  have hLogIdentity_178 : ∀ α, M α + 10 * Real.log sc.T + 1 ≤ Real.log (hExpLog α) := fun α => by
    rw [hExpLog_2]; exact xLeLog_2 _
  have hLogIdentity_208 : ∀ α, Real.log (hExpLog α) ≤ M α + 10 * Real.log sc.T + 2 := fun α => by
    rw [hExpLog_2]
    have := logLeAdd_16 (x := M α + 10 * Real.log sc.T + 1) (by linarith [hM0Impl α])
    linarith
  have hPosOfNeZeroIdentity : ∀ α, lo ≤ Real.log (matrixInProof_56 α) := fun α => (hLeMaxLeftIdentity_21 α).trans (hLogIdentity_121 α)
  have hLogIdentity_16 : ∀ α, Real.log (matrixInProof_56 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogIdentity_141 α, hMU α]
  have hExpEqCastPow : ∀ α, lo ≤ Real.log (hExpLog α) := fun α => by linarith [hLeMaxLeftIdentity_21 α, hLogIdentity_178 α]
  have hLogIdentity_26 : ∀ α, Real.log (hExpLog α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogIdentity_208 α, hMU α]
  have hErrBound : ResidueFamilyEstimates.artinLSeries_4 sc ≤ o₁ sc := by
    unfold ResidueFamilyEstimates.artinLSeries_4 o₁ ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ ResidueFamilyEstimates.oneInProof; positivity
  choose minInProof_14 minInProof_15 using fun α => matrixSubmoduleSubmodule _ (monotoneConditionGtSub θ) α (q α) (hzcImpl α) (logInProof_150 α)
  choose minInProof_17 minInProof_16 using fun α => matrixSubmoduleSubmodule _ monotoneConditionGtMul α (q α) (hzcImpl α) (logInProof_150 α)
  choose minInProof_18 minInProof_19 using fun α =>
    matrixSubmoduleSubmodule _ (monotoneConditionGtAdd (monotoneConditionGtMin θ)) α (q α) (hzcImpl α) (logInProof_150 α)
  choose minInProof_20 minInProof_21 using fun α =>
    matrixSubmoduleSubmodule _ (monotoneConditionGtAdd (monotoneConditionGtSub θ)) α (q α) (hzcImpl α) (logInProof_150 α)
  have hn2 := ResidueFamilyEstimates.neZeroCard_2 (q := q) (q' := q') (Q := matrixInProof_56) hMulEqBy_27 hOneLeExp hT hcard s.ζ
    (fun α => cast (congrArg (NeZeroFamZModCellData w sc (q α)) (hstm α)) (hMinGt α))
    (fun α => cast (congrArg (NeZeroFamZModCellData w sc (q' α)) (hOfApplyIdentity_6 α)) (hZeroGe_5 α)) minInProof_14 s.good
    (fun α => castInProof_32 (hstm α) (hMinGt α) (hPowEqOne α)) (fun α => castInProof_32 (hOfApplyIdentity_6 α) (hZeroGe_5 α) (hXInProof α)) minInProof_15
    minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21 hqqImpl hQ (fun α => (hLogIdentity_16 α).trans hNormLeExp)
    (fun α => ⟨(hS _ (hP α)).1 (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtMin θ) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtSub θ) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)⟩)
    (fun α => ⟨hLoLeLog _ monotoneConditionGtMul α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtMin θ)) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtSub θ)) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)⟩)
    hExpLog hQ₂ (fun α => (hLogIdentity_26 α).trans hNormLeExp)
    (fun α => hLoLeLog _ (monotoneConditionGtMin θ) α (hExpLog α) (hExpEqCastPow α) (hLogIdentity_26 α))
  rw [show (FamImpl.productSubmodules fun α => (cast (congrArg (NeZeroFamZModCellData w sc (q α)) (hstm α)) (hMinGt α)).toFamImpl) =
      FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl from congrArg FamImpl.productSubmodules (funext fun α => castIdentity_14 (hstm α) (hMinGt α)),
    show (FamImpl.productSubmodules fun α => (cast (congrArg (NeZeroFamZModCellData w sc (q' α)) (hOfApplyIdentity_6 α)) (hZeroGe_5 α)).toFamImpl) =
      FamImpl.productSubmodules fun α => (hZeroGe_5 α).toFamImpl from congrArg FamImpl.productSubmodules (funext fun α => castIdentity_14 (hOfApplyIdentity_6 α) (hZeroGe_5 α))] at hn2
  have hc2Impl : √(Fintype.card (σ ⊕ σ) : ℝ) = √2 * √(Fintype.card σ : ℝ) := by
    rw [Fintype.card_sum, Nat.cast_add, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
  have hsq2 : (1 : ℝ) ≤ √2 := by
    rw [show (1 : ℝ) = √1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt (by norm_num)
  have valuationAlgebraMap_5 : CondSuccCondition (ResidueFamilyEstimates.famZMod_8 θ q' s.y) (FamImpl.productSubmodules fun s => (hXInProof_4 s).toFamImpl)
      ((ε + o₁ sc) * √(Fintype.card (σ ⊕ σ) : ℝ)) := by
    intro X hX
    have heX : IsUniformLocal fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o) :=
      comapGt (ResidueGeometry.uniqueApplySymmApply _) X hX
    have a1 := ResidueFamilyEstimates.CondSuccCondition.famZMod_4 θ (q' := q') s.isOpenMemTarget _ heX
    have a2 := hn2 _ heX
    rw [← comapSubmoduleEqFam (q := q) (q' := q') (fun s => (hXInProof_4 s).toFamImpl) X hX]
    change dist ((ResidueFamilyEstimates.famZMod_4 θ q' s.y).Y _)
      ((FamImpl.box (FamImpl.productSubmodules fun α => (hMinGt α).toFamImpl) (FamImpl.productSubmodules fun α => (hZeroGe_5 α).toFamImpl)).Y _) ≤ _
    refine (dist_triangle _ ((ResidueFamilyEstimates.famZMod_4 θ q' (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y
      fun o => (Equiv.sumPiEquivProdPi fun s => ZMod (Sum.elim q q' s)) (X o)) _).trans ?_
    have hCardEqLeTrans : 0 ≤ ε * √(Fintype.card σ : ℝ) := le_trans dist_nonneg a1
    have hscImpl := Real.sqrt_nonneg (Fintype.card σ : ℝ)
    rw [hc2Impl]
    nlinarith [mul_le_mul_of_nonneg_right hErrBound hscImpl, mul_nonneg (sub_nonneg.2 hsq2) hCardEqLeTrans,
      mul_nonneg (sub_nonneg.2 hsq2) (mul_nonneg ho₁ hscImpl)]
  refine ⟨⟨hXInProof_4, hSumPiEquivProdPi, ResidueFamilyEstimates.famZMod_8 θ q' s.y, ?_, valuationAlgebraMap_5⟩, rfl, ?_⟩
  · have : Nonempty σ := Fintype.card_pos_iff.1 hσ1
    exact MeanFixTheory.rationalPointFamZMod_5 hr hOneLeExp hz1Impl hz realInProof_54 hMulBound_46 hRS hD s.rat
  · intro δ hA
    have hp : ∀ α m μ, ofApply h η P α m μ ≤ 1 := by
      intro α j μ; simp only [ofApply, MatrixInProof.of_applyInProof]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := ResidueFamilyEstimates.elimGtFamZMod hT hcard hNormLeExp hOneLeExp hMulEqBy_27 hp hqqImpl hLogLeU s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtMin θ) α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtSub θ) α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ monotoneConditionGtMul α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtMin θ)) α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtSub θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => matrixSubmoduleSubmodule _ (monotoneConditionGtSub θ) α (q' α) (hZModEqSpan α) (hLogEqLogNatCastNonneg_5 α)) hA
    have heq : ofApply h η (Sum.elim (matrixInProof_131 θ P) (matrixInProof_194 θ P)) =
        Sum.elim (fun α m μ => min (ofApply h η P α m μ) θ) fun α m μ => ofApply h η P α m μ - θ := by
      funext x
      cases x with
      | inl α => exact hstm α
      | inr α => exact hOfApplyIdentity_6 α
    have hByIdentity_194 : ResidueFamilyEstimates.oneInProof sc 4 ≤ o₁ sc := by
      unfold o₁ ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact FamilyOperations.actInProof (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinLSeries.BoxShearEstimates
