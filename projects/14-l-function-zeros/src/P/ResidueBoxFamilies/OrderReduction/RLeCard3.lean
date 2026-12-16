module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyClosenessBounds.NeZeroCard
public import P.ResidueBoxFamilies.RationalPointProperty.MinGt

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

private theorem logBound_245 {S₁ : ℝ} (h : 10 ^ 9 ≤ S₁) : 3 ≤ Real.log S₁ := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have : Real.exp 1 ^ 3 ≤ 3 ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le he 3
  rw [h3]; linarith

private theorem logBound_223 : Real.log 31622 ≤ 10.4 := by
  have h1 : Real.log 31622 ≤ Real.log (2 ^ 15) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h1
  push_cast at h1; linarith [Real.log_two_lt_d9]

private theorem logBound_123 {c z S₁ realInProof_39 θ : ℝ} (hcz : 1 ≤ c * z) (hMulBound_46 : c * z ≤ S₁)
    (hS₁ : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ realInProof_39) (hValuePos_26 : 0 ≤ θ) (hθ : θ ≤ 1) :
    100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / realInProof_39)) + 10 ≤
        1000 * √(c * z) * Real.log S₁ ∧
      100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / realInProof_39)) + 10 ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hδ
  have hL3 : 3 ≤ Real.log S₁ := logBound_245 hS₁
  set L := Real.log S₁ with hL
  set t := √(c * z) with ht
  have ht1Impl : 1 ≤ t := by
    rw [ht, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt hcz
  have ht0Impl : 0 < t := by linarith
  have hs0 : √(2 * (c * z)) = √2 * t := by rw [ht, Real.sqrt_mul (by norm_num)]
  have hsq2 : √2 ≤ 1.5 := by
    calc √2 ≤ √(1.5 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 1.5 := Real.sqrt_sq (by norm_num)
  have hCardEqBy_36 : 0 < √2 := by positivity
  have hLogIdentity_3 : Real.log √2 ≤ 0.35 := by
    rw [Real.log_sqrt (by norm_num)]; have := Real.log_two_lt_d9; linarith
  have hu : √S₁ ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have htu : t ≤ √S₁ := Real.sqrt_le_sqrt hMulBound_46
  have hLogIdentity_19 : Real.log t ≤ L / 2 := by
    calc Real.log t ≤ Real.log √S₁ := Real.log_le_log ht0Impl htu
      _ = L / 2 := by rw [Real.log_sqrt hS0.le]
  have hinv : 1 / realInProof_39 ≤ S₁ := by
    rw [div_le_iff₀ hValueNonneg]; rw [div_le_iff₀ hS0] at hδ; linarith
  have hB : 1 + Real.log (√(2 * (c * z)) / realInProof_39) ≤ 1.35 + 1.5 * L := by
    have h1 : √(2 * (c * z)) / realInProof_39 ≤ √2 * t * S₁ := by
      rw [hs0, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : Real.log (√(2 * (c * z)) / realInProof_39) ≤ Real.log (√2 * t * S₁) :=
      Real.log_le_log (by rw [hs0]; positivity) h1
    rw [Real.log_mul (by positivity) hS0.ne', Real.log_mul hCardEqBy_36.ne' ht0Impl.ne'] at h2
    linarith
  have hK : 100 * (θ + 2) * √(2 * (c * z)) ≤ 450 * t := by
    rw [hs0]
    have : (θ + 2) * √2 ≤ 3 * 1.5 := mul_le_mul (by linarith) hsq2 hCardEqBy_36.le (by norm_num)
    nlinarith
  have hK0 : 0 ≤ 100 * (θ + 2) * √(2 * (c * z)) := by positivity
  have hmainImpl : 100 * (θ + 2) * √(2 * (c * z)) * (1 + Real.log (√(2 * (c * z)) / realInProof_39)) + 10 ≤
      617.5 * t + 675 * t * L := by
    have e1 := mul_le_mul_of_nonneg_left hB hK0
    have e2 := mul_le_mul_of_nonneg_right hK (by linarith : (0 : ℝ) ≤ 1.35 + 1.5 * L)
    nlinarith
  refine ⟨?_, ?_⟩
  · have : 0 ≤ t * (L - 3) := mul_nonneg ht0Impl.le (by linarith)
    nlinarith
  · set u := √S₁ with hu'
    have hu0 : 31622 ≤ u := by
      rw [hu']
      calc (31622 : ℝ) = √(31622 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ √S₁ := Real.sqrt_le_sqrt (by linarith)
    have hValueNonneg_33 : L = 2 * Real.log u := by
      rw [hL, hu', Real.log_sqrt hS0.le]; ring
    have logNumberField_4 : Real.log u ≤ 9.4 + u / 31622 := by
      have h1 : Real.log u = Real.log 31622 + Real.log (u / 31622) := by
        rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp
      have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < u / 31622)
      have h3 := logBound_223
      linarith
    have hL0Impl : 0 ≤ L := by linarith
    have e1 : 617.5 * t + 675 * t * L ≤ 617.5 * u + 675 * u * L := by
      have := mul_le_mul_of_nonneg_right htu hL0Impl
      nlinarith
    have e2 : 675 * u * L ≤ 1350 * u * (9.4 + u / 31622) := by
      rw [hValueNonneg_33]; have := mul_le_mul_of_nonneg_left logNumberField_4 (by linarith : (0 : ℝ) ≤ 1350 * u); nlinarith
    have e3Impl : 0 ≤ u * (0.4573 * u - 13307.5) := mul_nonneg (by linarith) (by linarith)
    have e4 : S₁ = u ^ 2 := hu.symm
    nlinarith

private theorem castIdentity_14 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : NeZeroFamZModCellData w sc n a) : (cast (congrArg (NeZeroFamZModCellData w sc n) e) ζ).toFamImpl = ζ.toFamImpl := by
  subst e; rfl

private theorem castInProof_32 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {n : ℕ} [NeZero n] {a b : ℕ → ℝ → ℝ≥0}
    (e : a = b) (ζ : NeZeroFamZModCellData w sc n a) (hζ : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) :
    ResidueFamilyEstimates.NeZeroSubmoduleZModData (cast (congrArg (NeZeroFamZModCellData w sc n) e) ζ) := by
  subst e; exact hζ

theorem rLeCard_2 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (θ : ℝ≥0) (q' : σ → ℕ) [∀ α, NeZero (q' α)],
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (sc.T)⁻¹ ≤ θ → θ ≤ 1 → (∀ α, q' α ∣ q α) →
    (∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α ∧ (q α : ℝ) ≤ 2 * sc.T ^ 10 * q' α) → (∀ α, zc ≤ Real.log (q' α)) → 1 ≤ Fintype.card σ →
    R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁ ≤ S₁ →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_131 θ P) q (D + 10 * S₁ ^ 6 * Real.log S)
          (R + 1000 * Real.sqrt (Fintype.card σ * z) * Real.log S₁) (o + 20 * realInProof_39) (ε + o₁ sc),
        s'.y = famZMod_2 θ q' s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_131 θ P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 θ q' _ hT _ hS hP hzcImpl hz hz1Impl hcz hr hR
    hMulBound_46 hD hLogLeU realInProof_4 _ hNormLeExp hMulEqBy_27 hOneLeExp _ hqqImpl hZModEqSpan _ _ s
  have hlo : lo + 30 * Real.log sc.T ≤ U := by norm_num at realInProof_4; linarith
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have coefficientNormInProof : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hLogBound_37 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]; have := Real.exp_one_lt_d9
    have h10Impl : (10 : ℝ) ≤ 10 ^ 5000 := le_self_pow₀ (by norm_num) (by norm_num)
    have hZeroLeIdentity_2 : (10 : ℝ) ≤ sc.T := h10Impl.trans hT.1
    linarith
  have hNNRealIdentity_6 : (θ : ℝ) ≤ 1 := by exact_mod_cast hOneLeExp
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) hz1Impl) hcz
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have hOneLeIffNeZeroIdentity_2 : ∀ α, (1 : ℝ) ≤ q' α := fun α => by exact_mod_cast NeZero.one_le
  have logInProof_150 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have realInProof_54 : ∀ α, (q' α : ℝ) ≤ q α := fun α => by
    have h4 : 1 ≤ sc.T ^ 4 := one_le_pow₀ coefficientNormInProof; have := (hqqImpl α).1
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
  have hc' : ∀ α, ∃ ζ : NeZeroFamZModCellData w sc (q α) ((matrixInProof_131 θ P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ :=
    fun α => (hS _ (matrixInProof_564 (monotoneConditionGtMin θ) (hP α))).2 (q α) (hzcImpl α) (logInProof_150 α)
  choose ζ' hζ' using hc'
  have hstm : ∀ α, (matrixInProof_131 θ P α).of_applyInProof h η = fun j μ => min ((P α).of_applyInProof h η j μ) θ :=
    fun α => matrixEqOfApply_5 (f := fun x => min x θ) (by simp) (P α) h η
  choose minInProof_12 minInProof_13 using fun α => matrixSubmoduleSubmodule _ (monotoneConditionGtSub θ) α (q' α) (hZModEqSpan α) (hLogEqLogNatCastNonneg_5 α)
  choose minInProof_14 minInProof_15 using fun α => matrixSubmoduleSubmodule _ (monotoneConditionGtSub θ) α (q α) (hzcImpl α) (logInProof_150 α)
  choose minInProof_17 minInProof_16 using fun α => matrixSubmoduleSubmodule _ monotoneConditionGtMul α (q α) (hzcImpl α) (logInProof_150 α)
  choose minInProof_18 minInProof_19 using fun α =>
    matrixSubmoduleSubmodule _ (monotoneConditionGtAdd (monotoneConditionGtMin θ)) α (q α) (hzcImpl α) (logInProof_150 α)
  choose minInProof_20 minInProof_21 using fun α =>
    matrixSubmoduleSubmodule _ (monotoneConditionGtAdd (monotoneConditionGtSub θ)) α (q α) (hzcImpl α) (logInProof_150 α)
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
    rw [hExpLog_2]; have := logLeAdd_16 (x := M α + 10 * Real.log sc.T + 1) (by linarith [hM0Impl α])
    linarith
  have hPosOfNeZeroIdentity : ∀ α, lo ≤ Real.log (matrixInProof_56 α) := fun α => (hLeMaxLeftIdentity_21 α).trans (hLogIdentity_121 α)
  have hLogIdentity_16 : ∀ α, Real.log (matrixInProof_56 α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogIdentity_141 α, hMU α]
  have hExpEqCastPow : ∀ α, lo ≤ Real.log (hExpLog α) := fun α => by linarith [hLeMaxLeftIdentity_21 α, hLogIdentity_178 α]
  have hLogIdentity_26 : ∀ α, Real.log (hExpLog α) ≤ U + 30 * Real.log sc.T := fun α => by
    linarith [hLogIdentity_208 α, hMU α]
  have hErrBound : ResidueFamilyEstimates.artinLSeries_4 sc ≤ o₁ sc := by
    unfold ResidueFamilyEstimates.artinLSeries_4 o₁ ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have hRpowNonnegIdentity : ResidueFamilyEstimates.oneInProof sc 3 ≤ o₁ sc := hErrBound
  have hn2 := ResidueFamilyEstimates.neZeroCard (q := q) (q' := q') (Q := matrixInProof_56) hMulEqBy_27 hOneLeExp hT hcard s.ζ
    (fun α => cast (congrArg (NeZeroFamZModCellData w sc (q α)) (hstm α)) (ζ' α)) minInProof_12 minInProof_14 s.good
    (fun α => castInProof_32 (hstm α) (ζ' α) (hζ' α)) minInProof_13 minInProof_15 minInProof_17 minInProof_18 minInProof_20 minInProof_16 minInProof_19 minInProof_21
    (fun α => (hqqImpl α).1) hQ (fun α => (hLogIdentity_16 α).trans hNormLeExp)
    (fun α => ⟨(hS _ (hP α)).1 (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtMin θ) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtSub θ) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)⟩)
    (fun α => ⟨hLoLeLog _ monotoneConditionGtMul α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtMin θ)) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α),
      hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtSub θ)) α (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)⟩)
    hExpLog hQ₂ (fun α => (hLogIdentity_26 α).trans hNormLeExp)
    (fun α => hLoLeLog _ (monotoneConditionGtMin θ) α (hExpLog α) (hExpEqCastPow α) (hLogIdentity_26 α))
  refine ⟨⟨ζ', hζ', famZMod_2 θ q' s.y, ?_, ?_⟩, rfl, ?_⟩
  · rcases isEmpty_or_nonempty σ with hσ | hσ
    · intro X hX
      have e0 : √(Fintype.card σ : ℝ) = 0 := by simp [Fintype.card_eq_zero]
      have a1 := CondSuccCondition.famZMod_2 θ q' s.isOpenMemTarget X hX; have a2 := hn2 X hX
      have a3 := s.isOpenMemTarget X hX
      have hpi : (FamImpl.productSubmodules fun α => (cast (congrArg (NeZeroFamZModCellData w sc (q α)) (hstm α)) (ζ' α)).toFamImpl) =
          FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl := congrArg FamImpl.productSubmodules (funext fun α => isEmptyElim α)
      rw [hpi] at a2; rw [e0, mul_zero] at a1 a2 a3
      have hxy : (famZMod_2 θ q' s.y).Y X = s.y.Y X := by
        apply dist_le_zero.mp
        have t1 := dist_triangle ((famZMod_2 θ q' s.y).Y X)
          ((famZMod_2 θ q' (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X) ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y X)
        have t2 := dist_triangle ((famZMod_2 θ q' s.y).Y X) ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y X) (s.y.Y X)
        rw [dist_comm ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).Y X)] at t2
        linarith
      rw [hxy]
      have hS1 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith [hr.hPowBound_6])
      have hS0 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.hPowLeS])
      have hValueNonneg : 0 ≤ realInProof_39 := le_trans (div_nonneg zero_le_one (by linarith [hr.hPowBound_6])) hr.hLe_9
      exact FamilyOperations.rationalPoint s.rat
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hS1))
        (le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hS0))
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) hValueNonneg)) X hX
    have hcard1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
    have hAevalEqMapMul : 1 ≤ (Fintype.card σ : ℝ) * z := by nlinarith
    obtain ⟨hb1, hb2⟩ := logBound_123 hAevalEqMapMul hMulBound_46 hr.hPowBound_6 hr.hLe_9 θ.coe_nonneg hNNRealIdentity_6
    have hMulNonnegIdentity : 0 < S₁ := by linarith [hr.hPowBound_6]
    have hValueNonneg : 0 < realInProof_39 := lt_of_lt_of_le (by positivity) hr.hLe_9
    set s0 := √(2 * ((Fintype.card σ : ℝ) * z)) with hs0
    have hSubNeSubNeZero : 1 ≤ s0 := by
      rw [hs0, ← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hByIdentity_86 : s0 ≤ S₁ := by
      rw [hs0]
      calc √(2 * ((Fintype.card σ : ℝ) * z)) ≤ √(S₁ ^ 2) :=
            Real.sqrt_le_sqrt (by nlinarith [hr.hPowBound_6])
        _ = S₁ := Real.sqrt_sq hMulNonnegIdentity.le
    have hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ s0 ^ 2 := by
      have hq0Impl : ∀ α, (q α : ℝ) ≠ 0 := fun α => (by linarith [hq1Impl α] : (0 : ℝ) < q α).ne'
      have hCastPosIdentity_2 : ∀ α, (q' α : ℝ) ≠ 0 := fun α => (by linarith [hOneLeIffNeZeroIdentity_2 α] : (0 : ℝ) < q' α).ne'
      rw [hs0, Real.sq_sqrt (by linarith),
        Real.log_mul (Finset.prod_ne_zero_iff.mpr fun α _ => hq0Impl α)
          (Finset.prod_ne_zero_iff.mpr fun α _ => hCastPosIdentity_2 α),
        Real.log_prod (fun α _ => hq0Impl α), Real.log_prod (fun α _ => hCastPosIdentity_2 α)]
      have e1 : ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hz α
      have e2 : ∑ α, Real.log (q' α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ =>
        (Real.log_le_log (by linarith [hOneLeIffNeZeroIdentity_2 α]) (realInProof_54 α)).trans (hz α)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at e1 e2; linarith
    have hPowIdentity_426 : D ≤ S / 10 ^ 9 := by have := hr.hPowLeS; linarith
    have logHeightLeNum := FamilyOperations.rationalPointFamZMod hr θ (by linarith [hr.hPowBound_6] : (θ : ℝ) ≤ S₁) q' hSubNeSubNeZero hByIdentity_86 hH
      (by linarith : R ≤ S₁)
      (by linarith : R + 100 * ((θ : ℝ) + 2) * s0 * (1 + Real.log (s0 / realInProof_39)) + 10 ≤ S₁) hPowIdentity_426 s.rat
    exact FamilyOperations.rationalPoint logHeightLeNum (by linarith) le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_right hNNRealIdentity_6 hValueNonneg.le])
  · intro X hX
    have a1 := CondSuccCondition.famZMod_2 θ q' s.isOpenMemTarget X hX; have a2 := hn2 X hX
    rw [show (FamImpl.productSubmodules fun α => (cast (congrArg (NeZeroFamZModCellData w sc (q α)) (hstm α)) (ζ' α)).toFamImpl) =
      FamImpl.productSubmodules fun α => (ζ' α).toFamImpl from congrArg FamImpl.productSubmodules (funext fun α => castIdentity_14 (hstm α) (ζ' α))] at a2
    have hsq : 0 ≤ √(Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := dist_triangle ((famZMod_2 θ q' s.y).Y X)
      ((famZMod_2 θ q' (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X)
    nlinarith [mul_le_mul_of_nonneg_right hRpowNonnegIdentity hsq]
  · intro δ hA
    have hp : ∀ α m μ, ofApply h η P α m μ ≤ 1 := by
      intro α j μ; simp only [ofApply, MatrixInProof.of_applyInProof]; split_ifs; exacts [(hP α).2.1 _ _, zero_le_one]
    have hA' := ResidueFamilyEstimates.minGt_4 hT hcard hNormLeExp hOneLeExp hMulEqBy_27 hp (fun α => (hqqImpl α).1) hLogLeU s.y
      (fun Q _ _ hl α => ⟨(hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtMin θ) α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtSub θ) α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ monotoneConditionGtMul α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtMin θ)) α (Q α) (hl α).1 (hl α).2,
        hLoLeLog _ (monotoneConditionGtAdd (monotoneConditionGtSub θ)) α (Q α) (hl α).1 (hl α).2⟩)
      (fun α => matrixSubmoduleSubmodule _ (monotoneConditionGtSub θ) α (q' α) (hZModEqSpan α) (hLogEqLogNatCastNonneg_5 α)) hA
    have heq : ofApply h η (matrixInProof_131 θ P) = fun α m μ => min (ofApply h η P α m μ) θ := funext hstm
    have hErrBound : ResidueFamilyEstimates.oneInProof sc 4 ≤ o₁ sc := by
      unfold o₁ ResidueFamilyEstimates.oneInProof; exact Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact FamilyOperations.actInProof (hA' Q hQ' hl J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinLSeries.BoxShearEstimates
