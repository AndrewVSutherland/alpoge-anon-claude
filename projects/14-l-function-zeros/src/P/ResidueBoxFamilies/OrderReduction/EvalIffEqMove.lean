module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.ResidueFamilyEstimates.FamSmul
public import P.ResidueBoxFamilies.RationalPointProperty.NeZeroLeLog

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private def matrixInProof_794 (f : ℝ≥0 → ℝ≥0) (P : MatrixInProof) : MatrixInProof := fun j k => f (P j k)

private theorem matrixEqOfApply_7 {f : ℝ≥0 → ℝ≥0} (hf : f 0 = 0) (P : MatrixInProof) (h η : ℝ) :
    (matrixInProof_794 f P).of_applyInProof h η = fun j μ => f (P.of_applyInProof h η j μ) := by
  funext j μ
  simp only [MatrixInProof.of_applyInProof, matrixInProof_794]; split_ifs <;> simp [hf]

private def matrixInProof_900 {σ : Type} (κ : ℝ≥0) (P : σ → MatrixInProof) (α : σ) : MatrixInProof :=
  matrixInProof_794 (fun x => (1 / 2 : ℝ≥0) * (x + κ * x)) (P α)

private theorem matrixEqOfApply_11 {σ : Type} (κ : ℝ≥0) (P : σ → MatrixInProof) (α : σ) (h η : ℝ) :
    (matrixInProof_119 κ P α).of_applyInProof h η = κ • (P α).of_applyInProof h η := by
  have e := matrixEqOfApply_7 (f := fun x => κ * x) (by simp) (P α) h η
  funext j μ
  show (matrixInProof_794 (fun x => κ * x) (P α)).of_applyInProof h η j μ = κ * (P α).of_applyInProof h η j μ
  rw [e]

private theorem matrixEqOfApply_6 {σ : Type} (κ : ℝ≥0) (P : σ → MatrixInProof) (α : σ) (h η : ℝ) :
    (matrixInProof_900 κ P α).of_applyInProof h η = (1 / 2 : ℝ≥0) • ((P α).of_applyInProof h η + (matrixInProof_119 κ P α).of_applyInProof h η) := by
  rw [matrixEqOfApply_11]
  funext j μ
  simp only [matrixInProof_900, matrixInProof_794, MatrixInProof.of_applyInProof, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem matrixInProof_930 {σ : Type} {κ : ℝ≥0} {P : σ → MatrixInProof} {α : σ} {m : ℕ} {k₀ k₁ : ℤ}
    (hP : (P α).SubringLamCondition m k₀ k₁) (hκ : (matrixInProof_119 κ P α).SubringLamCondition m k₀ k₁) : (matrixInProof_900 κ P α).SubringLamCondition m k₀ k₁ := by
  obtain ⟨ha, hl, hz, hs⟩ := hP
  obtain ⟨ha', hl', -, -⟩ := hκ
  refine ⟨fun k a b hab => ?_, fun j k => ?_, fun j k hj => ?_, fun j k hNeInProof => hs j k fun h0 => hNeInProof ?_⟩
  · simp only [matrixInProof_900, matrixInProof_794]
    exact mul_le_mul_of_nonneg_left (add_le_add (ha k hab) (ha' k hab)) zero_le
  · simp only [matrixInProof_900, matrixInProof_794]
    calc (1 / 2 : ℝ≥0) * (P α j k + κ * P α j k) ≤ (1 / 2) * (1 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (hl j k) (hl' j k)) zero_le
      _ = 1 := by norm_num
  · simp [matrixInProof_900, matrixInProof_794, hz j k hj]
  · simp [matrixInProof_900, matrixInProof_794, h0]

private theorem famSmul_10 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {q Q : ℕ} [NeZero q] [NeZero Q]
    {a b mm : ℕ → ℝ → ℝ≥0} {c : ℝ≥0} (hb : b = c • a) (hm : mm = (1 / 2 : ℝ≥0) • (a + b))
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (hLogLePow_11 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (lab_2 : w.AtTopMeasureCondition sc Q a) (Jb : w.AtTopMeasureCondition sc Q b) (Jm : w.AtTopMeasureCondition sc Q mm) {hMinGt : NeZeroFamZModCellData w sc q mm}
    (hPowEqOne : ResidueFamilyEstimates.NeZeroSubmoduleZModData hMinGt) {ofApply_8 : NeZeroFamZModCellData w sc q a} {hMinGt_3 : NeZeroFamZModCellData w sc q b} (ha : ResidueFamilyEstimates.NeZeroSubmoduleZModData ofApply_8)
    (hb' : ResidueFamilyEstimates.NeZeroSubmoduleZModData hMinGt_3) : CondSuccCondition (FamImpl.smul c ofApply_8.toFamImpl) hMinGt_3.toFamImpl ((1 + c) * ResidueFamilyEstimates.oneInProof sc 2) := by
  subst hm; subst hb
  exact ArtinLSeries.ResidueFamilyEstimates.famSmul c hQ hLogLePow_11 hT lab_2 Jb Jm hPowEqOne ha hb'

private theorem addBound_707 {sc : UltrafilterTendstoAtTopRepData} {κ : ℝ≥0} (hT : 1 ≤ sc.T)
    (hκ : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ)) {k : ℕ} (hk : k ≤ 2) :
    (1 + (κ : ℝ)) * ResidueFamilyEstimates.oneInProof sc k ≤ o₁ sc := by
  have hT0Impl : 0 < sc.T := by linarith
  have he : 0 ≤ ResidueFamilyEstimates.oneInProof sc k := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hp : (1 / 3 : ℝ) ^ 2 ≤ (1 / 3) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2 : (1 / 3 : ℝ) ^ 2 = 1 / 9 := by norm_num
  have h5 : (1 / 3 : ℝ) ^ 5 = 1 / 243 := by norm_num
  calc (1 + (κ : ℝ)) * ResidueFamilyEstimates.oneInProof sc k ≤ sc.T ^ (1 / 100 : ℝ) * ResidueFamilyEstimates.oneInProof sc k :=
        mul_le_mul_of_nonneg_right hκ he
    _ = sc.T ^ ((1 / 100 : ℝ) + -((1 / 3 : ℝ) ^ k)) := by unfold ResidueFamilyEstimates.oneInProof; rw [Real.rpow_add hT0Impl]
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hT (by linarith)
    _ = o₁ sc := rfl

private def expInProof_145 (x : ℝ) : ℕ := ⌈Real.exp x⌉₊

private theorem expPos_19 (x : ℝ) : 0 < expInProof_145 x := Nat.ceil_pos.mpr (Real.exp_pos x)

private theorem xLeLog_4 (x : ℝ) : x ≤ Real.log (expInProof_145 x) := by
  rw [Real.le_log_iff_exp_le (by exact_mod_cast expPos_19 x)]
  exact Nat.le_ceil _

private theorem logLeAdd_30 {x : ℝ} (hx : 0 ≤ x) : Real.log (expInProof_145 x) ≤ x + 1 := by
  rw [Real.log_le_iff_le_exp (by exact_mod_cast expPos_19 x), Real.exp_add]
  have h1 : 1 ≤ Real.exp x := Real.one_le_exp hx
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have h3 : ((expInProof_145 x : ℕ) : ℝ) < Real.exp x + 1 := Nat.ceil_lt_add_one (Real.exp_pos x).le
  nlinarith

theorem evalIffEqMove : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (κ : ℝ≥0),
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, (matrixInProof_119 κ P α).SubringLamCondition m k₀ k₁) → (κ : ℝ) ≤ S₁ → 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → 1 ≤ Fintype.card σ →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η (matrixInProof_119 κ P) q (κ * D + S₁ ^ 6 * Real.log S) (κ * R + realInProof_39) (κ * o + realInProof_39)
          (κ * ε + o₁ sc),
        s'.y = s.y.smul κ ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (matrixInProof_119 κ P)) s'.y lo (U - 10 * Real.log sc.T) (κ * δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 κ hT _ hS hP hzcImpl hz hz1Impl hcz hr hR hMulBound_46 hD hLogLeU
    hlo _ hNormLeExp hExpIdentity_19 hIntermediateFieldEqTop_4 hMulLeOne_3 _ s
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hLogBound_37 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le hT0Impl]
    have h3 : (3 : ℝ) ≤ 10 ^ 5000 :=
      le_trans (by norm_num : (3 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3Impl : (3 : ℝ) ≤ sc.T := h3.trans hT.1
    linarith [Real.exp_one_lt_d9]
  have hq1Impl : ∀ α, (1 : ℝ) ≤ q α := fun α => by exact_mod_cast NeZero.one_le
  have logInProof_150 : ∀ α, Real.log (q α) ≤ U + 30 * Real.log sc.T := fun α => by linarith [hLogLeU α]
  have hScIdentity_5 : lo + 30 * Real.log sc.T ≤ U := by push_cast at hlo; linarith
  have hcard : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hz1Impl) hcz
  obtain ⟨M, hM⟩ : ∃ M : σ → ℝ, ∀ α, M α = max lo (Real.log (q α) + 10 * Real.log sc.T) :=
    ⟨_, fun _ => rfl⟩
  have hM0Impl : ∀ α, 0 ≤ M α := fun α => by
    rw [hM]; exact le_max_of_le_right (add_nonneg (Real.log_nonneg (hq1Impl α)) (by linarith))
  obtain ⟨matrixInProof_56, hQf⟩ : ∃ matrixInProof_56 : σ → ℕ, ∀ α, matrixInProof_56 α = expInProof_145 (M α) := ⟨_, fun _ => rfl⟩
  have : ∀ α, NeZero (matrixInProof_56 α) := fun α => ⟨by rw [hQf]; exact (expPos_19 _).ne'⟩
  have hExpBound_10 : Real.exp (10 * Real.log sc.T) = sc.T ^ 10 := by
    rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hT0Impl]
  have hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ matrixInProof_56 α := fun α => by
    calc (q α : ℝ) * sc.T ^ 10 = Real.exp (Real.log (q α) + 10 * Real.log sc.T) := by
          rw [Real.exp_add, Real.exp_log (by linarith [hq1Impl α]), hExpBound_10]
      _ ≤ Real.exp (M α) := Real.exp_le_exp.mpr (by rw [hM]; exact le_max_right _ _)
      _ ≤ matrixInProof_56 α := by rw [hQf]; exact Nat.le_ceil _
  have hPosOfNeZeroIdentity : ∀ α, lo ≤ Real.log (matrixInProof_56 α) := fun α => by
    rw [hQf]; exact le_trans (by rw [hM]; exact le_max_left _ _) (xLeLog_4 (M α))
  have hLogIdentity_16 : ∀ α, Real.log (matrixInProof_56 α) ≤ U + 30 * Real.log sc.T := fun α => by
    rw [hQf]
    refine le_trans (logLeAdd_30 (hM0Impl α)) ?_
    rw [hM]
    rcases le_total lo (Real.log (q α) + 10 * Real.log sc.T) with hle | hle
    · rw [max_eq_right hle]; linarith [hLogLeU α]
    · rw [max_eq_left hle]; linarith
  have hLogLePow_11 : ∀ α, Real.log (matrixInProof_56 α) ≤ sc.T ^ (1 / 1000 : ℝ) := fun α => (hLogIdentity_16 α).trans hNormLeExp
  choose ζ' hζ' using fun α => (hS _ (hExpIdentity_19 α)).2 (q α) (hzcImpl α) (logInProof_150 α)
  choose hMinGt hPowEqOne using fun α => (hS _ (matrixInProof_930 (hP α) (hExpIdentity_19 α))).2 (q α) (hzcImpl α) (logInProof_150 α)
  have hcell : ∀ α, CondSuccCondition (FamImpl.smul κ (s.ζ α).toFamImpl) (ζ' α).toFamImpl ((1 + κ) * ResidueFamilyEstimates.oneInProof sc 2) := fun α =>
    famSmul_10 (matrixEqOfApply_11 κ P α h η) (matrixEqOfApply_6 κ P α h η) (hQ α) (hLogLePow_11 α) hT
      ((hS _ (hP α)).1 (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)).some
      ((hS _ (hExpIdentity_19 α)).1 (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)).some
      ((hS _ (matrixInProof_930 (hP α) (hExpIdentity_19 α))).1 (matrixInProof_56 α) (hPosOfNeZeroIdentity α) (hLogIdentity_16 α)).some
      (hPowEqOne α) (s.good α) (hζ' α)
  have hpi := FamilyOperations.CondSuccCondition.productSubmodules hcell
  have he2Impl : 0 ≤ (1 + (κ : ℝ)) * ResidueFamilyEstimates.oneInProof sc 2 := by unfold ResidueFamilyEstimates.oneInProof; positivity
  have hsq : Real.sqrt (∑ _α : σ, ((1 + (κ : ℝ)) * ResidueFamilyEstimates.oneInProof sc 2) ^ 2) =
      (1 + (κ : ℝ)) * ResidueFamilyEstimates.oneInProof sc 2 * Real.sqrt (Fintype.card σ) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _),
      Real.sqrt_sq he2Impl, mul_comm]
  have zetaInProof_5 := addBound_707 coefficientNormInProof hMulLeOne_3 (k := 2) le_rfl
  have hSubmoduleZMod_6 : ∀ X : MixedSampleSpace → (∀ α, ZMod (q α)),
      ((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).smul κ).Y X = (FamImpl.productSubmodules fun α => FamImpl.smul κ (s.ζ α).toFamImpl).Y X :=
    fun X => ArithmeticProofFramework.ResidueGeometry.spanIdentity_3 κ Finset.univ _
  refine ⟨⟨ζ', hζ', s.y.smul κ, ?_, ?_⟩, rfl, ?_⟩
  · exact FamilyOperations.rationalPointSmul hr κ hIntermediateFieldEqTop_4 (by linarith [hr.hPowBound_6])
      (le_trans hD (div_le_div_of_nonneg_left (by linarith [hr.hPowLeS]) (by norm_num) (by norm_num)))
      s.rat
  · intro X hX
    have a1 := CondSuccCondition.smul κ s.isOpenMemTarget X hX
    have a2 := hpi X hX
    rw [hsq, ← hSubmoduleZMod_6 X] at a2
    have t := dist_triangle ((s.y.smul κ).Y X) (((FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl).smul κ).Y X)
      ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X)
    have hs0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
    have := mul_le_mul_of_nonneg_right zetaInProof_5 hs0
    nlinarith
  · intro δ hA
    have h1 := ResidueFamilyEstimates.famGt_4 hT hcard hNormLeExp κ s.y
      (fun Q _ _ hl α => (hS _ (hP α)).1 (Q α) (hl α).1 (hl α).2) hA
    have heq : ofApply h η (matrixInProof_119 κ P) = fun α => κ • ofApply h η P α :=
      funext fun α => matrixEqOfApply_11 κ P α h η
    have hErrBound := addBound_707 coefficientNormInProof hMulLeOne_3 (k := 1) (by norm_num)
    rw [heq]
    intro Q _ hQ' hl J
    exact FamilyOperations.actInProof (h1 Q hQ' (fun α => ⟨(hl α).1, (hl α).2.trans (by linarith)⟩) J)
      (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))

end ArtinLSeries.BoxShearEstimates
