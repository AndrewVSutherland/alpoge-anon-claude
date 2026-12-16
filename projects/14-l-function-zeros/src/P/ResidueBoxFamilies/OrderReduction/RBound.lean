module

public import P.ResidueBoxFamilies.OrderReduction.BoxNatCastZmodVal
public import P.ResidueBoxFamilies.OrderReduction.ElimBoundHRData
public import P.ResidueBoxFamilies.FamilyClosenessBounds.ProductSubmodules
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.UniformVariables.ProdEqMulProdSdiffSingletonOfMemRpowNonneg
public import P.GaloisPrimeEstimates.ScaleParameters.RangeIoi
public import P.Framework.PrimePowerFiltrations.EquivariantRules.ZilberPinkHeightsIdentity
public import P.Framework.GaussianModelRealization.PartitionPaths.MvPolynomialEqAlgOfSize
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.BoxShearEstimates

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations

private def artinLSeries_76 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r] [NeZero r']
    (e : r = r') (ζ : NeZeroFamZModCellData w sc r a) : NeZeroFamZModCellData w sc r' a := by
  subst e
  exact ζ

private theorem zModIdentity_260 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : NeZeroFamZModCellData w sc r a) (X : MixedSampleSpace → ZMod r') :
    (artinLSeries_76 e ζ).Y X = ζ.Y (fun o => ((X o).val : ZMod r)) := by
  subst e
  change ζ.Y X = _
  congr 1
  funext o
  exact (ZMod.natCast_zmod_val _).symm

private theorem artinLSeries_72 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {a : ℕ → ℝ → ℝ≥0} {r r' : ℕ} [NeZero r]
    [NeZero r'] (e : r = r') (ζ : NeZeroFamZModCellData w sc r a) (h : ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ) : ResidueFamilyEstimates.NeZeroSubmoduleZModData (artinLSeries_76 e ζ) := by
  subst e
  exact h

private theorem actInProof_10 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {act act' : Γ → Δ → Γ}
    {ξ : FamImpl w Γ} {y : FamImpl w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (hb : ∀ d, Function.Bijective fun a => act' a d)
    (he : ∀ (A : MixedSampleSpace → Γ) (X : MixedSampleSpace → Δ),
      ξ.Y (fun o => act (A o) (X o)) = ξ.Y (fun o => act' (A o) (X o))) :
    Le act' ξ y δ := by
  refine ⟨hb, fun A X modInProof => ?_⟩
  rw [← he A X]
  exact h.2 A X modInProof

private theorem sqrtLePow_7 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    4 * Real.sqrt (1 / T) + 2 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h10Impl : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans h10Impl hT
  have hs : Real.sqrt (1 / T) = T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow hT0Impl.le, Real.rpow_neg hT0Impl.le]
  have h1 : T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) :=
    Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num)
  have h2 : 6 * T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    have e : T ^ (-((1 / 3 : ℝ) ^ 5)) = T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) * T ^ (-((1 / 3 : ℝ) ^ 1)) := by
      rw [← Real.rpow_add hT0Impl]
      congr 1
      ring
    rw [e]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hT0Impl.le _)
    calc (6 : ℝ) ≤ ((10 : ℝ) ^ 5000) ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          calc (6 : ℝ) ≤ 10 ^ (1 : ℝ) := by norm_num
            _ ≤ 10 ^ (((5000 : ℕ) : ℝ) * ((1 / 3 : ℝ) - (1 / 3) ^ 5)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ ≤ T ^ ((1 / 3 : ℝ) - (1 / 3) ^ 5) := Real.rpow_le_rpow (by positivity) hT (by norm_num)
  rw [hs]
  linarith [Real.rpow_nonneg hT0Impl.le (-(1 / 2 : ℝ))]

private theorem powLeLog_34 {T U : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) {Q q : ℕ} (hQ : 0 < Q) (hq : 0 < q)
    (mvPowerSeriesPderiv_2 : Real.log Q + 10 * Real.log T ≤ U) (hLogLeU : Real.log q + 30 * Real.log T ≤ U) :
    (Q : ℝ) * T ^ 4 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧ (q : ℝ) * T ^ 10 ≤ (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ∧
      Real.log (Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) ≤ U := by
  have h10Impl : (1 : ℝ) ≤ 10 ^ 5000 := one_le_pow₀ (by norm_num)
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans h10Impl hT
  have hT0Impl : 0 < T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hTBound_2 : 100 ≤ T := le_trans (by
    calc (100 : ℝ) = 10 ^ 2 := by norm_num
      _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT
  have hN1 : T ≤ (⌈T⌉₊ : ℝ) := Nat.le_ceil T
  have hN2 : (⌈T⌉₊ : ℝ) ≤ 2 * T := by
    have := Nat.ceil_lt_add_one hT0Impl.le
    linarith only [this, coefficientNormInProof]
  have hAevalGtElim : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hq0Impl : (0 : ℝ) < q := by exact_mod_cast hq
  have hcast : ((Q * ⌈T⌉₊ ^ 4 + q * ⌈T⌉₊ ^ 10 : ℕ) : ℝ) = Q * (⌈T⌉₊ : ℝ) ^ 4 + q * (⌈T⌉₊ : ℝ) ^ 10 := by
    push_cast; ring
  have hA : (Q : ℝ) * T ^ 10 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hAevalGtElim.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [mvPowerSeriesPderiv_2]
  have hB : (q : ℝ) * T ^ 30 ≤ Real.exp U := by
    rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul hq0Impl.ne' (by positivity), Real.log_pow]
    push_cast; linarith only [hLogLeU]
  have primrecGtPair : (0 : ℝ) ≤ T ^ 4 := by positivity
  have hLowerIdentity : (0 : ℝ) ≤ T ^ 10 := by positivity
  have extInProof_11 : T ^ 4 ≤ (⌈T⌉₊ : ℝ) ^ 4 := pow_le_pow_left₀ hT0Impl.le hN1 4
  have hCardEqBy_26 : T ^ 10 ≤ (⌈T⌉₊ : ℝ) ^ 10 := pow_le_pow_left₀ hT0Impl.le hN1 10
  have varsX_2 : (⌈T⌉₊ : ℝ) ^ 4 ≤ (2 * T) ^ 4 := pow_le_pow_left₀ (by positivity) hN2 4
  have hPowEqPowLePowLeft_9 : (⌈T⌉₊ : ℝ) ^ 10 ≤ (2 * T) ^ 10 := pow_le_pow_left₀ (by positivity) hN2 10
  refine ⟨?_, ?_, ?_⟩
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left extInProof_11 hAevalGtElim.le
    have a2 : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
    linarith only [a1, a2]
  · rw [hcast]
    have a1 := mul_le_mul_of_nonneg_left hCardEqBy_26 hq0Impl.le
    have a2 : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
    linarith only [a1, a2]
  · rw [Real.log_le_iff_le_exp (by rw [hcast]; positivity), hcast]
    have e1 : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 ≤ Real.exp U / 2 := by
      have h6Impl : (2 : ℝ) ^ 5 ≤ T ^ 6 := by
        calc (2 : ℝ) ^ 5 ≤ 100 ^ 6 := by norm_num
          _ ≤ T ^ 6 := pow_le_pow_left₀ (by norm_num) hTBound_2 6
      have : (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ 16 * Real.exp U := by
        calc (Q : ℝ) * (⌈T⌉₊ : ℝ) ^ 4 * T ^ 6 ≤ Q * (2 * T) ^ 4 * T ^ 6 := by gcongr
          _ = 16 * (Q * T ^ 10) := by ring
          _ ≤ 16 * Real.exp U := by linarith only [hA]
      have hx : (0 : ℝ) ≤ Q * (⌈T⌉₊ : ℝ) ^ 4 := by positivity
      nlinarith only [this, h6Impl, hx]
    have e2 : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 ≤ Real.exp U / 2 := by
      have memComplSingletonIff : (2 : ℝ) ^ 11 ≤ T ^ 20 := by
        calc (2 : ℝ) ^ 11 ≤ 100 ^ 20 := by norm_num
          _ ≤ T ^ 20 := pow_le_pow_left₀ (by norm_num) hTBound_2 20
      have : (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ 1024 * Real.exp U := by
        calc (q : ℝ) * (⌈T⌉₊ : ℝ) ^ 10 * T ^ 20 ≤ q * (2 * T) ^ 10 * T ^ 20 := by gcongr
          _ = 1024 * (q * T ^ 30) := by ring
          _ ≤ 1024 * Real.exp U := by linarith only [hB]
      have hx : (0 : ℝ) ≤ q * (⌈T⌉₊ : ℝ) ^ 10 := by positivity
      nlinarith only [this, memComplSingletonIff, hx]
    linarith only [e1, e2]

theorem rBound_23 : ∃ c : ℕ, ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z : ℝ}
    {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → MatrixInProof} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {D R o ε S S₁ realInProof_39 : ℝ}
    (q₂ : σ → ℕ) [∀ α, NeZero (q₂ α)] [∀ α, NeZero (aevalCondition_3 P q q₂ α)],
    ResidueFamilyEstimates.TendstoNhdsCondition sc → sc.e ≤ (sc.T ^ c)⁻¹ → NumberFieldFinrankCondition_9 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, (P α).SubringLamCondition m k₀ k₁) → (∀ α, zc ≤ Real.log (q α)) → (∀ α, Real.log (q α) ≤ z) → 1 ≤ z →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → FamilyOperations.ElimBoundHRData S S₁ realInProof_39 → R ≤ S₁ / 2 →
    (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 → (∀ α, Real.log (q α) + 30 * Real.log sc.T ≤ U) →
    lo + (c + 30) * Real.log sc.T ≤ U → zc ≤ lo → U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, zc ≤ Real.log (q₂ α) ∧ Real.log (q₂ α) ≤ z) → (∀ α, Real.log (q₂ α) + 30 * Real.log sc.T ≤ U) → 1 ≤ Fintype.card σ →
    ∀ s : mvPolynomialInProof_2 w sc h η P q D R o ε,
      ∃ s' : mvPolynomialInProof_2 w sc h η P (aevalCondition_3 P q q₂) (D + S₁ ^ 6 * Real.log S) (R + realInProof_39) (o + 2 * realInProof_39) (ε + o₁ sc),
        s'.y = famBox_13 P q₂ s.y ∧ ∀ δ : ℝ, ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η P) s.y lo U δ →
          ResidueFamilyEstimates.AlgebraMapCondition_2 sc (ofApply h η (P)) s'.y lo (U - 10 * Real.log sc.T) (δ + o₁ sc) := by
  refine ⟨0, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z σ _ _ P q _ D R o ε S S₁ realInProof_39 q₂ _ _ hT actInProof_40 hsup epInProof_3 actInProof_36 actInProof_38 hz1Impl cardInProof_128
    hr hR actInProof_42 hD hLogLeU actInProof_44 actInProof_39 hUT hq₂ hLogIdentity_109 actInProof_45 s
  classical
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le one_pos coefficientNormInProof
  have hLogBound_37 : 0 ≤ Real.log sc.T := Real.log_nonneg coefficientNormInProof
  set M : ℝ := (Fintype.card σ : ℝ) with hMdefImpl
  have hM0Impl : 0 ≤ M := Nat.cast_nonneg _
  have hOneLeSM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  set b : ℝ := Real.sqrt (1 / sc.T) with hBEqMatrix
  have hb0Impl : 0 ≤ b := Real.sqrt_nonneg _
  have hnum := sqrtLePow_7 hT.1
  have hLogEqBy_7 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_nonneg hT0Impl.le _
  have hsq : Real.sqrt (∑ _α : σ, b ^ 2) = b * Real.sqrt M := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul hM0Impl, Real.sqrt_sq hb0Impl, mul_comm]
  have hOfApplyIdentity_16 : ∀ α, AevalCondition_5 P α → (P α).of_applyInProof h η = fun _ _ => 0 := by
    intro α hα
    funext j μ
    simp only [MatrixInProof.of_applyInProof]
    split_ifs <;> simp [hα j]
  have hOfApplyIdentity_19 : ∀ α, AevalCondition_5 P α → rangeIoi sc.n ((P α).of_applyInProof h η) ((P α).of_applyInProof h η) = 0 := by
    intro α hα
    rw [hOfApplyIdentity_16 α hα]
    simp [rangeIoi]
  have finsuppSingle_53 : ∀ (x : w.A.M.F) (g : ℝ), |radius x ^ 2 - g| ≤ 1 / sc.T → g = 0 → dist x 0 ≤ b := by
    intro x g hx hg
    subst hg
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hx
    exact (le_abs_self _).trans (Real.abs_le_sqrt hx)
  have he : 100 * sc.e * sc.T ≤ 1 / sc.T := by
    have memComplSingletonIff : sc.e ≤ (sc.T ^ (20 : ℕ))⁻¹ := by
      have := hT.2.2
      rwa [Real.rpow_neg hT0Impl.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
    have hTBound_2 : (100 : ℝ) ≤ sc.T := le_trans (by
      calc (100 : ℝ) = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
    have hp : 100 * sc.T ^ 2 ≤ sc.T ^ 20 := by
      have e : sc.T ^ 20 = sc.T ^ 18 * sc.T ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_trans hTBound_2 (le_self_pow₀ coefficientNormInProof (by norm_num))) (sq_nonneg _)
    have hPowEqPolynomial : 0 < sc.T ^ 20 := by positivity
    rw [le_div_iff₀ hT0Impl]
    calc 100 * sc.e * sc.T * sc.T ≤ 100 * (sc.T ^ 20)⁻¹ * sc.T * sc.T := by gcongr
      _ = 100 * sc.T ^ 2 / sc.T ^ 20 := by rw [div_eq_mul_inv]; ring
      _ ≤ 1 := by rw [div_le_one hPowEqPolynomial]; exact hp
  have hcell : ∀ α, AevalCondition_5 P α → ∃ ζ : NeZeroFamZModCellData w sc (q₂ α) ((P α).of_applyInProof h η), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
    intro α _
    exact (hsup (P α) (epInProof_3 α)).2 (q₂ α) (hq₂ α).1 (by linarith [hLogIdentity_109 α, hLogBound_37])
  have hAevalIdentity_18 : ∀ α, ¬ AevalCondition_5 P α → q α = aevalCondition_3 P q q₂ α := fun α hα => by simp [aevalCondition_3, hα]
  have hAevalCondition : ∀ α, AevalCondition_5 P α → q₂ α = aevalCondition_3 P q q₂ α := fun α hα => by simp [aevalCondition_3, hα]
  let ζ' : ∀ α, NeZeroFamZModCellData w sc (aevalCondition_3 P q q₂ α) ((P α).of_applyInProof h η) := fun α =>
    if hα : AevalCondition_5 P α then artinLSeries_76 (hAevalCondition α hα) (hcell α hα).choose else artinLSeries_76 (hAevalIdentity_18 α hα) (s.ζ α)
  have hgood : ∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ' α) := by
    intro α
    by_cases hα : AevalCondition_5 P α
    · simp only [ζ', hα, ↓reduceDIte]
      exact artinLSeries_72 _ _ (hcell α hα).choose_spec
    · simp only [ζ', hα, ↓reduceDIte]
      exact artinLSeries_72 _ _ (s.good α)
  have : Nonempty (Box q) := ⟨fun _ => 0⟩
  have logHeightLeNum : RationalPointInProof (famBox_13 P q₂ s.y) (R + realInProof_39) (D + S₁ ^ 6 * Real.log S) (o + 2 * realInProof_39) := by
    have hS₁ := hr.hPowBound_6
    have hS := hr.hPowLeS
    exact rationalPointPush hr (by linarith) (by linarith) (rationalPointComapSubmodule _ s.rat)
  let F : ∀ α, FamImpl w (ZMod (q α)) := fun α => if AevalCondition_5 P α then aevalIff else (s.ζ α).toFamImpl
  let G : ∀ α, FamImpl w (ZMod (aevalCondition_3 P q q₂ α)) := fun α => if AevalCondition_5 P α then aevalIff else (ζ' α).toFamImpl
  have hAddBound_16 : CondSuccCondition (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl) (FamImpl.productSubmodules F) (b * Real.sqrt M) := by
    rw [← hsq]
    refine CondSuccCondition.productSubmodules fun α X hX => ?_
    by_cases hα : AevalCondition_5 P α
    · simp only [F, hα, ↓reduceIte]
      exact finsuppSingle_53 _ _ ((s.good α).powEqFinrank X hX) (hOfApplyIdentity_19 α hα)
    · simp only [F, hα, ↓reduceIte, dist_self]
      exact hb0Impl
  have hAddSubgroupDistinct : CondSuccCondition (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl) (FamImpl.productSubmodules G) (b * Real.sqrt M) := by
    rw [← hsq]
    refine CondSuccCondition.productSubmodules fun α X hX => ?_
    by_cases hα : AevalCondition_5 P α
    · simp only [G, hα, ↓reduceIte]
      exact finsuppSingle_53 _ _ ((hgood α).powEqFinrank X hX) (hOfApplyIdentity_19 α hα)
    · simp only [G, hα, ↓reduceIte, dist_self]
      exact hb0Impl
  have hpushImpl : ∀ X : MixedSampleSpace → Box (aevalCondition_3 P q q₂), IsUniformLocal X →
      (famBox_13 P q₂ (FamImpl.productSubmodules F)).Y X = (FamImpl.productSubmodules G).Y X := by
    intro X hX
    obtain ⟨U', hU', hind⟩ := isRatLeSqrt (Box q) hX.1
    have evalInProof_31 : IsUniformLocal (pairVariables X U') := indepIff.mpr ⟨hX, hU', hind.symm⟩
    have hvalImpl : (comapSubmodule (boxInProof_24 P) (boxInProof_26 P) (FamImpl.productSubmodules F)).Y (pairVariables X U') = (FamImpl.productSubmodules G).Y X := by
      show FamImpl.spanUniv_5 F (fun o => boxInProof_24 P (pairVariables X U' o)) = FamImpl.spanUniv_5 G X
      unfold FamImpl.spanUniv_5
      congr 1
      funext α
      by_cases hα : AevalCondition_5 P α
      · simp only [F, G, hα, ↓reduceIte]
        rfl
      · simp only [F, G, hα, ζ', ↓reduceDIte, ↓reduceIte]
        rw [zModIdentity_260]
        congr 1
        funext o
        simp [boxInProof_24, hα]
    show (push _).Y X = _
    rw [pushIdentity _ X U' evalInProof_31, hvalImpl]
    exact ENNRealIsDenseTheory.uIdentity_4 ((FamImpl.productSubmodules G).fix X hX)
  have hn1 : CondSuccCondition (famBox_13 P q₂ s.y) (famBox_13 P q₂ (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)) (ε * Real.sqrt M) :=
    CondSuccCondition.push (CondSuccCondition.comapSubmodule (boxInProof_26 P) s.isOpenMemTarget)
  have hn2 : CondSuccCondition (famBox_13 P q₂ (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)) (famBox_13 P q₂ (FamImpl.productSubmodules F)) (b * Real.sqrt M) :=
    CondSuccCondition.push (CondSuccCondition.comapSubmodule (boxInProof_26 P) hAddBound_16)
  have hbo : 2 * b ≤ o₁ sc := by
    unfold o₁ ResidueFamilyEstimates.oneInProof
    linarith [hnum, hLogEqBy_7, hb0Impl]
  have valuationAlgebraMap_5 : CondSuccCondition (famBox_13 P q₂ s.y) (FamImpl.productSubmodules fun α => (ζ' α).toFamImpl) ((ε + o₁ sc) * Real.sqrt M) := by
    intro X hX
    have e1 := hn1 X hX
    have e2 := hn2 X hX
    have e3Impl := hAddSubgroupDistinct X hX
    rw [hpushImpl X hX] at e2
    rw [dist_comm] at e3Impl
    have e4 := mul_le_mul_of_nonneg_right hbo hOneLeSM
    calc dist _ _ ≤ dist ((famBox_13 P q₂ s.y).Y X) ((famBox_13 P q₂ (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X) +
          dist ((famBox_13 P q₂ (FamImpl.productSubmodules fun α => (s.ζ α).toFamImpl)).Y X) ((FamImpl.productSubmodules G).Y X) +
          dist ((FamImpl.productSubmodules G).Y X) ((FamImpl.productSubmodules fun α => (ζ' α).toFamImpl).Y X) := dist_triangle4 _ _ _ _
      _ ≤ (ε + o₁ sc) * Real.sqrt M := by nlinarith
  refine ⟨⟨ζ', hgood, famBox_13 P q₂ s.y, logHeightLeNum, valuationAlgebraMap_5⟩, rfl, ?_⟩
  intro δ hMatrixGtOfApply
  unfold ResidueFamilyEstimates.AlgebraMapCondition_2 at hMatrixGtOfApply ⊢
  intro Q _ hQq hQl J
  have hσ : M ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans (le_mul_of_one_le_right hM0Impl hz1Impl) cardInProof_128
  have hN : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hT0Impl
  have hQPos : ∀ α, 0 < Q α := fun α => Nat.pos_of_ne_zero (NeZero.ne _)
  have hAddLeFoldl := fun α => powLeLog_34 hT.1 (hQPos α) (Nat.pos_of_ne_zero (NeZero.ne (q α)))
    (by linarith [(hQl α).2]) (hLogLeU α)
  let Q₀ : σ → ℕ := fun α => Q α * ⌈sc.T⌉₊ ^ 4 + q α * ⌈sc.T⌉₊ ^ 10
  have hPosOfNeZeroIdentity_5 : ∀ α, 0 < Q₀ α := fun α =>
    lt_of_lt_of_le (Nat.mul_pos (hQPos α) (pow_pos hN 4)) (Nat.le_add_right _ _)
  have : ∀ α, NeZero (Q₀ α) := fun α => ⟨(hPosOfNeZeroIdentity_5 α).ne'⟩
  have hPowIdentity_372 : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q₀ α := fun α => (hAddLeFoldl α).2.1
  have hCoeffEqBy_11 : ∀ α, (Q α : ℝ) * sc.T ^ 4 ≤ Q₀ α := fun α => (hAddLeFoldl α).1
  have hLogIdentity_171 : ∀ α, lo ≤ Real.log (Q₀ α) ∧ Real.log (Q₀ α) ≤ U := fun α => by
    refine ⟨?_, (hAddLeFoldl α).2.2⟩
    have hle : (Q α : ℝ) ≤ Q₀ α :=
      le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ coefficientNormInProof)) (hCoeffEqBy_11 α)
    exact le_trans (hQl α).1 (Real.log_le_log (by exact_mod_cast hQPos α) hle)
  have J₀ : ∀ α, w.AtTopMeasureCondition sc (Q₀ α) ((P α).of_applyInProof h η) := fun α =>
    Classical.choice ((hsup (P α) (epInProof_3 α)).1 (Q₀ α) (hLogIdentity_171 α).1 (by linarith [(hLogIdentity_171 α).2, hLogBound_37]))
  have h0 : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) s.y (δ * Real.sqrt M) :=
    hMatrixGtOfApply Q₀ hPowIdentity_372 hLogIdentity_171 J₀
  let K : ∀ α, FamImpl w (ZMod (Q₀ α)) := fun α => if AevalCondition_5 P α then aevalIff else (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl
  have hK : CondSuccCondition (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules K) (b * Real.sqrt M) := by
    rw [← hsq]
    refine CondSuccCondition.productSubmodules fun α X hX => ?_
    by_cases hα : AevalCondition_5 P α
    · simp only [K, hα, ↓reduceIte]
      exact finsuppSingle_53 _ _ (((J₀ α).rangeIoiLeMul w hX).trans he) (hOfApplyIdentity_19 α hα)
    · simp only [K, hα, ↓reduceIte, dist_self]
      exact hb0Impl
  have hSubmoduleZMod_5 : ∀ Z Z' : MixedSampleSpace → (∀ α, ZMod (Q₀ α)), (∀ o α, ¬ AevalCondition_5 P α → Z o α = Z' o α) →
      (FamImpl.productSubmodules K).Y Z = (FamImpl.productSubmodules K).Y Z' := by
    intro Z Z' hZImpl
    show FamImpl.spanUniv_5 K Z = FamImpl.spanUniv_5 K Z'
    unfold FamImpl.spanUniv_5
    congr 1
    funext α
    by_cases hα : AevalCondition_5 P α
    · simp only [K, hα, ↓reduceIte]
      rfl
    · rw [show (fun o => Z o α) = (fun o => Z' o α) from funext fun o => hZImpl o α hα]
  let zModBox : (∀ α, ZMod (Q₀ α)) → Box q → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if AevalCondition_5 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  let elimPos_3 : (∀ α, ZMod (Q₀ α)) → Box (aevalCondition_3 P q q₂) → (∀ α, ZMod (Q₀ α)) := fun a d α =>
    if AevalCondition_5 P α then a α else a α + ((d α).val : ZMod (Q₀ α))
  have hbq : ∀ d, Function.Bijective fun a => zModBox a d := by
    intro d
    have e : (fun a => zModBox a d) =
        fun a => a + (fun α => if AevalCondition_5 P α then 0 else ((d α).val : ZMod (Q₀ α))) := by
      funext a α
      by_cases hα : AevalCondition_5 P α <;> simp [zModBox, hα]
    rw [e]
    exact (Equiv.addRight _).bijective
  have haddImpl : ∀ d : Box (aevalCondition_3 P q q₂), Function.Bijective fun a : (∀ α, ZMod (Q₀ α)) => zMod_2 a d :=
    fun d => (Equiv.addRight (fun α => ((d α).val : ZMod (Q₀ α)))).bijective
  have h1 := actInProof_3 h0 hK
  have h2 : Le zModBox (FamImpl.productSubmodules K) s.y (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    actInProof_10 h1 hbq (fun A X => hSubmoduleZMod_5 _ _ (fun o α hα => by simp [zMod_2, zModBox, hα]))
  have h3 := actGt h2 (boxInProof_26 (q := q) (q₂ := q₂) P)
  have h4 : Le elimPos_3 (FamImpl.productSubmodules K) (famBox_13 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) := by
    refine pushInProof_2 (hMap_290 := elimPos_3) ?_ h3
    intro a p
    funext α
    by_cases hα : AevalCondition_5 P α
    · simp [zModBox, elimPos_3, hα]
    · have hlt : (p.1 α).val < q α := lt_of_lt_of_eq (ZMod.val_lt _) (hAevalIdentity_18 α hα).symm
      have hm : boxInProof_24 P p α = (((p.1 α).val : ℕ) : ZMod (q α)) := by
        simp only [boxInProof_24, hα, ↓reduceIte]
      simp only [zModBox, elimPos_3, hα, ↓reduceIte]
      rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have h5 : Le zMod_2 (FamImpl.productSubmodules K) (famBox_13 P q₂ s.y) (δ * Real.sqrt M + 2 * (b * Real.sqrt M)) :=
    actInProof_10 h4 haddImpl (fun A X => hSubmoduleZMod_5 _ _ (fun o α hα => by simp [zMod_2, elimPos_3, hα]))
  have hKs : CondSuccCondition (FamImpl.productSubmodules K) (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (b * Real.sqrt M) := fun X hX => by
    rw [dist_comm]
    exact hK X hX
  have h6Impl := actInProof_3 h5 hKs
  have h7 : Le zMod_2 (FamImpl.productSubmodules fun α => (J₀ α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (famBox_13 P q₂ s.y) ((δ + 4 * b) * Real.sqrt M) :=
    actInProof h6Impl (le_of_eq (by ring))
  have h8Impl := ResidueFamilyEstimates.actInProof_5 (p := ofApply h η P) hT hσ (famBox_13 P q₂ s.y) (Q₀ := Q₀) (Q := Q)
    (fun α => le_trans (hLogIdentity_171 α).2 (by linarith [hUT, hLogBound_37])) J₀ h7
    (fun α => le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof (by norm_num)) (Nat.cast_nonneg _))
      (hQq α)) hCoeffEqBy_11 J
  refine actInProof h8Impl (mul_le_mul_of_nonneg_right ?_ hOneLeSM)
  unfold o₁ ResidueFamilyEstimates.oneInProof
  linarith [hnum]

end ArtinLSeries.BoxShearEstimates
