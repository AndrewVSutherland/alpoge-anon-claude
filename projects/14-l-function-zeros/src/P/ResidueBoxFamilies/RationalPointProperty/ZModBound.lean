module
public import P.ResidueBoxFamilies.RationalPointProperty.Matrix2
public import P.ResidueBoxFamilies.RationalPointProperty.RangeFilter
public import P.BoxTileEstimates.RationalApproximation.FilterIndicator
public import P.ResidueBoxFamilies.RationalPointProperty.AddRightEmbeddingValRev
public import P.ResidueBoxProfiles.ShiftedFamilyCores.MulVec
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.RationalPointProperty.SomeRev

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Base.BaseRpowMulTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.Filter ArtinLSeries.CoefficientNets ArtinLSeries.RampProfiles ArtinLSeries.ProjectiveLineCones

namespace ToNatLeProdLeProdTheory

theorem yIdentity_27 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {Γ : Type} [Fintype Γ] {ξ ζ : FamImpl w Γ} (h : ξ.Y = ζ.Y) : ξ = ζ := by
  cases ξ
  cases ζ
  cases h
  rfl

theorem cardLeIcc {κ m : ℕ} (𝓔 : Finset (matrixInProof_2 κ m → ℤ)) (N e : ℕ) [NeZero N]
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) (hb : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ 2 ^ e) :
    Fintype.card (CoeffEvalCondition 𝓔 N) ≤ (2 ^ (e + 2)) ^ Fintype.card (matrixInProof_2 κ m) := by
  classical
  have hmem : ∀ x, matrixInProof_47 𝓔 N x ∈ Fintype.piFinset fun _ : matrixInProof_2 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e) := by
    intro x
    rw [Fintype.mem_piFinset]
    intro α
    have h := abs_le.1 (hb x α)
    rw [Finset.mem_Icc]
    constructor
    · exact_mod_cast h.1
    · exact_mod_cast h.2
  have h1 := Fintype.card_le_of_injective
    (fun x => (⟨matrixInProof_47 𝓔 N x, hmem x⟩ : Fintype.piFinset fun _ : matrixInProof_2 κ m => Finset.Icc (-(2 : ℤ) ^ e) (2 ^ e)))
    (fun x y hxy => hinj (congrArg Subtype.val hxy))
  rw [Fintype.card_coe, Fintype.card_piFinset] at h1
  refine h1.trans ?_
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod' fun _ _ => ?_
  rw [Int.card_Icc, Int.toNat_le]
  have h2 : (1 : ℤ) ≤ 2 ^ e := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (e + 2) = 2 ^ e * 4 := by rw [pow_add]; norm_num
  push_cast
  rw [h3]
  linarith

end ToNatLeProdLeProdTheory

open ToNatLeProdLeProdTheory in
theorem zModBound_2 (hH : ZeroFreeHalfPlane.NeZeroMeasurableConditionCondition) : ∃ naturalInProof_34 : ℕ, ∀ ce : ℕ, naturalInProof_34 ≤ ce → ∀ CsImpl : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (h η ε Θ : ℝ) (m κ kl hMap N R : ℕ) [NeZero N],
    ∀ hS : InjectiveMulVecCondition ce C c B x sc h η ε Θ m κ kl hMap N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, ZeroFreeHalfPlane.rangeIoi sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.AtTopMeasureCondition sc q (a φ),
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), InjectiveMatrixCondition CsImpl 𝓔 N →
      (N : ℝ) * (CsImpl : ℝ) ^ m * ((κ : ℝ) * m) ^ CsImpl * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : SpecAlgebraicClosureCarrier, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (matrixZMod_14 𝓔 N (2 ^ e)) (FamImpl.smul (padicIntDistinct v) (ShiftedCoefficientFamilies.evalIdentity_2 (fun _ : matrixInProof_2 κ m => 2 ^ e) v 0 (ShiftedCoefficientFamilies.famZMod (Q := fun _ : matrixInProof_2 κ m => q) 0 fun α => J₀ α.1)))
        (FamImpl.smul (padicIntDistinct v) (famInProof (w := w) m v (matrixInProof_47 𝓔 N))) (4 * ResidueFamilyEstimates.oneInProof sc 5) := by
  refine ⟨0, fun _ _ CsImpl => ⟨0, fun _ _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl hMap N R _ hS e q _ he1 he2Impl hLogLePow_13 baseInProof_26 a _ J₀ 𝓔 depInProof_133 hB v _
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hS.subfieldIdentity_2.1
  have hT0Impl : 0 < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  set u := sc.T ^ (1 / 1000 : ℝ) with hu
  have hu0 : 0 ≤ u := Real.rpow_nonneg hT0Impl.le _
  have hPowIdentity_60 : u ^ 1000 = sc.T := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hCoeffIdentity_3 : sc.T ^ (1 / 100 : ℝ) = u ^ 10 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]
    norm_num
  have hMulLeU : Θ ^ 3 ≤ u := by
    refine le_of_pow_le_pow_left₀ (n := 1000) (by norm_num) hu0 ?_
    rw [hPowIdentity_60, ← pow_mul]
    exact (pow_le_pow_right₀ hOneStrictBound_2 (by omega)).trans hS.hPowBound_11
  have hPowEqLeTrans : Θ ≤ Θ ^ 3 := le_self_pow₀ hOneStrictBound_2 (by norm_num)
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have logNumberField_3 : u ≤ sc.T := by
    rw [← hPowIdentity_60]
    exact le_self_pow₀ hu1 (by norm_num)
  have hIdealGtElim : u * u ≤ u ^ 10 := by
    calc u * u = u ^ 2 := by ring
      _ ≤ u ^ 10 := pow_le_pow_right₀ hu1 (by norm_num)
  have hK : (Fintype.card (matrixInProof_2 κ m) : ℝ) ≤ u := by
    show (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ u
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hS.realInProof_13 (by linarith [hS.realInProof_9]) (by positivity) (by linarith)
    have h2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ))
          (by linarith [hS.leTransLe] : (0 : ℝ) ≤ Θ - 2),
        mul_nonneg (by linarith : (0 : ℝ) ≤ Θ) (by linarith : (0 : ℝ) ≤ Θ - 1)]
    linarith
  have hLogEqLogNonneg_16 : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| * sc.T ^ 4 ≤ 2 ^ e := fun x α =>
    (mul_le_mul_of_nonneg_right (depInProof_133.2.2 x α) (by positivity)).trans hB
  have hbdImpl : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ 2 ^ e := fun x α =>
    (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ coefficientNormInProof)).trans (hLogEqLogNonneg_16 x α)
  have hl2Impl : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    norm_num at this ⊢
    linarith
  have hLogEqLogNonneg_6 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hΓ : Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hpos : 0 < Fintype.card (CoeffEvalCondition 𝓔 N) := by
      obtain ⟨y, hy⟩ := depInProof_133.1
      exact Fintype.card_pos_iff.2 ⟨(⟨y, hy⟩, 0)⟩
    have hcR : (Fintype.card (CoeffEvalCondition 𝓔 N) : ℝ) ≤ ((2 : ℝ) ^ (e + 2)) ^ Fintype.card (matrixInProof_2 κ m) := by
      exact_mod_cast cardLeIcc 𝓔 N e depInProof_133.2.1 hbdImpl
    have differentiableOnEqExp := Real.log_le_log (by exact_mod_cast hpos) hcR
    rw [Real.log_pow, Real.log_pow] at differentiableOnEqExp
    have hE : ((e + 2 : ℕ) : ℝ) * Real.log 2 ≤ u := by
      push_cast
      rw [add_mul]
      linarith [hS.leTransLe]
    calc Real.log (Fintype.card (CoeffEvalCondition 𝓔 N)) ≤ (Fintype.card (matrixInProof_2 κ m) : ℝ) * (((e + 2 : ℕ) : ℝ) * Real.log 2) := differentiableOnEqExp
      _ ≤ u * u := mul_le_mul hK hE (mul_nonneg (Nat.cast_nonneg _) hLogEqLogNonneg_6.le) hu0
      _ ≤ u ^ 10 := hIdealGtElim
      _ = sc.T ^ (1 / 100 : ℝ) := hCoeffIdentity_3.symm
  have hq : Real.log (∏ _α : matrixInProof_2 κ m, (q : ℝ)) + Real.log (∏ _α : matrixInProof_2 κ m, ((2 ^ e : ℕ) : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Real.log_pow, Real.log_pow, Finset.card_univ, Nat.cast_pow,
      Nat.cast_ofNat, Real.log_pow]
    have hq0Impl : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h1 : Real.log q + e * Real.log 2 ≤ u := by linarith
    have key : (Fintype.card (matrixInProof_2 κ m) : ℝ) * (Real.log q + e * Real.log 2) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [hCoeffIdentity_3]
      exact (mul_le_mul hK h1 (by positivity) hu0).trans hIdealGtElim
    rw [mul_add] at key
    linarith
  have hF : ShiftedCoefficientFamilies.famInProof_19 (w := w) (m := m) v 0 (matrixInProof_47 𝓔 N) = famInProof (w := w) m v (matrixInProof_47 𝓔 N) :=
    yIdentity_27 (funext fun X => by simp only [ShiftedCoefficientFamilies.famInProof_19, ShiftedCoefficientFamilies.famInProof_26, RadialMetricAction.valueEqZero_3, RadialMetricAction.boxEqTop])
  have h1 := ShiftedCoefficientFamilies.zModGt_36 (w := w) (Φ := Fin κ) (r := m) (q := fun _ => q) (q' := fun _ => 2 ^ e)
    (Γ := CoeffEvalCondition 𝓔 N) hS.subfieldIdentity_2 v 0 (by simp only [NNReal.coe_zero, add_zero]; linarith [hS.realInProof_9])
    (ShiftedCoefficientFamilies.famZMod (Q := fun _ : matrixInProof_2 κ m => q) 0 fun α => J₀ α.1) (matrixInProof_47 𝓔 N)
    (fun γ α => by push_cast; exact hLogEqLogNonneg_16 γ α) hq hΓ hK
  rw [hF] at h1
  have h2 := FamilyOperations.actSmul h1 (padicIntDistinct v)
  have algebraMapInProof_149 : (padicIntDistinct v : ℝ) ≤ 4 := by rcases v with _ | k <;> norm_num [padicIntDistinct]
  have hErrBound : 0 ≤ ResidueFamilyEstimates.oneInProof sc 5 := Real.rpow_nonneg hT0Impl.le _
  exact FamilyOperations.actInProof h2 (mul_le_mul_of_nonneg_right algebraMapInProof_149 hErrBound)

end ArtinLSeries.Base.BaseRpowMulTheory
