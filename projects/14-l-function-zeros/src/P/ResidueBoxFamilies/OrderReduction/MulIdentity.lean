module

public import P.ResidueBoxFamilies.OrderReduction.TopValLt
public import P.ResidueBoxFamilies.OrderReduction.UnivLeCard
public import P.GaloisReductionEstimates.RationalBoxSums.Coord
public import P.ResidueBoxFamilies.OrderReduction.ILeSqrt
public import P.EntropyEstimates.ScaleWindowEstimates.ZModGt
public import P.ResidueBoxFamilies.UniformVariables.ActMemRange
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.OrderReduction.ActAevalIff
public import P.ResidueBoxFamilies.RationalPointProperty.ZModGtRestrict
public import P.ResidueBoxFamilies.UniformVariables.FamGtCard2
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones

theorem mulIdentity_818 (hH : NeZeroMeasurableConditionCondition) (hR : PrimesCardCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition),
    padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : UltrafilterTendstoAtTopRepData) (g' : TendstoFinsetSumCondition), 4 * qInProof * sc.T ^ 20 ≤ (2 : ℝ) ^ sc'.n → padicAlgCl c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, UnivFilterCondition_2 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, qInProof * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
      (∀ i, sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (c * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i) →
      ((fun μ => ∑ j ∈ Finset.range g'.K, (g'.tendstoGtElimDistinct j).indicator 1 μ) =
        (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0)) →
    ∀ J : ∀ i, w.AtTopMeasureCondition sc' (2 ^ k i) (ZeroFreeHalfPlane.Cone.coneInProof_2 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
    ∀ δ₀ : ℝ, Le (zMod_19 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) δ₀ →
      Le (fun (A : matrixInProof_2 κ m → ZMod (2 ^ sc'.n)) (x : CoeffEvalCondition 𝓔 N) =>
          fun α => A α + ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
        (FamImpl.filterLocal (5 * m : ℝ≥0)) (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (δ₀ + Θ ^ C * sc.T ^ (-(1 / 81 : ℝ))) := by
  obtain ⟨MvPolynomialTotalDegreeCondition, addBound_2, hTop⟩ := zModGt_42 hH hR
  refine ⟨MvPolynomialTotalDegreeCondition + 10, addBound_2 + 3000, ?_⟩
  intro w sc g hE ε Θ r κ m N reflInProof_9 ϖ i₀ kl hMap hS 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 hR2Impl sc' g' hn' hEImpl hω hT' hG hβ
    he1 he2Impl k dirInProof_10 scInProof_16 hValueEqZero_15 hknImpl hKeyIdentity topInProof_65 J δ₀ hle
  obtain ⟨⟨-, -⟩, -, -, hPowBound_72, -⟩ := hEImpl.logBound
  obtain ⟨hPowEqBy, -, -⟩ := hEImpl.subfieldIdentity_2
  have hTBound_2 : (100 : ℝ) ≤ sc'.T := sc'.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc'.T := le_trans (by norm_num) hTBound_2
  have hAddBound_15 : 1 ≤ g'.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have hBaseIdentity_4 : 1 ≤ g'.β * sc'.T := one_le_mul_of_one_le_of_one_le hAddBound_15 coefficientNormInProof
  have hAddLeFoldl : ParWidthFactorialBoundTestData addBound_2 sc' g' := ParWidthFactorialBoundTestData.mono (by omega) hEImpl.logBound
  have hrp : sc'.T ^ (1 / 1000 : ℝ) ≤ sc'.T := by
    simpa using Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (by norm_num : (1 / 1000 : ℝ) ≤ 1)
  have hT0Impl : (0 : ℝ) ≤ sc'.T := le_trans (by norm_num) coefficientNormInProof
  have hScEqRpowNonneg : 0 ≤ sc'.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg hT0Impl _
  have hLogEqMulNonneg : ∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun i => by
    rw [hT']; exact scInProof_16 i
  have htop : ∀ i, ∀ B : MixedSampleSpace → ZMod (2 ^ k i), IsUniformLocal B →
      dist (projFixedByStabilizer (fun o => ((B o).val : ZMod (2 ^ sc'.n)))
          ((J i).Y B ⊞₂ (sc'.T ^ 2).toNNReal • entropyFiltration w.A.toGaussianGeometry fun o => (B o).val / 2 ^ sc'.n))
        (entropyFiltration w.A.toGaussianGeometry fun o => ((B o).val : ZMod (2 ^ sc'.n))) ^ 2 ≤ MvPolynomialTotalDegreeCondition * sc'.n / sc'.T := by
    intro i B hB
    have hY : sc'.Y ^ sc'.n * (g'.β * sc'.T) ^ (addBound_2 * (sc'.n + 1)) ≤ (2 : ℝ) ^ k i := by
      have hmono : (g'.β * sc'.T) ^ (addBound_2 * (sc'.n + 1)) ≤ (g'.β * sc'.T) ^ ((addBound_2 + 3000) * (sc'.n + 1)) :=
        pow_le_pow_right₀ hBaseIdentity_4 (Nat.mul_le_mul_right (sc'.n + 1) (by omega : addBound_2 ≤ addBound_2 + 3000))
      rcases le_total (sc'.Y ^ sc'.n) 0 with hy | hy
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hy (by positivity)) (by positivity)
      · exact le_trans (mul_le_mul_of_nonneg_left hmono hy) (hKeyIdentity i)
    have hexpImpl : (2 : ℝ) ^ k i ≤ Real.exp sc'.T := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ k i)]
      exact Real.exp_le_exp.2 (by linarith only [hLogEqMulNonneg i, hrp, hScEqRpowNonneg])
    have h1 := hTop w sc' g' hAddLeFoldl (by rw [hT']; exact he1) (by rw [hT']; exact he2Impl) (k i) (hknImpl i) hY hexpImpl
    rw [topInProof_65] at h1
    exact h1 (J i) B hB
  clear hTop
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith [hS.leTransLe]
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.hMLeR) hS.r_le
  have hcard : (Fintype.card (matrixInProof_2 κ m) : ℝ) = κ * (m + 1) := by
    simp [matrixInProof_2, Fintype.card_prod, Fintype.card_fin]
  have hν : (sc'.n : ℝ) * Real.log 2 ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    have h0 : (sc'.n : ℝ) ≤ k 0 := by exact_mod_cast hknImpl 0
    calc (sc'.n : ℝ) * Real.log 2 ≤ k 0 * Real.log 2 :=
          mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num))
      _ = Real.log ((2 : ℝ) ^ k 0) := (Real.log_pow _ _).symm
      _ ≤ _ := hLogEqMulNonneg 0
  have hLogLePow_12 : ∀ α : matrixInProof_2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := fun α => by
    push_cast; exact hLogEqMulNonneg α.2
  have hLogEqLogNonneg_8 : ∀ α : matrixInProof_2 κ m, 0 ≤ Real.log ((2 ^ k α.2 : ℕ) : ℝ) := fun α =>
    Real.log_nonneg (by push_cast; exact one_le_pow₀ (by norm_num))
  obtain ⟨hσ, inlInProof_57, hτ1, hnum⟩ := ValLtAddMulDivLeftTheory.iLeSqrt (T := sc'.T) (Θ := Θ) (θ := ((5 * m : ℝ≥0) : ℝ))
    (I := (Fintype.card (matrixInProof_2 κ m) : ℝ)) (R := max qInProof 0) (P := (2 : ℝ) ^ sc'.n)
    (S := ∑ α : matrixInProof_2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ)) (ν := (sc'.n : ℝ)) (C := (MvPolynomialTotalDegreeCondition : ℝ))
    hPowEqBy hS.leTransLe
    (by rw [hT']; exact le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hS.hPowBound_7)
    (by positivity) (by push_cast; linarith only [hMBound_6])
    (by positivity)
    (by
      rw [hcard]
      have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hS.realInProof_6 (by linarith only [hMBound_6]) (by positivity) (by linarith only [hOneStrictBound_2])
      nlinarith only [h1, hOneStrictBound_2])
    (le_max_right _ _)
    (by rcases le_total qInProof 0 with h | h
        · rw [max_eq_right h]; simp
        · rw [max_eq_left h, hT']; exact hn')
    (by positivity)
    (Finset.sum_nonneg fun α _ => hLogEqLogNonneg_8 α)
    (by
      calc ∑ α : matrixInProof_2 κ m, Real.log ((2 ^ k α.2 : ℕ) : ℝ) ≤ ∑ _α : matrixInProof_2 κ m, sc'.T ^ (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun α _ => by linarith only [hLogLePow_12 α, hScEqRpowNonneg]
        _ = _ := by simp)
    (by positivity) hν (by positivity)
    (by have := hS.sizeLePow_2; push_cast at this; linarith only [this])
  have h1 := FamilyOperations.actGt_3 hle (ValLtAddMulDivLeftTheory.topInProof_29 (κ := κ) hknImpl)
  have hM := FamilyOperations.comapSubmodule_4 (FamilyOperations.uniqueApplySymmApply (ValLtAddMulDivLeftTheory.topInProof_29 (κ := κ) hknImpl))
    (FamilyOperations.smulInProof (5 * m : ℝ≥0) (ResidueFamilyEstimates.famGtCard (sc := sc') hEImpl.subfieldIdentity_2 (by rwa [hT'] at hσ ⊢)
      (Q := fun α : matrixInProof_2 κ m => 2 ^ k α.2) (fun α => by linarith only [hLogLePow_12 α, hScEqRpowNonneg]) (fun α => J α.2) le_rfl))
  have h2 := FamilyOperations.actInProof_9 h1 (ValLtAddMulDivLeftTheory.bijectiveGtTop 𝓔 N) inlInProof_57 hτ1
    (by
      first
      | exact ValLtAddMulDivLeftTheory.univLeCard_5 (κ := κ) (N := N) hknImpl (𝓔 := 𝓔) matrixInProof_955
      | (convert ValLtAddMulDivLeftTheory.univLeCard_5 (κ := κ) (N := N) hknImpl (𝓔 := 𝓔) matrixInProof_955 using 4 <;> rfl)
      | (convert ValLtAddMulDivLeftTheory.univLeCard_5 (κ := κ) (N := N) hknImpl (𝓔 := 𝓔) matrixInProof_955 using 2 <;> simp)) hM
  have h3 := FamilyOperations.eNNRealBound h2 (FamilyOperations.ActHcommTheory.actAevalIff_2 (w := w) (ValLtAddMulDivLeftTheory.bijectiveGtTop 𝓔 N)
    ((5 * m : ℝ≥0) * (sc'.T ^ 2).toNNReal) Prod.snd (fun _ _ => rfl))
  have h4 := FamilyOperations.pushInProof (hMap_290 := fun (A : matrixInProof_2 κ m → ZMod (2 ^ sc'.n)) (x : CoeffEvalCondition 𝓔 N) =>
      fun α => A α + ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n)))
    (fun x => (Equiv.addRight fun α => ((matrixInProof_47 𝓔 N x α : ℤ) : ZMod (2 ^ sc'.n))).bijective)
    (fun _ _ => rfl) h3
  have h5 := FamilyOperations.actInProof_3 h4 (ValLtAddMulDivLeftTheory.pushComapSubmodule hknImpl J (5 * m : ℝ≥0) htop)
  have hz : FamilyOperations.CondSuccCondition (FamilyOperations.add (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) FamilyOperations.aevalIff) (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) 0 := by
    intro X hX
    simp [FamilyOperations.add, FamImpl.famInProof_4, FamilyOperations.aevalIff]
  have h6Impl := FamilyOperations.actInProof_2 h5 hz
  refine FamilyOperations.actInProof h6Impl ?_
  have hpowImpl : Θ ^ 10 ≤ Θ ^ (MvPolynomialTotalDegreeCondition + 10) := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
  have hTT : 0 ≤ sc.T ^ (-(1 / 81 : ℝ)) := Real.rpow_nonneg (by rw [← hT']; exact hT0Impl) _
  rw [hT'] at hnum
  simp only [ResidueFamilyEstimates.oneInProof]
  rw [hT']
  linarith only [hnum, mul_le_mul_of_nonneg_right hpowImpl hTT]

end ArtinLSeries.Filter
