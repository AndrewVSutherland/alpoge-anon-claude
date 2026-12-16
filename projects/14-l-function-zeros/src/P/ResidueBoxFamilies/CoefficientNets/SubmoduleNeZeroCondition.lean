module
public import P.ResidueBoxFamilies.CoefficientNets.MatrixZModZMod
public import P.ResidueBoxFamilies.CoefficientNets.FamGe
public import P.ResidueBoxFamilies.CoefficientNets.InjectiveLeMul
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem powBoundInProof_228 {Θ T : ℝ} {K j r : ℕ} (hΘ : 1 ≤ Θ) (hT : Θ ^ K ≤ T) (hr : r ≠ 0) (hj : j * r ≤ K) :
    Θ ^ j ≤ T ^ (1 / r : ℝ) := by
  have h0 : (0 : ℝ) ≤ Θ := by linarith
  calc Θ ^ j = ((Θ ^ j) ^ r) ^ ((r : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by positivity) hr).symm
    _ ≤ (Θ ^ K) ^ ((r : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) (by rw [← pow_mul]; exact pow_le_pow_right₀ hΘ hj) (by positivity)
    _ ≤ T ^ ((r : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) hT (by positivity)
    _ = T ^ (1 / r : ℝ) := by rw [one_div]

theorem logLePow_60 {Θ T : ℝ} {K : ℕ} (hΘ : 100 ≤ Θ) (hT : Θ ^ K ≤ T) (hK : 20000 ≤ K) :
    T ^ (1 / 2000 : ℝ) + 21 * Real.log T ≤ T ^ (1 / 1000 : ℝ) := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have hx1Impl : Θ ^ 10 ≤ T ^ (1 / 2000 : ℝ) := by
    have h := powBoundInProof_228 (j := 10) (r := 2000) hOneStrictBound_2 hT (by norm_num) (by omega)
    norm_num at h ⊢
    exact h
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  set x := T ^ (1 / 2000 : ℝ) with hx
  have hxpos : 0 < x := by positivity
  have hsq : T ^ (1 / 1000 : ℝ) = x ^ 2 := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le]; norm_num
  have differentiableOnEqExp : Real.log x = 1 / 2000 * Real.log T := Real.log_rpow hT0Impl _
  have hLogLeLx : Real.log x ≤ x := (Real.log_le_sub_one_of_pos hxpos).trans (by linarith)
  have hbig : (42001 : ℝ) ≤ x :=
    le_trans (le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hΘ 10)) hx1Impl
  rw [hsq]
  nlinarith

theorem unfoldRpowLeOneLe {τ h : ℝ} (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hh : τ * h ≤ 1) : toFunToLex τ h ≤ 2 := by
  unfold toFunToLex
  have ltTransPolynomialIdentityLt : τ ^ ((3 : ℝ) / 4) ≤ 1 := Real.rpow_le_one isSymmInProof_32 hτ₁ (by norm_num)
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← h4]
  exact Real.sqrt_le_sqrt (by linarith)

theorem powLeOne_5 {sc : UltrafilterTendstoAtTopRepData} {k : ℕ} (hk : k ≤ 6) : ResidueFamilyEstimates.oneInProof sc k * sc.T ^ (1 / 2000 : ℝ) ≤ 1 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  unfold ResidueFamilyEstimates.oneInProof
  rw [← Real.rpow_add hT0Impl]
  apply Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof
  have : (1 / 3 : ℝ) ^ 6 ≤ (1 / 3 : ℝ) ^ k := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  norm_num at this ⊢
  linarith

theorem valuePos_127 (sc : UltrafilterTendstoAtTopRepData) (k : ℕ) : 0 < ResidueFamilyEstimates.oneInProof sc k ∧ ResidueFamilyEstimates.oneInProof sc k ≤ 1 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  refine ⟨Real.rpow_pos_of_pos hT0Impl _, Real.rpow_le_one_of_one_le_of_nonpos coefficientNormInProof ?_⟩
  have : (0 : ℝ) ≤ (1 / 3 : ℝ) ^ k := by positivity
  linarith

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem existsIco_3 {g : TendstoFinsetSumCondition} {i₀ kl hMap k row j : ℕ} {μ : ℝ} (h : icoRow_2 g i₀ kl hMap k row j μ ≠ 0) :
    ∃ i ∈ Finset.Ico (i₀ - kl) (i₀ + hMap), μ ∈ g.tendstoGtElimDistinct i := by
  by_contra hNeInProof
  push_neg at hNeInProof
  apply h
  unfold icoRow_2
  refine Finset.sum_eq_zero fun i hi => ?_
  split_ifs
  · simp [Set.indicator, hNeInProof i hi]
  · rfl

theorem existsRow {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {i₀ kl hMap m q : ℕ} [NeZero q] (hK : i₀ + hMap ≤ g.K)
    (hs : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q) (d row : ℕ) :
    ∃ ζ : NeZeroFamZModCellData w sc q (icoRow g i₀ kl hMap m d row), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
  obtain ⟨hst, hon, hle⟩ := measurableConditionLeIcoRow (kl := kl) hK (n := m) le_rfl d row
  obtain ⟨-, -, h01Impl⟩ := measurableConditionEqIcoRow (kl := kl) (row := row) hK (n := m) (k := m) le_rfl
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ hNeInProof => ?_)).2
  · exact (hle j μ).trans (by rcases h01Impl j μ with h | h <;> simp [h])
  · exact existsIco_3 fun h0 => hNeInProof (le_antisymm ((hle j μ).trans h0.le) (by positivity))

theorem existsRowExistsIco {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {i₀ kl hMap m k q κ : ℕ} [NeZero q] (hK : i₀ + hMap ≤ g.K)
    (injRingHom : k ≤ m) (hs : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q) (β : matrixInProof_2 κ k) :
    ∃ ζ : NeZeroFamZModCellData w sc q (icoIndicator_2 g i₀ kl hMap β), ResidueFamilyEstimates.NeZeroSubmoduleZModData ζ := by
  obtain ⟨hst, hon, h01Impl⟩ := measurableConditionEqIcoRow (kl := kl) (row := β.2) hK (n := m) (k := k) injRingHom
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ hNeInProof => existsIco_3 hNeInProof)).2
  rcases h01Impl j μ with h | h <;> simp [icoRowIdentity, h]

theorem rowExistsIco {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {i₀ kl hMap m k q κ : ℕ} [NeZero q] (hK : i₀ + hMap ≤ g.K)
    (injRingHom : k ≤ m) (hs : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q) (β : matrixInProof_2 κ k) (Q₀ : ℕ) [NeZero Q₀]
    (h₁ : sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q₀) (h₂ : Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Nonempty (w.AtTopMeasureCondition sc Q₀ (icoIndicator_2 g i₀ kl hMap β)) := by
  obtain ⟨hst, hon, h01Impl⟩ := measurableConditionEqIcoRow (kl := kl) (row := β.2) hK (n := m) (k := k) injRingHom
  refine (hs _ hst hon (fun j μ => ?_) (fun j μ hNeInProof => existsIco_3 hNeInProof)).1 Q₀ h₁ h₂
  rcases h01Impl j μ with h | h <;> simp [icoRowIdentity, h]

theorem nStrictBound_4 (n : ℕ) [NeZero n] : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)

theorem famSmul_3 {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {κ m N Q q' i₀ kl hMap : ℕ} [NeZero N] [NeZero Q]
    [NeZero q'] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {ξ : FamImpl w (CoeffEvalCondition 𝓔 N)} {δ₀ δ₁ S Λ e τ : ℝ}
    (hmn : m ≤ sc.n) (hK : i₀ + hMap ≤ g.K) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    (hAddLeFoldl : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hcard : ((κ * (m + 1) : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hSMemQ : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m Q) (hsq : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m q')
    (hq : (q' : ℝ) * sc.T ^ 10 ≤ Q) (hQ : Real.log Q ≤ sc.T ^ (1 / 2000 : ℝ))
    (hM : FamilyOperations.distLeAdd ξ S Λ e) (isSymmInProof_32 : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hτ : ((κ * (m + 1) * q' : ℕ) : ℝ) ≤ τ * Q)
    (h0 : ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := Q)) ξ (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) δ₀)
    (hk : ∀ k, k < m → ∀ ζ : ∀ β : matrixInProof_2 κ k, NeZeroFamZModCellData w sc q' (icoIndicator_2 g i₀ kl hMap β), (∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ β)) →
      Le (matrixZMod_8 (k := k) 𝓔 N (N₁ := q')) ξ
        (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)))
        δ₁) :
    ∀ d, d ≤ m → ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc Q (icoRow g i₀ kl hMap m d α.2), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
      Le (zMod_15 (𝓔 := 𝓔) (N₁ := Q)) ξ (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl))
        (δ₀ + d * (δ₁ + e + Λ * toFunToLex τ S + 2 * (5 * m * (ResidueFamilyEstimates.oneInProof sc 6 * √((κ * (m + 1) : ℕ) : ℝ))))) := by
  intro d
  induction d with
  | zero =>
    intro _ ζ hζ
    exact FamilyOperations.actInProof (h0 ζ hζ) (by simp)
  | succ d ih =>
    intro hd ζ hζ
    set k := m - (d + 1) with hLogHeight_12
    have factorialInProof_2 : k + (d + 1) = m := by omega
    have injRingHom : k < m := by omega
    choose ζ₁ hζ₁ using fun α : matrixInProof_2 κ m => existsRow (kl := kl) hK hSMemQ d α.2
    choose ζ₂ hζ₂ using fun β : matrixInProof_2 κ k => existsRowExistsIco (kl := kl) hK injRingHom.le hsq β
    have hFixingSubgroupEqMemFixingSubgroup : ((κ * (k + 1) * q' : ℕ) : ℝ) ≤ τ * Q := by
      refine le_trans ?_ hτ
      exact_mod_cast Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h1 := matrixZModZMod (ih (by omega) ζ₁ hζ₁) (hk k injRingHom ζ₂ hζ₂) hM isSymmInProof_32 hτ₁ hFixingSubgroupEqMemFixingSubgroup
    have h2 := FamilyOperations.actInProof_2 h1
      (famGe factorialInProof_2 hmn hK hT hAddLeFoldl hcard hSMemQ hsq hq hQ ζ₁ ζ₂ ζ hζ₁ hζ₂ hζ)
    refine FamilyOperations.actInProof h2 (le_of_eq ?_)
    push_cast
    ring

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

def LogCondition_41 (C c : ℕ) : Prop :=
  ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), ParWidthFactorialBoundTestData c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → ResidueFamilyEstimates.TendstoNhdsCondition sc →
    ∀ (ε Θ : ℝ) (r κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → r ≤ sc.n → (r : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
      ε⁻¹ ≤ Θ → Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl hMap : ℕ), kl ≤ i₀ → i₀ + hMap ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → hMap = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (N : ℕ) [NeZero N], ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N → Real.log N ≤ Θ →
    ∀ m : ℕ, 1 ≤ m → m ≤ r →
    ∃ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), 𝓔.Nonempty ∧ Function.Injective (matrixInProof_47 𝓔 N) ∧
      (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) ∧
      ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
        FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (FamilyOperations.distDistBound (5 * m : ℝ≥0) id (mulNotMemNonunits 𝓔 N ϖ R))
            (ResidueFamilyEstimates.oneInProof sc 6) ∧
          ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
          (∀ (α : matrixInProof_2 κ m) (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q →
            Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → Nonempty (w.AtTopMeasureCondition sc Q (icoIndicator_2 g i₀ kl hMap α))) →
          ∀ ζ : ∀ α : matrixInProof_2 κ m, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap α), (∀ α, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ α)) →
            Le (zMod_15 (𝓔 := 𝓔) (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
              (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α => (ζ α).toFamImpl)) (C * r ^ 2 * √(ε * κ))

def SubmoduleNeZeroCondition (C₁ c₁ : ℕ) : Prop :=
  ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} {ε Θ : ℝ} {κ m k N submoduleInProof_18 q' : ℕ} [NeZero N] [NeZero submoduleInProof_18] [NeZero q']
      {𝓔 : Finset (matrixInProof_2 κ m → ℤ)} {matrixInProof_962 : Finset (matrixInProof_2 κ k → ℤ)} {ϖ : ℝ≥0} {R i₀ kl hMap : ℕ} {δ : ℝ},
    ParWidthFactorialBoundTestData c sc g → ResidueFamilyEstimates.TendstoNhdsCondition sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (matrixInProof_47 𝓔 N) →
    (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ k → k < m → Function.Injective (matrixInProof_47 matrixInProof_962 submoduleInProof_18) → matrixInProof_962.Nonempty →
    (∀ x α, |(matrixInProof_47 matrixInProof_962 submoduleInProof_18 x α : ℝ)| ≤ submoduleInProof_18 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C) →
    (submoduleInProof_18 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N → (q' : ℝ) * sc.T ^ c ≤ submoduleInProof_18 →
    FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7) →
    FamilyOperations.CondSuccCondition (MvPolynomialIsHomogeneousCondition (w := w) matrixInProof_962 submoduleInProof_18 ϖ R) (FamilyOperations.distDistBound (5 * k : ℝ≥0) id (mulNotMemNonunits matrixInProof_962 submoduleInProof_18 ϖ R)) (ResidueFamilyEstimates.oneInProof sc 6) → 0 ≤ δ →
    ∀ ζ : ∀ β : matrixInProof_2 κ k, NeZeroFamZModCellData w sc q' (icoIndicator_2 g i₀ kl hMap β), (∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ β)) →
    Le (zMod_15 (𝓔 := matrixInProof_962) (N₁ := q')) (mulNotMemNonunits (w := w) matrixInProof_962 submoduleInProof_18 ϖ R)
      (FamImpl.smul (5 * k : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)) δ →
    Le (matrixZMod_8 (k := k) 𝓔 N (N₁ := q')) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)))
      (C₁ * (δ + (m + 1) * ResidueFamilyEstimates.oneInProof sc 7))

theorem neZeroSubmoduleExt {submoduleExt cF InrInlCondition matrixInProof_11 C K₀ c : ℕ} (hFs : LogCondition_41 submoduleExt cF) (hrank : SubmoduleNeZeroCondition InrInlCondition matrixInProof_11)
    (hCF : submoduleExt ≤ C) (subfieldInvFun : InrInlCondition ≤ C) (hcF : cF ≤ K₀) (hcR : matrixInProof_11 ≤ K₀) (h10Impl : 10 ≤ K₀) (hKc : 2 * K₀ + 4 ≤ c)
    (hcomapImpl : (1 : ℝ) ≤ C) {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hR : ParWidthFactorialBoundTestData K₀ sc g)
    (errInProof_15 : (g.β * sc.T) ^ cF ≤ sc.G) (hPowBound_149 : sc.G ^ cF ≤ sc.ω.Λ) (hT : ResidueFamilyEstimates.TendstoNhdsCondition sc)
    {ε Θ : ℝ} {κ m k : ℕ} (hε : 0 < ε) (hSubMemPow : ε ≤ 1 / 10) (hη : g.η ≤ 1 / 10) (hκ : κ = ⌈ε⁻¹ ^ 2⌉₊)
    (hOneStrictBound_3 : (1 : ℝ) ≤ κ) (hmn : m ≤ sc.n) (hMBound_6 : (m : ℝ) ≤ Θ) (hLe_51 : (κ : ℝ) ≤ Θ) (hLe_78 : ε⁻¹ ≤ Θ)
    (hY : Real.log sc.Y ≤ Θ) (hΘ : 100 ≤ Θ) (realInProof_72 : (C : ℝ) ≤ Θ) (hPowBound_100 : Θ ^ K₀ ≤ sc.T)
    (rowInProof_10 : Θ ^ (1000 * C) ≤ sc.T) {ϖ : ℝ≥0} {i₀ kl hMap : ℕ} (existsDenCast : kl ≤ i₀) (hLogIdentity_7 : i₀ + hMap ≤ g.K)
    (hϖ : (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (hLogIdentity_39 : hMap = ⌈Real.log 2 / g.η⌉₊)
    (hKlEqLog : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) {N : ℕ} [NeZero N] {𝓔 : Finset (matrixInProof_2 κ m → ℤ)}
    (hinj : Function.Injective (matrixInProof_47 𝓔 N)) (heightLeFinrank : ∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C)
    (hLogBound_38 : Real.log N ≤ Θ) (hadmImpl : sc.T ^ K₀ ≤ N) {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ C ≤ R) (hR2Impl : (R : ℝ) ≤ ϖ * sc.T)
    (hM : FamilyOperations.distLeAdd (mulNotMemNonunits (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (ResidueFamilyEstimates.oneInProof sc 7))
    {N₁ : ℕ} [NeZero N₁] (hN₁ : (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c ≤ N)
    (submoduleExt_15 : ((submoduleExt : ℝ) / ε) ^ k * sc.T ^ cF ≤ N₁) (hs : NumberFieldFinrankCondition_9 w sc g i₀ kl hMap m N₁)
    (hk1Impl : 1 ≤ k) (injRingHom : k < m)
    (ζ : ∀ β : matrixInProof_2 κ k, NeZeroFamZModCellData w sc N₁ (icoIndicator_2 g i₀ kl hMap β)) (hζ : ∀ β, ResidueFamilyEstimates.NeZeroSubmoduleZModData (ζ β)) :
    Le (matrixZMod_8 (k := k) 𝓔 N (N₁ := N₁)) (mulNotMemNonunits (w := w) 𝓔 N ϖ R)
      (FamilyOperations.add (FamImpl.filterLocal ((m - k : ℕ) : ℝ≥0)) (FamImpl.smul ((4 * m + k : ℕ) : ℝ≥0) (FamImpl.productSubmodules fun β => (ζ β).toFamImpl)))
      (InrInlCondition * ((submoduleExt : ℝ) * (k : ℝ) ^ 2 * √(ε * κ) + (m + 1) * ResidueFamilyEstimates.oneInProof sc 7)) := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.tEqLeSelfPowLe
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  obtain ⟨t, ht⟩ : ∃ t : ℕ, t = ⌈sc.T⌉₊ := ⟨_, rfl⟩
  have ht1Impl : sc.T ≤ t := ht ▸ Nat.le_ceil _
  have ht0Impl : t ≠ 0 := by rw [ht]; exact (Nat.ceil_pos.mpr hT0Impl).ne'
  have ht2Impl : (t : ℝ) ≤ sc.T ^ 2 := by
    have h := Nat.ceil_lt_add_one hT0Impl.le
    rw [← ht] at h
    nlinarith only [h, sc.tEqLeSelfPowLe]
  have htp : ∀ a : ℕ, sc.T ^ a ≤ (t : ℝ) ^ a ∧ (t : ℝ) ^ a ≤ sc.T ^ (2 * a) := fun a =>
    ⟨pow_le_pow_left₀ hT0Impl.le ht1Impl a, by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) ht2Impl a⟩
  obtain ⟨submoduleInProof_18, integerInProof_15⟩ : ∃ submoduleInProof_18 : ℕ, submoduleInProof_18 = N₁ * t ^ K₀ := ⟨_, rfl⟩
  haveI : NeZero submoduleInProof_18 := ⟨by rw [integerInProof_15]; exact Nat.mul_ne_zero (NeZero.ne N₁) (pow_ne_zero _ ht0Impl)⟩
  have hSubmoduleEqBy_61 : (N₁ : ℝ) * sc.T ^ K₀ ≤ submoduleInProof_18 := by
    rw [integerInProof_15]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).1 (by positivity)
  have hSubmoduleEqBy_51 : (submoduleInProof_18 : ℝ) ≤ N₁ * sc.T ^ (2 * K₀) := by
    rw [integerInProof_15]; push_cast
    exact mul_le_mul_of_nonneg_left (htp _).2 (by positivity)
  have hHpost : (k : ℝ) ≤ m := by exact_mod_cast injRingHom.le
  have hLiouville_2 : (1 : ℝ) ≤ k := by exact_mod_cast hk1Impl
  have hHkIdentity_3 : (1 : ℝ) ≤ (κ : ℝ) * k := one_le_mul_of_one_le_of_one_le hOneStrictBound_3 hLiouville_2
  have hSubmoduleEqBy_18 : (submoduleInProof_18 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 ≤ N := by
    calc (submoduleInProof_18 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4
        ≤ (N₁ * sc.T ^ (2 * K₀)) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ 4 := by
          gcongr <;> first | exact hcomapImpl | exact injRingHom.le | omega
      _ = (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ (2 * K₀ + 4) := by ring
      _ ≤ (N₁ : ℝ) * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C * sc.T ^ c := by
          gcongr <;> first | exact coefficientNormInProof | omega
      _ ≤ N := hN₁
  have hSubmoduleEqBy_71 : (submoduleInProof_18 : ℝ) ≤ N := by
    refine le_trans ?_ hSubmoduleEqBy_18
    have h1 : (1 : ℝ) ≤ (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hcomapImpl) (one_le_pow₀ hHkIdentity_3))
        (one_le_pow₀ coefficientNormInProof)
    calc (submoduleInProof_18 : ℝ) ≤ (submoduleInProof_18 : ℝ) * ((C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4) :=
          le_mul_of_one_le_right (by positivity) h1
      _ = (submoduleInProof_18 : ℝ) * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C * sc.T ^ 4 := by ring
  have hLogBound_76 : Real.log submoduleInProof_18 ≤ Θ := (Real.log_le_log (nStrictBound_4 submoduleInProof_18) hSubmoduleEqBy_71).trans hLogBound_38
  have hSubmoduleExtIdentity_3 : ((submoduleExt : ℝ) / ε) ^ k * sc.T ^ cF ≤ submoduleInProof_18 :=
    submoduleExt_15.trans (le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ coefficientNormInProof)) hSubmoduleEqBy_61)
  have hSubmoduleExtEqLeTrans : (submoduleExt : ℝ) ≤ Θ := le_trans (by exact_mod_cast hCF) realInProof_72
  have hPowEqPowLePowRight_98 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ hOneStrictBound_2 hcF).trans hPowBound_100
  obtain ⟨matrixInProof_962, hMonoInProof_5, injectiveMatrix_36, hLeTransIdentity_20, hMonoInProof_8⟩ := hFs w sc g (ZeroFreeHalfPlane.ParWidthFactorialBoundTestData.mono hcF hR) errInProof_15 hPowBound_149 hT ε Θ k κ hε hSubMemPow hη hκ
    (injRingHom.le.trans hmn) (hHpost.trans hMBound_6) hLe_51 hLe_78 hY hΘ hSubmoduleExtEqLeTrans hPowEqPowLePowRight_98 ϖ i₀ kl hMap existsDenCast hLogIdentity_7 hϖ hLogIdentity_39 hKlEqLog submoduleInProof_18 hSubmoduleExtIdentity_3 hLogBound_76 k hk1Impl
    le_rfl
  have hSubmoduleExtIdentity : (ϖ : ℝ) * Θ ^ submoduleExt ≤ R :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneStrictBound_2 hCF) ϖ.2) hR1
  obtain ⟨hRow_3, hRow_4⟩ := hMonoInProof_8 R hSubmoduleExtIdentity hR2Impl
  have hSubmoduleIdentity_124 : (N₁ : ℝ) * sc.T ^ 10 ≤ submoduleInProof_18 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ coefficientNormInProof h10Impl) (by positivity)) hSubmoduleEqBy_61
  have hcomapInProof_2 := hRow_4 N₁ hSubmoduleIdentity_124 submoduleExt_15 (fun β Q₀ _ h₁ h₂ => rowExistsIco hLogIdentity_7 injRingHom.le hs β Q₀ h₁ h₂) ζ hζ
  have hSubmoduleEqBy_58 : ∀ x α, |(matrixInProof_47 matrixInProof_962 submoduleInProof_18 x α : ℝ)| ≤ submoduleInProof_18 * (C : ℝ) ^ k * ((κ : ℝ) * k) ^ C := by
    intro x α
    refine (hLeTransIdentity_20 x α).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hCF) k)
      (by positivity)) (pow_le_pow_right₀ hHkIdentity_3 hCF) (by positivity) (by positivity)
  exact hrank C K₀ subfieldInvFun hcR (w := w) (𝓔 := 𝓔) (matrixInProof_962 := matrixInProof_962) hR hT hε hκ hMBound_6 hLe_51 hΘ realInProof_72 hPowBound_100 hϖ hR1 hR2Impl hinj heightLeFinrank hLogBound_38
    hadmImpl rowInProof_10 hk1Impl injRingHom injectiveMatrix_36 hMonoInProof_5 hSubmoduleEqBy_58 hSubmoduleEqBy_18 hSubmoduleEqBy_61 hM hRow_3 (by positivity) ζ hζ hcomapInProof_2

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

namespace ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2

theorem submoduleExtLePow {submoduleExt InrInlCondition DifferentiableCondition_2 C m : ℕ} {s e7Impl e6 e2 sq mvPolynomialIff : ℝ}
    (hC : 2 * (submoduleExt : ℝ) + 2 * ((InrInlCondition : ℝ) + DifferentiableCondition_2) * ((submoduleExt : ℝ) + 2) + 632 ≤ C) (hm : (1 : ℝ) ≤ m) (hs : 1 ≤ s)
    (hValueNonneg_56 : 0 ≤ e7Impl) (hOneBound_70 : e7Impl ≤ 1) (h6Impl : 0 ≤ e6 * sq) (hMulLeOne_2 : e6 * sq ≤ 1) (h2 : 0 ≤ e2 * sq) (h2' : e2 * sq ≤ 1)
    (hkp : 0 ≤ mvPolynomialIff) (hLe_145 : mvPolynomialIff ≤ 2) :
    2 * ((submoduleExt : ℝ) * (m : ℝ) ^ 2 * s + (m : ℝ) * (((InrInlCondition : ℝ) + DifferentiableCondition_2) * ((submoduleExt : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * e7Impl) + e7Impl +
      100 * m * mvPolynomialIff + 2 * (5 * m * (e6 * sq)))) + 2 * (5 * m * (e2 * sq)) + e7Impl + 100 * m * mvPolynomialIff ≤
      C * m ^ 3 * s + e7Impl := by
  have hm0 : (0 : ℝ) ≤ m := by linarith
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hm2Impl : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hMBound : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
  have hXs : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 * s := le_mul_of_one_le_right (by positivity) hs
  have hX1 : (m : ℝ) ≤ (m : ℝ) ^ 3 * s := by linarith
  have hX2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 * s := by linarith
  have varsX : (m : ℝ) ^ 2 * s ≤ (m : ℝ) ^ 3 * s := mul_le_mul_of_nonneg_right hMBound hs0
  have hSubmoduleExtEqCastNonneg : (0 : ℝ) ≤ submoduleExt := Nat.cast_nonneg _
  have hGt_15 : (0 : ℝ) ≤ (InrInlCondition : ℝ) + DifferentiableCondition_2 := by positivity
  have a1 : (submoduleExt : ℝ) * ((m : ℝ) ^ 2 * s) ≤ submoduleExt * ((m : ℝ) ^ 3 * s) := mul_le_mul_of_nonneg_left varsX hSubmoduleExtEqCastNonneg
  have hPowIdentity_424 : (m : ℝ) * ((m + 1) * e7Impl) ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have a2 : (m : ℝ) * ((submoduleExt : ℝ) * (m : ℝ) ^ 2 * s + (m + 1) * e7Impl) ≤ ((submoduleExt : ℝ) + 2) * ((m : ℝ) ^ 3 * s) := by
    nlinarith
  have a2' := mul_le_mul_of_nonneg_left a2 hGt_15
  have a3 : (m : ℝ) * e7Impl ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a4Impl : (m : ℝ) ^ 2 * mvPolynomialIff ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have ackBound_2 : (m : ℝ) ^ 2 * (e6 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have ackBound_3 : (m : ℝ) * (e2 * sq) ≤ (m : ℝ) ^ 3 * s := by nlinarith
  have a7 : (m : ℝ) * mvPolynomialIff ≤ 2 * ((m : ℝ) ^ 3 * s) := by nlinarith
  have hClosedBallMembership : (0 : ℝ) ≤ (m : ℝ) ^ 3 * s := by positivity
  have ofRealIdentity_2 := mul_le_mul_of_nonneg_right hC hClosedBallMembership
  nlinarith

end ArtinLSeries.CoefficientNets.NeZeroMeasureTheoryTheory_2
