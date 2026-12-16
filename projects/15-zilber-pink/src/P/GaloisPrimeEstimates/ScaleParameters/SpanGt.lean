module
public import P.GaloisPrimeEstimates.ScaleParameters.SubmoduleZMod
public import P.GaloisPrimeEstimates.ScaleParameters.ZModAdjoinMembership
public import P.GaloisPrimeEstimates.ModulusChanges.CardStrictBound

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroFreeHalfPlane
namespace SqrtLeLeftSqrtNonnegTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.RadialMetricAction

theorem spanGt_6 (w : PairMemDomUpperData) {σ : Type} [Fintype σ] [DecidableEq σ] {N powIdentityMembership : ℕ} [NeZero powIdentityMembership]
    (Ω : σ → ℕ) (hDvd_4 : ∀ α, Ω α ∣ powIdentityMembership) (hOneBound_33 : ∀ α, 1 ≤ Ω α) {T z : ℝ} (hT : 100 ≤ T)
    (hPowBound_111 : ∀ α, T ^ 41 ≤ (Ω α : ℝ)) (Ps : Finset Nat.Primes) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T)
    (hLogLeZ_3 : Real.log powIdentityMembership ≤ z) (hzT : z ≤ T)
    (IsOpenIsConnectedCondition : σ × Fin N → MixedSampleSpace → ZMod powIdentityMembership) (hGt_23 : IsUniformLocal fun ω k => IsOpenIsConnectedCondition k ω) (S : σ → (MixedSampleSpace → ZMod powIdentityMembership) → w.A.M.F)
    (eqvInProof_55 : ∀ α, Eqv (S α)) (spanUniv_33 : ∀ α X, IsUniformLocal X → (S α X).firstMoment = 0)
    (hnorm : ∀ α X, IsUniformLocal X → radius (S α X) ≤ 2 * Real.sqrt (2 * T))
    (hshift : ∀ α X, IsUniformLocal X → ∀ (Δ : Type) [Fintype Δ] (Z : MixedSampleSpace → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ T) →
        dist (S α (mvPolynomialPolynomial_2 X (κ ∘ Z)) ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) (S α X ⊞₂ entropyFiltration w.A.toGaussianGeometry Z) ≤ (T ^ 20)⁻¹)
    (hpos : ∀ α X, IsUniformLocal X → ∀ (Δ : Type) (Z : MixedSampleSpace → Δ), Loc Z → H Z ≤ T ^ 10 →
        -(T ^ 20)⁻¹ ≤ conePairing (S α X) (entropyFiltration w.A.toGaussianGeometry Z))
    (submoduleZMod_126 : ∀ α X, IsUniformLocal X → conePairing (S α X) (entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / Ω α)) ≤ (T ^ 20)⁻¹)
    (s : σ → Nat.Primes → ℝ) (valuationSubringInProof_6 : Nat.Primes → ℝ) (hs0 : ∀ α P, 0 ≤ s α P)
    (hValuationSubringBound_2 : ∀ α P, s α P ≤ valuationSubringInProof_6 P) (hValuationSubringNonneg_2 : ∀ P, 0 ≤ valuationSubringInProof_6 P) :
    boundedDegreeMembership (suppIntegralIdentity Ps (fun P => boxSum Finset.univ fun k : σ × Fin N =>
             (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
               (fun ω => (((IsOpenIsConnectedCondition k ω).val : ZMod (P : ℕ)), (IsOpenIsConnectedCondition k ω).val / Ω k.1, (0 : Fin 1)))))
        (boxSum Finset.univ (fun k : σ × Fin N => S k.1 (IsOpenIsConnectedCondition k)) ⊞₂
          (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1)) -
      2 * boundedDegreeMembership (suppIntegralIdentity Ps (fun P => boxSum Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
            (fun ω => (((IsOpenIsConnectedCondition k ω).val : ZMod (P : ℕ)), (IsOpenIsConnectedCondition k ω).val / Ω k.1, (0 : Fin 1)))))
        ((⌈T ^ 3⌉₊ : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1)) ≤
      ∑ P ∈ Ps, Real.log P *
        (∑ kkImpl : σ × Fin N, s kkImpl.1 P * Real.log P + valuationSubringInProof_6 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * binEntropyBound (2 * (T ^ 40)⁻¹) (2 * T)))) +
          2 * radius (boxSum Finset.univ (fun k : σ × Fin N => S k.1 (IsOpenIsConnectedCondition k)) ⊞₂
            (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • entropyFiltration w.A.toGaussianGeometry
              (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1)).shiftByNegFirstMoment) ∧
    suppLog_2 (suppIntegralIdentity Ps (fun P => boxSum Finset.univ fun k : σ × Fin N =>
          (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
            (fun ω => (((IsOpenIsConnectedCondition k ω).val : ZMod (P : ℕ)), (IsOpenIsConnectedCondition k ω).val / Ω k.1, (0 : Fin 1))))) ≤
      ∑ P ∈ Ps, Real.log P * (valuationSubringInProof_6 P * Real.sqrt (Fintype.card (σ × Fin N) * z)) := by
  have hLtOfLtOfLeIdentity : (0 : ℝ) < T := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hqv : ∀ k : σ × Fin N, powIdentityMembership = Ω k.1 * (powIdentityMembership / Ω k.1) := fun k => (Nat.mul_div_cancel' (hDvd_4 k.1)).symm
  have hv0Impl : ∀ k : σ × Fin N, NeZero (powIdentityMembership / Ω k.1) := fun k =>
    ⟨Nat.pos_iff_ne_zero.mp (Nat.div_pos (Nat.le_of_dvd (NeZero.pos powIdentityMembership) (hDvd_4 k.1)) (hOneBound_33 k.1))⟩
  have hEvalEqAlgebraMap : suppIntegralIdentity Ps (fun P => boxSum Finset.univ fun k : σ × Fin N =>
      (s k.1 P).toNNReal • entropyFiltration w.A.toGaussianGeometry
        (fun ω => (((IsOpenIsConnectedCondition k ω).val : ZMod (P : ℕ)), (IsOpenIsConnectedCondition k ω).val / Ω k.1, (0 : Fin 1)))) =
      submoduleZMod_74 w (Ω := fun k : σ × Fin N => Ω k.1) (v := fun k => powIdentityMembership / Ω k.1) Ps IsOpenIsConnectedCondition
        (fun P k => (s k.1 P).toNNReal) := by
    simp only [submoduleZMod_74, normLeBoundedContinuousFunction]
    congr 1
    funext P
    congr 1
    funext k
    congr 1
    exact zModIdentity_81 _ _ (hqv k) (IsOpenIsConnectedCondition k)
  have hlt : ∀ (α : σ) (x : ZMod powIdentityMembership), x.val / Ω α < powIdentityMembership / Ω α := fun α x =>
    Nat.div_lt_div_of_lt_of_dvd (hDvd_4 α) (ZMod.val_lt x)
  have hZModIdentity_34 : ∀ (X : MixedSampleSpace → ZMod powIdentityMembership) (α : σ), entropyFiltration w.A.toGaussianGeometry (fun ω => (X ω).val / Ω α) =
      entropyFiltration w.A.toGaussianGeometry (submoduleZMod_21 (Ω α) (powIdentityMembership / Ω α) X) := by
    intro X α
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      simp only [submoduleZMod_21] at h
      have := congrArg ZMod.val h
      rwa [ZMod.val_cast_of_lt (hlt α (X ω)), ZMod.val_cast_of_lt (hlt α (X ω'))] at this
    · intro ω ω' h
      simp only [submoduleZMod_21, h]
  have hDependsOnIdentity_5 : entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1) =
      entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => submoduleZMod_21 (Ω k.1) (powIdentityMembership / Ω k.1) (IsOpenIsConnectedCondition k) ω) := by
    apply leAntisymmSetoidBoundEq
    · intro ω ω' h
      funext k
      have h' := congrFun h k
      simp only [submoduleZMod_21] at h'
      have := congrArg ZMod.val h'
      rwa [ZMod.val_cast_of_lt (hlt k.1 (IsOpenIsConnectedCondition k ω)), ZMod.val_cast_of_lt (hlt k.1 (IsOpenIsConnectedCondition k ω'))] at this
    · intro ω ω' h
      funext k
      simp only [submoduleZMod_21, congrFun h k]
  refine ⟨?_, ?_⟩
  · have hr1 : 1 ≤ ⌈T ^ 3⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hLogLeS : ∀ P ∈ Ps, Real.log (P : ℕ) ≤ T := fun P hP => by
      have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      linarith [Real.log_le_sub_one_of_pos hP0, hPs P hP]
    have hPowEqBy_154 : ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ) * T ≤ T ^ 10 := by
      push_cast
      have coefficientNormMvPolynomial : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ coefficientNormInProof
      have hrle : (⌈T ^ 3⌉₊ : ℝ) ≤ T ^ 3 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      calc 2 * (⌈T ^ 3⌉₊ : ℝ) * T ≤ 2 * (2 * T ^ 3) * T := by gcongr; linarith
        _ = 4 * T ^ 4 := by ring
        _ ≤ T * T ^ 4 := by gcongr; linarith
        _ = T ^ 5 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have hT2Impl : 2 * T ≤ T ^ 10 := by
      calc 2 * T ≤ T * T := mul_le_mul_of_nonneg_right (by linarith) hLtOfLtOfLeIdentity.le
        _ = T ^ 2 := by ring
        _ ≤ T ^ 10 := pow_le_pow_right₀ coefficientNormInProof (by norm_num)
    have key := spanUniv_29 w (σ := σ × Fin N) (q := fun _ => powIdentityMembership) (Ω := fun k => Ω k.1)
      (v := fun k => powIdentityMembership / Ω k.1) hqv (fun k => S k.1) (fun k => eqvInProof_55 k.1)
      (fun k X hX => spanUniv_33 k.1 X hX) hGt_23 Ps (fun P k => (s k.1 P).toNNReal)
      (fun P => (valuationSubringInProof_6 P).toNNReal) (fun P k => Real.toNNReal_le_toNNReal (hValuationSubringBound_2 k.1 P)) ⌈T ^ 3⌉₊ hr1
      (T := 2 * T) (τ := (T ^ 40)⁻¹) (σ₀ := (T ^ 20)⁻¹) (κ₁ := (T ^ 20)⁻¹) (κ₂ := (T ^ 20)⁻¹)
      (fun P hP k => by
        have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
        have hq0Impl : (0 : ℝ) < (powIdentityMembership : ℝ) := by exact_mod_cast NeZero.pos powIdentityMembership
        rw [Real.log_mul hP0.ne' hq0Impl.ne']
        linarith [hLogLeS P hP])
      (fun P hP k => by
        rw [div_le_iff₀ (by linarith [hPowBound_111 k.1, pow_pos hLtOfLtOfLeIdentity 41]), ← div_eq_inv_mul,
          le_div_iff₀ (pow_pos hLtOfLtOfLeIdentity 40)]
        calc (P : ℝ) * T ^ 40 ≤ T * T ^ 40 := by gcongr; exact hPs P hP
          _ = T ^ 41 := by ring
          _ ≤ _ := hPowBound_111 k.1)
      (by
        rw [inv_le_comm₀ (pow_pos hLtOfLtOfLeIdentity 40) (by norm_num)]
        calc (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
          _ ≤ T := by linarith
          _ ≤ T ^ 40 := le_self_pow₀ coefficientNormInProof (by norm_num))
      (fun k => hnorm k.1 (IsOpenIsConnectedCondition k) (evalAddMonoidHomZMod hGt_23 k))
      (fun P hP k Δ _ Z κ overIndep_2 hLoc hH hκ => hshift k.1 (IsOpenIsConnectedCondition k) (evalAddMonoidHomZMod hGt_23 k) Δ Z κ overIndep_2 hLoc
        (le_trans hH (le_trans (mul_le_mul_of_nonneg_left (hLogLeS P hP) (Nat.cast_nonneg _)) hPowEqBy_154))
        (fun d => by
          obtain ⟨h0, h1⟩ := hκ d
          have : (κ d : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast h1
          rw [abs_of_nonneg (by exact_mod_cast h0)]
          linarith [hPs P hP]))
      (fun k Δ Z hLoc hH => hpos k.1 (IsOpenIsConnectedCondition k) (evalAddMonoidHomZMod hGt_23 k) Δ Z hLoc (le_trans hH hT2Impl))
      (fun k => by
        rw [← hZModIdentity_34]
        exact submoduleZMod_126 k.1 (IsOpenIsConnectedCondition k) (evalAddMonoidHomZMod hGt_23 k))
    have e1 : boxSum Finset.univ (fun k : σ × Fin N => S k.1 (IsOpenIsConnectedCondition k)) ⊞₂
        (2 * (⌈T ^ 3⌉₊ : ℝ≥0)) • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1) =
        boxSum Finset.univ (fun k : σ × Fin N => S k.1 (IsOpenIsConnectedCondition k)) ⊞₂
        ((2 * ⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry
          (fun ω (k : σ × Fin N) => submoduleZMod_21 (Ω k.1) (powIdentityMembership / Ω k.1) (IsOpenIsConnectedCondition k) ω) := by
      rw [hDependsOnIdentity_5]
      push_cast
      rfl
    have e2 : (⌈T ^ 3⌉₊ : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry (fun ω (k : σ × Fin N) => (IsOpenIsConnectedCondition k ω).val / Ω k.1) =
        ((⌈T ^ 3⌉₊ : ℕ) : ℝ≥0) • entropyFiltration w.A.toGaussianGeometry
          (fun ω (k : σ × Fin N) => submoduleZMod_21 (Ω k.1) (powIdentityMembership / Ω k.1) (IsOpenIsConnectedCondition k) ω) := by
      rw [hDependsOnIdentity_5]
    rw [hEvalEqAlgebraMap, e2, e1]
    refine key.trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Real.coe_toNNReal _ (hValuationSubringNonneg_2 P)]
    simp only [Real.coe_toNNReal _ (hs0 _ _)]
    ring
  · rw [hEvalEqAlgebraMap]
    exact suppLog_3 w (σ := σ × Fin N) (q := fun _ => powIdentityMembership) (Ω := fun k => Ω k.1)
      (v := fun k => powIdentityMembership / Ω k.1) hqv hGt_23 Ps (fun P k => (s k.1 P).toNNReal) valuationSubringInProof_6
      (fun P k => by rw [Real.coe_toNNReal _ (hs0 _ _)]; exact hValuationSubringBound_2 k.1 P) (fun k => hLogLeZ_3)

end SqrtLeLeftSqrtNonnegTheory
end ZeroFreeHalfPlane
