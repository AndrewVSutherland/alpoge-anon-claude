module

public import P.RationalPointApproximation.StepIntegrals.LastCases
public import P.ResidueConePoints.ProjectiveLinePoints.ZModGtElim
public import P.GaloisPrimeEstimates.ParameterInequalities.ErrLePow
public import P.GaloisPrimeEstimates.ParameterInequalities.ParWidthFactorialBoundTestDataMono
public import P.ResidueConePoints.ProjectiveLinePoints.AlgebraicNumbersLePow
public import P.Framework.GaussianModelRealization.PartitionPaths.IsUniformLocalComp

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

private theorem powBoundInProof_734 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (realInProof_126 : (k : ℝ) < T ^ 60 + 1) : (k : ℝ) ≤ T ^ 61 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hPowEqOneLePow : T ^ 61 = T ^ 60 * T := by ring
  have relIndexInProof_2 : 1 ≤ T ^ 60 := one_le_pow₀ coefficientNormInProof
  nlinarith

private theorem qBound_9 {T q ρ : ℝ} (hT : 0 < T) (hq : 0 ≤ q) (hρ : ρ ≤ q * (1 - 1 / T)) : ρ ≤ q := by
  have h0 : 0 ≤ 1 / T := by positivity
  nlinarith

private theorem mulLeT_2 {n L Y T : ℝ} (hn : 0 ≤ n) (hL : L ≤ Y) (hY : n * Y ≤ T) : n * L ≤ T :=
  le_trans (mul_le_mul_of_nonneg_left hL hn) hY

private theorem oneLtMul {β T : ℝ} (hβ : 1 ≤ β) (hT : 100 ≤ T) : 1 < β * T := by
  nlinarith

private theorem powBoundInProof_743 {T : ℝ} (hT : 100 ≤ T) : T ^ 61 + 2 + T ≤ T ^ 62 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have a1 : T ≤ T ^ 61 := le_self_pow₀ coefficientNormInProof (by norm_num)
  have a2 : T ^ 62 = T ^ 61 * T := by ring
  have a3 : 1 ≤ T ^ 61 := one_le_pow₀ coefficientNormInProof
  nlinarith

private theorem mulLePow_67 {T β hi : ℝ} {k : ℕ} (hT : 100 ≤ T) (hβ : 0 < β) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ (k : ℝ)) : 2 * hi / k ≤ β / T ^ 2 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hMulNonneg : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ hMulNonneg (by positivity)]
  have h4 : 2 * T ^ 4 ≤ T ^ 60 := by
    have a1 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have a2 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))
    nlinarith [pow_pos hT0Impl 4]
  have h5 : 2 * hi * T ^ 2 ≤ 2 * (β * T ^ 2) * T ^ 2 := by
    have := pow_pos hT0Impl 2
    nlinarith
  have h6Impl : 2 * (β * T ^ 2) * T ^ 2 = β * (2 * T ^ 4) := by ring
  have h7 : β * (2 * T ^ 4) ≤ β * k := mul_le_mul_of_nonneg_left (h4.trans hk) hβ.le
  linarith

private theorem matrixLePow_30 {T β matrixInProof_19 : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) (hMatrixNonneg_3 : 0 ≤ matrixInProof_19) (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ β * T ^ 2) :
    ((⌈2 * matrixInProof_19 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have hT0Impl : (0 : ℝ) < T := by linarith
  push_cast
  have h1 : (⌈2 * matrixInProof_19 * T ^ 4⌉₊ : ℝ) < 2 * matrixInProof_19 * T ^ 4 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h2 : 2 * matrixInProof_19 * T ^ 4 ≤ 2 * (β * T ^ 2) * T ^ 4 := by
    have := pow_pos hT0Impl 4
    nlinarith
  have h3 : (5 : ℝ) ≤ β * T ^ 6 := by
    have : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ coefficientNormInProof (by norm_num))
    nlinarith
  have h4 : 2 * (β * T ^ 2) * T ^ 4 = 2 * (β * T ^ 6) := by ring
  linarith

private theorem powBoundInProof_826 {T β : ℝ} (hT : 100 ≤ T) (hβ : 1 ≤ β) : 100 ≤ β * T ^ 2 := by
  have h : (100 : ℝ) ≤ T ^ 2 := by nlinarith
  nlinarith

private theorem kBound_10 {T : ℝ} {k : ℕ} (hT : 100 ≤ T) (hk : T ^ 60 ≤ (k : ℝ)) : 3 ≤ k := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := by linarith
  have h3 : (3 : ℝ) ≤ k := le_trans (le_trans (by linarith) (le_self_pow₀ coefficientNormInProof (by norm_num))) hk
  exact_mod_cast h3

theorem hintInProof_2 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) {algebraMapInProof : ℕ} (hAlgebraMapLeT : 1 ≤ algebraMapInProof)
    (hAddLeFoldl : ParWidthFactorialBoundTestData (2000 * (algebraMapInProof + 100)) sc g) (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T)
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) (ha : ∀ α, MeasurableCondition sc.n (a α)) (hdiscInProof_2 : ∀ α, g.LamCondition (a α))
    (ha1Impl : ∀ α m μ, a α m μ ≤ 1) {matrixInProof_19 lo hi : ℝ} (hMatrixBound_12 : g.β ≤ matrixInProof_19) (isCoprimeAlgebraMap_2 : matrixInProof_19 ≤ g.β * sc.T ^ 2)
    (hLoBound_3 : g.β ≤ lo) (hLoLeHi_2 : lo ≤ hi) (hhi : hi ≤ g.β * sc.T ^ 2) (infinitePlaceInProof_41 : hi / lo ≤ q₀ * (1 - 1 / sc.T))
    (hint : ∀ m μ, a (some (.inr j)) m μ ≤ a none m μ ∧ a none (m + 1) μ ≤ a (some (.inr j)) m μ)
    (hMatrixBound : ∀ m μ, (a none m μ : ℝ) - a (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      g.β / sc.T ^ 2 ≤ matrixInProof_19 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ∧
      matrixInProof_19 * ((a none m μ : ℝ) - a (some (.inr j)) m μ) ≤ μ)
    {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14]
    (X : MixedSampleSpace → ZMod N) (T₀ : MixedSampleSpace → carrierInProof_13) (T₁ : MixedSampleSpace → carrierInProof_14)
    (cardInProof_129 : (Fintype.card carrierInProof_13 : ℝ) ≤ Real.exp sc.T) (cardInProof_131 : (Fintype.card carrierInProof_14 : ℝ) ≤ Real.exp sc.T)
    (hNormLeT : IsUniformLocal (fun ω => (X ω, T₀ ω, T₁ ω)))
    {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgebraicNumbersImpl β)] (U : ∀ β, MixedSampleSpace → ZMod (AlgebraicNumbersImpl β))
    (hU : ∀ β, IsUniformLocal (U β)) (hU₀ : ∀ a, IsDeterminedBy (U (.inl a)) T₀) (hU₁ : ∀ b, IsDeterminedBy (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ (2000 * (algebraMapInProof + 100)) ≤ AlgebraicNumbersImpl β ∧ (AlgebraicNumbersImpl β : ℝ) ≤ Real.exp sc.T)
    (submoduleZMod_129 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω β => E β ω) ∧
      ∀ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (U β)) ω) ≤ sc.τ / 4)
    (algebraicNumbersInr : (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ (2000 * (algebraMapInProof + 100)) ≤ N) (hN : (N : ℝ) ≤ Real.exp sc.T)
    {k : ℕ} (hk : k = ⌈sc.T ^ 60⌉₊) (c : Fin k → ℤ) (hc : Function.Injective c)
    (hcrImpl : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2) (ul : ZMod (q₀ : ℕ) → ℤ)
    (hul : ∀ v, ((ul v : ℤ) : ZMod (q₀ : ℕ)) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + (q₀ : ℕ))
    (logInProof_162 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ sc.T ^ 2) (logInProof_172 : ∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ sc.T ^ 2)
    {realInProof_130 : ℝ} (hPowIdentity_32 : realInProof_130 = (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ)
    (hInjectiveGt : sc.ω.EvalGtNcardCondition realInProof_130 fun P => Function.Injective fun v => (c v : ZMod (P : ℕ)))
    (D : BinaryForms.Data w.A.M k) (hCastSuccIdentity : ∀ v, D.g v = zMod_9 (c v)) (hRMembership : ∀ v, D.R v = ⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4)
    (hfin : ∀ v, w.A.IsFiniteStepGenerated (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ algebraMapInProof)
    (hlab : ∀ v, sc.ω.EvalGtNcardCondition realInProof_130 fun P => ∀ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      SubmoduleCondition_2 (sc.τ / 4) E (fun α => α.elim (lieLeNorm X) fun β => lieLeNorm (U β)) →
      dist (w.A.reduceFiltration P (D.z v)) (w.lNeCard P sc.n (matrixInProof_19.toNNReal • a)
        (submoduleZMod_3 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ sc.n)))) ≤ g.β * (sc.T ^ 190)⁻¹)
    {fderivGt : ℕ} (hNatDegreeStrictBound : fderivGt = ⌈g.β / sc.T ^ 10⌉₊) (v : ZMod (q₀ : ℕ)) :
    ValuationLamCondition q₀ D.saturatedFiltration v fderivGt ≤ g.β ^ 2 * sc.T ^ 40 := by
  classical
  have hMonoIdentity_3 := hAddLeFoldl
  obtain ⟨⟨he, -⟩, -, hexpImpl, hPowBound_72, hHint_2, hLatticeEqBy_2, hHint_3, consValFinOne, -⟩ := hAddLeFoldl
  have hT : (100 : ℝ) ≤ sc.T := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith only [hT]
  have hT0Impl : (0 : ℝ) < sc.T := by linarith only [hT]
  have hAlgebraMapIdentity_125 : 100000 ≤ 2000 * (algebraMapInProof + 100) := by omega
  have hPowEqLeTrans_34 : sc.T ^ 1000 ≤ g.β := le_trans (pow_le_pow_right₀ coefficientNormInProof (by omega)) hPowBound_72
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) hPowBound_72
  have filterInProof_54 : 0 < g.β := g.hValuePos
  have hMatrixNonneg_3 : 0 < matrixInProof_19 := lt_of_lt_of_le filterInProof_54 hMatrixBound_12
  have hLoNonneg_2 : 0 < lo := lt_of_lt_of_le filterInProof_54 hLoBound_3
  have hAlgebraMapEqUnfold : sc.T ^ 60 ≤ (k : ℝ) := hk ▸ Nat.le_ceil _
  have realInProof_126 : (k : ℝ) < sc.T ^ 60 + 1 := hk ▸ Nat.ceil_lt_add_one (by positivity)
  have realInProof_83 : (k : ℝ) ≤ sc.T ^ 61 := powBoundInProof_734 hT realInProof_126
  have hk3 : 3 ≤ k := kBound_10 hT hAlgebraMapEqUnfold
  have hkInProof : 0 < k := by omega
  have hPosOfNeZeroIdentity_3 : (0 : ℝ) < ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.pos
  have kInProof : 0 ≤ hi / lo := div_nonneg (by linarith) hLoNonneg_2.le
  have realInProof_71 : hi / lo ≤ sc.T := (qBound_9 hT0Impl hPosOfNeZeroIdentity_3.le infinitePlaceInProof_41).trans hq₀
  have hAlgebraicNumbersEqPosOfNeZero : (0 : ℝ) < AlgebraicNumbersImpl (.inr j) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have htWImpl := LeOfPowLePowLeftInvAntiTheory.algebraicNumbersLePow_2 (T := sc.T) (e := sc.e) (τ := sc.τ) (AlgebraicNumbersImpl := AlgebraicNumbersImpl (.inr j)) (submoduleInProof_35 := N) (k := k)
    (q := ((q₀ : ℕ) : ℝ)) hT hAlgebraMapIdentity_125 sc.valuePos he sc.hPowBound_2 (by positivity) realInProof_83 hPosOfNeZeroIdentity_3.le hq₀ hAlgebraicNumbersEqPosOfNeZero algebraicNumbersInr
  have inlInr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hAlgebraicNumbersIdentity_4 : 0 ≤ ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgebraicNumbersImpl (.inr j) / N := by positivity
  have inlInProof_57 : 0 ≤ sc.τ / 4 := by have := sc.valuePos_2; positivity
  have hLe_10 : sc.τ / 4 ≤ (sc.T ^ 900)⁻¹ := by linarith only [htWImpl, hAlgebraicNumbersIdentity_4]
  have hAlgebraicNumbersIdentity_5 : ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgebraicNumbersImpl (.inr j) / N ≤ (sc.T ^ 900)⁻¹ := by linarith only [htWImpl, inlInProof_57]
  obtain ⟨hErrLePow, hCardBound_5⟩ := LeOfPowLePowLeftInvAntiTheory.matrixCardLeCard (card := Fintype.card (Option (σ₀ ⊕ σ₁))) (k := k) hT hPowEqLeTrans_34 realInProof_83
    hcard (by positivity) le_rfl
  have hHint : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ) := fun P hP => (sc.existsComputableEffectiveCase P hP).1
  have hn : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T := by
    intro P hP
    have naturalInProof_35 : (7 : ℝ) ≤ (P : ℕ) := by exact_mod_cast sc.ω.naturalInProof P hP
    have differentiableOnEqExp : Real.log P ≤ Real.log sc.Y := Real.log_le_log (by linarith only [naturalInProof_35]) (sc.existsComputableEffectiveCase P hP).2
    have hn0Impl : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    exact mulLeT_2 hn0Impl differentiableOnEqExp sc.hLogLeT
  have hBaseIdentity_4 : 1 < g.β * sc.T := oneLtMul hAddBound_15 hT
  have hK' : g.β * Real.exp (g.K * g.η) < sc.lo := by
    have h1 : g.β * Real.exp (g.K * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left hexpImpl filterInProof_54.le
    have h2 : (g.β * sc.T) ^ 1 < (g.β * sc.T) ^ (2000 * (algebraMapInProof + 100)) := pow_lt_pow_right₀ hBaseIdentity_4 (by omega)
    rw [pow_one] at h2
    linarith only [h1, h2, hHint_2]
  have hAlgebraMapEqBy_39 : sc.T ^ 62 ≤ (g.β * sc.T) ^ (2000 * (algebraMapInProof + 100)) := by
    have h1 : sc.T ^ 62 ≤ sc.T ^ (2000 * (algebraMapInProof + 100)) := pow_le_pow_right₀ coefficientNormInProof (by omega)
    have h2 : sc.T ^ (2000 * (algebraMapInProof + 100)) ≤ (g.β * sc.T) ^ (2000 * (algebraMapInProof + 100)) :=
      pow_le_pow_left₀ hT0Impl.le (le_mul_of_one_le_left hT0Impl.le hAddBound_15) _
    linarith only [h1, h2]
  have hfarImpl : ∀ P ∈ sc.ω.S, k + 2 + (q₀ : ℕ) < (P : ℕ) := by
    intro P hP
    have hsum : ((k + 2 + (q₀ : ℕ) : ℕ) : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := by
      rw [← hHint_3]
      push_cast
      have hLogIdentity_14 : sc.T ^ 61 + 2 + sc.T ≤ sc.T ^ 62 := powBoundInProof_743 hT
      linarith only [realInProof_83, hq₀, hLogIdentity_14, hAlgebraMapEqBy_39, hHint_2]
    have h1 := (consValFinOne P hP).1
    have h2 : k + 2 + (q₀ : ℕ) ≤ ⌊sc.lo⌋₊ := by exact_mod_cast hsum
    omega
  set V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ℤ := fun α => α.elim (lieLeNorm X) fun β => lieLeNorm (U β) with hVdef
  have hXLeExp : IsUniformLocal X := (indepIff.mp hNormLeT).1
  have hIndepEqIndepIff_2 : Indep X (pairVariables T₀ T₁) := (indepIff.mp hNormLeT).2.2
  have locInProof_65 : ∀ α, Loc (V α) := by
    intro α
    cases α with
    | none => exact Loc.comp hXLeExp.1 (fun z : ZMod N => ((z.val : ℕ) : ℤ))
    | some β => exact Loc.comp (hU β).1 (fun z : ZMod (AlgebraicNumbersImpl β) => ((z.val : ℕ) : ℤ))
  have locInl : ∀ a, IsDeterminedBy (V (some (.inl a))) T₀ := by
    intro a ω ω' h
    show (((U (.inl a) ω).val : ℕ) : ℤ) = (((U (.inl a) ω').val : ℕ) : ℤ)
    rw [hU₀ a ω ω' h]
  have hV₁ : ∀ b, IsDeterminedBy (V (some (.inr b))) T₁ := by
    intro b ω ω' h
    show (((U (.inr b) ω).val : ℕ) : ℤ) = (((U (.inr b) ω').val : ℕ) : ℤ)
    rw [hU₁ b ω ω' h]
  have hInrGt_2 : ∀ v : ZMod (q₀ : ℕ), eventProbability (fun ω => lieLeNorm (mvPolynomialPolynomial_2 X (fun ω => ul v * V (some (.inr j)) ω)) ω ≠
      lieLeNorm X ω + ul v * V (some (.inr j)) ω) ≤ (sc.T ^ 900)⁻¹ := by
    intro v
    have hind : Indep X (fun ω => ul v * V (some (.inr j)) ω) :=
      hIndepEqIndepIff_2.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule X) (fun ω ω' h => by
        have h1 : T₁ ω = T₁ ω' := congrArg Prod.snd h
        show ul v * (((U (.inr j) ω).val : ℕ) : ℤ) = ul v * (((U (.inr j) ω').val : ℕ) : ℤ)
        rw [hU₁ j ω ω' h1])
    have hm : ∀ ω, |((ul v * V (some (.inr j)) ω : ℤ) : ℝ)| ≤
        ((k : ℝ) + 2 + ((q₀ : ℕ) : ℝ)) * AlgebraicNumbersImpl (.inr j) := by
      intro ω
      have hu1 := (hul v).2.1
      have hu2 := (hul v).2.2
      have hvalImpl : (((U (.inr j) ω).val : ℕ) : ℝ) ≤ AlgebraicNumbersImpl (.inr j) := by exact_mod_cast (ZMod.val_lt _).le
      have gMemMvPolynomial : (0 : ℝ) ≤ (ul v : ℝ) := by
        have : (0 : ℤ) ≤ ul v := by omega
        exact_mod_cast this
      have hAddIdentity_188 : (ul v : ℝ) ≤ (k : ℝ) + 2 + ((q₀ : ℕ) : ℝ) := by exact_mod_cast hu2
      show |((ul v * (((U (.inr j) ω).val : ℕ) : ℤ) : ℤ) : ℝ)| ≤ _
      push_cast
      rw [abs_mul, abs_of_nonneg gMemMvPolynomial, abs_of_nonneg (by positivity)]
      exact mul_le_mul hAddIdentity_188 hvalImpl (by positivity) (by positivity)
    exact (ArithmeticProofFramework.ResidueGeometry.submoduleZModLePow hXLeExp hind hm).trans hAlgebraicNumbersIdentity_5
  have hNeInProof_13 : ∀ v w', c w' ≠ ul v := by
    intro v w' h
    have := (hcrImpl w').2
    have := (hul v).2.1
    omega
  have hε0 : 0 ≤ realInProof_130 := by
    rw [hPowIdentity_32]
    have := sc.ω.hValuePos_5
    positivity
  have hv' : ∀ v, sc.ω.EvalGtNcardCondition realInProof_130 fun P' => ∀ w', (c w' : ZMod (P' : ℕ)) ≠ (ul v : ZMod (P' : ℕ)) := by
    intro v
    unfold TotalDegreeRegularCondition.EvalGtNcardCondition
    refine le_trans (le_of_eq (Finset.sum_eq_zero ?_)) hε0
    intro P hP
    simp only [Finset.mem_filter] at hP
    exfalso
    apply hP.2
    intro w' heq
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at heq
    obtain ⟨h1a, h1b⟩ := hcrImpl w'
    have h2 := (hul v).2.1
    have h3 := (hul v).2.2
    have hpos : 0 < ul v - c w' := by omega
    have hle := Int.le_of_dvd hpos heq
    have hAlgebraMapIdentity_15 := hfarImpl P hP.1
    omega
  obtain ⟨hbSImpl, hHKInProof_2, hFinitePlaceIdentity_7⟩ := oneStrictBound_6 (g := g) (n := sc.n) ha hdiscInProof_2 ha1Impl hMatrixNonneg_3.le hAddBound_15 hK'
  have realInProof_117 : ∀ α m μ, ((matrixInProof_19.toNNReal • a) α m μ : ℝ) ≤ g.β * sc.T ^ 2 := fun α m μ => (hHKInProof_2 α m μ).trans isCoprimeAlgebraMap_2
  have hk2Impl : 2 * hi / k ≤ g.β / sc.T ^ 2 := mulLePow_67 hT filterInProof_54 hhi hAlgebraMapEqUnfold
  obtain ⟨hint', hMatrixBound_10, -⟩ := matrixDistinct_3 (n := sc.n) (i := none) (j := (some (Sum.inr j) : Option (σ₀ ⊕ σ₁))) (β := g.β) (T := sc.T)
    (matrixInProof_20 := g.β * sc.T ^ 2) (k := k) hMatrixNonneg_3 hhi hkInProof hk2Impl hint hMatrixBound
  have hR₀ : ((⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * g.β * sc.T ^ 6 := matrixLePow_30 hT hAddBound_15 hMatrixNonneg_3.le isCoprimeAlgebraMap_2
  have hENNRealGt := LeOfPowLePowLeftInvAntiTheory.matrixLePow_14 (c' := algebraMapInProof) (c := 2000 * (algebraMapInProof + 100)) (R₀ := ⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4) (k := k)
    hT (by omega) hAlgebraMapLeT hPowBound_72 sc.valuePos he sc.maxBound sc.hPowBound hLatticeEqBy_2 hMatrixNonneg_3.le isCoprimeAlgebraMap_2 realInProof_83 hR₀
  have hε : ((k : ℝ) + 2) * realInProof_130 ≤ 1 / 2 := by rw [hPowIdentity_32]; exact hENNRealGt.2.2.2
  have hR : ∀ v, (D.R v : ℝ) ≤ (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    intro v
    rw [hRMembership v]
    exact le_add_of_nonneg_left (by positivity)
  have hMatrixLeR : (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 ≤
      (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ) := by
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hMatrixBound_4 : 100 ≤ g.β * sc.T ^ 2 := powBoundInProof_826 hT hAddBound_15
  have he₁ : g.β * (sc.T ^ 190)⁻¹ ≤ g.β * sc.T ^ 2 := by
    have h1 : (sc.T ^ 190)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ coefficientNormInProof)
    have h2 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ coefficientNormInProof
    exact mul_le_mul_of_nonneg_left (h1.trans h2) filterInProof_54.le
  have submoduleZMod_7 := zModGtElim (c := 2000 * (algebraMapInProof + 100)) (by omega) hMonoIdentity_3 j hNormLeT hU₀ hU₁ hQb submoduleZMod_129 algebraicNumbersInr
  have hθ : (0 : ℝ) < 1 / sc.T := by positivity
  have hOneLeExp : 1 / sc.T ≤ 1 := by rw [div_le_one hT0Impl]; exact coefficientNormInProof
  have hmainImpl := lastCasesInProof (w := w) (j := j) (b := matrixInProof_19.toNNReal • a) (V := V) (c := c) (D := D)
    (ω := sc.ω) (n := sc.n) (T := sc.T) (matrixInProof_20 := g.β * sc.T ^ 2) (lo := lo) (hi := hi) (isLocalHomInProof_8 := sc.lo)
    (τ := sc.τ / 4) (matrixInProof_981 := (sc.T ^ 900)⁻¹) (ε := realInProof_130) (e₁ := g.β * (sc.T ^ 190)⁻¹)
    (R := (g.β * sc.T ^ 2) ^ 2 * sc.T ^ 2 + 1 + ((⌈2 * matrixInProof_19 * sc.T ^ 4⌉₊ + 4 : ℕ) : ℝ)) (B := (g.β * sc.T) ^ algebraMapInProof)
    (hT := hT) (hn := hn) (hcard := hcard) (hb := hbSImpl) (hMatrixBound_4 := hMatrixBound_4) (hMatrixBound_2 := realInProof_117) (he₁ := he₁)
    (hMatrixLeR := hMatrixLeR) (hsupp := hFinitePlaceIdentity_7) (realInProof_4 := hHint) (hint := hint') (hk := hk3) (hMatrixBound := hMatrixBound_10)
    (hlo := hAddBound_15.trans hLoBound_3) (hlh := hLoLeHi_2) (hhi := hhi) (hV := locInProof_65) (submoduleZMod_7 := submoduleZMod_7) (hτ := inlInProof_57)
    (hLe_10 := hLe_10) (hCardBound_5 := hCardBound_5) (hc := hc) (differentiableOnEqExp := logInProof_162) (hInjectiveGt := hInjectiveGt) (hg := hCastSuccIdentity) (hR := hR)
    (hfin := hfin) (hD := hD) (hlab := hlab) (hε := hε) (hΛ := hENNRealGt.2.1) (X := X) (T₀ := T₀) (T₁ := T₁)
    (hNormLeT := hNormLeT) (hN := hN) (cardInProof_129 := cardInProof_129) (cardInProof_131 := cardInProof_131) (hEqInProof_39 := rfl) (locInl := locInl) (hV₁ := hV₁) (P := q₀)
    (ul := ul) (hul := fun v => (hul v).1) (logInProof_173 := logInProof_172) (hNeInProof_13 := hNeInProof_13) (hv' := hv') (hInrGt_2 := hInrGt_2)
    (θ := 1 / sc.T) (hθ := hθ) (hOneLeExp := hOneLeExp) (infinitePlaceInProof_41 := infinitePlaceInProof_41)
    (q := max fderivGt (2 * matrixInProof_105 (g.β * sc.T ^ 2) sc.T)) (hq := le_max_right _ _) (v := v)
  have hOrdNonneg := monotoneGt q₀ D.saturatedFiltration v (le_max_left fderivGt (2 * matrixInProof_105 (g.β * sc.T ^ 2) sc.T))
  refine le_trans hOrdNonneg (le_trans hmainImpl ?_)
  rcases le_or_gt 0 (matrixCard_2 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹ (g.β * (sc.T ^ 190)⁻¹)
      (Fintype.card (Option (σ₀ ⊕ σ₁))) k) with h0 | h0
  · exact errLePow hT kInProof realInProof_71 h0 hErrLePow
  · have h1 : 0 ≤ (1 + 1 / (1 / sc.T)) := by positivity
    have h2 : 0 ≤ 5 * (1 + hi / lo) := by positivity
    have h3 : (1 + 1 / (1 / sc.T)) * (5 * (1 + hi / lo) * matrixCard_2 (g.β * sc.T ^ 2) sc.T (sc.T ^ 900)⁻¹
        (g.β * (sc.T ^ 190)⁻¹) (Fintype.card (Option (σ₀ ⊕ σ₁))) k) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h1 (mul_nonpos_of_nonneg_of_nonpos h2 h0.le)
    have h4 : 0 ≤ g.β ^ 2 * sc.T ^ 40 := by positivity
    linarith only [h3, h4]

end ZeroFreeHalfPlane
