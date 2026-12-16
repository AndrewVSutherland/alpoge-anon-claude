module

public import P.ResidueConePoints.ProjectiveLinePoints.RangeIoi
public import P.ResidueConePoints.ProjectiveLinePoints.ZModBound
public import P.ResidueConePoints.PrimewiseSpans.InlIdentity

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms

theorem oneStrictBound_6 {g : TendstoFinsetSumCondition} {n : ℕ} {σ : Type} {a : σ → ℕ → ℝ → ℝ≥0} (ha : ∀ α, MeasurableCondition n (a α))
    (hdiscInProof_2 : ∀ α, g.LamCondition (a α)) (ha1Impl : ∀ α m μ, a α m μ ≤ 1) {matrixInProof_19 isLocalHomInProof_8 : ℝ} (isCoprimeAlgebraMap_2 : 0 ≤ matrixInProof_19)
    (hAddBound_15 : 1 ≤ g.β) (hK : g.β * Real.exp (g.K * g.η) < isLocalHomInProof_8) :
    (∀ α, MeasurableCondition n ((matrixInProof_19.toNNReal • a) α)) ∧ (∀ α m μ, ((matrixInProof_19.toNNReal • a) α m μ : ℝ) ≤ matrixInProof_19) ∧
      ∀ α m μ, (matrixInProof_19.toNNReal • a) α m μ ≠ 0 → 1 < μ ∧ μ < isLocalHomInProof_8 := by
  have hc : ((matrixInProof_19.toNNReal : ℝ)) = matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2
  refine ⟨fun α => ?_, fun α m μ => ?_, fun α m μ hNeInProof => ?_⟩
  · obtain ⟨hmeas, ⟨B, hB⟩, hanti, hzeroImpl⟩ := ha α
    refine ⟨fun m => ?_, ⟨matrixInProof_19.toNNReal * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · exact (hmeas m).const_mul _
    · exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · exact mul_le_mul_of_nonneg_left (hanti m μ) zero_le
    · funext μ
      show matrixInProof_19.toNNReal * a α m μ = 0
      rw [hzeroImpl m hm]
      simp
  · show ((matrixInProof_19.toNNReal * a α m μ : ℝ≥0) : ℝ) ≤ matrixInProof_19
    have h1 : (a α m μ : ℝ) ≤ 1 := by exact_mod_cast ha1Impl α m μ
    rw [NNReal.coe_mul, hc]
    calc matrixInProof_19 * (a α m μ : ℝ) ≤ matrixInProof_19 * 1 := mul_le_mul_of_nonneg_left h1 isCoprimeAlgebraMap_2
      _ = matrixInProof_19 := mul_one matrixInProof_19
  · have hne' : a α m μ ≠ 0 := fun h => hNeInProof (by
      show matrixInProof_19.toNNReal * a α m μ = 0
      rw [h, mul_zero])
    have hex : ∃ i < g.K, μ ∈ g.tendstoGtElimDistinct i := by
      by_contra h
      push Not at h
      exact hne' ((hdiscInProof_2 α).2 m μ h)
    obtain ⟨i, hi, hμ⟩ := hex
    obtain ⟨hμ1, coeffFinsupp_4⟩ := hμ
    have hη := g.hValuePos_2
    have hβ := g.hValuePos
    have hi0Impl : (0 : ℝ) ≤ (i : ℝ) * g.η := by positivity
    have hWithZeroIdentity : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp hi0Impl
    have hILeK : ((i : ℝ) + 1) * g.η ≤ (g.K : ℝ) * g.η := by
      have : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_right this hη.le
    have hExpEqExpLeExp : Real.exp (((i : ℝ) + 1) * g.η) ≤ Real.exp ((g.K : ℝ) * g.η) := Real.exp_le_exp.mpr hILeK
    constructor
    · calc (1 : ℝ) ≤ g.β := hAddBound_15
        _ ≤ g.β * Real.exp ((i : ℝ) * g.η) := le_mul_of_one_le_right hβ.le hWithZeroIdentity
        _ < μ := hμ1
    · calc μ ≤ g.β * Real.exp (((i : ℝ) + 1) * g.η) := coeffFinsupp_4
        _ ≤ g.β * Real.exp ((g.K : ℝ) * g.η) := mul_le_mul_of_nonneg_left hExpEqExpLeExp hβ.le
        _ < isLocalHomInProof_8 := hK

theorem matrixDistinct_3 {n : ℕ} {σ : Type} {i j : σ} {a : σ → ℕ → ℝ → ℝ≥0} {β T matrixInProof_19 lo hi matrixInProof_20 : ℝ} {k : ℕ}
    (isCoprimeAlgebraMap_2 : 0 < matrixInProof_19) (hHiLeMatrix : hi ≤ matrixInProof_20) (hk : 0 < k) (hk2Impl : 2 * hi / k ≤ β / T ^ 2)
    (hint : ∀ m μ, a j m μ ≤ a i m μ ∧ a i (m + 1) μ ≤ a j m μ)
    (hMatrixBound : ∀ m μ, (a i m μ : ℝ) - a j m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧ β / T ^ 2 ≤ matrixInProof_19 * ((a i m μ : ℝ) - a j m μ) ∧
      matrixInProof_19 * ((a i m μ : ℝ) - a j m μ) ≤ μ) :
    (∀ m μ, (matrixInProof_19.toNNReal • a) j m μ ≤ (matrixInProof_19.toNNReal • a) i m μ ∧
      (matrixInProof_19.toNNReal • a) i (m + 1) μ ≤ (matrixInProof_19.toNNReal • a) j m μ) ∧
    (∀ m μ, ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ∧
        ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ≤ μ) ∧
    (∀ m μ, ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ≠ 0 →
      μ ≤ matrixInProof_20 ∧ 2 * μ / k ≤ ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ∧
        ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ≤ μ) := by
  have hc : ((matrixInProof_19.toNNReal : ℝ)) = matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2.le
  have hdiff : ∀ m μ, ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ =
      matrixInProof_19 * ((a i m μ : ℝ) - a j m μ) := by
    intro m μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, hc]
    ring
  have hkInProof : (0 : ℝ) < k := by exact_mod_cast hk
  have hkeyImpl : ∀ m μ, ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ≠ 0 →
      (lo ≤ μ ∧ μ ≤ hi) ∧ 2 * μ / k ≤ ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ∧
        ((matrixInProof_19.toNNReal • a) i m μ : ℝ) - (matrixInProof_19.toNNReal • a) j m μ ≤ μ := by
    intro m μ hNeInProof
    rw [hdiff] at hNeInProof ⊢
    have hne' : (a i m μ : ℝ) - a j m μ ≠ 0 := fun h => hNeInProof (by rw [h, mul_zero])
    obtain ⟨⟨hlo, hhi⟩, h1, h2⟩ := hMatrixBound m μ hne'
    refine ⟨⟨hlo, hhi⟩, ?_, h2⟩
    calc 2 * μ / k ≤ 2 * hi / k := by gcongr
      _ ≤ β / T ^ 2 := hk2Impl
      _ ≤ _ := h1
  refine ⟨fun m μ => ⟨?_, ?_⟩, hkeyImpl, fun m μ hNeInProof => ?_⟩
  · exact mul_le_mul_of_nonneg_left (hint m μ).1 zero_le
  · exact mul_le_mul_of_nonneg_left (hint m μ).2 zero_le
  · obtain ⟨⟨-, hhi⟩, h1, h2⟩ := hkeyImpl m μ hNeInProof
    exact ⟨hhi.trans hHiLeMatrix, h1, h2⟩

theorem zModLeMatrix_2 (w : PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, MeasurableCondition sc.n (a α)) {V : σ → MixedSampleSpace → ℤ} {x : w.A.M.F} (hx : w.SubmoduleZModCondition sc a V x) {matrixInProof_19 : ℝ}
    (isCoprimeAlgebraMap_2 : 0 ≤ matrixInProof_19) :
    (matrixInProof_19.toNNReal • x).firstMoment = 0 ∧ w.IsHomogeneousSubalgebraCondition (matrixInProof_19.toNNReal • x) (matrixInProof_19 * sc.G) (matrixInProof_19 * sc.G) (matrixInProof_19 * sc.e) ∧
      sc.ω.EvalGtNcardCondition (1 / 10) fun P => ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), SubmoduleCondition_2 sc.τ E V →
        dist (w.A.reduceFiltration P (matrixInProof_19.toNNReal • x)) (w.lNeCard P sc.n (matrixInProof_19.toNNReal • a) E) ≤ matrixInProof_19 * sc.e := by
  obtain ⟨spanUniv_33, ⟨y, hy, hdy⟩, hDepGtIdentity⟩ := hx
  have hc : ((matrixInProof_19.toNNReal : ℝ)) = matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2
  refine ⟨?_, ⟨matrixInProof_19.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [L2Filtration.mulIdentity_2, spanUniv_33, mul_zero]
  · have h := IsRat.smul w.bGt hy matrixInProof_19.toNNReal
    rwa [hc] at h
  · rw [RadialMetricAction.distIdentity, hc]
    exact mul_le_mul_of_nonneg_left hdy isCoprimeAlgebraMap_2
  · unfold TotalDegreeRegularCondition.EvalGtNcardCondition at hDepGtIdentity ⊢
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P) hDepGtIdentity
    intro P hP
    simp only [Finset.mem_filter] at hP ⊢
    refine ⟨hP.1, fun hQ => hP.2 ?_⟩
    intro E hE
    have h7 : 7 ≤ (P : ℕ) := sc.ω.naturalInProof P hP.1
    rw [PairMemDomUpperData.coreIdentityConeEq w P h7 ha matrixInProof_19.toNNReal hE.1, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, hc]
    exact mul_le_mul_of_nonneg_left (hQ E hE.1 hE.2) isCoprimeAlgebraMap_2

theorem zModGtElim {c : ℕ} (hc : 2 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hAddLeFoldl : ParWidthFactorialBoundTestData c sc g) {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {N : ℕ} [NeZero N] {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13]
    [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {X : MixedSampleSpace → ZMod N} {T₀ : MixedSampleSpace → carrierInProof_13} {T₁ : MixedSampleSpace → carrierInProof_14}
    (hNormLeT : IsUniformLocal fun ω => (X ω, T₀ ω, T₁ ω)) {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (AlgebraicNumbersImpl β)] {U : ∀ β, MixedSampleSpace → ZMod (AlgebraicNumbersImpl β)}
    (hU₀ : ∀ a, IsDeterminedBy (U (.inl a)) T₀) (hU₁ : ∀ b, IsDeterminedBy (U (.inr b)) T₁)
    (hQb : ∀ β, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbersImpl β ∧ (AlgebraicNumbersImpl β : ℝ) ≤ Real.exp sc.T)
    (submoduleZMod_129 : ∀ P ∈ sc.ω.S, ∃ E : σ₀ ⊕ σ₁ → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), IsUniformLocal (fun ω β => E β ω) ∧
      ∀ β, eventProbability (fun ω => E β ω ≠ submoduleInProof_2 _ (lieLeNorm (U β)) ω) ≤ sc.τ / 4)
    (algebraicNumbersInr : (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c ≤ N) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      SubmoduleCondition_2 (sc.τ / 4) E (fun α => α.elim (lieLeNorm X) fun β => lieLeNorm (U β)) := by
  intro P hP
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := submoduleZMod_129 P hP
  have hIndepIdentity_9 : IsUniformLocal (pairVariables X (pairVariables T₀ T₁)) := hNormLeT
  have hZImpl : Loc (pairVariables T₀ T₁) := (IsUniformLocal.snd hIndepIdentity_9).1
  have hX : IsUniformLocal X := IsUniformLocal.computableGt hIndepIdentity_9
  have hXZ : Indep X (pairVariables T₀ T₁) := IsUniformLocal.pEqZero hIndepIdentity_9
  have hV : ∀ β, IsDeterminedBy (lieLeNorm (U β)) (pairVariables T₀ T₁) := by
    intro β ω ω' h
    obtain ⟨h0, h1⟩ : T₀ ω = T₀ ω' ∧ T₁ ω = T₁ ω' := Prod.ext_iff.mp h
    rcases β with a | b
    · show ((U (.inl a) ω).val : ℤ) = ((U (.inl a) ω').val : ℤ)
      rw [hU₀ a ω ω' h0]
    · show ((U (.inr b) ω).val : ℤ) = ((U (.inr b) ω').val : ℤ)
      rw [hU₁ b ω ω' h1]
  obtain ⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, -⟩ := hAddLeFoldl
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have hc1 : 1 ≤ c := by omega
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hPowEqLeSelfPow_15 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hAddBound_15 : (1 : ℝ) ≤ g.β := by linarith
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hPowEqPowLePowRight_53 : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ logInProof_149 hc
  have hMulBound_41 : 4 * g.β ≤ (g.β * sc.T) ^ c := by nlinarith
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPY _
  have hPowEqPowPos_4 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  obtain ⟨hQ, -⟩ := hQb (.inr j)
  have hAevalGtElim : (0 : ℝ) ≤ (AlgebraicNumbersImpl (.inr j) : ℝ) := by positivity
  have polynomialCondition_12 : (AlgebraicNumbersImpl (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hAevalGtElim isPreconnectedInProof_12) algebraicNumbersInr
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ N := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ AlgebraicNumbersImpl (.inr j) := hQ
      _ ≤ N := polynomialCondition_12
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ logInProof_149
        _ ≤ N := hPQ
    exact_mod_cast this
  obtain ⟨E', hInfinitePlaceIdentity, hZMod_19, hDerivation⟩ := zModBound_7 hZImpl hm hX hXZ hV squarefreeInProof_10
  refine ⟨E', hInfinitePlaceIdentity, ?_⟩
  rintro (_ | β)
  · refine hDerivation.trans ?_
    have hNpos : (0 : ℝ) < N := by
      have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
      exact this
    have hExpPosIdentity : (0 : ℝ) < g.β := g.hValuePos
    have h4 : 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc 4 * g.β * ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β) := by ring
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr
        _ ≤ N := hPQ
    push_cast
    rw [div_le_iff₀ hNpos]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) = ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc ((P : ℕ) : ℝ) ^ sc.n = g.β⁻¹ / 4 * (4 * g.β * ((P : ℕ) : ℝ) ^ sc.n) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by linarith) hPowEqPowPos_4) (by linarith [sc.valuePos_2])
  · exact (hZMod_19 β).trans (hOneLeMul_5 β)

end ZeroFreeHalfPlane
