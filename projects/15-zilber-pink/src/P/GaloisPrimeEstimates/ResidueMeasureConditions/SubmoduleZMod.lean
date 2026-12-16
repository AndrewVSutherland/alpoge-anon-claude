module
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.RpowNonnegHouse
public import P.ResidueConePoints.ProjectiveLinePoints.ZModGtElim
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AttachDifNeg
public import P.GaloisGeometryBaseChange.MatrixMoveHeightBounds.IsRatExt
public import P.GaloisPrimeEstimates.ModulusChanges.ZModLeCard

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PairMemDomUpperData

theorem zModLeMatrix_4 (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) {ν : Type} [Fintype ν] [DecidableEq ν]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ∀ i, MeasurableCondition sc.n (a i)) {V : ν → MixedSampleSpace → 𝓞 L} {x : w.W.M.F}
    (hx : w.SubmoduleZModCondition sc a V x) {matrixInProof_19 : ℝ} (isCoprimeAlgebraMap_2 : 0 ≤ matrixInProof_19) :
    (matrixInProof_19.toNNReal • x).firstMoment = 0 ∧ w.IsHomogeneousSubalgebraCondition (matrixInProof_19.toNNReal • x) (matrixInProof_19 * sc.G) (matrixInProof_19 * sc.G) (matrixInProof_19 * sc.e) ∧
      sc.ω.EvalGtNcardCondition (1 / 10) fun P =>
        ∀ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n), w.ScCondition P sc.n sc.τ E V →
          dist (w.polynomialIdentity P (matrixInProof_19.toNNReal • x))
            (boxSum Finset.univ fun i => w.derivationInProof.coneImpl P sc.n ((matrixInProof_19.toNNReal • a) i) (E i)) ≤ matrixInProof_19 * sc.e := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨spanUniv_33, ⟨y, hy, hdy⟩, hDepGtIdentity⟩ := hx
  have hc : ((matrixInProof_19.toNNReal : ℝ)) = matrixInProof_19 := Real.coe_toNNReal _ isCoprimeAlgebraMap_2
  refine ⟨?_, ⟨matrixInProof_19.toNNReal • y, ?_, ?_⟩, ?_⟩
  · rw [L2Filtration.mulIdentity_2, spanUniv_33, mul_zero]
  · have h := hy.smul matrixInProof_19.toNNReal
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
    have hU : IsUniformLocal fun o i => E i o := by convert hE.1
    have hm := ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentityConeEq w.derivationInProof P h7 ha matrixInProof_19.toNNReal hU
    have key : dist (w.polynomialIdentity P (matrixInProof_19.toNNReal • x)) (ZeroFreeHalfPlane.PairMemDomUpperData.lNeCard w.derivationInProof P sc.n (matrixInProof_19.toNNReal • a) E) ≤ matrixInProof_19 * sc.e := by
      rw [hm, PairMemDomUpperData.polynomialIdentityEqResidue]
      refine (RadialMetricAction.distIdentity _ _ _).le.trans ?_
      rw [hc]
      exact mul_le_mul_of_nonneg_left (hQ E hE) isCoprimeAlgebraMap_2
    exact key

theorem submoduleZMod_66 {w : PairMemDomUpperData L} {c : ℕ} (hc : 2 ≤ c) {sc : UltrafilterTendstoAtTopRepData} {g : TendstoFinsetSumCondition} (hAddLeFoldl : w.RpowNonnegCondition c sc g)
    (hω : w.subalgebraInProof sc.ω) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    {carrierInProof_13 carrierInProof_14 : Type} [Fintype carrierInProof_13] [DecidableEq carrierInProof_13] [Fintype carrierInProof_14] [DecidableEq carrierInProof_14] {N : ℕ} [NeZero N]
    {AlgebraicNumbersImpl : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (AlgebraicNumbersImpl γ)] (divisorsImage : NeZeroAlgebraicNumbersNoneData w sc g c σ₀ σ₁ carrierInProof_13 carrierInProof_14 N AlgebraicNumbersImpl) :
    ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E divisorsImage.V := by
  classical
  rcases divisorsImage with ⟨j, τS, hcard, a, hst, hon, hle, matrixInProof_19, hMatrixNeNe, hDivisorsImageIdentity_4, hint, hMatrixBound, hDivisorsImageHcard, X, T₀, T₁, hc₀, hc₁,
    hNormLeT, U, hUuImpl, hU₀, hU₁, hQb, submoduleZMod_29, hN⟩
  have algebraicNumbersInr := hN.1
  intro P hP
  have errInProof_14 : P ∈ w.submoduleAddSubmonoid := hω hP
  obtain ⟨E, squarefreeInProof_10, hOneLeMul_5⟩ := submoduleZMod_29 P hP
  have hIndepIdentity_9 : IsUniformLocal (pairVariables X (pairVariables T₀ T₁)) := hNormLeT
  have hZImpl : Loc (pairVariables T₀ T₁) := (IsUniformLocal.snd hIndepIdentity_9).1
  have hX : IsUniformLocal X := IsUniformLocal.computableGt hIndepIdentity_9
  have hXZ : Indep X (pairVariables T₀ T₁) := IsUniformLocal.pEqZero hIndepIdentity_9
  have hV : ∀ i : (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L),
      IsDeterminedBy (fun o => w.fractionRingAlgebraMap P sc.n (i.2 • w.submoduleInProof_5 1 (U i.1) o)) (pairVariables T₀ T₁) := by
    rintro ⟨γ, τ'⟩ o o' h
    obtain ⟨h0, h1⟩ : T₀ o = T₀ o' ∧ T₁ o = T₁ o' := Prod.ext_iff.mp h
    rcases γ with a | b
    · show w.fractionRingAlgebraMap P sc.n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (U (.inl a) o)) = w.fractionRingAlgebraMap P sc.n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (U (.inl a) o'))
      rw [hU₀ a o o' h0]
    · show w.fractionRingAlgebraMap P sc.n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (U (.inr b) o)) = w.fractionRingAlgebraMap P sc.n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (U (.inr b) o'))
      rw [hU₁ b o o' h1]
  have hIdxInProof_2 := hAddLeFoldl.1
  obtain ⟨⟨-, hArithmeticActionMemSubmodule⟩, -, -, hPowBound_72, -⟩ := hIdxInProof_2
  have hT := sc.tEqLeSelfPowLe
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith
  have isPreconnectedInProof_12 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ coefficientNormInProof
  have hPowEqLeSelfPow_15 : sc.T ≤ sc.T ^ c := le_self_pow₀ coefficientNormInProof (by omega)
  have hAddBound_15 : (1 : ℝ) ≤ g.β := by linarith
  have logInProof_149 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hBaseIdentity_6 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ logInProof_149 (by omega)
  have hPY : (P : ℝ) ≤ sc.Y := (sc.existsComputableEffectiveCase P hP).2
  have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
  have hSumMemRange : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ hP0 hPY _
  have hAddEqHsucc : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by
    have : (1 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (P.2.one_lt).le
    exact one_le_pow₀ this
  obtain ⟨hQ, hLogEqMulLeMulOfNonnegLeft⟩ := hQb (.inr j)
  have hAevalGtElim : (0 : ℝ) ≤ (AlgebraicNumbersImpl (.inr j) : ℝ) := by positivity
  have polynomialCondition_12 : (AlgebraicNumbersImpl (.inr j) : ℝ) ≤ N := le_trans (le_mul_of_one_le_right hAevalGtElim isPreconnectedInProof_12) algebraicNumbersInr
  have hPQ : ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ AlgebraicNumbersImpl (.inr j) := by
    calc ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c ≤ sc.Y ^ sc.n * (g.β * sc.T) ^ c := by gcongr
      _ ≤ AlgebraicNumbersImpl (.inr j) := hQ
  have hMaxEqPowLePowRight_2 : (0 : ℝ) ≤ (g.β * sc.T) ^ c := by positivity
  have hm : (P : ℕ) ^ sc.n ≤ N := by
    have : ((P : ℕ) : ℝ) ^ sc.n ≤ N := by
      calc ((P : ℕ) : ℝ) ^ sc.n = ((P : ℕ) : ℝ) ^ sc.n * 1 := (mul_one _).symm
        _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := by gcongr; exact one_le_pow₀ logInProof_149
        _ ≤ AlgebraicNumbersImpl (.inr j) := hPQ
        _ ≤ N := polynomialCondition_12
    exact_mod_cast this
  obtain ⟨E', hInfinitePlaceIdentity, hZMod_19, hDerivation⟩ := zModLeCard hZImpl hm (w.linearIndependentMemSubmodule 1)
    (fun τ' : L ≃ₐ[ℚ] L => (w.primesZMod P errInProof_14 sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ'))
    (w.bijectiveGtMulSemiringAction errInProof_14 sc.n) hX hXZ hV (by convert squarefreeInProof_10)
  have hQe : Real.exp 1 ≤ (AlgebraicNumbersImpl (.inr j) : ℝ) := by
    have hExpIdentity_2 : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    calc Real.exp 1 ≤ 3 := hExpIdentity_2
      _ ≤ sc.T := by linarith
      _ ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hAddBound_15
      _ ≤ (g.β * sc.T) ^ c := hBaseIdentity_6
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c := le_mul_of_one_le_left hMaxEqPowLePowRight_2 hAddEqHsucc
      _ ≤ AlgebraicNumbersImpl (.inr j) := hPQ
  have logInProof_152 : (1 : ℝ) ≤ Real.log (AlgebraicNumbersImpl (.inr j)) := by
    rw [Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])]
    exact hQe
  have hd0Impl : (0 : ℝ) ≤ (Fintype.card w.D : ℝ) := by positivity
  have hdT : (Fintype.card w.D : ℝ) ≤ sc.T := by
    calc (Fintype.card w.D : ℝ) = (Fintype.card w.D : ℝ) * 1 := (mul_one _).symm
      _ ≤ (Fintype.card w.D : ℝ) * Real.log (AlgebraicNumbersImpl (.inr j)) := mul_le_mul_of_nonneg_left logInProof_152 hd0Impl
      _ ≤ sc.T := hLogEqMulLeMulOfNonnegLeft
  have hNpos : (0 : ℝ) < N := by
    have : (0 : ℝ) < (N : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    exact this
  have hExpPosIdentity : (0 : ℝ) < g.β := g.hValuePos
  have hPowEqPowPos_4 : (0 : ℝ) ≤ ((P : ℕ) : ℝ) ^ sc.n := by positivity
  have h4 : 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n) ≤ N := by
    have hk : 4 * g.β * sc.T ≤ (g.β * sc.T) ^ c * sc.T ^ c := by
      calc 4 * g.β * sc.T = (g.β * sc.T) * 4 := by ring
        _ ≤ (g.β * sc.T) ^ c * sc.T ^ c := mul_le_mul hBaseIdentity_6 (by linarith) (by norm_num) hMaxEqPowLePowRight_2
    calc 4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)
        ≤ 4 * g.β * (sc.T * ((P : ℕ) : ℝ) ^ sc.n) := by gcongr
      _ = ((P : ℕ) : ℝ) ^ sc.n * (4 * g.β * sc.T) := by ring
      _ ≤ ((P : ℕ) : ℝ) ^ sc.n * ((g.β * sc.T) ^ c * sc.T ^ c) := by gcongr
      _ = (((P : ℕ) : ℝ) ^ sc.n * (g.β * sc.T) ^ c) * sc.T ^ c := by ring
      _ ≤ (AlgebraicNumbersImpl (.inr j) : ℝ) * sc.T ^ c := by gcongr
      _ ≤ N := algebraicNumbersInr
  have hErrBound : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / N ≤ sc.τ / 4 := by
    push_cast
    rw [div_le_iff₀ hNpos]
    have heq : g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) =
        (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n := by
      field_simp
    calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n
        = g.β⁻¹ / 4 * (4 * g.β * ((Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n)) := heq.symm
      _ ≤ sc.τ / 4 * N :=
        mul_le_mul (by linarith) h4 (mul_nonneg (by positivity) (mul_nonneg hd0Impl hPowEqPowPos_4))
          (by linarith [sc.valuePos_2])
  let idx : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) :=
    fun i => i.1.elim (Sum.inr i.2) fun γ => Sum.inl (γ, i.2)
  have hidx : Function.Bijective idx := by
    refine ⟨?_, ?_⟩
    · let inv : ((σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ⊕ (L ≃ₐ[ℚ] L) → Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) :=
        fun k => k.elim (fun i => (some i.1, i.2)) fun τ => (none, τ)
      have hinv : Function.LeftInverse inv idx := by
        rintro ⟨_ | γ, τ⟩ <;> rfl
      exact hinv.injective
    · rintro (⟨γ, τ⟩ | τ)
      · exact ⟨(some γ, τ), rfl⟩
      · exact ⟨(none, τ), rfl⟩
  have hrd : ∀ z : 𝓞 L, w.fractionRingAlgebraMap P sc.n z = w.primesZMod P errInProof_14 sc.n z := by
    intro z
    unfold PairMemDomUpperData.fractionRingAlgebraMap
    rw [dif_pos errInProof_14]
    rfl
  refine ⟨fun i => E' (idx i), ?_, ?_⟩
  · have := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hInfinitePlaceIdentity
      (Equiv.arrowCongr (Equiv.ofBijective idx hidx).symm (Equiv.refl _))
    convert this using 1
    all_goals first
      | (funext o; funext i; rfl)
      | rfl
      | exact Subsingleton.elim _ _
      | (funext o; rfl)
  · rintro (_ | γ) τ'
    · refine le_trans (ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe fun o ho => ⟨τ', ?_⟩) (hDerivation.trans hErrBound)
      intro hc'
      apply ho
      show E' (Sum.inr τ') o = w.fractionRingAlgebraMap P sc.n (τ' • lieLeNorm (w.linearIndependentMemSubmodule 1) (X o))
      rw [hc', hrd]
      rfl
    · exact (hZMod_19 (γ, τ')).trans (hOneLeMul_5 γ τ')

end PairMemDomUpperData

end ZeroFreeHalfPlane.Field.QuantitativeImpl
