module
public import P.GaloisReductionEstimates.LiftingModels.ExpIdentitySpanCondition
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.SubmoduleZModCondition
public import P.GaloisPrimeEstimates.ModulusChanges.SpanUniv
public import P.GaloisPrimeEstimates.ModulusChanges.IndepLeCard
public import P.GaloisPrimeEstimates.ModulusChanges.GaloisHuniq
public import P.GaloisReductionEstimates.RationalBoxSums.IInfCongrConeEq

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem powBoundInProof_519 {d : ℕ} {P n c cF : ℕ} {Y β T τ realInProof Q : ℝ} (hP2 : 2 ≤ P) (hPY : (P : ℝ) ≤ Y)
    (hc : 1 ≤ c) (hcF : 1 ≤ cF) (hRealBound_5 : 100 ≤ realInProof) (hT : T = realInProof ^ 30) (hβ : T ^ c ≤ β) (hτ : β⁻¹ ≤ τ)
    (hQ : Y ^ n * (β * T) ^ (cF : ℝ) ≤ Q) (differentiableOnEqExp : (d : ℝ) * Real.log Q ≤ realInProof) :
    (d : ℝ) * ((P : ℝ) ^ n) / Q ≤ τ / 4 ∧ (P : ℝ) ^ n ≤ Q := by
  have hTBound_2 : 100 * realInProof ≤ T := by
    rw [hT]
    have h1 : (1 : ℝ) ≤ realInProof := by linarith
    have : realInProof ^ 2 ≤ realInProof ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
    nlinarith
  have coefficientNormInProof : (1 : ℝ) ≤ T := by nlinarith
  have hPowBound_72 : T ≤ β := by
    have : T ^ 1 ≤ T ^ c := pow_le_pow_right₀ coefficientNormInProof hc
    simpa using this.trans hβ
  have filterInProof_54 : 0 < β := by linarith
  have logInProof_149 : 1 ≤ β * T := by nlinarith
  have hrp : β * T ≤ (β * T) ^ (cF : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le logInProof_149 (show (1 : ℝ) ≤ cF by exact_mod_cast hcF)
    simpa using this
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
  have hAddEqHsucc : (1 : ℝ) ≤ (P : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ P))
  have hSqrtBound_2 : (P : ℝ) ^ n ≤ Y ^ n := pow_le_pow_left₀ hP0 hPY n
  have hQ1Impl : (P : ℝ) ^ n * (β * T) ≤ Q := by
    have h0 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
    calc (P : ℝ) ^ n * (β * T) ≤ Y ^ n * (β * T) ^ (cF : ℝ) :=
          mul_le_mul hSqrtBound_2 hrp (by linarith) (by linarith)
      _ ≤ Q := hQ
  have hLogLePow_11 : β * T ≤ Q := by nlinarith
  have hQPos : 0 < Q := by linarith
  have hLogLePow_12 : 1 ≤ Real.log Q := by
    rw [Real.le_log_iff_exp_le hQPos]
    have := Real.exp_one_lt_d9
    nlinarith
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hd : (d : ℝ) ≤ realInProof := by nlinarith
  refine ⟨?_, by nlinarith⟩
  rw [div_le_iff₀ hQPos]
  have hAlgebraMapIdentity_9 : 1 ≤ τ * β := by
    have := mul_le_mul_of_nonneg_right hτ filterInProof_54.le
    rwa [inv_mul_cancel₀ filterInProof_54.ne'] at this
  have inlInProof_57 : 0 < τ := by
    by_contra h
    push_neg at h
    nlinarith
  have hPowEqPowPos_4 : (0 : ℝ) ≤ (P : ℝ) ^ n := by linarith
  calc (d : ℝ) * (P : ℝ) ^ n ≤ realInProof * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right hd hPowEqPowPos_4
    _ ≤ (T / 4) * (P : ℝ) ^ n := mul_le_mul_of_nonneg_right (by linarith) hPowEqPowPos_4
    _ ≤ (τ * β) * ((T / 4) * (P : ℝ) ^ n) := le_mul_of_one_le_left (mul_nonneg (by linarith) hPowEqPowPos_4) hAlgebraMapIdentity_9
    _ = τ / 4 * ((P : ℝ) ^ n * (β * T)) := by ring
    _ ≤ τ / 4 * Q := mul_le_mul_of_nonneg_left hQ1Impl (by linarith)

theorem expIdentityMembership : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (AlgebraicNumbersImpl : ν → ℕ) [∀ γ, NeZero (AlgebraicNumbersImpl γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (bindInProof : ℝ) (Λ : w.FamImpl sc ν AlgebraicNumbersImpl a bindInProof)
      (X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω] (W : κ → MixedSampleSpace → expIdentity w.D ω),
      ValuationSubringAlgebraicNumbersNe K AlgebraicNumbersImpl a Λ X pos ω W →
    ∀ P ∈ sc.ω.S, ∃ E : ν × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ sc.n),
      w.ScCondition P sc.n (sc.τ / 4) E (fun γ => w.submoduleInProof_5 1 (X γ)) ∧ Indep (fun t i => E i t) (fun o α => W α o) := by
  refine ⟨1, fun c hc cF hcF w sc g realInProof σ p κ _ _ K ν _ _ AlgebraicNumbersImpl _ a bindInProof Λ X pos ω _ W hG P hP => ?_⟩
  classical
  have hSp : P ∈ w.submoduleAddSubmonoid := K.logBound.2.2.1.2.1 (Finset.mem_coe.mpr hP)
  obtain ⟨hY0Impl, hn0Impl, hYEqInl, hLogBound_39, -⟩ := K.hTEqIdentity
  have hb : ∀ γ, (Fintype.card w.D : ℝ) * (((P : ℕ) ^ sc.n : ℕ) : ℝ) / AlgebraicNumbersImpl γ ≤ sc.τ / 4 ∧
      (P : ℕ) ^ sc.n ≤ AlgebraicNumbersImpl γ := by
    intro γ
    obtain ⟨-, hS, differentiableOnEqExp⟩ := hG.hCtxIdentity.2 γ
    rw [hn0Impl, hYEqInl, hLogBound_39] at hS
    have hAddLeFoldl := powBoundInProof_519 (d := Fintype.card w.D) (P := (P : ℕ)) (n := sc.n) (c := c) (cF := cF)
      (Y := sc.Y) (β := g.β) (T := sc.T) (τ := sc.τ) (realInProof := realInProof) (Q := (AlgebraicNumbersImpl γ : ℝ)) P.prop.two_le
      (sc.existsComputableEffectiveCase P hP).2 hc (hc.trans hcF) K.hRealBound K.T_eq K.logBound.1.2.2.2.1 K.logBound.1.1.2 hS differentiableOnEqExp
    refine ⟨by push_cast; exact hAddLeFoldl.1, ?_⟩
    exact_mod_cast hAddLeFoldl.2
  haveI hm0 : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.prop.ne_zero⟩
  set m := (P : ℕ) ^ sc.n with hm
  have indepInProof_38 : Indep (fun o γ => X γ o) (fun o α => W α o) := IsDenseEqvTheory_2.indepInProof_6 hG.hGt
  have hLocIdentity : Loc (fun o α => W α o) := hG.hGt.1.comp Prod.snd
  obtain ⟨F, polynomialNode, hAevalEqDerivation, overIndep_2, hpr⟩ := indepLeCard (σ := ν) (m := m) (fun _ => w.linearIndependentMemSubmodule 1)
    (q := AlgebraicNumbersImpl) (X := X) hG.hGt_2 hLocIdentity indepInProof_38 (fun γ => (hb γ).2)
  let e2 : ((γ : ν) → expIdentity w.D m × (w.D → Fin (AlgebraicNumbersImpl γ / m))) ≃
      (ν → expIdentity w.D m) × ((γ : ν) → (w.D → Fin (AlgebraicNumbersImpl γ / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hMap_2 := ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleIndep hAevalEqDerivation e2
  have hF : IsUniformLocal fun o (u : ν) => F u o :=
    ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleSubmoduleHA (E' := fun o (u : ν) => polynomialNode u o) hMap_2
  let mvPolynomialInProof_19 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.primesZMod P hSp sc.n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hbij : Function.Bijective (euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19) := w.bijectiveGtMulSemiringAction hSp sc.n
  refine ⟨fun i o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert expIdentityZModGt (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 hbij hF
  · have hrd : ∀ a, w.fractionRingAlgebraMap P sc.n a = w.primesZMod P hSp sc.n a := fun a => by rw [PairMemDomUpperData.fractionRingAlgebraMap, dif_pos hSp]; rfl
    have hg : ∀ a : 𝓞 L, w.fractionRingAlgebraMap P sc.n (τ' • a) = mvPolynomialInProof_19 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, lieLeNorm (w.linearIndependentMemSubmodule 1) (X α o) =
        lieLeNorm (w.linearIndependentMemSubmodule 1) (F α o) + (m : ℤ) • ∑ j, ((polynomialNode α o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j →
        euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F α o) τ' = w.fractionRingAlgebraMap P sc.n (τ' • w.submoduleInProof_5 1 (X α) o) := by
      intro o ho
      rw [hg, PairMemDomUpperData.submoduleInProof_5, ho, map_add, map_zsmul, zModIdentity_17]
      simp only [euclideanSpaceSpace, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc eventProbability (fun o => euclideanSpaceSpace (w.linearIndependentMemSubmodule 1) mvPolynomialInProof_19 (F α o) τ' ≠ w.fractionRingAlgebraMap P sc.n (τ' • w.submoduleInProof_5 1 (X α) o))
        ≤ eventProbability (fun o => lieLeNorm (w.linearIndependentMemSubmodule 1) (X α o) ≠
            lieLeNorm (w.linearIndependentMemSubmodule 1) (F α o) + (m : ℤ) • ∑ j, ((polynomialNode α o j : ℕ) : ℤ) • w.linearIndependentMemSubmodule 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / AlgebraicNumbersImpl α := hpr α
      _ ≤ sc.τ / 4 := (hb α).1
  · refine Indep.mono overIndep_2 (fun o o' h => ?_) (ArithmeticProofFramework.ResidueGeometry.ExportDependsOnTheory.submoduleInjectiveSubmodule _)
    have hF' : (fun α => F α o) = fun α => F α o' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses.MaxCandidateOrderCondition.TEqSideTheory
