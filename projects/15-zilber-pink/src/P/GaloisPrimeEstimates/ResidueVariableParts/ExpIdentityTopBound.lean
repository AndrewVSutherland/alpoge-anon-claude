module
public import P.GaloisPrimeEstimates.ResidueVariableParts.Submodule
public import P.GaloisPrimeEstimates.ResidueMeasureConditions.AlgebraMapLogCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.Mono
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageMatrix2
public import P.GaloisPrimeEstimates.ResidueVariableParts.ValuationCondition
public import P.GaloisPrimeEstimates.ResidueVariableParts.DistBound
public import P.GaloisPrimeEstimates.WitnessUpdates.NumberFieldDistinct2
public import P.GaloisPrimeEstimates.ResidueVariableParts.IfTrueIco
public import P.GaloisPrimeEstimates.ResidueVariableParts.AlgebraicNumbersInl
public import P.GaloisPrimeEstimates.ResidueVariableParts.DivisorsImageGtElim

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ZeroFreeHalfPlane.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PhaseMapZeroEvenPhaseData

variable {w : PairMemDomUpperData L} {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev topBound_3 (N : κ → ℕ) (rootsInProof : ℕ) : κ ⊕ Unit → ℕ := Sum.elim N fun _ => rootsInProof

instance instNeZeroTopBound (N : κ → ℕ) [∀ α, NeZero (N α)] (rootsInProof : ℕ) [NeZero rootsInProof] : ∀ γ, NeZero (topBound_3 N rootsInProof γ)
  | .inl α => inferInstanceAs (NeZero (N α))
  | .inr _ => inferInstanceAs (NeZero rootsInProof)

def liftInProof_4 {N : κ → ℕ} {rootsInProof : ℕ} (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (Z : MixedSampleSpace → expIdentity w.D rootsInProof) :
    ∀ γ, MixedSampleSpace → expIdentity w.D (topBound_3 N rootsInProof γ)
  | .inl α => Ls α
  | .inr _ => Z

def expIdentityTopBound (N : κ → ℕ) (rootsInProof : ℕ) : ((∀ α, expIdentity w.D (N α)) × expIdentity w.D rootsInProof) ≃ ∀ γ, expIdentity w.D (topBound_3 N rootsInProof γ) where
  toFun := fun q γ => match γ with
    | .inl α => q.1 α
    | .inr _ => q.2
  invFun := fun f => (fun α => f (.inl α), f (.inr ()))
  left_inv := fun _ => rfl
  right_inv := fun f => by
    funext γ
    cases γ <;> rfl

theorem liftGt_5 {N : κ → ℕ} [∀ α, NeZero (N α)] {rootsInProof : ℕ} [NeZero rootsInProof] {Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)}
    {Z : MixedSampleSpace → expIdentity w.D rootsInProof} (h : IsUniformLocal fun o => ((fun α => Ls α o), Z o)) : IsUniformLocal fun o γ => liftInProof_4 Ls Z γ o := by
  have h' := ExportDependsOnTheory.submoduleIndep h (expIdentityTopBound (w := w) N rootsInProof)
  convert h' using 2 with o
  funext γ
  cases γ <;> rfl

end PhaseMapZeroEvenPhaseData

theorem existsValuationSubringNeZero (hH : NeZeroMeasurableConditionCondition L) : ∃ c₂ : ℕ, ∀ c : ℕ, c₂ ≤ c →
    ∀ (cF : ℕ) (w : PairMemDomUpperData L) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition) (realInProof : ℝ) (σ : L ≃ₐ[ℚ] L) (p : valuationSubringInProof L) (κ : Type)
      [Fintype κ] [DecidableEq κ] (K : ValuationSubringLogBoundTEqTEqData w c cF sc g realInProof σ p κ) (α₀ : κ) (N N' : κ → ℕ) [∀ α, NeZero (N α)]
      [∀ α, NeZero (N' α)] (hN : K.U.IntegralIdentityLogCondition N)
      (hN' : K.U.IntegralIdentityLogCondition N'), (∀ α, K.CardLogCondition (N α)) → (∀ α, K.CardLogCondition (N' α)) → (∀ α, α ≠ α₀ → N' α = N α) →
    ∀ (Ls : ∀ α, MixedSampleSpace → expIdentity w.D (N α)) (submoduleExpIdentity_33 : ∀ α, MixedSampleSpace → expIdentity w.D (N' α)),
      (∀ α, α ≠ α₀ → HEq (submoduleExpIdentity_33 α) (Ls α)) →
    ∀ (rootsInProof : ℕ) [NeZero rootsInProof] (Z : MixedSampleSpace → expIdentity w.D rootsInProof), K.CardLogCondition rootsInProof → rootsInProof * K.Γ ≤ 2 * N α₀ →
      IsUniformLocal (fun o => ((fun α => Ls α o), Z o)) → IsUniformLocal (fun o α => submoduleExpIdentity_33 α o) →
    ∀ m : 𝓞 L, p.1.ι (σ • m) = 0 → Real.log (1 + NumberField.house (m : L)) ≤ sc.T ^ 2 →
      eventProbability (fun o => w.submoduleInProof_5 1 (submoduleExpIdentity_33 α₀) o ≠ w.submoduleInProof_5 1 (Ls α₀) o + m * w.submoduleInProof_5 1 Z o) ≤ sc.τ / 4 →
      dist (w.resInProof p (K.U.rationalPointEqOne N' hN' submoduleExpIdentity_33)) (w.resInProof p (K.U.rationalPointEqOne N hN Ls)) ≤ 2 * (4 * sc.T ^ (-9 : ℤ)) := by
  obtain ⟨c₂, hc₂, hR⟩ := divisorsImageBound_2 hH
  refine ⟨c₂, fun c hc cF w sc g realInProof σ p κ _ _ K α₀ N N' _ _ hN hN' hS hS' hNN' Ls submoduleExpIdentity_33 hBaseChangeIdentity_2 rootsInProof _ Z hLogLeZ reflInProof_9 hU hU'
    m hm houseInProof_8 hpr => ?_⟩
  let AlgebraicNumbersImpl : κ ⊕ Unit → ℕ := PhaseMapZeroEvenPhaseData.topBound_3 N rootsInProof
  let naturalInProof_60 : κ ⊕ Unit → ℕ := PhaseMapZeroEvenPhaseData.topBound_3 N' rootsInProof
  let X : ∀ γ, MixedSampleSpace → expIdentity w.D (AlgebraicNumbersImpl γ) := PhaseMapZeroEvenPhaseData.liftInProof_4 Ls Z
  let X' : ∀ γ, MixedSampleSpace → expIdentity w.D (naturalInProof_60 γ) := PhaseMapZeroEvenPhaseData.liftInProof_4 submoduleExpIdentity_33 Z
  let x : κ ⊕ Unit := .inl α₀
  let y : κ ⊕ Unit := .inr ()
  have hxy : x ≠ y := Sum.inl_ne_inr
  have hX : IsUniformLocal fun o γ => X γ o := PhaseMapZeroEvenPhaseData.liftGt_5 hU
  have hValueNonneg_33 : IsUniformLocal fun o α => Ls α o := ExportDependsOnTheory.submoduleSubmoduleHA (E := fun o α => Ls α o) (E' := Z) hU
  have hXLeExp : ∀ γ, IsUniformLocal (X γ) := (iffCardSubmoduleIndep.1 hX).1
  have hIndepIffIdentity : ∀ γ, IsUniformLocal (X' γ) := by
    rintro (α | _)
    · exact (iffCardSubmoduleIndep.1 hU').1 α
    · exact ExportDependsOnTheory.submoduleHASubmodule (E := fun o α => Ls α o) (E' := Z) hU
  have isOpenInProof_32 : (100 : ℝ) ≤ realInProof := K.hRealBound
  have coefficientNormInProof : 1 ≤ sc.T := by
    rw [K.T_eq]
    exact one_le_pow₀ (by linarith)
  have isPreconnectedInProof_12 : sc.T ^ c ≤ g.β := K.logBound.1.2.2.2.1
  have hAddBound_15 : 1 ≤ g.β := le_trans (one_le_pow₀ coefficientNormInProof) isPreconnectedInProof_12
  have hτ : 0 ≤ sc.τ / 4 := by
    have := le_trans (inv_pos.2 g.hValuePos).le K.logBound.1.1.2
    positivity
  have hQ : (AlgebraicNumbersImpl y : ℝ) * sc.T ^ c ≤ AlgebraicNumbersImpl x := by
    show (rootsInProof : ℝ) * sc.T ^ c ≤ N α₀
    have h3 : (100 : ℝ) ^ 3 ≤ realInProof ^ 3 := pow_le_pow_left₀ (by norm_num) isOpenInProof_32 3
    have hb2 : 1 ≤ g.β ^ 2 := one_le_pow₀ hAddBound_15
    have h2 : (2 : ℝ) ≤ g.β ^ 2 * realInProof ^ 3 := by nlinarith
    have hΓ : 2 * sc.T ^ c ≤ (K.Γ : ℝ) := by
      have e : (g.β * realInProof) ^ 3 = g.β * (g.β ^ 2 * realInProof ^ 3) := by ring
      have := K.hRealBound_2
      rw [e] at this
      nlinarith [g.hValuePos]
    have h := (Nat.cast_le (α := ℝ)).2 reflInProof_9
    push_cast at h
    nlinarith [Nat.cast_nonneg (α := ℝ) rootsInProof, pow_nonneg (le_trans zero_le_one coefficientNormInProof) c]
  have hν : (Fintype.card (κ ⊕ Unit) : ℝ) ≤ realInProof ^ 4 + 2 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    push_cast
    have := K.card
    have : realInProof ≤ realInProof ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have hK : K.MeasurableConditionAlgebraic AlgebraicNumbersImpl _ := ExtendApplyExtendApplyTheory_2.algebraicNumbersInl K AlgebraicNumbersImpl (by rintro (α | _); exacts [hS α, hLogLeZ])
  have hK' : K.MeasurableConditionAlgebraic naturalInProof_60 _ := ExtendApplyExtendApplyTheory_2.algebraicNumbersInl K naturalInProof_60 (by rintro (α | _); exacts [hS' α, hLogLeZ])
  obtain ⟨lo, hi, hlo, hLoLeHi_2, hhi, logHeightLeNum, hPowEqBy_7⟩ := TEqExtendApplyTheory.primeLeIcc K α₀
  obtain ⟨divisorsImage, numInProof_5⟩ := IsGaloisNeZeroTheory.existsDivisorsImageAlgebraicNumbers K K.hCFBound (by omega) hK hν hX hxy hQ σ le_rfl
    (le_mul_of_one_le_right g.hValuePos.le (one_le_pow₀ coefficientNormInProof)) (IsGaloisNeZeroTheory.ofApplySumLeSum hPowEqBy_7)
    (IsGaloisNeZeroTheory.matrixInProof_193 hPowEqBy_7 coefficientNormInProof hlo le_rfl (Or.inr rfl)) (IsGaloisNeZeroTheory.quantitativeInProof_11 hPowEqBy_7)
  have hIcoInclusion := IsGaloisNeZeroTheory.divisorsImageHne numInProof_5 hPowEqBy_7
  obtain ⟨C, hCf, carrierInProof_16, c₀, ul, gMemMvPolynomial, hcard, -, evalEvalInProof_14, hinj, hneg, logMax_18⟩ := TEqDecEqTheory.numberFieldDistinct K
  obtain ⟨D, hD, hF, -⟩ := hR c hc w sc g K.logBound _ _ _ _ _ divisorsImage {σ • m} (by simp) p lo hi hlo hLoLeHi_2 hhi hIcoInclusion C
    (by rw [← hcard]; exact logHeightLeNum) c₀ ul gMemMvPolynomial hcard evalEvalInProof_14 (by rw [numInProof_5.1]; exact hinj)
    (by rw [numInProof_5.1]; exact hneg) logMax_18
  subst hD
  obtain ⟨Λ, hΛ, -⟩ := K.good (κ ⊕ Unit) AlgebraicNumbersImpl Sum.inl Sum.inl_injective hN
  obtain ⟨Λ', hValueNonneg_27, -⟩ := K.good (κ ⊕ Unit) naturalInProof_60 Sum.inl Sum.inl_injective hN'
  have e₀ : Λ.mvPolynomialEqAeval X = K.U.rationalPointEqOne N hN Ls := hΛ X hValueNonneg_33
  have e₁ : Λ'.mvPolynomialEqAeval X' = K.U.rationalPointEqOne N' hN' submoduleExpIdentity_33 := hValueNonneg_27 X' hU'
  have hx := IsGaloisNeZeroTheory.divisorsImageGtElim K hK hX numInProof_5 Λ (X x) (hXLeExp x)
  rw [Function.update_eq_self] at hx
  have hx' := EqOfHeqHKTheory.divisorsImageGtElim_2 K hK hX numInProof_5 hK'
    (by rintro (α | _) h; exacts [hNN' α (fun e => h (by rw [e])), rfl]) Λ' X' hIndepIffIdentity
    (by rintro (α | _) h; exacts [hBaseChangeIdentity_2 α (fun e => h (by rw [e])), HEq.rfl])
  have hVn : ∀ o, D.divisorsImage.V none o = w.submoduleInProof_5 1 (Ls α₀) o := fun o => by
    show w.submoduleInProof_5 1 D.divisorsImage.X o = _
    rw [numInProof_5.2.2.1]
    rfl
  have hOneIdentity_21 : ∀ o, D.divisorsImage.V (some (.inr ())) o = w.submoduleInProof_5 1 Z o := fun o => by
    show w.submoduleInProof_5 1 (D.divisorsImage.U (.inr ())) o = _
    rw [numInProof_5.2.2.2.2.2.1]
    rfl
  have key := CurDistTriangleLeftTheory.distBound_24 D m (by rw [numInProof_5.1, hF]; exact Finset.mem_singleton_self _)
    (by rw [numInProof_5.1]; exact hm) houseInProof_8 (w.submoduleInProof_5 1 (X x)) (w.submoduleInProof_5 1 (X' x)) (by exact (hXLeExp x).1.comp fun q => lieLeNorm (w.linearIndependentMemSubmodule 1) q)
    (by exact (hIndepIffIdentity x).1.comp fun q => lieLeNorm (w.linearIndependentMemSubmodule 1) q)
    (by
      have hA : ∀ o, ¬ (w.submoduleInProof_5 1 (X x) o ≠ D.divisorsImage.V none o) := fun o h => h (by rw [hVn]; rfl)
      have h0 : eventProbability (fun o => w.submoduleInProof_5 1 (X x) o ≠ D.divisorsImage.V none o) = 0 := ExportDependsOnTheory.valueEqZero_26 hA
      rw [h0]
      exact hτ)
    (by
      refine le_trans (le_of_eq ?_) hpr
      congr 1
      funext o
      rw [hVn, hOneIdentity_21]
      rfl)
    _ _ hx hx'
  rw [e₀, e₁] at key
  exact key

end ZeroFreeHalfPlane.Field.QuantitativeImpl.FrobeniusPrimeWitnesses
