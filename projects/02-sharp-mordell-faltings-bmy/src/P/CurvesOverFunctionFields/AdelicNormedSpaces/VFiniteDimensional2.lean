import P.CurvesOverFunctionFields.AdelicNormedSpaces.CommonInterLevelVData
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

namespace Arithmetic.FunctionFieldCurves

open Module
open scoped NNReal

namespace VSpanOfFiniteTheory

theorem integralIdentityEqOne {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν : V → ℝ≥0) {r : ℕ}
    (e : Fin r → V) (hr : r = 0) : integralIdentity Ω ν e = 1 := by
  subst hr
  simp [integralIdentity]

theorem dropEqZero_2 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] (ν ν' : V → ℝ≥0) :
    drop ν ν' (⊥ : Submodule Ω V) = 0 := by
  unfold drop
  rw [integralIdentityEqOne ν _ (finrank_bot Ω V), integralIdentityEqOne ν' _ (finrank_bot Ω V), sub_self]

theorem maxLeRange_4 (hN : ValuationCondition_14) {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [AddCommGroup V'] [Module Ω V'] (b : Valuation Ω ℝ≥0) (ν : V → ℝ≥0) (ν' : V' → ℝ≥0)
    (f : V →ₗ[Ω] V') (W : Submodule Ω V) (φ : ℝ≥0) (hW : PeriodPairMatrixPrimData b ν W) (hW' : PeriodPairMatrixPrimData b ν' (W.map f))
    (hφ : 0 < φ) (hle : ∀ v ∈ W, ν' (f v) ≤ φ * ν v) :
    logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal ν f W) (algebraMapIdentity (W.map f))) + finrank Ω (W.map f) * logLeNatAbs φ ≤
      logLeNatAbs (integralIdentity Ω ν' (algebraMapIdentity (W.map f))) := by
  obtain ⟨hq, hex⟩ := (hN Ω V V' b).realInProof_16 ν f W hW
  have key : ∀ y ∈ W.map f, φ⁻¹ * ν' y ≤ adjoinRootMaximalIdeal ν f W y := by
    intro y hy
    obtain ⟨v, hvImpl, rfl, polynomialAeval_26⟩ := hex y hy
    rw [← polynomialAeval_26, inv_mul_le_iff₀ hφ]
    exact hle v hvImpl
  have h := (hN Ω V' V' b).hValuePos_19 (adjoinRootMaximalIdeal ν f W) ν' (W.map f) ⊥ φ⁻¹ hq hW' bot_le (inv_pos.mpr hφ) key
  rw [dropEqZero_2, finrank_bot, logInvEq] at h
  simp only [drop] at h
  push_cast at h
  linarith

end VSpanOfFiniteTheory

open VSpanOfFiniteTheory in
theorem vFiniteDimensional_4 : ValuationConditionVSubmodule := by
  intro hN hM _ hB hQ L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' f W φ hν hν' hφ hasCompactSupportInProof_6 hle
  have hML := hM L Ω t hb
  obtain ⟨hμ, hExpIdentity_29⟩ := hQ L Ω t hb V V' V'' ν f W hν
  have hfin : FiniteDimensional Ω (W.map f) := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, hspImpl⟩ := linearIndependentEqW (W.map f)
  have arithmeticEffectiveForm_60 : SubmoduleSpanCondition_2 (fun b => adjoinRootMaximalIdeal (ν b) f W) (Submodule.span Ω (Set.range (algebraMapIdentity (W.map f)))) := by
    rw [hspImpl]; exact hμ
  have hSubmoduleEqBy_37 : SubmoduleSpanCondition_2 ν' (Submodule.span Ω (Set.range (algebraMapIdentity (W.map f)))) := by
    rw [hspImpl]; exact hν'
  have h1 := (hB L Ω t hb V' V' V'' (fun b => adjoinRootMaximalIdeal (ν b) f W) _ _ arithmeticEffectiveForm_60 hi).1
  have h2 := (hB L Ω t hb V' V' V'' ν' _ _ hSubmoduleEqBy_37 hi).1
  have hnPImpl : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t => (finrank Ω (W.map f) : ℝ) * logLeNatAbs (φ b) :=
    SubmoduleColIdentityCondition.map₂ hML.both (fun x _ => (finrank Ω (W.map f) : ℝ) * x) (by simp) hasCompactSupportInProof_6 hasCompactSupportInProof_6
  have hsum : SubmoduleColIdentityCondition fun b : FieldPointAbsoluteValueStrictData L t =>
      logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal (ν b) f W) (algebraMapIdentity (W.map f))) + (finrank Ω (W.map f) : ℝ) * logLeNatAbs (φ b) :=
    SubmoduleColIdentityCondition.map₂ hML.both (fun x y => x + y) (by simp) h1 hnPImpl
  have hmono := hML.vInProof.mono hML.both hsum h2 fun b =>
    maxLeRange_4 hN b.1 (ν b) (ν' b) f W (φ b) (hν.1 b) (hν'.1 b) (hφ b) (hle b)
  have haddImpl := hML.vInProof.add _ _ h1 hnPImpl
  have hsmImpl := hML.vInProof.smul (finrank Ω (W.map f) : ℝ) _ hasCompactSupportInProof_6
  rw [← hExpIdentity_29]
  unfold integralIdentity_2
  have e1 : (eNNRealLeBall fun b : FieldPointAbsoluteValueStrictData L t =>
      logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal (ν b) f W) (algebraMapIdentity (W.map f))) + (finrank Ω (W.map f) : ℝ) * logLeNatAbs (φ b)) =
      eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (integralIdentity Ω (adjoinRootMaximalIdeal (ν b) f W) (algebraMapIdentity (W.map f)))) +
        (finrank Ω (W.map f) : ℝ) * eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (φ b)) := by
    rw [← hsmImpl]
    exact haddImpl
  linarith

end Arithmetic.FunctionFieldCurves
