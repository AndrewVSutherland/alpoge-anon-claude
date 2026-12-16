import P.CurvesOverFunctionFields.AutomorphismAge.SchemeSetting
import P.CurvesOverFunctionFields.AdelicNormedSpaces.ValuationIdentityIdentity
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.AutomorphismAge

open Module Finset
open scoped NNReal Classical

namespace CoeZpowEqOfLeOfFinrankEqTheory

theorem powEqMul_6 (x : ℝ≥0) (m : ℤ) : logLeNatAbs (x ^ m) = m * logLeNatAbs x := by
  simp [logLeNatAbs, NNReal.coe_zpow, Real.log_zpow]

end CoeZpowEqOfLeOfFinrankEqTheory

theorem hspanLeRfl : CanonConditionSpanConditionCondition_2 := by
  intro hC hA hB L Ω F _ _ _ _ _ _ t hb hg C b r hr
  obtain ⟨submoduleSpanInProof_55, -, ⟨r', e, hspanImpl, hli, hinv, logHeightLeNum, -⟩, -, -⟩ := hB L Ω F t hb hg C 2 le_rfl
  have : FiniteDimensional Ω (C.X.R 2 0) := hC.ratFunc_5 Ω F _
  have hdegImpl : ((2 : ℤ) • C.X.K + 0 : EqnLocallyOpensToBaseData Ω F).asIdealEqP = 4 * (genusImpl Ω F : ℤ) - 4 := by
    rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, hC.ratFunc_7 Ω F C.X]; ring
  have hdim : finrank Ω (C.X.R 2 0) = r := by
    have h1 := hC.ratFunc_10 Ω F ((2 : ℤ) • C.X.K + 0) (by rw [hdegImpl]; omega)
    rw [hdegImpl] at h1
    show finrank Ω (pImpl Ω ((2 : ℤ) • C.X.K + 0)) = r
    omega
  have hr' : r' = r := by
    rw [← hdim, ← hspanImpl, finrank_span_eq_card hli, Fintype.card_fin]
  subst hr'
  obtain ⟨g, c, hCoeffLeN, hon⟩ := (hA.degree L Ω t hb F F F).algebraicIndependentGtIdeal C.N (C.ν 2) r' e b hli logHeightLeNum
    (by rw [hspanImpl]; exact submoduleSpanInProof_55.1 b)
  obtain ⟨hu, ⟨w, hNBound_6, valuationInProof_86⟩, -⟩ := (hA.mean L Ω t hb).valuationIdentity_2 C.N b
  have hw0 : w ≠ 0 := by rintro rfl; rw [map_zero, valueEqZero_57] at valuationInProof_86; linarith
  have hSubmoduleIdentity_11 : ∀ k, e k ∈ C.X.R 2 0 := fun k => hspanImpl ▸ Submodule.subset_span ⟨k, rfl⟩
  set S : Fin r' → F := fun i => ∑ k, g i k • e k with hS
  have hSmem : ∀ i, S i ∈ C.X.R 2 0 := fun i =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hSubmoduleIdentity_11 k)
  have hc0 : ∀ i, c i ≠ 0 := by
    intro i h
    have h1 := hon.apply i
    rw [h, zero_smul, hon.toFunEqZero] at h1
    exact zero_ne_one h1
  set n : Fin r' → ℤ := fun i => ⌊logLeNatAbs (b.1 (c i)) / b.mvPolynomialIdentity C.N⌋ with hn
  have hcs : ∀ i, (c i * w ^ (-n i)) • (w ^ n i • S i) = c i • S i := fun i => by
    rw [smul_smul, mul_assoc, ← zpow_add₀ hw0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨fun i => (w ^ n i) • S i, fun i => c i * w ^ (-n i), ?_, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (hSmem i)
    · have hLinearIndependentIdentity_2 := hon.linearIndependentGtPow
      have hle : Submodule.span Ω (Set.range fun i => c i • S i) ≤ C.X.R 2 0 := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact Submodule.smul_mem _ _ (hSmem i)
      have heq := Submodule.eq_of_le_of_finrank_eq hle
        (by rw [finrank_span_eq_card hLinearIndependentIdentity_2, Fintype.card_fin, hdim])
      rw [← heq, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      show c i • S i ∈ _
      rw [← hcs i]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro γ i
    have hfix : ∀ a ∈ C.N.1, γ a = a := fun a ha => γ.commutes ⟨a, ha⟩
    have hLogEqS : ∀ (a : Ω) (f : F), C.ρ γ (a • f) = γ a • C.ρ γ f := fun a f => by
      rw [Algebra.smul_def, map_mul, C.heightConjectureIffRoot, ← Algebra.smul_def]
    show C.ρ γ (w ^ n i • ∑ k, g i k • e k) = w ^ n i • ∑ k, g i k • e k
    rw [hLogEqS, map_zpow₀, hfix w hNBound_6, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hLogEqS, hfix _ (hCoeffLeN i k), hinv γ k]
  · have h3 : (fun i => (c i * w ^ (-n i)) • (w ^ n i • S i)) = fun i => c i • S i := funext hcs
    rw [h3]; exact hon
  · intro i
    have hbc : b.1 (c i) ≠ 0 := (Valuation.ne_zero_iff _).2 (hc0 i)
    have hbw : b.1 w ≠ 0 := (Valuation.ne_zero_iff _).2 hw0
    rw [map_mul, map_zpow₀, mulBoundInProof_5 hbc (zpow_ne_zero _ hbw), CoeZpowEqOfLeOfFinrankEqTheory.powEqMul_6, valuationInProof_86]
    have h1 := Int.floor_le (logLeNatAbs (b.1 (c i)) / b.mvPolynomialIdentity C.N)
    have h2 := Int.lt_floor_add_one (logLeNatAbs (b.1 (c i)) / b.mvPolynomialIdentity C.N)
    rw [le_div_iff₀ hu] at h1
    rw [div_lt_iff₀ hu] at h2
    simp only [hn]
    push_cast
    constructor <;> nlinarith

end Arithmetic.FunctionFieldCurves.AutomorphismAge
