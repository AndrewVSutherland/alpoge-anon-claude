import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.RepartitionDuality.ValuationIdentityDistinct

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair

open Module

namespace Sup'ConstExistsMemEqSupTheory

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]

omit [IrreducibleSubmoduleCondition k F] in
theorem degreeNonneg {D : EqnLocallyOpensToBaseData k F} (h : 0 ≤ D) : 0 ≤ D.asIdealEqP := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP Finsupp.sum
  exact Finset.sum_nonneg fun P _ => Finsupp.le_def.mp h P

omit [IrreducibleSubmoduleCondition k F] in
theorem finsuppEqMul (P : PlaceImpl k F) : EqnLocallyOpensToBaseData.asIdealEqP (Finsupp.single P (1 : ℤ) : EqnLocallyOpensToBaseData k F) = 1 := by
  unfold EqnLocallyOpensToBaseData.asIdealEqP
  exact Finsupp.sum_single_index rfl

theorem isAlgebraicGt {D : EqnLocallyOpensToBaseData k F} (hD : 0 ≤ D) :
    ∀ n : ℕ, (n : ℤ) ≤ D.asIdealEqP → ∃ D' : EqnLocallyOpensToBaseData k F, 0 ≤ D' ∧ D' ≤ D ∧ D'.asIdealEqP = n := by
  classical
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, le_rfl, hD, by simp [EqnLocallyOpensToBaseData.asIdealEqP]⟩
  | succ n ih =>
    intro hn
    push_cast at hn
    obtain ⟨D', h0, hle, hdegImpl⟩ := ih (by omega)
    obtain ⟨P, hP⟩ : ∃ P, D' P < D P := by
      by_contra hc
      simp only [not_exists, not_lt] at hc
      have hEqImpl : D' = D := le_antisymm hle (Finsupp.le_def.mpr hc)
      rw [hEqImpl] at hdegImpl
      omega
    refine ⟨D' + Finsupp.single P 1, ?_, ?_, ?_⟩
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp h0 Q
      simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_zero, Pi.zero_apply] at h1 ⊢
      rw [Finsupp.single_apply]
      split_ifs <;> omega
    · rw [Finsupp.le_def]
      intro Q
      have h1 := Finsupp.le_def.mp hle Q
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [Finsupp.single_apply]
      split_ifs with h
      · subst h
        omega
      · omega
    · rw [EqnLocallyOpensToBaseData.mLeAdd, hdegImpl, finsuppEqMul]
      push_cast
      ring

end Sup'ConstExistsMemEqSupTheory

open Sup'ConstExistsMemEqSupTheory in
theorem finiteDimensionalSubmodule_2 : TowerConstantsCondition_4 := by
  intro hL k F _ _ _ _ X U c hU hdim hc
  have : FiniteDimensional k (X.R 2 0) := hL.ratFunc_5 k F _
  have : FiniteDimensional k U := Submodule.finiteDimensional_of_le hU
  have hpos : 0 < finrank k U := by omega
  let b : Fin (finrank k U) → F := fun i => (Module.finBasis k U i : F)
  have hb0Impl : ∀ i, b i ≠ 0 := fun i h =>
    (Module.finBasis k U).ne_zero i (Subtype.ext (by simpa [b] using h))
  have hbUImpl : ∀ i, b i ∈ U := fun i => (Module.finBasis k U i).2
  have hNeInProof : (Finset.univ : Finset (Fin (finrank k U))).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
  let φ : PlaceImpl k F → ℤ := fun P => Finset.univ.sup' hNeInProof fun i => -P.valuationIdentity (b i)
  have hφ : (Function.support φ).Finite := by
    refine (Set.finite_iUnion fun i => hL.ratFunc_4 k F (b i) (hb0Impl i)).subset ?_
    intro P hP
    simp only [Set.mem_iUnion]
    by_contra hallImpl
    have hAlgebraMapEqBy_5 : ∀ i, P.valuationIdentity (b i) = 0 := fun i => by
      by_contra h
      exact hallImpl ⟨i, h⟩
    apply hP
    simp only [φ, hAlgebraMapEqBy_5, neg_zero, Finset.sup'_const]
  let E : EqnLocallyOpensToBaseData k F := EqnLocallyOpensToBaseData.wittVector_11 φ
  have hE : ∀ P, E P = φ P := EqnLocallyOpensToBaseData.wittVectorIdentity_3 φ hφ
  have hgeImpl : ∀ P i, -P.valuationIdentity (b i) ≤ E P := fun P i => by
    rw [hE]
    exact Finset.le_sup' (fun i => -P.valuationIdentity (b i)) (Finset.mem_univ i)
  have regularOnAlgebraMap_2 : ∀ P, ∃ i, E P = -P.valuationIdentity (b i) := fun P => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' hNeInProof fun i => -P.valuationIdentity (b i)
    exact ⟨i, (hE P).trans hi⟩
  have hLeDef : ∀ i, b i ∈ pImpl k E := fun i => by
    rw [hL.placeCondition]
    intro P
    exact Or.inr (by have := hgeImpl P i; omega)
  have hByIdentity_471 : U ≤ pImpl k E := by
    intro u hu
    have h' := congrArg Subtype.val ((Module.finBasis k U).sum_repr ⟨u, hu⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    rw [← h']
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hLeDef i)
  have hByIdentity_658 : E ≤ (2 : ℤ) • X.K := by
    rw [Finsupp.le_def]
    intro P
    obtain ⟨i, hi⟩ := regularOnAlgebraMap_2 P
    have hm : b i ∈ pImpl k ((2 : ℤ) • X.K + 0) := hU (hbUImpl i)
    have h1 := (((hL.placeCondition k F _ _).mp hm) P).resolve_left (hb0Impl i)
    simp only [add_zero] at h1
    omega
  have hAlgebraMapIdentity_33 : ((2 : ℤ) • X.K).asIdealEqP = 4 * (genusImpl k F : ℤ) - 4 := by
    rw [EqnLocallyOpensToBaseData.minpolyLeNatDegree, hL.ratFunc_7 k F X]
    ring
  have hD0 : 0 ≤ (2 : ℤ) • X.K - E := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hByIdentity_658 P
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply]
    omega
  have hSupportIdentity_2 : E.asIdealEqP ≤ 4 * (genusImpl k F : ℤ) - 4 := by
    have := degreeNonneg hD0
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hAlgebraMapIdentity_33] at this
    omega
  refine ⟨E, ⟨hByIdentity_471, fun P => ?_⟩, ?_, hSupportIdentity_2⟩
  · obtain ⟨i, hi⟩ := regularOnAlgebraMap_2 P
    exact ⟨b i, hbUImpl i, hb0Impl i, by omega⟩
  by_contra hlt
  obtain ⟨D, h0, hle, hdegImpl⟩ := isAlgebraicGt hD0 (c + 1) (by
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hAlgebraMapIdentity_33]
    push_cast
    omega)
  have arithmeticEffectiveForm_61 : E ≤ (2 : ℤ) • X.K - D := by
    rw [Finsupp.le_def]
    intro P
    have := Finsupp.le_def.mp hle P
    simp only [Finsupp.coe_sub, Pi.sub_apply] at this ⊢
    omega
  have topInProof_66 : U ≤ pImpl k ((2 : ℤ) • X.K - D) := hByIdentity_471.trans (withZeroExpLeExpLe hL.placeCondition arithmeticEffectiveForm_61)
  have hNatDegreeIdentity_17 : ((2 : ℤ) • X.K - D).asIdealEqP = 4 * (genusImpl k F : ℤ) - 4 - (c + 1) := by
    rw [EqnLocallyOpensToBaseData.aevalLeTotalDegree, hAlgebraMapIdentity_33, hdegImpl]
    push_cast
    ring
  have hderivLift := hL.ratFunc_10 k F ((2 : ℤ) • X.K - D) (by rw [hNatDegreeIdentity_17]; omega)
  have : FiniteDimensional k (pImpl k ((2 : ℤ) • X.K - D)) := hL.ratFunc_5 k F _
  have hmono := Submodule.finrank_mono topInProof_66
  rw [hNatDegreeIdentity_17] at hderivLift
  have : (finrank k U : ℤ) ≤ finrank k (pImpl k ((2 : ℤ) • X.K - D)) := by exact_mod_cast hmono
  omega

end Arithmetic.FunctionFieldCurves.Pair
