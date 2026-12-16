module
public import P.ResidueGeometry.FiltrationSystems.ChainClear
public import P.ResidueGeometry.FiltrationSystems.CommConstSmul

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open RadialMetricAction ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {M : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} {ζ : subringInProof_5 p m → M.F}
  {A A' N N' : subringInProof_5 p m}

namespace SubfieldSubringMassModulesData
variable (h : SubfieldSubringMassModulesData m κ ζ)
include h

theorem topInProof (hA : ModulesCondition A) (hA' : ModulesCondition A') (c : IsCompl A A') : L2Filtration.IsOpposite (ζ A) (ζ A') :=
  (h.mod A A' hA hA').trans (by rw [c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, boxEqTop])

theorem comapBound (hA : A.FG) (hA' : AtTopCondition_4 A') (c : IsCompl A A') (hN : ModulesCondition N)
    (e : N = N ⊓ A ⊔ N ⊓ A') : L2Filtration.PairingsCancelOnSteps (ζ A) (ζ A') (ζ N) := by
  refine ((h.topInProof (.inl hA) (.inr hA') c).sEqStep _).2 ?_
  obtain ⟨hBotIdentity_7, hBotIdentity_8⟩ := botIdentity_23 c e
  rcases hN with fg | cof
  · rw [h.hMatrixEqBot N A fg hA, h.matrixEqMul_10 N A' fg hA', hBotIdentity_7, add_neg_cancel]
  · rw [matrixIdentity, h.matrixEqMul_10 A N hA cof, h.matrixEqTop N A' cof hA', hBotIdentity_8, neg_add_cancel]

theorem comapBoundHA (hA : A.FG) (hA' : AtTopCondition_4 A') (c : IsCompl A A') (hN : ModulesCondition N)
    (e : N ≤ A ∨ N ≤ A') : L2Filtration.PairingsCancelOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.comapBound hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e =>
    le_sup_of_le_right (le_inf le_rfl e)

theorem comapBoundHA_2 (hA : A.FG) (hA' : AtTopCondition_4 A') (c : IsCompl A A') (hN : ModulesCondition N)
    (e : A ≤ N ∨ A' ≤ N) : L2Filtration.PairingsCancelOnSteps (ζ A) (ζ A') (ζ N) := by
  refine h.comapBound hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases e with e | e
  · nth_rw 1 [← top_inf_eq N, ← c.sup_eq_top, sup_inf_assoc_of_le A' e, inf_comm A']
    exact sup_le_sup_right (le_inf e le_rfl) _
  · nth_rw 1 [← top_inf_eq N, ← c.symm.sup_eq_top, sup_inf_assoc_of_le A e, inf_comm A, sup_comm]
    exact sup_le_sup_left (le_inf e le_rfl) _

theorem modHNEq (hN : ModulesCondition N) (hN' : ModulesCondition N') (e : Disjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, boxEqTop]

theorem modHNEq_2 (hN : ModulesCondition N) (hN' : ModulesCondition N') (e : Codisjoint N N') :
    ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, xIdentity]

theorem powEqBot (hN : N.FG) : radius (ζ N) ^ 2 = κ * logbToAddSubgroup N ⊥ := by
  rw [← matrixEqPow, h.hMatrixEqBot N N hN hN, inf_idem]

theorem spanGt_3 (g : stableGLModPow p m) :
    L2Filtration.TopComapBoundConstData (fun l => ζ (.span _ {ResidueGeometry.column g l})) fun l => ζ (hyp g l) := by
  have fg (l) := Submodule.fg_span_singleton (R := ZMod (p ^ (m + 1))) (ResidueGeometry.column g l)
  have le {i j} (ne : j ≠ i) : (Submodule.span _ {ResidueGeometry.column g j} : subringInProof_5 p m) ≤ hyp g i :=
    Submodule.span_mono (Set.singleton_subset_iff.2 ⟨_, ne, rfl⟩)
  refine ⟨fun l => h.topInProof (.inl (fg l)) (.inr (filterUpwardsEventuallyNeAtTop g l)) (isComplSpan g l), fun i j => ⟨
    h.comapBoundHA (fg i) (filterUpwardsEventuallyNeAtTop g i) (isComplSpan g i) (.inl (fg j))
      ((eq_or_ne j i).imp (fun e : j = i => e ▸ le_rfl) le),
    h.comapBoundHA_2 (fg i) (filterUpwardsEventuallyNeAtTop g i) (isComplSpan g i) (.inr (filterUpwardsEventuallyNeAtTop g j))
      ((ne_or_eq i j).imp le fun e : i = j => e ▸ le_rfl)⟩⟩

end SubfieldSubringMassModulesData

namespace SubfieldSubringFlatModulesData
variable (h : SubfieldSubringFlatModulesData m κ ζ)
include h

theorem normalGen (hN : ModulesCondition N) : SubMatrixLowRelEqCases (ζ N) := by
  obtain ⟨g, split⟩ := hN.fEqCoeff
  exact h.normal g _ (.gen ⟨N, split, rfl⟩)

theorem subInProof_2 (hN : ModulesCondition N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).rankMeasure {a} = 0 :=
  (h.normalGen hN).subInProof_2 h0 a

end SubfieldSubringFlatModulesData

end ArithmeticProofFramework.PrimePowerModules
