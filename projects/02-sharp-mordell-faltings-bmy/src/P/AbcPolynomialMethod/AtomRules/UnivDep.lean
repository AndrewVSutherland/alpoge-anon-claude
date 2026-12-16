import P.AbcPolynomialMethod.AtomRules.ArithmeticCondition

noncomputable section
namespace Arithmetic.E.AtomRulesTheory.filterInProof
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 UltrafilterTendstoAtTopRepData)

theorem depInProof_119 (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏) :
    (G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries T.dep s (V := Pt T)).eval val ≤ (G.UltrafilterTendstoAtTopRepData.M T.dep s (V := Pt T)).eval val := by
  rw [G.UltrafilterTendstoAtTopRepData.idealMvPowerSeries, submoduleInProof_6.evalIdentity_20]
  exact inf_le_left

theorem depBound_26 (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏)
    (a : Arithmetic.IhCases T.ι (Pt T)) :
    (G.UltrafilterTendstoAtTopRepData.S T.dep s a).eval val ≤ (G.UltrafilterTendstoAtTopRepData.M T.dep s (V := Pt T)).eval val := by
  cases a <;>
  · rw [G.UltrafilterTendstoAtTopRepData.S, submoduleInProof_6.evalIdentity_23, submoduleInProof_6.evalIdentity_20]
    exact sup_le inf_le_left (depInProof_119 T s val)

theorem submoduleEvalIdentity : ArithmeticLatticeCondition_3 := by
  intro T s 𝔏 _ val b x
  rw [up, submoduleInProof_6.evalIdentity_8]
  induction x with
  | atom a => exact depBound_26 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih

theorem depInProof_97 (T : Arithmetic.FinDecDepRulesData) (s : UltrafilterTendstoAtTopRepData) {𝔏 : Type} [Lattice 𝔏] (val : RelativeInequalityAt T → 𝔏)
    (β : G.FamElimInrDepNilData T.dep) :
    (G.UltrafilterTendstoAtTopRepData.depInProof_7 T.dep s β (V := Pt T)).eval val ≤ val ⟨(0 : Pt T), 0, Pi.single β 1, 0⟩ := by
  rw [G.UltrafilterTendstoAtTopRepData.depInProof_7, submoduleInProof_6.evalIdentity_20, submoduleInProof_6.atomIdentity, submoduleInProof_6.atomIdentity]
  exact inf_le_right

theorem univDep : ArithmeticLatticeCondition := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.FamElimInrDepNilData T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.UltrafilterTendstoAtTopRepData.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (submoduleInProof_6.submoduleIffEval_2 val).1
      (le_refl ((submoduleInProof_6.submoduleInProof_118 (G.UltrafilterTendstoAtTopRepData.depInProof_7 T.dep s β₀ (V := Pt T)) (l.map (G.UltrafilterTendstoAtTopRepData.depInProof_7 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (depInProof_97 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (depInProof_97 T s val _)

end Arithmetic.E.AtomRulesTheory.filterInProof
