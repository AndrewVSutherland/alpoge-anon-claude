import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

namespace Arithmetic.MilnorWood.TranspositionSystems
open Arithmetic.MilnorWood.Order

theorem colInProof : ArithmeticCondition_430 := by
  intro hW hC pderivInProof_11 d V _ _ ε φ col hφ hb
  have hVIdentity : ∀ v g, subalgebraMatrixInl ε v (φ g) = subalgebraMatrixInl ε v g := fun v g => (hφ.2 v g).1
  have hmul : ∀ v g h, endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h :=
    fun v g h => (((hW d V ε v).2.2.2.2 g).1 h).2
  have honeImpl : ∀ v, endInProof_2 ε v 1 = 1 := fun v => (hW d V ε v).2.2.1
  have hgen : ∀ i v, endInProof_2 ε v (φ (gen i)) = endInProof_2 ε v (gen i) := by
    intro i v
    have hmem : gen i ∈ intermediateFieldGt (elimEqMatrix col i) := Subgroup.subset_closure ⟨i, by simp [elimEqMatrix], rfl⟩
    have hnot : ¬subalgebraMvPolynomial ε (elimEqMatrix col i) v (gen i) := fun hoff =>
      ((pderivInProof_11 d V ε (elimEqMatrix col i) v).2 (gen i) hmem hoff).1 ((hb i).2 v)
    simp only [subalgebraMvPolynomial, not_forall, not_not] at hnot
    obtain ⟨n, hn⟩ := hnot
    have key := ((((hC d V ε).2.1 φ ε hφ).2.2 v (gen i)).1 (cardLeAdd (elimEqMatrix col i) ^ n)).mpr hn
    rw [key, map_zpow, (hb i).1, hn]
  intro v g
  have hg : g ∈ Subgroup.closure (Set.range (gen (d := d + 2))) := by
    rw [show Set.range (gen (d := d + 2)) = Set.range PresentedGroup.of from rfl,
      PresentedGroup.closure_range_of]
    exact Subgroup.mem_top g
  revert v
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hgen i
  | one => intro v; rw [map_one]
  | mul a b _ _ ha hb' =>
    intro v
    rw [map_mul, hmul, hmul, ha, hVIdentity, hb']
  | inv a _ ha =>
    intro v
    have e1 : endInProof_2 ε v (φ a⁻¹) * endInProof_2 ε (subalgebraMatrixInl ε v a⁻¹) a = 1 := by
      rw [← ha, ← hVIdentity v a⁻¹, ← hmul, ← map_mul, inv_mul_cancel, map_one, honeImpl]
    have e2 : endInProof_2 ε v a⁻¹ * endInProof_2 ε (subalgebraMatrixInl ε v a⁻¹) a = 1 := by
      rw [← hmul, inv_mul_cancel, honeImpl]
    rw [eq_inv_of_mul_eq_one_left e1, eq_inv_of_mul_eq_one_left e2]

end Arithmetic.MilnorWood.TranspositionSystems
