import P.CurvesOverFunctionFields.AdelicNormedSpaces.CutOutInWeight
import P.CurvesOverFunctionFields.AdelicNormedSpaces.DropFinBasis

noncomputable section

namespace Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory

open Module
open scoped NNReal

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {b : Valuation Ω ℝ≥0} {r : ℕ}

theorem univIdentity_26 {m n : ℕ} (g : Fin (m + n) → ℝ≥0) :
    Finset.univ.sup g = (Finset.univ.sup fun i => g (Fin.castAdd n i)) ⊔
      Finset.univ.sup fun i => g (Fin.natAdd m i) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => g (Fin.castAdd n i)) (Finset.mem_univ i))
    | right i => exact le_sup_of_le_right (Finset.le_sup (f := fun i => g (Fin.natAdd m i)) (Finset.mem_univ i))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))

def botTop (f : Fin r → V) (f' : Fin r → V') (w : Ω) : Fin (r + r) → V × V' :=
  Fin.append (fun i => (f i, f' i)) fun i => (w • f i, 0)

def appendInProof_4 (f : Fin r → V) (f' : Fin r → V') : Fin (r + r) → V × V' :=
  Fin.append (fun i => ((0 : V), f' i)) fun i => (f i, 0)

theorem botTopEqCastAdd (f : Fin r → V) (f' : Fin r → V') (w : Ω) (c : Fin (r + r) → Ω) :
    ∑ k, c k • botTop f f' w k =
      (∑ i, (c (Fin.castAdd r i) + c (Fin.natAdd r i) * w) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [botTop, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum, add_smul, mul_smul, Finset.sum_add_distrib]
  · simp [Prod.snd_sum]

theorem appendEqNatAdd (f : Fin r → V) (f' : Fin r → V') (c : Fin (r + r) → Ω) :
    ∑ k, c k • appendInProof_4 f f' k = (∑ i, c (Fin.natAdd r i) • f i, ∑ i, c (Fin.castAdd r i) • f' i) := by
  rw [Fin.sum_univ_add]
  simp only [appendInProof_4, Fin.append_left, Fin.append_right]
  ext
  · simp [Prod.fst_sum]
  · simp [Prod.snd_sum]

theorem appendGt_3 {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    (hf : UnivSupCondition b ν f) (hf' : UnivSupCondition b ν' f') :
    UnivSupCondition b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (appendInProof_4 f f') := by
  intro c
  simp only [appendEqNatAdd]
  rw [hf, hf', univIdentity_26 (fun k => b (c k)), sup_comm]

theorem sumEqAppend (f : Fin r → V) (f' : Fin r → V') {w : Ω} (hw0 : w ≠ 0) (a x : Fin r → Ω) :
    ((∑ i, a i • f i, ∑ i, x i • f' i) : V × V') =
      ∑ k, Fin.append x (fun i => (a i - x i) / w) k • botTop f f' w k := by
  rw [botTopEqCastAdd]
  simp only [Fin.append_left, Fin.append_right]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [div_mul_cancel₀ _ hw0, add_sub_cancel]

theorem linearIndependentBotTop {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {f : Fin r → V} {f' : Fin r → V'}
    {w : Ω} (hf : UnivSupCondition b ν f) (hf' : UnivSupCondition b ν' f') (hw0 : w ≠ 0) :
    LinearIndependent Ω (botTop f f' w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [botTopEqCastAdd, Prod.mk_eq_zero] at hc
  have hx := Fintype.linearIndependent_iff.mp hf'.linearIndependentGtPow _ hc.2
  have hy := Fintype.linearIndependent_iff.mp hf.linearIndependentGtPow _ hc.1
  intro k
  induction k using Fin.addCases with
  | left i => exact hx i
  | right i =>
    have := hy i
    rw [hx i, zero_add] at this
    exact (mul_eq_zero.mp this).resolve_right hw0

end Arithmetic.FunctionFieldCurves.Pair.PairAppendRightTheory
