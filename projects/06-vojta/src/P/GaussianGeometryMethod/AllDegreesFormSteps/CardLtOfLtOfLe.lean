import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.GaussianGeometryMethod.AllDegreesFormSteps.VarArithmetic
import P.AbcPolynomialMethod.AtomRules.RuleUnfold

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 oneBound_17)

namespace OrderReductionHypothesesDepCondition

private theorem sumBound_81 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sumBound_81 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private def encodeBound {α : Type} : submoduleInProof_6 α → List α
  | .atom a => [a]
  | .sup x y => encodeBound x ++ encodeBound y
  | .inf x y => encodeBound x ++ encodeBound y

private theorem encodeBoundIdentity_3 {α : Type} (x : submoduleInProof_6 α) : (encodeBound x).length = subalgebraMvPolynomial_2 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [encodeBound, subalgebraMvPolynomial_2, ih, ih']
  | inf x y ih ih' => simp [encodeBound, subalgebraMvPolynomial_2, ih, ih']

private theorem encodeBoundForAllData {α : Type} (q : α → Prop) (x : submoduleInProof_6 α) :
    (∀ a ∈ encodeBound x, q a) → x.ForAllDataInProof q := by
  induction x with
  | atom a => intro h; exact h a (by simp [encodeBound])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBound, ha]),
      ih' fun a ha => h a (by simp [encodeBound, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBound, ha]),
      ih' fun a ha => h a (by simp [encodeBound, ha])⟩

end OrderReductionHypothesesDepCondition

open OrderReductionHypothesesDepCondition in
theorem cardLtOfLtOfLe : DepConditionLiouvilleCondition_9 := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeIntermediateField : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hLogIdentity_18 : T.k ≤ K.Q := h.k.trans hMLeIntermediateField
  have hOneBound_44 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum :=
          sumBound_81 _ _ fun r _ => oneBound_17 _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have hWordsIdentity := (E.RuleSystemTransfer.varArithmetic.uniformMordellCountSharpEqRoot T s m h).2.1
  set equivFinInProof_2 : List T.V := ((E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).flatMap fun x => (encodeBound x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hEquivFinIff
  have hlen : equivFinInProof_2.length ≤ K.Q := by
    have h1 : ((E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).flatMap fun x => (encodeBound x).map fun i => i.y.1).length ≤
        35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map fun x => ((encodeBound x).map fun i => i.y.1).length).sum
          = ((E.AtomRulesTheory.uniformMordellCountSharpEqRoot T s).map subalgebraMvPolynomial_2).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, encodeBoundIdentity_3]
        _ ≤ 35 * m ^ 3 := hWordsIdentity
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hEquivFinIff, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans hMLeIntermediateField, fun r hr => ?_,
    equivFinInProof_2, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (Arithmetic.G.FamElimInrDepNilData T.dep) ≤ Fintype.card T.ι * T.n :=
          E.AtomRulesTheory.cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact hOneBound_44.trans hMLeIntermediateField
  · have hrule := h.wf.rule r hr
    have hK := hrule.2.1
    unfold Arithmetic.SubmoduleAtomRulesData.K at hK
    rw [submoduleInProof_6.forAllData] at hK
    have hc : (Arithmetic.IhCases.c r.ω r.γ : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k := ((submoduleInProof_6.atomIff _ _).1 hK.1).1
    have hS : (Arithmetic.IhCases.t r.z r.T r.θ : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k := by
      have h1 := hrule.1
      unfold Arithmetic.SubmoduleAtomRulesData.S at h1
      exact (submoduleInProof_6.atomIff _ _).1 h1
    simp only [Arithmetic.IhCases.SubringLamCondition] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBound := hrule.2.2 f hf
    have ht : (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SubringLamCondition T.k :=
      (E.AtomRulesTheory.ruleUnfold T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic.IhCases.SubringLamCondition] at ht
    have hN : 0 < s.N := s.valuePos_7
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLogIdentity_18
      linarith [hS.2.1, ht.2.2]
    refine ⟨hOverBound.1, mul_nonneg hOverBound.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hOverBound.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine encodeBoundForAllData _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
