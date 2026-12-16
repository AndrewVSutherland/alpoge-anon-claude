import P.GaussianGeometryMethod.DependencyMatrices.BirationalData
import P.GaussianGeometryMethod.DependencyMatrices.MulBound
import P.AbcPolynomialMethod.AtomRules.RuleUnfold

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.RuleSystemTransfer
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (subalgebraMvPolynomial_2 oneBound_17)

theorem sumBound_81 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sumBound_81 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

theorem cardLtOfLtOfLe : DepConditionLiouvilleCondition_9 := by
  intro _ A d T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeIntermediateField : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hLogIdentity_18 : T.k ≤ K.Q := h.k.trans hMLeIntermediateField
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, fun r hr => ?_⟩
  ·
    calc Fintype.card (Arithmetic.G.FamElimInrDepNilData T.dep) ≤ Fintype.card T.ι * T.n :=
          AtomRulesTheory.cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  ·
    calc T.rules.length ≤ (T.rules.map fun r => subalgebraMvPolynomial_2 (r.K T.o)).sum :=
          sumBound_81 _ _ fun r _ => oneBound_17 _
      _ ≤ T.k := h.wf.size
      _ ≤ K.Q := hLogIdentity_18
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
      (AtomRulesTheory.ruleUnfold T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic.IhCases.SubringLamCondition] at ht
    have hN : 0 < s.N := s.valuePos_7
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLogIdentity_18
      linarith [hS.2.1, ht.2.2]
    refine ⟨hOverBound.1, mul_nonneg hOverBound.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hOverBound.2
      _ ≤ K.Q := by rw [mul_one]; exact hg

end Arithmetic.E.RuleSystemTransfer
