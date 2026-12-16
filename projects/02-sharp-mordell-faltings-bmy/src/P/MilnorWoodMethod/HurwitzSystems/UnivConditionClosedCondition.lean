import P.MilnorWoodMethod.HurwitzSystems.CarryLiftFlatNormalFormData

noncomputable section

open Set Filter Equiv

namespace Arithmetic.MilnorWood.MarkedCurves
open Order TranspositionSystems

section
variable {d D : ℕ} {V : Type} [DecidableEq V]

def UnivCondition_3 (ε : Fin d → Sym2 V) : Prop := ∀ v w, ∃ n : ℕ, subalgebraMatrixInl ε v (cardLeAdd .univ ^ n) = w

def StrictDerivationCondition (j : Fin d ↪o Fin D) (ε : Fin d → Sym2 V) (ε' : Fin D → Sym2 V) : Prop :=
  (∀ i, ε' (j i) = ε i ∧ ¬(ε i).IsDiag) ∧ ∀ p ∉ range j, (ε' p).IsDiag

end

def ArithmeticGeneratorsCondition_14 (P : ∀ {d D : ℕ} {V : Type} [DecidableEq V],
    (Fin (d + 2) ↪o Fin (D + 2)) → (Fin (d + 2) → Sym2 V) → (Fin (D + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d D : ℕ) (V : Type) [DecidableEq V] [Fintype V] (j : Fin (d + 2) ↪o Fin (D + 2)) (ε : Fin (d + 2) → Sym2 V) ε',
    StrictDerivationCondition j ε ε' → P j ε ε'

def OrderDualNumberCondition : Prop := ArithmeticGeneratorsCondition_14 fun {d D _} _ j ε ε' => ∃ (π : Order.DualNumberInProof (D + 2) →* Order.DualNumberInProof (d + 2))
  (σ : Order.DualNumberInProof (d + 2) →* Order.DualNumberInProof (D + 2)), (∀ i, π (gen (j i)) = gen i ∧ σ (gen i) = gen (j i)) ∧
  (∀ p ∉ range j, π (gen p) = 1) ∧ (∀ S, π (cardLeAdd S) = cardLeAdd {i | j i ∈ S}) ∧ ∀ v,
    (∀ g, subalgebraMatrixInl ε v (π g) = subalgebraMatrixInl ε' v g ∧ endInProof_2 ε v (π g) = π (endInProof_2 ε' v g)) ∧
    ∀ g, subalgebraMatrixInl ε' v (σ g) = subalgebraMatrixInl ε v g ∧ endInProof_2 ε' v (σ g) = σ (endInProof_2 ε v g)

def ForAllDataIsDiagCondition : Prop := ForAllDataInProof fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ClosedImpl ε S v → ∀ g ∈ intermediateFieldGt S, subalgebraMatrixInl ε v g = v → endInProof_2 ε v g = 1

def ClosedRangeCondition : Prop := ArithmeticGeneratorsCondition_14 fun j ε ε' => ∀ S, (∀ v, ClosedImpl ε {i | j i ∈ S} v) →
  (∀ p ∈ S, ∀ q ∈ S, p ∉ range j → q ∉ range j → ∀ v ∈ ε' p, ∀ g ∈ intermediateFieldGt S, subalgebraMatrixInl ε' v g ∈ ε' q → p = q) → ∀ v, ClosedImpl ε' S v

def ForAllDataClosedCondition_2 : Prop := ForAllDataInProof fun ε => ∀ S v, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ε p = s(v, v) → ε q = s(v, v) → ¬ClosedImpl ε S v

def ColUnivConditionCondition : Prop := ArithmeticGeneratorsCondition_14 fun j ε ε' => ∀ (col : _ → ℕ) v, UnivCondition_3 ε → ¬ClosedImpl ε .univ v → Monotone col →
  (∀ n t : ℕ, ¬subalgebraMvPolynomial ε' .univ v (cardLeAdd .univ ^ n * cardLeAdd {p | col p ≤ t})) →
    (∀ n t : ℕ, ¬subalgebraMvPolynomial ε .univ v (cardLeAdd .univ ^ n * cardLeAdd {i | col (j i) ≤ t})) ∧
      ∀ p ∉ range j, ∃ w, ¬ClosedImpl ε {i | col (j i) = col p} w

def ForAllDataClosedCondition : Prop := ForAllDataInProof fun ε => ∀ S v, ¬ClosedImpl ε S v → ∃ g ∈ intermediateFieldGt S, subalgebraMvPolynomial ε S v g

def ColMulAutCondition_2 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.DualNumberInProof (d + 2))) (l : List (MulAut (Order.DualNumberInProof (d + 2)))), 0 < m →
  (Fintype.card V).factorial ∣ m → Monotone col → GenColCondition col m φ → (∀ ψ ∈ l, ∃ col', Monotone col' ∧ GenColCondition col' m ψ) →
    ArithmeticAbelianHeightsCondition_2 (l.prod * φ) ε → ∀ i v, ClosedImpl ε (elimEqMatrix col i) v

def ForAllDataGenCondition_2 : Prop := ForAllDataInProof fun ε => ∀ π φ ε', RedAlgebraMapMapAlgebraMapOnFunData π φ → (∀ v i, subalgebraMatrixInl ε' v (φ (gen i)) = matrixGeneralLinearGroup (ε i) v) →
  (∀ i, (ε i).IsDiag → ∀ v ∈ ε i, endInProof_2 ε' v (φ (gen i)) ≠ 1) → NullCondition φ ε ε'

def UnivConditionUnivCondition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  UnivCondition_3 ε → ∃ c : {t // endInProof_2 ε v t = t ∧ subalgebraMvPolynomial ε .univ v t} → {t // endInProof_2 ε v t = t ∧ subalgebraMvPolynomial ε .univ v t} → ℝ, AntiBoundMulAutData c ∧
    (∀ s t t', t'.1 = endInProof_2 ε v ((cardLeAdd .univ ^ Fintype.card V)⁻¹ * t.1 * cardLeAdd .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, NullCondition φ ε ε → ∀ s t s' t', s'.1 = endInProof_2 ε v (φ s.1) → t'.1 = endInProof_2 ε v (φ t.1) → c s' t' = c s t

def UnivConditionClosedCondition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  UnivCondition_3 ε → ¬ClosedImpl ε .univ v → Nonempty (GrpSubgroupResidualIsDiagData ε v)

end Arithmetic.MilnorWood.MarkedCurves
