import P.MilnorWoodMethod.BoundedCocycles.BirationalData

noncomputable section

open Set Filter Equiv

namespace Arithmetic.MilnorWood.TranspositionSystems
open Order

variable {d : ℕ} {V : Type} [DecidableEq V]

def matrixGeneralLinearGroup (e : Sym2 V) : Perm V := Sym2.lift ⟨fun p q => swap p q, swap_comm⟩ e

def cardEqPos (ε : Fin d → Sym2 V) : V → List (Fin d) → V × List (Fin d)
  | v, [] => (v, [])
  | v, i :: l => if v ∈ ε i then ((cardEqPos ε (matrixGeneralLinearGroup (ε i) v) l).1, i :: (cardEqPos ε (matrixGeneralLinearGroup (ε i) v) l).2) else cardEqPos ε v l

def existsNumberFieldFinrank (g : Order.DualNumberInProof d) : List (Fin d) := Classical.epsilon fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g

def subalgebraMatrixInl (ε : Fin d → Sym2 V) (v : V) (g : Order.DualNumberInProof d) : V := (cardEqPos ε v (existsNumberFieldFinrank g)).1

def endInProof_2 (ε : Fin d → Sym2 V) (v : V) (g : Order.DualNumberInProof d) : Order.DualNumberInProof d := matrixNeNatAbs (cardEqPos ε v (existsNumberFieldFinrank g)).2

def intermediateFieldGt (S : Finset (Fin d)) : Subgroup (Order.DualNumberInProof d) := Subgroup.closure (gen '' S)

def subalgebraMvPolynomial (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (g : Order.DualNumberInProof d) : Prop :=
  ∀ n : ℤ, endInProof_2 ε v g ≠ endInProof_2 ε v (cardLeAdd S ^ n)

def ClosedImpl (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) : Prop := ∃ n : ℕ, 0 < n ∧ endInProof_2 ε v (cardLeAdd S ^ n) = 1

def cardQuotInProof_2 (ε : Fin d → Sym2 V) (S : Finset (Fin d)) : ℕ := Nat.card (Quot fun v w => subalgebraMatrixInl ε v (cardLeAdd S) = w)

def NullCondition (φ : MulAut (Order.DualNumberInProof d)) (ε ε' : Fin d → Sym2 V) : Prop := φ (cardLeAdd .univ) = cardLeAdd .univ ∧ ∀ v g,
  subalgebraMatrixInl ε' v (φ g) = subalgebraMatrixInl ε v g ∧ (endInProof_2 ε' v (φ g) = 1 ↔ endInProof_2 ε v g = 1) ∧
    ∀ h, cardIdentity_7 epsilonInProof (endInProof_2 ε' v (φ g)) (endInProof_2 ε' v (φ h)) = cardIdentity_7 epsilonInProof (endInProof_2 ε v g) (endInProof_2 ε v h)

def ArithmeticAbelianHeightsCondition_2 (φ : MulAut (Order.DualNumberInProof d)) (ε : Fin d → Sym2 V) : Prop := ∀ v g, endInProof_2 ε v (φ g) = endInProof_2 ε v g

def elimEqMatrix (col : Fin d → ℕ) (i : Fin d) : Finset (Fin d) := {j | col j = col i}

def GenColCondition (col : Fin d → ℕ) (m : ℕ) (φ : MulAut (Order.DualNumberInProof d)) : Prop :=
  ∀ i, φ (gen i) = (cardLeAdd (elimEqMatrix col i) ^ m)⁻¹ * gen i * cardLeAdd (elimEqMatrix col i) ^ m

def IsDiagUnivCondition (ε : Fin d → Sym2 V) : Prop := (∀ i, ¬(ε i).IsDiag) ∧ ∀ v w, ∃ n : ℕ, subalgebraMatrixInl ε v (cardLeAdd .univ ^ n) = w

def ForAllDataInProof (P : ∀ {d : ℕ} {V : Type} [DecidableEq V] [Fintype V], (Fin (d + 2) → Sym2 V) → Prop) : Prop :=
  ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V), P ε

def ForAllDataGenCondition : Prop := ForAllDataInProof fun {_ V} _ _ ε => ∀ v,
  (∀ l, subalgebraMatrixInl ε v (matrixNeNatAbs l) = (cardEqPos ε v l).1 ∧ endInProof_2 ε v (matrixNeNatAbs l) = matrixNeNatAbs (cardEqPos ε v l).2) ∧
  subalgebraMatrixInl ε v 1 = v ∧ endInProof_2 ε v 1 = 1 ∧
  (∀ i, subalgebraMatrixInl ε v (gen i) = matrixGeneralLinearGroup (ε i) v ∧ endInProof_2 ε v (gen i) = if v ∈ ε i then gen i else 1) ∧ ∀ g,
    (∀ h, subalgebraMatrixInl ε v (g * h) = subalgebraMatrixInl ε (subalgebraMatrixInl ε v g) h ∧ endInProof_2 ε v (g * h) = endInProof_2 ε v g * endInProof_2 ε (subalgebraMatrixInl ε v g) h) ∧
    subalgebraMatrixInl ε v (endInProof_2 ε v g) = subalgebraMatrixInl ε v g ∧ endInProof_2 ε v (endInProof_2 ε v g) = endInProof_2 ε v g ∧
    (cardEqPos ε v (existsNumberFieldFinrank (endInProof_2 ε v g))).2 = existsNumberFieldFinrank (endInProof_2 ε v g) ∧ subalgebraMatrixInl ε v (g ^ (Fintype.card V).factorial) = v ∧
    ∀ S, g ∈ intermediateFieldGt S → endInProof_2 ε v g ∈ intermediateFieldGt S ∧ ∀ i ∈ existsNumberFieldFinrank g, i ∈ S

def PrimeDepCondition_2 : Prop := ForAllDataInProof fun ε => NullCondition 1 ε ε ∧
  (∀ φ ε', NullCondition φ ε ε' → NullCondition φ⁻¹ ε' ε ∧ (∀ ψ ε'', NullCondition ψ ε' ε'' → NullCondition (ψ * φ) ε ε'') ∧
    ∀ v g, (∀ h, endInProof_2 ε' v (φ g) = endInProof_2 ε' v (φ h) ↔ endInProof_2 ε v g = endInProof_2 ε v h) ∧ (subalgebraMvPolynomial ε' .univ v (φ g) ↔ subalgebraMvPolynomial ε .univ v g)) ∧
  ∀ ε', (∀ i, ¬(ε i).IsDiag) → (∀ i, matrixGeneralLinearGroup (ε' i) = matrixGeneralLinearGroup (ε i)) → ε' = ε

def ForAllDataCondition_3 : Prop := ForAllDataInProof fun ε => ∀ a b φ ε', EquivSwapCondition a b φ → ε' b = ε a → ε' a = (ε b).map (matrixGeneralLinearGroup (ε a)) →
  ∃ u : _ → ℤ, ∀ v, ∀ g ∈ intermediateFieldGt {a, b}, subalgebraMatrixInl ε' v (φ g) = subalgebraMatrixInl ε v g ∧ (endInProof_2 ε' v (φ g) = 1 ↔ endInProof_2 ε v g = 1) ∧
    epsilonInProof (endInProof_2 ε' v (φ g)) = epsilonInProof (endInProof_2 ε v g) + u (subalgebraMatrixInl ε v g) - u v

def ForAllDataNullConditionCondition : Prop := ForAllDataInProof fun ε => ∀ a b φ ε', EquivSwapCondition a b φ → ε' b = ε a → ε' a = (ε b).map (matrixGeneralLinearGroup (ε a)) →
  (∀ i, i ≠ a → i ≠ b → ε' i = ε i) → NullCondition φ ε ε'

def ForAllDataIsDiagCondition_2 : Prop := ForAllDataInProof fun ε => ∀ π φ ε', RedAlgebraMapMapAlgebraMapOnFunData π φ → (∀ i, ¬(ε i).IsDiag) →
  (∀ v i, subalgebraMatrixInl ε' v (φ (gen i)) = matrixGeneralLinearGroup (ε i) v) → NullCondition φ ε ε'

def ProjectiveVarietiesCondition_8 : Prop := ForAllDataInProof fun ε => ∀ S v, ∀ h ∈ intermediateFieldGt S, endInProof_2 ε v h ≠ 1 → endInProof_2 ε v h ≠ endInProof_2 ε v (cardLeAdd S) →
  cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S)) (endInProof_2 ε v h) = 1

def MvPolynomialReflMoveIntegerCases : Prop := ForAllDataInProof fun ε => ∀ S v,
  (¬ClosedImpl ε S v → (Function.Injective fun n : ℤ => endInProof_2 ε v (cardLeAdd S ^ n)) ∧ ∀ m n : ℤ, m < n → 0 < m ∨ n < 0 →
    cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ m)) (endInProof_2 ε v (cardLeAdd S ^ n)) = 1) ∧
  ∀ h ∈ intermediateFieldGt S, subalgebraMvPolynomial ε S v h → ¬ClosedImpl ε S v ∧ ¬ClosedImpl ε S (subalgebraMatrixInl ε v h) ∧
    (∀ n : ℕ, 0 < n → cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ n)) (endInProof_2 ε v h) = 1 ∧
      cardIdentity_7 epsilonInProof (endInProof_2 ε v h) (endInProof_2 ε v (h * cardLeAdd S ^ n)) = 1) ∧
    (∀ g, ∀ᶠ n : ℕ in atTop, cardIdentity_7 epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ n * g)) (endInProof_2 ε v h) = 1) ∧
    ∀ g ∈ intermediateFieldGt S, subalgebraMvPolynomial ε S v g → ∀ (n : ℤ) w, subalgebraMatrixInl ε w (cardLeAdd S ^ n) = v →
      cardIdentity_7 epsilonInProof (endInProof_2 ε w (cardLeAdd S ^ n * g)) (endInProof_2 ε w (cardLeAdd S ^ n * h)) = cardIdentity_7 epsilonInProof (endInProof_2 ε v g) (endInProof_2 ε v h)

def IsAlgClosedLamCondition_3 : Prop := ForAllDataInProof fun ε => ∀ S v, ∀ h ∈ intermediateFieldGt S, subalgebraMvPolynomial ε S v h → ∀ r r' : ℕ, 0 < r → subalgebraMatrixInl ε v (cardLeAdd S ^ r) = v →
  endInProof_2 ε v (cardLeAdd S ^ r * h) ≠ endInProof_2 ε v (h * cardLeAdd S ^ r')

def IsDiagCardCondition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V)
  (S : Finset (Fin (d + 2))), (∀ i, ¬(ε i).IsDiag) → (S.card + cardQuotInProof_2 ε S = Fintype.card V ↔ ∀ v, ClosedImpl ε S v)

def ForAllDataColCondition : Prop := ForAllDataInProof fun ε => ∀ φ col, NullCondition φ ε ε →
  (∀ i, φ (cardLeAdd (elimEqMatrix col i)) = cardLeAdd (elimEqMatrix col i) ∧ ∀ v, ClosedImpl ε (elimEqMatrix col i) v) → ArithmeticAbelianHeightsCondition_2 φ ε

def ForAllDataIccCondition : Prop := ForAllDataInProof fun ε => ∀ S, (∀ v (n : ℕ), (∀ j ∈ Icc 1 (n + 1), endInProof_2 ε v (cardLeAdd S ^ j) ≠ 1) →
    epsilonInProof (endInProof_2 ε v (cardLeAdd S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
      ((existsNumberFieldFinrank (endInProof_2 ε (subalgebraMatrixInl ε v (cardLeAdd S ^ j)) (cardLeAdd S))).length : ℤ) - 2 * n - 1) ∧
  ((∀ i, ¬(ε i).IsDiag) → ∀ A : Finset _, (∀ i ∈ S, ∀ v ∈ A, matrixGeneralLinearGroup (ε i) v ∈ A) →
    ∑ v ∈ A, (existsNumberFieldFinrank (endInProof_2 ε v (cardLeAdd S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i})

def submoduleMatrix_2 : Prop := ForAllDataInProof fun {d _} _ _ ε => ∀ col v, IsDiagUnivCondition ε → Monotone col → ¬ClosedImpl ε .univ v →
  (∃ n t : ℕ, subalgebraMvPolynomial ε .univ v (cardLeAdd .univ ^ n * cardLeAdd {j | col j ≤ t})) ∨ ∃ i,
    (∀ j, col j ≠ col i → ∀ w, ClosedImpl ε (elimEqMatrix col j) w) ∧ (elimEqMatrix col i).card + cardQuotInProof_2 ε (elimEqMatrix col i) = d + 3 ∧
      ∀ w, ∀ g ∈ intermediateFieldGt (elimEqMatrix col i), ∃ n : ℕ, subalgebraMatrixInl ε w g = subalgebraMatrixInl ε w (cardLeAdd (elimEqMatrix col i) ^ n)

def ForAllDataIsDiagCondition_3 : Prop := ForAllDataInProof fun ε => ∀ S v, (∀ i, ¬(ε i).IsDiag) → ¬ClosedImpl ε S v → ∃ g ∈ intermediateFieldGt S, subalgebraMvPolynomial ε S v g

def ColMulAutCondition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.DualNumberInProof (d + 2))), (Fintype.card V).factorial ∣ m → Monotone col →
  GenColCondition col m φ → ∀ v g, (endInProof_2 ε v (φ g) = 1 ↔ endInProof_2 ε v g = 1) ∧
    (endInProof_2 ε v (φ g) = endInProof_2 ε v g ∨ cardIdentity_7 epsilonInProof (endInProof_2 ε v g) (endInProof_2 ε v (φ g)) = 1)

def CharZeroInjectiveCondition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (m : ℕ)
  (col : Fin (d + 2) → ℕ) (φ : MulAut (Order.DualNumberInProof (d + 2))) (l : List (MulAut (Order.DualNumberInProof (d + 2)))), (∀ i, ¬(ε i).IsDiag) →
  0 < m → (Fintype.card V).factorial ∣ m → Monotone col → GenColCondition col m φ →
  (∀ ψ ∈ l, ∃ col', Monotone col' ∧ GenColCondition col' m ψ) → ArithmeticAbelianHeightsCondition_2 (l.prod * φ) ε → ∀ i v, ClosedImpl ε (elimEqMatrix col i) v

structure GrpSubgroupResidualIsDiagData [Fintype V] (ε₀ : Fin d → Sym2 V) (v : V) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : NormalFiniteIndexCondition N
  anti : Antitone N
  free : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  isDiag : AntiBoundMulAutData c
  matrixCastMulEq : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  κ : (Fin d → Sym2 V) → MulAut (Order.DualNumberInProof d) → (Fin d → Sym2 V) → G
  pt : (Fin d → Sym2 V) → Order.DualNumberInProof d → T
  bGt : ∀ ε, (∃ β, NullCondition β ε ε₀) →
    (∀ φ ε', NullCondition φ ε ε' → (∀ ψ ε'', NullCondition ψ ε' ε'' → κ ε (ψ * φ) ε'' = κ ε' ψ ε'' * κ ε φ ε') ∧
      ∀ g, subalgebraMvPolynomial ε .univ v g → κ ε φ ε' • pt ε g = pt ε' (φ g)) ∧
    (∀ φ, NullCondition φ ε ε → (κ ε φ ε = 1 ↔ ArithmeticAbelianHeightsCondition_2 φ ε)) ∧ ∀ g, subalgebraMvPolynomial ε .univ v g → ∀ (n : ℤ) s,
      c s (pt ε ((cardLeAdd .univ ^ (Fintype.card V * n))⁻¹ * g * cardLeAdd .univ ^ (Fintype.card V * n))) = c s (pt ε g) + n

attribute [instance] GrpSubgroupResidualIsDiagData.grp GrpSubgroupResidualIsDiagData.act

def UnivCardCondition : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsDiagUnivCondition ε → ∃ c : {t // endInProof_2 ε v t = t ∧ subalgebraMvPolynomial ε .univ v t} → {t // endInProof_2 ε v t = t ∧ subalgebraMvPolynomial ε .univ v t} → ℝ, AntiBoundMulAutData c ∧
    (∀ s t t', t'.1 = endInProof_2 ε v ((cardLeAdd .univ ^ Fintype.card V)⁻¹ * t.1 * cardLeAdd .univ ^ Fintype.card V) →
      c s t' = c s t + 1) ∧
    ∀ φ, NullCondition φ ε ε → ∀ s t s' t', s'.1 = endInProof_2 ε v (φ s.1) → t'.1 = endInProof_2 ε v (φ t.1) → c s' t' = c s t

def ForAllDataSubgroupCondition : Prop := ForAllDataInProof fun {d _} _ _ ε => ∀ H : Subgroup (MulAut (Order.DualNumberInProof (d + 2))), (∀ φ ∈ H, NullCondition φ ε ε) →
  ∃ N : ℕ → Subgroup H, Antitone N ∧ (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ φ : H, ArithmeticAbelianHeightsCondition_2 φ.1 ε ↔ ∀ j, φ ∈ N j

def ClosedUnivCondition_2 : Prop := ∀ (d : ℕ) (V : Type) [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (v : V),
  IsDiagUnivCondition ε → ¬ClosedImpl ε .univ v → Nonempty (GrpSubgroupResidualIsDiagData ε v)

end Arithmetic.MilnorWood.TranspositionSystems
