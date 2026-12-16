import Mathlib

noncomputable section

open Set Filter Topology Equiv

namespace Arithmetic.MilnorWood.Order

def arithmeticOrder_2 {T : Type} (c : T → T → ℝ) (r s t : T) : ℝ := c r s + c s t + c t r

def ArithmeticOrderCondition_2 {T : Type} (c : T → T → ℝ) : Prop := ∀ (k : ℕ) (x : Fin k → T) (v : Fin k → ℂ), ∑ i, v i = 0 →
  4 * Real.pi * |∑ i, ∑ j, c (x i) (x j) * (v i).re * (v j).im| ≤ (∑ i, ‖v i‖) ^ 2

structure AntiBoundMulAutData {T : Type} (c : T → T → ℝ) : Prop where
  anti : ∀ s t, c s t = -c t s
  bound : ∀ r s t, |arithmeticOrder_2 c r s t| ≤ 1 / 2
  pairwiseEqInjOn : ArithmeticOrderCondition_2 c

def StarCondition : Prop := ∀ (k : ℕ) (v : Fin k → ℂ), ∑ i, v i = 0 →
  2 * Real.pi * |∑ j, ∑ i with i < j, (star (v i) * v j).im| ≤ (∑ i, ‖v i‖) ^ 2

def LinearOrderStrictMonoCondition : Prop := ∀ (T : Type) [LinearOrder T] (z : T ≃o T), (∀ s t, ∃ n : ℕ, t < z^[n] s) →
  ∃ c : T → T → ℝ, AntiBoundMulAutData c ∧ (∀ s t, c s (z t) = c s t + 1) ∧
    ∀ g : T → T, StrictMono g → (∀ t, g (z t) = z (g t)) → ∀ s t, c (g s) (g t) = c s t

def cardIdentity_7 {Γ : Type} [Group Γ] (W : Γ → ℤ) (g h : Γ) : ℤ := W g + W (g⁻¹ * h) - W h

structure UnitCardIdentityLeastMulAutData {Γ : Type} [Group Γ] (W : Γ → ℤ) (δ : Γ) : Prop where
  inv : ∀ g, W g⁻¹ = -W g
  unit : ∀ g h, g ≠ 1 → h ≠ 1 → g ≠ h → cardIdentity_7 W g h = 1 ∨ cardIdentity_7 W g h = -1
  least : ∀ g, g ≠ 1 → g ≠ δ → cardIdentity_7 W δ g = 1
  algebraMapMembership_9 : ∀ g ∉ Subgroup.zpowers δ, ∀ h ∉ Subgroup.zpowers δ, ∃ n : ℕ, cardIdentity_7 W (δ ^ n * g) h = 1

def SubgroupZpowersCondition_3 : Prop := ∀ (Γ : Type) [Group Γ] (W : Γ → ℤ) (δ : Γ), UnitCardIdentityLeastMulAutData W δ →
  ∃ c : {g // g ∉ Subgroup.zpowers δ} → {g // g ∉ Subgroup.zpowers δ} → ℝ, AntiBoundMulAutData c ∧
    (∀ s t t', t'.1 = δ⁻¹ * t.1 * δ → c s t' = c s t + 1) ∧ ∀ φ : MulAut Γ, φ δ = δ → (∀ g, W (φ g) = W g) →
      ∀ s t s' t', s'.1 = φ s.1 → t'.1 = φ t.1 → c s' t' = c s t

abbrev DualNumberInProof (d : ℕ) : Type := PresentedGroup (range fun i : Fin d => FreeGroup.of i * FreeGroup.of i)

variable {d : ℕ}

def gen (i : Fin d) : DualNumberInProof d := PresentedGroup.of i

def matrixNeNatAbs (l : List (Fin d)) : DualNumberInProof d := (l.map gen).prod

def KillingFormToSubmoduleCondition (l : List (Fin d)) : Prop := l.IsChain (· ≠ ·)

def polynomialIdentity_2 : Option (Fin d) → Option (Fin d) → ℤ
  | some a, some b => Int.sign (((b : ℕ) : ℤ) - (a : ℕ))
  | _, _ => 0

def toFunInvFun : List (Fin d) → ℤ
  | a :: b :: l => polynomialIdentity_2 (some a) (some b) + toFunInvFun (b :: l)
  | _ => 0

def epsilonInProof (g : DualNumberInProof d) : ℤ := toFunInvFun (Classical.epsilon fun l => KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g)

def cardLeAdd (P : Finset (Fin d)) : DualNumberInProof d := matrixNeNatAbs ((List.finRange d).filter (· ∈ P))

def MvPolynomialHouseExpHouseData : Prop := ∀ (d : ℕ) (g : DualNumberInProof d), ∃! l, KillingFormToSubmoduleCondition l ∧ matrixNeNatAbs l = g

def AnalyticOnNhdSubfieldCondition : Prop := ∀ d : ℕ, (∀ l : List (Fin d), KillingFormToSubmoduleCondition l → epsilonInProof (matrixNeNatAbs l) = toFunInvFun l) ∧
  (∀ u v : List (Fin d), toFunInvFun (u ++ v) = toFunInvFun u + polynomialIdentity_2 u.getLast? v.head? + toFunInvFun v) ∧
  (∀ g : DualNumberInProof d, epsilonInProof g⁻¹ = -epsilonInProof g) ∧
  (∀ l l' : List (Fin d), ∃ u v w, l = u ++ v ∧ l' = u ++ w ∧ ∀ a, v.head? = some a → w.head? ≠ some a) ∧
  ∀ u v w : List (Fin d), KillingFormToSubmoduleCondition (u ++ v) → KillingFormToSubmoduleCondition (u ++ w) → (∀ a, v.head? = some a → w.head? ≠ some a) →
    cardIdentity_7 epsilonInProof (matrixNeNatAbs (u ++ v)) (matrixNeNatAbs (u ++ w)) =
      polynomialIdentity_2 u.getLast? v.head? + polynomialIdentity_2 v.head? w.head? - polynomialIdentity_2 u.getLast? w.head?

def DualNumberSubgroupCondition : Prop := ∀ (d : ℕ) (g : DualNumberInProof (d + 2)), ∀ h ∉ Subgroup.zpowers (cardLeAdd (d := d + 2) Finset.univ),
  ∃ n : ℕ, cardIdentity_7 epsilonInProof (cardLeAdd Finset.univ ^ n * g) h = 1

def EpsilonUnivCondition : Prop := ∀ d : ℕ, UnitCardIdentityLeastMulAutData (epsilonInProof (d := d + 2)) (cardLeAdd Finset.univ)

def UnivSubgroupCondition_2 : Prop := ∀ (d : ℕ) (P : Finset (Fin d)),
  (P.Nonempty → P ≠ Finset.univ → cardLeAdd P ∉ Subgroup.zpowers (cardLeAdd (d := d) Finset.univ)) ∧
  ((∀ p ∈ P, ∀ q ∉ P, p < q) → cardLeAdd Finset.univ = cardLeAdd P * cardLeAdd Pᶜ)

def EquivSwapCondition (a b : Fin d) (φ : MulAut (DualNumberInProof d)) : Prop := (b : ℕ) = a + 1 ∧ φ (gen a) = gen b ∧
  φ (gen b) = gen b * gen a * gen b ∧ ∀ i, i ≠ a → i ≠ b → φ (gen i) = gen i

def RedAlgebraMapMapAlgebraMapOnFunData (π : Perm (Fin d)) (φ : MulAut (DualNumberInProof d)) : Prop := ∀ p, φ (gen p) =
  (cardLeAdd {q | π p < q ∧ π⁻¹ q < p})⁻¹ * gen (π p) * cardLeAdd {q | π p < q ∧ π⁻¹ q < p}

def SwapToEmbeddingCondition : Prop := ∀ (d : ℕ) (a b : Fin d), ((b : ℕ) = a + 1 → ∃ φ, EquivSwapCondition a b φ) ∧ ∀ φ, EquivSwapCondition a b φ →
  (∀ P : Finset (Fin d), (b ∈ P → a ∈ P) → φ (cardLeAdd P) = cardLeAdd (P.map (swap a b).toEmbedding)) ∧
  ∀ π ψ, π⁻¹ a < π⁻¹ b → RedAlgebraMapMapAlgebraMapOnFunData π ψ → RedAlgebraMapMapAlgebraMapOnFunData (swap a b * π) (φ * ψ)

def MulAutDualNumberCondition : Prop := ∀ (d : ℕ) (a b : Fin d) (φ : MulAut (DualNumberInProof d)), EquivSwapCondition a b φ → ∀ g, epsilonInProof (φ g) = epsilonInProof g

def PermSwapCondition : Prop := ∀ (d : ℕ) (P : Perm (Fin d) → Prop), P 1 →
  (∀ (π : Perm (Fin d)) (a b : Fin d), (b : ℕ) = a + 1 → π⁻¹ a < π⁻¹ b → P π → P (swap a b * π)) → ∀ π, P π

def ArithmeticOrderCondition (π π' : Perm (Fin d)) : Prop := ∀ p q, p < q → π q < π p → π' (π q) < π' (π p)

def SubmonoidEtaleCoordinatesCondition : Prop := ∀ d : ℕ, ∃ lift : Perm (Fin d) → MulAut (DualNumberInProof d),
  (∀ π π', ArithmeticOrderCondition π π' → lift (π' * π) = lift π' * lift π) ∧ (∀ π g, epsilonInProof (lift π g) = epsilonInProof g) ∧
  ∀ (π : Perm (Fin d)) (P : Finset (Fin d)), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) →
    lift π (cardLeAdd P) = cardLeAdd (P.map π.toEmbedding)

def NormalFiniteIndexCondition {G : Type} [Group G] (N : ℕ → Subgroup G) : Prop :=
  (∀ j, (N j).Normal ∧ (N j).FiniteIndex) ∧ ∀ g ≠ (1 : G), ∀ᶠ j in atTop, g ∉ N j

def SubgroupMulAutCondition : Prop := ∀ d : ℕ, ∃ N : ℕ → Subgroup (MulAut (DualNumberInProof d)), NormalFiniteIndexCondition N

structure GrpSubgroupResidualMulAutData (d : ℕ) : Type 1 where
  G : Type
  [grp : Group G]
  N : ℕ → Subgroup G
  residual : NormalFiniteIndexCondition N
  T : Type
  [act : MulAction G T]
  c : T → T → ℝ
  isDiag : AntiBoundMulAutData c
  matrixCastMulEq : ∀ (g : G) s t, c (g • s) (g • t) = c s t
  z : Perm T
  mulIdentity_93 : ∀ (g : G) t, z (g • t) = g • z t
  hAddIdentity_6 : ∀ s t, c s (z t) = c s t + 1
  lift : Perm (Fin d) → G
  lift_mul : ∀ π π', ArithmeticOrderCondition π π' → lift (π' * π) = lift π' * lift π
  low : Finset (Fin d) → T
  high : Finset (Fin d) → T
  hPNeUniv : ∀ P : Finset (Fin d), P.Nonempty → P ≠ Finset.univ →
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, q < p → π q < π p) → lift π • low P = low (P.map π.toEmbedding)) ∧
    (∀ π : Perm (Fin d), (∀ p ∈ P, ∀ q ∉ P, p < q → π p < π q) → lift π • high P = high (P.map π.toEmbedding)) ∧
    ((∀ p ∈ P, ∀ q ∉ P, q < p) → high P = low P) ∧ ((∀ p ∈ P, ∀ q ∉ P, p < q) → high P = z (low P))

attribute [instance] GrpSubgroupResidualMulAutData.grp GrpSubgroupResidualMulAutData.act

def ArithmeticOrderCondition_6 : Prop := ∀ d : ℕ, Nonempty (GrpSubgroupResidualMulAutData (d + 2))

def ArithmeticConeCondition {B G : Type} [TopologicalSpace B] [Group G] (K : B → B → G) : Prop :=
  (∀ x, K x x = 1) ∧ ∀ x, ∀ᶠ x' in 𝓝 x, ∀ᶠ x'' in 𝓝 x', K x x'' = K x' x'' * K x x'

def TopologicalSpaceMulActionCondition : Prop := ∀ (B G F : Type) [TopologicalSpace B] [Group G] [MulAction G F] [Nonempty F]
  (K : B → B → G), ArithmeticConeCondition K → ∃ t : TopologicalSpace (B × F), @IsCoveringMap (B × F) B t _ Prod.fst ∧
    ∀ x f, @nhds _ t (x, f) = map (fun x' => (x', K x x' • f)) (𝓝 x)

end Arithmetic.MilnorWood.Order
