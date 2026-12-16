module
public import P.ThetaIntegralModels.UniformCechExactness.BaseChange
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic

@[expose] public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial TensorProduct RankTwistDiffVertexData

def LinearOrderCondition : Prop :=
  ∀ (ι : Type u) [LinearOrder ι] (M : Type u) [AddCommGroup M] (c : Finset ι → M),
    filterCard_2 (filterCard_2 c) = 0

def LinearOrderCondition_3 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    (CardEqCardRenamingZIdentityVertex n c → CardEqCardRenamingZIdentityVertex (n + 1) (filterCard_2 c)) ∧
    (VertexCondition μ c → VertexCondition μ (filterCard_2 c))

def LinearOrderRankCondition_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : RankTwistDiffVertexData ι B)
    (j n : ℕ) (m : ℤ) (c : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B),
    (CardEqCardRenamingZIdentityVertex n c → CardEqCardRenamingZIdentityVertex n (C.rankInProof_2 j c)) ∧
    (VertexCondition (C.rankInProof (j + 1) m) c →
      VertexCondition (C.rankInProof j m) (C.rankInProof_2 j c))

def LinearOrderRankCondition : Prop :=
  ∀ (ι B : Type u) [LinearOrder ι] [CommRing B] (C : RankTwistDiffVertexData ι B) (j : ℕ),
    (∀ c : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B,
      C.rankInProof_2 j (filterCard_2 c) = filterCard_2 (C.rankInProof_2 j c)) ∧
    (∀ c : Finset ι → Fin (C.rank (j + 2)) → addMonoidAlgebra_2 ι B, C.rankInProof_2 j (C.rankInProof_2 (j + 1) c) = 0) ∧
    (∀ c c' : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B,
      C.rankInProof_2 j (c + c') = C.rankInProof_2 j c + C.rankInProof_2 j c')

def LinearOrderVertexCondition_2 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (vertex : (ι → ℤ) → ι)
    (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    filterCard_2 (addMonoidAlgebraOfCoeff vertex c) + addMonoidAlgebraOfCoeff vertex (filterCard_2 c) = c

def LinearOrderCoeffCondition_2 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (i₀ : ι) (n : ℕ) (μ : κ → ℤ)
    (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    CardEqCardRenamingZIdentityVertex n c → VertexCondition μ c →
    (∀ J l, ∀ a ∈ (c J l).coeff.support, ∃ i, 0 ≤ a i) →
    CardEqCardRenamingZIdentityVertex (n - 1) (addMonoidAlgebraOfCoeff (vertexInProof i₀) c) ∧
      VertexCondition μ (addMonoidAlgebraOfCoeff (vertexInProof i₀) c)

def LinearOrderCardCondition_8 : Prop :=
  ∀ (ι B κ : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B] (n : ℕ)
    (μ : κ → ℤ) (c : Finset ι → κ → addMonoidAlgebra_2 ι B),
    CardEqCardRenamingZIdentityVertex n c → VertexCondition μ c → filterCard_2 c = 0 →
    (n = Fintype.card ι → ∀ l, -(Fintype.card ι : ℤ) < μ l) →
    ∃ b, CardEqCardRenamingZIdentityVertex (n - 1) b ∧ VertexCondition μ b ∧ filterCard_2 b = c

def ArithmeticAbelianHeightsCondition_442 : Prop :=
  LinearOrderVertexCondition_2.{u} → LinearOrderCoeffCondition_2.{u} → LinearOrderCardCondition_8.{u}

def RankDiffCondition_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B) (j : ℕ)
    (J : Finset ι) (m : ℤ) (u : Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B),
    (∀ l, RenamingDisjointCondition J (u l)) →
    (∀ k, CoeffSupportCondition_2 (C.rankInProof j m k) (((C.diff j).map (mvPolynomialInProof_123 ι B)).mulVec u k)) →
    ∃ u' : Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B, (∀ l, RenamingDisjointCondition J (u' l)) ∧
      (∀ l, CoeffSupportCondition_2 (C.rankInProof (j + 1) m l) (u' l)) ∧
      ((C.diff j).map (mvPolynomialInProof_123 ι B)).mulVec u' = ((C.diff j).map (mvPolynomialInProof_123 ι B)).mulVec u

def RankDiffCondition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B) (j : ℕ) (d₀ : ℤ),
    C.IteratedPreimageDiffCondition j d₀ → ∀ (J : Finset ι), J.Nonempty → ∀ (m : ℤ)
    (w : Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B), (∀ l, RenamingDisjointCondition J (w l)) →
    (∀ l, CoeffSupportCondition_2 (C.rankInProof (j + 1) m l) (w l)) →
    ((C.diff j).map (mvPolynomialInProof_123 ι B)).mulVec w = 0 →
    ∃ u : Fin (C.rank (j + 2)) → addMonoidAlgebra_2 ι B, (∀ l, RenamingDisjointCondition J (u l)) ∧
      ((C.diff (j + 1)).map (mvPolynomialInProof_123 ι B)).mulVec u = w

def LinearOrderRankCondition_3 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : RankTwistDiffVertexData ι B)
    (j n : ℕ) (m : ℤ) (e : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B),
    CardEqCardRenamingZIdentityVertex n e → VertexCondition (C.rankInProof j m) (C.rankInProof_2 j e) →
    ∃ e', CardEqCardRenamingZIdentityVertex n e' ∧ VertexCondition (C.rankInProof (j + 1) m) e' ∧
      C.rankInProof_2 j e' = C.rankInProof_2 j e

def ArithmeticAbelianHeightsCondition_299 : Prop := RankDiffCondition_2.{u} → LinearOrderRankCondition_3.{u}

def LinearOrderRankCondition_4 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [CommRing B] (C : RankTwistDiffVertexData ι B)
    (j : ℕ) (d₀ : ℤ), C.IteratedPreimageDiffCondition j d₀ → ∀ (n : ℕ) (m : ℤ)
    (w : Finset ι → Fin (C.rank (j + 1)) → addMonoidAlgebra_2 ι B), 1 ≤ n → CardEqCardRenamingZIdentityVertex n w →
    VertexCondition (C.rankInProof (j + 1) m) w → C.rankInProof_2 j w = 0 →
    ∃ u, CardEqCardRenamingZIdentityVertex n u ∧ VertexCondition (C.rankInProof (j + 2) m) u ∧ C.rankInProof_2 (j + 1) u = w

def ArithmeticAbelianHeightsCondition_288 : Prop :=
  RankDiffCondition.{u} → RankDiffCondition_2.{u} → LinearOrderRankCondition_4.{u}

def LinearOrderCardCondition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (q n : ℕ) (m d₀ : ℤ), n + 1 ≤ Fintype.card ι →
    (n + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition q d₀) →
    C.RankFilterCardCondition (q + 1) (n + 1) m → C.RankFilterCardCondition q n m

def ArithmeticAbelianHeightsCondition_433 : Prop :=
  LinearOrderCondition.{u} → LinearOrderCondition_3.{u} → LinearOrderRankCondition_2.{u} → LinearOrderRankCondition.{u} →
    LinearOrderRankCondition_3.{u} → LinearOrderRankCondition_4.{u} → LinearOrderCardCondition_8.{u} → LinearOrderCardCondition.{u}

def LinearOrderCardCondition_5 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (n : ℕ) (m d₀ : ℤ), n ≤ Fintype.card ι →
    (∀ j, j + n + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀) →
    (∀ l, C.twist (Fintype.card ι - n) l < m + Fintype.card ι) →
    C.RankFilterCardCondition 0 n m

def LinearOrderCardCondition_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀) →
    ∃ n₀ : ℤ, ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, C.RankFilterCardCondition 0 n m

def LinearOrderCardCondition_3 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B), ∃ n₀ : ℤ, ∀ (B' : Type u) [CommRing B'] (φ : B →+* B') (d₀ : ℤ),
    (∀ j, j + 2 ≤ Fintype.card ι → (C.baseChangeImpl φ).IteratedPreimageDiffCondition j d₀) →
    ∀ m, n₀ ≤ m → ∀ n ≤ Fintype.card ι, (C.baseChangeImpl φ).RankFilterCardCondition 0 n m

def FreeIteratedPreimageCondition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B) (j : ℕ) (d : ℤ),
    Module.Free B (C.iteratedPreimage j d) ∧ Module.Finite B (C.iteratedPreimage j d)

def IteratedPreimageBaseChangeCondition : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : RankTwistDiffVertexData ι B)
    (j : ℕ) (d : ℤ), ∃ e : B' ⊗[B] C.iteratedPreimage j d ≃ₗ[B'] (C.baseChangeImpl (algebraMap B B')).iteratedPreimage j d,
    ∀ (x : C.iteratedPreimage j d) (l : Fin (C.rank j)),
      (e (1 ⊗ₜ x)).1 l = MvPolynomial.map (algebraMap B B') (x.1 l)

def IteratedPreimageDiffCondition_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B) (j : ℕ),
    (∀ d, ∀ v ∈ C.iteratedPreimage (j + 1) d, (C.diff j).mulVec v ∈ C.iteratedPreimage j d) ∧
    ∀ d₀, C.IteratedPreimageDiffCondition j d₀ ↔ ∀ d, d₀ ≤ d → ∀ v ∈ C.iteratedPreimage (j + 1) d, (C.diff j).mulVec v = 0 →
      ∃ u ∈ C.iteratedPreimage (j + 2) d, (C.diff (j + 1)).mulVec u = v

def LinearMapRangeCondition_3 : Prop :=
  ∀ (B P Q R : Type u) [CommRing B] [AddCommGroup P] [Module B P] [AddCommGroup Q] [Module B Q]
    [AddCommGroup R] [Module B R] (f : P →ₗ[B] Q) (g : Q →ₗ[B] R),
    LinearMap.range f = LinearMap.ker g → Module.Flat B Q → Module.Flat B R →
    Module.Flat B (R ⧸ LinearMap.range g) →
    Module.Flat B (Q ⧸ LinearMap.range f) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'],
        LinearMap.range (f.baseChange B') = LinearMap.ker (g.baseChange B')

def FlatSubmoduleIdentityCondition : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B']
    (C : RankTwistDiffVertexData ι B) (d₀ : ℤ) (k : ℕ), (∀ j < k, C.IteratedPreimageDiffCondition j d₀) →
    (∀ d, d₀ ≤ d → Module.Flat B (C.submoduleIdentity d)) →
    ∀ j < k, (C.baseChangeImpl (algebraMap B B')).IteratedPreimageDiffCondition j d₀

def ArithmeticAbelianHeightsCondition_410 : Prop :=
  FreeIteratedPreimageCondition.{u} → IteratedPreimageBaseChangeCondition.{u} → IteratedPreimageDiffCondition_2.{u} → LinearMapRangeCondition_3.{u} →
    FlatSubmoduleIdentityCondition.{u}

def FlatBaseChangeCondition : Prop :=
  ∀ (ι B B' : Type u) [Fintype ι] [CommRing B] [CommRing B'] [Algebra B B'] [Module.Flat B B']
    (C : RankTwistDiffVertexData ι B) (j : ℕ) (d₀ : ℤ), C.IteratedPreimageDiffCondition j d₀ →
    (C.baseChangeImpl (algebraMap B B')).IteratedPreimageDiffCondition j d₀

def ArithmeticAbelianHeightsCondition_256 : Prop :=
  IteratedPreimageBaseChangeCondition.{u} → IteratedPreimageDiffCondition_2.{u} → FlatBaseChangeCondition.{u}

def NonZeroDivisorsSubmoduleIdentity : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B) (x : B) (d₀ : ℤ) (k : ℕ),
    x ∈ nonZeroDivisors B → (∀ d, d₀ ≤ d → ∀ y : C.submoduleIdentity d, x • y = 0 → y = 0) →
    (∀ j < k, C.IteratedPreimageDiffCondition j d₀) →
    ∀ j < k, (C.baseChangeImpl (Ideal.Quotient.mk (Ideal.span {x}))).IteratedPreimageDiffCondition j d₀

def BaseChangeAlgebraMapCondition_2 : Prop :=
  ∀ (ι B B' : Type u) [CommRing B] [CommRing B'] [Algebra B B'] (C : RankTwistDiffVertexData ι B)
    (d : ℤ), Nonempty ((C.baseChangeImpl (algebraMap B B')).submoduleIdentity d ≃ₗ[B'] B' ⊗[B] C.submoduleIdentity d)

def ArithmeticAbelianHeightsCondition_408 : Prop :=
  IteratedPreimageBaseChangeCondition.{u} → IteratedPreimageDiffCondition_2.{u} → BaseChangeAlgebraMapCondition_2.{u}

def IsNoetherianRingFlatCondition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (C : RankTwistDiffVertexData ι B)
    (d : ℤ), Module.Flat B (C.submoduleIdentity d) →
    Module.Projective B (C.submoduleIdentity d) ∧ Module.Finite B (C.submoduleIdentity d)

def ArithmeticAbelianHeightsCondition_361 : Prop := FreeIteratedPreimageCondition.{u} → IsNoetherianRingFlatCondition.{u}

def IsNoetherianRingMatrixCondition : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (c : ℕ) (algebraMapIdentity_3 : Fin c → ℤ) (D' : Matrix (Fin b) (Fin c) (MvPolynomial ι B)),
      (∀ k l, D' k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = algebraMapIdentity_3 l - tb k ∧ (D' k l).IsHomogeneous n) ∧
      D * D' = 0 ∧ ∀ v, D.mulVec v = 0 → ∃ u, D'.mulVec u = v

def IsNoetherianRingMatrixCondition_2 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] [IsNoetherianRing B] (a b : ℕ)
    (D : Matrix (Fin a) (Fin b) (MvPolynomial ι B)) (ta : Fin a → ℤ) (tb : Fin b → ℤ),
    (∀ k l, D k l ≠ 0 → ∃ n : ℕ, (n : ℤ) = tb l - ta k ∧ (D k l).IsHomogeneous n) →
    ∃ (C : RankTwistDiffVertexData ι B) (h₀ : C.rank 0 = a) (h₁ : C.rank 1 = b),
      (∀ k, C.twist 0 k = ta (Fin.cast h₀ k)) ∧ (∀ l, C.twist 1 l = tb (Fin.cast h₁ l)) ∧
      (∀ k l, C.diff 0 k l = D (Fin.cast h₀ k) (Fin.cast h₁ l)) ∧ ∀ j d₀, C.IteratedPreimageDiffCondition j d₀

def ArithmeticAbelianHeightsCondition_346 : Prop := IsNoetherianRingMatrixCondition.{u} → IsNoetherianRingMatrixCondition_2.{u}

end Arithmetic.AbelianHeights.UniformCechExactness
