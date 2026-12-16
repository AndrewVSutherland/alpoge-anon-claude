module
public import P.ThetaIntegralModels.UniformCechExactness.ArithmeticAbelianHeightsCondition2
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace Arithmetic.AbelianHeights.UniformCechExactness

open MvPolynomial RankTwistDiffVertexData

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def RankTwistDiffVertexData.submoduleRank (C : RankTwistDiffVertexData ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → addMonoidAlgebra_2 ι B) where
  carrier := {v | ∀ l, RenamingDisjointCondition J (v l) ∧ CoeffSupportCondition_2 (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} hvImpl hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (hvImpl l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (hvImpl l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v hvImpl l := by
    constructor
    · intro a ha i hi
      exact (hvImpl l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (hvImpl l).2 a (Finsupp.support_smul ha)

abbrev RankTwistDiffVertexData.SubmoduleRankSubmoduleCarrier (C : RankTwistDiffVertexData ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.submoduleRank 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (mvPolynomialInProof_123 ι B))).restrictScalars B)
    (C.submoduleRank 1 J d)).comap (C.submoduleRank 0 J d).subtype

def InjectiveLinearMapCondition_2 : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def IdealMvPolynomialCondition_46 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : RankTwistDiffVertexData ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.SubmoduleRankSubmoduleCarrier J d)

def LinearOrderCardCondition_6 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.RankFilterCardCondition 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.SubmoduleRankSubmoduleCarrier J m)) →
    Module.Flat B (C.submoduleIdentity m)

def ArithmeticAbelianHeightsCondition_350 : Prop := InjectiveLinearMapCondition_2.{u} → LinearOrderCardCondition_6.{u}

def LinearOrderIdealCondition_6 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : RankTwistDiffVertexData ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.IteratedPreimageDiffCondition j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.submoduleIdentity d)

end Arithmetic.AbelianHeights.UniformCechExactness
