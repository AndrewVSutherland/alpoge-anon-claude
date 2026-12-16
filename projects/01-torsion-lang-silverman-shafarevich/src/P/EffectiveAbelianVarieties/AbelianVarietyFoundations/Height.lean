import P.EffectiveAbelianVarieties.AbelianVarietyFoundations.AbelianVariety

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain Height Module Matrix Filter

variable {K : Ground} {g h m : ℕ}

namespace AbelianVariety

variable {A : AbelianVariety K}

abbrev AlgOfSizeQuotOfSizeCondition (A : AbelianVariety K) : Type := A.Point (RingHom.id K)

def Charts.DomainValueCondition (c : A.Charts m) (P : A.AlgOfSizeQuotOfSizeCondition) (y : Fin m → K) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ y j ≠ 0 ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

noncomputable def Charts.heightImpl [NumberField K] (c : A.Charts m) (P : A.AlgOfSizeQuotOfSizeCondition) : ℝ :=
  sInf {t | ∃ y, c.DomainValueCondition P y ∧ t = logHeight y / finrank ℚ K}

def Charts.TendstoHeightCondition [NumberField K] (c : A.Charts m) (P : A.AlgOfSizeQuotOfSizeCondition) (q : ℝ) : Prop :=
  Tendsto (fun j : ℕ => (c.heightImpl (P ^ j) + c.heightImpl (P ^ j)⁻¹) / (2 * j ^ 2)) atTop (nhds q)

def IsDense (S : Set A.AlgOfSizeQuotOfSizeCondition) : Prop :=
  ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ Q ∈ S, ⊤ ≤ Q.left ⁻¹ᵁ O

def submoduleInProof_229 (P : A.AlgOfSizeQuotOfSizeCondition) : Set A.AlgOfSizeQuotOfSizeCondition := .range fun j : ℤ => P ^ j

def submoduleInProof_155 (P : A.AlgOfSizeQuotOfSizeCondition) : Set A.AlgOfSizeQuotOfSizeCondition := .range fun f : A.toGrp ⟶ A.toGrp => P ≫ f.hom.hom

end AbelianVariety

open AbelianVariety

def MatrixAddSubgroupCondition_7 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : SiegelImpl h) (k : ℕ) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = k • 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω, Q *ᵥ z ∈ Λ

def ArithmeticAbelianHeightsCondition_39 (c : ℕ → ℕ → ℕ)
    (p : ∀ {K : Ground} [NumberField K] {A : AbelianVariety K}, A.AlgOfSizeQuotOfSizeCondition → ℝ → ℕ → Prop) : Prop :=
  ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) m (X : A.Charts m) (P : A.AlgOfSizeQuotOfSizeCondition) (q : ℝ),
    X.TendstoHeightCondition P q → p P q (c A.dimension (finrank ℚ K))

def AbelianVarietyCondition_2 (c : ℕ → ℕ → ℕ) : Prop := ArithmeticAbelianHeightsCondition_39 c fun P q C => (∃ n, 0 < n ∧ n ≤ C ∧ P ^ n = 1) ∨ 1 ≤ C * q

def IsDenseSubmoduleCondition (c : ℕ → ℕ → ℕ) : Prop := ArithmeticAbelianHeightsCondition_39 c fun {_ _ A} P q C => A.dimension ≠ 0 → IsDense (submoduleInProof_155 P) →
  ∃ S : Finset _, (∀ w ∉ S, A.MvPolynomialSubtypeCondition w) ∧ 1 + ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) ≤ C * q

def IsDenseSubmoduleCondition_3 (c : ℕ → ℕ → ℕ) : Prop := ArithmeticAbelianHeightsCondition_39 c fun {K _ A} P q C => A.dimension ≠ 0 → IsDense (submoduleInProof_155 P) →
  ∀ σ Λ, A.IsPeriodLattice σ Λ → let H := C * (q + Real.log |(discr K : ℝ)|)
    (∃ Ω : SiegelImpl (8 * A.dimension), MatrixAddSubgroupCondition Λ Ω ∧ GroundNumberFieldCondition_3 Ω C H) ∧ ∀ Ω, ElimCondition_2 Λ Ω 1 → GroundNumberFieldCondition_3 Ω C H

def IsDenseSubmoduleCondition_2 (c : ℕ → ℕ → ℕ) : Prop := ArithmeticAbelianHeightsCondition_39 c fun {_ _ A} P q C => A.dimension ≠ 0 →
  IsDense (submoduleInProof_229 P) → ∀ σ Λ, A.IsPeriodLattice σ Λ →
    ∃ h ≤ 8 * A.dimension, ∃ (Ω : SiegelImpl h) (k : ℕ), 0 < k ∧ k ≤ C ∧ MatrixAddSubgroupCondition_7 Λ Ω k ∧ GroundNumberFieldCondition_3 Ω C (C * q)

def GroundNumberFieldCondition_9 : Prop := (∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∃ m, Nonempty (A.Charts m)) ∧
  ∀ P : A.AlgOfSizeQuotOfSizeCondition, submoduleInProof_229 P ⊆ submoduleInProof_155 P ∧ ∀ m (X : A.Charts m), (∃ y, X.DomainValueCondition P y) ∧
    (∀ y, X.DomainValueCondition P y → X.heightImpl P = logHeight y / finrank ℚ K) ∧ ∃ q, X.TendstoHeightCondition P q) ∧
  GroundNumberFieldCondition_6 1 fun A => ∃ P : A.AlgOfSizeQuotOfSizeCondition, IsDense (submoduleInProof_229 P)

end AbelianSetting
