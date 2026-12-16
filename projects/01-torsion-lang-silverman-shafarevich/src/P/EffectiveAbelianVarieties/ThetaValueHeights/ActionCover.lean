import P.EffectiveAbelianVarieties.RationalPeriodLattices.AddSubgroup
import P.EffectiveAbelianVarieties.TraceHeightBounds.FactorialComputableCondition
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldRingHomCondition

namespace ExplicitAbelianVarieties

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module CategoryTheory

def FilterAtTopCondition_4 {g : ℕ} {ι : Type} (F : ι → V (Fin g) → ℂ) (a : V (Fin g)) (η : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ j : ℕ in Filter.atTop, ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : ι → L),
    IdealSpanCondition i y (F · (j • a)) → logHeight y ≤ finrank ℚ L * ((η + ε) * j ^ 2)

noncomputable def valuationIdentity_18 {g : ℕ} (N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : toLexInProof (Fin g) N) (a : V (Fin g)) : ℂ :=
  valuationIdentity_4 N Ω ((N : ℝ) • a) b

namespace SubgroupRingAutMatrixActionData

variable {g k g' k' : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : SubgroupRingAutMatrixActionData g k Γ)

noncomputable def addSubgroupInProof_3 : AddSubgroup (V (Fin g)) := X.lattice.map toFunMapAdd.toAddMonoidHom

def ArithmeticAbelianHeightsCondition_4 (σ : Γ) (a a' : V (Fin g)) : Prop := ∀ r ≠ 0, Even r → ∃ κ : ℂ, κ ≠ 0 ∧ ∀ F F',
  ActionCondition X.Ω X.lattice (r ^ 2) F → ActionCondition X.Ω X.lattice (r ^ 2) F' →
    ActionCondition_2 σ.1 (X.action σ) F F' → σ.1 (F a) = κ * F' a'

def ArithmeticAbelianHeightsCondition_2 (a : V (Fin g)) : Prop := ∀ σ, X.ArithmeticAbelianHeightsCondition_4 σ a a

def DifferentiableOnIccCondition (σ : Γ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop :=
  ∃ d : ℂ, d ≠ 0 ∧ ∀ l, ActionCondition_2 σ.1 (X.action σ) (F l) (d • F l)

structure NeZeroEvenEvenActionData (r : ℕ) {ι : Type} (F : ι → V (Fin g) → ℂ) : Prop where
  ne_zero : r ≠ 0
  even : Even r
  form : ∀ l, ActionCondition X.Ω X.lattice (r ^ 2) (F l)
  comapBound : ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ σ ∈ H, X.DifferentiableOnIccCondition σ F

def FilterAtTopCondition (a : V (Fin g)) (η : ℝ) : Prop := 0 ≤ η ∧ ∀ (r : ℕ) (ι : Type) [Fintype ι] (F : ι → V (Fin g) → ℂ),
  X.NeZeroEvenEvenActionData r F → FilterAtTopCondition_4 F a (r ^ 2 * η)

structure Hom (Y : SubgroupRingAutMatrixActionData g' k' Γ) (X : SubgroupRingAutMatrixActionData g k Γ) where
  mvPolynomialDistinct : ZmultiplesCarrier (Fin g') →ₗ[ℚ] ZmultiplesCarrier (Fin g)
  real : V (Fin g') →ₗ[ℝ] V (Fin g)
  hRealIdentity : ∀ a, real (existsEncArr a) = existsEncArr (mvPolynomialDistinct a)
  linear : ∃ N : Matrix (Fin g) (Fin g') ℂ, ∀ a, mapsToIdentity X.Ω (real a) = N *ᵥ mapsToIdentity Y.Ω a
  lattice : ∀ a ∈ Y.lattice, mvPolynomialDistinct a ∈ X.lattice
  action : ∀ σ (a a' : ZmultiplesCarrier (Fin g')), Y.action σ a = a' → X.action σ (mvPolynomialDistinct a) = mvPolynomialDistinct a'

variable {X} in
structure Hom.IsometrySymRealActionData {Y : SubgroupRingAutMatrixActionData g' k' Γ} (φ : Hom Y X) : Prop where
  isometry : ∀ a b, sym (φ.real a) (φ.real b) = sym a b
  reflects : ∀ a, φ.mvPolynomialDistinct a ∈ X.lattice → a ∈ Y.lattice

def LatticeCondition_4 (r : ℕ) (a : V (Fin g)) : Prop :=
  ∀ F, ActionCondition X.Ω X.lattice (r ^ 2) F → (∀ j : ℕ, F (j • a) = 0) → F = 0

def ActionCondition_3 (σ : Γ) (p : ℕ) : Prop := ∀ (n : ℕ) y, ¬ p ∣ n → n • y = 0 → X.action σ y = y

def AlgebraicNumbersPrimeCondition (S : Finset ℕ) : Prop := ∀ (e : AlgebraicNumbers →+* ℂ) (p : ℕ) [Fact p.Prime] (ι : AlgebraicNumbers →+* PadicAlgCl p) (σ : Γ)
  (γ : RingAut AlgebraicNumbers), p ∉ S → (∀ z, σ.1 (e z) = e (γ z)) → SubalgebraMatrixCondition ι 1 γ → X.ActionCondition_3 σ p

structure NumberFieldLogHeightCondition_3 (D : ℕ) (H : ℝ) : Prop where
  intermediateFieldInProof_3 : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L),
    IdealSpanCondition i y (intermediateFieldInProof_3 8 X.Ω) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H
  idealNeZero : ∃ S, X.AlgebraicNumbersPrimeCondition S ∧ 1 + ∑ p ∈ S, Real.log p ≤ H

def AddSubgroupRealCondition (a : V (Fin g)) (B : ℕ) (η : ℝ) : Prop := ∃ ν, 0 < ν ∧ ν ≤ B ∧ (ν • a ∈ X.addSubgroupInProof_3 ∨ ∃ g' ≤ g, ∃ k' ≤ B,
  ∃ (Y : SubgroupRingAutMatrixActionData g' k' Γ) (φ : Hom Y X) (b : _), φ.IsometrySymRealActionData ∧ ν • a - φ.real b ∈ X.addSubgroupInProof_3 ∧ Y.NumberFieldLogHeightCondition_3 B (B * η))

end SubgroupRingAutMatrixActionData

structure MatrixLinearCoverActionData {K : snocLast} {A : OverSpecGrpGaloisData K} {σ : K →+* ℂ} {m g : ℕ} (c : MatrixLinearIndependentCondition A.X (Fin m))
    (u : (Fin g → ℂ) →+ Pt A σ) (k : ℕ) where
  Ω : Matrix (Fin g) (Fin g) ℂ
  linear : Matrix (Fin g) (Fin g) ℂ
  cover : V (Fin g) →+ Pt A σ
  form : Fin m → V (Fin g) → ℂ
  pNeEval : subringMvPolynomial Ω
  det_ne_zero : linear.det ≠ 0
  ne_zero : k ≠ 0
  baseIdentity : ∀ a, cover a = u (linear *ᵥ mapsToIdentity Ω a)
  kernel : ∀ a, cover a = 0 → ∃ l, a = weierstrassPIdentity l
  exponent : ∀ l, cover (k • weierstrassPIdentity l) = 0
  valueIdentity : ∀ a, c.AevalIdentityCondition (cover a).xIdentity_2 (form · a)
  subalgebraBall : ∀ i, OpensDifferentiableAtToMulData Ω 1 (form i)
  periodic : ∀ l, cover l = 0 → ∃ χ : ℂ, ∀ i, algebraicIndependentEqZero 1 l (form i) = χ • form i

namespace MatrixLinearCoverActionData

variable {K : snocLast} {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ} {m g k : ℕ} {c : MatrixLinearIndependentCondition A.X (Fin m)}
  {u : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))} (Z : MatrixLinearCoverActionData c u k)

def infinitePlaceEqZero (i : Fin 4 → Fin m) (a : V (Fin g)) : ℂ :=
  Z.form (i 0) a * Z.form (i 1) (-a) * (Z.form (i 2) a * Z.form (i 3) (-a))

def MatrixAlgCondition (σ : RingAut ℂ) (a a' : V (Fin g)) : Prop := (Z.cover a').xIdentity_2 = specMapImpl (σ : ℂ →+* ℂ) ≫ (Z.cover a).xIdentity_2

structure MeasureMassUnivIntegrableData (X : SubgroupRingAutMatrixActionData g k (submoduleMatrix_2 (e '' K))) : Prop where
  period : X.Ω = Z.Ω
  periods : ∀ a, a ∈ X.addSubgroupInProof_3 ↔ Z.cover a = 0
  action : ∀ σ (a a' : ZmultiplesCarrier (Fin g)), X.action σ a = a' ↔ Z.MatrixAlgCondition σ.1 (existsEncArr a) (existsEncArr a')

def CoverXIdentityCondition (P : Pt A (RingHom.id K)) (a : V (Fin g)) : Prop :=
  (Z.cover a).xIdentity_2 = specMapImpl (e.comp (algebraMap K AlgebraicNumbers)) ≫ P.xIdentity_2

end MatrixLinearCoverActionData

section Bounds

open Finset

def factorialInProof_35 (g k d : ℕ) : ℕ := (d * factorialInProof_15 g k (2 * factorialInProof g)).factorial

variable (e C : ℕ → ℕ → ℕ)

def rangeBound_7 (g N d : ℕ) : ℕ := ((List.range (d + 1)).map fun t => boundInProof_2 (e t) g N (denseComputable g N d)).sum +
  (1 + sumInProof_2 (3 ^ (1 + rangeBound_4 e C g N d * 2 + 4 ^ g * d + d)))

def rangeRangeBound (d t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  (rangeBound_7 e C g (2 * factorialInProof g) (factorialInProof_35 g k d) + 2) * (2 * factorialInProof g) ^ 2).factorial

def rangeFactorial_7 (d t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * factorialInProof g
  let D := factorialInProof_35 g k d
  (computableInProof_4 D + 2 * 64 ^ g + 2) * (((16 * (N * k) ^ 2) ^ g) ^ 2 + (4 ^ g * D + 2) * sumRangeBound e C g N D) *
    (D * N ^ 2) + D

def hcoeffHnorm_2 (d G : ℕ) (x : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let δ := (factorialInProof_11 (G + x.1 + rangeRangeBound e C d (G + x.1))).factorial
  (x.1 * x.1 * δ, x.2.1 * δ, x.2.2 + x.1 + x.2.1 + x.2.1 ^ 2 * rangeFactorial_7 e C d (G + x.1))

def hcoeffHnorm (G d : ℕ) : ℕ := ((hcoeffHnorm_2 e C d G)^[G + 1] (1, 1, 1)).2.2

def hcoeffHnorm_3 (g d : ℕ) : ℕ := 128 * (d + 1) * hcoeffHnorm e C (8 * g) d

end Bounds

end ExplicitAbelianVarieties
