import P.EffectiveAbelianVarieties.CoordinateChartHeights.Isomorphic

namespace ExplicitAbelianVarieties

open Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField CategoryTheory AlgebraicGeometry

abbrev ZModCarrier : Type := ∀ N : ℕ+, ZMod N

abbrev ComplexCarrier (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure MatrixAlternatingPosDefComplexData (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def MatrixTraceCondition_2 (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : subringMatrix j →+ ℤ, ∃ b : subringMatrix j, ∀ a : subringMatrix j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def ComplexCondition_2 (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def ComplexCondition_3 (r r' : Matrix κ κ ZModCarrier) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def ComplexCondition (r : Matrix κ κ ZModCarrier) (c : ZModCarrier) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def MatrixPosDefCondition_8 (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ZModCarrier) (χ : G →* ZModCarrier) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ ComplexCondition (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → ComplexCondition (ρ s) (χ s) E E

end

def AlgebraicNumbersCondition_2 {K : snocLast} (χ : DualCondition K →* ZModCarrier) : Prop :=
  ∀ (s : DualCondition K) (N : ℕ+) (ζ : AlgebraicNumbers), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure AlgebraicNumbersChartOpensComplex {K : snocLast} (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) where
  chartImpl : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chartImpl)
  exp : (Fin g → ℂ) →+ Pt A (e.comp (algebraMap K AlgebraicNumbers))
  period : Matrix (Fin g) (ComplexCarrier g) ℂ
  complex : Matrix (ComplexCarrier g) (ComplexCarrier g) ℝ
  torsion : (ComplexCarrier g → ℚ) →+ MatrixMvPolynomialMatrixZeroLocus A
  law : DualCondition K →* Matrix (ComplexCarrier g) (ComplexCarrier g) ZModCarrier
  dim_eq : dim A = g
  parameterExp : OpensSurjSurjectiveData parameter exp
  periodComplex : BijectiveCondition period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : ComplexCarrier g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, Pt.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  complexCarrier : ∀ (s : DualCondition K) (N : ℕ+) (m m' : ComplexCarrier g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def NumberFieldZModCarrierCondition : Prop := ∀ (K : snocLast) [NumberField K], (∃ χ : DualCondition K →* ZModCarrier, AlgebraicNumbersCondition_2 χ) ∧
  ∀ (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ), Nonempty (AlgebraicNumbersChartOpensComplex A e (dim A)) ∧ ∀ g (F : AlgebraicNumbersChartOpensComplex A e g) (N : ℕ+),
    ∃ Z : Finset AlgebraicNumbers, ∀ s : DualCondition K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def NumberFieldAlgebraicNumbersCondition : Prop := ∀ (K : snocLast) [NumberField K] (A B : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) (F : AlgebraicNumbersChartOpensComplex A e g)
  (F' : AlgebraicNumbersChartOpensComplex B e g) (a : Matrix (ComplexCarrier g) (ComplexCarrier g) ℤ), ComplexCondition_2 F.complex F'.complex a →
    (∀ s, ∃ a', ComplexCondition_2 F.complex F'.complex a' ∧ ComplexCondition_3 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, ComplexCondition_3 (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : MatrixMvPolynomialMatrixZeroLocus A →+ MatrixMvPolynomialMatrixZeroLocus B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def NumberFieldAlgebraicNumbersCondition_10 : Prop := ∀ (K : snocLast) [NumberField K] (A : OverSpecGrpGaloisData K) (e : AlgebraicNumbers →+* ℂ) (g : ℕ) (F : AlgebraicNumbersChartOpensComplex A e g) χ,
  AlgebraicNumbersCondition_2 χ → ∀ E k, MatrixAlternatingPosDefComplexData F.complex E k → MatrixPosDefCondition_8 F.complex F.law χ E

def ComputableMatrixCondition_5 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (subringMatrix j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → MatrixTraceCondition_2 j t.factorial → (∀ s, MatrixAlternatingPosDefComplexData j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : subringMatrix j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → subringMatrix j),
    MatrixAlternatingPosDefComplexData j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def ComputableMatrixCondition_3 : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ZModCarrier) (χ : G →* ZModCarrier) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → MatrixTraceCondition_2 j t.factorial → MatrixAlternatingPosDefComplexData j E t.factorial → MatrixPosDefCondition_8 j ρ χ E →
  (∀ s a, ComplexCondition_2 j j a → ∃ a', ComplexCondition_2 j j a' ∧ ComplexCondition_3 (ρ s) (ρ s) a a') →
  ∃ E', MatrixAlternatingPosDefComplexData j E' (H t).factorial ∧ ∀ s, ComplexCondition (ρ s) (χ s) E' E'

def ComputableNumberFieldCondition_15 : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : snocLast) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (DualCondition K →* G), S.card ≤ B n ∧ ∀ ρ : DualCondition K →* G,
    (∃ Z : Finset AlgebraicNumbers, ∀ s : DualCondition K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : MatrixSubmoduleArithmeticAction K) (E : RankMatrixCondition w) (s : DualCondition K), n < E.p → SubalgebraMatrixCondition E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end ExplicitAbelianVarieties
