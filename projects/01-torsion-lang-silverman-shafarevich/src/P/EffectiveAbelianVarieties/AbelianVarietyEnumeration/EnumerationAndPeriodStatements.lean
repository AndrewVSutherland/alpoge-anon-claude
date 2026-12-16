import P.EffectiveAbelianVarieties.ComputableUniformBounds.FoundationsLemmas

namespace AbelianVarietyEnumeration

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height Module Matrix

abbrev Algebraic := AlgebraicClosure ℚ

abbrev Ground := IntermediateField ℚ Algebraic

structure AbelianVariety (K : Ground) extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m : ℕ}

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety

variable (A : AbelianVariety K)

abbrev PointImpl (i : K →+* R) : Type := Over.mk (specMap i) ⟶ A.X

noncomputable def dimension : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def MvPolynomialSubtypeCondition (w : HeightOneSpectrum (𝓞 K)) : Prop := ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic →+* PadicAlgCl p)
  (s : Algebraic ≃ₐ[K] Algebraic) (n : ℕ) (P : A.PointImpl (algebraMap K Algebraic)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) → (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap (s : Algebraic →+* Algebraic) ≫ P.left = P.left

def GrpOverCondition_2 [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop := ∃ G : Grp (Over _), IsProper G.X.hom ∧
  Nonempty (A.toGrp ≅ (Over.pullback (specMap (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def DimCondition_2 (b n : ℕ) : Prop := A.dimension ≤ b ∧ ∀ w, (n.factorial : 𝓞 K) ∉ w.asIdeal → A.MvPolynomialSubtypeCondition w

structure Charts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  matrixIdentityEqOne : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i → ⊤ ≤ P ⁻¹ᵁ domain j →
    value P _ (ratio j k) = value P _ (ratio j i) * value P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K, ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.PointImpl e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value P.left (domain j) s = p.eval₂ e fun i => value P.left _ (ratio j i)

def Charts.EtaleCoordinates_2 {A : AbelianVariety K} (c : A.Charts m) (P : A.PointImpl (algebraMap K Algebraic))
    (y : Fin m → Algebraic) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value P.left _ (c.ratio j i)

def SmulBoxSpanDisjointUnionRightData (o : Fin m → Algebraic) (Z : Set (Fin m → Algebraic)) : Prop :=
  ∃ c : A.Charts m, c.EtaleCoordinates_2 1 o ∧ ∀ y, (∃ P, c.EtaleCoordinates_2 P y) ↔ y ≠ 0 ∧ y ∈ Z

def IsPeriodLattice (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.dimension → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.PointImpl σ)) (U : _) (t : Fin A.dimension → Γ(A.X.left, U)), u.ker = Λ ∧ Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value (u z).toMul.left U (t i)) (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety

def SiegelImpl (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def addSubgroupInProof_3 (Ω : SiegelImpl g) : Set (Fin g → ℂ) := .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def MatrixAddSubgroupCondition (Λ : AddSubgroup (Fin g → ℂ)) (Ω : SiegelImpl h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω, Q *ᵥ z ∈ Λ

def ElimCondition_2 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : SiegelImpl g) (k : ℕ) : Prop := ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ addSubgroupInProof_3 Ω) ∧ ∀ z ∈ addSubgroupInProof_3 Ω, k • N *ᵥ z ∈ Λ

noncomputable def expInProof_5 (Ω : SiegelImpl g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def GroundNumberFieldCondition_3 (Ω : SiegelImpl g) (D : ℕ) (H : ℝ) : Prop := ∃ (L : Ground) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), expInProof_5 Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def CharZeroIntermediateFieldCondition_2 (c : ℕ × ℕ × ℕ → ℕ) : Prop := ∀ (K : Ground) [NumberField K] (A : AbelianVariety K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.MvPolynomialSubtypeCondition w) → A.IsPeriodLattice σ Λ → k ≠ 0 → let D := c (A.dimension, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : SiegelImpl (8 * A.dimension), MatrixAddSubgroupCondition Λ Ω ∧ GroundNumberFieldCondition_3 Ω D H) ∧ ∀ Ω, ElimCondition_2 Λ Ω k → GroundNumberFieldCondition_3 Ω D H

def MatrixDerivationCondition (b n : ℕ) (K : Ground) [NumberField K] : Prop := finrank ℚ K ≤ min b n ∧ (discr K).natAbs ≤ n

def LogHeightFoldrCondition [NumberField K] (H : ℕ) (L : List (List ℤ)) (x : K) : Prop :=
  logHeight₁ x ≤ H ∧ ∃ l ∈ L, (∃ a ∈ l, a ≠ 0) ∧ l.foldr (fun (a : ℤ) s => a + x * s) 0 = 0

variable (β : ℕ → ℕ)

def EvalMvPolynomialCondition : Prop := ∃ (H : ℕ → ℕ) (L : ℕ → List (List ℤ)), Computable H ∧ Computable L ∧
  ∀ n (K : Ground) [NumberField K] (A : AbelianVariety K), MatrixDerivationCondition (β n) n K → A.DimCondition_2 (β n) n →
    ∃ m ≤ H n, ∃ d ≤ H n, ∃ (o : Fin m → K) (F : Set ((Fin d → Fin m) → K)), (∀ i, LogHeightFoldrCondition (H n) (L n) (o i)) ∧
      (∀ Q ∈ F, ∀ t, LogHeightFoldrCondition (H n) (L n) (Q t)) ∧ A.SmulBoxSpanDisjointUnionRightData (o ·) {y | ∀ Q ∈ F, ∑ t, Q t * ∏ j, y (t j) = 0}

def CountImpl : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ n (K : Ground) [NumberField K], MatrixDerivationCondition (β n) n K →
  ∃ l : List (AbelianVariety K), l.length ≤ H n ∧ ∀ A : AbelianVariety K, A.DimCondition_2 (β n) n →
    ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

def ComputableGroundCondition : Prop := ∃ H : ℕ → ℕ, Computable H ∧
  ∀ n (K : Ground) [NumberField K] (A : AbelianVariety K) σ Λ, MatrixDerivationCondition (β n) n K → A.DimCondition_2 (β n) n →
    A.IsPeriodLattice σ Λ → ∃ Ω, ElimCondition_2 Λ Ω (H n).factorial ∧ GroundNumberFieldCondition_3 Ω (H n) (H n)

def AbelianVarietyFactsAndExamples : Prop := (∀ (K : Ground) [NumberField K] (A : AbelianVariety K), (∀ w, A.GrpOverCondition_2 w → A.MvPolynomialSubtypeCondition w) ∧
  {w | ¬ A.MvPolynomialSubtypeCondition w}.Finite ∧ (∀ σ, ∃ Λ, A.IsPeriodLattice σ Λ) ∧
    ∀ (B : AbelianVariety K) m o (Z : Set (Fin m → _)), A.SmulBoxSpanDisjointUnionRightData o Z → B.SmulBoxSpanDisjointUnionRightData o Z → Nonempty (A.toGrp ≅ B.toGrp)) ∧
  ∀ g, ∃ (K : Ground) (_ : NumberField K) (A : AbelianVariety K), A.dimension = g ∧
    ∃ σ Λ Ω, A.IsPeriodLattice σ Λ ∧ ElimCondition_2 Λ Ω 1

def CMFieldPropertiesRangeSumCondition : Prop := AbelianVarietyFactsAndExamples ∧
  (IsWeightedHomogeneousLogHeightTheory.valuationInProof → (∃ c, CharZeroIntermediateFieldCondition_2 c) ∧ ∀ b, EvalMvPolynomialCondition (fun _ => b) ∧ CountImpl (fun _ => b) ∧ ComputableGroundCondition fun _ => b) ∧
  (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → (∃ c, Computable c ∧ CharZeroIntermediateFieldCondition_2 c) ∧ EvalMvPolynomialCondition id ∧ CountImpl id ∧ ComputableGroundCondition id)

def XIdentityGetCondition (x : List Algebraic × List (List (Algebraic × List ℕ))) (A : AbelianVariety K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
    A.SmulBoxSpanDisjointUnionRightData x.1.get {y | ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def AlgebraicNumbersComputableCondition [Primcodable Algebraic] : Prop := ∃ L : Algebraic × ℕ → List _, Computable L ∧
  ∀ α n [NumberField ℚ⟮α⟯], 2 ≤ n → MatrixDerivationCondition (β n) n ℚ⟮α⟯ →
    (∀ x ∈ L (α, n), ∃ A : AbelianVariety ℚ⟮α⟯, A.DimCondition_2 (β n) n ∧ XIdentityGetCondition x A) ∧
      ∀ A : AbelianVariety ℚ⟮α⟯, A.DimCondition_2 (β n) n → ∃ x ∈ L (α, n), XIdentityGetCondition x A

def ComputableAlgebraicNumbersCondition [Primcodable Algebraic] : Prop :=
  (Computable₂ fun a b : Algebraic => a + b) ∧ Computable₂ fun a b : Algebraic => a * b

def PrimcodableAlgebraicNumbersCondition : Prop := (∃ _ : Primcodable Algebraic, ComputableAlgebraicNumbersCondition) ∧ ∀ [Primcodable Algebraic],
  ComputableAlgebraicNumbersCondition → (IsWeightedHomogeneousLogHeightTheory.valuationInProof → ∀ b, AlgebraicNumbersComputableCondition fun _ => b) ∧ (IsWeightedHomogeneousLogHeightTheory.ComputableCondition → AlgebraicNumbersComputableCondition id)

end AbelianVarietyEnumeration
