module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Variety
public import P.VarietiesOverNumberFields.KaehlerDifferentials.AbcStatementCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry NumberField Module IsLocalRing Arithmetic.V.SchemeSetting Variety

def foldrInProof_2 {S R ι : Type} [CommRing S] [CommRing R] [Algebra S R] (δ : ι → Derivation S R R) (L : List ι) (h : R) :
    R := L.foldr (fun i x => δ i x) h

def arithmeticEqMvPolynomial {S R : Type} [CommRing S] [CommRing R] [Algebra S R] {n : ℕ} (δ : Fin n → Derivation S R R) (u : Fin n → R) :
    R := (Matrix.of fun i j => δ j (u i)).det

def DominatesImpl {K : Type} [Field K] (O : ValuationSubring K) {A : Type} [CommRing A] [IsLocalRing A] (ρ : A →+* K) :
    Prop := (∀ a, ρ a ∈ O) ∧ ∀ a ∈ maximalIdeal A, O.valuation (ρ a) < 1

def ArithmeticCondition_2 {K ι : Type} [Field K] (O : ValuationSubring K) (t : ι → K) : Prop :=
  (∀ q : ℚ, (q : K) ∈ O) ∧ ∀ j, t j ∈ O

def LinearOrderedCommGroupWithZeroInProof_2 : Prop := ∀ (R Γ : Type) [CommRing R] [LinearOrderedCommGroupWithZero Γ] (v : Valuation R Γ) (r : ℕ)
  (δ : Fin r → Derivation ℤ R R) (z : Fin r → R) (h : R), (∀ a, v a ≤ 1) → (∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) →
  IsUnit (arithmeticEqMvPolynomial δ z) → Associated h (∏ i, z i) → ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (arithmeticEqMvPolynomial δ fun m => foldrInProof_2 δ (L m) h) ≠ 0 ∧
      ∏ m, v (foldrInProof_2 δ (L m) h) ≤ v h * v (arithmeticEqMvPolynomial δ fun m => foldrInProof_2 δ (L m) h)

def FormallySmoothDerivationCondition : Prop := ∀ (A R : Type) [CommRing A] [CommRing R] [Algebra A R] [Algebra.FormallySmooth A R]
  (d : Derivation ℤ A A), ∃ δ : Derivation ℤ R R, ∀ a, δ (algebraMap A R a) = algebraMap A R (d a)

def IdealDerivationCondition : Prop := ∀ (R : Type) [CommRing R] (I : Ideal R) (d : Derivation ℤ R R),
  ∃ δ : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R), ∀ a, δ (algebraMap R _ a) = algebraMap R _ (d a)

def IsLocalRingFlatCondition : Prop := ∀ (A R K : Type) [CommRing A] [IsLocalRing A] [CommRing R] [IsLocalRing R] [Algebra A R]
  [Module.Flat A R] [IsLocalHom (algebraMap A R)] [Field K] (ρ : A →+* K) (O : ValuationSubring K), DominatesImpl O ρ →
    ∃ (L : Type) (_ : Field L) (O' : ValuationSubring L) (ι : K →+* L) (ρ' : R →+* L),
      ρ'.comp (algebraMap A R) = ι.comp ρ ∧ DominatesImpl O' ρ' ∧ O'.comap ι = O

def IsLocalRingDerivationCondition : Prop := ∀ (R : Type) [CommRing R] [IsLocalRing R] (n r : ℕ) (δ : Fin n → Derivation ℤ R R)
  (p : Fin n → R) (z : Fin r → R), Ideal.span (Set.range p) = maximalIdeal R → IsUnit (arithmeticEqMvPolynomial δ p) →
    IsPartOfParameters z → ∃ l : Fin r ↪ Fin n, IsUnit (arithmeticEqMvPolynomial (δ ∘ l) z)

def IsLocalRingValuationSubringCondition : Prop := ∀ (A K : Type) [CommRing A] [IsLocalRing A] [Field K] (ρ : A →+* K) (O : ValuationSubring K)
  (n : ℕ) (d : Fin n → Derivation ℤ A A) (y p : Fin n → A) (h : A), DominatesImpl O ρ →
  (∀ i l, d l (y i) = if i = l then 1 else 0) → Ideal.span (Set.range p) = maximalIdeal A → IsUnit (arithmeticEqMvPolynomial d p) →
  ρ h ≠ 0 → HasNormalCrossings h → ∃ u : Fin n → A,
    (∀ i, (∃ l, u i = y l) ∨ ∃ L : List (Fin n), L.length < n ∧ u i = foldrInProof_2 d L h) ∧ ρ (arithmeticEqMvPolynomial d u) ≠ 0 ∧
      ∏ i, O.valuation (ρ (u i)) ≤ O.valuation (ρ h) * O.valuation (ρ (arithmeticEqMvPolynomial d u))

def ArithmeticCondition_119 : Prop := LinearOrderedCommGroupWithZeroInProof_2 → FormallySmoothDerivationCondition → IdealDerivationCondition → IsLocalRingFlatCondition → IsLocalRingDerivationCondition →
  IsLocalRingValuationSubringCondition

def ValuationSubringAlgebraMapCondition_7 : Prop := ∀ (k : Type) [Field k] (V : Variety k) (O : ValuationSubring V.K),
  (∀ c : k, algebraMap k V.K c ∈ O) → ∃ x : V.X, ∀ f, RegAt x f → f ∈ O

def IsDomainIsFractionRingCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (x : V.X) (f : V.K),
  x ∈ U.1 → RegAt x f → ∃ a b : V.K, (∀ y ∈ U.1, RegAt y a ∧ RegAt y b) ∧ IsUnitAt x b ∧ b * f = a

def AffineOpensCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens), (∃ x, x ∈ U.1) →
  ∃ (s : ℕ) (t : Fin s → V.K), IdealMvPolynomialAevalEqZeroLinear U t

def AffineOpensValuationSubringCondition_2 : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → (∀ f, (∀ x ∈ U.1, RegAt x f) → f ∈ O) → ∃ x ∈ U.1, IsClosed ({x} : Set V.X) ∧
    ∃ O' ≤ O, DominatesImpl O' (algebraMap (V.X.presheaf.stalk x) V.K)

def AffineOpensDimCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k) (U : V.X.affineOpens) (s : ℕ) (t : Fin s → V.K)
  (x : V.X), IdealMvPolynomialAevalEqZeroLinear U t → x ∈ U.1 → ∃ I : Fin V.dim → Fin s,
    LinearIndependent V.K (fun l => KaehlerDifferential.D k V.K (t (I l))) ∧ ∀ f, RegAt x f →
      ∃ c : Fin V.dim → V.K, (∀ l, RegAt x (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (t (I l))

def NumberFieldIsClosedCondition : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (x : V.X),
  IsClosed ({x} : Set V.X) → ∃ p : Fin V.dim → V.X.presheaf.stalk x, Ideal.span (Set.range p) = maximalIdeal _ ∧
    ∀ f, RegAt x f → ∃ c : Fin V.dim → V.K, (∀ l, RegAt x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (algebraMap _ V.K (p l))

def RankDimCondition : Prop := ∀ (k : Type) [Field k] (V : Variety k), Module.rank V.K Ω[V.K⁄k] = V.dim

def NumberFieldAffineOpensCondition_3 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K D : V.Divisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ h : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → IdealMvPolynomialAevalEqZeroLinear U t → K.RegAtEqnCondition ω → K.EqnCondition_3 U κ → D.IsClosedPresheafCondition →
  D.EqnCondition_3 U h → ArithmeticCondition_2 O t → ∃ (I : Fin V.dim → Fin s) (d : Fin V.dim → Derivation k V.K V.K)
    (u : Fin V.dim → V.K), (∀ i l, d l (t (I i)) = if i = l then 1 else 0) ∧ (∃ c ∈ O, κ⁻¹ • ω = c • dimInProof_4 (t ∘ I)) ∧
      (∀ i, (∃ l, u i = t l) ∨ ∃ L : List (Fin V.dim), L.length < V.dim ∧ u i = foldrInProof_2 d L h) ∧
        1 ≤ O.valuation (h * arithmeticEqMvPolynomial d u / ∏ i, u i)

def NumberFieldAffineOpensCondition_2 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : Variety k) (U : V.X.affineOpens) (s : ℕ)
  (t : Fin s → V.K) (K : V.Divisor) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (κ : V.K) (O : ValuationSubring V.K),
  (∃ x, x ∈ U.1) → IdealMvPolynomialAevalEqZeroLinear U t → K.RegAtEqnCondition ω → K.EqnCondition_3 U κ → ArithmeticCondition_2 O t →
    ∃ I : Fin V.dim → Fin s, ∃ c ∈ O, κ⁻¹ • ω = c • dimInProof_4 (t ∘ I)

def ArithmeticCondition_248 : Prop := IsLocalRingValuationSubringCondition → AffineOpensValuationSubringCondition_2 → AffineOpensDimCondition → NumberFieldIsClosedCondition → RankDimCondition →
  KaehlerDifferentialAlgebraMap → NumberFieldAffineOpensCondition_3

def ArithmeticCondition_233 : Prop := AffineOpensValuationSubringCondition_2 → AffineOpensDimCondition → KaehlerDifferentialAlgebraMap → NumberFieldAffineOpensCondition_2

def ArithmeticCondition_202 : Prop := IsDomainIsFractionRingCondition → AffineOpensDimCondition

end Arithmetic.CompleteVarieties
