import Mathlib
import P.EllipticTranscendence.IsogenyEstimates.AffineHeight

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.G

open NumberField Polynomial

noncomputable section

def l1InProof_2 {σ : Type} (f : MvPolynomial σ ℤ) : ℕ :=
  ∑ m ∈ f.support, (f.coeff m).natAbs

def supportCoeff_7 (f : ℤ[X]) : ℕ :=
  ∑ i ∈ f.support, (f.coeff i).natAbs

def supportNatAbs {ι : Type} (v : ι →₀ ℤ) : ℕ :=
  ∑ x ∈ v.support, (v x).natAbs

def EncArrTopEncData {σ : Type} (f : MvPolynomial σ ℤ) (n : ℕ) : Prop :=
  f.totalDegree ≤ n ∧ l1InProof_2 f ≤ 2 ^ n

def SubmonoidIsLocalizationCondition_2 : Prop :=
  ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A),
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a)

def CharZeroFiniteDimensionalCondition_4 : Prop :=
  ∀ (R K L : Type) [CommRing R] [Field K] [Field L] [CharZero K] [Algebra R K] [Algebra R L]
    [Algebra K L] [IsScalarTower R K L] [FiniteDimensional K L] (D : Derivation R K K),
    ∃! D' : Derivation R L L, ∀ a : K, D' (algebraMap K L a) = algebraMap K L (D a)

def AlgebraMapCondition_10 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (v : AddValuation K (WithTop ℤ)) (π : K) : Prop :=
  (∀ c : κ, c ≠ 0 → v (algebraMap κ K c) = 0) ∧ 0 ≤ v s ∧ v π = 1

def AevalCondition_12 {κ K : Type} [Field κ] [Field K] [Algebra κ K] (s : K)
    (d : Derivation ℤ K K) : Prop :=
  ∀ p : κ[X], ∃ q : κ[X], d (aeval s p) = aeval s q

def CharZeroTranscendentalCondition_19 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AlgebraMapCondition_10 (κ := κ) s v π →
    ∀ d : Derivation ℤ K K, AevalCondition_12 (κ := κ) s d →
      ∀ f : K, v f ≤ v (d f) +
        ((Module.finrank (IntermediateField.adjoin κ {s}) K : ℤ) : WithTop ℤ)

def CharZeroTranscendentalCondition_12 : Prop :=
  ∀ (κ K : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (s : K), Transcendental κ s →
    FiniteDimensional (IntermediateField.adjoin κ {s}) K →
    ∀ (v : AddValuation K (WithTop ℤ)) (π : K), AlgebraMapCondition_10 (κ := κ) s v π →
    ∀ d : Derivation ℤ K K,
      (∀ c : κ, d (algebraMap κ K c) = 0) → d ≠ 0 →
        π / d π * d π = π ∧ ∀ g : K, 0 ≤ v g → 1 ≤ v (π / d π * d g)

def powerSeries_11 {A L : Type} [CommRing A] [CommRing L] [Algebra ℚ L]
    (D : Derivation ℤ A A) (α : A →+* L) (b : A) : PowerSeries L :=
  PowerSeries.mk fun j => ((Nat.factorial j : ℚ)⁻¹) • α ((⇑D)^[j] b)

def DerivationPowerSeriesCondition : Prop :=
  ∀ (A L : Type) [CommRing A] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ A A) (α : A →+* L),
    (∃ Φ : A →+* PowerSeries L, ∀ b, Φ b = powerSeries_11 D α b) ∧
      ∀ b, PowerSeries.derivative (powerSeries_11 D α b) = powerSeries_11 D α (D b)

def DerivationPowerSeriesCondition_2 : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℚ A] (D : Derivation ℤ A A) (b : A),
    powerSeries_11 D (RingHom.id A) (D b) =
      PowerSeries.mk fun j => D (PowerSeries.coeff j (powerSeries_11 D (RingHom.id A) b))

def DerivationSubringCondition_2 : Prop :=
  ∀ (Y L : Type) [CommRing Y] [CommRing L] [Algebra ℚ L] (D : Derivation ℤ Y Y) (S : Set Y),
    Subring.closure S = ⊤ → ∀ Φ : Y →+* PowerSeries L,
      (∀ g ∈ S, PowerSeries.derivative (Φ g) = Φ (D g)) →
        ∀ b, Φ b = powerSeries_11 D ((PowerSeries.constantCoeff (R := L)).comp Φ) b

def DerivationIsUnitCondition : Prop :=
  ∀ (A O : Type) [CommRing A] [CommRing O] (D : Derivation ℤ A A) (α : A →+* O) (t : O) (T : ℕ),
    IsUnit (Nat.factorial T : O) →
      ∃ ψ : A →+* O ⧸ Ideal.span {t ^ T}, ∀ b : A,
        ψ b = Ideal.Quotient.mk _
          (∑ j ∈ Finset.range T, α ((⇑D)^[j] b) * t ^ j * Ring.inverse (Nat.factorial j : O))

def MvPolynomialTotalDegreeCondition_48 : Prop :=
  ∀ (σ ι : Type) (s : Finset ι) (f : ι → MvPolynomial σ ℤ),
    l1InProof_2 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1InProof_2 (f i) ∧
      (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i => (f i).totalDegree

def MvPolynomialTotalDegreeCondition_51 : Prop :=
  ∀ (σ : Type) (f g : MvPolynomial σ ℤ),
    l1InProof_2 (f * g) ≤ l1InProof_2 f * l1InProof_2 g ∧ (f * g).totalDegree ≤ f.totalDegree + g.totalDegree

def MvPolynomialPderivCondition : Prop :=
  ∀ (σ : Type) (i : σ) (f : MvPolynomial σ ℤ),
    l1InProof_2 (MvPolynomial.pderiv i f) ≤ f.totalDegree * l1InProof_2 f ∧
      (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree

def MvPolynomialLamCondition : Prop :=
  ∀ (σ τ : Type) (f : MvPolynomial σ ℤ) (lam : σ → MvPolynomial τ ℤ),
    (∀ M : ℕ, 1 ≤ M → (∀ i, l1InProof_2 (lam i) ≤ M) →
      l1InProof_2 (MvPolynomial.bind₁ lam f) ≤ l1InProof_2 f * M ^ f.totalDegree) ∧
    ((∀ i, (lam i).totalDegree ≤ 1) → (MvPolynomial.bind₁ lam f).totalDegree ≤ f.totalDegree)

def AddValuationCondition : Prop :=
  ∀ (ι : Type) (n h : ℕ) (Ψ : Fin n → ι →₀ ℤ) (i₀ : Fin n),
    (∀ i, supportNatAbs (Ψ i) ≤ 2 ^ h) →
    (∃ v : Fin n → ℚ, v i₀ ≠ 0 ∧ ∀ x : ι, ∑ i, v i * (Ψ i x : ℚ) = 0) →
      ∃ w : Fin n → ℤ, w i₀ ≠ 0 ∧ (∀ i, |w i| ≤ 2 ^ (n * (2 * h + n))) ∧
        ∀ x : ι, ∑ i, w i * Ψ i x = 0

def MvPolynomialTotalDegreeCondition_6 : Prop :=
  ∀ (n : ℕ) (P χ : MvPolynomial (Fin 11) ℤ), χ ≠ 0 → P ∣ χ → χ.totalDegree ≤ n →
    l1InProof_2 P ≤ 2 ^ ((n + 1) ^ 11) * l1InProof_2 χ

def elimInProof_31 {F ι : Type} [Field F] (ξ : ι → F) : Option ι → F :=
  fun o => o.elim 1 ξ

def NumberFieldFinitePlaceCondition_33 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Finset (FinitePlace F)) (b : F),
    ∑ w ∈ S, Real.log (w b)⁻¹ ≤ Height.logHeight₁ b

def NumberFieldMvPolynomialCondition_120 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (G : MvPolynomial ι ℤ)
    (ξ : ι → K),
    Height.logHeight₁ (MvPolynomial.aeval ξ G) ≤
      G.totalDegree * Height.logHeight (elimInProof_31 ξ) +
        Module.finrank ℚ K * Real.log (l1InProof_2 G)

def NumberFieldFinitePlaceCondition_48 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (ι : Type) [Fintype ι] (y : ι → K) (l : K) (k m n : ℕ)
    (c : ℝ), 1 ≤ n → 1 ≤ c →
    (∀ (v : FinitePlace K) (i : ι), v (y i) ≤ max 1 (v l) ^ k * ((v (n : K))⁻¹) ^ m) →
    (∀ (v : InfinitePlace K) (i : ι), v (y i) ≤ c * max 1 (v l) ^ k) →
      Height.logHeight (elimInProof_31 y) ≤
        k * Height.logHeight₁ l + Module.finrank ℚ K * (m * Real.log n + Real.log c)

def CharZeroAevalCondition_4 : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (G : ℤ[X]) (l : F), G ≠ 0 → aeval l G = 0 →
    affineHeightImpl l ≤ Real.log (supportCoeff_7 G) + Real.log G.natDegree

def DivisorsCardCondition_3 : Prop :=
  ∀ n : ℕ, n.divisors.card ^ 3 ≤ 64 * n

open Classical in
def AddValuationWithTopCondition : Prop :=
  ∀ (F : Type) [Field F] (w : AddValuation F (WithTop ℤ)) (s : Multiset F) (t : WithTop ℤ),
    w (s.esymm (s.filter fun x => w x ≤ t).card) = ((s.filter fun x => w x ≤ t).map w).sum

end

end IsogenyEstimates.G
