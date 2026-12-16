module
public import P.DiophantineApplications.CurveFunctionFields.Smooth

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open Module IntermediateField Finset

def residualByPow {R : Type} [CommRing R] [Algebra ℚ R] (δ : R → R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun m => ((m.factorial : ℚ)⁻¹) • (fun g => δ g + f * g)^[m] 1

def mvPolynomialInProof_346 {E M : Type} [CommRing E] [Fintype M] (D : M → E → E) (p : MvPolynomial M E) : MvPolynomial M E :=
  ∑ i, MvPolynomial.X i * ∑ β ∈ p.support, MvPolynomial.monomial β (D i (p.coeff β))

section Defs
variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : MatrixIsSymmHermiteHermiteData k K} {ι : Type} [DecidableEq ι]

structure EtaleCoordinatesCoordConstPrimesData (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) : Type 1 where
  E : Type
  [field : Field E]
  [charZero : CharZero E]
  [algebra : Algebra k E]
  [algebra' : Algebra P.L E]
  [towerImpl : IsScalarTower k P.L E]
  y : K →ₐ[k] E
  independent : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent P.L (y ∘ f)
  adjoin_eq : adjoin P.L (Set.range y) = ⊤
  pd : 𝓑.CardCarrier ⊕ ι → Derivation k E E
  hAlgebraMapIdentity_2 : ∀ j c, pd j (algebraMap P.L E c) = algebraMap P.L E (P.pd j c)
  hValueEqZero_5 : ∀ j f, pd j (y f) = 0

attribute [instance] EtaleCoordinatesCoordConstPrimesData.field EtaleCoordinatesCoordConstPrimesData.charZero EtaleCoordinatesCoordConstPrimesData.algebra EtaleCoordinatesCoordConstPrimesData.algebra' EtaleCoordinatesCoordConstPrimesData.towerImpl

variable {P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)} (Y : EtaleCoordinatesCoordConstPrimesData P)

def EtaleCoordinatesCoordConstPrimesData.aevalIff_4 (p : 𝓑.CardCarrier ⊕ ι) : Y.E := Y.y 𝓑.t - algebraMap P.L Y.E (P.x p 𝓑.t)

def EtaleCoordinatesCoordConstPrimesData.kernel (p : 𝓑.CardCarrier ⊕ ι) : Y.E := (∑ l, P.x p (𝓑.dual l) • Y.y (𝓑.ω l)) / Y.aevalIff_4 p

def inlIdentityInr (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (i : ι) (j : 𝓑.CardCarrier) : P.L :=
  ∑ a, inlIdentity P (.inr i) a * aevalIff_8 P a (P.x (.inl j) 𝓑.t)

def EtaleCoordinatesCoordConstPrimesData.valuationEqOne_2 (i : ι) (n : ℕ) : Y.E :=
  ((n.factorial : ℚ)⁻¹) • (Y.pd (.inr i))^[n] (Y.kernel (.inr i) - ∑ j, inlIdentityInr P i j • Y.kernel (.inl j))

def EtaleCoordinatesCoordConstPrimesData.powerSeriesMvPolynomial_3 {M : Type} [Fintype M] (p : M → ι) : PowerSeries (MvPolynomial M Y.E) :=
  residualByPow (mvPolynomialInProof_346 fun i g => ∑ j, inlIdentityInr P (p i) j • Y.pd (.inl j) g)
    (∑ i, MvPolynomial.X i * MvPolynomial.C (Y.valuationEqOne_2 (p i) 0))

structure primeAlgebraicNumbers : Type 1 where
  Λ : Type
  O : Λ → Subalgebra P.L Y.E
  pt : 𝓑.CardCarrier ⊕ ι ↪ Λ
  inf : Λ
  valueNeZero_101 : ∀ p, pt p ≠ inf
  const : ∀ f, (∀ l, f ∈ O l) → ∃ c, algebraMap P.L Y.E c = f
  intermediateFieldAlgebraicNumbers : ∀ j l, ∀ f ∈ O l, Y.pd j f ∈ O l
  hKernelMembership : ∀ p l, l ≠ pt p → l ≠ inf → Y.kernel p ∈ O l
  hKernelMembership_2 : ∀ p, Y.kernel p - (Y.aevalIff_4 p)⁻¹ ∈ O (pt p)
  hSumIff : ∀ r : 𝓑.CardCarrier ⊕ ι →₀ P.L, (r.sum fun p c => c • Y.kernel p) ∈ O inf ↔ (r.sum fun p c => c • inlIdentity P p) = 0
  inf_split : ∀ (r : 𝓑.CardCarrier ⊕ ι →₀ P.L) (h : Y.E), (∀ l, l ≠ inf → h ∈ O l) →
    (r.sum fun p c => c • Y.kernel p) + h ∈ O inf → ∃ c, algebraMap P.L Y.E c = h
  powerSeriesEqTeichmuller : ∀ p, O (pt p) →ₐ[P.L] PowerSeries P.L
  hAevalIffNeZero : ∀ p, Y.aevalIff_4 p ≠ 0
  localRingMembership_2 : ∀ p, Y.aevalIff_4 p ∈ O (pt p)
  inv_mem : ∀ p p', p ≠ p' → (Y.aevalIff_4 p')⁻¹ ∈ O (pt p)
  lagrangeMemK : ∀ p l, Y.y (𝓑.ω l) ∈ O (pt p)
  hPowerSeriesIdentity : ∀ p, powerSeriesEqTeichmuller p ⟨_, localRingMembership_2 p⟩ = PowerSeries.X
  hPowerSeriesIdentity_2 : ∀ p l n, PowerSeries.coeff n (powerSeriesEqTeichmuller p ⟨_, lagrangeMemK p l⟩) =
    ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l))
  div_mem : ∀ p f, PowerSeries.constantCoeff (powerSeriesEqTeichmuller p f) = 0 → (f : Y.E) / Y.aevalIff_4 p ∈ O (pt p)

open Classical in
def primeAlgebraicNumbers.coeff {Y : EtaleCoordinatesCoordConstPrimesData P} (𝒪 : primeAlgebraicNumbers Y) (p : 𝓑.CardCarrier ⊕ ι) (n : ℕ) (f : Y.E) : P.L :=
  if h : f ∈ 𝒪.O (𝒪.pt p) then PowerSeries.coeff n (𝒪.powerSeriesEqTeichmuller p ⟨f, h⟩) else 0

def EtaleCoordinatesCoordConstPrimesData.aevalIffInr (l : ι) (n : ℕ) (i : ι) : Y.E :=
  Y.valuationEqOne_2 l n - if l = i then (Y.aevalIff_4 (.inr i))⁻¹ ^ (n + 1) else 0

structure ModelValuationSubringFieldAdjoinData (e : ℕ) where
  O : Subalgebra P.L Y.E
  mat : O →ₐ[P.L] Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L
  intermediateFieldAlgebraicNumbers : ∀ j, ∀ f ∈ O, Y.pd j f ∈ O
  hMatIdentity : ∀ j (f : O), mat ⟨_, intermediateFieldAlgebraicNumbers j f f.2⟩ = (mat f).map (P.pd j)
  hKernelMembership : ∀ p, Y.kernel p ∈ O
  hMatMembership : ∀ p a b, mat ⟨_, hKernelMembership p⟩ a b ∈ P.intermediateFieldGt {p}
  hMatEqSub : ∀ p, (mat ⟨_, hKernelMembership p⟩).trace = ((e : P.L) - P.x p 𝓑.t)⁻¹

open Classical in
def ModelValuationSubringFieldAdjoinData.matrixInProof_169 {Y : EtaleCoordinatesCoordConstPrimesData P} {e : ℕ} (Φ : ModelValuationSubringFieldAdjoinData Y e) (f : Y.E) : Matrix (Fin (𝓑.m + 1)) (Fin (𝓑.m + 1)) P.L :=
  if h : f ∈ Φ.O then Φ.mat ⟨f, h⟩ else 0

def EtaleCoordinatesCoordConstPrimesData.InfinitePlaceFinitePlaceCondition {M : Type} [Fintype M] (p : M → ι) (κ : PowerSeries (MvPolynomial M P.L))
    (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)) : Prop :=
  (∀ l n, PowerSeries.X ^ (n + 1) ∣ γ l n) ∧ ∀ m β, (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β =
    algebraMap P.L Y.E ((PowerSeries.coeff m κ).coeff β) +
      ∑ l, ∑ n ∈ range m, (PowerSeries.coeff m (γ l n)).coeff β • Y.valuationEqOne_2 (p l) n
end Defs

def PrimesSubgroupEquivPolynomialData : Prop := ∀ (R : Type) [CommRing R] [Algebra ℚ R] (δ : Derivation ℚ R R),
  (∀ f g, residualByPow δ (f + g) = residualByPow δ f * residualByPow δ g) ∧ (∀ f, δ f = 0 → residualByPow δ f = powerSeries_9 f) ∧
  (∀ f z m, δ z = f * z → z * PowerSeries.coeff m (residualByPow δ f) = ((m.factorial : ℚ)⁻¹) • δ^[m] z) ∧
  ∀ (R₀ ι : Type) [CommRing R₀] [Algebra ℚ R₀] [Fintype ι] [DecidableEq ι] (δ₀ : Derivation ℚ R₀ R₀)
    (Φ : R →+* Matrix ι ι R₀), (∀ g, Φ (δ g) = (Φ g).map δ₀) → ∀ f,
      (Matrix.of fun a b => PowerSeries.mk fun m => Φ (PowerSeries.coeff m (residualByPow δ f)) a b).det =
        residualByPow δ₀ (Φ f).trace

def DerivationMvPolynomialCondition_4 : Prop := ∀ (E M : Type) [CommRing E] [Algebra ℚ E] [Fintype M] (D : M → Derivation ℚ E E),
  (∃ δ : Derivation ℚ (MvPolynomial M E) (MvPolynomial M E), ∀ p, δ p = mvPolynomialInProof_346 (fun i => D i) p) ∧
  ∀ (E' : Type) [CommRing E'] [Algebra ℚ E'] (D' : M → Derivation ℚ E' E') (φ : E →+* E'),
    (∀ i g, D' i (φ g) = φ (D i g)) → ∀ f m,
      PowerSeries.coeff m (residualByPow (mvPolynomialInProof_346 fun i => D' i) (MvPolynomial.map φ f)) =
        MvPolynomial.map φ (PowerSeries.coeff m (residualByPow (mvPolynomialInProof_346 fun i => D i) f))

def CharZeroCardCarrierCondition_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι : Type)
  [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P), Nonempty (primeAlgebraicNumbers Y)

def MatrixInProof_4 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K) (ι : Type)
  [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (e : ℕ), Nonempty (ModelValuationSubringFieldAdjoinData Y e)

def CharZeroCardCarrierCondition_11 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι : Type) [DecidableEq ι] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (𝒪 : primeAlgebraicNumbers Y),
    (∀ l n i, Y.aevalIffInr l n i ∈ 𝒪.O (𝒪.pt (.inr i))) ∧
    (∀ l n v, v ∉ Set.range 𝒪.pt → Y.valuationEqOne_2 l n ∈ 𝒪.O v) ∧
    (∀ l j, Y.valuationEqOne_2 l 0 + inlIdentityInr P l j • (Y.aevalIff_4 (.inl j))⁻¹ ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ (I : Finset ι) (m : ℕ) (f : Y.E), (∀ v, v ∉ Set.range 𝒪.pt → f ∈ 𝒪.O v) →
      (∀ j, Y.aevalIff_4 (.inl j) * f ∈ 𝒪.O (𝒪.pt (.inl j))) → (∀ i ∉ I, f ∈ 𝒪.O (𝒪.pt (.inr i))) →
      (∀ i ∈ I, Y.aevalIff_4 (.inr i) ^ m * f ∈ 𝒪.O (𝒪.pt (.inr i))) → ∃ c : P.L, f = algebraMap P.L Y.E c +
        ∑ i ∈ I, ∑ n ∈ range m, 𝒪.coeff (.inr i) (m - 1 - n) (Y.aevalIff_4 (.inr i) ^ m * f) • Y.valuationEqOne_2 i n

def CharZeroCardCarrierCondition_7 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (𝒪 : primeAlgebraicNumbers Y) (p : M ↪ ι),
    (∀ m β v, (∀ j, v ≠ 𝒪.pt (.inl j)) → (∀ i, v ≠ 𝒪.pt (.inr (p i))) →
      (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β ∈ 𝒪.O v) ∧
    (∀ m β j, Y.aevalIff_4 (.inl j) * (PowerSeries.coeff m (Y.powerSeriesMvPolynomial_3 p)).coeff β ∈ 𝒪.O (𝒪.pt (.inl j))) ∧
    ∀ i, ∃ χ : PowerSeries (MvPolynomial M Y.E), (∀ m β, (PowerSeries.coeff m χ).coeff β ∈ 𝒪.O (𝒪.pt (.inr (p i)))) ∧
      Y.powerSeriesMvPolynomial_3 p = powerSeries_9 (MvPolynomial.X i * MvPolynomial.C (Y.aevalIff_4 (.inr (p i)))⁻¹) * χ

def CharZeroCardCarrierCondition_3 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (𝒪 : primeAlgebraicNumbers Y) (p : M ↪ ι),
    ∃ κ γ χ, Y.InfinitePlaceFinitePlaceCondition p κ γ ∧ PowerSeriesConstConstantCoeffData MvPolynomial.X
      (fun l n i j => MvPolynomial.C (𝒪.coeff (.inr (p i)) j (Y.aevalIffInr (p l) n (p i)))) κ γ χ

def CharZeroCardCarrierCondition_2 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P) (e : ℕ) (Φ : ModelValuationSubringFieldAdjoinData Y e)
  (p : M ↪ ι) (κ : PowerSeries (MvPolynomial M P.L)) (γ : M → ℕ → PowerSeries (MvPolynomial M P.L)),
    Y.InfinitePlaceFinitePlaceCondition p κ γ → ∀ n : ℕ, PowerSeries.X ^ n ∣ PowerSeries.C (MvPolynomial.C (formallyUnramifiedIdeal P e)) *
        (κ • (1 : Matrix _ _ _) + ∑ l, ∑ j ∈ range n,
          γ l j • (Φ.matrixInProof_169 (Y.valuationEqOne_2 (p l) j)).map fun a => PowerSeries.C (MvPolynomial.C a)).det -
      powerSeries_9 (∑ i, MvPolynomial.C ((e : P.L) - P.x (.inr (p i)) 𝓑.t)⁻¹ * MvPolynomial.X i) * powerSeriesMvPolynomial_2 P p (formallyUnramifiedIdeal P e)

def CharZeroCardCarrierCondition_12 : Prop := ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (𝓑 : MatrixIsSymmHermiteHermiteData k K)
  (ι M : Type) [DecidableEq ι] [Fintype M] [DecidableEq M] (P : PadicAlgClCondition 𝓑.D (𝓑.CardCarrier ⊕ ι)) (Y : EtaleCoordinatesCoordConstPrimesData P)
  (p : M ↪ ι),
    (∀ 𝒪 : primeAlgebraicNumbers Y, ∃ Γ, ∀ S, DimCoeffIdentityInsertPowerSeries P p Γ S → ∀ (l : M) (n : ℕ) (i : M) (j : ℕ),
      𝒪.coeff (.inr (p i)) j (Y.aevalIffInr (p l) n (p i)) ∈ S.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3) ∧
    ∀ (e : ℕ) (Φ : ModelValuationSubringFieldAdjoinData Y e), ∃ Γ, ∀ S, DimCoeffIdentityInsertPowerSeries P p Γ S → ∀ (l : M) (n : ℕ) a b,
      Φ.matrixInProof_169 (Y.valuationEqOne_2 (p l) n) a b ∈ S.V (Pi.single l (n + 1 : ℤ)) 3

def MatrixCondition_49 : Prop := DerivationMatrixCondition_2 → PrimesSubgroupEquivPolynomialData
def MatrixCondition_52 : Prop := CharZeroLinearIndependentCondition → DerivationLinearIndependentCondition → CharZeroCardCarrierCondition_11
def MatrixCondition_59 : Prop := PrimesSubgroupEquivPolynomialData → DerivationMvPolynomialCondition_4 → CharZeroCardCarrierCondition_11 → CharZeroCardCarrierCondition_7
def MatrixCondition_55 : Prop := CharZeroCardCarrierCondition_11 → CharZeroCardCarrierCondition_7 → CharZeroCardCarrierCondition_3
def MatrixCondition_48 : Prop := PrimesSubgroupEquivPolynomialData → DerivationMvPolynomialCondition_4 → CharZeroCardCarrierCondition_2
def MatrixCondition_66 : Prop :=
  CharZeroAdjoinCondition → CharZeroCardCarrierCondition_4 → MatrixInProof_4 → CharZeroCardCarrierCondition_3 → CharZeroCardCarrierCondition_2 → CharZeroCardCarrierCondition_12 → CharZeroCardCarrierCondition_6

end Corollaries.Curves
