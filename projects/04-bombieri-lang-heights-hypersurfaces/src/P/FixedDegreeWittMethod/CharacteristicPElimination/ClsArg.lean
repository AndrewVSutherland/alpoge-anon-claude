module
public import P.NumberFieldHouses.IdealNormBounds.CardCondition
public import P.AbcPolynomialMethod.AbcStatements.SharpInequalityAt

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic.WittVectorMethod.Core
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField IsDedekindDomain

abbrev PrImpl (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def valuationIdentity (w : PrImpl L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : PrImpl L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def pMemIdeal (w : PrImpl L) (q : ℕ) (y : L) : ℝ := (valuationIdentity w y : ℝ) / (valuationIdentity w (q : L) : ℝ)
def ValuationCondition_2 (w : PrImpl L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def ValuationSubringIdealCondition (w : PrImpl L) (y : L) : Prop := ∀ g, ValuationCondition_2 w g → g y = y
end

def polynomialAlgebraicNumbers {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def subInProof_4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (polynomialAlgebraicNumbers c x) Θ
def rowInProof {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def ValuationSubmonoidCondition {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroCondition κ m J H ∧ aeval t H = 0

def SubfieldIsUnitCondition (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) (y : Pt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, rowInProof n (aeval x D * y w) (aeval x (b w))) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ y R
def MvPolynomialClsCondition (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → CharZeroCondition k Q J D → (∀ f w, CharZeroCondition k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → intLogHeight M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : Option φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDep p _ _ 1 k ∧ SubfieldIsUnitCondition p n D (b f) (bi f) Q₀ (R f)) →
    ValuationSubmonoidCondition κ m J fun l => t (.inl l)
def submoduleSubmodule_2 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, MvPolynomialClsCondition σ ν ζ φ n k κ m J₀ Q

structure AlgImpl (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polynomialMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzImpl : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  multiplicityLeMul : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgImpl
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def ValuationConditionConjCondition : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (polynomialAlgebraicNumbers c x 𝒜.D) → subInProof_4 c x Θ 𝒜.W = 0 →
  IsUnit (subInProof_4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, subInProof_4 c x (subInProof_4 c x Θ (𝒜.polynomialMvPolynomial f i)) (𝒜.idealMvPolynomial f i) = 0
def SubfieldWittVectorCondition (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
    (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((polynomialAlgebraicNumbers c x 𝒜.D).coeff 0) → rowInProof n (subInProof_4 c x Θ 𝒜.W) 0 →
    (∀ i, (polynomialAlgebraicNumbers c x 𝒜.D).coeff 0 * Y i = (subInProof_4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, rowInProof n (polynomialAlgebraicNumbers c x 𝒜.D * Z i) (subInProof_4 c x (subInProof_4 c x Θ (𝒜.polynomialMvPolynomial f i)) (𝒜.zzImpl f i))) →
    (polynomialAlgebraicNumbers c x 𝒜.D).coeff 0 * β = (subInProof_4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def mvPolynomialEqAeval (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def eisensteinSeriesUpperHalfPlane (f : φ) (i : η) : L := subInProof_4 c (mvPolynomialEqAeval t L) ϑ (𝒜.y f i) / polynomialAlgebraicNumbers c (mvPolynomialEqAeval t L) 𝒜.D
def toSubmoduleAlg (f : φ) : L := subInProof_4 c (mvPolynomialEqAeval t L) ϑ (𝒜.be f) / polynomialAlgebraicNumbers c (mvPolynomialEqAeval t L) 𝒜.D
def nodeInProof (f : φ) (i : ζ) : L := subInProof_4 c (mvPolynomialEqAeval t L) ϑ (𝒜.polynomialMvPolynomial f i)
def toSubmoduleInProof (f : φ) (i : ζ) : L := subInProof_4 c (mvPolynomialEqAeval t L) (𝒜.nodeInProof c t ϑ f i) (𝒜.zzImpl f i) / polynomialAlgebraicNumbers c (mvPolynomialEqAeval t L) 𝒜.D
end AlgImpl
def AlgInfinitePlaceCondition : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgImpl γ (σ ⊕ ν) η ζ φ) (infinitePlaceInProof k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * intLogHeight (c g) ≤ J) → 𝒜.ValuationConditionConjCondition c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → polynomialAlgebraicNumbers c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgebraicNumbers c t)).Separable) →
      M ≠ 0 → intLogHeight M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → PrImpl L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (polynomialAlgebraicNumbers c (AlgImpl.mvPolynomialEqAeval t L))).Splits) → subInProof_4 c (AlgImpl.mvPolynomialEqAeval t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.toSubmoduleAlg c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.toSubmoduleInProof c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.multiplicityLeMul (cls q) = false → δ < (q : ℕ) ∧ ∀ i, ValuationSubringIdealCondition (w q) (𝒜.nodeInProof c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.toSubmoduleInProof c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (pMemIdeal (w q) q (𝒜.toSubmoduleAlg c t ϑ (cls q)) - 1 - if 𝒜.multiplicityLeMul (cls q) then (C * (infinitePlaceInProof + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.toSubmoduleAlg c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDep p _ _ 1 k ∧
              R f ∈ submoduleDep p _ _ (Sum.elim 0 1) infinitePlaceInProof ∧ 𝒜.SubfieldWittVectorCondition c p n f Q₀ (R f)) →
        ValuationSubmonoidCondition κ m J fun l => t (.inl l)

structure ModelInProof (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair_2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  finrankBound_2 : ∀ β, rk β ≤ s
  finiteDimensionalLePow : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ModelInProof
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ModelInProof γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def ValuationConditionConjCondition : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (polynomialAlgebraicNumbers c T 𝓜.dl) →
  subInProof_4 c T Θ 𝓜.W = 0 → (∀ f, polynomialAlgebraicNumbers c T 𝓜.dl * v f = subInProof_4 c T Θ (𝓜.el f)) →
  IsUnit (subInProof_4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ subInProof_4 c T (subInProof_4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, polynomialAlgebraicNumbers c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * polynomialAlgebraicNumbers c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * polynomialAlgebraicNumbers c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  subInProof_4 c (fun i => (t i : L)) ϑ (𝓜.el f) / polynomialAlgebraicNumbers c (fun i => (t i : L)) 𝓜.dl
open Classical in
def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrImpl L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ModelInProof
def ModelHeightCondition : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * intLogHeight (c g) ≤ J) → 𝓜.ValuationConditionConjCondition c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgebraicNumbers c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers c t)).Separable) →
      E ≠ 0 → Q * intLogHeight E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrImpl L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (polynomialAlgebraicNumbers c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (polynomialAlgebraicNumbers c fun i => (t i : L))).Splits) → subInProof_4 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ValuationSubringIdealCondition (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (𝓜.val c t ϑ (𝓜.primrecGtUnpair_2 (β q))) - 𝓜.inlEqOne c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.primrecGtUnpair_2 βi))‖ →
        ValuationSubmonoidCondition κ m J t

end Arithmetic.WittVectorMethod.Core
