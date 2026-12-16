import P.AbcPolynomialMethod.SubspaceTheoremEstimates.MvPolynomialArithmeticCondition

noncomputable section

namespace ExplicitBounds.SharpInequalityReduction

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField IsDedekindDomain

abbrev heightOneSpectrum_3 (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)

section

variable {L : Type} [Field L] [NumberField L]

def sInfMatrixGt (w : heightOneSpectrum_3 L) (y : L) : ℤ := -WithZero.log (w.valuation L y)

def AlgebraMapDefsCondition (w : heightOneSpectrum_3 L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal

def clsInProof_2 (w : heightOneSpectrum_3 L) (q : ℕ) (y : L) : ℝ :=
  (sInfMatrixGt w y : ℝ) / (sInfMatrixGt w (q : L) : ℝ)

def ExplicitBoundsDimConditionCondition_2 (w : heightOneSpectrum_3 L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1

def ClsCondition_3 (w : heightOneSpectrum_3 L) (y : L) : Prop := ∀ g, ExplicitBoundsDimConditionCondition_2 w g → g y = y

end

def mvPolynomialInProof_665 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) :
    MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)

def evalMvPolynomial_7 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (mvPolynomialInProof_665 c x) Θ

def CoeffCondition_7 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j = b.coeff j

def MvPolynomialTotalDegreeCondition_4 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Arithmetic.CharZeroCondition κ m J H ∧ aeval t H = 0

def SubfieldIsUnitCondition_2 (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν) (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
    (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) (y : Pt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, CoeffCondition_7 n (aeval x D * y w) (aeval x (b w))) →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (ResidueGeometry.PrimeFieldClosure p) _ y R

def MvPolynomialClsCondition_2 (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ)
    (bi : Option φ → ν) (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J →
    (∀ l, Height.logHeight₁ (t l) ≤ k * J) → Arithmetic.CharZeroCondition k Q J D → (∀ f w, Arithmetic.CharZeroCondition k
        Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes,
        (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → Arithmetic.intLogHeight M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n) (R : Option φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ζ => n),
        Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDep p _ _ 1 k ∧
            SubfieldIsUnitCondition_2 p n D (b f) (bi f) Q₀ (R f)) →
    MvPolynomialTotalDegreeCondition_4 κ m J fun l => t (.inl l)

def ClsCondition_4 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, MvPolynomialClsCondition_2 σ ν ζ φ n k κ m J₀ Q

structure MvPolynomialPolynomialPolyClsData (γ ι η ζ φ : Type) where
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

namespace MvPolynomialPolynomialPolyClsData

variable {γ σ ν η ζ φ : Type} (𝒜 : MvPolynomialPolynomialPolyClsData γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)

def ValuationConditionConjCondition : Prop :=
  ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (mvPolynomialInProof_665 c x 𝒜.D) →
    evalMvPolynomial_7 c x Θ 𝒜.W = 0 →
    IsUnit (evalMvPolynomial_7 c x Θ (Polynomial.derivative 𝒜.W)) ∧
      ∀ f i, evalMvPolynomial_7 c x (evalMvPolynomial_7 c x Θ (𝒜.polynomialMvPolynomial f i)) (𝒜.idealMvPolynomial f i) = 0

def IsFormImpl (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
    (R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResidueGeometry.PrimeFieldClosure p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S)
    (Y : η → S) (Z : Pt p ζ S) (β : S), IsUnit ((mvPolynomialInProof_665 c x 𝒜.D).coeff 0) →
    CoeffCondition_7 n (evalMvPolynomial_7 c x Θ 𝒜.W) 0 →
    (∀ i, (mvPolynomialInProof_665 c x 𝒜.D).coeff 0 * Y i = (evalMvPolynomial_7 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, CoeffCondition_7 n (mvPolynomialInProof_665 c x 𝒜.D * Z i)
      (evalMvPolynomial_7 c x (evalMvPolynomial_7 c x Θ (𝒜.polynomialMvPolynomial f i)) (𝒜.zzImpl f i))) →
    (mvPolynomialInProof_665 c x 𝒜.D).coeff 0 * β = (evalMvPolynomial_7 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResidueGeometry.PrimeFieldClosure p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) *
          ev (ResidueGeometry.PrimeFieldClosure p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R

variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)

def addMonoidHomMk_11 (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)

def mvPolynomialInProof_1011 (f : φ) (i : η) : L :=
  evalMvPolynomial_7 c (addMonoidHomMk_11 t L) ϑ (𝒜.y f i) / mvPolynomialInProof_665 c (addMonoidHomMk_11 t L) 𝒜.D

def mvPolynomialInProof_941 (f : φ) : L :=
  evalMvPolynomial_7 c (addMonoidHomMk_11 t L) ϑ (𝒜.be f) / mvPolynomialInProof_665 c (addMonoidHomMk_11 t L) 𝒜.D

def clsInProof_8 (f : φ) (i : ζ) : L := evalMvPolynomial_7 c (addMonoidHomMk_11 t L) ϑ (𝒜.polynomialMvPolynomial f i)

def mvPolynomialInProof_846 (f : φ) (i : ζ) : L :=
  evalMvPolynomial_7 c (addMonoidHomMk_11 t L) (𝒜.clsInProof_8 c t ϑ f i) (𝒜.zzImpl f i) /
    mvPolynomialInProof_665 c (addMonoidHomMk_11 t L) 𝒜.D

end MvPolynomialPolynomialPolyClsData

def InfinitePlaceNatDegreeCondition : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν]
    [Fintype η] [Fintype ζ] [Fintype φ] (𝒜 : MvPolynomialPolynomialPolyClsData γ (σ ⊕ ν) η ζ φ) (infinitePlaceInProof k : ℕ), 0 < k →
    𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J →
      (∀ g, Q * Arithmetic.intLogHeight (c g) ≤ J) → 𝒜.ValuationConditionConjCondition c → (∀ l, Height.logHeight₁ (t l) ≤ k * J) →
      mvPolynomialInProof_665 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (mvPolynomialInProof_665 c t)).Separable) →
      M ≠ 0 → Arithmetic.intLogHeight M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes)
        (cls : Nat.Primes → φ) (w : Nat.Primes → heightOneSpectrum_3 L) (τ : L →+* ℂ),
        Nat.card (L ≃ₐ[ℚ] L) ≤ δ →
        (𝒜.W.map (mvPolynomialInProof_665 c (MvPolynomialPolynomialPolyClsData.addMonoidHomMk_11 t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (mvPolynomialInProof_665 c (MvPolynomialPolynomialPolyClsData.addMonoidHomMk_11 t L))).Splits) →
        evalMvPolynomial_7 c (MvPolynomialPolynomialPolyClsData.addMonoidHomMk_11 t L) ϑ 𝒜.W = 0 →
        (∀ f, 𝒜.mvPolynomialInProof_941 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) →
        ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, AlgebraMapDefsCondition (w q) q ∧ (∀ i, (w q).valuation L (𝒜.mvPolynomialInProof_1011 c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.mvPolynomialInProof_846 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.multiplicityLeMul (cls q) = false → δ < (q : ℕ) ∧
            ∀ i, ClsCondition_3 (w q) (𝒜.clsInProof_8 c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.mvPolynomialInProof_1011 c t ϑ 𝒜.inf i)‖) ≤ J) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.mvPolynomialInProof_846 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (clsInProof_2 (w q) q (𝒜.mvPolynomialInProof_941 c t ϑ (cls q)) - 1 -
            if 𝒜.multiplicityLeMul (cls q) then (C * (infinitePlaceInProof + 1) : ℝ) else 0) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝒜.mvPolynomialInProof_941 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : σ => n)
            (R : φ → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ submoduleDep p _ _ 1 k ∧ ∀ f, R f ∈ submoduleDep p _ _ 1 k ∧
              R f ∈ submoduleDep p _ _ (Sum.elim 0 1) infinitePlaceInProof ∧ 𝒜.IsFormImpl c p n f Q₀ (R f)) →
        MvPolynomialTotalDegreeCondition_4 κ m J fun l => t (.inl l)

structure MvPolynomialPolynomialRootClsData (γ : Type) (s : ℕ) (Φ B : Type) where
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

namespace MvPolynomialPolynomialRootClsData

variable {γ Φ B : Type} {s : ℕ} (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B) (c : γ → ℤ)

def elimPar {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)

def ValuationConditionConjCondition : Prop :=
  ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (mvPolynomialInProof_665 c T 𝓜.dl) →
    evalMvPolynomial_7 c T Θ 𝓜.W = 0 →
    (∀ f, mvPolynomialInProof_665 c T 𝓜.dl * v f = evalMvPolynomial_7 c T Θ (𝓜.el f)) →
    IsUnit (evalMvPolynomial_7 c T Θ (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, v f * v (𝓜.inv f) = 1 ∧
      evalMvPolynomial_7 c T (evalMvPolynomial_7 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair_2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, mvPolynomialInProof_665 c (𝓜.elimPar v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * mvPolynomialInProof_665 c (𝓜.elimPar v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) *
          mvPolynomialInProof_665 c (𝓜.elimPar v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair_2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair_2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

variable {L : Type} [Field L] [NumberField L]

def valueImpl (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  evalMvPolynomial_7 c (fun i => (t i : L)) ϑ (𝓜.el f) / mvPolynomialInProof_665 c (fun i => (t i : L)) 𝓜.dl

open Classical in
def valuationValue (t : Fin s → ℚ) (ϑ : L) (w : heightOneSpectrum_3 L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.valueImpl c t ϑ (𝓜.fr β i)) = 1 then 0 else 1

end MvPolynomialPolynomialRootClsData

def MvPolynomialCardCondition_39 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : MvPolynomialPolynomialRootClsData γ s Φ B) (k : ℕ),
    0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J →
      (∀ g, Q * Arithmetic.intLogHeight (c g) ≤ J) → 𝓜.ValuationConditionConjCondition c → (∀ i, Height.logHeight₁ (t i) ≤ k * J) →
      mvPolynomialInProof_665 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (mvPolynomialInProof_665 c t)).Separable) →
      E ≠ 0 → Q * Arithmetic.intLogHeight E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → heightOneSpectrum_3 L)
        (β : Nat.Primes → B) (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k →
        (𝓜.W.map (mvPolynomialInProof_665 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (mvPolynomialInProof_665 c fun i => (t i : L))).Splits) →
        evalMvPolynomial_7 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, AlgebraMapDefsCondition (w q) q ∧
          (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ClsCondition_3 (w q) (𝓜.valueImpl c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (clsInProof_2 (w q) q (𝓜.valueImpl c t ϑ (𝓜.primrecGtUnpair_2 (β q))) -
            𝓜.valuationValue c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.valueImpl c t ϑ (𝓜.primrecGtUnpair_2 βi))‖ →
        MvPolynomialTotalDegreeCondition_4 κ m J t

end ExplicitBounds.SharpInequalityReduction
