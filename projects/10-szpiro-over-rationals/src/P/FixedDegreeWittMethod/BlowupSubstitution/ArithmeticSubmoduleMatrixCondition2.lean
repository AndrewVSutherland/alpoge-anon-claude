module
public import P.FixedDegreeWittMethod.CharacteristicPElimination.AbcStatementCondition
public import P.FixedDegreeWittMethod.BlowupSubstitution.ArithmeticSubmoduleMatrixCondition
public import P.AbcRelativeForms.PadicValuations.NumberFieldIsGaloisCondition

@[expose] public section

noncomputable section
namespace Arithmetic.WittVectorMethod.BlowupSubstitution
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.WittVectorMethod.Core

abbrev icc_4 (B : Type) (s A : ℕ) := B × Fin 3 × (Fin s → Set.Icc (-(A : ℤ)) A)

variable {γ Φ B : Type} {s A : ℕ}

def icc_4.addSubmonoidIffCoeff (f : icc_4 B s A) (i : Fin s) : ℤ := (f.2.2 i).1

def icc_4.inlEqOne (f : icc_4 B s A) : ℕ := if f.2.1 = 0 then 0 else 1

def icc_4.minNatAbsInProof (l c W : ℕ) (f : icc_4 B s A) : ℕ :=
  if f.2.1 = 0 then (if f.addSubmonoidIffCoeff = 0 then 0 else min (l + c + ∑ i, (f.addSubmonoidIffCoeff i).natAbs) W) else W

abbrev algIcc (γ Φ B : Type) (s A : ℕ) :=
  AlgImpl γ (Fin s ⊕ icc_4 B s A × Bool) (Φ ⊕ Unit ⊕ Fin s) (Option (Fin s)) (icc_4 B s A)

def RenameInlCondition (𝓜 : ModelInProof γ s Φ B) (l c W D₀ : ℕ) (𝒜 : algIcc γ Φ B s A) : Prop :=
  let supportEqAlgebraMap := (rename (Sum.map id Sum.inl) :
    MvPolynomial (γ ⊕ Fin s) ℤ →ₐ[ℤ] MvPolynomial (γ ⊕ (Fin s ⊕ icc_4 B s A × Bool)) ℤ).toRingHom
  (∀ f, 𝒜.multiplicityLeMul f = false ↔ f.2.1 = 0) ∧ 𝒜.W = 𝓜.W.map supportEqAlgebraMap ∧ (∀ f, 𝒜.idealMvPolynomial f none = Polynomial.X ∧ 𝒜.polynomialMvPolynomial f none = 0) ∧
  (∀ f i, 𝒜.idealMvPolynomial f (some i) = (𝓜.mp (𝓜.fr f.1 i)).map supportEqAlgebraMap ∧ 𝒜.polynomialMvPolynomial f (some i) = (𝓜.el (𝓜.fr f.1 i)).map supportEqAlgebraMap) ∧
  ∀ (κ : γ → ℤ) (S : Type) [CommRing S] (x : Fin s ⊕ icc_4 B s A × Bool → S) (Θ : S),
    let D := polynomialAlgebraicNumbers κ x 𝒜.D
    let dl := polynomialAlgebraicNumbers κ (fun i => x (.inl i)) 𝓜.dl
    let el := fun a => subInProof_4 κ (fun i => x (.inl i)) Θ (𝓜.el a)
    (IsUnit D ↔ IsUnit dl ∧ ∀ v, IsUnit (x (.inr v))) ∧ ∀ f,
      let u := x (.inr (f, false))
      let ϖ := x (.inr (f, true))
      (∀ a, dl * subInProof_4 κ x Θ (𝒜.y f (.inl a)) = D * ϖ * el a) ∧ subInProof_4 κ x Θ (𝒜.y f (.inr (.inl ()))) = D * ϖ ∧
      (∀ i, dl * u ^ (-(f.addSubmonoidIffCoeff i + f.inlEqOne)).toNat * subInProof_4 κ x Θ (𝒜.y f (.inr (.inr i))) =
        D * u ^ (f.addSubmonoidIffCoeff i + f.inlEqOne).toNat * el (𝓜.inv (𝓜.fr f.1 i))) ∧
      dl ^ l * ϖ ^ D₀ * u ^ f.minNatAbsInProof l c W * subInProof_4 κ x Θ (𝒜.be f) = D * el (𝓜.primrecGtUnpair_2 f.1) ^ l ∧
      subInProof_4 κ x 0 (𝒜.zzImpl f none) = D * u ∧
      ∀ i Ξ, dl * u ^ (f.addSubmonoidIffCoeff i).toNat * subInProof_4 κ x Ξ (𝒜.zzImpl f (some i)) = D * u ^ (-f.addSubmonoidIffCoeff i).toNat * Ξ

def ModelSingleMembershipCondition : Prop := ∀ (γ Φ B : Type) [Fintype B] (s A l c W D₀ : ℕ) (𝓜 : ModelInProof γ s Φ B) (singleMembership : icc_4 B s A),
  ∃ 𝒜 : algIcc γ Φ B s A, 𝒜.inf = singleMembership ∧ RenameInlCondition 𝓜 l c W D₀ 𝒜

def ModelNatDegreeCondition : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B),
  ∃ g : ℕ, 0 < g ∧ ∀ c : γ → ℤ, 𝓜.ValuationConditionConjCondition c → ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : GenFrRootJacData ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
    (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.existsMatrixTrace β = M.gen (𝓜.primrecGtUnpair_2 β)) ∧
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
      (Θ : TruncatedWittVector p n S), IsUnit (polynomialAlgebraicNumbers c T 𝓜.dl) → subInProof_4 c T Θ 𝓜.W = 0 →
      ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
        ∀ f, polynomialAlgebraicNumbers c T 𝓜.dl * χ (M.gen f) = subInProof_4 c T Θ (𝓜.el f)

def ModelAlgIccCondition : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : ModelInProof γ s Φ B), 0 < s →
  ∃ c D₀ : ℕ, 0 < c ∧ ∀ (l A : ℕ) (𝒜 : algIcc γ Φ B s A), RenameInlCondition 𝓜 l c (2 ^ l * s * (l + c) + c) D₀ 𝒜 →
    ∀ κ, 𝓜.ValuationConditionConjCondition κ → ∀ (p : ℕ) [Fact p.Prime], 2 * 2 ^ l ≤ p → A < p →
      ∃ (Q₀ : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : Fin s => 2 ^ l + 1)
        (R : icc_4 B s A → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
        Q₀ ≠ 0 ∧ Q₀ ∈ submoduleDep p _ _ 1 (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
        ∀ f, R f ∈ submoduleDep p _ _ 1 (D₀ + 4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          R f ∈ submoduleDep p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + c) + c) : ℕ) ∧
          𝒜.SubfieldWittVectorCondition κ p (2 ^ l + 1) f Q₀ (R f)

def PrimeSubfieldCondition_41 : Prop := ModelNatDegreeCondition → (∀ (p : ℕ) [Fact p.Prime], WittVectorCardCondition p (ResidueGeometry.PrimeFieldClosure p)) → ModelAlgIccCondition

def MvPolynomialFactorialCondition : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] (s : ℕ) (𝓜 : ModelInProof γ s Φ B) (k : ℕ), 0 < k →
  ∃ C₁ J₁ : ℕ, ∀ (J : ℝ) (κ : γ → ℤ) (t : Fin s → ℚ) (L : Type) [Field L] [NumberField L] (ϑ : L), J₁ ≤ J →
    (∀ g, intLogHeight (κ g) ≤ J) → 𝓜.ValuationConditionConjCondition κ → (∀ i, Height.logHeight₁ (t i) ≤ k * J) → polynomialAlgebraicNumbers κ t 𝓜.dl ≠ 0 →
    subInProof_4 κ (fun i => (t i : L)) ϑ 𝓜.W = 0 →
    ∃ v : ℤ, v ≠ 0 ∧ intLogHeight v ≤ C₁ * J ∧ ∀ a, IsIntegral ℤ ((v : L) * 𝓜.val κ t ϑ a) ∧
      ∀ τ : L →+* ℂ, ‖τ (𝓜.val κ t ϑ a)‖ ≤ Real.exp (C₁ * J)

open Classical in
def ModelNumberFieldCondition : Prop := ∀ (Φ B : Type) [Fintype B] (s A l c W D₀ Cc δ : ℕ) (L : Type) [Field L] [NumberField L]
  [IsGalois ℚ L] (x : Φ → L) (inv : Φ → Φ) (fr : B → Fin s → Φ) (primrecGtUnpair_2 : B → Φ) (w : Nat.Primes → PrImpl L) (β : Nat.Primes → B)
  (τ : L →+* ℂ) (βi : B) (v E : ℤ) (H : ℝ), 0 < s → 0 < W → W + Cc ≤ A → v ≠ 0 → E ≠ 0 → intLogHeight v ≤ H →
  (∀ a, x a * x (inv a) = 1 ∧ IsIntegral ℤ ((v : L) * x a) ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, ValuationSubringIdealCondition (w q) (x (fr (β q) i)))) →
  ∃ (a : icc_4 B s A × Bool → ℚ) (Ps : Finset Nat.Primes) (cls : Nat.Primes → icc_4 B s A)
    (singleMembership : icc_4 B s A),
    let u := fun f => ((a (f, false) : ℚ) : L)
    let ϖ := fun f => ((a (f, true) : ℚ) : L)
    let b := fun f : icc_4 B s A => x (primrecGtUnpair_2 f.1) ^ l / (ϖ f ^ D₀ * u f ^ f.minNatAbsInProof l c W)
    let All := fun (f : icc_4 B s A) (P : L → Prop) => (∀ y, P (ϖ f * x y)) ∧ P (ϖ f) ∧ P (u f) ∧
      ∀ i, P (u f ^ (f.addSubmonoidIffCoeff i + f.inlEqOne) * x (inv (fr f.1 i))) ∧ P (x (fr f.1 i) * u f ^ (-f.addSubmonoidIffCoeff i))
    (∀ n, a n ≠ 0 ∧ Height.logHeight₁ (a n) ≤ 2 * H + 1) ∧ (∀ q : Nat.Primes, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    (∀ q ∈ Ps, (cls q).1 = β q ∧ All (cls q) (fun y => (w q).valuation L y ≤ 1) ∧
      ((cls q).2.1 = 0 → δ < (q : ℕ) ∧ ¬ ((q : ℕ) : ℤ) ∣ E)) ∧
    All singleMembership (fun y => ‖τ y‖ ≤ 1) ∧
    l * ((∑ᶠ q : Nat.Primes, (pMemIdeal (w q) q (x (primrecGtUnpair_2 (β q))) -
          if ∀ i, (w q).valuation L (x (fr (β q) i)) = 1 then 0 else 1) * Real.log (q : ℕ)) -
        Real.log ‖τ (x (primrecGtUnpair_2 βi))‖) - (2 * D₀ + c + s + 3) * H - D₀ - W - A * (intLogHeight E + δ ^ 2) ≤
      (∑ q ∈ Ps, (pMemIdeal (w q) q (b (cls q)) - 1 - if (cls q).2.1 = 0 then 0 else (Cc : ℝ)) * Real.log (q : ℕ)) -
        Real.log ‖τ (b singleMembership)‖

def NumberFieldOverCondition_6 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (q : ℕ) (v : ℤ) (y y' : L), Over w q → v ≠ 0 →
  y * y' = 1 → IsIntegral ℤ ((v : L) * y) → IsIntegral ℤ ((v : L) * y') → |pMemIdeal w q y| ≤ padicValInt q v

def NumberFieldOverCondition_2 : Prop := ∀ (L : Type) [Field L] [NumberField L] (w : PrImpl L) (q : ℕ), Over w q →
  (∀ a : ℚ, a ≠ 0 → pMemIdeal w q (a : L) = padicValRat q a) ∧
  (∀ y y' : L, y ≠ 0 → y' ≠ 0 → pMemIdeal w q (y * y') = pMemIdeal w q y + pMemIdeal w q y') ∧
  ∀ y : L, y ≠ 0 → (w.valuation L y ≤ 1 ↔ 0 ≤ pMemIdeal w q y) ∧ (w.valuation L y = 1 ↔ pMemIdeal w q y = 0)

def LamCondition_16 : Prop := ∀ (a lam n : ℝ) (W : ℕ), 0 < W → |a| ≤ n → n < W * lam →
  ∃ e : ℤ, |e| ≤ W ∧ 0 ≤ a - e * lam ∧ a - e * lam < lam

def ClsPrimesCondition_2 : Prop := ∀ (φ : Type) [DecidableEq φ] (v : ℤ) (cls : Nat.Primes → φ) (matrixInProof_58 : Nat.Primes → ℕ), v ≠ 0 →
  (∀ q : Nat.Primes, ((q : ℕ) : ℤ) ∣ v → matrixInProof_58 q ≤ 2 * padicValInt q v) →
  ∃ (Ps : Finset Nat.Primes) (u : φ → ℕ), (∀ q, q ∈ Ps ↔ ((q : ℕ) : ℤ) ∣ v) ∧
    ∑ q ∈ Ps, (padicValInt q v : ℝ) * Real.log (q : ℕ) = intLogHeight v ∧
    (∀ f, 0 < u f ∧ Real.log (u f) ≤ 2 * intLogHeight v) ∧ ∀ q ∈ Ps, padicValNat q (u (cls q)) = matrixInProof_58 q

def PrimesPadicValIntCondition_2 : Prop := ∀ (v E : ℤ) (A δ : ℕ) (Ps : Finset Nat.Primes), v ≠ 0 → E ≠ 0 → 0 < A →
  (∀ q ∈ Ps, A < padicValInt q v ∨ ((q : ℕ) : ℤ) ∣ E ∨ (q : ℕ) ≤ δ) →
  ∑ q ∈ Ps, Real.log (q : ℕ) ≤ intLogHeight v / A + intLogHeight E + δ ^ 2

def NumberFieldExpCondition_10 : Prop := ∀ (Φ : Type) (s W D₀ l : ℕ) (L : Type) [Field L] [NumberField L] (x : Φ → L) (inv : Φ → Φ)
  (ξ : Fin s → Φ) (φ : Φ) (τ : L →+* ℂ) (H : ℝ), 0 < W → 0 ≤ H → (∀ a, x a * x (inv a) = 1 ∧ ‖τ (x a)‖ ≤ Real.exp H) →
  ∃ (u ϖ : ℚ) (e : Fin s → ℤ), u ≠ 0 ∧ ϖ ≠ 0 ∧ Height.logHeight₁ u ≤ 2 * H + 1 ∧ Height.logHeight₁ ϖ ≤ 2 * H + 1 ∧
    (∀ i, |e i| ≤ W) ∧ (∀ a, ‖τ ((ϖ : L) * x a)‖ ≤ 1) ∧ ‖τ (ϖ : L)‖ ≤ 1 ∧ ‖τ (u : L)‖ ≤ 1 ∧
    (∀ i, ‖τ ((u : L) ^ (e i + 1) * x (inv (ξ i)))‖ ≤ 1 ∧ ‖τ (x (ξ i) * (u : L) ^ (-e i))‖ ≤ 1) ∧
    -(l * Real.log ‖τ (x φ)‖) - D₀ * (H + 1) - H - W ≤ -Real.log ‖τ (x φ ^ l / ((ϖ : L) ^ D₀ * (u : L) ^ W))‖

def LamConditionCondition_13 : Prop := LamCondition_16 → NumberFieldExpCondition_10

def SideCondition_2 : Prop := NumberFieldIsGaloisCondition_11 → NumberFieldOverCondition_6 → NumberFieldOverCondition_2 → LamCondition_16 → ClsPrimesCondition_2 → PrimesPadicValIntCondition_2 → NumberFieldExpCondition_10 → ModelNumberFieldCondition

def ArithmeticSubmoduleMatrixCondition_27 : Prop := ModelSingleMembershipCondition → ModelAlgIccCondition → MvPolynomialFactorialCondition → ModelNumberFieldCondition → ClsPrimesCondition_2 → AlgInfinitePlaceCondition → ModelHeightCondition

end Arithmetic.WittVectorMethod.BlowupSubstitution
