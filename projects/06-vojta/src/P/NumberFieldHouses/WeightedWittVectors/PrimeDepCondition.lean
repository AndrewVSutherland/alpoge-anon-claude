module
public import P.NumberFieldHouses.CandidateOrderBounds.ResidualByPow

@[expose] public section

noncomputable section
namespace Arithmetic.BinaryForms.WittVectorWeights
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial Arithmetic.modularFormCard Arithmetic.BinaryForms

def depInProof_2 (p : ℕ) {ι : Type} (dep : ι → ℕ) : elimInr dep → ℕ := fun v => p ^ v.1.2

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

def wittVector_16 (G : MvPolynomial (Fin 2) (WittVector p K)) : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  eval₂ (WittVector.map (C : K →+* idealMvPowerSeries K (arithmeticInProof_2 r m))) (aevalIdentity_29 p K r m) G

def wittVector_14 {q : ℕ} (g₀ : WittVector p K) (θ : Fin q → WittVector p K) (v : Fin q) :
    WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)) :=
  WittVector.map C g₀ * ∏ w ∈ Finset.univ.erase v,
    (aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring - WittVector.map C (θ w) * aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4)

end

def supportFilter (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {S : Type} [CommRing S] [Algebra K S] (m : ℕ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (x e : Pt p (Fin 2) S) : S :=
  ∑ I ∈ (isRelPrimeBind p (depInProof 2 (m + 1)) K P).support.filter (fun I => asIdealEqP p 1 I < 1),
    ev K (depInProof 2 (m + 1)) x (D p K I P) * ev K (depInProof 2 (m + 1)) e (monomial I 1)

def PrimeWittVectorCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m q : ℕ) (θ : Fin q → WittVector p K) (R : ℕ) (l T s : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N : ℕ), P ∈ submoduleInProof_78 p K m θ R l T s →
    weightedHomogeneousComponent (depInProof_2 p (depInProof 2 (m + 1))) N P ∈ submoduleInProof_78 p K m θ R l T s

def PrimeDepCondition_22 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} (dep : ι → ℕ) (S : Type) [CommRing S] [Algebra K S]
    (x : Pt p ι S) (c : S) (N : ℕ) (P : idealMvPowerSeries K dep), P.IsWeightedHomogeneous (depInProof_2 p dep) N →
    ev K dep (fun l => WittVector.teichmuller p c * x l) P = c ^ N * ev K dep x P

def PrimeCharPCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] {ι : Type} (dep : ι → ℕ) (m : ℕ)
    (y : WittVector p (idealMvPowerSeries K dep)), ∃ w : WittVector p (idealMvPowerSeries K dep),
    WittVector.truncate (m + 1) (y * w) = WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
    (∀ (ω : ι → ℝ) (lam : ℝ), 0 ≤ lam → (∀ l, 0 ≤ ω l) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m)) →
      ∀ j ≤ m, w.coeff j ∈ submoduleDep p dep K ω (m * lam * p ^ j / p ^ m)) ∧
    ∀ u : elimInr dep, (∀ j ≤ m, u ∉ (y.coeff j).vars) → ∀ j ≤ m, u ∉ (w.coeff j).vars

def PrimeDepCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ), (∀ l, 0 ≤ ω l) →
    (∀ (x y : WittVector p (idealMvPowerSeries K dep)) (lam mu : ℝ), 0 ≤ lam → 0 ≤ mu →
      (∀ j ≤ m, x.coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m)) →
      (∀ j ≤ m, y.coeff j ∈ submoduleDep p dep K ω (mu * p ^ j / p ^ m)) → ∀ j ≤ m,
        (x * y).coeff j ∈ submoduleDep p dep K ω ((lam + mu) * p ^ j / p ^ m) ∧
        (x + y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m) ∧
        (x - y).coeff j ∈ submoduleDep p dep K ω (max lam mu * p ^ j / p ^ m)) ∧
    (∀ (c : idealMvPowerSeries K dep) (lam : ℝ), 0 ≤ lam → c ∈ submoduleDep p dep K ω (lam / p ^ m) →
      ∀ j ≤ m, (WittVector.teichmuller p c).coeff j ∈ submoduleDep p dep K ω (lam * p ^ j / p ^ m)) ∧
    (∀ (c : WittVector p K) (j : ℕ), (WittVector.map (C : K →+* idealMvPowerSeries K dep) c).coeff j ∈ submoduleDep p dep K ω 0) ∧
    ∀ l, dep l = m + 1 → ∀ j ≤ m, (aevalIdentity p dep K l).coeff j ∈ submoduleDep p dep K ω (ω l * p ^ j / p ^ m)

def PrimeDepCondition_9 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ) (n : ℕ)
    (x : Pt p (Fin n) (idealMvPowerSeries K dep)) (Λ D' : ℝ) (Q : idealMvPowerSeries K (depInProof n (m + 1))), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m)) → Q ∈ submoduleDep p _ K 1 D' →
    ev K (depInProof n (m + 1)) x Q ∈ submoduleDep p dep K ω (Λ * D')

def PrimeWittVectorCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))) (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (N : ℕ), P ∈ submoduleInProof_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) * asIdealEqP p 1 I →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R : idealMvPowerSeries K (arithmeticInProof_2 r m),
      ev K (depInProof 2 (m + 1)) ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] (D p K I P) =
        grpOver_2 p K r m y ^ N * R

def PrimeCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : IhCases r) (N : ℕ) (Q R : idealMvPowerSeries K (arithmeticInProof_2 r m))
    (ω : IhCases r → ℝ) (γ : ℝ), Q = grpOver_2 p K r m y ^ N * R → Q ∈ submoduleDep p (arithmeticInProof_2 r m) K ω γ →
    R ∈ submoduleDep p (arithmeticInProof_2 r m) K ω (γ - N * ω y)

def PrimeInjectiveCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m n : ℕ) (y : Fin n → IhCases r) (N : Fin n → ℕ)
    (Q : idealMvPowerSeries K (arithmeticInProof_2 r m)), Function.Injective y → (∀ j, ∃ R, Q = grpOver_2 p K r m (y j) ^ N j * R) →
    ∃ R, Q = (∏ j, grpOver_2 p K r m (y j) ^ N j) * R

def PrimeMvPolynomialCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k : ℕ) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K))
    (j₀ : Fin 5) (c' : WittVector p K) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (x : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) (D' Λ Γ : ℝ),
    P ∈ submoduleDep p _ K 1 D' → D' ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    ev K _ (x + ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w]) P -
        supportFilter p K m P x ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ) * D')

def PrimeWittVectorCondition_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    WittVector.truncate (m + 1)
        (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
          aevalIdentity p (arithmeticInProof_2 r m) K IhCases.valuationEqSubring) =
      WittVector.truncate (m + 1)
        (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
            aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) +
          wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) * w)

def PrimeWittVectorCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m k q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) (ρ : Fin 5 → MvPolynomial (IhCases r) (WittVector p K)) (j₀ : Fin 5) (c' : WittVector p K)
    (Y w : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m))) (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (N₀ D : ℕ) (Λ Γ : ℝ),
    WittVector.truncate (m + 1) (wittVector_14 p K r m g₀ θ v * w) =
      WittVector.truncate (m + 1) (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1))) →
    wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) = WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ + Y →
    P.IsWeightedHomogeneous (depInProof_2 p (depInProof 2 (m + 1))) N₀ → N₀ ≤ p ^ m * D → (D : ℝ) ≤ k → 0 ≤ Λ → 0 ≤ Γ →
    (∀ j ≤ m, (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, (WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w).coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Λ * p ^ j / p ^ m)) →
    (∀ j ≤ m, w.coeff j ∈ submoduleDep p (arithmeticInProof_2 r m) K 1 (Γ * p ^ j / p ^ m)) →
    (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * D)) * ev K _ (aevalIdentity_29 p K r m) P -
        ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * D - N₀) *
          supportFilter p K m P
            ![WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4,
              WittVector.map C (θ v) * (WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
                aevalIdentity p (arithmeticInProof_2 r m) K IhCases.polynomialMvPolynomial_4) + Y * w]
            ![0, WittVector.map C c' * aevalAevalIdentity p K r m ρ j₀ * w] ∈
      submoduleInProof_76 p K r m k ρ * submoduleDep p (arithmeticInProof_2 r m) K 1 ((Λ + Γ + (m + 1) * q) * D)

def PrimeWittVectorCondition_6 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (θ : WittVector p K) (e : ℕ) (g : ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (y : IhCases r) (L U : WittVector p (idealMvPowerSeries K (arithmeticInProof_2 r m)))
    (E' : Pt p (Fin 2) (idealMvPowerSeries K (arithmeticInProof_2 r m))) (N : ℕ), P ∈ submoduleInProof_85 p K m θ e g → (N : ℝ) ≤ g - (e + m + 1) →
    (∀ j ≤ m, (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (L.coeff j).vars ∧
      (⟨(y, 0), Nat.succ_pos m⟩ : elimInr (arithmeticInProof_2 r m)) ∉ (U.coeff j).vars) →
    ∃ R, supportFilter p K m P ![L, WittVector.map C θ * L + aevalIdentity p (arithmeticInProof_2 r m) K y ^ e * U] E' = grpOver_2 p K r m y ^ N * R

def PrimeDepCondition_3 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} (dep : ι → ℕ) (m : ℕ) (ω : ι → ℝ)
    (P : idealMvPowerSeries K (depInProof 2 (m + 1))) (x e : Pt p (Fin 2) (idealMvPowerSeries K dep)) (Λ D' : ℝ), 0 ≤ Λ → (∀ l, 0 ≤ ω l) →
    (∀ i, ∀ j ≤ m, (x i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m) ∧
      (e i).coeff j ∈ submoduleDep p dep K ω (Λ * p ^ j / p ^ m)) →
    P ∈ submoduleDep p _ K 1 D' → supportFilter p K m P x e ∈ submoduleDep p dep K ω (Λ * D')

end Arithmetic.BinaryForms.WittVectorWeights
