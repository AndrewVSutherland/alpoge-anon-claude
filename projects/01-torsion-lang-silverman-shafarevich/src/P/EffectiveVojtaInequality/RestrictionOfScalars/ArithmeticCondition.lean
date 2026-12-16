module
public import P.EffectiveVojtaInequality.RestrictionOfScalars.NumberFieldPolynomialCondition

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField

def wittVectorAevalIdentity_2 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K) :
    idealMvPowerSeries K (fun _ : ι × Fin d => n) →ₐ[K] idealMvPowerSeries K (fun _ : ι × Fin d => n) :=
  ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d,
    WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ι × Fin d => n)) (c q.2 a) * aevalIdentity p (fun _ : ι × Fin d => n) K (q.1, a))

def PrimeWittVectorCondition_23 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (ω : ι → ℝ) (a : ProjectiveVarietiesCondition (fun _ : ι × Fin d => n)),
    wittVectorAevalIdentity_2 p K ι d n c (monomial a 1) ∈ submoduleDep_2 p (fun _ : ι × Fin d => n) K (fun q => ω q.1) (asIdealEqP p (fun q => ω q.1) a)

def PrimeWittVectorCondition_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (d n : ℕ) (c : Fin d → Fin d → WittVector p K)
    (S : Type) [CommRing S] [Algebra K S] (z : Pt p (ι × Fin d) S),
    (ev K (fun _ : ι × Fin d => n) z).comp (wittVectorAevalIdentity_2 p K ι d n c) =
      ev K (fun _ : ι × Fin d => n) (fun q => ∑ a : Fin d, WittVector.map (algebraMap K S) (c q.2 a) * z (q.1, a))

def PrimeCharPCondition_112 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι] (d n : ℕ)
    (c : Fin d → Fin d → WittVector p K) (q : ι × Fin d),
    wittVectorAevalIdentity_2 p K ι d n c (grpOver p (fun _ : ι × Fin d => n) K (X q)) =
      grpOver p (fun _ : ι × Fin d => n) K (∑ a : Fin d, C (((c q.2 a).coeff 0) ^ p ^ (n - 1)) * X (q.1, a))

def PrimeCondition_25 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : idealMvPowerSeries K (fun _ : ν => n) →ₐ[K] idealMvPowerSeries K (fun _ : ν => n)) (r : Pt p κ (idealMvPowerSeries K fun _ : ν => n))
    (r' : Pt p κ' (idealMvPowerSeries K fun _ : ν => n)) (τ τ' : ν → ℝ) (γ γ' : ℕ → ℝ) (U U' : ℕ → φ → idealMvPowerSeries K fun _ : ν => n),
    (submoduleDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDep p (fun _ : ν => n) K 1 k' →
    (∀ j < s, (submoduleDep p (fun _ : ν => n) K 1 k ⊓ submoduleDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ν => n) K 1 k' ⊓ submoduleDep p (fun _ : ν => n) K τ' (γ' j)) →
    (submoduleInProof_15 p K n k r).map ψ.toLinearMap ≤ submoduleInProof_15 p K n k' r' →
    (∀ j < s, ∀ f, ψ (U j f) ∈ Submodule.span K {U' j f}) →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def PrimeSubmoduleDepCondition_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν : Type) (n k : ℕ) (τ : ν → ℝ) (δ γ : ℝ), 0 ≤ δ →
    submoduleDep p (fun _ : ν => n) K 1 k ⊓ submoduleDep p (fun _ : ν => n) K τ γ ≤
      submoduleDep p (fun _ : ν => n) K (fun l => τ l + δ) (γ + δ * k)

def PrimeWittVectorCondition_33 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν κ : Type) (d n k : ℕ)
    (ψ : idealMvPowerSeries K (fun _ : ν => n) →ₐ[K] idealMvPowerSeries K (fun _ : ν => n)) (e : Fin d → Fin d → WittVector p K)
    (r r' : Pt p (κ × Fin d) (idealMvPowerSeries K fun _ : ν => n)),
    (∀ i q, ∀ j < n, (WittVector.map ψ.toRingHom (r (i, q))).coeff j =
      (∑ b : Fin d, WittVector.map (C : K →+* idealMvPowerSeries K (fun _ : ν => n)) (e q b) * r' (i, b)).coeff j) →
    (submoduleInProof_15 p K n k r).map ψ.toLinearMap ≤ submoduleInProof_15 p K n k r'

def NumberFieldPolynomialCondition_13 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) (n k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ)
    (co : 𝓞 F →+ (Fin d → ℤ)) (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (ρ : κ → MvPolynomial ι (𝓞 F))
    (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
    NumberFieldPolynomialRankNullData F d θ f Δ co → ¬ (p : ℤ) ∣ Δ → (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (evalDistinct_2 (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ∀ i q, ∀ j < n,
      (WittVector.map (wittVectorAevalIdentity_2 p (ResidueGeometry.PrimeFieldClosure p) ι d n
          (fun q a => Ring.inverse (Δ : WittVector p (ResidueGeometry.PrimeFieldClosure p)) * σ q (θ ^ (a : ℕ)))).toRingHom
        (eval₂ ((WittVector.map C).comp (σ q))
          (fun l => aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p) (l, q)) (ρ i))).coeff j =
      (∑ b : Fin d, WittVector.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι × Fin d => n))
          (Ring.inverse (Δ : WittVector p (ResidueGeometry.PrimeFieldClosure p)) ^ (k + 1) * σ q (θ ^ (b : ℕ))) *
        aeval (aevalIdentity p (fun _ : ι × Fin d => n) (ResidueGeometry.PrimeFieldClosure p)) (ρ' (i, b))).coeff j

def NumberFieldPolynomialCondition_21 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ))
    (Nf : MvPolynomial (Fin d) ℤ) (p : ℕ) [Fact p.Prime] (σ : Fin d → (𝓞 F →+* WittVector p (ResidueGeometry.PrimeFieldClosure p))),
    NumberFieldPolynomialRankNullData F d θ f Δ co → (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResidueGeometry.PrimeFieldClosure p))) →
    ∏ i : Fin d, ∑ a : Fin d, C (σ i (θ ^ (a : ℕ))) * X a = map (Int.castRingHom _) Nf

def PrimeConditionCondition_17 : Prop :=
  PrimeWittVectorCondition_23 → PrimeWittVectorCondition_25 → PrimeCharPCondition_112 → PrimeCondition_25 → PrimeSubmoduleDepCondition_5 → PrimeWittVectorCondition_33 → NumberFieldPolynomialCondition_13 → NumberFieldPolynomialCondition_21 → NumberFieldPolynomialCondition_15

def PrimePolynomialCondition_4 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (f : Polynomial ℤ) (a : ResidueGeometry.PrimeFieldClosure p), f.Monic → Polynomial.aeval a f = 0 →
    Polynomial.aeval a (Polynomial.derivative f) ≠ 0 →
    ∃ α : WittVector p (ResidueGeometry.PrimeFieldClosure p), Polynomial.aeval α f = 0 ∧ α.coeff 0 = a

def ArithmeticCondition_316 : Prop := PrimePolynomialCondition_4 → NumberFieldPolynomialCondition_11

end Arithmetic
