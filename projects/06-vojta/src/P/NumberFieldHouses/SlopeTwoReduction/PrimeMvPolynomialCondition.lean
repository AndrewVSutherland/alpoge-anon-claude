import P.AbcPolynomialMethod.AllDegreesAbc.RenameElimInr

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def PrimeCondition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ν ν' κ κ' φ : Type) (n k k' s : ℕ)
    (ψ : idealMvPowerSeries K (fun _ : ν => n) →ₐ[K] idealMvPowerSeries K (fun _ : ν' => n)) (r : Pt p κ (idealMvPowerSeries K fun _ : ν => n))
    (r' : Pt p κ' (idealMvPowerSeries K fun _ : ν' => n)) (τ : ν → ℝ) (τ' : ν' → ℝ) (γ γ' : ℕ → ℝ)
    (U : ℕ → φ → idealMvPowerSeries K fun _ : ν => n) (U' : ℕ → φ → idealMvPowerSeries K fun _ : ν' => n),
    (submoduleDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤ submoduleDep p (fun _ : ν' => n) K 1 k' →
    (∀ j < s, (submoduleDep p (fun _ : ν => n) K 1 k ⊓ submoduleDep p (fun _ : ν => n) K τ (γ j)).map ψ.toLinearMap ≤
      submoduleDep p (fun _ : ν' => n) K 1 k' ⊓ submoduleDep p (fun _ : ν' => n) K τ' (γ' j)) →
    (submoduleInProof_15 p K n k r).map ψ.toLinearMap ≤ submoduleInProof_15 p K n k' r' →
    (∀ j < s, ∀ f, Submodule.span K {ψ (U j f)} * (submoduleDep p (fun _ : ν => n) K 1 k).map ψ.toLinearMap ≤
      (Submodule.span K {U' j f} ⊔ submoduleInProof_15 p K n k' r') * submoduleDep p (fun _ : ν' => n) K 1 k') →
    (null p K n k r τ γ U s).map ψ.toLinearMap ≤ null p K n k' r' τ' γ' U' s

def PrimeSubmoduleDepCondition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (ω : ι → ℝ) (ω' : ι' → ℝ)
    (c γ : ℝ), 0 ≤ c → (∀ l, ω' (f l) = c * ω l) →
    (submoduleDep p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤ submoduleDep p (fun _ : ι' => n) K ω' (c * γ) ∧
    (submoduleDep_3 p (fun _ : ι => n) K ω γ).map (renameElimInr K n f).toLinearMap ≤ submoduleDep_3 p (fun _ : ι' => n) K ω' (c * γ)

def PrimeCondition_12 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] (ι ι' : Type) (n : ℕ)
    (f : ι → ι') (z : Pt p ι' S) (G : idealMvPowerSeries K fun _ : ι => n),
    ev K (fun _ : ι' => n) z (renameElimInr K n f G) = ev K (fun _ : ι => n) (fun l => z (f l)) G

def PrimeGrpOverCondition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' : Type) (n : ℕ) (f : ι → ι') (l : ι),
    renameElimInr K n f (grpOver p (fun _ : ι => n) K (X l)) = grpOver p (fun _ : ι' => n) K (X (f l))

def PrimeMvPolynomialCondition_11 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι ι' : Type) (n : ℕ) (f : ι → ι') (P : MvPolynomial ι (WittVectorSubfieldCarrier p)),
    eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι' => n) (ResidueGeometry.PrimeFieldClosure p)) (rename f P) =
      WittVector.map (renameElimInr (ResidueGeometry.PrimeFieldClosure p) n f).toRingHom
        (eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ι => n) (ResidueGeometry.PrimeFieldClosure p)) P)

def PrimeWittVectorCondition_16 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι ι' κ κ' : Type) (n k k' : ℕ) (f : ι → ι') (e : κ → κ')
    (r : Pt p κ (idealMvPowerSeries K fun _ : ι => n)) (r' : Pt p κ' (idealMvPowerSeries K fun _ : ι' => n)), k ≤ k' →
    (∀ i, r' (e i) = WittVector.map (renameElimInr K n f).toRingHom (r i)) →
    (submoduleInProof_15 p K n k r).map (renameElimInr K n f).toLinearMap ≤ submoduleInProof_15 p K n k' r'

def PrimeSubfieldCondition_18 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν κ : Type) (n k k' g : ℕ) (r : Pt p κ (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) fun _ : ν => n)) (i : κ)
    (m : WittVectorSubfieldCarrier p) (a b c : ν), 0 < n → IsUnit m → g ≤ k → 3 * k ≤ k' →
    r i = eval₂ (WittVector.map C) (aevalIdentity p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p)) (C m * X a - X b * X c) →
    Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) (X a) ^ g} *
        submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 k ≤
      (Submodule.span (ResidueGeometry.PrimeFieldClosure p) {grpOver p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) (X b) ^ g} ⊔
        submoduleInProof_15 p (ResidueGeometry.PrimeFieldClosure p) n k' r) * submoduleDep p (fun _ : ν => n) (ResidueGeometry.PrimeFieldClosure p) 1 k'

def PrimeMvPolynomialCondition_20 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι κ : Type) (n s k k' : ℕ) (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (U V m : Fin s → WittVectorSubfieldCarrier p),
    0 < n → 3 * k ≤ k' → (∀ j, IsUnit (m j)) → (∀ j < s, g j ≤ k) →
    SubmoduleSubfieldSubfieldCondition p n s k' (elimInProof_25 z U V) (mvPolynomialInProof_129 ρ u m) (inrInl_11 u s) g (elimInProof_28 τ) (fun j => γ j / 2) →
    SubmoduleSubfieldSubfieldCondition p n s k z ρ u g τ γ

end Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition
