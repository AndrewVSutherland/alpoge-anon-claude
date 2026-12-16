import P.AbcPolynomialMethod.AllDegreesAbc.IsForm

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module IsDedekindDomain

abbrev Ext (ι Φ Ψ : Type) : Type := ι ⊕ Fin 4 ⊕ Φ × Bool ⊕ Φ × Ψ × Bool
open Classical in
def mvPolynomialExt {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) : κ ⊕ Unit ⊕ Φ × Ψ × Bool → MvPolynomial (Ext ι Φ Ψ) ℤ
  | .inl i => rename .inl (ρ i)
  | .inr (.inl _) => X (.inr (.inl 1)) * ∑ f, X (.inr (.inr (.inl (f, false)))) * rename .inl (Λ f) -
      X (.inr (.inl 3)) * X (.inr (.inl 0)) - ∑ f, X (.inr (.inr (.inl (f, true)))) * rename .inl (Λ f)
  | .inr (.inr (f, ψ, false)) => if ψ ∈ use f then (1 + X (.inr (.inl 2)) * X (.inr (.inl 0))) *
      X (.inr (.inr (.inr (f, ψ, false)))) - X (.inr (.inr (.inl (f, false)))) * rename .inl (μ f ψ) else 0
  | .inr (.inr (f, ψ, true)) => if ψ ∈ use f then X (.inr (.inr (.inl (f, true)))) * rename .inl (μ f ψ) -
      X (.inr (.inr (.inr (f, ψ, true)))) * X (.inr (.inl 0)) else 0
def castSuccEqLast (p : ℕ) [Fact p.Prime] (n : ℕ) {ι Φ Ψ : Type} : ExpSymSubmoduleValuationSubringData p n ι →ₐ[ResidueGeometry.PrimeFieldClosure p] ExpSymSubmoduleValuationSubringData p n (Ext ι Φ Ψ) :=
  ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) fun l => aevalIdentity p (fun _ : Ext ι Φ Ψ => n) (ResidueGeometry.PrimeFieldClosure p) (.inl l)

def NumberFieldLogCondition_31 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ), 0 < n → ∃ Δ : 𝓞 F, Δ ≠ 0 ∧
  (∀ x, RedBaseCondition n (Δ * x)) ∧ 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ logFinrank_4 n F ∧ 40 ≤ logFinrank_4 n F
def NumberFieldCardCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (Δ : 𝓞 F), Fintype.card Φ ≤ k → Δ ≠ 0 → 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ c.θ →
  40 ≤ c.θ → ∃ y : Φ → 𝓞 F, (∀ f, Δ * ∏ g, aeval c.z (c.Λ g) ∣ y f) ∧
    (∀ f, ∀ ψ ∈ c.use f, varLocalHeight (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ) ∧
    (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)) ∧
    ∑ f, y f * aeval c.z (c.Λ f) ≠ 0 ∧ normFinrank (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ ∧
    finrank ℚ F * ((10 * k ^ 3 - c.E) * c.θ - 2) + ∑ v : InfinitePlace F, v.mult * c.V v ≤
      finrank ℚ F * normFinrank (∑ f, y f * aeval c.z (c.Λ f))
def NumberFieldLogCondition_38 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (Δ Θ : 𝓞 F), Δ ≠ 0 → Θ ≠ 0 → 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ c.θ →
  ∏ g, aeval c.z (c.Λ g) ∣ Θ → ∃ U M : 𝓞 F, U ≠ 0 ∧ M ≠ 0 ∧ Δ ∣ U ∧ Δ ∣ M ∧ varLocalHeight M ≤ c.θ ∧
    (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ varLocalHeight U ≤ normFinrank Θ + (k ^ 3 + 1) * c.θ ∧
    finrank ℚ F * normFinrank Θ + ∑ v ∈ c.S, ((c.up v : ℝ) - valuationIdentity v (aeval c.z (c.Λ (c.fin v)))) * eNNRealLeMetric v ≤
      finrank ℚ F * normFinrank U ∧
    ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * Θ * x = A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ varLocalHeight (B f) ≤ varLocalHeight U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def NumberFieldInfinitePlaceCondition_26 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (y : Φ → 𝓞 F) (u : 𝓞 F)
  (N : ℤ) (b : ℝ), u ≠ 0 → (∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * b) →
  ∃ m : 𝓞 F, varLocalHeight ((N : 𝓞 F) + m * u) ≤ varLocalHeight u + Fintype.card Φ * b + Real.log (3 * finrankExp F) ∧
    ∀ f, varLocalHeight (((N : 𝓞 F) + m * u) * y f) ≤ varLocalHeight u + Fintype.card Φ * b + Real.log (3 * finrankExp F)
structure NumberFieldAevalFlatUseData {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} [Fintype Φ] (c : UniformlyEncardCondition F n k ι κ Φ Ψ) where
  Δ : 𝓞 F
  y : Φ → 𝓞 F
  U : 𝓞 F
  M : 𝓞 F
  ne : Δ ≠ 0 ∧ U ≠ 0 ∧ M ≠ 0 ∧ ∑ f, y f * aeval c.z (c.Λ f) ≠ 0
  flat : (∀ x, RedBaseCondition n (Δ * x)) ∧ Δ ∣ U ∧ Δ ∣ M ∧ ∀ f, Δ ∣ y f
  small : 4 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ logFinrank_4 n F ∧ 40 ≤ c.θ ∧ varLocalHeight M ≤ c.θ ∧ varLocalHeight U ≤ 14 * k ^ 3 * c.θ ∧
    normFinrank (∑ f, y f * aeval c.z (c.Λ f)) ≤ 12 * k ^ 3 * c.θ
  term : ∀ f, ∀ ψ ∈ c.use f, varLocalHeight (y f * aeval c.z (c.μ f ψ)) ≤ (10 * k ^ 3 - c.E - c.lam f + c.mu f ψ) * c.θ
  mean : ∀ f, ∑ v : InfinitePlace F, v.mult * Real.posLog (v (y f)) ≤ finrank ℚ F * (12 * k ^ 3 * c.θ)
  place : (∀ v : InfinitePlace F, house (U : F) ≤ 3 * v U) ∧ (10 * k ^ 3 + 3) * c.θ ≤ normFinrank U
  solve : ∀ x : 𝓞 F, ∃ (A₀ : 𝓞 F) (B : Φ → 𝓞 F), M * (∑ f, y f * aeval c.z (c.Λ f)) * x =
    A₀ * U + ∑ f, B f * aeval c.z (c.Λ f) ∧ Δ ∣ A₀ ∧
      ∀ f, Δ ∣ B f ∧ varLocalHeight (B f) ≤ varLocalHeight U + c.θ ∧ ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ)
def NumberFieldCardCondition_25 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCondition F n k ι κ Φ Ψ), 0 < n → Fintype.card Φ ≤ k → Nonempty (NumberFieldAevalFlatUseData c)
def NumberFieldCardCondition_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (H : NumberFieldAevalFlatUseData c) (q i : ℕ), 3 ≤ k → Fintype.card Φ ≤ k → 2 ≤ q → i * Real.log q ≤ c.θ →
  c.θ ≤ (i + 1) * Real.log q → 0 < i → ∃ (Y : Ext ι Φ Ψ → 𝓞 F) (e : Ext ι Φ Ψ → ℕ),
    (∀ l, Y (.inl l) = c.z l ∧ e (.inl l) = c.w l * i) ∧ Y (.inr (.inl 0)) = H.U ∧ Y (.inr (.inl 1)) = H.M ∧
    e (.inr (.inl 1)) = i ∧ (∀ f ψ, e (.inr (.inr (.inr (f, ψ, false)))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i ∧
      (ψ ∈ c.use f → Y (.inr (.inr (.inr (f, ψ, false)))) = H.y f * aeval c.z (c.μ f ψ))) ∧
    (∀ l, RedBaseCondition n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧ varLocalHeight (Y l) - e l * Real.log q ≤ 20 * k ^ 3 * Real.log q) ∧
    ∀ j, aeval (fun l => (Y l : F) / (q : F) ^ e l) (mvPolynomialExt c.ρ c.Λ c.μ c.use j) = 0
def PrimeMvPolynomialCondition_35 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
  (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ) (mu : Φ → Ψ → ℕ)
  (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : ExpSymSubmoduleValuationSubringData p n ι), 0 < n → k + 3 ≤ k' → 0 ≤ t → (∀ l, τ (.inl l) = w l * t) →
  τ (.inr (.inl 1)) = t → (∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t) →
  P ∈ submoduleDep p _ _ 1 k → (∀ f, InfinitePlaceFinitePlaceCondition p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) →
  ∃ R : Φ → Ψ → ExpSymSubmoduleValuationSubringData p n ι,
    mvPolynomialSubfield p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, mvPolynomialSubfield p n (X (.inr (.inr (.inr (f, ψ, false))))) * castSuccEqLast p n (R f ψ) ∈
      submoduleSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolynomialExt ρ Λ μ use i)) (fun _ => .inr (.inl 0))
        (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
    ∀ f, mvPolynomialSubfield p n (Λ f) * P - ∑ ψ ∈ use f, mvPolynomialSubfield p n (μ f ψ) * R f ψ ∈ submoduleInProof_57 p n k ρ
def PrimeMvPolynomialCondition_9 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι κ : Type) (ρ : κ → MvPolynomial ι ℤ) (z : ι → WittVectorSubfieldCarrier p), 0 < n →
  (∀ f, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z (mvPolynomialSubfield p n f) = (aeval z f).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ f j, j < n → ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z ((symbol p n f).coeff j) = (aeval z f).coeff j) ∧
  ((∀ i, aeval z (ρ i) = 0) → ∀ P ∈ submoduleInProof_57 p n k ρ, ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) z P = 0) ∧
  ∀ (Φ Ψ : Type) (z' : Ext ι Φ Ψ → WittVectorSubfieldCarrier p) (P : ExpSymSubmoduleValuationSubringData p n ι), ev (ResidueGeometry.PrimeFieldClosure p) (fun _ => n) z' (castSuccEqLast p n P) =
    ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (fun l => z' (.inl l)) P

def ArithmeticFlatCondition_8 : Prop := NumberFieldDifferentIdealCondition → NumberFieldFractionalIdealCondition → NumberFieldLogCondition_31
def ArithmeticFlatCondition_4 : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldCardCondition_36
def ArithmeticFlatCondition_5 : Prop := NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition → NumberFieldLogCondition_38
def ArithmeticFlatCondition_10 : Prop := NumberFieldFractionalIdealCondition_2 → NumberFieldInfinitePlaceCondition_26
def ArithmeticFlatCondition_7 : Prop := NumberFieldLogCondition_31 → NumberFieldCardCondition_36 → NumberFieldLogCondition_38 → NumberFieldCardCondition_25
def ArithmeticFlatCondition_3 : Prop := ArithmeticAllDegreesFormCondition_7 → NumberFieldInfinitePlaceCondition_26 → NumberFieldCardCondition_33
def ArithmeticFlatCondition : Prop := NumberFieldCardCondition_25 → NumberFieldCardCondition_33 → PrimeMvPolynomialCondition_35 → PrimeMvPolynomialCondition_9 → IdealMvPolynomialCondition_21

end Arithmetic.Flat
