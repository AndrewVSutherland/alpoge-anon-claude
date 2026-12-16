import P.NumberFieldHouses.SlopeTwoReduction.UseExt

open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField modularFormCard Arithmetic.AllDegreesForm Module
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

def UniformlyEncardCondition.DerivationPosLastInclusionData {F : Type} [Field F] [NumberField F] {n k : ℕ} {ι κ Φ Ψ : Type} (c : UniformlyEncardCondition F n k ι κ Φ Ψ)
    (x : Fin 2 → ι) : Prop := (∀ i, c.w (x i) = 1) ∧ 8 * logFinrank_4 n F ≤ c.θ ∧
  (∀ v : InfinitePlace F, Real.exp (c.θ - 5) ≤ max (v (c.z (x 0))) (v (c.z (x 1)))) ∧
  4 * Real.log (Ideal.absNorm (Ideal.span {c.z (x 0), c.z (x 1)})) ≤ finrank ℚ F * c.θ
def NumberFieldCardCondition_32 (E n a : ℕ) (C : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype ι] [Fintype κ] [Fintype Φ] [Fintype Ψ] (k : ℕ)
    (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (x : Fin 2 → ι), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card Φ * (Fintype.card Ψ + 1) ≤ a → a ≤ k → c.DerivationPosLastInclusionData x →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ k ∧
      grpOver p (fun _ : ι => n) (PrimeFieldClosure p) (rename x h) ∈ Submodule.span (PrimeFieldClosure p) {P | c.ClassesCondition p P} * submoduleDep p _ (PrimeFieldClosure p) 1 k) →
    c.θ < C k * (1 + Real.log (finrank ℚ F)) ^ E
def ArithmeticFlatCondition_13 : Prop := ∀ (E n a : ℕ) (B : ℕ → ℕ), 0 < E → 0 < n → 3 ≤ a → NumberFieldCardCondition_8 E n (7 * a) B →
  NumberFieldCardCondition_32 E n a (arithmeticFlat B)

def NumberFieldLogCondition_36 : Prop := ∀ (F : Type) [Field F] [NumberField F] (a b Δ : 𝓞 F) (θ : ℝ), Δ ≠ 0 → varLocalHeight a ≤ θ → varLocalHeight b ≤ θ →
  32 * (varLocalHeight Δ + Real.log (3 * finrankExp F)) ≤ θ → 320 ≤ θ → (∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)) →
  4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ → ∃ (j : ℕ) (M : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ M ≠ 0 ∧
    Δ ∣ M ∧ 3 * varLocalHeight M ≤ θ ∧ (∀ v : InfinitePlace F, Real.exp (θ - 9) ≤ finrank ℚ F * v ((a + j * b : 𝓞 F) : F)) ∧
    ∀ N : ℕ, Real.exp (3 * θ) ≤ N → ∃ s t : 𝓞 F, Δ ∣ s ∧ Δ ∣ t ∧ N * M = s * (a + j * b) + t * b ∧
      varLocalHeight s ≤ Real.log N - θ / 2 ∧ varLocalHeight t ≤ Real.log N - θ / 2
def PrimeMvPolynomialCondition_47 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k : ℕ) (ι ι' κ κ' : Type) (f : ι → ι') (g : κ → κ')
  (ρ : κ → MvPolynomial ι ℤ) (ρ' : κ' → MvPolynomial ι' ℤ) (u : ι) (u' : ℕ → ι') (e : ℕ → ℕ) (τ' : ι' → ℝ) (γ : ℕ → ℝ),
  (∀ i, ρ' (g i) = rename f (ρ i)) → u' 0 = f u → e 0 = 1 →
  let φ := ev (PrimeFieldClosure p) (fun _ : ι => n) fun l => aevalIdentity p (fun _ : ι' => n) (PrimeFieldClosure p) (f l)
  (∀ P ∈ submoduleInProof_57 p n k ρ, φ P ∈ submoduleInProof_57 p n k ρ') ∧ (∀ x, φ (mvPolynomialSubfield p n x) = mvPolynomialSubfield p n (rename f x)) ∧
  (∀ (D : ℝ), ∀ P ∈ submoduleDep p (fun _ : ι => n) (PrimeFieldClosure p) 1 D, φ P ∈ submoduleDep p (fun _ : ι' => n) (PrimeFieldClosure p) 1 D) ∧
  ∀ P ∈ submoduleSubfield_6 p n k (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) (fun _ => u) (fun _ => 1) (τ' ∘ f) (fun _ => γ 0) 1,
    φ P ∈ submoduleSubfield_6 p n k (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ' i)) u' e τ' γ 1
def PrimeMvPolynomialCondition_45 : Prop := ∀ (p : ℕ) [Fact p.Prime] (n k k₁ k' G j δ : ℕ) (ι κ : Type) (x : Fin 6 → ι) (i₀ i₁ : κ)
  (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → ι) (e : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (Ω : MvPolynomial ι ℤ) (W : ℝ)
  (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)), 0 < n → h ≠ 0 → h.IsHomogeneous δ → δ ≤ k → k₁ + 3 * (G + 2 * k + 1) ≤ k' →
  ρ i₀ = X (x 2) - X (x 0) - (j : MvPolynomial ι ℤ) * X (x 1) → ρ i₁ = X (x 5) - X (x 3) * X (x 2) - X (x 4) * X (x 1) → u 1 = x 2 → e 1 = G →
  mvPolynomialSubfield p n Ω ∈ submoduleDep p _ (PrimeFieldClosure p) 1 k₁ ⊓ submoduleDep p _ (PrimeFieldClosure p) τ W → W + k * τ (x 2) + (G + k) * τ (x 5) ≤ γ 1 →
  mvPolynomialSubfield p n Ω * grpOver p (fun _ : ι => n) (PrimeFieldClosure p) (rename ![x 0, x 1] h) ∈
    (submoduleInProof_15 p (PrimeFieldClosure p) n k' (fun i => symbol p n (ρ i)) ⊔
      submoduleSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) u e τ γ 1) * submoduleDep p _ (PrimeFieldClosure p) 1 k₁ →
  mvPolynomialSubfield p n (Ω * X (x 2) ^ k * X (x 5) ^ (G + k)) ∈ submoduleSubfield_6 p n k' (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (ρ i)) u e τ γ 2

abbrev ExtMvPolynomialCarrier (ι Φ Ψ : Type) : Type := Ext ι Φ Ψ ⊕ Fin 5 ⊕ Φ
open Classical in
def mvPolynomialInProof_313 {ι κ Φ Ψ : Type} [Fintype Φ] (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (x : Fin 2 → ι) (j : ℕ) :
    (κ ⊕ Unit ⊕ Φ × Ψ × Bool) ⊕ Bool ⊕ Φ × Ψ → MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ
  | .inl i => rename .inl (mvPolynomialExt ρ Λ μ use i)
  | .inr (.inl false) => X (.inr (.inl 0)) - X (.inl (.inl (x 0))) - (j : MvPolynomial _ ℤ) * X (.inl (.inl (x 1)))
  | .inr (.inl true) => X (.inr (.inl 3)) - X (.inr (.inl 1)) * X (.inr (.inl 0)) - X (.inr (.inl 2)) * X (.inl (.inl (x 1)))
  | .inr (.inr (f, ψ)) => if ψ ∈ use f then X (.inr (.inl 4)) * X (.inl (.inr (.inr (.inr (f, ψ, false))))) -
      X (.inr (.inr f)) * rename (.inl ∘ .inl) (μ f ψ) else 0
def omega {ι Φ Ψ : Type} [Fintype Φ] (Λ : Φ → MvPolynomial ι ℤ) : MvPolynomial (ExtMvPolynomialCarrier ι Φ Ψ) ℤ :=
  X (.inl (.inr (.inl 1))) * ∑ f, X (.inr (.inr f)) * rename (.inl ∘ .inl) (Λ f)

def NumberFieldPrimeCondition_33 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (p : ℕ) [Fact p.Prime]
  (n k k' G W j : ℕ) (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (x : Fin 2 → ι) (u : ℕ → ExtMvPolynomialCarrier ι Φ Ψ) (e : ℕ → ℕ) (τ : ExtMvPolynomialCarrier ι Φ Ψ → ℝ)
  (γ : ℕ → ℝ) (t : ℝ) (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)), 0 < n → k + 3 ≤ k' → 0 ≤ t → u 0 = .inl (.inr (.inl 0)) → e 0 = 1 →
  γ 0 = (G + 1) * t → (∀ l, τ (.inl (.inl l)) = c.w l * t) → τ (.inl (.inr (.inl 1))) = t →
  (∀ f ψ, τ (.inl (.inr (.inr (.inr (f, ψ, false))))) ≤ ((G : ℝ) - c.E - c.lam f + c.mu f ψ) * t) →
  (∀ f, τ (.inr (.inr f)) ≤ ((W : ℝ) - c.lam f) * t) →
  grpOver p (fun _ : ι => n) (PrimeFieldClosure p) (rename x h) ∈ Submodule.span (PrimeFieldClosure p) {P | c.ClassesCondition p P} * submoduleDep p _ (PrimeFieldClosure p) 1 k →
  mvPolynomialSubfield p n (omega c.Λ) ∈ submoduleDep p _ (PrimeFieldClosure p) 1 (2 * k + 2 : ℕ) ⊓ submoduleDep p _ (PrimeFieldClosure p) τ ((W + 1) * t) ∧
    mvPolynomialSubfield p n (omega c.Λ) * grpOver p (fun _ : ExtMvPolynomialCarrier ι Φ Ψ => n) (PrimeFieldClosure p) (rename ![.inl (.inl (x 0)), .inl (.inl (x 1))] h) ∈
      (submoduleInProof_15 p (PrimeFieldClosure p) n k' (fun i => symbol p n (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j i)) ⊔ submoduleSubfield_6 p n k'
        (fun i => map (Int.castRingHom (WittVectorSubfieldCarrier p)) (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j i)) u e τ γ 1) *
        submoduleDep p _ (PrimeFieldClosure p) 1 (2 * k + 2 : ℕ)

def NumberFieldCardCondition_40 : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι κ Φ Ψ : Type) [Fintype Φ] (n k : ℕ)
  (c : UniformlyEncardCondition F n k ι κ Φ Ψ) (H : NumberFieldAevalFlatUseData c) (x : Fin 2 → ι), 0 < n → 3 ≤ k → Fintype.card Φ ≤ k → c.DerivationPosLastInclusionData x →
  ∃ (j : ℕ) (a M β : 𝓞 F), j ≤ 4 * finrank ℚ F ∧ a ≠ 0 ∧ M ≠ 0 ∧ β ≠ 0 ∧ 15 * c.θ ≤ 16 * normFinrank a ∧ varLocalHeight a ≤ 2 * c.θ ∧
    varLocalHeight M ≤ c.θ ∧ varLocalHeight β ≤ 13 * k ^ 4 * c.θ ∧ ∀ q i : ℕ, 2 ≤ q → i * Real.log q ≤ c.θ → c.θ ≤ (i + 1) * Real.log q → 0 < i →
    ∃ (Y : ExtMvPolynomialCarrier ι Φ Ψ → 𝓞 F) (e : ExtMvPolynomialCarrier ι Φ Ψ → ℕ), (∀ l, Y (.inl (.inl l)) = c.z l ∧ e (.inl (.inl l)) = c.w l * i) ∧
      Y (.inl (.inr (.inl 0))) = H.U ∧ (Y (.inl (.inr (.inl 1))) = H.M ∧ e (.inl (.inr (.inl 1))) = i) ∧
      (∀ f ψ, e (.inl (.inr (.inr (.inr (f, ψ, false))))) = (10 * k ^ 3 - c.E - c.lam f + min (c.mu f ψ) (k ^ 2)) * i) ∧
      (Y (.inr (.inl 0)) = a ∧ e (.inr (.inl 0)) = i) ∧ (Y (.inr (.inl 3)) = M ∧ e (.inr (.inl 3)) = i / 2) ∧
      (∀ f, Y (.inr (.inr f)) = β * H.y f ∧ e (.inr (.inr f)) = (13 * k ^ 4 + 10 * k ^ 3 - c.E - c.lam f) * i) ∧
      (∀ l, RedBaseCondition n (Y l) ∧ e l * Real.log q ≤ 200 * k ^ 4 * c.θ ∧
        varLocalHeight (Y l) - e l * Real.log q ≤ 20 * k ^ 4 * Real.log q + 2 * (1 + Real.log (finrank ℚ F))) ∧
      ∀ r, aeval (fun l => (Y l : F) / (q : F) ^ e l) (mvPolynomialInProof_313 c.ρ c.Λ c.μ c.use x j r) = 0

def ArithmeticFlatCondition_9 : Prop := PrimeMvPolynomialCondition_47 → NumberFieldPrimeCondition_33
def ArithmeticFlatCondition_12 : Prop := ArithmeticAllDegreesFormCondition_7 → NumberFieldCardCondition_33 → NumberFieldInfinitePlaceCondition_26 → NumberFieldLogCondition_36 → NumberFieldCardCondition_40
def ArithmeticFlatCondition_6 : Prop := NumberFieldFractionalIdealCondition → NumberFieldInfinitePlaceCondition → NumberFieldLogCondition_36
def ArithmeticFlatCondition_11 : Prop := NumberFieldCardCondition_25 → PrimeMvPolynomialCondition_9 → NumberFieldCardCondition_40 → NumberFieldPrimeCondition_33 → PrimeMvPolynomialCondition_45 → ArithmeticFlatCondition_13

end Arithmetic.Flat
