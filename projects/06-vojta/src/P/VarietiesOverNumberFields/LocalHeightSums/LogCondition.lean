module
public import P.BombieriLangHeights.ExplicitTowerBounds.TowerCondition
public import P.VojtaSharpForm.GermDepthBounds.ArithmeticCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.TowerBounds
open AbcStatement NumberField MvPolynomial Module Arithmetic.V.EffectiveForm Arithmetic.V.SharpForm Arithmetic.CompleteVarieties Arithmetic.TowerFactorials

def NumberFieldMvPolynomialCondition_91 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (n N : ℕ) (Φ : MvPolynomial (Option (Fin (n + 2))) ℤ),
    let Ψ : MvPolynomial (Fin (n + 2)) k := aeval (fun o : Option (Fin (n + 2)) => o.elim (C θ) X) Φ
    IntermediateField.adjoin ℚ {θ} = ⊤ → θ ≠ 0 → (Exceptional g fun _ : Unit => θ) → Bounded g Φ → 0 < n → n + 2 < N →
      Ψ.IsHomogeneous N → (∀ x : Fin (n + 2) → AlgebraicClosure k, (∀ i, aeval x (pderiv i Ψ) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (x : Fin (n + 2) → F), aeval x Ψ = 0 → x 0 ≠ 0 →
        (Exceptional (e g (finrank ℚ F)) fun l : Fin n => x l.succ.castSucc / x 0) ∨
          Height.logHeight x / finrank ℚ F ≤ err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def TowerLogCondition_5 : Prop :=
  NumberFieldMvPolynomialCondition_91 (fun g _ => towerInProof_3 ((g + 2) ^ 6)) fun g d L => logInProof_45 (towerInProof_3 ((g + 2) ^ 6)) d L

def TowerCondition_10 : Prop := NumberFieldMvPolynomialCondition_91 (fun g => atSum towerInProof_3 ((g + 2) ^ 6)) fun g d L =>
  towerInProof_3 ((g + 2) ^ 6) * (L / d) + towerInProof_3 ((g + 2) ^ 6 + d)

def NumberFieldDimCondition_8 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K D A : V.Divisor)
    (φ : V.K) (κ h a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardNatAbsCondition g →
    K.RegAtEqnCondition (φ • Variety.dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g K i (κ i)) →
    D.IsClosedPresheafCondition → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g D i (h i)) →
    A.AlgebraicIndependentDimCondition m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g j (finrank ℚ F)) (P.value ∘ 𝒜.τ) ∨
    ∀ (c : Place F → Fin (q + 1)) (S : Finset (Place F)), (∀ w, 𝒜.IsMaxOrderIndexSet P w (c w)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value (κ (c w))))) +
          (∑ᶠ w : Place F, -Real.log (w.norm (P.value (h (c w))))) ≤
        (∑ᶠ (w : Place F) (_ : w ∉ S), min (-Real.log (w.norm (P.value (h (c w))))) w.logNorm) + ∑ w ∈ S, w.logNorm +
          1 / (j + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value (a (c w))))) +
            err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def ArithmeticCondition_512 : Prop :=
  NumberFieldDimCondition_8 (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j

def LogCondition_31 : Prop := NumberFieldDimCondition_2 (fun g j _ => threeFold g j) fun g j d L =>
  threeFold g j * (d * (1 + Real.log d) ^ threeFold g j + L)

def LogCondition_36 : Prop := NumberFieldDimCondition_8 (fun g j _ => threeFold g j) fun g j d L =>
  threeFold g j * (d * (1 + Real.log d) ^ threeFold g j + L)

end Arithmetic.TowerBounds
