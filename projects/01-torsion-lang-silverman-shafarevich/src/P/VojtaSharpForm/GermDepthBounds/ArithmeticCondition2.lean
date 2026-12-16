module
public import P.AbcPolynomialMethod.AbcStatements.VarietyAtlas
public import P.AbcPolynomialMethod.AbcStatements.Tower

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties

def NumberFieldDimCondition_2 (e : ℕ → ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g j : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K A : V.Divisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardNatAbsCondition g →
    K.RegAtEqnCondition (φ • Variety.dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g K i (κ i)) →
    A.AlgebraicIndependentDimCondition m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g j (finrank ℚ F)) (P.value ∘ 𝒜.τ) ∨
    ∀ (c : Place F → Fin (q + 1)) (T : Finset (Place F)) (D : T → V.Divisor) (h : T → V.K),
      (∀ w, 𝒜.IsMaxOrderIndexSet P w (c w)) → (∀ w, (D w).IsClosedPresheafCondition ∧ 𝒜.GroundMvPolynomialMonicDownData g (D w) (c w) (h w)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value (h w))) - w.1.logNorm) ≤
        1 / (j + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value (a (c w))))) +
          err g j (finrank ℚ F) (Real.log |(discr F : ℝ)|)

theorem NumberFieldDimCondition_2.errGt {e : ℕ → ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (h : NumberFieldDimCondition_2 e err) :
    NumberFieldDimCondition_4 (fun g => e g g) fun g => err g g := fun g => h g g

def threeFold (b j : ℕ) : ℕ := AbcStatement.tower 3 ((j + 2) ^ 2 ^ (2 * 10 ^ 15 * (b + 1) ^ 5))

def ArithmeticCondition_32 : Prop := NumberFieldDimCondition_2 (fun g j d => threeFold (g + d) j) fun g j d L => L + threeFold (g + d) j

end Arithmetic.V.SharpForm
