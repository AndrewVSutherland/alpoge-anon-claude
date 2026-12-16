module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.NumberFieldClosedsCondition
public import P.EffectiveLogDerivatives.AckermannBounds.ValuationConditionJumpAckCondition

@[expose] public section

namespace Arithmetic.CompleteVarieties
def finrankBound_6 : ℕ → ℕ := V.EffectiveForm.jump^[2] V.EffectiveLogDerivatives.jumpAck
def ackInProof : ℕ → ℕ := V.EffectiveForm.jump^[2] V.EffectiveLogDerivatives.ackInProof
def factorial (g : ℕ) : ℕ+ := ⟨g.factorial, g.factorial_pos⟩
end Arithmetic.CompleteVarieties

noncomputable section
namespace Arithmetic.CompleteVarieties
open NumberField Module Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives

namespace Variety
variable {k : Type} [Field k] [NumberField k] (V : Variety k)

instance : CharZero V.K := charZero_of_injective_algebraMap (algebraMap k V.K).injective

structure Atlas (q s : ℕ) where
  U : Fin (q + 1) → V.X.affineOpens
  t : Fin (q + 1) → Fin s → V.K
  base : Fin V.dim → Fin s
  covers : ∀ x, ∃ i, x ∈ (U i).1
  coordinates : ∀ i, IdealMvPolynomialAevalEqZeroLinear (U i) (t i)
  ne_zero : ∀ i j, t i j ≠ 0
  generates : gen (t 0) = ⊤
  independent : AlgebraicIndependent ℚ (t 0 ∘ base)

variable {V} {q s : ℕ}

def Atlas.τ (𝒜 : V.Atlas q s) : Fin V.dim → V.K := 𝒜.t 0 ∘ 𝒜.base

def Atlas.CardNatAbsCondition (𝒜 : V.Atlas q s) (g : ℕ) : Prop := q + s ≤ g ∧ ∀ i j, AlgOfSize g 𝒜.τ (𝒜.t i j)

def Atlas.GroundMvPolynomialMonicDownData (𝒜 : V.Atlas q s) (g : ℕ) (D : V.Divisor) (i : Fin (q + 1)) (f : V.K) : Prop :=
  D.EqnCondition_3 (𝒜.U i) f ∧ AlgOfSize g 𝒜.τ f

def Atlas.IsMaxOrderIndexSet (𝒜 : V.Atlas q s) {F : Type} [Field F] [NumberField F] [Algebra k F] (P : V.Point F) (w : Place F)
    (i : Fin (q + 1)) : Prop := P.pt ∈ (𝒜.U i).1 ∧ ∀ i', P.pt ∈ (𝒜.U i').1 → ∀ B ≥ 1,
      (∀ j, w.norm (P.value (𝒜.t i' j)) ≤ B) → ∀ j, w.norm (P.value (𝒜.t i j)) ≤ B

def Divisor.AlgebraicIndependentDimCondition (A : V.Divisor) (m : ℕ) (σ : Fin (V.dim + 1) → V.K) : Prop :=
  0 < m ∧ σ 0 ≠ 0 ∧ (∀ l, A.WittVectorMvPolynomialCondition m (σ l)) ∧ AlgebraicIndependent k fun l : Fin V.dim => σ l.succ / σ 0
end Variety

def NumberFieldDimCondition_4 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s) (K A : V.Divisor)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.CardNatAbsCondition g →
    K.RegAtEqnCondition (φ • Variety.dimInProof_4 𝒜.τ) → AlgOfSize g 𝒜.τ φ → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g K i (κ i)) →
    A.AlgebraicIndependentDimCondition m σ → m ≤ g → (∀ l, AlgOfSize g 𝒜.τ (σ l)) → (∀ i, 𝒜.GroundMvPolynomialMonicDownData g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (e g (finrank ℚ F)) (P.value ∘ 𝒜.τ) ∨
    ∀ (c : Place F → Fin (q + 1)) (T : Finset (Place F)) (D : T → V.Divisor) (h : T → V.K),
      (∀ w, 𝒜.IsMaxOrderIndexSet P w (c w)) → (∀ w, (D w).IsClosedPresheafCondition ∧ 𝒜.GroundMvPolynomialMonicDownData g (D w) (c w) (h w)) →
      (∑ᶠ w : Place F, -Real.log (w.norm (P.value (κ (c w))))) +
          ∑ w : T, (-Real.log (w.1.norm (P.value (h w))) - w.1.logNorm) ≤
        1 / (g + 1) * (∑ᶠ w : Place F, -Real.log (w.norm (P.value (a (c w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def NumberFieldPointCondition_2 : Prop := NumberFieldDimCondition_4 (atSum G) fun g d L => L + G (g + d)
def NumberFieldPointCondition_5 : Prop := NumberFieldDimCondition_4 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)
def NumberFieldPointCondition : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : Variety k) (q s : ℕ) (𝒜 : V.Atlas q s), 𝒜.CardNatAbsCondition g →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.Point F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    Exceptional (G g) (P.value ∘ 𝒜.τ) ∨
    ∀ w i, 𝒜.IsMaxOrderIndexSet P w i → ∀ j, w.norm (P.value (𝒜.t i j)) ≤ w.bound (factorial (G g))

def ExplicitInequalitiesImpl : Prop := (Computable finrankBound_6 ∧ NumberFieldPointCondition_2 finrankBound_6) ∧
  Computable ackInProof ∧ NumberFieldPointCondition_5 ackInProof ∧ NumberFieldPointCondition ackInProof

end Arithmetic.CompleteVarieties
