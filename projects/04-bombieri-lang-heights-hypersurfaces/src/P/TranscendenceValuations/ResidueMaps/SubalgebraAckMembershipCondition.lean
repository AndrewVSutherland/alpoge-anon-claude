import P.TranscendenceValuations.SeparableDerivations.PsiIsTranscendenceBasis

set_option autoImplicit false
noncomputable section
namespace UniformBounds
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Submodule Set
open Fintype (card)
open DynamicalSetting (AlgebraicClosureCarrier)
section uniformMordellCountSharpEqRoot
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ]
def subalgebraInProof_8 (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) (m : ℕ) (w : ∀ O : ValuationSubring K, O.ValueGroup) (g : K) : Prop :=
  ∀ O, KillKillData k O → ∀ π, IooCarrierCondition O π → BoundedByJacobianPower D O m (g * π ^ (m - m ⌈/⌉ μ O)) (w O)
def SubalgebraDerivationCondition (D : σ → Derivation k K K) (m : ℕ) (g : K) : Prop := subalgebraInProof_8 D (fun _ => m) m (fun _ => 1) g
def KerIsOfFinAddOrderRangeKerData (D : σ → Derivation k K K) (μ : ValuationSubring K → ℕ) : Prop := ∀ n (x : Fin n → K), ∃ m > 0, ∃ g ≠ 0, ∀ a ∈ insert 1 (range x), subalgebraInProof_8 D μ m (fun _ => 1) (g * a) ∧ SubalgebraDerivationCondition D m (g * a)
def InsertRangeCondition_2 (y : σ → K) (D : σ → K → K) {M n : ℕ} (x : Fin M → K) (m : ℕ) (s : Fin n → K) {b l : ℕ} (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → σ → K) (N : ℕ) : Prop :=
  insert 1 (range y) ⊆ range x ∧ (∀ i, X i ≠ 0 ∧ X i ∈ range x ∧ (∀ j, X i * e i j ∈ range x) ∧ ∃ o, s o ≠ 0 ∧ (∀ j, X i * s j / s o ∈ range x) ∧
    s o = (∏ j, e i j) * ((Matrix.of fun a c => D a (h i c)).det / ∏ c, h i c) ^ m) ∧ aevalIdentity_2 k x ^ (l + 2 + N) ≤ aevalIdentity_2 k (X ^ (l + 2)) * aevalIdentity_2 k x ^ N
end uniformMordellCountSharpEqRoot
abbrev submoduleInProof_69 (Ω R : Type) [Field Ω] [Field R] [Algebra Ω R] := ∀ (I L : Type) [Field L] [Algebra Ω L], (I → R →ₐ[Ω] L) → ValuationSubring L → ℕ
section
variable (k : Type) {Ω R L κ τ I : Type} [Field k] [Field Ω] [Field R] [Field L] [Algebra Ω R] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ] (μ : submoduleInProof_69 Ω R) (t : τ → Ω) (y : κ → R)
def submoduleInProof_69.ackMembership : ValuationSubring R → ℕ := μ Unit R fun _ => .id Ω R
def SubringSubalgebraCondition_4 [Algebra Ω L] [Fintype I] [DecidableEq I] [Algebra k L] (ι : I → R →ₐ[Ω] L) (m c : ℕ) {l : ℕ} (b : Fin l → Ω) (g : L) : Prop :=
  ∀ D, subringInProof_4 (k := k) (Z t y ι) D → subalgebraInProof_8 D (μ I L ι) m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) g
structure EvenAevalIdentityValuationData [Algebra k Ω] (D : κ → Derivation Ω R R) : Prop where
  inv : ∀ (I I' L L' : Type) [Field L] [Algebra Ω L] [Field L'] [Algebra Ω L'] [Fintype I] (ι : I → R →ₐ[Ω] L) (e : I' ≃ I) (α : L ≃ₐ[Ω] L') O, PadicAlgClCondition ι →
    μ I' L' (fun i => (α : L →ₐ[Ω] L').comp (ι (e i))) O = μ I L ι (O.comap (α : L →+* L'))
  fin : ∃ (n : ℕ) (x : Fin n → R), ∀ O, KillKillData Ω O → (∀ i, x i ∈ O) → μ.ackMembership O = 1
  factorialBound : KerIsOfFinAddOrderRangeKerData D μ.ackMembership
  mvPowerSeriesCoeff_4 : ∀ m > 0, ∀ n (g : Fin n → R), (∀ i, subalgebraInProof_8 D μ.ackMembership m (fun _ => 1) (g i) ∧ SubalgebraDerivationCondition D m (g i)) → ∃ (l : ℕ) (b : Fin l → Ω),
    ∀ (I : Type) [Fintype I] [DecidableEq I], ∃ c, CharZeroCondition_3 k Ω R I fun _ _ _ _ _ ι => ∀ J : I → Fin n, SubringSubalgebraCondition_4 k μ t y ι m c b (∏ i, ι i (g (J i)))
end
def IsTranscendenceBasisSubringCondition (k : Type) [Field k] (p : ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ]
    [Fintype κ] [DecidableEq κ], (τ → Ω) → (κ → R) → (κ → Derivation Ω R R) → submoduleInProof_69 Ω R → Prop) : Prop :=
  ∀ (Ω R τ κ : Type) [Field Ω] [Field R] [Algebra k Ω] [Algebra Ω R] [Algebra k R] [IsScalarTower k Ω R] [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]
    t y D μ, IntermediateFieldCharZeroCondition k Ω → IsTranscendenceBasis k t → subringInProof_4 y D → NumberFieldHeightOneSpectrum Ω R → EvenAevalIdentityValuationData k μ t y D → p Ω R τ κ t y D μ
def SubmoduleSubalgebraCondition : Prop := FrameElimCondition_2 fun k K _ _ _ _ _ _ _ D => ∀ μ m w, (∃ U : Submodule k K, ∀ g, g ∈ U ↔ subalgebraInProof_8 D μ m w g) ∧ (∀ g, TwoFamGenSymData D m w g → subalgebraInProof_8 D μ m w g) ∧
  ∀ g, subalgebraInProof_8 D μ m w g → (∀ m' w' g', subalgebraInProof_8 D μ m' w' g' → subalgebraInProof_8 D μ (m + m') (fun O => w O * w' O) (g * g')) ∧ (∀ w' μ', (∀ O, w O ≤ w' O ∧ (μ' O = 0 ∨ 0 < μ O ∧ μ O ≤ μ' O)) → subalgebraInProof_8 D μ' m w' g) ∧
    ∀ n (x : Fin n → K), (∀ O, KillKillData k O → (∀ i, x i ∈ O) → μ O = 1) → TwoFamGenSymData D m (fun O => w O * ht x O ^ m) g
def ValuationSubringOverCondition_5 : Prop := FrameElimCondition_2 fun F K κ _ _ _ _ _ _ D => ∀ m > 0, ∀ s ≠ 0, SubalgebraDerivationCondition D m s → ∀ O : ValuationSubring K, Over F O → ∃ (l : ℕ) (e : Fin l → K) (h : κ → K),
  (∀ j, e j ∈ O) ∧ (∀ i, ∃ A : Fin l → ℤ, h i = ∏ j, e j ^ A j) ∧ s = (∏ j, e j) * (evalInProof D h / ∏ c, h c) ^ m
def RangeAdjoinCondition_4 : Prop := FrameElimCondition_2 fun F K κ _ _ _ _ _ y D => ∀ m > 0, ∀ n (s : Fin n → K), s ≠ 0 → (∀ i, SubalgebraDerivationCondition D m (s i)) → AdjoinDerivationCondition F (range s) →
  ∃ (M b l N c : ℕ) (x : Fin M → K) (X : Fin b → K) (e : Fin b → Fin l → K) (h : Fin b → κ → K) (θ : K), InsertRangeCondition_2 (k := F) y (D ·) x m s X e h N ∧ adjoin F (range x) = ⊤ ∧
    θ ≠ 0 ∧ 0 < c ∧ (∀ i, θ * x i ∈ aevalIdentity_2 F s ^ c) ∧ ∀ i, ∀ d ≠ (0 : K), ∃ (P : MvPolynomial κ F) (γ : κ →₀ ℕ) (A B : ℕ), γ ∈ P.support ∧
      X i ^ A * (∏ j, e i j) ^ B * (MvPolynomial.aeval (h i) P / (d * ∏ a, h i a ^ γ a)) ∈ aevalIdentity_2 F x ^ A
def RangeAdjoinCondition : Prop := CharZeroCondition_5 fun Ω R _ _ _ => ∀ M (x : Fin M → R), ∀ θ ≠ (0 : R), 1 ∈ range x → adjoin Ω (range x) = ⊤ → ∀ (τ : Type) [Fintype τ] (δ : τ → Derivation ℤ R R) (V : Submodule Ω R) ρ,
  (∀ a c, δ a (algebraMap Ω R c) ∈ range (algebraMap Ω R)) → V.FG → ∃ c : ℕ, ∃ d ≠ (0 : R), ∀ l : ℕ, ∃ K : ℕ → Submodule Ω R, MvPolynomialReflMoveIntegerCases (δ ·) V K ρ ∧
    (∀ i ≤ ρ, K i ≤ span Ω {θ ^ l} * aevalIdentity_2 Ω x ^ c) ∧ θ ^ l * d ∈ K 0
def SubalgebraAckMembershipCondition_2 : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), IsHomogeneousBindCondition Ω ψ ∧ (∀ i, subalgebraInProof_8 D μ.ackMembership m (fun _ => 1) (ψ i)) ∧
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Λ × Fin r) fun _ _ _ _ _ ι => SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m c b (g • colIdentity ψ ι)
def SubalgebraAckMembershipCondition_3 : Prop := IsTranscendenceBasisSubringCondition AlgebraicClosureCarrier fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y D μ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R), (∀ i, subalgebraInProof_8 D μ.ackMembership m (fun _ => 1) (ψ i)) ∧
  ∀ n, CharZeroCondition_3 AlgebraicClosureCarrier Ω R (Fin n) fun _ _ _ _ _ ι => ∃ a : (Fin n → Fin r) → Ω, SubringSubalgebraCondition_4 AlgebraicClosureCarrier μ t y ι m c b (∑ J, a J • ∏ i, ι i (ψ (J i))) ∧ ∑ J, a J • ∏ i, ψ (J i) ≠ 0
end UniformBounds
