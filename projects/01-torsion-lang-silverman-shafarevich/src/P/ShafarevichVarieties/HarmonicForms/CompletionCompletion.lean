import P.ShafarevichVarieties.SystemsOfHodgeBundles.GeneralPosition

noncomputable section

open Filter Topology Asymptotics Metric UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge

structure NormedAddCommGroupInnerProductData (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] where
  n : ℕ
  d : Module.End ℂ S
  (N L Λ h : S →L[ℂ] S)

variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀]

abbrev padicIntIffValuation (X : S →L[ℂ] S) : Module.End ℂ S := X.toLinearMap

namespace NormedAddCommGroupInnerProductData
variable (P : NormedAddCommGroupInnerProductData S)

def T : S →L[ℂ] S := P.N + I • (P.L - P.Λ)
def σ : S →L[ℂ] S := mvPolynomialPolynomial_3 P.n P.T
def Q (u v : S) : ℂ := ⟪u, P.σ v⟫_ℂ
def supportEqUpdate : Module.End ℂ S := padicIntIffValuation P.N * P.d - P.d * padicIntIffValuation P.N
def endInProof_2 : Module.End ℂ S := (1 / 2 : ℂ) • (P.d + P.supportEqUpdate)
def grpOver : Module.End ℂ S := (1 / 2 : ℂ) • (P.d - P.supportEqUpdate)
def d' : Module.End ℂ S := -(padicIntIffValuation P.σ * P.d * padicIntIffValuation P.σ)
def endInProof_11 : Module.End ℂ S := -(padicIntIffValuation P.σ * P.grpOver * padicIntIffValuation P.σ)
def endInProof_8 : Module.End ℂ S := -(padicIntIffValuation P.σ * P.endInProof_2 * padicIntIffValuation P.σ)
def vanishingIdealIff : Subalgebra ℂ (S →L[ℂ] S) := Algebra.adjoin ℂ {P.N, P.L, P.Λ}

structure CommuteSubmoduleCompletionData : Prop where
  sl : SubmoduleNilIsNilpotentPeriodData P.L P.Λ P.h
  commuteInProof_2 : Commute P.N P.L
  commuteInProof_12 : Commute P.N P.Λ
  grImpl : AevalLagrangeCondition P.n P.T
  completionInProof_2 : InrInlCondition_2 (padicIntIffValuation P.N) (padicIntIffValuation P.N)
  completionInProof : InrInlCondition_2 (padicIntIffValuation P.L) (padicIntIffValuation P.Λ)
  sq : P.d * P.d = 0
  subInProof_13 : Commute (padicIntIffValuation P.L) P.d
  hd : submoduleInProof_3 (padicIntIffValuation P.h) P.d 1
  argInProof_2 : padicIntIffValuation P.N * P.supportEqUpdate - P.supportEqUpdate * padicIntIffValuation P.N = P.d
  hEqInProof_9 : ∀ u v, P.Q (P.d u) v = -P.Q u (P.d v)

structure BddCommSmoothCompletionData (J : ℕ → S →L[ℂ] S) : Prop where
  symm : ∀ k u v, P.Q (J k u) v = P.Q u (J k v)
  bdd : ∃ C, ∀ k, ‖J k‖ ≤ C
  hNormBound : ∃ C, ∀ k u, ‖P.d (J k u) - J k (P.d u)‖ ≤ C * ‖u‖
  comm : ∀ b ∈ P.vanishingIdealIff, ∃ C, ∀ k u, ‖P.d (b (J k u) - J k (b u))‖ ≤ C * ‖u‖
  smooth : ∀ k, ∃ C, ∀ u, ‖P.d (J k u)‖ ≤ C * ‖u‖
  homotopy : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, ∃ A R : S →L[ℂ] S, ‖A‖ ≤ ε ∧ ‖R‖ ≤ ε ∧
    ∀ u, J k u - u = P.d (A u) + A (P.d u) + R u
  compact : ∀ k, ∀ δ > (0 : ℝ), ∃ (m : ℕ) (F : S →L[ℂ] (Fin m → ℂ)), ∀ u, ‖J k u‖ ≤ δ * ‖u‖ + ‖F u‖

def CompletionCondition_2 : Prop := P.CommuteSubmoduleCompletionData ∧ ∃ J, P.BddCommSmoothCompletionData J

def NegZeroBoxCondition (X : Module.End ℂ S) (u : Completion S) : Prop := ∀ s : S, ⟪((X s : S) : Completion S), u⟫_ℂ = 0

def submoduleCompletion_3 : Submodule ℂ (Completion S) where
  carrier := {u | NegZeroBoxCondition P.d u ∧ NegZeroBoxCondition P.d' u}
  add_mem' := fun hu hvImpl => ⟨fun s => by rw [inner_add_right, hu.1 s, hvImpl.1 s, add_zero],
    fun s => by rw [inner_add_right, hu.2 s, hvImpl.2 s, add_zero]⟩
  zero_mem' := ⟨fun _ => inner_zero_right _, fun _ => inner_zero_right _⟩
  smul_mem' := fun c _ hu => ⟨fun s => by rw [inner_smul_right, hu.1 s, mul_zero],
    fun s => by rw [inner_smul_right, hu.2 s, mul_zero]⟩

def subfieldInProof_3 (X : Module.End ℂ S) (u a : Completion S) : Prop := ∃ s : ℕ → S,
  Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧ Tendsto (fun j => ((X (s j) : S) : Completion S)) atTop (𝓝 a)

def TendstoCompletionCondition (u : Completion S) : Prop := ∃ s : ℕ → S, Tendsto (fun j => (s j : Completion S)) atTop (𝓝 u) ∧
  ∀ X ∈ [P.endInProof_2, P.grpOver, P.endInProof_11, P.endInProof_8], Tendsto (fun j => X (s j)) atTop (𝓝 0)

def OrthonormalCondition {r : ℕ} (b : Fin r → Completion S) : Prop := Orthonormal ℂ b ∧ Submodule.span ℂ (Set.range b) = P.submoduleCompletion_3

def CompletionCondition (X : Module.End ℂ S) (y : S →L[ℂ] S) : Prop := ∃ w : S →L[ℂ] S, padicIntIffValuation y = X * padicIntIffValuation w + padicIntIffValuation w * X

structure NEqCompletionData (P₀ : NormedAddCommGroupInnerProductData S₀) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) : Prop where
  n_eq : P.n = P₀.n
  left : ∀ u, e' (e u) = u
  right : ∀ u, e (e' u) = u
  d : ∀ u, e (P.d u) = P₀.d (e u)
  h : ∀ u, e (P.h u) = P₀.h (e u)
  Q : ∀ u v, P₀.Q (e u) (e v) = P.Q u v

end NormedAddCommGroupInnerProductData

open NormedAddCommGroupInnerProductData

def co {r : ℕ} (b : Fin r → Completion S) (u : Completion S) : Fin r → ℂ := fun i => ⟪b i, u⟫_ℂ
def matrixInProof_315 {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) :
    (S →L[ℂ] S₀) →ₗ[ℂ] Matrix (Fin r₀) (Fin r) ℂ where
  toFun X := Matrix.of fun i j => ⟪b₀ i, X.completion (b j)⟫_ℂ
  map_add' X Y := by
    ext i j
    have : (X + Y).completion (b j) = X.completion (b j) + Y.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
      | ih a => simp [Completion.coe_add]
    simp [this, inner_add_right]
  map_smul' c X := by
    ext i j
    have : (c • X).completion (b j) = c • X.completion (b j) := by
      induction b j using Completion.induction_on with
      | hp => exact isClosed_eq (c • X).completion.continuous (c • X.completion).continuous
      | ih a => simp [Completion.coe_smul]
    simp [this, inner_smul_right]
abbrev matrixInProof_100 {r : ℕ} (b : Fin r → Completion S) := matrixInProof_315 b b

def depInProof_6 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y : S →L[ℂ] S) : S₀ →L[ℂ] S₀ := e ∘L y ∘L e'

def rep {r₀ r : ℕ} (b₀ : Fin r₀ → Completion S₀) (b : Fin r → Completion S) (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S)
    (j : Fin r₀) : Completion S₀ := e.completion (∑ i, matrixInProof_315 b b₀ e' i j • b i)

def NormedAddCommGroupInnerProduct_28 (p : ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (_P : NormedAddCommGroupInnerProductData S), Prop) : Prop :=
  ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (P : NormedAddCommGroupInnerProductData S), p S P

def GrpOverSubmoduleCondition : Prop := NormedAddCommGroupInnerProduct_28 fun _ _ _ P => P.CommuteSubmoduleCompletionData → EndAdjPsqKahlerData P.grpOver P.endInProof_8 P.endInProof_2 P.endInProof_11 ∧ P.d = P.endInProof_2 + P.grpOver ∧
  P.d' = P.endInProof_11 + P.endInProof_8 ∧ InrInlCondition_2 (padicIntIffValuation P.σ) (padicIntIffValuation P.σ) ∧ P.σ * P.σ = 1 ∧ P.σ ∈ P.vanishingIdealIff ∧ P.h ∈ P.vanishingIdealIff ∧
  submoduleInProof_3 (padicIntIffValuation P.N) P.endInProof_2 1 ∧ submoduleInProof_3 (padicIntIffValuation P.N) P.grpOver (-1) ∧ submoduleInProof_3 (padicIntIffValuation P.h) P.endInProof_2 1 ∧ submoduleInProof_3 (padicIntIffValuation P.h) P.grpOver 1 ∧
  Commute (padicIntIffValuation P.L) P.endInProof_2 ∧ Commute (padicIntIffValuation P.L) P.grpOver ∧
  padicIntIffValuation P.Λ * P.grpOver - P.grpOver * padicIntIffValuation P.Λ = -I • P.endInProof_11 ∧ padicIntIffValuation P.Λ * P.endInProof_2 - P.endInProof_2 * padicIntIffValuation P.Λ = I • P.endInProof_8 ∧
  (∀ y ∈ P.vanishingIdealIff, ∃ y' ∈ P.vanishingIdealIff, InrInlCondition_2 (padicIntIffValuation y) (padicIntIffValuation y')) ∧
  ∀ u, ‖(P.d + P.d') u‖ ^ 2 = ‖P.d u‖ ^ 2 + ‖P.d' u‖ ^ 2 ∧ ‖(P.grpOver + P.endInProof_8) u‖ ^ 2 = ‖P.grpOver u‖ ^ 2 + ‖P.endInProof_8 u‖ ^ 2 ∧
    ‖(P.endInProof_2 + P.endInProof_11) u‖ ^ 2 = ‖P.endInProof_2 u‖ ^ 2 + ‖P.endInProof_11 u‖ ^ 2 ∧
    ‖(P.d + P.d') u‖ ^ 2 = 2 * ‖(P.grpOver + P.endInProof_8) u‖ ^ 2 ∧ ‖(P.endInProof_2 + P.endInProof_11) u‖ = ‖(P.grpOver + P.endInProof_8) u‖

def NormedAddCommGroupInnerProduct_14 : Prop := ∀ (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] (X : Module.End ℂ S)
  (J J' : ℕ → S →L[ℂ] S), InrInlCondition_2 X X → (∀ k, InrInlCondition_2 (padicIntIffValuation (J k)) (padicIntIffValuation (J' k))) → (∃ C, ∀ k, ‖J k‖ ≤ C) →
  (∀ s s', Tendsto (fun k => ⟪s', J k s⟫_ℂ) atTop (𝓝 ⟪s', s⟫_ℂ)) → (∀ k, ∃ C, ∀ u, ‖X (J k u)‖ ≤ C * ‖u‖) →
  (∃ C, ∀ k u, ‖X (J k u) - J k (X u)‖ ≤ C * ‖u‖) → ∀ u, NegZeroBoxCondition X u → subfieldInProof_3 X u 0

def SubmoduleCompletionGrpOverCondition : Prop := NormedAddCommGroupInnerProduct_28 fun _ _ _ P => P.CompletionCondition_2 →
  (∀ u, (u ∈ P.submoduleCompletion_3 ↔ P.TendstoCompletionCondition u) ∧ (u ∈ P.submoduleCompletion_3 ↔ NegZeroBoxCondition (P.grpOver + P.endInProof_8) u) ∧ (u ∈ P.submoduleCompletion_3 ↔ NegZeroBoxCondition (P.endInProof_2 + P.endInProof_11) u) ∧
    (u ∈ P.submoduleCompletion_3 ↔ NegZeroBoxCondition (P.d + P.d') u)) ∧ ∀ y ∈ P.vanishingIdealIff, ∀ u ∈ P.submoduleCompletion_3, y.completion u ∈ P.submoduleCompletion_3

def FiniteDimensionalSubmoduleCondition_2 : Prop := NormedAddCommGroupInnerProduct_28 fun S _ _ P => P.CompletionCondition_2 → FiniteDimensional ℂ P.submoduleCompletion_3 ∧
  (∃ b : Fin (Module.finrank ℂ P.submoduleCompletion_3) → Completion S, P.OrthonormalCondition b) ∧
  ∃ C, ∀ s : S, ∃ k ∈ P.submoduleCompletion_3, ‖(s : Completion S) - k‖ ≤ C * ‖(P.d + P.d') s‖

def SubmoduleCompletionGrpOverCondition_2 : Prop := NormedAddCommGroupInnerProduct_28 fun _ _ _ P => P.CompletionCondition_2 → ∀ a ∈ P.submoduleCompletion_3ᗮ,
  ∀ X ∈ [(P.d, P.d'), (P.endInProof_2, P.endInProof_11), (P.grpOver, P.endInProof_8)], NegZeroBoxCondition X.2 a → ∃ u ∈ P.submoduleCompletion_3ᗮ, subfieldInProof_3 X.1 u a

def CompletionFinrankCondition : Prop := NormedAddCommGroupInnerProduct_28 fun S _ _ P => P.CompletionCondition_2 → ∀ (r : ℕ) (b : Fin r → Completion S), P.OrthonormalCondition b →
  r = Module.finrank ℂ P.submoduleCompletion_3 ∧ matrixInProof_100 b 1 = 1 ∧
  (∀ y ∈ P.vanishingIdealIff, (∀ x, matrixInProof_100 b (y * x) = matrixInProof_100 b y * matrixInProof_100 b x ∧ matrixInProof_100 b (x * y) = matrixInProof_100 b x * matrixInProof_100 b y) ∧
    ∀ u, co b (y.completion u) = matrixInProof_100 b y *ᵥ co b u) ∧
  (∀ x x', InrInlCondition_2 (padicIntIffValuation x) (padicIntIffValuation x') → matrixInProof_100 b x' = (matrixInProof_100 b x)ᴴ) ∧ AevalLagrangeCondition P.n (matrixInProof_100 b P.T) ∧ matrixInProof_100 b P.σ = mvPolynomialPolynomial_3 P.n (matrixInProof_100 b P.T) ∧
  SubmoduleNilIsNilpotentPeriodData (matrixInProof_100 b P.L) (matrixInProof_100 b P.Λ) (matrixInProof_100 b P.h) ∧
  (∀ u, detIdentity (co b u) ≤ ‖u‖ ^ 2 ∧ (u ∈ P.submoduleCompletion_3 → detIdentity (co b u) = ‖u‖ ^ 2) ∧ (co b u = 0 ↔ u ∈ P.submoduleCompletion_3ᗮ)) ∧
  (∀ x β, detIdentity (matrixInProof_100 b x *ᵥ β) ≤ ‖x‖ ^ 2 * detIdentity β) ∧
  (∀ X ∈ [P.d, P.endInProof_2, P.grpOver], (∀ s : S, co b (X s : S) = 0) ∧ (∀ y, CompletionCondition X y → matrixInProof_100 b y = 0) ∧
    ∀ (x : S →L[ℂ] S) (s : S), Commute (padicIntIffValuation x) X → X s = 0 → co b (x s : S) = matrixInProof_100 b x *ᵥ co b s) ∧
  ∀ s : S, P.d s = 0 → P.T s = (P.n : ℂ) • s → (s : Completion S) ∈ P.submoduleCompletion_3

def CompletionConditionCondition (p : ∀ (S S₀ : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀]
    [InnerProductSpace ℂ S₀] (_P : NormedAddCommGroupInnerProductData S) (completionInProof_6 : NormedAddCommGroupInnerProductData S₀) (_e : S →L[ℂ] S₀) (complexInProof_28 : S₀ →L[ℂ] S) (r r₀ : ℕ)
    (_b : Fin r → Completion S) (completionInProof_7 : Fin r₀ → Completion S₀), Prop) : Prop :=
  NormedAddCommGroupInnerProduct_28 fun S _ _ P => NormedAddCommGroupInnerProduct_28 fun S₀ _ _ P₀ => ∀ e e' r r₀ b b₀, P.CompletionCondition_2 → P₀.CompletionCondition_2 → P.NEqCompletionData P₀ e e' →
    P.OrthonormalCondition b → P₀.OrthonormalCondition b₀ → p S S₀ P P₀ e e' r r₀ b b₀

def MatrixCondition_5 : Prop := CompletionConditionCondition fun S _ _ _ _ _ P P₀ e e' r r₀ b b₀ => r = r₀ ∧ matrixInProof_315 b₀ b e * matrixInProof_315 b b₀ e' = 1 ∧
  matrixInProof_315 b b₀ e' * matrixInProof_315 b₀ b e = 1 ∧ (matrixInProof_315 b b₀ e')ᴴ * matrixInProof_100 b P.σ * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.σ ∧
  (∀ s : S, P.d s = 0 → co b₀ (e s : _) = matrixInProof_315 b₀ b e *ᵥ co b s) ∧
  (∀ y i j, (matrixInProof_100 b₀ P₀.σ * (matrixInProof_315 b₀ b e * matrixInProof_100 b y * matrixInProof_315 b b₀ e')) i j =
    ⟪rep b₀ b e e' i, (P₀.σ * depInProof_6 e e' y).completion (rep b₀ b e e' j)⟫_ℂ) ∧
  (∀ j, (∃ u, subfieldInProof_3 P₀.d u (rep b₀ b e e' j - b₀ j)) ∧
    ∀ y ∈ P.vanishingIdealIff, subfieldInProof_3 P₀.d ((depInProof_6 e e' y).completion (rep b₀ b e e' j)) 0) ∧
  (CompletionCondition P₀.d (depInProof_6 e e' P.L - P₀.L) → matrixInProof_315 b₀ b e * matrixInProof_100 b P.L * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.L ∧
    matrixInProof_315 b₀ b e * matrixInProof_100 b P.Λ * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.Λ)

def DepMatrixCondition : Prop := CompletionConditionCondition fun S _ _ _ _ _ P P₀ e e' _ _ b b₀ => depInProof_6 e e' P.N = P₀.N →
  matrixInProof_315 b₀ b e * matrixInProof_100 b P.N * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ P₀.N ∧
  (∀ x, Commute (padicIntIffValuation x) P.grpOver → matrixInProof_315 b₀ b e * matrixInProof_100 b x * matrixInProof_315 b b₀ e' = matrixInProof_100 b₀ (depInProof_6 e e' x)) ∧
  (∀ s : S, P.grpOver s = 0 → co b₀ (e s : _) = matrixInProof_315 b₀ b e *ᵥ co b s) ∧
  (CompletionCondition P₀.d (depInProof_6 e e' P.L - P₀.L) → matrixInProof_315 b b₀ e' = (matrixInProof_315 b₀ b e)ᴴ)

structure NormedAddCommGroupNormedSpaceInner {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B] (O : Set B) {S : B → Type}
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, NormedAddCommGroupInnerProductData (S t))
    (x x' : ∀ t, B → S t →L[ℂ] S t) (P₀ : NormedAddCommGroupInnerProductData S₀) (e : ∀ t, S t →L[ℂ] S₀) (e' : ∀ t, S₀ →L[ℂ] S t) : Prop where
  isOpen : IsOpen O
  completionCondition : P₀.CompletionCondition_2
  pack : ∀ t ∈ O, (P t).CompletionCondition_2
  iso : ∀ t ∈ O, (P t).NEqCompletionData P₀ (e t) (e' t)
  cls : ∀ t ∈ O, CompletionCondition P₀.d (depInProof_6 (e t) (e' t) (P t).L - P₀.L)
  cont : ContinuousOn (fun t => depInProof_6 (e t) (e' t) (P t).σ) O
  wt : ∀ t ∈ O, ∀ v, submoduleInProof_3 (P t).N (x t v) (-2)
  adj : ∀ t ∈ O, ∀ v u w, (P t).Q (x t v u) w = (P t).Q u (x' t v w)
  deriv : ∀ s ∈ O, ExpLogCondition_2 (fun t => depInProof_6 (e t) (e' t) (P t).N - depInProof_6 (e s) (e' s) (P s).N -
    (2 : ℂ) • depInProof_6 (e s) (e' s) (x s (t - s) + x' s (t - s))) s

def NormedAddCommGroupInnerProduct_27 (p : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [FiniteDimensional ℂ B] (setInProof_9 : Set B) (S : B → Type)
    [∀ t, NormedAddCommGroup (S t)] [∀ t, InnerProductSpace ℂ (S t)] (_P : ∀ t, NormedAddCommGroupInnerProductData (S t))
    (_x : ∀ t, B → S t →L[ℂ] S t) (S₀ : Type) [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] (completionInProof_6 : NormedAddCommGroupInnerProductData S₀)
    (_e : ∀ t, S t →L[ℂ] S₀) (complexInProof_28 : ∀ t, S₀ →L[ℂ] S t) (r : ℕ) (_b : ∀ t, Fin r → Completion (S t))
    (completionInProof_7 : Fin r → Completion S₀), Prop) : Prop :=
  NormedAddCommGroupNormedSpace_21 fun B _ _ _ => NormedAddCommGroupInnerProduct_28 fun S₀ _ _ P₀ => ∀ (O : Set B) (S : B → Type) [∀ t, NormedAddCommGroup (S t)]
    [∀ t, InnerProductSpace ℂ (S t)] (P : ∀ t, NormedAddCommGroupInnerProductData (S t)) (x x' : ∀ t, B → S t →L[ℂ] S t) e e' r b b₀,
    NormedAddCommGroupNormedSpaceInner O P x x' P₀ e e' → (∀ t ∈ O, (P t).OrthonormalCondition (b t)) → P₀.OrthonormalCondition b₀ → p B O S P x S₀ P₀ e e' r b b₀

def ContinuousOnRepCondition : Prop := NormedAddCommGroupInnerProduct_27 fun _ _ _ _ O _ _ _ _ _ _ _ _ _ e e' _ b b₀ =>
  ∀ j, ContinuousOn (fun t => rep b₀ (b t) (e t) (e' t) j) O

def MatrixMatrixCondition_8 : Prop := NormedAddCommGroupInnerProduct_27 fun B _ _ _ O _ _ _ P x _ _ _ P₀ e e' r b b₀ =>
  ∀ θ : B → B →ₗ[ℂ] Matrix (Fin r) (Fin r) ℂ, (∀ t ∈ O, ∀ v, θ t v = matrixInProof_100 (b t) (x t v)) →
    (∀ s ∈ O, ∃ C, ∀ v, ‖x s v‖ ≤ C * ‖v‖) →
    BijectiveCondition ProjectiveVarietiesCondition_45 P₀.n O (fun t => matrixInProof_100 (b t) (P t).T) θ (fun t => matrixInProof_315 b₀ (b t) (e t)) fun t => matrixInProof_315 (b t) b₀ (e' t)

end ProjectiveVarieties.Hodge
