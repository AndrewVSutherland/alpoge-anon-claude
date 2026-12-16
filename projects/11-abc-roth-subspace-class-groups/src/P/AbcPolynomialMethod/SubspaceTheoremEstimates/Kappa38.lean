import P.AbcPolynomialMethod.SubspaceTheoremHeights.ProjectiveVarietiesGeneralTypeCase
import P.EffectiveHeightBounds.KappaConstants.NumberFieldFinrankCondition
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

def NumberFieldFinitePlaceCondition_6 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
    (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ),
      ∃ (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam

def MatrixEquivCondition_2 : Prop :=
  ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (x : Fin n → Fin n → ℂ), ∃ π : Equiv.Perm (Fin n),
    ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
      ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • x i) (π j)‖ ≤
        2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • x l) (π i)‖ else 0

def NumberFieldFinrankCondition_31 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCondition L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam →
      |(d : ℝ) * Real.log (∏ j, lam j) + infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b| ≤ C n R d * logDiscr_5 K h₁

def NumberFieldFinrankCondition_189 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ ξ : InfinitePlace K → ℂ, (∀ w, w.IsReal → (ξ w).im = 0) →
      ∃ a : K, IsIntegral ℤ a ∧
        ∀ w, ‖ξ w - w.embedding a‖ ≤ Real.exp (C d * (1 + Real.log |(discr K : ℝ)|))

def NumberFieldFinrankCondition_38 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCondition L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam →
      ∃ (g : Fin n → Fin n → K) (π : InfinitePlace K → Equiv.Perm (Fin n)),
        (∀ j, g j ∈ weierstrassPIdentity (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a) ∧
        (∀ j, ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧ (∀ i, j ≤ i → t i = 0) ∧
          g j = x j + ∑ i, t i • x i) ∧
        ∀ w i j, Real.exp (-b w (π w i)) * w (((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w *ᵥ g j) (π w i)) ≤
          Real.exp (C n R d * logDiscr_5 K h₁) * min (lam i) (lam j)

def MatrixMatrixCondition_4 : Prop :=
  ∀ (A : Type) [CommRing A] (n s : ℕ) (M N : Matrix (Fin n) (Fin n) A),
    matrixInProof_120 s (M * N) = matrixInProof_120 s M * matrixInProof_120 s N ∧ matrixInProof_120 s (1 : Matrix (Fin n) (Fin n)
        A) = 1 ∧
    ∀ u : Fin s → Fin n → A, dimInProof_4 (fun b => M *ᵥ u b) = matrixInProof_120 s M *ᵥ dimInProof_4 u

def AbsoluteValueMatrixCondition_4 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ) (s : ℕ) (P : Matrix (Fin s) (Fin s) A)
    (α a b : Fin s → ℝ) (E : ℝ), 0 ≤ E → (∀ i, 0 ≤ α i) → (∀ i, 0 ≤ a i) → (∀ j, 0 ≤ b j) →
    (∀ i j, v (P i j) ≤ E * α i * min (a i) (b j)) →
    v P.det ≤ (Nat.factorial s : ℝ) * E ^ s * (∏ i, α i) * min (∏ i, a i) (∏ j, b j)

def AbsoluteValueMaxCondition_2 : Prop :=
  ∀ (A : Type) [Field A] (v : AbsoluteValue A ℝ), (∀ p q : A, v (p + q) ≤ max (v p) (v q)) →
    ∀ (s : ℕ) (P : Matrix (Fin s) (Fin s) A) (β : Fin s → ℝ), (∀ i j, v (P i j) ≤ β i) →
      v P.det ≤ ∏ i, β i

def NumberFieldLinearIndependent : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n k : ℕ) (hk : k < n)
    (u : Fin n → Fin n → K), LinearIndependent K u →
    ∃ (ξ : Fin (n.choose (n - k)) → K) (y : Fin (n.choose (n - k) - 1) → Fin (n.choose (n - k)) →
        K),
      ξ ≠ 0 ∧ affineHeight ξ = affineHeight (dimInProof_4 (castLEInProof u k hk.le)) ∧ LinearIndependent K y ∧
      (∀ c, ξ ⬝ᵥ y c = 0) ∧
      ∀ c, ∃ J : Finset (Fin n), ∃ hJImpl : J.card = n - k, (∃ i ∈ J, i.val < k) ∧
        y c = dimInProof_4 (fun a : Fin (n - k) => u (J.orderEmbOfFin hJImpl a))

def NumberFieldFinrankCondition_172 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d s u : ℕ), 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCondition L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam →
    ∀ (h S₀ : ℝ), 0 ≤ S₀ → (∀ w i, b w i ≤ h + S₀) →
      -infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b ≤ (d : ℝ) * ((R : ℝ) * h + S₀) →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      h / ((s : ℝ) + 1) ≤ Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      (G n R d s u : ℝ) * (logDiscr_5 K h₁ + Real.log (idealAbsNorm T) + S₀) ≤ h →
      affineHeight (dimInProof_4 (castLEInProof x k hk.le)) ≤ ((n : ℝ) + R + 1) * h / ((u : ℝ) + 1)

def kappa37 (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ) (n R d s u : ℕ) : ℕ :=
  (C₃ n R d + finitePlace_24 n R d + 1) * (n + R + 2) ^ 2 * (d + 1) * (n.factorial + 1) * (s + 1) *
    (1 + ∑ k ∈ Finset.range n, IsUnitSubmonoidCondition (n.choose k) (R ^ n) d (2 * (n + R + 1) * (s + 1) - 1) u)

def ExplicitBoundsCondition_7 : Prop :=
  ∀ (IsUnitSubmonoidCondition : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ finitePlace_24 : ℕ → ℕ → ℕ → ℕ), NumberFieldFinrankCondition_19 IsUnitSubmonoidCondition → NumberFieldFinrankCondition_31 C₃ →
    NumberFieldFinrankCondition_38 finitePlace_24 → MatrixMatrixCondition_4 → AbsoluteValueMatrixCondition_4 → AbsoluteValueMaxCondition_2 →
        NumberFieldLinearIndependent → NumberFieldFinrankCondition_172 (kappa37 IsUnitSubmonoidCondition C₃ finitePlace_24)

def NumberFieldFinrankCondition_32 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (h₁ : ℝ), IsIntegralHouseCondition L h₁ → 0 ≤ h₁ →
    ∀ (T : Finset (FinitePlace K)) (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R)
      (submoduleZMod_2 : FinitePlace K → Fin n → Fin R), Frames L T infinitePlaceInProof_42 submoduleZMod_2 →
    ∀ (a : FinitePlace K → Fin n → ℕ) (b : InfinitePlace K → Fin n → ℝ)
      (x : Fin n → Fin n → K) (lam : Fin n → ℝ), LinearIndependentLamCondition (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) a b x lam →
    ∀ (k : ℕ) (hk : k < n), 1 ≤ k →
      (R : ℝ) ^ n * affineHeight (dimInProof_4 (castLEInProof x k hk.le)) + C n R d * logDiscr_5 K h₁ <
        Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) →
      submoduleInProof_107 L (dimInProof_4 (castLEInProof x k hk.le)) = Submodule.span K {dimInProof_4 (castLEInProof x k hk.le)}

def NumberFieldSubmoduleCondition_10 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K) (h₁ : ℝ),
    IsIntegralHouseCondition L h₁ → 0 ≤ h₁ → ∀ T : Submodule K (Fin n → K), ProjectiveVarietiesGeneralTypeCase L T →
      affineHeightDim T ≤ (4 : ℝ) ^ n * n * (h₁ + n)

def NumberFieldSubmoduleCondition_4 : Prop :=
  ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (T : Submodule K (Fin n → K)), T ≠ ⊤ →
    ∃ y : Fin n → K, y ≠ 0 ∧ (∀ z ∈ T, y ⬝ᵥ z = 0) ∧ affineHeight y ≤ affineHeightDim T

def NumberFieldFinrankCondition_47 (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n R d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ L : Fin R → Fin n → K, ∃ m : Fin R → ℕ, (∀ r, 0 < m r) ∧
      IsIntegralHouseCondition (fun r j => (m r : K) * L r j) (C n R d * (1 + listHeight L)) ∧
      ∀ r, Real.log (m r) ≤ C n R d * (1 + listHeight L)

def NumberFieldFinrankCondition_41 (C : ℕ → ℕ) : Prop :=
  ∀ (n d : ℕ) (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ x : Fin n → K, x ≠ 0 → ∃ μ : K, μ ≠ 0 ∧ (∀ i, IsIntegral ℤ (μ * x i)) ∧
      (∀ w : InfinitePlace K, infiniteNorm w (μ • x) ≤ Real.exp (affineHeight x + C d * (1 + Real.log |(discr K :
          ℝ)|))) ∧
      Real.exp (-(C d * (1 + Real.log |(discr K : ℝ)|))) ≤ ∏ᶠ v : FinitePlace K, finiteNorm v (μ • x)

def kappa38 (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  8 * n ^ 2 * (t + 1) *
      ((C₃ n R d + C₇ n R d + naturalInProof_49 d + 1) * (Cₛ n R d + 1) * (n + R + 1) * (d + 1) * (R ^ n + 1)) *
      (G n R d (n ^ 2 * (t + 1) - 1) (2 * R ^ n * n ^ 2 * (n + R + 1) * (t + 1) - 1) + 1) +
    4 ^ n * n * (2 * Cₛ n R d + n + 1)

def ExplicitBoundsCondition_9 : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (naturalInProof_49 : ℕ → ℕ), NumberFieldFinitePlaceCondition_6 →
    NumberFieldFinrankCondition_31 C₃ → NumberFieldFinrankCondition_32 C₇ → NumberFieldSubmoduleCondition_10 → NumberFieldSubmoduleCondition_4 →
        NumberFieldFinrankCondition_47 Cₛ → NumberFieldFinrankCondition_41 naturalInProof_49 →
    NumberFieldFinrankCondition_172 G → ArithmeticRothCondition_6 (kappa38 G C₃ C₇ Cₛ naturalInProof_49)

def NumberFieldFinrankCondition_167 (C : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d → ∀ σ : F →+* ℂ,
    ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : IsGalois ℚ M) (ι : F →+* M)
      (τ : M →+* ℂ), τ.comp ι = σ ∧ Module.finrank ℚ M ≤ d.factorial ∧
      Real.log |(discr M : ℝ)| ≤ C d * (1 + Real.log |(discr F : ℝ)|)

def NumberFieldAffineHeightCondition_5 : Prop :=
  ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (ι : F →+* M) (n : ℕ)
    (x : Fin n → F), affineHeight (fun i => ι (x i)) = affineHeight x

def NumberFieldAffineHeightCondition_7 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (g : M ≃+* M) (n : ℕ) (x : Fin n → M),
    affineHeight (fun i => g (x i)) = affineHeight x

def NumberFieldLogCondition_14 : Prop :=
  ∀ (M : Type) [Field M] [NumberField M] (n : ℕ) (x : Fin n → ℤ) (y : Fin n → M), y ≠ 0 →
    y ⬝ᵥ (fun i => (x i : M)) = 0 →
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ z ⬝ᵥ x = 0 ∧
      Real.log (arithmeticRoth_4 z) ≤ (Module.finrank ℚ M : ℝ) * affineHeight y + Real.log (Module.finrank ℚ M)

def adjoinMembership (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t : ℕ) : ℕ :=
  d.factorial * (C d + 1) * (∑ e ∈ Finset.range (d.factorial + 1), A n (R * e) e
      t) + d.factorial + 1

def AdjoinMembershipCondition_2 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ →
      ℕ), ArithmeticRothCondition_6 A → NumberFieldFinrankCondition_167 C → NumberFieldAffineHeightCondition_5 →
    NumberFieldAffineHeightCondition_7 → NumberFieldLogCondition_14 → ArithmeticRothCondition_4 (adjoinMembership A C)

end ExplicitBounds.SubspaceTheorem
