import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces IntermediateField ProjectiveVarieties.B

namespace ProjectiveVarieties.D

section Defs
variable {E K ι μ : Type} [Field E] [CharZero E] [Field K] [CharZero K] {s p : ℕ}

def InjInjectivePadicValNatData (x : ι → E) (y : ι → K) : Prop := ∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0

def ValuationCondition (ψ : Fin s → MvPolynomial ι ℚ) (O : ValuationSubring K) (y : ι → K) : Prop :=
  (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1

def ProjectiveVarietiesCondition_53 (B : Subalgebra ℚ E) (ev : E → K) : Prop := ∃ φ : B →+* K, ∀ u : B, ev u = φ u

def ProjectiveVarietiesCondition_5 (B : Subalgebra ℚ E) (ev : E → K) (T : Finset E) : Prop := ∀ g ∈ T, g ∈ B ∨ g⁻¹ ∈ B ∧ ev g⁻¹ = 0

def SubmoduleCondition (τ : Fin p → E) (z : E) : Prop := IsAlgebraic (adjoin ℚ (Set.range τ)) z

def NumberFieldSubalgebraCondition_13 (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ r : ℕ, ∃ (T₀ T₁ : Finset E) (c : ℝ),
  (∀ z ∈ T₀, SubmoduleCondition τ z) ∧ ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (B₀ : Subalgebra ℚ E) (hMap_304 : E → F),
    finrank ℚ F ≤ r → 0 < M → (T₀ : Set E) ⊆ B₀ → ProjectiveVarietiesCondition_53 B₀ hMap_304 → (∀ w : FinitePlace F, w (M : F) = 1 →
      ∃ (B : Subalgebra ℚ E) (ev : E → F), ProjectiveVarietiesCondition_53 B ev ∧ ProjectiveVarietiesCondition_5 B ev T₁ ∧ (∀ z ∈ T₀, z ∈ B ∧ ev z = hMap_304 z) ∧
        (∀ i, x i ∈ B ∧ w (ev (x i)) ≤ 1) ∧ ∃ l, w (aeval (ev ∘ x) (ψ l)) = 1) →
    ∀ a, Height.logHeight₁ (hMap_304 (τ a)) ≤ c * (1 + Real.log M + Real.log |(discr F : ℝ)|)

def CharZeroIntermediateFieldCondition_55 (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) : Prop := ∀ (K : Type) [Field K] [CharZero K]
  (T : Finset K), (⊤ : IntermediateField ℚ K).FG → ∃ (q : ℕ) (u : MvPolynomial ι ℚ) (w : Fin p ⊕ Fin q → MvPolynomial ι ℚ),
    aeval x u ≠ 0 ∧ (∀ a, aeval x (w (.inl a)) = aeval x u * τ a) ∧ (∀ i, SubmoduleCondition τ (aeval x (w i) / aeval x u)) ∧
      {v : Fin p ⊕ Fin q → K | ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y, InjInjectivePadicValNatData x y ∧ aeval y u ≠ 0 ∧ ValuationCondition ψ O y ∧
        ∀ i, aeval y (w i) = aeval y u * v i}.Finite

def matrixEqExp (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (γ : μ → K) (y : ι → K) (i : ι) : K := aeval (Sum.elim γ y) (a i)

structure MvPolynomialCharZeroCastDefsData (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) : Prop where
  one : ∃ e : μ → ℚ, ∀ (K : Type) [Field K] [CharZero K] (y : ι → K), matrixEqExp a (Rat.cast ∘ e) y = y
  dense : ∀ P : MvPolynomial μ ℚ, (∀ γ ∈ Γ, eval γ P = 0) → P = 0
  good : ∀ (K : Type) [Field K] [CharZero K] (O : ValuationSubring K) (y : ι → K), (2 : K)⁻¹ ∈ O → ValuationCondition ψ O y →
    ∀ γ ∈ Γ, ValuationCondition ψ O (matrixEqExp a (Rat.cast ∘ γ) y)

def CastValuationSubringCondition (a : ι → MvPolynomial (μ ⊕ ι) ℚ) (ψ : Fin s → MvPolynomial ι ℚ) (Γ : Set (μ → ℚ)) (T : Finset K)
    (S : Set (ι → K)) : Prop := (∀ y ∈ S, (∀ γ ∈ Γ, matrixEqExp a (Rat.cast ∘ γ) y ∈ S) ∧ ∀ y' ∈ S, ∃ γ, y' = matrixEqExp a γ y) ∧
  ∀ O : ValuationSubring K, (∀ t ∈ T, t ∈ O) → ∃ y ∈ S, ValuationCondition ψ O y

end Defs

def CharZeroAlgebraicIndependent_6 : Prop := ∀ (E E₀ : Type) [Field E] [CharZero E] [Field E₀] [CharZero E₀] (j : E₀ →+* E) (p m : ℕ)
  (τ : Fin p → E₀) (π : (Fin m → Fin p) → E₀), AlgebraicIndependent ℚ τ →
  (∀ O : ValuationSubring E, Over ℚ O → DerivationAckMembershipCondition ℚ O Set.univ (j ∘ τ) (j ∘ π)) →
    (∀ I, SubmoduleCondition τ (π I)) ∧ ∀ O : ValuationSubring E₀, Over ℚ O → DerivationAckMembershipCondition ℚ O Set.univ τ π

def DerivationAdjoinCondition_2 : Prop := CharZeroMvPolynomialCondition_31 fun E _ _ _ _ _ p m x ψ τ π => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (q M₀ : ℕ) (z : Fin q → E) (T₀ T₁ : Finset E), 0 < M₀ ∧
    (∀ l, z l ≠ 0 ∧ z l ∈ adjoin ℚ (Set.range τ) ∧ ∀ c, SubmoduleCondition τ (δ c (z l))) ∧ (∀ g ∈ T₀, SubmoduleCondition τ g) ∧ (∀ I, SubmoduleCondition τ (π I)) ∧
    ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F] (ev : E → F) (v : AbsoluteValue F ℝ) (t : Fin m → Fin p → F)
      (a) (Λ : ℝ), (T₀ : Set E) ⊆ B → ProjectiveVarietiesCondition_53 B ev → 1 ≤ Λ → (∀ i l, v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ Λ) →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → v (ev (ackMembership τ a) * singleIdentity_2 (ev ∘ π) t) ≤ M₀ * Λ ^ m) ∧ (IsNonarchimedean v →
        v (M₀ * (ev (ackMembership τ a) * singleIdentity_2 (ev ∘ π) t)) ≤ Λ ^ m ∧ (ProjectiveVarietiesCondition_5 B ev T₁ → v M₀ = 1 → (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) →
        (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → (∀ b, v b < 1 → v b * Λ ≤ 1) →
        (∀ i l, v (ev (z l)) = 1 → v ((∑ c, t i c * ev (δ c (z l))) / ev (z l)) ≤ 1) →
          v (ev (ackMembership τ a) * singleIdentity_2 (ev ∘ π) t) ≤ 1))

def ProjectiveVarietiesCondition_16 : Prop := CharZeroMvPolynomialCondition_31 fun _ _ _ _ _ _ _ _ x ψ τ _ => NumberFieldSubalgebraCondition_13 x ψ τ

def CharZeroIsAlgClosedCondition_88 (Q : ∀ (E ι : Type) [Field E] [CharZero E] (s p _m : ℕ) (_ : ι → E) (_ : Fin s → MvPolynomial ι ℚ)
    (_ : Fin p → E) (_ : E), Prop) : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p m : ℕ) (x : ι → E)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → E) (f : E), adjoin ℚ (Set.range x) = ⊤ → AlgebraicIndependent ℚ τ → f ≠ 0 →
  (∀ O : ValuationSubring E, Over ℚ O → ∃ ρ, Frame ℚ O {z | ValuationCondition ψ O x → O.valuation z = 1} τ ρ ∧
    ∀ i, f * ackMembership τ i * ρ ^ m ∈ O) → Q E ι s p m x ψ τ f

def DerivationMatrixCondition_3 : Prop := CharZeroIsAlgClosedCondition_88 fun E _ _ _ _ p m x ψ τ f => ∀ δ : Fin p → Derivation ℚ E E,
  (∀ a b, δ a (τ b) = if a = b then 1 else 0) → ∃ (c M₀ : ℕ) (u : Fin c → Fin p → E) (J : Fin c → E) (T₀ T₁ : Finset E),
    0 < M₀ ∧ SubmoduleCondition τ f ∧ (∀ j, J j = (Matrix.of fun a i => δ a (u j i) / u j i).det ∧ J j ≠ 0 ∧
      ∀ i, u j i ∈ adjoin ℚ (Set.range τ)) ∧ (∀ g ∈ T₀, SubmoduleCondition τ g) ∧ ∀ (B : Subalgebra ℚ E) (F : Type) [Field F] [CharZero F]
      (ev : E → F) (v : AbsoluteValue F ℝ), (T₀ : Set E) ⊆ B → ProjectiveVarietiesCondition_53 B ev →
      ((∀ c : ℚ, v c = |(c : ℝ)|) → ∃ j, ∀ a, v (ev f * ev (ackMembership τ a)) ≤ M₀ * v (ev (J j)) ^ m) ∧ (IsNonarchimedean v →
        (∃ j, ∀ a, v (M₀ * (ev f * ev (ackMembership τ a))) ≤ v (ev (J j)) ^ m) ∧ (ProjectiveVarietiesCondition_5 B ev T₁ → v M₀ = 1 →
        (∀ i, x i ∈ B ∧ v (ev (x i)) ≤ 1) → (∃ l, v (aeval (ev ∘ x) (ψ l)) = 1) → ∃ (j : _) (ξ : F),
          (v ξ < 1 ∨ ξ = 1 ∧ ∀ i, v (ev (u j i)) = 1) ∧ ∀ a, v (ev f * ev (ackMembership τ a)) ≤ v (ev (J j) * ξ) ^ m))

def ProjectiveVarietiesCondition_18 : Prop := CharZeroIsAlgClosedCondition_88 fun _ _ _ _ _ _ _ x ψ τ _ => NumberFieldSubalgebraCondition_13 x ψ τ

def CharZeroNumberFieldCondition : Prop := ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (τ : Fin p → E) (T : Finset E), (∀ z ∈ T, SubmoduleCondition τ z) →
  ∃ (T' : Finset E) (c : ℝ), T ⊆ T' ∧ (∀ a, τ a ∈ T') ∧ (∀ z ∈ T', SubmoduleCondition τ z) ∧ 0 ≤ c ∧ ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ E) (ev : E → F), (T' : Set E) ⊆ B → ProjectiveVarietiesCondition_53 B ev →
      ∀ z ∈ T', Height.logHeight₁ (ev z) ≤ c * (finrank ℚ F + ∑ a, Height.logHeight₁ (ev (τ a)))

def CharZeroIntermediateFieldCondition_18 : Prop := ∀ (K : Type) [Field K] [CharZero K], (⊤ : IntermediateField ℚ K).FG → ∃ (r q : ℕ) (t : Fin q → K),
  IsTranscendenceBasis ℚ t ∧ ∀ (κ : Type) [Finite κ] (C : ℝ), {σ : κ → K | ∀ (F : Type) [Field F] [NumberField F]
    (B : Subalgebra ℚ K) (ev : K → F), finrank ℚ F ≤ r → ProjectiveVarietiesCondition_53 B ev → (∀ T, ProjectiveVarietiesCondition_5 B ev T) → (∀ j, t j ∈ B) → (∀ i, σ i ∈ B) →
      ∀ i, Height.logHeight₁ (ev (σ i)) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ j, Height.logHeight₁ (ev (t j)))}.Finite

def CharZeroMvPolynomialCondition_22 : Prop := ∀ (E ι : Type) [Field E] [CharZero E] [Fintype ι] (s p : ℕ) (x : ι → E) (ψ : Fin s → MvPolynomial ι ℚ)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → NumberFieldSubalgebraCondition_13 x ψ τ → CharZeroIntermediateFieldCondition_55 x ψ τ

def SubringClosureCondition_2 {N : ℕ} (g : Matrix (Fin N) (Fin N) ℚ) : Prop := ∃ g', g * g' = 1 ∧
  ∀ i j, g i j ∈ Subring.closure {(2 : ℚ)⁻¹} ∧ g' i j ∈ Subring.closure {(2 : ℚ)⁻¹}

def matrixInl (N q : ℕ) : Set (Fin N × Fin N ⊕ Fin q × Fin q → ℚ) :=
  {γ | SubringClosureCondition_2 (Matrix.of fun i j => γ (.inl (i, j))) ∧ SubringClosureCondition_2 (Matrix.of fun i j => γ (.inr (i, j)))}

def MvPolynomialMatrixInlCondition : Prop := ∀ (N q : ℕ) (P : MvPolynomial (Fin N × Fin N ⊕ Fin q × Fin q) ℚ),
  (∀ γ ∈ matrixInl N q, eval γ P = 0) → P = 0

def CharZeroIntermediateFieldCondition_64 (Q : ∀ (μ ι K : Type) [Field K] [CharZero K] (s : ℕ) (_ : ι → MvPolynomial (μ ⊕ ι) ℚ)
    (_ : Fin s → MvPolynomial ι ℚ) (_ : Set (μ → ℚ)) (_ : Finset K), Prop) : Prop := ∀ (μ ι K : Type) [Fintype ι] [Field K]
  [CharZero K] (s : ℕ) a ψ Γ T, MvPolynomialCharZeroCastDefsData a ψ Γ → (⊤ : IntermediateField ℚ K).FG → Q μ ι K s a ψ Γ T

def CharZeroAdjoinCondition_6 : Prop := CharZeroIntermediateFieldCondition_64 fun _ ι K _ _ _ a ψ Γ T => ∀ (E : Type) [Field E] [CharZero E] (p : ℕ) (x : ι → E)
  (τ : Fin p → E), adjoin ℚ (Set.range x) = ⊤ → CharZeroIntermediateFieldCondition_55 x ψ τ → ∃ (u₁ u : MvPolynomial ι ℚ)
    (w : Fin p → MvPolynomial ι ℚ), aeval x (u₁ * u) ≠ 0 ∧ (∀ i, aeval x (w i) = aeval x u * τ i) ∧
      {v : Fin p → K | ∃ S, CastValuationSubringCondition a ψ Γ T S ∧ (∀ y ∈ S, InjInjectivePadicValNatData x y) ∧ ∃ y ∈ S, aeval y (u₁ * u) ≠ 0 ∧
        ∀ i, v i = aeval y (w i) / aeval y u}.Finite

def CharZeroAdjoinCondition_3 : Prop := CharZeroIntermediateFieldCondition_64 fun _ ι K _ _ _ a ψ Γ T => ∀ (X : Type) (PrImpl : (ι → K) → Prop) (R : (ι → K) → X → Prop),
  (∀ (E : Type) [Field E] [CharZero E] (x : ι → E), adjoin ℚ (Set.range x) = ⊤ →
    (∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ y, InjInjectivePadicValNatData x y → aeval y u ≠ 0 → ¬ PrImpl y) ∨ ∃ (p : ℕ) (τ : Fin p → E),
      CharZeroIntermediateFieldCondition_55 x ψ τ ∧ ∀ (u₀ : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), (∀ i, aeval x (w i) = aeval x u₀ * τ i) →
        ∃ u : MvPolynomial ι ℚ, aeval x u ≠ 0 ∧ ∀ v : Fin p → K, ∃ c : Finset X, ∀ y, InjInjectivePadicValNatData x y → aeval y (u * u₀) ≠ 0 →
          PrImpl y → (∀ i, v i = aeval y (w i) / aeval y u₀) → ∃ z ∈ c, R y z) →
  ∃ c : Finset X, ∀ S, CastValuationSubringCondition a ψ Γ T S → (∀ y ∈ S, PrImpl y) → ∃ y ∈ S, ∃ z ∈ c, R y z

end ProjectiveVarieties.D
