import P.ShafarevichVarieties.SmallHeightTwists.Szpiro

noncomputable section

open MvPolynomial

namespace SmoothHypersurfaces

def CharZeroIsAlgClosedCondition_25 : Prop := ∀ (n d : ℕ), 3 ≤ d → ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (T : Finset Ω),
  ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ F : MvPolynomial (Fin n) (Subring.closure (T : Set Ω)), F.IsHomogeneous d →
    IsSmoothForm F → ∃ g : GL (Fin n) Ω, subst g.val (map (Subring.subtype _) F) ∈ s

def CharZeroMvPolynomialCondition_33 : Prop := ∀ (K ι : Type) [Field K] [CharZero K] [Finite ι] (s p m : ℕ) (x : ι → K)
  (ψ : Fin s → MvPolynomial ι ℚ) (τ : Fin p → K) (f : K), IntermediateField.adjoin ℚ (Set.range x) = ⊤ →
  (∃ l, aeval x (ψ l) ≠ 0) → AlgebraicIndependent ℚ τ → f ≠ 0 → (∀ O : ValuationSubring K, Over ℚ O → ∃ ρ,
    Frame ℚ O {z | ((∀ i, x i ∈ O) ∧ ∃ l, O.valuation (aeval x (ψ l)) = 1) → O.valuation z = 1} τ ρ ∧
      ∀ i, f * ackMembership τ i * ρ ^ m ∈ O) →
  ∃ (u : MvPolynomial ι ℚ) (w : Fin p → MvPolynomial ι ℚ), aeval x u ≠ 0 ∧ (∀ a, aeval x (w a) = aeval x u * τ a) ∧
    ∀ (F : Type) [Field F] [CharZero F] (T : Finset F), (⊤ : IntermediateField ℚ F).FG →
      {v : Fin p → F | ∃ y : ι → F, (∀ P : MvPolynomial ι ℚ, aeval x P = 0 → aeval y P = 0) ∧ aeval y u ≠ 0 ∧
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → (∀ i, y i ∈ O) ∧ ∃ l, O.valuation (aeval y (ψ l)) = 1) ∧
          ∀ a, v a = aeval y (w a) / aeval y u}.Finite

def CharZeroAlgebraicClosureCondition_7 : Prop := ∀ (n d p : ℕ) (K : Type) [Field K] [CharZero K] (x : finsuppAntidiagUniv n d → K) (τ : Fin p → K)
  (g : GL (Fin n) (AlgebraicClosure K)) (Q : FilterExpCondition_2 n → Polynomial (MvPolynomial (Fin p) ℚ))
  (u₀ : MvPolynomial (finsuppAntidiagUniv n d) ℚ) (w : Fin p → MvPolynomial (finsuppAntidiagUniv n d) ℚ),
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → (∀ a, aeval x (w a) = aeval x u₀ * τ a) →
  (∀ α, aeval τ (Q α).leadingCoeff ≠ 0 ∧ (Q α).eval₂ ((algebraMap K (AlgebraicClosure K)).comp
    (aeval τ : MvPolynomial (Fin p) ℚ →ₐ[ℚ] K).toRingHom)
      ((subst g.val (map (algebraMap K (AlgebraicClosure K)) (submoduleSubfieldZMod_3 x))).coeff α) = 0) →
  ∃ u : MvPolynomial (finsuppAntidiagUniv n d) ℚ, aeval x u ≠ 0 ∧ ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (v : Fin p → Ω),
    ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : finsuppAntidiagUniv n d → Ω,
      (∀ P : MvPolynomial (finsuppAntidiagUniv n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y (u * u₀) ≠ 0 →
      (∀ a, v a = aeval y (w a) / aeval y u₀) → ∃ h : GL (Fin n) Ω, subst h.val (submoduleSubfieldZMod_3 y) ∈ s

def CharZeroIntermediateFieldCondition_45 : Prop := ∀ (n d : ℕ) (K : Type) [Field K] [CharZero K] (x : finsuppAntidiagUniv n d → K), 3 ≤ d →
  IntermediateField.adjoin ℚ (Set.range x) = ⊤ → ∃ u : MvPolynomial (finsuppAntidiagUniv n d) ℚ, aeval x u ≠ 0 ∧
    ∀ (F Ω : Type) [Field F] [CharZero F] [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (T : Finset F),
      (⊤ : IntermediateField ℚ F).FG → ∃ s : Finset (MvPolynomial (Fin n) Ω), ∀ y : finsuppAntidiagUniv n d → F,
        (∀ O : ValuationSubring F, (∀ c ∈ T, c ∈ O) → MvPolynomialSubtypeCondition O (submoduleSubfieldZMod_3 y)) →
        (∀ P : MvPolynomial (finsuppAntidiagUniv n d) ℚ, aeval x P = 0 → aeval y P = 0) → aeval y u ≠ 0 →
          ∃ h : GL (Fin n) Ω, subst h.val (map (algebraMap F Ω) (submoduleSubfieldZMod_3 y)) ∈ s

structure ComponentsSummandData : Prop where
  hMap_189 : MvPolynomialIsHomogeneousCondition_3 → CharZeroAlgebraicClosureCondition_7
  hMap_183 : SmoothHypersurfacesCondition → MvPolynomialIsHomogeneousCondition_3 → ValuationSubringMvPolynomial_4 → MvPolynomialIsHomogeneousCondition_6 → CharZeroMvPolynomialCondition_33 → CharZeroAlgebraicClosureCondition_7 → CharZeroIntermediateFieldCondition_45
  smoothHypersurfacesQuantitative_3 : MvPolynomialIsHomogeneousCondition_3 → CharZeroIntermediateFieldCondition_45 → CharZeroIsAlgClosedCondition_25

theorem smoothHypersurfaces_24 (l : ComponentsSummandData) (e : SmoothHypersurfacesCondition) (s : MvPolynomialIsHomogeneousCondition_3) (g : ValuationSubringMvPolynomial_4) (f : MvPolynomialIsHomogeneousCondition_6) (x : CharZeroMvPolynomialCondition_33) :
    CharZeroIsAlgClosedCondition_25 := l.smoothHypersurfacesQuantitative_3 s (l.hMap_183 e s g f x (l.hMap_189 s))

end SmoothHypersurfaces
