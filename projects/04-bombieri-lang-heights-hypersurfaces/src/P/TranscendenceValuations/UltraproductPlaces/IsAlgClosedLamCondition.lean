import P.TranscendenceValuations.UltraproductPlaces.Trans

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuationHeightToolkit
open MvPolynomial IntermediateField
noncomputable section
variable {k Ω ι : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem isIntegralAdjoin_4 {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} (h : ∀ i, τ (y i) = y i) {b : Ω}
    (hb : IsIntegral (Algebra.adjoin k (Set.range y)) b) : IsIntegral (Algebra.adjoin k (Set.range y)) (τ b) := by
  have hfix : ∀ a : Algebra.adjoin k (Set.range y), τ a = a := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction (p := fun a _ => τ a = a) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨i, rfl⟩; exact h i
    · intro r; exact τ.commutes r
    · intro a b _ _ h1 h2; rw [map_add, h1, h2]
    · intro a b _ _ h1 h2; rw [map_mul, h1, h2]
  let τ' : Ω →ₐ[Algebra.adjoin k (Set.range y)] Ω := { (τ : Ω →+* Ω) with commutes' := hfix }
  exact hb.map τ'

def valuationLtOne_11 (k : Type) [Field k] [Algebra k Ω] (O : ValuationSubring Ω) (y : ι → Ω) : Subgroup (Ω ≃ₐ[k] Ω) where
  carrier := {τ | (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1}
  one_mem' := ⟨fun _ => rfl, fun b _ => by simp⟩
  mul_mem' := by
    rintro σ τ ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun i => by rw [AlgEquiv.mul_apply, h3, h1], fun b hb => ?_⟩
    have : (σ * τ) b - b = (σ (τ b) - τ b) + (τ b - b) := by rw [AlgEquiv.mul_apply]; ring
    rw [this]
    exact O.valuation.map_add_lt (h2 _ (isIntegralAdjoin_4 h3 hb)) (h4 b hb)
  inv_mem' := by
    rintro τ ⟨h1, h2⟩
    have h3 : ∀ i, τ⁻¹ (y i) = y i := fun i => by
      conv_lhs => rw [← h1 i]
      exact τ.symm_apply_apply _
    refine ⟨h3, fun b hb => ?_⟩
    have := h2 _ (isIntegralAdjoin_4 h3 hb)
    rw [show τ (τ⁻¹ b) = b from τ.apply_symm_apply b] at this
    rwa [Valuation.map_sub_swap]

theorem valuationLtOne_99 {O : ValuationSubring Ω} {y : ι → Ω} {τ : Ω ≃ₐ[k] Ω} : τ ∈ valuationLtOne_11 k O y ↔ (∀ i, τ (y i) = y i) ∧
    ∀ b, IsIntegral (Algebra.adjoin k (Set.range y)) b → O.valuation (τ b - b) < 1 := Iff.rfl

def MvPolynomialCoeffCondition_4 (O : ValuationSubring Ω) (Ψ : IntermediateField k Ω) (x : ι → Ω) : Prop :=
  ∀ P : MvPolynomial ι Ψ, (∀ α, (P.coeff α : Ω) ∈ O) → O.valuation (aeval x P) < 1 →
    ∀ α, O.valuation (P.coeff α : Ω) < 1

namespace TwoLeIdealMvPolynomialTrdegData
variable (S : TwoLeIdealMvPolynomialTrdegData k)
def mvPolynomialEqAeval (y : S.ι → Ω) : Fin S.n → Ω := fun i => y (.inl i)
def ValuationSubringIdealCondition (y y' : S.ι → Ω) (D : Ideal S.R) : Prop := ∀ (O : ValuationSubring Ω) (D' : Ideal S.R), S.IsPrimeTrdegCondition D' → D' ≤ D →
  OverValuationCondition O y D' → ∀ a ∈ S.detIdentity_2 y', ∃ (r : ℕ) (b : Ω), b ∈ S.detIdentity_2 y ∧ O.valuation a ^ ringExpChar k ^ r = O.valuation b
end TwoLeIdealMvPolynomialTrdegData

def IsAlgClosedValuationSubringCondition_6 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  (y : S.ι → Ω) (O : ValuationSubring Ω) (l : ℕ), S.GeneralPositionImpl y → Algebra.IsAlgebraic (S.detIdentity_2 y) Ω → Over k O → (∀ i, y i ∈ O) →
  S.isOpenMemTarget O l y = {w | ∃ τ ∈ valuationLtOne_11 k O (S.eNNRealIdentity^[l] y), w = τ ∘ y}

def IsAlgClosedLamCondition_2 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k), S.lamInProof → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D : Ideal S.R) (l : ℕ),
  S.GeneralPositionImpl y → Algebra.IsAlgebraic (S.detIdentity_2 y) Ω → S.subringInProof_3 y' → S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y → OverValuationCondition O y D → Δ ∉ D → S.ValuationSubringIdealCondition y y' D →
  ∀ τ ∈ valuationLtOne_11 k O y, τ ∘ y' = y'

def IsAlgClosedLamCondition_4 : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k), S.lamInProof → ∃ Δ ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y y' : S.ι → Ω) (O : ValuationSubring Ω) (D D' : Ideal S.R)
  (l e e' : ℕ), S.GeneralPositionImpl y → Algebra.IsAlgebraic (S.detIdentity_2 y) Ω → S.subringInProof_3 y' → S.eNNRealIdentity^[l] y' = S.eNNRealIdentity^[l] y → OverValuationCondition O y D →
  OverValuationCondition O y' D' → Δ ∉ D → Δ ∉ D' → S.ValuationSubringIdealCondition y y' D → S.ValuationSubringIdealCondition y' y D' → S.Loc l D e → S.Loc l D' e' → e = e'

def IsAlgClosedLamCondition : Prop := ∀ (k : Type) [Field k] [IsAlgClosed k] (S : TwoLeIdealMvPolynomialTrdegData k), S.lamInProof → ∀ g ∉ S.I, ∃ g' ∉ S.I,
  ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (y : S.ι → Ω) (G : Subgroup (Ω ≃ₐ[k] Ω)) (m : ℕ)
  (P : Ideal S.R) (h : S.R), S.GeneralPositionImpl y → Algebra.IsAlgebraic (S.detIdentity_2 y) Ω →
  (∀ σ ∈ G, ∃ l, S.eNNRealIdentity^[l] (σ ∘ y) = S.eNNRealIdentity^[l] y) → algebraicIndependentEqZero (fixedField G) (Set.range y) = m →
  P.IsPrime → S.I ≤ P → g' ∉ P →
  (∀ (i : ℕ) (O : ValuationSubring Ω) (D : Ideal S.R), OverValuationCondition O y D → S.push^[i] D = P → g ∉ D →
    (∀ σ ∈ G, O.valuation (aeval (S.eNNRealIdentity^[i] (σ ∘ y)) h) < 1 ∧ S.ValuationSubringIdealCondition y (σ ∘ y) D) ∧
    ∃ (O' : ValuationSubring Ω) (w : Fin m → S.R), (∀ a ∈ fixedField G, a ∈ O' ↔ a ∈ O) ∧ (∀ j, y j ∈ O') ∧
      O'.valuation (aeval (S.eNNRealIdentity^[i] y) h) = 1 ∧ MvPolynomialCoeffCondition_4 O' (fixedField G) fun a => aeval y (w a)) → False

end
end ValuationHeightToolkit
