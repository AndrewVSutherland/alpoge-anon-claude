import P.EffectiveVojtaInequality.TangentFormHeights.OrderOneCentersIsolated
import P.EffectiveVojtaInequality.HeightBounds.System

noncomputable section
namespace Arithmetic.TangentFormHeights
open IsWeightedHomogeneousLogHeightTheory AbcStatement NumberField Height MvPolynomial Module V V.valuationInProof

def logHeightSubmatrix (S : System) (Λ : Set (S.σ ⊕ S.ν)) {F : Type} [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F) : ℝ :=
  logHeight fun p : {p : (S.σ → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) // S.β ∘ p.1 = S.β ∘ .inl ∧ S.β ∘ p.2 = S.β ∘ .inl} =>
    matrixInProof_80 Λ x v p.1.1 p.1.2

def NumberFieldFinrankCondition_193 (S : System) (Λ : Set (S.σ ⊕ S.ν)) (𝒟 : Set ℕ) (a b : ℕ) (ε : ℝ)
    (good : ∀ (F : Type) [Field F], (S.σ ⊕ S.ν → F) → Prop) : Prop :=
  ∃ (e : ℕ) (C : ℕ → ℝ), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
    finrank ℚ F ∈ 𝒟 → (∀ l ∈ Λ, x l ≠ 0) → S.OrderReductionHypotheses x v → good F x → S.ExceptionalImpl e x ∨
      logHeightSubmatrix S Λ x v ≤ ∑ s, logHeightInProof S.β x (S.β (.inl s)) + ε * ∑ k, logHeightInProof S.β x k + finitePlaceLog S.β Λ x +
        a * Real.log |(discr F : ℝ)| + C (finrank ℚ F) * (1 + b * Real.log |(discr F : ℝ)|)

def ArithmeticCondition_212 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ),
  (∀ S Λ, ∀ ε > (0 : ℝ), NumberFieldFinrankCondition_193 S Λ 𝒟 a b ε fun _ _ _ => True) →
    ∃ e C, MvPolynomialCardCondition_21 True 𝒟 e (fun n d => a + b * C n d) C

def SystemLeadCondition_9 : Prop := ∀ (S : System) Λ 𝒟 a b, ∀ ε > (0 : ℝ),
  (∀ lead, S.InlLeadCondition_2 lead → NumberFieldFinrankCondition_193 S Λ 𝒟 a b ε fun _ _ x => S.InlLeadCondition lead x) →
    NumberFieldFinrankCondition_193 S Λ 𝒟 a b ε fun _ _ _ => True

def SystemLeadCondition_8 : Prop := ∀ (S : System) (Λ : Set (S.σ ⊕ S.ν)) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), (∀ l ∈ Λ, x l ≠ 0) →
    S.OrderReductionHypotheses x v → S.InlLeadCondition lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixLead lead x v (a w) ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x (a w) t ≠ 0) ∧
      (∀ w, S.matrixLead lead x v (b w) ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x (b w) t ≠ 0) ∧
      logHeightSubmatrix S Λ x v ≤ infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b +
        ∑ s, logHeightInProof S.β x (S.β (.inl s)) + finitePlaceLog S.β Λ x + c * finrank ℚ F

def SystemLeadCondition_17 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop :=
  ∀ (S : System) (lead : S.B → S.σ) (M : S.ModelInProof lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : PointImpl M.P.K F), S.OrderReductionHypotheses x v → S.InlLeadCondition lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.matrixLead lead x v (a w) ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x (a w) t ≠ 0) →
        (∀ w, S.matrixLead lead x v (b w) ≠ 0 ∧ ∀ t, S.inlInProof_8 lead x (b w) t ≠ 0) →
        infinitePlaceMult (S.matrixLead lead x v) (S.inlInProof_8 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + err C (Real.log |(discr F : ℝ)|)

def ErrCondition_6 : Prop := ∀ 𝒟 err, PairNumberFieldCondition_2 𝒟 err → SystemLeadCondition_17 𝒟 err

def SystemLeadCondition_14 : Prop := (∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → S.ModelLeadCondition lead) →
  SystemLeadCondition_8 → NumberFieldLogHeightCondition_11 → SystemOrderReductionHypotheses → ∀ (𝒟 : Set ℕ) (a b : ℕ),
    SystemLeadCondition_17 𝒟 (fun C L => a * L + C * (1 + b * L)) → ∀ (S : System) Λ, ∀ ε > (0 : ℝ), ∀ lead, S.InlLeadCondition_2 lead →
      NumberFieldFinrankCondition_193 S Λ 𝒟 a b ε fun _ _ x => S.InlLeadCondition lead x

def ArithmeticCondition_425 : Prop := ∀ (𝒟 : Set ℕ) (a b : ℕ), PairNumberFieldCondition_2 𝒟 (fun C L => a * L + C * (1 + b * L)) →
  ∃ e C, MvPolynomialCardCondition_21 True 𝒟 e (fun n d => a + b * C n d) C

theorem normalLead (explicitConstantsForm : ArithmeticCondition_212) (normal : SystemLeadCondition_9) (maximalIdealEqLog : SystemLeadCondition_8)
    (frames : ErrCondition_6) (bound : SystemLeadCondition_14)
    (covering : ∀ (S : System) (lead : S.B → S.σ), S.InlLeadCondition_2 lead → S.ModelLeadCondition lead) (rootInProof : NumberFieldLogHeightCondition_11)
    (euler : SystemOrderReductionHypotheses) : ArithmeticCondition_425 := fun 𝒟 a b h =>
  explicitConstantsForm 𝒟 a b fun S Λ ε hε => normal S Λ 𝒟 a b ε hε fun lead hl =>
    bound covering maximalIdealEqLog rootInProof euler 𝒟 a b (frames _ _ h) S Λ ε hε lead hl

def ExplicitInequalitiesImpl : Prop := ∀ rangeMemNonunits 𝒟 e B C, MvPolynomialCardCondition_21 rangeMemNonunits 𝒟 e B C →
  NumberFieldMvPolynomialCondition_20 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C) ∧ NumberFieldMvPolynomialCondition_18 rangeMemNonunits 𝒟 (valuationIdentity_5 e) (lift e B) (lift e C)

theorem abcStatementUniform (named : ExplicitInequalitiesImpl) (algebraicIndependentIdentity : ArithmeticCondition_425) (h : PairNumberFieldCondition_2 Set.univ fun C L => C * (1 + L)) :
    TangentFormHeights.UniformImpl := by
  obtain ⟨e, C, hG⟩ := algebraicIndependentIdentity Set.univ 0 1 (by simpa using h)
  have hG' : MvPolynomialCardCondition_21 True Set.univ e C C := by simpa using hG
  exact ⟨_, _, named _ _ _ _ _ hG'⟩

theorem computableCurves (named : ExplicitInequalitiesImpl) (algebraicIndependentIdentity : ArithmeticCondition_425) (h : ∀ d, PairNumberFieldCondition_2 {d} fun C L => L + C) : CosSinDistCondition := by
  intro d
  obtain ⟨e, C, hG⟩ := algebraicIndependentIdentity {d} 1 0 (by simpa using h d)
  have hG' : MvPolynomialCardCondition_21 True {d} e (fun _ _ => 1) C := by simpa using hG
  have one : lift e (fun _ _ => 1) = fun _ _ => 1 := by
    funext n d'
    exact Finset.sup_const ⟨0, Finset.mem_range.2 (Nat.succ_pos _)⟩ 1
  exact ⟨_, _, one ▸ named _ _ _ _ _ hG'⟩

theorem schemeSettingTop (named : ExplicitInequalitiesImpl) (plain : UnivCondition_4) (comp : ComputableValuationIdentityCondition) (h : ComputableCondition) :
    ComputableNumberFieldCondition :=
  let ⟨e, C, he, hC, hG⟩ := h
  ⟨_, _, (comp e C he hC).1, (comp e C he hC).2, named _ _ _ _ _ (plain e C hG)⟩

theorem allDegreesForm (named : ExplicitInequalitiesImpl) {e B : ℕ → ℕ} {C : ℕ → ℕ → ℕ}
    (h : MvPolynomialCardCondition_21 True Set.univ e (fun n _ => B n) C) : AllDegreesFormImpl := by
  have free : lift e (fun n _ => B n) = fun n _ => lift e (fun n _ => B n) n 0 := by
    funext n d
    simp only [lift, rangeSup_4]
  have hN := named _ _ _ _ _ h
  rw [free] at hN
  exact ⟨valuationIdentity_5 e, fun n => lift e (fun n _ => B n) n 0, lift e C, hN⟩

end Arithmetic.TangentFormHeights
