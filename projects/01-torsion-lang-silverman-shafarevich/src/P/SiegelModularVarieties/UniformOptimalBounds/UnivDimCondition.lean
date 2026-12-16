import P.SiegelModularVarieties.ThetaSeriesAnalysis.ContainsSpecialLinear

set_option autoImplicit false
noncomputable section
namespace SiegelOptimalBounds
open SiegelModularVarieties MvPolynomial
structure subgroupRingAut : Prop where
  coeffX : SiegelModularVarieties.TendstoFilterCondition
  coeffX_14 : SiegelModularVarieties.LieSubmoduleCondition
  coeffX_10 : SiegelModularVarieties.LieSubmoduleSubmoduleCondition
  coeffX_8 : SiegelModularVarieties.LieSubmoduleSubmoduleCondition_3
  coeffX_6 : SiegelModularVarieties.SymplecticGroupSubDepCondition
  coeffX_19 : SiegelModularVarieties.LieCastCondition_2
  coeffX_20 : SiegelModularVarieties.LieDerivationCondition
  submoduleMatrix_17 : SiegelModularVarieties.submoduleMatrix_4
  coeffX_16 : SiegelModularVarieties.EtaleCoordinatesIsOpenCondition
  coeffX_11 : SiegelModularVarieties.F.IsDomainFiniteTypeCondition
  submoduleMatrix_25 : SiegelModularVarieties.F.submoduleMatrix_9
  coeffX_3 : SiegelModularVarieties.F.ModelClosedConditionCondition_2
  subgroupInProof_21 : SiegelModularVarieties.F.subgroupInProof_7
  coeffX_2 : SiegelModularVarieties.F.ModelClosedConditionCondition
  submoduleMatrix_13 : SiegelModularVarieties.F.submoduleMatrix
  binaryPolynomial : SiegelModularVarieties.F.BinaryPolynomialImpl
  subIff_5 : SiegelModularVarieties.F.subIff
  coeffX_15 : SiegelModularVarieties.F.AlgebraicNumbersSubgroupCondition
  coeffX_5 : SiegelModularVarieties.F.SubfieldCountableCondition
  coeffX_4 : SiegelModularVarieties.F.SubfieldCountableCondition_2
  coeffX_7 : SiegelModularVarieties.CharZeroCardCondition
  coeffX_9 : SiegelModularVarieties.LieArithmeticActionCondition
  coeffX_18 : SiegelModularVarieties.T2Impl
  coeffX_17 : SiegelModularVarieties.SpanBoundArithmeticActionCondition
  coeffX_13 : SiegelModularVarieties.SubgroupOverCondition_2
  coeffX_12 : SiegelModularVarieties.subalgebraPowerSeries

variable {A κ : Type} (X : Set A) (θ : A → κ → ℂ)

def MvPolynomialEvalCondition_5 (K : Set ℂ) (δ : ℕ) (V : Set A) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, SubfieldWittVectorCondition K δ P) ∧ V = {τ ∈ X | ∀ P ∈ 𝒢, eval (θ τ) P = 0}
def UnivDimCondition (sp : A → Set A) (EncArrTopEncData : Set A → ℕ → Prop) (δ n C : ℕ) : Prop := ∀ V, MvPolynomialEvalCondition_5 X θ Set.univ δ V →
  ∀ (r T : ℕ) (S : Finset A), 1 ≤ T → (∀ p ∈ S, p ∈ V ∧ F.dim X (F.isHomogeneousIdentity θ) (sp p) = r ∧ ∃ N ≤ T, EncArrTopEncData (sp p) N) →
  (∀ p ∈ S, ∀ q ∈ S, IdealIndRenameBindData (θ p) (θ q) → p = q) → (∀ p ∈ S, ¬ F.ClosedConditionDimCondition X θ sp V p) → S.card ^ n ≤ C ^ n * T

variable {X θ}
theorem MvPolynomialEvalCondition_5.nontrivialTensorProduct {K K' : Set ℂ} {δ : ℕ} {V : Set A} (h : MvPolynomialEvalCondition_5 X θ K δ V) (hK : K ⊆ K') :
    F.ClosedImpl X (F.mvPolynomialIsHomogeneous_3 θ K') V := by
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨(fun P τ => eval (θ τ) P) '' 𝒢, ?_, by simp⟩
  rintro _ ⟨P, hP, rfl⟩
  obtain ⟨⟨k, -, hk⟩, hc⟩ := h1 P hP
  exact ⟨k, P, hk, fun m => hK (hc m), rfl⟩

theorem MvPolynomialEvalCondition_5.detLogIff {K : Set ℂ} {δ : ℕ} {V : Set A} (h : MvPolynomialEvalCondition_5 X θ K δ V) (E : Subfield ℂ) (hK : K ⊆ E) (c₀ : κ) {w : ℕ}
    (j : Fin w → κ) (t : Fin w → ℂ) (ht : ∀ i, t i ∈ E) : MvPolynomialEvalCondition_5 X θ E (δ + 1) {τ ∈ V | ∀ i, θ τ (j i) = t i * θ τ c₀} := by
  classical
  obtain ⟨𝒢, h1, rfl⟩ := h
  refine ⟨𝒢 ∪ Set.range fun i => MvPolynomial.X (j i) - C (t i) * MvPolynomial.X c₀, ?_, ?_⟩
  · rintro P (hP | ⟨i, rfl⟩)
    · obtain ⟨⟨k, hk, hk'⟩, hc⟩ := h1 P hP
      exact ⟨⟨k, by omega, hk'⟩, fun m => hK (hc m)⟩
    · refine ⟨⟨1, by omega, (isHomogeneous_X ℂ _).sub (isHomogeneous_C_mul_X _ _)⟩, fun m => ?_⟩
      rw [coeff_sub, coeff_C_mul, coeff_X, coeff_X]
      refine E.sub_mem ?_ (E.mul_mem (ht i) ?_) <;> split_ifs
      all_goals first | exact E.one_mem | exact E.zero_mem
  · ext τ
    simp [or_imp, forall_and, sub_eq_zero, and_assoc]

end SiegelOptimalBounds
