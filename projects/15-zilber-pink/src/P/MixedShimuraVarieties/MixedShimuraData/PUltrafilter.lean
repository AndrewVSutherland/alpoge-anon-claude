import P.SiegelModularVarieties.LieNormalizers.ClsSubfield

set_option autoImplicit false
noncomputable section
namespace MixedShimura
open MvPolynomial Filter SiegelModularVarieties.F
open OptimalSubvarieties (finrankLeMinpoly detIdentity_2 IsAlgebraicDetIdentityCondition)

structure FinModelModelPData : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  subMembershipSubalgebra : Set A → Prop
  sp : A → Set A
  EncArrTopEncData : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : ModelInProof X θ 𝒯
  spec : Spec X θ subMembershipSubalgebra sp EncArrTopEncData ζ
  alg : IsAlgebraic ℚ ζ
  orbit : ClosedDimCondition X θ sp EncArrTopEncData
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → ClosedImpl X (mvPolynomialIsHomogeneous_3 θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    IntermediateFieldFiniteDimensional K d (θ p) → ¬ ClosedConditionDimCondition X θ sp V p → EncArrTopEncData (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ ClosedConditionDimCondition_2 X θ σ p p' ∧ Id c p'
attribute [instance] FinModelModelPData.fin
namespace FinModelModelPData
variable (S S' : FinModelModelPData)
abbrev zilberPinkConjectureEqToL (W : Set S.A) : ℕ := dim S.X (isHomogeneousIdentity S.θ) W
def sd (p : S.A) : ℕ := S.zilberPinkConjectureEqToL (S.sp p)
def aevalLeMul (p : S.A) : ℕ := finrankLeMinpoly AlgebraicNumbersImpl (S.θ p)
def subfieldInProof_3 (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ mvPolynomialIsHomogeneous_3 S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure ValuationSubmonoidCondition where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ IsAlgebraicDetIdentityCondition AlgebraicNumbersImpl (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + finrankLeMinpoly (detIdentity_2 AlgebraicNumbersImpl (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, OptimalSubvarieties.Over AlgebraicNumbersImpl f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.subfieldInProof_3 AlgebraicNumbersImpl 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.aevalLeMul (p m) ≤ S.sd (p m) + S.aevalLeMul q
end FinModelModelPData
variable {ι : Type} (S : ι → FinModelModelPData) (a : ι)
def IntermediateFieldDisjointCondition : Prop := ∀ V, ClosedImpl (S a).X (mvPolynomialIsHomogeneous_3 (S a).θ AlgebraicNumbersImpl) V → Subvariety (S a).X (isHomogeneousIdentity (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).ValuationSubmonoidCondition (S (b i))), ∀ p ∈ V, 0 < (S a).aevalLeMul p → ∃ i p' W,
    Subvariety (S a).X (isHomogeneousIdentity (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).aevalLeMul p' = 0 ∧ 0 < (S a).zilberPinkConjectureEqToL W ∧
      (S (b i)).sd p' + (R i).lam + (S a).aevalLeMul p ≤ (S a).sd p + (S a).zilberPinkConjectureEqToL W
def LamIsAlgebraicCondition : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).ValuationSubmonoidCondition (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → ClosedConditionDimCondition_2 (S a).X (S a).θ σ p p₁ →
      ClosedConditionDimCondition_2 (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def SubfieldAlgebraicIndependent : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).aevalLeMul (e k p) = finrankLeMinpoly K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).subfieldInProof_3 K 𝒰 p q ∧ ∀ k, (S b).subfieldInProof_3 AlgebraicNumbersImpl 𝒰 (fun m => e k (p m)) (e k q)
def SubringPullCondition : Prop := ∀ (ι : Type) (S : ι → FinModelModelPData), (∀ a, IntermediateFieldDisjointCondition S a ∧ LamIsAlgebraicCondition S a) → ∀ a, (S a).Core
def ClsCondition : Prop := ∀ (ι : Type) (S : ι → FinModelModelPData) a, (∀ a, (S a).Core) → SubfieldAlgebraicIndependent S a → ClosedConditionCondition_2 (S a).X (isHomogeneousIdentity (S a).θ) (S a).subMembershipSubalgebra
end MixedShimura
