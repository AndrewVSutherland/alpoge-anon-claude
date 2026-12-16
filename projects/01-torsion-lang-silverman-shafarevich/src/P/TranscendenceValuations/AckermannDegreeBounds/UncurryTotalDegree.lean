import P.ArithmeticDynamics.UniformPreperiodicity.ProjectiveSpaceStatements
import P.TranscendenceValuations.CartierOperators.IocLeB
import P.TranscendenceValuations.DualDerivationBases.PolynomialIdentity
import P.TranscendenceValuations.ProjectiveEndomorphisms.ValueGroupValuation
import P.TranscendenceValuations.ProjectiveEndomorphisms.NumberFieldCardCondition
set_option autoImplicit false

namespace SmallPointsDescent
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm NumberField
open Fintype (card)
open Module (finrank)
noncomputable section
def W (g : ℕ) : ℕ := iteratedTower (T 9 g) 1

section
variable (k : Type) {L τ κ : Type} [Field k] [Field L] [Algebra k L] (g : ℕ)
def MvPolynomialTotalDegreeCondition_5 (y : τ → L) (a : L) : Prop := ∃ P : MvPolynomial (Option τ) k, P ≠ 0 ∧ P.totalDegree ≤ g ∧ aeval (fun o => o.elim a y) P = 0
def SubringMonomialIsOfFinAdCondition (w : κ → L) (a : L) : Prop := ∃ p q : MvPolynomial κ k, p.totalDegree ≤ g ∧ q.totalDegree ≤ g ∧ aeval w q ≠ 0 ∧
  aeval w q * a = aeval w p
def AlgebraicIndependentCardCondition [Fintype τ] [Fintype κ] (y : τ → L) (w : κ → L) : Prop := AlgebraicIndependent k y ∧ card τ + card κ ≤ g ∧ ∀ l, MvPolynomialTotalDegreeCondition_5 k g y (w l)
end
def FrameElimCondition_2 (P : ∀ (k L τ κ : Type) [Field k] [Field L] [Algebra k L] [Fintype κ], ℕ → (τ → L) → (κ → L) → Prop) : Prop :=
  ∀ (k L τ κ : Type) [Field k] [CharZero k] [Field L] [Algebra k L] [Fintype τ] [Fintype κ] g y w, AlgebraicIndependentCardCondition k g y w → P k L τ κ g y w
def CharZeroFamCondition : Prop := FrameElimCondition_2 fun k L _ κ _ _ _ _ g y w => (∀ (P : Polynomial (MvPolynomial κ k)) (a : L), P.natDegree ≤ g →
  (∀ i, (P.coeff i).totalDegree ≤ g) → P.map (aeval w).toRingHom ≠ 0 → P.eval₂ (aeval w).toRingHom a = 0 → MvPolynomialTotalDegreeCondition_5 k (T 8 g) y a) ∧
  (¬ AlgebraicIndependent k w → ∃ P : MvPolynomial κ k, P ≠ 0 ∧ P.totalDegree ≤ T 8 g ∧ aeval w P = 0)
def SubringContainsSpecialLinear : Prop := FrameElimCondition_2 fun k _ _ κ _ _ _ _ g _ w => ∀ (Ω : Type) [Field Ω] [Algebra k Ω] (z : κ → Ω),
  (∀ P ∈ colLeSpan k w, P.totalDegree ≤ T 20 g → aeval z P = 0) → colLeSpan k w ≤ colLeSpan k z
def CharZeroFamCondition_2 : Prop := FrameElimCondition_2 fun k L _ κ _ _ _ _ g _ w => ∀ S : Finset κ, (∀ O : ValuationSubring L, Over k O → (∀ l, w l ∈ O) →
  ∃ l ∈ S, O.valuation (w l) = 1) → ∃ Q : κ → MvPolynomial κ k, (∀ l, (Q l).totalDegree ≤ T 30 g) ∧ ∑ l ∈ S, w l * aeval w (Q l) = 1
def RangeAdjoinCondition_2 : Prop := FrameElimCondition_2 fun k L _ _ _ _ _ _ g y w => Set.range y ⊆ Set.range w → ∀ a : L, a ∈ adjoin k (Set.range w) → MvPolynomialTotalDegreeCondition_5 k g y a →
  SubringMonomialIsOfFinAdCondition k (T 20 g) w a
def CharZeroIsAlgClosedCondition_79 : Prop := ∀ (Ω L τ ι ι' : Type) [Field Ω] [CharZero Ω] [Field L] [IsAlgClosed L] [Algebra Ω L] [Finite τ] [Fintype ι] (y : τ → L)
  (v : ι' → ι → L), IsTranscendenceBasis Ω y → ∃ (r : ℕ) (σ : Fin r → L ≃ₐ[Ω] L) (α : Fin r → ι') (c : Fin r ↪ ι),
    (∀ j t, ∃ n : ℤ, n.natAbs ≤ card ι ∧ σ j (y t) = y t + n) ∧ (of fun j j' => σ j (v (α j) (c j'))).det ≠ 0 ∧
    ∀ i ∉ Set.range c, ∃ u : ι → Ω, u i = 1 ∧ (∀ i' ∉ Set.range c, i' ≠ i → u i' = 0) ∧ ∀ a, ∑ l, u l • v a l = 0
def FinrankSubringCondition : Prop := ∀ (k Ω L β τ τ' ι ι' V : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra Ω L] [Algebra k L]
  [IsScalarTower k Ω L] [Fintype β] [Fintype τ] [Fintype τ'] [Fintype ι] [AddCommGroup V] [Module Ω V] (g : ℕ) (b : β → Ω) (S : τ → β)
  (y : τ' → L) (v : ι' → ι → L) (φ : (ι → Ω) →ₗ[Ω] V), adjoin k (Set.range b) = ⊤ → AlgebraicIndependentCardCondition k g (b ∘ S) b →
  (∀ a, AlgebraicIndependentCardCondition k g (Sum.elim (algebraMap Ω L ∘ b ∘ S) y) (v a)) → (∃ u, φ u ≠ 0 ∧ ∀ a, ∑ l, u l • v a l = 0) →
    ∃ u, φ u ≠ 0 ∧ (∀ a, ∑ l, u l • v a l = 0) ∧ ∀ l, ∃ p : MvPolynomial β k, p.totalDegree ≤ T 50 g ∧ u l = aeval b p

def ConstVarSaturationData (k : Type) {L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (g : ℕ) (y z : Fin n → L) : Prop :=
  ∀ j, z j ≠ 0 ∧ MvPolynomialTotalDegreeCondition_5 k g (fun i : Set.Iio j => y i) (y j - z j)
abbrev frameInProof (k : Type) [Field k] (n : ℕ) := Fin n → MvPolynomial (Fin n) k
def FrameCardCondition : Prop := ValuationSubringCondition_4 fun k L _ _ _ n D y => ∀ g z, ConstVarSaturationData k g y z → ∃ U : Finset (frameInProof k (n + 1)), U.card ≤ g ^ (n + 1) ∧
  (∀ u ∈ U, aevalInProof_3 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ g) ∧ ∀ O : ValuationSubring L, Over k O →
    ∃ u ∈ U, 1 ≤ O.valuation (∏ j, z j) * O.valuation (aevalInProof_3 D fun i => aeval y (u i))
def IsCompactSpanBoundCondition : Prop := ValuationSubringCondition_4 fun k L _ _ _ n D y => ∀ (g : ℕ) (A : Finset L), AlgebraicIndependentCardCondition k g y (fun a : A => a.1) → ∃ U : Finset (frameInProof k (n + 1)),
  U.card ≤ T (50 * g) g ∧ (∀ u ∈ U, aevalInProof_3 D (fun i => aeval y (u i)) ≠ 0 ∧ ∀ i, (u i).totalDegree ≤ T (50 * g) g) ∧
  ∀ O : ValuationSubring L, Over k O → (∃ a ∈ A, a ≠ 0 ∧ O.valuation a ≠ 1) → ∃ u ∈ U, ∀ γ ∈ A, ∀ (e l : ℕ) (s : Fin l → L), 0 < e →
    (∀ i, s i ∈ A) → CoeffEvalCondition D γ e (valueGroupInProof · s) → O.valuation γ ^ e < O.valuation (aevalInProof_3 D fun i => aeval y (u i)) ^ e * valueGroupInProof O s
def IsOfFinAddOrderLinearIndependent : Prop := ValuationSubringCondition_4 fun k L _ _ _ _ D y => ∀ (κ : Type) [Fintype κ] (g l : ℕ) (w : κ → L) (s : Fin l → L), AlgebraicIndependentCardCondition k g y w → AlgebraicIndependentCardCondition k g y s →
  Set.range y ⊆ Set.range w → ∃ q : MvPolynomial κ k, q.totalDegree ≤ T 30 g ∧ aeval w q ≠ 0 ∧ ∀ γ ∈ adjoin k (Set.range w), ∀ e, 0 < e →
    CoeffEvalCondition D γ e (valueGroupInProof · s) → ∃ p : MvPolynomial κ k, p.totalDegree ≤ T 30 g ∧ aeval w q * γ = aeval w p

def MatrixSymCondition {E Λ : Type} [Field E] [NumberField E] (g : ℕ) (lam : Λ → E) : Prop := finrank ℚ E ≤ g ∧ ProjectiveDynamics.logNumberField E ≤ g ∧ ∃ N : ℕ, 0 < N ∧ N ≤ g ∧
  ∀ l, IsIntegral ℤ (N * lam l) ∧ ∀ v : InfinitePlace E, v (lam l) ≤ N
def SubringCharZeroCondition_3 : Prop := ∀ (L τ κ Λ ι : Type) [Field L] [CharZero L] [Fintype τ] [Fintype κ] [Fintype Λ] [Finite ι] (g : ℕ) (w : κ → L) (S : τ → κ)
  (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ), B.FamImpl g (w ∘ S) w → card Λ ≤ g → (∀ a, Bounded g (F a)) →
  (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) → ∃ (E : Type) (_ : Field E) (_ : NumberField E) (mu : Λ → E),
    MatrixSymCondition (T 60 g) mu ∧ ∀ (Ω : Type) [Field Ω] (j : E →+* Ω) (x : κ → Ω), Specialises w x →
      (∀ a, aeval (Sum.elim x (j ∘ mu)) (F (some a)) = 0) ∧ (aeval (Sum.elim x (j ∘ mu)) (F none) = 0 → Exceptional (T 60 g) (x ∘ S))
def NumberFieldMvPolynomialCondition_31 : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H : ℝ), n + card Λ + card B ≤ g → MatrixSymCondition g mu → (∀ β i, Bounded g (u β i)) → 0 ≤ H →
  (∀ i, ProjectiveDynamics.varLocalHeight ![1, y i] ≤ H) → ¬ Exceptional (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, sumIdentity_5 (fun p => Real.log (idealEqLog p)) j v α β ≤ finrank ℚ E * (H + (T 30 g : ℕ))
def NumberFieldInfinitePlaceCondition_22 : Prop := ∀ (E ι ι' ι'' B κ : Type) [Field E] [NumberField E] [Fintype ι] [Fintype ι'] [Fintype ι''] [Finite B] [Finite κ]
  (γ : ι → E) (s : ι' → E) (b : ι'' → E) (j : B → E) (v : B → κ → E) (e N : ℕ) (C : ℝ), 0 < e → 0 < N → s ≠ 0 → (∀ β, j β ≠ 0 ∧ ∀ i, v β i ≠ 0) →
  (∀ (p : InfinitePlace E) i, ∃ β k, p (γ i) ^ e ≤ N * (p (j β) ^ e * p (s k))) →
  (∀ (p : FinitePlace E) i, ∃ β k, p N * p (γ i) ^ e ≤ p (j β) ^ e * p (s k) ∧
    (p N = 1 → (∀ l, p (v β l) = 1) ∨ p (γ i) ^ e < p (j β) ^ e * p (s k))) →
  (∀ p : FinitePlace E, (∀ l, p (b l) ≤ 1) → ∃ ξ, ⨆ k, p (s k) = p ξ ^ e) → (∀ α β, sumIdentity_5 (fun p => Real.log (idealEqLog p)) j v α β ≤ finrank ℚ E * C) →
    e * ProjectiveDynamics.varLocalHeight γ ≤ ProjectiveDynamics.varLocalHeight s + e * (∑ l, ProjectiveDynamics.varLocalHeight ![1, b l] + max C 0 + 3 * N)
def AffineHeightInlIdentityCondition : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  DerivationIsTranscendenceBasisDual ℚ D (w ∘ S) → B.FamImpl g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded g (F a)) → Bounded g q →
  (∀ a, (∀ i, Bounded g (p a i)) ∧ ∀ i, Bounded g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, CoeffEvalCondition D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (valueGroupInProof · fun k => aeval w (s a k))) →
  ∃ mu : Λ → AlgebraicClosureCarrier, (∀ x : κ → AlgebraicClosureCarrier, Specialises w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (x : κ → ℚ) (H : ℝ), Specialises w x → ¬ Exceptional (W g) (x ∘ S) → (∀ l, ProjectiveDynamics.varLocalHeight ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : AlgebraicClosureCarrier)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring ℚ, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ, valueGroupInProof O (fun k => aeval x (s a k)) = O.valuation ξ ^ e) → e * affineHeightImpl (fun i => aeval (Sum.elim (fun l => (x l : AlgebraicClosureCarrier)) mu) (p a i)) ≤
          ProjectiveDynamics.varLocalHeight (fun k => aeval x (s a k)) + e * ((β.card + 1) * H + (W g : ℕ))

abbrev SubmoduleSubringCarrier (M : ℕ) := Fin (M + 1) → AlgebraicClosureCarrier
def submoduleInProof_25 {M : ℕ} (g : SubmoduleSubringCarrier M → SubmoduleSubringCarrier M) (δ l : ℕ) (z : SubmoduleSubringCarrier M) : Prop := ∃ c : ℝ, ∀ n, l * affineHeightImpl (g^[n] z) ≤ δ ^ n + c
namespace submoduleInProof_25
variable {M M' δ l l' : ℕ} {g : SubmoduleSubringCarrier M → SubmoduleSubringCarrier M} {g' : SubmoduleSubringCarrier M' → SubmoduleSubringCarrier M'} {z : SubmoduleSubringCarrier M}
theorem aevalIff : submoduleInProof_25 g δ 0 z := ⟨0, fun n => by simp⟩
theorem mono (q : l' ≤ l) : submoduleInProof_25 g δ l z → submoduleInProof_25 g δ l' z := fun ⟨c, a⟩ => ⟨c, fun n =>
  (mul_le_mul_of_nonneg_right (Nat.cast_le.2 q) (affineHeightNonneg _)).trans (a n)⟩
theorem isHomogeneousEqMatrix (m : ℕ) : submoduleInProof_25 g δ l z → submoduleInProof_25 g^[m] (δ ^ m) l z := fun ⟨c, a⟩ => ⟨c, fun n => by
  rw [← Function.iterate_mul, Nat.cast_pow, ← pow_mul]; exact a _⟩
theorem next (d : 0 < δ) : submoduleInProof_25 g δ (δ * l) z → submoduleInProof_25 g δ l (g z) := fun ⟨c, a⟩ => ⟨c / δ, fun n => by
  have a := a (n + 1)
  rw [Function.iterate_succ_apply, pow_succ, Nat.cast_mul] at a
  rw [← sub_le_iff_le_add', le_div_iff₀ (Nat.cast_pos.2 d)]
  linarith⟩
theorem map {Z : SubmoduleSubringCarrier M → SubmoduleSubringCarrier M' → Prop} (st : ∀ v w, Z v w → Z (g v) (g' w)) {C : ℝ} (b : ∀ v w, Z v w → affineHeightImpl w ≤ affineHeightImpl v + C) {w : SubmoduleSubringCarrier M'}
    (m : Z z w) : submoduleInProof_25 g δ l z → submoduleInProof_25 g' δ l w := fun ⟨c, a⟩ => ⟨c + l * C, fun n => by
  have : Z (g^[n] z) (g'^[n] w) := n.rec m fun n i => by simp only [Function.iterate_succ_apply']; exact st _ _ i
  linarith [mul_le_mul_of_nonneg_left (b _ _ this) l.cast_nonneg, a n]⟩
theorem fixedFieldMemIcc (d : 2 ≤ δ) (h : SubmoduleSubringCarrier M → ℝ) {C : ℝ} (b : ∀ v, h v ≤ affineHeightImpl v + C) :
    submoduleInProof_25 g δ 1 z → ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := fun ⟨c, a⟩ =>
  ProjectivizationRepTheory.subringInProof_5.fixedFieldMemIcc d ⟨c + C, fun n => by have := a n; push_cast at this ⊢; linarith [b (g^[n] z)]⟩
end submoduleInProof_25
structure IsSymmSubCondition (M κ δ : ℕ) where
  two : 2 ≤ δ
  pos : 0 < κ
  I : Ideal (subringInProof_4 M AlgebraicClosureCarrier)
  prime : I.IsPrime
  hom : Hom I
  dim : Algebra.trdeg AlgebraicClosureCarrier (subringInProof_4 M AlgebraicClosureCarrier ⧸ I) = (κ + 1 : ℕ)
  F : Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier
  isHomogeneousInProof : ∀ j, (F j).IsHomogeneous δ
  maps : ∀ P ∈ I, bind₁ F P ∈ I
  nd : ∀ x : SubmoduleSubringCarrier M, I ≤ colLeSpan AlgebraicClosureCarrier x → eNNRealIdentity F x = 0 → x = 0
namespace IsSymmSubCondition
variable {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ)
def P (l : ℕ) : Set (SubmoduleSubringCarrier M) := {x | x ≠ 0 ∧ D.I ≤ colLeSpan AlgebraicClosureCarrier x ∧ (∀ j, ∃ q : ℚ, x j = q) ∧ submoduleInProof_25 (eNNRealIdentity D.F) δ l x}
theorem normLeSingle {l l' : ℕ} (h : l' ≤ l) : D.P l ⊆ D.P l' := fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.mono h⟩
theorem submoduleInProof_173 {l : ℕ} {x : SubmoduleSubringCarrier M} {c : AlgebraicClosureCarrier} (h : c ≠ 0) : submoduleInProof_25 (eNNRealIdentity D.F) δ l x → submoduleInProof_25 (eNNRealIdentity D.F) δ l (c • x) :=
  submoduleInProof_25.map (Z := fun v w => ∃ c : AlgebraicClosureCarrier, c ≠ 0 ∧ w = c • v) (C := 0) (fun v _ ⟨c, a, b⟩ => ⟨c ^ δ, pow_ne_zero _ a, b ▸ KillingFormToSubmoduleCondition.matrixIdentity_71 D.isHomogeneousInProof c v⟩)
    (fun v _ ⟨c, a, b⟩ => by rw [b, affineHeightIdentity _ a, add_zero]) ⟨c, h, rfl⟩
def subalgebraMvPolynomial (G : ℕ) (H : subringInProof_4 M AlgebraicClosureCarrier) : Prop := H ∉ D.I ∧ ∃ e ≤ G, H.IsHomogeneous e
def MvPolynomialIsHomogeneousCondition_2 (G : ℕ) (Y : Set (SubmoduleSubringCarrier M)) : Prop := ∀ H, D.subalgebraMvPolynomial G H → ∃ x ∈ Y, eval x H ≠ 0
structure SubringLamCondition (k G : ℕ) : Prop where
  le : M + δ ≤ k
  cut : ∀ x : SubmoduleSubringCarrier M, (∀ P ∈ D.I, P.totalDegree ≤ k → eval x P = 0) → D.I ≤ colLeSpan AlgebraicClosureCarrier x
  adjoinLeSubmodule : ∀ x ∈ D.P 0, ∃ c : AlgebraicClosureCarrier, c • eNNRealIdentity D.F x ∈ D.P 0
  dense : D.MvPolynomialIsHomogeneousCondition_2 G (D.P G)
theorem SubringLamCondition.next {D : IsSymmSubCondition M κ δ} {k G l : ℕ} (o : D.SubringLamCondition k G) {x : SubmoduleSubringCarrier M} (h : x ∈ D.P (δ * l)) : ∃ c : AlgebraicClosureCarrier, c • eNNRealIdentity D.F x ∈ D.P l :=
  (o.adjoinLeSubmodule x (D.normLeSingle (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.submoduleInProof_173 (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def PrimrecConstCondition : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (x : Fin (M + 1) → L) (φ : L →ₐ[AlgebraicClosureCarrier] L)
  (V : Submodule AlgebraicClosureCarrier L), colLeSpan AlgebraicClosureCarrier x = D.I → adjoin AlgebraicClosureCarrier (Set.range x) = ⊤ → φ ∘ x = eNNRealIdentity D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over AlgebraicClosureCarrier O → O.valuation a ≤ valueGroupInProof O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span AlgebraicClosureCarrier (Set.range x)
def SubmoduleCondition (g : Matrix (Fin (M + 1)) (Fin (M + 1)) AlgebraicClosureCarrier) (U : ℝ) : Prop := ∀ x ∈ D.P 1, affineHeightImpl (g *ᵥ x) ≤ U
end IsSymmSubCondition
def DerivationSubringCondition (P : ∀ {M κ δ : ℕ}, IsSymmSubCondition M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : IsSymmSubCondition M κ δ) k G, D.SubringLamCondition k G → P D k G
def monotoneAffineHeight (G : ℕ → ℕ) (k : ℕ) : ℕ := T 12 (G (T 40 k))
def SubmoduleIsHomogeneousCondition : Prop := ∀ G : ℕ → ℕ, Monotone G → (∀ k, k ≤ G k) → ∀ M δ e n k₀, 2 ≤ δ → M + δ + e ≤ k₀ → T 9 ((monotoneAffineHeight G)^[M + 2] k₀) ≤ n →
  ProjectivizationRepTheory.KillingFormToSubmoduleCondition.MvPolynomialIsHomogeneousMemRepData (M := M) affineHeightImpl δ e n → ∃ (κ δ' k : ℕ) (D : IsSymmSubCondition M κ δ'), D.SubringLamCondition k (G k)
def TranscendentalSubmoduleCondition : Prop := DerivationSubringCondition fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def IsHomogeneousAdjoinCondition : Prop := DerivationSubringCondition fun {M _ _} D k _ => ∃ e ≤ T 20 k, ∃ Δ ∉ D.I, Δ.IsHomogeneous e ∧ ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L]
  (x : Fin (M + 1) → L) (a : L), colLeSpan AlgebraicClosureCarrier x = D.I → a ∈ adjoin AlgebraicClosureCarrier (Set.range x) →
  (∀ O : ValuationSubring L, Over AlgebraicClosureCarrier O → O.valuation a ≤ valueGroupInProof O x) → ∃ A : subringInProof_4 M AlgebraicClosureCarrier, A.IsHomogeneous (e + 1) ∧ aeval x Δ * a = aeval x A
def PtsTailGtCondition : Prop := DerivationSubringCondition fun {_ κ δ} _ k G => ∀ G', T 60 (k + G') ≤ G → ∃ (M' : ℕ) (D' : IsSymmSubCondition M' κ δ), D'.SubringLamCondition (T 60 k) G' ∧ D'.PrimrecConstCondition
def DetCondition_2 : Prop := DerivationSubringCondition fun {M κ δ} D k G => ∀ g (U : ℝ), D.PrimrecConstCondition → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.SubmoduleCondition g U →
  ∃ D' : IsSymmSubCondition M κ δ, D'.SubringLamCondition k G ∧ D'.PrimrecConstCondition ∧ D'.SubmoduleCondition 1 ((T 4 k : ℕ) * U)
def IsAlgClosedMvPolynomialCondition : Prop := DerivationSubringCondition fun D k G => (∃ U, D.SubmoduleCondition 1 U) ∧ ∀ u : ℕ, T 6 (k + u) ≤ G → ¬ D.SubmoduleCondition 1 u

structure LowGenExceptionalUncurryData {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → ℚ
  low : ∀ i, ProjectiveDynamics.varLocalHeight ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional G (b ∘ S)
  Ω : Type
  [detIdentity_2 : Field Ω]
  [charPIsLocalRing : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
  reg : ∀ a : Ω, IsAlgebraic ℚ a → a ∈ (⊥ : IntermediateField ℚ Ω)
  evalEqZero_3 : B.FamImpl j (β ∘ S) β
  I : Ideal (subringInProof_4 M Ω)
  hom : Hom I
  aMemIntermediateField : ∀ (L : Type) [Field L] [Algebra Ω L], (I.map (MvPolynomial.map (algebraMap Ω L))).IsPrime
  dim : Algebra.trdeg Ω (subringInProof_4 M Ω ⧸ I) = (κ + 1 : ℕ)
  f : Fin (M + 1) → (Fin (M + 1) → Fin (δ + 1)) → Fin s
  c : Fin (M + 1) → Fin (M + 1) → (Fin (M + 1) → Fin (t + 1)) → Fin s
  maps : ∀ P ∈ I, bind₁ (fun i => C.vEqZero (β ∘ f i)) P ∈ I
  submoduleFgSpanIffFgSpanFinset : ∀ i, X i ^ (t + δ) - ∑ l, C.vEqZero (β ∘ c i l) * C.vEqZero (β ∘ f l) ∈ I
  sp : ∃ a : AlgebraicClosureCarrier, a ≠ 0 ∧ ∀ i, C.vEqZero (fun μ => (b (f i μ) : AlgebraicClosureCarrier)) - MvPolynomial.C a * D.F i ∈ D.I ∧
    X i ^ (t + δ) - ∑ l, C.vEqZero (fun μ => (b (c i l μ) : AlgebraicClosureCarrier)) * C.vEqZero (fun μ => (b (f l μ) : AlgebraicClosureCarrier)) ∈ D.I
  e : Fin (κ + 1) ↪ Fin (M + 1)
  ind : ∀ P : subringInProof_4 κ AlgebraicClosureCarrier, rename e P ∈ D.I → P = 0
  Δ : subringInProof_4 M AlgebraicClosureCarrier
  off : D.subalgebraMvPolynomial k Δ
  pts : ∀ m, ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : CharZero L) (_ : Algebra Ω L) (x : Fin m → Fin (M + 1) → L), AlgebraicIndependentIntermediate I κ x ∧
    (∀ i, x i (e 0) = 1) ∧ IsTranscendenceBasis Ω (fun p : Fin m × Fin κ => x p.1 (e p.2.succ)) ∧
    (∀ i l, AlgOfSize j (Sum.elim (algebraMap Ω L ∘ β ∘ S) fun p : Fin κ => x i (e p.succ)) (x i l)) ∧
    ∀ z : Fin m → SubmoduleSubringCarrier M, (∀ i, D.I ≤ colLeSpan AlgebraicClosureCarrier (z i) ∧ z i (e 0) = 1 ∧ eval (z i) Δ ≠ 0) →
      Specialises (Sum.elim (algebraMap Ω L ∘ β) x.uncurry) (Sum.elim (fun i => (b i : AlgebraicClosureCarrier)) z.uncurry)
attribute [instance] LowGenExceptionalUncurryData.detIdentity_2 LowGenExceptionalUncurryData.charPIsLocalRing
def AlgebraicNumbersIsAlgebraicCondition : Prop := DerivationSubringCondition fun D k G => T 40 k ≤ G → ∀ (U : ℝ) (G₀ : ℕ → ℕ), 1 ≤ U → D.SubmoduleCondition 1 U → Monotone G₀ → (∀ x, T 60 x ≤ G₀ x) →
  ∃ j, T 40 k ≤ j ∧ j ≤ G₀^[T 42 k] k ∧ Nonempty (LowGenExceptionalUncurryData D (T 40 k) j (G₀ j) U)
def CharZeroFamCondition_3 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : FamImpl ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → subringInProof_4 Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : InrInlCondition_2 Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DerivationIsTranscendenceBasisDual ℚ D y →
    AlgebraicIndependentIntermediate Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      CoeffEvalCondition D (η * (C.map (algebraMap Ω L) *ᵥ evalEqSum (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valueGroupInProof O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, valueGroupInProof O ((eNNRealIdentity Φ.F)^[ν] (x i)) ^ w a
structure polynomialInProof_3 {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (j m G : ℕ) (Θ : ℝ) where
  A : InrInlCondition_2 D.I
  le : A.e + A.r 0 + A.r 1 ≤ j
  C : ∀ a, Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) AlgebraicClosureCarrier
  det : ∀ a, (C a).det ≠ 0
  TwoFamGenSymData : ∀ l, (Fin l → SubmoduleSubringCarrier M) → Prop
  nil : TwoFamGenSymData 0 Fin.elim0
  smul : ∀ l x (c : Fin l → AlgebraicClosureCarrier), (∀ i, c i ≠ 0) → TwoFamGenSymData l x → TwoFamGenSymData l fun i => c i • x i
  snoc : ∀ l < m, ∀ x, TwoFamGenSymData l x → ∃ H, D.subalgebraMvPolynomial G H ∧ ∀ z ∈ D.P G, eval z H ≠ 0 → TwoFamGenSymData (l + 1) (Fin.snoc x z)
  ht : ∀ x, TwoFamGenSymData m x → ∀ a, affineHeightImpl (C a *ᵥ evalEqSum (A.P a) x) ≤ Θ
def subIff : Prop := DerivationSubringCondition fun D k G => ∀ (k' j m G₀ : ℕ) (U : ℝ), k ≤ k' → k' ≤ j → T 50 j ≤ m → W (W m) ≤ G₀ → W (W (W m)) ≤ G → 1 ≤ U → D.SubmoduleCondition 1 U →
  LowGenExceptionalUncurryData D k' j G₀ U → Nonempty (polynomialInProof_3 D (T 50 j) m (W (W (W m))) ((T 4 k' : ℕ) * U + (W (W m) : ℕ)))
def CardFiniteDimensionalCondition : Prop := ∀ (r m : ℕ) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) AlgebraicClosureCarrier) (w : Fin m → Fin 2 × Fin r → Fin r → AlgebraicClosureCarrier)
  (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ), C.det ≠ 0 → (∀ l h, (of fun i => w l (h, i)).det ≠ 0 ∧ (of fun i => w l (π l (h, i))).det ≠ 0) →
  0 ≤ Θ → (∀ i : Fin m → Fin 2 × Fin r, affineHeightImpl (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) →
  ∑ l, affineHeightImpl ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r)
def addSubgroupInProof_2 {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : InrInlCondition_2 D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) AlgebraicClosureCarrier)
  (Y : Finset (SubmoduleSubringCarrier M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.MvPolynomialIsHomogeneousCondition_2 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ colLeSpan AlgebraicClosureCarrier x ∧
    ∀ a, ∀ z ∈ ({x, eNNRealIdentity D.F x} : Set (SubmoduleSubringCarrier M)), affineHeightImpl (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def InrInlCondition : Prop := DerivationSubringCondition fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → polynomialInProof_3 D j m G' Θ →
  addSubgroupInProof_2 D j ((T 20 j : ℕ) * (Θ / m + 1))
def SubfieldAddSubmonoidCondition : Prop := DerivationSubringCondition fun D k _ => ∀ j (ε : ℝ), k ≤ j → 1 ≤ ε → D.PrimrecConstCondition → addSubgroupInProof_2 D j ε → ∃ g, g.det ≠ 0 ∧ D.SubmoduleCondition g ((T 40 j : ℕ) * ε)
def subMembership (k : ℕ) : ℕ := W^[T 110 k] k
def MvPolynomialMonicCondition_2 : Prop := ∀ M κ δ (D : IsSymmSubCondition M κ δ) k, ¬ D.SubringLamCondition k (subMembership k)
def DetConditionSubIffCondition_2 : Prop := PtsTailGtCondition → DetCondition_2 → IsAlgClosedMvPolynomialCondition → AlgebraicNumbersIsAlgebraicCondition → subIff → InrInlCondition → SubfieldAddSubmonoidCondition → MvPolynomialMonicCondition_2
def HImageDisjointAckConditionCondition : Prop := SubmoduleIsHomogeneousCondition → MvPolynomialMonicCondition_2 → Small

end
end SmallPointsDescent
