import P.TranscendenceValuations.ProjectiveEndomorphisms.AckSize
import P.TranscendenceValuations.AckermannDegreeBounds.UncurryTotalDegree
import P.TranscendenceValuations.ProjectiveEndomorphisms.ToSUncurry
import P.EffectiveVojtaInequality.VojtaBoundAssembly.PairMvPolynomialCondition
set_option autoImplicit false

namespace AckAddDivTheory
open MvPolynomial IntermediateField ValuationHeightToolkit FunctionFieldHeights Matrix UniformBoundedness EffectiveElimination Arithmetic.V.EffectiveForm NumberField SmallPointsDescent
open Fintype (card)
open Module (finrank)
noncomputable section
theorem _root_.SmallPointsDescent.submoduleInProof_25.ofRealIdentity_14 {M δ : ℕ} {g : SubmoduleSubringCarrier M → SubmoduleSubringCarrier M} {z : SubmoduleSubringCarrier M} (d : 2 ≤ δ) (h : SubmoduleSubringCarrier M → ℝ) (a : ∃ c : ℝ, ∀ n, h (g^[n] z) ≤ δ ^ n + c) :
    ∃ n, h z ≤ 2 ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 := ProjectivizationRepTheory.subringInProof_5.fixedFieldMemIcc d (a.imp fun c a n => by have := a n; push_cast; linarith)
abbrev CardFiniteDimensionalCondition : Prop := SmallPointsDescent.CardFiniteDimensionalCondition
abbrev IsCompactSpanBoundCondition : Prop := SmallPointsDescent.IsCompactSpanBoundCondition
class matrixInProof_40 where
  K : modularFormCard
  ω : ℝ
  one : 1 ≤ ω
abbrev NumberFieldFinrankCarrier [π : matrixInProof_40] : Type := π.K.F
def IntermediateFieldIsAlgClosed : Prop := ∀ (E₀ κ : Type) [Field E₀] [NumberField E₀] (j : E₀ →+* AlgebraicClosureCarrier) (K : modularFormCard) (x : κ → K.F) (g : ℕ) (H : ℝ), finrank ℚ E₀ ≤ g →
  ProjectiveDynamics.logNumberField E₀ ≤ g → 0 ≤ H → (∀ l, ProjectiveDynamics.varLocalHeight ![1, x l] ≤ H) → ∃ E : modularFormCard, (∀ a, j a ∈ E.F) ∧ (∀ l, (x l : AlgebraicClosureCarrier) ∈ E.F) ∧
    finrank ℚ E.F ≤ g * finrank ℚ K.F ∧ ProjectiveDynamics.logNumberField E.F ≤ finrank ℚ E.F * ((T 3 (finrank ℚ K.F) : ℕ) * (H + 1) + g)
def NumberFieldMvPolynomialCondition_31 : Prop := ∀ (E Λ B : Type) [Field E] [NumberField E] [Fintype Λ] [Fintype B] (n g : ℕ) (mu : Λ → E) (y : Fin n → E)
  (u : B → Fin n → MvPolynomial (Fin n ⊕ Λ) ℤ) (H Δ : ℝ) (N : ℕ), n + card Λ + card B ≤ g → finrank ℚ E ≤ g →
  ProjectiveDynamics.logNumberField E ≤ finrank ℚ E * Δ → 0 < N → N ≤ g → (∀ l, IsIntegral ℤ (N * mu l) ∧ ∀ v : InfinitePlace E, v (mu l) ≤ N) → (∀ β i, Bounded g (u β i)) → 0 ≤ H →
  (∀ i, ProjectiveDynamics.varLocalHeight ![1, y i] ≤ H) → ¬ Exceptional (T 20 g) y → ∀ (v : B → Fin n → E) (j : B → E), (∀ β i, v β i = aeval (Sum.elim y mu) (u β i)) →
  (∀ β, j β ≠ 0 ∧ j β = (of fun a i => aeval (Sum.elim y mu) (pderiv (.inl a) (u β i)) / v β i).det) →
    ∀ α β, sumIdentity_5 (fun p => Real.log (idealEqLog p)) j v α β ≤ finrank ℚ E * (H + Δ + (T 30 g : ℕ))
def AbelianHeightsImpl : Prop := ∃ e : ℕ → ℕ, (∀ g, e g ≤ T 9 g) ∧ Arithmetic.V.EffectiveLogDerivatives.MvPolynomialCardCondition_7 e e
def AffineHeightInlIdentityCondition : Prop := ∀ (L κ Λ ι 𝒜 : Type) [Field L] [IsAlgClosed L] [CharZero L] [Fintype κ] [Fintype Λ] [Finite ι] [Fintype 𝒜] (n g e : ℕ) D
  (w : κ → L) (S : Fin (n + 1) → κ) (lam : Λ → ℚ) (F : Option ι → MvPolynomial (κ ⊕ Λ) ℤ) (r l : 𝒜 → ℕ)
  (p : ∀ a, Fin (r a) → MvPolynomial (κ ⊕ Λ) ℤ) (q : MvPolynomial (κ ⊕ Λ) ℤ) (s : ∀ a, Fin (l a) → MvPolynomial κ ℤ),
  DerivationIsTranscendenceBasisDual ℚ D (w ∘ S) → B.FamImpl g (w ∘ S) w → card Λ + e + ∑ a, (r a + l a) ≤ g → 0 < e → (∀ a, Bounded g (F a)) → Bounded g q →
  (∀ a, (∀ i, Bounded g (p a i)) ∧ ∀ i, Bounded g (s a i)) → (∀ a, aeval (Sum.elim w fun l => (lam l : L)) (F a) = 0 ↔ a ≠ none) →
  aeval (Sum.elim w fun l => (lam l : L)) q ≠ 0 → (∀ a i, CoeffEvalCondition D (aeval (Sum.elim w fun l => (lam l : L)) (p a i) /
    aeval (Sum.elim w fun l => (lam l : L)) q) e (valueGroupInProof · fun k => aeval w (s a k))) →
  ∃ mu : Λ → AlgebraicClosureCarrier, (∀ x : κ → AlgebraicClosureCarrier, Specialises w x → ∀ a, aeval (Sum.elim x mu) (F (some a)) = 0) ∧
    ∀ (K : modularFormCard) (x : κ → K.F) (H : ℝ), finrank ℚ K.F ≤ g → 1 ≤ H → Specialises w x → ¬ Exceptional (W g) (x ∘ S) → (∀ l, ProjectiveDynamics.varLocalHeight ![1, x l] ≤ H) →
      aeval (Sum.elim (fun l => (x l : AlgebraicClosureCarrier)) mu) (F none) ≠ 0 ∧ ∀ a (β : Finset κ), (∀ O : ValuationSubring K.F, (∀ l ∈ β, x l ∈ O) →
        ∃ ξ : MvPolynomial κ ℤ, valueGroupInProof O (fun k => aeval x (s a k)) = O.valuation (aeval x ξ) ^ e) → e * affineHeightImpl (fun i => aeval (Sum.elim (fun l => (x l : AlgebraicClosureCarrier)) mu) (p a i)) ≤
          ProjectiveDynamics.varLocalHeight (fun k => aeval x (s a k)) + e * ((β.card + (T 4 (finrank ℚ K.F) : ℕ)) * H + (W g : ℕ))

def CharZeroFamCondition_3 : Prop := ∀ (Ω : Type) [Field Ω] [CharZero Ω] (Φ : S.FamImpl ℚ Ω) (t : ℕ) (G : Fin (Φ.M + 1) → Fin (Φ.M + 1) → subringInProof_4 Φ.M Ω),
  (∀ i, X i ^ (t + Φ.δ) - ∑ l, G i l * Φ.F l ∈ Φ.I ∧ ∀ l, (G i l).IsHomogeneous t) → ∃ (A : InrInlCondition_2 Φ.I) (w : Fin 2 → ℕ),
  (∀ a, w a ≤ (Φ.M + 1) * (t + Φ.δ + 3)) ∧ ∀ a m ν, ∃ C : Matrix (Fin m → Fin (A.r a)) (Fin m → Fin (A.r a)) Ω, C.det ≠ 0 ∧
    ∀ (L : Type) [Field L] [IsAlgClosed L] [Algebra Ω L] [CharZero L] n D (y : Fin (n + 1) → L) (x : Fin m → Fin (Φ.M + 1) → L), DerivationIsTranscendenceBasisDual ℚ D y →
    AlgebraicIndependentIntermediate Φ.I Φ.κ x → (∀ i, y i ∈ adjoin Ω (Set.range x.uncurry)) → ∃ η ∈ adjoin Ω (Set.range x.uncurry), η ≠ 0 ∧ ∀ J,
      CoeffEvalCondition D (η * (C.map (algebraMap Ω L) *ᵥ evalEqSum (A.P a) x) J) (Φ.δ ^ ν) fun O =>
        max 1 (valueGroupInProof O (algebraMap Ω L ∘ Φ.b)) ^ ((Φ.s + 1) * Φ.δ ^ ν) * ∏ i, valueGroupInProof O ((eNNRealIdentity Φ.F)^[ν] (x i)) ^ w a
variable [matrixInProof_40]
def submoduleInProof_25 {M : ℕ} (g : SubmoduleSubringCarrier M → SubmoduleSubringCarrier M) (δ l : ℕ) (z : SubmoduleSubringCarrier M) : Prop := ∃ c : ℝ, ∀ n, l * affineHeightImpl (g^[n] z) ≤ matrixInProof_40.ω * δ ^ n + c
namespace submoduleInProof_25
variable {M M' δ l l' : ℕ} {g : SubmoduleSubringCarrier M → SubmoduleSubringCarrier M} {g' : SubmoduleSubringCarrier M' → SubmoduleSubringCarrier M'} {z : SubmoduleSubringCarrier M}
theorem aevalIff : submoduleInProof_25 g δ 0 z := ⟨0, fun n => by simpa using mul_nonneg (zero_le_one.trans matrixInProof_40.one) (by positivity)⟩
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
    submoduleInProof_25 g δ 1 z → ∃ n, h z ≤ 2 * matrixInProof_40.ω ∨ h z + h (g (g^[n] z)) ≤ δ * h (g^[n] z) + 2 * matrixInProof_40.ω := fun ⟨c, a⟩ => by
  have p : 0 < matrixInProof_40.ω := one_pos.trans_le matrixInProof_40.one
  refine (SmallPointsDescent.submoduleInProof_25.ofRealIdentity_14 (g := g) d (fun v => h v / matrixInProof_40.ω) ⟨(c + C) / matrixInProof_40.ω, fun n => ?_⟩).imp fun n t => t.imp (div_le_iff₀ p).1 fun t => ?_
  · have := a n
    rw [add_div' _ _ _ p.ne']
    exact div_le_div_of_nonneg_right (by push_cast at this; linarith [b (g^[n] z)]) p.le
  rwa [← add_div, ← mul_div_assoc, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p] at t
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
def P (l : ℕ) : Set (SubmoduleSubringCarrier M) := {x | x ≠ 0 ∧ D.I ≤ colLeSpan AlgebraicClosureCarrier x ∧ (∀ j, ∃ q : NumberFieldFinrankCarrier, x j = q) ∧ submoduleInProof_25 (eNNRealIdentity D.F) δ l x}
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
  deg : finrank ℚ NumberFieldFinrankCarrier ≤ k
theorem SubringLamCondition.next {D : IsSymmSubCondition M κ δ} {k G l : ℕ} (o : D.SubringLamCondition k G) {x : SubmoduleSubringCarrier M} (h : x ∈ D.P (δ * l)) : ∃ c : AlgebraicClosureCarrier, c • eNNRealIdentity D.F x ∈ D.P l :=
  (o.adjoinLeSubmodule x (D.normLeSingle (Nat.zero_le _) h)).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1,
    D.submoduleInProof_173 (left_ne_zero_of_smul a.1) (h.2.2.2.next (two_pos.trans_le D.two))⟩
def PrimrecConstCondition : Prop := (∀ G ∈ D.I, G.IsHomogeneous 1 → G = 0) ∧ ∀ (L : Type) [Field L] [Algebra AlgebraicClosureCarrier L] (x : Fin (M + 1) → L) (φ : L →ₐ[AlgebraicClosureCarrier] L)
  (V : Submodule AlgebraicClosureCarrier L), colLeSpan AlgebraicClosureCarrier x = D.I → adjoin AlgebraicClosureCarrier (Set.range x) = ⊤ → φ ∘ x = eNNRealIdentity D.F x →
  (∀ a ∈ V, ∀ O : ValuationSubring L, Over AlgebraicClosureCarrier O → O.valuation a ≤ valueGroupInProof O x) → V.map φ.toLinearMap ≤ V ^ δ →
    V ≤ Submodule.span AlgebraicClosureCarrier (Set.range x)
def SubmoduleCondition (g : Matrix (Fin (M + 1)) (Fin (M + 1)) AlgebraicClosureCarrier) (U : ℝ) : Prop := ∀ x ∈ D.P 1, affineHeightImpl (g *ᵥ x) ≤ U
def ValuationSubmonoidCondition (D' : IsSymmSubCondition M κ δ) : Prop := ∃ (u : Matrix (Fin (M + 1)) (Fin (M + 1)) AlgebraicClosureCarrier) (c : AlgebraicClosureCarrier), (∀ i j, ∃ q : NumberFieldFinrankCarrier, u i j = q) ∧ u.det ≠ 0 ∧ c ≠ 0 ∧
  ∀ x : SubmoduleSubringCarrier M, (D'.I ≤ colLeSpan AlgebraicClosureCarrier (u *ᵥ x) ↔ D.I ≤ colLeSpan AlgebraicClosureCarrier x) ∧ (D.I ≤ colLeSpan AlgebraicClosureCarrier x → eNNRealIdentity D'.F (u *ᵥ x) = c • u *ᵥ eNNRealIdentity D.F x)
end IsSymmSubCondition
def DerivationSubringCondition (P : ∀ {M κ δ : ℕ}, IsSymmSubCondition M κ δ → ℕ → ℕ → Prop) : Prop := ∀ M κ δ (D : IsSymmSubCondition M κ δ) k G, D.SubringLamCondition k G → P D k G
def TranscendentalSubmoduleCondition : Prop := DerivationSubringCondition fun {M _ δ} D k _ => ∃ t ≤ T 6 k, ∃ G : Fin (M + 1) → Fin (M + 1) → subringInProof_4 M AlgebraicClosureCarrier, ∀ i,
  X i ^ (t + δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t
def DetCondition_2 : Prop := DerivationSubringCondition fun {M κ δ} D k G => ∀ g (U : ℝ), D.PrimrecConstCondition → k ≤ G → g.det ≠ 0 → 1 ≤ U → D.SubmoduleCondition g U →
  ∃ D' : IsSymmSubCondition M κ δ, D.ValuationSubmonoidCondition D' ∧ D'.SubringLamCondition k G ∧ D'.PrimrecConstCondition ∧ D'.SubmoduleCondition 1 ((T 4 k : ℕ) * U)
def IsAlgClosedMvPolynomialCondition : Prop := DerivationSubringCondition fun D k G => (∃ U, D.SubmoduleCondition 1 U) ∧ ∀ u : ℕ, T 12 (k + u) ≤ G → ¬ D.SubmoduleCondition 1 u

structure LowGenExceptionalUncurryData {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (k j G : ℕ) (U : ℝ) where
  (s t q : ℕ)
  le : s + t ≤ k
  b : Fin s → NumberFieldFinrankCarrier
  low : ∀ i, ProjectiveDynamics.varLocalHeight ![1, b i] ≤ k * U
  S : Fin q ↪ Fin s
  gen : ¬ Exceptional G (b ∘ S)
  Ω : Type
  [detIdentity_2 : Field Ω]
  [charPIsLocalRing : CharZero Ω]
  β : Fin s → Ω
  top : adjoin ℚ (Set.range β) = ⊤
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
  LowGenExceptionalUncurryData D k' j G₀ U → Nonempty (polynomialInProof_3 D (T 50 j) m (W (W (W m))) ((T 7 k' : ℕ) * U + (W (W m) : ℕ)))
def addSubgroupInProof_2 {M κ δ : ℕ} (D : IsSymmSubCondition M κ δ) (j : ℕ) (ε : ℝ) : Prop := ∃ (A : InrInlCondition_2 D.I) (B : ∀ a, Matrix (Fin (A.r a)) (Fin (A.r a)) AlgebraicClosureCarrier)
  (Y : Finset (SubmoduleSubringCarrier M)), A.e + A.r 0 + A.r 1 ≤ j ∧ Y.card ≤ T 14 j ∧ (∀ a, (B a).det ≠ 0) ∧ D.MvPolynomialIsHomogeneousCondition_2 (T 10 j) Y ∧ ∀ x ∈ Y, D.I ≤ colLeSpan AlgebraicClosureCarrier x ∧
    ∀ a, ∀ z ∈ ({x, eNNRealIdentity D.F x} : Set (SubmoduleSubringCarrier M)), affineHeightImpl (B a *ᵥ fun i => eval z (A.P a i)) ≤ ε
def InrInlCondition : Prop := DerivationSubringCondition fun D k G => ∀ j m G' (Θ : ℝ), k ≤ j → 0 < m → T 30 (j + m + G') ≤ G → 0 ≤ Θ → polynomialInProof_3 D j m G' Θ →
  addSubgroupInProof_2 D j ((T 20 j : ℕ) * (Θ / m + 1))
def SubfieldAddSubmonoidCondition : Prop := DerivationSubringCondition fun D k _ => ∀ j (ε : ℝ), k ≤ j → matrixInProof_40.ω ≤ ε → D.PrimrecConstCondition → addSubgroupInProof_2 D j ε → ∃ g, g.det ≠ 0 ∧ D.SubmoduleCondition g ((T 40 j : ℕ) * ε)
def MatrixCondition_3 : Prop := ∀ M κ δ (D : IsSymmSubCondition M κ δ) k, D.SubringLamCondition k (W (subMembership k)) → D.PrimrecConstCondition → ∃ D', D.ValuationSubmonoidCondition D' ∧ D'.SubringLamCondition k (W (subMembership k)) ∧ D'.SubmoduleCondition 1 ((subMembership k : ℕ) * matrixInProof_40.ω)
def DetConditionSubIffCondition : Prop := DetCondition_2 → IsAlgClosedMvPolynomialCondition → AlgebraicNumbersIsAlgebraicCondition → subIff → InrInlCondition → SubfieldAddSubmonoidCondition → MatrixCondition_3
def CharZeroIsAlgClosedCondition_11 : Prop := DerivationSubringCondition fun {M _ δ} D k G => T 40 k ≤ G → ∀ U : ℝ, 1 ≤ U → D.SubmoduleCondition 1 U → ∀ β ≤ k, ∃ (r : ℕ) (g : Y.distLeAdd NumberFieldFinrankCarrier M δ β r) (a : AlgebraicClosureCarrier), a ≠ 0 ∧
  g.size ≤ (T 50 k : ℕ) * U ∧ ∀ x : SubmoduleSubringCarrier M, (g.subringInProof_3 x ↔ ∀ P ∈ D.I, P.IsHomogeneous β → eval x P = 0) ∧
    (D.I ≤ colLeSpan AlgebraicClosureCarrier x → g.arithmeticActionImpl x = a • eNNRealIdentity D.F x)
end
def HImageDisjointAckConditionCondition : Prop := (∀ [matrixInProof_40], MatrixCondition_3 ∧ IsAlgClosedMvPolynomialCondition ∧ CharZeroIsAlgClosedCondition_11) → NumberFieldAddSubmonoidCondition
def MvPolynomialSubmonoidCondition : Prop := ∀ N δ e, 2 ≤ δ → ∀ (K : Type) [Field K] [NumberField K] (f : DynamicalSmallPoints.ProjectiveEndomorphism K N δ) (x : Fin (N + 1) → K),
  (∀ (G : MvPolynomial (Fin (N + 1)) K) e, G ≠ 0 → G.IsHomogeneous e → ∃ n, eval (f.arithmeticActionImpl^[n] x) G ≠ 0) →
  ∀ H : MvPolynomial (Fin (N + 1)) K, H ≠ 0 → H.IsHomogeneous e → ∃ n ≤ W (N + δ + e), eval (f.arithmeticActionImpl^[n] x) H ≠ 0
def GeneralPositionLangCondition : Prop := NumberFieldAddSubmonoidCondition → MvPolynomialSubmonoidCondition → LangImpl

end AckAddDivTheory
