import P.NumberFieldAbc.UniformEffectiveAlgebra.Coord

namespace Arithmetic.FixedDegree
open Fintype (card)
open SumAssocPolyTheory (ArithmeticFixedDegreeCarrier)

namespace CardCondition_27

theorem cardIdentity_105 (s r : ℕ) (φ : Type) [Fintype φ] :
    card (ArithmeticFixedDegreeCarrier s r φ) =
      (s + r) + (s + r) * s + 3 + (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) := by
  simp only [ArithmeticFixedDegreeCarrier, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  ring

theorem powBoundInProof_321 {s n : ℕ} (h : s ≤ n) : (s + 1) * (n ^ 2 + n) ≤ (n + 2) ^ 3 := by
  have h1 : (s + 1) * (n ^ 2 + n) ≤ (n + 1) * (n ^ 2 + n) :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ h)
  nlinarith [Nat.zero_le n]

theorem addLeMax_3 {s n : ℕ} (h : s ≤ n) : n + n * s + 3 ≤ (n + 2) ^ 3 := by
  have h1 : n * s ≤ n * n := Nat.mul_le_mul_left _ h
  nlinarith [Nat.zero_le n]

end CardCondition_27

theorem cardIdentityLeAddRight : CardCondition_27 := by
  intro s r φ _
  rw [CardCondition_27.cardIdentity_105]
  have hs : s ≤ s + r := Nat.le_add_right s r
  have h1 := CardCondition_27.powBoundInProof_321 (n := s + r) hs
  have h2 := CardCondition_27.addLeMax_3 (n := s + r) hs
  have h3 : (s + 1) * card φ * ((s + r) ^ 2 + (s + r)) ≤ card φ * (s + r + 2) ^ 3 := by
    calc (s + 1) * card φ * ((s + r) ^ 2 + (s + r))
        = card φ * ((s + 1) * ((s + r) ^ 2 + (s + r))) := by ring
      _ ≤ card φ * (s + r + 2) ^ 3 := Nat.mul_le_mul_left _ h1
  nlinarith

end Arithmetic.FixedDegree

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

theorem boundedDegreeMulLeMulRight : MvPolynomialBoundedDegreeCondition_9 := by
  intro hL σ ι _ F a N B b k ha hF
  have hpowImpl : ∀ i, Bounded (N * B) (F i ^ (N - k i)) := fun i =>
    (hL σ σ ((N - k i) * B) (N * B) (F i ^ (N - k i)) 0).1
      (Nat.mul_le_mul_right B (Nat.sub_le N (k i)))
      ((hL σ σ B 0 (F i) 0).2.2.2.2.2.2.2.1 (hF i) (N - k i))
  have hprodImpl : Bounded (card ι * (N * B)) (∏ i, F i ^ (N - k i)) := by
    have h := ((hL σ ι (N * B) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ
      (fun i => F i ^ (N - k i)) fun i _ => hpowImpl i).2
    simpa [Finset.card_univ] using h
  exact (hL σ σ b (card ι * (N * B)) a (∏ i, F i ^ (N - k i))).2.2.2.2.2.2.1 ha hprodImpl

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Fintype (card)

namespace CardConditionBoundedDegreeCondition

variable {σ : Type}

theorem boundedDegree (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P P).1 h hP

theorem boundedDegreeMvPolynomial_3 (hL : MvPolynomialBoundedDegreeCondition) (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g g 0 0).2.1

theorem boundedDegreeMvPolynomial (hL : MvPolynomialBoundedDegreeCondition) (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

theorem boundedDegreeMvPolynomial_2 (hL : MvPolynomialBoundedDegreeCondition) : Bounded 1 (1 : MvPolynomial σ ℤ) := by
  simpa using (hL σ σ 1 1 0 0).2.2.2.1 1 (by norm_num)

theorem boundedDegreeMvPolynomial_5 (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded g P)
    (i : σ) :
    Bounded (2 * g) (pderiv i P) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem boundedDegreeRename {τ : Type} (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P)
    (f : σ → τ) : Bounded g (rename f P) :=
  (hL σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem boundedDegreeCard (hL : MvPolynomialBoundedDegreeCondition) {n g : ℕ} (M : Matrix (Fin n) (Fin n) (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded g (M i j)) : Bounded (n * (g + n)) M.det := by
  simpa using (hL σ (Fin n) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem derivationFieldIdentity (hL : MvPolynomialBoundedDegreeCondition) {s r : ℕ} {φ γ : Type} (P : ShapeKindData s r φ) (j : ℕ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) :
    Bounded 1 (P.fieldIdentity (polyInProof_6 (γ := γ) (φ := φ)) j l k) := by
  unfold ShapeKindData.fieldIdentity
  split_ifs
  · exact boundedDegreeMvPolynomial hL _
  · exact boundedDegreeMvPolynomial_2 hL
  · exact boundedDegreeMvPolynomial_3 hL 1

theorem boundedDegreePoly_2 (hL : MvPolynomialBoundedDegreeCondition) {s r : ℕ} {φ γ : Type} (P : ShapeKindData s r φ) (j : ℕ) :
    Bounded ((s + r) * (1 + (s + r))) (polyInProof_7 (γ := γ) (φ := φ) P j) :=
  boundedDegreeCard hL _ fun _ _ => derivationFieldIdentity hL P j _ _

theorem boundedDegree_82 (hL : MvPolynomialBoundedDegreeCondition) {s r g : ℕ} {φ : Type} (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r)
    (h : 𝓛.CardNatAbsCondition g) : Bounded (r * (2 * g + r)) (matrixMvPolynomial_7 (φ := φ) 𝓛) := by
  unfold matrixMvPolynomial_7 matrixDependent
  refine boundedDegreeRename hL (boundedDegreeCard hL _ fun i j => ?_) _
  exact boundedDegreeMvPolynomial_5 hL (boundedDegreeRename hL (h.2.2 i) _) _

end CardConditionBoundedDegreeCondition

open CardConditionBoundedDegreeCondition in
theorem hsizeBoundedDegree : CardConditionBoundedDegreeCondition := by
  intro hL s r D W T θ e t g φ _ P 𝓛 hS i
  obtain ⟨-, hsize, hg⟩ := hS
  have hsr : s + r ≤ g := by omega
  have h1 : 1 ≤ 3 * (g + 2) ^ 2 := by nlinarith
  rcases i with l | a | u | j | q | u
  · exact boundedDegree hL h1 (boundedDegreeMvPolynomial hL _)
  · exact boundedDegree hL h1 (boundedDegreeMvPolynomial hL _)
  · exact boundedDegree hL h1 (by simpa [polyInProof_4, size] using boundedDegreeMvPolynomial hL _)
  · refine boundedDegree hL ?_ (boundedDegreePoly_2 hL P j)
    nlinarith
  · refine boundedDegree hL h1 ?_
    show Bounded 1 (polyInProof_3 _ _ _)
    simpa [polyInProof_3] using boundedDegreeMvPolynomial hL _
  · refine boundedDegree hL ?_ (boundedDegree_82 hL 𝓛 hsize)
    have hr : r ≤ g := by omega
    nlinarith

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory
open Fintype (card)

namespace CardConditionBoundedDegreeCondition_8

theorem cardLePow_47 {s r : ℕ} {φ : Type} [Fintype φ] {g : ℕ} (hsr : s + r ≤ g)
    (hφ : card φ ≤ g) : card (ArithmeticFixedDegreeCarrier_2 s r φ) ≤ (g + 2) ^ 3 := by
  simp only [ArithmeticFixedDegreeCarrier_2, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  have h1 : (s + 1) * card φ * (s + r) ≤ (g + 1) * g * g :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hφ) hsr
  nlinarith

theorem boundedDegree_66 (hL : MvPolynomialBoundedDegreeCondition) (hF : MvPolynomialBoundedDegreeCondition_9) (hU : CardConditionBoundedDegreeCondition)
    {s r D W T θ e t g : ℕ} {φ : Type} [Fintype φ] {P : ShapeKindData s r φ} {𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r}
    (hP : CardCondition_19 D W T θ e t g P 𝓛) (k : ArithmeticFixedDegreeCarrier_2 s r φ → ℕ) (a : Poly 𝓛.γ s r φ) (b : ℕ)
    (ha : Bounded b a) : Bounded (b + 9 * (g + 2) ^ 7) (basicOpenEqPresheaf P 𝓛 g k a) := by
  have hc : card (ArithmeticFixedDegreeCarrier_2 s r φ) ≤ (g + 2) ^ 3 :=
    cardLePow_47 (by have := hP.2.2; omega) (by have := hP.2.2; omega)
  have h := hF hL _ _ (polyInProof_4 P 𝓛) a (kindInProof g) (3 * (g + 2) ^ 2) b k ha
    (hU hL s r D W T θ e t g φ P 𝓛 hP)
  refine (hL _ Empty _ _ _ 0).1 ?_ h
  have : card (ArithmeticFixedDegreeCarrier_2 s r φ) * (kindInProof g * (3 * (g + 2) ^ 2)) ≤
      (g + 2) ^ 3 * (kindInProof g * (3 * (g + 2) ^ 2)) := Nat.mul_le_mul_right _ hc
  have e7Impl : (g + 2) ^ 3 * (kindInProof g * (3 * (g + 2) ^ 2)) = 9 * (g + 2) ^ 7 := by
    simp only [kindInProof]; ring
  omega

theorem powBoundInProof_872 (g : ℕ) : 10 * (g + 2) ^ 7 ≤ (g + 2) ^ 20 := by
  have h2 : 2 ^ 13 ≤ (g + 2) ^ 13 := Nat.pow_le_pow_left (by omega) 13
  have : (g + 2) ^ 20 = (g + 2) ^ 13 * (g + 2) ^ 7 := by ring
  rw [this]
  exact Nat.mul_le_mul_right _ (by omega)

end CardConditionBoundedDegreeCondition_8

open CardConditionBoundedDegreeCondition_8 in
theorem powLePowRightPowBound : CardConditionBoundedDegreeCondition_8 := by
  intro hL hF hU s r D W T θ e t g φ _ P 𝓛 hP
  have h4 : (g + 2) ^ 4 ≤ (g + 2) ^ 7 := Nat.pow_le_pow_right (by omega) (by omega)
  have h10Impl := powBoundInProof_872 g
  refine ⟨?_, fun k a ha => ?_⟩
  · have h1 : Bounded 0 (1 : Poly 𝓛.γ s r φ) := by
      have := (hL (𝓛.γ ⊕ ArithmeticFixedDegreeCarrier s r φ) Empty 0 0 0 0).2.2.2.1 1 (by simp)
      simpa using this
    have h := boundedDegree_66 hL hF hU hP (fun _ => 0) 1 0 h1
    have hd : basicOpenEqPresheaf P 𝓛 g (fun _ => 0) 1 = polynomialMvPolynomial_5 P 𝓛 g := by
      simp [basicOpenEqPresheaf, polynomialMvPolynomial_5]
    rw [hd] at h
    exact (hL _ Empty _ _ _ 0).1 (by omega) h
  · have h := boundedDegree_66 hL hF hU hP k a _ ha
    exact (hL _ Empty _ _ _ 0).1 (by omega) h

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

namespace CardConditionBoundedDegreeCondition_4

variable {σ : Type}

private lemma mono (hL : MvPolynomialBoundedDegreeCondition) {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P P).1 h hP

private lemma boundedDegreeMvPolynomial_50 (hL : MvPolynomialBoundedDegreeCondition) (i : σ) : Bounded 1 (X i : MvPolynomial σ ℤ) :=
  (hL σ σ 0 0 0 0).2.2.1 i

private lemma boundedDegreeMvPolynomial_61 (hL : MvPolynomialBoundedDegreeCondition) (g : ℕ) : Bounded g (0 : MvPolynomial σ ℤ) :=
  (hL σ σ g 0 0 0).2.1

private lemma boundedDegreeMvPolynomial_63 (hL : MvPolynomialBoundedDegreeCondition) (g : ℕ) : Bounded g (1 : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private lemma boundedDegreeMvPolynomial_52 (hL : MvPolynomialBoundedDegreeCondition) (i : σ) (k : ℕ) :
    Bounded k ((X i : MvPolynomial σ ℤ) ^ k) := by
  simpa using (hL σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (boundedDegreeMvPolynomial_50 hL i) k

private lemma boundedDegreeMvPolynomial_56 (hL : MvPolynomialBoundedDegreeCondition) (i i' : σ) (k : ℕ) :
    Bounded (1 + k) ((X i : MvPolynomial σ ℤ) * X i' ^ k) :=
  (hL σ σ 1 k (X i) (X i' ^ k)).2.2.2.2.2.2.1 (boundedDegreeMvPolynomial_50 hL i) (boundedDegreeMvPolynomial_52 hL i' k)

end CardConditionBoundedDegreeCondition_4

open CardConditionBoundedDegreeCondition_4 in
theorem shapeNatAbs : CardConditionBoundedDegreeCondition_4 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 h
  obtain ⟨hN, -, hg⟩ := h
  have hW : ∀ f l, ((P.shape f).e l).natAbs ≤ g := fun f l =>
    ((hN.2.2.2.1 f).1 l).trans (by omega)
  have h4 : g + 2 ≤ (g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hX : ∀ i, Bounded ((g + 2) ^ 4) (X i : Poly 𝓛.γ s r φ) := fun i =>
    mono hL (by omega) (boundedDegreeMvPolynomial_50 hL i)
  have h0 : Bounded ((g + 2) ^ 4) (0 : Poly 𝓛.γ s r φ) := boundedDegreeMvPolynomial_61 hL _
  refine ⟨fun l => hX _, fun l k => hX _, fun a => hX _, fun a => ?_, fun j f q => ?_,
    fun j f i => ?_, fun f l => ?_, fun f l => ?_, fun f => ?_⟩
  · unfold size
    split_ifs
    · exact hX _
    · exact boundedDegreeMvPolynomial_63 hL _
  · unfold polyInProof_3
    split_ifs
    · exact hX _
    · exact h0
  · unfold polyInProof_2
    split_ifs
    · exact hX _
    · exact h0
  · unfold polyInProof_9 coordImpl valuationIdentity_2
    have := hW f l
    exact mono hL (by omega) (boundedDegreeMvPolynomial_56 hL _ _ _)
  · unfold polyInProof_11 valuationIdentity_2
    have := hW f l
    exact mono hL (by split_ifs <;> omega) (boundedDegreeMvPolynomial_52 hL _ _)
  · unfold polyInProof_8 coordImpl
    exact mono hL (by split_ifs <;> omega) (boundedDegreeMvPolynomial_52 hL _ _)

end Arithmetic.FixedDegree

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm SumAssocPolyTheory

private theorem boundedDegree (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ}
    (h : g ≤ g') (hP : Bounded g P) : Bounded g' P :=
  (hL σ σ g g' P P).1 h hP

private theorem boundedDegreeMvPolynomial_2 (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {P : MvPolynomial σ ℤ}
    (h : (∃ i, P = X i) ∨ P = 1 ∨ P = 0) : Bounded 1 P := by
  obtain ⟨-, hz, hX, hC, -⟩ := hL σ σ 1 1 P P
  rcases h with ⟨i, rfl⟩ | rfl | rfl
  · exact hX i
  · simpa using hC 1 (by norm_num)
  · exact hz

private theorem boundedDegreeMvPolynomial_19 (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ g) : Bounded g (m : MvPolynomial σ ℤ) := by
  have h := (hL σ σ g g 0 0).2.2.2.1 m hm
  rwa [← map_intCast (C : ℤ →+* MvPolynomial σ ℤ), Int.cast_id]

private theorem boundedDegree_5 (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) : Bounded g (-P) :=
  (hL σ σ g g P P).2.2.2.2.1 hP

private theorem boundedDegree_6 (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded g P) (hQ : Bounded g Q) : Bounded (g + 1) (P + Q) :=
  (hL σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem boundedDegree_3 (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : Bounded g P) (hQ : Bounded g' Q) : Bounded (g + g') (P * Q) :=
  (hL σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem boundedDegree_4 (hL : MvPolynomialBoundedDegreeCondition) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded g P) (k : ℕ) : Bounded (k * g) (P ^ k) :=
  (hL σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem boundedDegreeMembership_5 (hL : MvPolynomialBoundedDegreeCondition) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (hf : ∀ i ∈ s, Bounded g (f i)) :
    Bounded (g + s.card) (∑ i ∈ s, f i) ∧ Bounded (s.card * g) (∏ i ∈ s, f i) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h s f hf

private theorem boundedDegreeCard (hL : MvPolynomialBoundedDegreeCondition) {σ τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (hM : ∀ i j, Bounded g (M i j)) :
    Bounded (Fintype.card τ * (g + Fintype.card τ)) M.det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hL σ τ g g 0 0
  exact h M hM

variable {s r : ℕ} {φ : Type}

private theorem boundedDegreePoly_3 (hL : MvPolynomialBoundedDegreeCondition) {γ : Type} (j : Fin (s + 1)) (f : φ)
    (q : Fin (s + r) × Fin (s + r)) : Bounded 1 (polyInProof_3 (γ := γ) j f q) := by
  apply boundedDegreeMvPolynomial_2 hL
  unfold polyInProof_3
  split_ifs
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inr rfl)

private theorem boundedDegreeCard_3 (hL : MvPolynomialBoundedDegreeCondition) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (j : Fin (s + 1))
    (f : φ) (k i : Fin (s + r)) :
    Bounded ((s + r) * (1 + (s + r))) ((matrixPoly_2 (φ := φ) 𝓛 j f).adjugate k i) := by
  rw [Matrix.adjugate_apply]
  have h := boundedDegreeCard hL (g := 1) ((matrixPoly_2 (φ := φ) 𝓛 j f).updateRow i (Pi.single k 1))
    (fun a b => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · apply boundedDegreeMvPolynomial_2 hL
        rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · exact boundedDegreePoly_3 hL j f (a, b))
  simpa using h

private theorem boundedDegreeMatrixPoly_2 (hL : MvPolynomialBoundedDegreeCondition) {g : ℕ} (P : ShapeKindData s r φ)
    (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin s) r) (hσ : ∀ (j : ℕ) k, P.σ j k ≤ g) (j : Fin (s + 1)) (f : φ)
    (l : Fin s ⊕ Fin r) (k : Fin (s + r)) : Bounded (g + 2) (matrixPoly P 𝓛 j f l k) := by
  have hu : Bounded 1 (valuationIdentity_2 (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) :=
    boundedDegreeMvPolynomial_2 hL (Or.inl ⟨_, rfl⟩)
  have hvImpl : Bounded 1 (size (γ := 𝓛.γ) (s := s) (r := r) (φ := φ) (P.shape f).real) := by
    apply boundedDegreeMvPolynomial_2 hL
    unfold size
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
  have hF : Bounded 1 (P.fieldIdentity (polyInProof_6 (γ := 𝓛.γ)) j l k) := by
    apply boundedDegreeMvPolynomial_2 hL
    unfold ShapeKindData.fieldIdentity
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have h := boundedDegree_3 hL (boundedDegree_3 hL hu (boundedDegree_4 hL hvImpl (P.σ j k))) hF
  refine boundedDegree hL ?_ h
  have := hσ j k
  omega

theorem boundedDegreeMatrixPoly : CardConditionBoundedDegreeCondition_2 := by
  intro hL s r D W T θ e t g φ _ _ P 𝓛 hS j f l i
  obtain ⟨hN, -, hg⟩ := hS
  obtain ⟨-, -, -, hShape, hShape_4, -⟩ := hN
  have hσ : ∀ (j : ℕ) k, P.σ j k ≤ g := fun j k => (hShape_4 j).2 k
  have hng : s + r ≤ g := by omega
  have hA : Bounded (g + 2 + (s + r) * (1 + (s + r)) + (s + r))
      ((matrixPoly P 𝓛 j f * (matrixPoly_2 𝓛 j f).adjugate) l i) := by
    rw [Matrix.mul_apply]
    have h := (boundedDegreeMembership_5 hL Finset.univ _ (fun k _ =>
      boundedDegree_3 hL (boundedDegreeMatrixPoly_2 hL P 𝓛 hσ j f l k) (boundedDegreeCard_3 hL 𝓛 j f k i))).1
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have he : Bounded g (((P.shape f).e l : ℤ) : Poly 𝓛.γ s r φ) := by
    apply boundedDegreeMvPolynomial_19 hL
    have h1 := (hShape f).1 l
    have h2 : W < 2 ^ g := lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self)
    omega
  have hy : Bounded 1 (polyInProof_2 (γ := 𝓛.γ) P j f i) := by
    apply boundedDegreeMvPolynomial_2 hL
    unfold polyInProof_2
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hd : Bounded ((s + r) * 1) (∏ i' : Fin (s + r), polyInProof_3 (γ := 𝓛.γ) j f (i', i')) := by
    have h := (boundedDegreeMembership_5 hL Finset.univ _ (fun i' _ =>
      boundedDegreePoly_3 (γ := 𝓛.γ) (r := r) (φ := φ) hL j f (i', i'))).2
    simpa [Finset.card_univ, Fintype.card_fin] using h
  have hB := boundedDegree_3 hL (boundedDegree_3 hL he hy) hd
  have hB' : Bounded (g + 2 + (s + r) * (1 + (s + r)) + (s + r)) _ := boundedDegree hL (by omega) hB
  have hsub := boundedDegree_6 hL hA (boundedDegree_5 hL hB')
  rw [← sub_eq_add_neg] at hsub
  refine boundedDegree hL ?_ hsub
  have h1 : (s + r) * (1 + (s + r)) ≤ g * (1 + g) := Nat.mul_le_mul hng (by omega)
  have h2 : (g + 2) ^ 2 ≤ (g + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end Arithmetic.FixedDegree

end
