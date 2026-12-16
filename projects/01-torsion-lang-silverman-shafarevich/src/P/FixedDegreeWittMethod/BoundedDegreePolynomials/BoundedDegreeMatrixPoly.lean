import P.FixedDegreeWittMethod.BoundedDegreePolynomials.CardConditionEvalCondition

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
