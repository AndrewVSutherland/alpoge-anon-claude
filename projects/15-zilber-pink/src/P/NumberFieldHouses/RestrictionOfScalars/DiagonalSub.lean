import P.NumberFieldHouses.RestrictionOfScalars.NumberFieldBasisCondition2

open scoped Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm.PairSubCondition
open ArithmeticProofFramework Matrix

variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def matrixInProof_108 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def DerivationIntermediateFieldCondition (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem addBound_21 {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticActionIdentity_5]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem matrixLeS {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actIdentity]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem oneKroneckerOneSubmoduleSystem [DecidableEq n] (X : M.Sub (ι × n)) : DerivationIntermediateFieldCondition X 1 := by
  rw [DerivationIntermediateFieldCondition, one_kronecker_one, SubmoduleSystem.Sub.matrixEqS]

theorem DerivationIntermediateFieldCondition.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerivationIntermediateFieldCondition X T) (h' : DerivationIntermediateFieldCondition X T') :
    DerivationIntermediateFieldCondition X (T + T') := by
  rw [DerivationIntermediateFieldCondition, kronecker_add]
  exact (addBound_21 _ _ X).trans (sup_le h h')

theorem DerivationIntermediateFieldCondition.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : DerivationIntermediateFieldCondition X T) (s : K) : DerivationIntermediateFieldCondition X (s • T) := by
  rw [DerivationIntermediateFieldCondition, kronecker_smul]
  exact (matrixLeS s _ X).trans h

theorem matrixIdentity_697 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem DerivationIntermediateFieldCondition.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : DerivationIntermediateFieldCondition X T) (h' : DerivationIntermediateFieldCondition X T') :
    DerivationIntermediateFieldCondition X (T * T') := by
  rw [DerivationIntermediateFieldCondition, matrixIdentity_697, ← SubmoduleSystem.Sub.hIdentity]
  exact (SubmoduleSystem.Sub.monoIdentity _ h').trans h

section EndSubmoduleCondition
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem matrixEqDiagonal_2 [DecidableEq n] : V * (1 : Matrix n n K) = diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem mulEqDiagonal_11 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem addEqDiagonal {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem mulEqDiagonal_12 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end EndSubmoduleCondition

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem isIntegralDistinct_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerivationIntermediateFieldCondition X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, DerivationIntermediateFieldCondition X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k => (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, DerivationIntermediateFieldCondition X D ∧ V * D = diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, oneKroneckerOneSubmoduleSystem X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, hVD⟩ := ih
      have h1 := addEqDiagonal V (hχ (c i j)) (mulEqDiagonal_12 V (-χ j (c i j)) (matrixEqDiagonal_2 V))
      have h2 := mulEqDiagonal_11 V (mulEqDiagonal_12 V (χ i (c i j) - χ j (c i j))⁻¹ h1) hVD
      refine ⟨_, (((hX _).add ((oneKroneckerOneSubmoduleSystem X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, hVD⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, hVD.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have hNeInProof := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ hNeInProof
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem arithmeticActionIdentity_96 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arithmeticAction M.W (matrixInProof_108 ι (V i)) x k := by
  simp only [arithmeticActionEqSum, kroneckerMap_apply, matrixInProof_108, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem matrixIdentity_723 (s : K) (v : n → K) : matrixInProof_108 ι (fun l => s * v l) = s • matrixInProof_108 ι v := by
  ext k p
  simp only [matrixInProof_108, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrixEqSubmoduleSystem_3 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerivationIntermediateFieldCondition X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = SubmoduleSystem.Sub.pi fun i => X.map (matrixInProof_108 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine SubmoduleSystem.Sub.submoduleSystemIff.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (arithmeticActionIdentity_96 V x k i).symm
  · intro z hz
    have hz' := fun i => SubmoduleSystem.Sub.submoduleSystemIff.1 hz i
    choose y hy hyz using hz'
    choose D hD hVD using isIntegralDistinct_3 ρ V χ c X hX hχ hc
    refine ⟨∑ i, arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i)) (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arithmeticAction M.W (matrixInProof_108 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l => (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← arithmeticActionIdentity, ← matrixIdentity_697, hVD i, arithmeticActionIdentity_96, row, matrixIdentity_723, actIdentity, Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem matrixIdentity_309 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, DerivationIntermediateFieldCondition X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V) (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, FiniteMassSubmoduleSystem.rank (X.map (matrixInProof_108 ι (V i))) := by
  rw [matrixEqSubmoduleSystem_3 ρ V χ c X hX hχ hc, FiniteMassSubmoduleSystem.submoduleSystemEqSum]

theorem matrixBound_74 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0) (modInProof : DerivationIntermediateFieldCondition X A) :
    FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤ FiniteMassSubmoduleSystem.rank X := by
  have h := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ SubmoduleSystem.Sub.comap ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf modInProof (SubmoduleSystem.Sub.comapSubmoduleIff.1 ?_)
    rw [SubmoduleSystem.Sub.hIdentity, ← matrixIdentity_697, hA, kronecker_zero, SubmoduleSystem.Sub.matrixEqBot]
  linarith [FiniteMassSubmoduleSystem.strictMono_rank.monotone hle]

theorem matrixBound_64 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K} (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ FiniteMassSubmoduleSystem.rank (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrixIdentity_697, ← SubmoduleSystem.Sub.hIdentity]
  exact FiniteMassSubmoduleSystem.subBound_3 _ _

end Arithmetic.AllDegreesForm.PairSubCondition
