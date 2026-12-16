import P.SiegelSubdomainBounds.SymplecticEmbeddingZilberPink.LowOnePoint

set_option autoImplicit false
noncomputable section
namespace SymplecticEmbeddingZilberPink.matrixInProof_7
open Matrix Complex SymplecticEmbeddingZilberPink.B
open SiegelModularVarieties (matrixSymplecticGroup pNeEval OfRealFromRowsCondition)
open PureShimura (LieLattice ad isKillingDistinct pts hermitianDomain complexDimension ArithmeticActionCondition_2 DimCondition)

section
variable {n : ℕ} (L : LieLattice n) (J₀ : Fin n → ℝ)

lemma arithmeticActionIdentity (γ δ : GL (Fin n) ℤ) : PureShimura.arithmeticAction (γ * δ) = PureShimura.arithmeticAction γ ∘ PureShimura.arithmeticAction δ :=
  funext fun x => (congrArg (· *ᵥ x) (idealIdentityIdentity_2 γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma arithmeticActionEqEval : PureShimura.arithmeticAction (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) idealIdentityEqOne).trans (one_mulVec x)

def submoduleMembership_2 : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | ArithmeticActionCondition_2 L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [arithmeticActionEqEval, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [arithmeticActionIdentity, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval, Set.image_id]⟩

theorem instConjActToConjAct : DimCondition L J₀ (submoduleMembership_2 L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def isSl2TripleInProof : LieLattice 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma singleIdentity_3 {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad isSl2TripleInProof R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, isSl2TripleInProof, Fin.sum_univ_three, mul_comm]

lemma castFinCasesEq : isKillingDistinct isSl2TripleInProof ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : isKillingDistinct isSl2TripleInProof ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show isKillingDistinct isSl2TripleInProof ℝ = (isKillingDistinct isSl2TripleInProof ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma singleIdentityFinCasesEq : ad isSl2TripleInProof ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [singleIdentity_3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem zModIff : J₀ ∈ pts isSl2TripleInProof := by
  refine ⟨?_, ?_⟩
  · rw [singleIdentityFinCasesEq, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(isKillingDistinct isSl2TripleInProof ℝ * (1 + (2 : ℝ) • ad isSl2TripleInProof ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [singleIdentityFinCasesEq, castFinCasesEq, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem addEqSub : complexDimension isSl2TripleInProof J₀ = 1 := by
  have a := rank_le_width (ad isSl2TripleInProof ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad isSl2TripleInProof ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [singleIdentityFinCasesEq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad isSl2TripleInProof ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [complexDimension]
  omega

def comapInProof_2 : Fin 3 → matrixSymplecticGroup 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def valuationIdentity_6 : UniformlyEncardCondition isSl2TripleInProof J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (comapInProof_2 i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, comapInProof_2] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, comapInProof_2 i * comapInProof_2 j - comapInProof_2 j * comapInProof_2 i = ∑ k, isSl2TripleInProof.c i k j • comapInProof_2 k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  hAddEqZero_3 i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [comapInProof_2, J, mul_apply]
  evalEqZero_14 k := k.elim0
  cenImpl k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  ofRealIdentity := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [comapInProof_2, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma nsmulAddAddZero (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma xIdentity_71 : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma mulIdentity_1522 (t : R) (x : Fin 3 → R) : U t * ad isSl2TripleInProof R x = ad isSl2TripleInProof R (U t *ᵥ x) * U t := by
  rw [singleIdentity_3, singleIdentity_3]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma ptsMembership_7 (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ pts isSl2TripleInProof) : U t *ᵥ x ∈ pts isSl2TripleInProof := by
  have a : U t * U (-t) = 1 := by rw [nsmulAddAddZero, add_neg_cancel, xIdentity_71]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [nsmulAddAddZero, neg_add_cancel, xIdentity_71]⟩
  have s : ∀ k : ℕ, U t * ad isSl2TripleInProof ℝ x ^ k = ad isSl2TripleInProof ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (mulIdentity_1522 t x) k
  have k : star (U t) * isKillingDistinct isSl2TripleInProof ℝ * U t = isKillingDistinct isSl2TripleInProof ℝ := by
    rw [castFinCasesEq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, mulIdentity_1522]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma continuousMatrixMulVecMem (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ hermitianDomain isSl2TripleInProof J₀) : U t *ᵥ x ∈ hermitianDomain isSl2TripleInProof J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [hermitianDomain, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [xIdentity_71, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact ptsMembership_7 s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [nsmulAddAddZero, add_neg_cancel, xIdentity_71], by rw [nsmulAddAddZero, neg_add_cancel, xIdentity_71]⟩

lemma arithmeticActionFinCases_2 (k : ℤ) : ArithmeticActionCondition_2 isSl2TripleInProof J₀ (V k) := by
  have e : ∀ x, PureShimura.arithmeticAction (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨mulIdentity_1522 k, Set.Subset.antisymm ?_ fun x h => ⟨_, continuousMatrixMulVecMem (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact continuousMatrixMulVecMem _ h
  · rw [e, mulVec_mulVec, nsmulAddAddZero, add_neg_cancel, xIdentity_71, one_mulVec]

theorem ex : ∃ (L : LieLattice 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ pts L ∧
    (∃ g m, Nonempty (UniformlyEncardCondition L J₀ g m)) ∧ DimCondition L J₀ Γ ∧ complexDimension L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨isSl2TripleInProof, J₀, submoduleMembership_2 _ _, zModIff, ⟨1, 0, ⟨valuationIdentity_6⟩⟩, instConjActToConjAct _ _, addEqSub, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) arithmeticActionFinCases_2⟩

end SymplecticEmbeddingZilberPink.matrixInProof_7
