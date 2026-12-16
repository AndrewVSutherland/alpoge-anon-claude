module

public import P.FaltingsHeightBounds.CyclotomicThetaRelations.ArithmeticAbelianHeightsCondition11

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem kMembership_19 {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def reprInProof_5 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem reprEqZero_3 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : reprInProof_5 K w 0 β = 0 := by
  simp only [reprInProof_5, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem reprEqX {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (reprInProof_5 K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [reprInProof_5, hx, dite_true]
  rw [mul_comm]
  rfl

private def mvPolynomialInProof_767 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (reprInProof_5 K w (P.coeff m) β : ℂ)

private theorem mvPolynomialEqRepr_2 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (mvPolynomialInProof_767 K w P β).coeff m = reprInProof_5 K w (P.coeff m) β := by
  classical
  rw [mvPolynomialInProof_767, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, reprEqZero_3]; rfl

private theorem mvPolynomialEqP_15 {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • mvPolynomialInProof_767 K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, mvPolynomialEqRepr_2]
  exact reprEqX K w (hP m)

private theorem coeffNeLam {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (hlam : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β) := by
    intro f
    have hA := mvPolynomialEqP_15 K w (hW A (Or.inl rfl))
    have hB := mvPolynomialEqP_15 K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have hCastRingHomDistinct : ∀ (P : MvPolynomial σ ℂ) β m, (mvPolynomialInProof_767 K w P β).coeff m ∈ K := by
    intro P β m
    rw [mvPolynomialEqRepr_2]
    exact (reprInProof_5 K w (P.coeff m) β).2
  have hvalImpl : ∀ i β, ℓ i (mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (mvPolynomialInProof_767 K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (mvPolynomialInProof_767 K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (kMembership_19 K (fun m => (hℓ i m).1) (hCastRingHomDistinct A β))
      (kMembership_19 K (fun m => (hℓ i m).2) (hCastRingHomDistinct B β))
  have aevalElim_16 : ∀ i β, ℓ i (mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β), hvalImpl i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ hlam)
  refine ⟨mvPolynomialInProof_767 K w A β, mvPolynomialInProof_767 K w B β, hCastRingHomDistinct A β, hCastRingHomDistinct B β, ?_, ?_,
    fun i => aevalElim_16 i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [mvPolynomialEqRepr_2, h, reprEqZero_3] at hm
    exact hm rfl
  · intro m hm h
    rw [mvPolynomialEqRepr_2, h, reprEqZero_3] at hm
    exact hm rfl

end Descent

theorem lamMvPolynomial_3 (h : MvPolynomialMonomialCondition_2 g M) :
    MatrixSiegelCondition_106 g M := by
  intro hM τ _ I b A B d e hA hB hidImpl z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ ×
      MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (elimInProof_14 M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have hlam : ∀ P Q, lam (P, Q) = eval (elimInProof_14 M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', hHAHB, hInjectiveEqFaithfulSMul_2, hDescent, indepInProof_48, aevalElim_16, hNeInProof⟩ :=
    coeffNeLam (subfieldInProof_15 M) ℓ hℓ lam ((hiff A B).mp hidImpl)
      (by rw [hlam]; exact hz)
  refine ⟨A', B', hHAHB, hInjectiveEqFaithfulSMul_2, ⟨fun m hm => hA.1 (hDescent m hm), fun m hm => hA.2 (hDescent m hm)⟩,
    ⟨fun m hm => hB.1 (indepInProof_48 m hm), fun m hm => hB.2 (indepInProof_48 m hm)⟩, (hiff A' B').mpr aevalElim_16, ?_⟩
  rwa [hlam] at hNeInProof


section Linear

variable {σ : Type}

private theorem supportEqCoeff_9 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def mvPolynomialInProof_894 (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [supportEqCoeff_9 f (P + Q) (support_add (p := P) (q := Q)),
      supportEqCoeff_9 f P Finset.subset_union_left, supportEqCoeff_9 f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [supportEqCoeff_9 f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem mvPolynomialEqSupport_27 (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    mvPolynomialInProof_894 f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem mvPolynomialIdentity_648 (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    mvPolynomialInProof_894 f (monomial m 1) = f m := by
  classical
  rw [mvPolynomialEqSupport_27, supportEqCoeff_9 f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem valueNeZero_682 {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : mvPolynomialInProof_894 f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem evalEqSupport_6 (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section ExpSymSubmoduleValuationSubringData

private def matrixMvPolynomial_22 {R : Type} [CommRing R] (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def mvPolynomialInProof_434 {R : Type} [CommRing R] (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (b : CharZeroDerivationRankGermData g M) : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem mvPolynomialMemK_3 {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem mvPolynomialSubtype_2 (K : Subfield ℂ) (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    MvPolynomial.map K.subtype (matrixMvPolynomial_22 (R := K) I).det = (matrixMvPolynomial_22 (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [matrixMvPolynomial_22]

private theorem mvPolynomialSubtype (K : Subfield ℂ) (I : Option (Fin g) → CharZeroDerivationRankGermData g M)
    (b : CharZeroDerivationRankGermData g M) :
    MvPolynomial.map K.subtype (mvPolynomialInProof_434 (R := K) I b) = mvPolynomialInProof_434 (R := ℂ) I b := by
  simp [mvPolynomialInProof_434]

private theorem evalInProof_25 (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → CharZeroDerivationRankGermData g M) :
    eval (elimFderivSingle M τ z) (matrixMvPolynomial_22 (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      matrixElim M τ z I := by
  have hMulNePiNeZero : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have hvImpl : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← hvImpl, mul_comm, ← Matrix.det_mul_row]
  unfold matrixElim
  congr 1
  ext s t
  cases t with
  | none => simp [v, matrixMvPolynomial_22, elimFderivSingle, elimInProof_14]
  | some j =>
    simp only [v, matrixMvPolynomial_22, elimFderivSingle, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, fderivSingle]
    rw [mul_div_cancel₀ _ hMulNePiNeZero]

end ExpSymSubmoduleValuationSubringData

theorem huniqSubfield : ArithmeticAbelianHeightsCondition_265 := by
  intro g M hexpImpl submoduleSpanInProof_52 huniq hM I b
  let K := subfieldInProof_15 M
  let D : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ := (matrixMvPolynomial_22 (R := ℂ) I).det
  let Y : MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ := mvPolynomialInProof_434 (R := ℂ) I b
  let supportEqAlgebraMap : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ →ₗ[ℂ]
      MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ := (rename Sum.inl).toLinearMap
  let mvPolynomialInProof_1056 : (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ ×
      MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) →ₗ[ℂ]
        MvPolynomial (ArithmeticAbelianHeightsCarrier_2 g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ supportEqAlgebraMap ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ supportEqAlgebraMap ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, mvPolynomialInProof_1056 (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ ×
        MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ) →ₗ[ℂ] ℂ := fun AlgebraicNumbersAddMonoidEndData =>
    mvPolynomialInProof_894 (fun m => matrixElim_6 m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2) ∘ₗ mvPolynomialInProof_1056
  have hℓ : ∀ AlgebraicNumbersAddMonoidEndData A B, ℓ AlgebraicNumbersAddMonoidEndData (A, B) = supportCoeff_10 (mvPolynomialInProof_1056 (A, B)) AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 := fun _ _ _ => rfl
  have hmonImpl : ∀ (AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, mvPolynomialInProof_894 (fun m => matrixElim_6 m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2)
      (monomial m 1) ∈ K := fun AlgebraicNumbersAddMonoidEndData m => by
    rw [mvPolynomialIdentity_648]; exact (submoduleSpanInProof_52 hM m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2).1
  refine ⟨_, ℓ, fun AlgebraicNumbersAddMonoidEndData m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show mvPolynomialInProof_894 _ (mvPolynomialInProof_1056 (monomial m 1, 0)) ∈ K
    have : mvPolynomialInProof_1056 (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * mvPolynomialInProof_434 (R := K) I b)) := by
      simp [hQ, Y, map_rename, mvPolynomialSubtype]
    rw [this]
    exact kMembership_19 K (hmonImpl AlgebraicNumbersAddMonoidEndData) (mvPolynomialMemK_3 K _)
  · show mvPolynomialInProof_894 _ (mvPolynomialInProof_1056 (0, monomial m 1)) ∈ K
    have : mvPolynomialInProof_1056 (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (matrixMvPolynomial_22 (R := K) I).det) := by
      simp [hQ, D, map_rename, mvPolynomialSubtype_2]
    rw [this]
    exact kMembership_19 K (hmonImpl AlgebraicNumbersAddMonoidEndData) (mvPolynomialMemK_3 K _)
  have hMulNePiNeZero : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (elimFderivSingle M τ z) (mvPolynomialInProof_1056 (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (elimInProof_14 M τ z) B * matrixElim M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (elimInProof_14 M τ z) A * expInProof M τ b ^ 2 *
          expInProof_2 M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← evalInProof_25 τ z I, hQ]
    have hAevalIdentity_4 : ∀ P : MvPolynomial (CharZeroDerivationRankGermData g M ⊕ CharZeroDerivationRankGermData g M) ℂ,
        eval (elimFderivSingle M τ z) (rename Sum.inl P) = eval (elimInProof_14 M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, hAevalIdentity_4, hAevalIdentity_4]
    simp only [D, Y, mvPolynomialInProof_434, map_mul, map_pow, eval_X, elimFderivSingle, Sum.elim_inl, elimInProof_14,
      Sum.elim_inr]
    ring
  have hMatrixIff : MatrixSiegelCondition_77 M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, SiegelImpl τ →
      ∀ z : Fin g → ℂ, eval (elimFderivSingle M τ z) (mvPolynomialInProof_1056 (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right hMulNePiNeZero
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [hMatrixIff]
  constructor
  · intro hidImpl
    have h0 := huniq (M ^ 2) (fun AlgebraicNumbersAddMonoidEndData => ℓ AlgebraicNumbersAddMonoidEndData (A, B)) (pow_pos hM 2) (fun AlgebraicNumbersAddMonoidEndData hAv => ?_)
      (fun τ z hτ => by
        have := hexpImpl hM (mvPolynomialInProof_1056 (A, B)) τ z hτ
        rw [hidImpl τ hτ z] at this
        exact this)
    · exact fun AlgebraicNumbersAddMonoidEndData => congrFun h0 AlgebraicNumbersAddMonoidEndData
    · obtain ⟨m, hm⟩ := valueNeZero_682 hAv
      exact (submoduleSpanInProof_52 hM m AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2).2 hm
  · intro h0 τ hτ z
    have h := (hexpImpl hM (mvPolynomialInProof_1056 (A, B)) τ z hτ).2
    have hz : ∀ AlgebraicNumbersAddMonoidEndData : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        supportCoeff_10 (mvPolynomialInProof_1056 (A, B)) AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 * expInProof_31 AlgebraicNumbersAddMonoidEndData.1 AlgebraicNumbersAddMonoidEndData.2 τ z = 0 := by
      intro AlgebraicNumbersAddMonoidEndData
      rw [← hℓ, h0 AlgebraicNumbersAddMonoidEndData, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem huniqSubfieldHuniq (hexpImpl : MvPolynomialMatrixCondition_3 g M)
    (submoduleSpanInProof_52 : MatrixMatrixElimCondition g M) (huniq : MatrixIsSymmCondition_3 g) :
    MatrixSiegelCondition_106 g M :=
  lamMvPolynomial_3 (huniqSubfield g M hexpImpl submoduleSpanInProof_52 huniq)

end Arithmetic.AbelianHeights
