import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace DerivationConditionSnocCondition

open MvPolynomial

variable {A : Type} [CommRing A] {n : ℕ}

noncomputable def mvPolynomialInProof_802 (q : MvPolynomial (Fin (n + 1)) A) :
    MvPolynomial (Fin (n + 1 + 1)) A →ₐ[A] MvPolynomial (Fin (n + 1)) A :=
  aeval (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q)

theorem mvPolynomialEqS (q : MvPolynomial (Fin (n + 1)) A) (s : MvPolynomial (Fin (n + 1)) A) :
    mvPolynomialInProof_802 q (rename Fin.castSucc s) = s := by
  rw [mvPolynomialInProof_802, aeval_rename]
  have h : (Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1)) A) MvPolynomial.X q ∘
      Fin.castSucc) = MvPolynomial.X := by
    funext i; simp
  rw [h, aeval_X_left_apply]

theorem pderivEqMvPolynomial_7 (q : MvPolynomial (Fin (n + 1)) A) (j : Fin (n + 1))
    (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    pderiv j (mvPolynomialInProof_802 q p) = mvPolynomialInProof_802 q (pderiv j.castSucc p) +
      mvPolynomialInProof_802 q (pderiv (Fin.last _) p) * pderiv j q := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [mvPolynomialInProof_802]
  | add p r hp hr => simp only [map_add, hp, hr]; ring
  | mul_X p i h =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, h]
    induction i using Fin.lastCases with
    | last =>
      simp [mvPolynomialInProof_802]
      ring
    | cast k =>
      simp [mvPolynomialInProof_802, pderiv_X, Pi.single_apply]
      ring

theorem pderivEqZero_46 (s : MvPolynomial (Fin (n + 1)) A) :
    pderiv (Fin.last (n + 1)) (rename Fin.castSucc s) = 0 := by
  classical
  induction s using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i h => simp [h, pderiv_X_of_ne (Fin.castSucc_lt_last i).ne]

noncomputable def valueEqZero_46 (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) : Fin (n + 1) → MvPolynomial (Fin (n + 1 + 1)) A :=
  Fin.snoc (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) (fun k => rename Fin.castSucc (f k))
    (MvPolynomial.X (Fin.last _) - rename Fin.castSucc q)

theorem mvPolynomialIdentity_388 (f : Fin n → MvPolynomial (Fin (n + 1)) A)
    (q : MvPolynomial (Fin (n + 1)) A) (p : MvPolynomial (Fin (n + 1 + 1)) A) :
    mvPolynomialInProof_802 q (jacobianWith (valueEqZero_46 f q) p) = jacobianWith f (mvPolynomialInProof_802 q p) := by
  classical
  set M := (mvPolynomialInProof_802 q).toRingHom.mapMatrix
    (Matrix.of fun i j => pderiv j (Fin.cons (α := fun _ => _) p (valueEqZero_46 f q) i)) with hM
  have hdetImpl : mvPolynomialInProof_802 q (jacobianWith (valueEqZero_46 f q) p) = M.det := by
    rw [jacobianWith, hM, ← RingHom.map_det]; rfl
  have hl : Fin.natAdd (n + 1) (0 : Fin 1) = Fin.last (n + 1) := rfl
  have hc : ∀ i : Fin (n + 1), Fin.castAdd 1 i = i.castSucc := fun _ => rfl
  have hlast : Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (valueEqZero_46 f q)
      (Fin.last (n + 1)) = MvPolynomial.X (Fin.last _) - rename Fin.castSucc q := by
    rw [← Fin.succ_last, Fin.cons_succ]; simp [valueEqZero_46]
  have hrel : ∀ k : Fin n, Fin.cons (α := fun _ => MvPolynomial (Fin (n + 1 + 1)) A) p (valueEqZero_46 f q)
      k.castSucc.succ = rename Fin.castSucc (f k) := by
    intro k; rw [Fin.cons_succ]; simp [valueEqZero_46]
  have hC : ∀ j : Fin (n + 1), M (Fin.last (n + 1)) j.castSucc = - pderiv j q := by
    intro j
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_of_ne (Fin.castSucc_lt_last j).ne', pderiv_rename (Fin.castSucc_injective _)]
    simp [mvPolynomialEqS]
  have hD : M (Fin.last (n + 1)) (Fin.last (n + 1)) = 1 := by
    simp only [hM, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, hlast, map_sub,
      pderiv_X_self, pderivEqZero_46]
    simp
  rw [hdetImpl, ← Matrix.det_submatrix_equiv_self finSumFinEquiv M,
    ← Matrix.fromBlocks_toBlocks (M.submatrix finSumFinEquiv finSumFinEquiv)]
  have memComplSingletonIff_2 : (M.submatrix finSumFinEquiv finSumFinEquiv).toBlocks₂₂ = 1 := by
    refine Matrix.ext fun a b => ?_
    fin_cases a; fin_cases b
    simpa [Matrix.toBlocks₂₂, hl] using hD
  rw [memComplSingletonIff_2, Matrix.det_fromBlocks_one₂₂, jacobianWith]
  congr 1
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂,
    Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, finSumFinEquiv_apply_left,
    finSumFinEquiv_apply_right, Fin.sum_univ_one, hl, hc, hC]
  induction i using Fin.cases with
  | zero =>
    simp only [Fin.castSucc_zero, Fin.cons_zero, pderivEqMvPolynomial_7, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp
  | succ k =>
    simp only [← Fin.succ_castSucc, hrel, Fin.cons_succ, hM, RingHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply]
    simp [pderiv_rename (Fin.castSucc_injective _), pderivEqZero_46, mvPolynomialEqS]

theorem aevalInProof_61 {B : Type} [CommRing B] [Algebra A B] (x : Fin (n + 1) → B) (b : B)
    (q : MvPolynomial (Fin (n + 1)) A) (hq : aeval x q = b) :
    aeval (R := A) (Fin.snoc (α := fun _ => B) x b) = (aeval x).comp (mvPolynomialInProof_802 q) := by
  refine MvPolynomial.algHom_ext fun i => ?_
  induction i using Fin.lastCases with
  | last => simp [mvPolynomialInProof_802, hq]
  | cast k => simp [mvPolynomialInProof_802]

theorem idealEqRingHom_3 {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Ideal.span (Set.range (valueEqZero_46 P.relation (P.σ b))) =
      RingHom.ker (aeval (R := A) (Fin.snoc (α := fun _ => B) P.val b)) := by
  have hq : aeval P.val (P.σ b) = b := P.aeval_val_σ b
  have hφ := aevalInProof_61 P.val b (P.σ b) hq
  set I := Ideal.span (Set.range (valueEqZero_46 P.relation (P.σ b))) with hI
  have hmem : ∀ k, valueEqZero_46 P.relation (P.σ b) k ∈ I := fun k => Ideal.subset_span ⟨k, rfl⟩
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, hφ, AlgHom.comp_apply]
    induction k using Fin.lastCases with
    | last =>
      simp only [valueEqZero_46, Fin.snoc_last, map_sub, mvPolynomialEqS]
      simp [mvPolynomialInProof_802, hq]
    | cast k => simp [valueEqZero_46, mvPolynomialEqS]
  · intro p hp
    rw [RingHom.mem_ker, hφ, AlgHom.comp_apply] at hp
    have h1 : mvPolynomialInProof_802 (P.σ b) p ∈ Ideal.span (Set.range P.relation) := by
      rw [P.span_range_relation_eq_ker, Algebra.Generators.ker_eq_ker_aeval_val, RingHom.mem_ker]
      exact hp
    have h2 : Ideal.span (Set.range P.relation) ≤ I.comap (rename Fin.castSucc) := by
      rw [Ideal.span_le]
      rintro _ ⟨k, rfl⟩
      simpa [valueEqZero_46] using hmem k.castSucc
    have hcomp : (Ideal.Quotient.mkₐ A I).comp ((rename Fin.castSucc).comp (mvPolynomialInProof_802 (P.σ b))) =
        Ideal.Quotient.mkₐ A I := by
      refine MvPolynomial.algHom_ext fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        simp only [AlgHom.comp_apply, mvPolynomialInProof_802, aeval_X, Fin.snoc_last, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq, ← neg_sub, neg_mem_iff]
        simpa [valueEqZero_46] using hmem (Fin.last n)
      | cast k => simp [mvPolynomialInProof_802]
    have h3 : p - rename Fin.castSucc (mvPolynomialInProof_802 (P.σ b) p) ∈ I := by
      rw [← Ideal.Quotient.eq]
      simpa using (DFunLike.congr_fun hcomp p).symm
    simpa using I.add_mem h3 (h2 h1)

noncomputable def castSuccEqLast {B : Type} [CommRing B] [Algebra A B]
    (P : Algebra.Presentation A B (Fin (n + 1)) (Fin n)) (b : B) :
    Algebra.Presentation A B (Fin (n + 1 + 1)) (Fin (n + 1)) where
  toGenerators := Algebra.Generators.ofSurjective (Fin.snoc (α := fun _ => B) P.val b) (by
    intro s
    refine ⟨rename Fin.castSucc (P.σ s), ?_⟩
    simp [aeval_rename, Function.comp_def])
  relation := valueEqZero_46 P.relation (P.σ b)
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_eq_ker_aeval_val]
    exact idealEqRingHom_3 P b

end DerivationConditionSnocCondition

theorem snocRelation : TangentCondition_4 := by
  intro _ A B _ _ _ δ n x b hx
  obtain ⟨P, hPx, hP⟩ := hx
  have hvalImpl : (DerivationConditionSnocCondition.castSuccEqLast P b).val = Fin.snoc (α := fun _ => B) P.val b := rfl
  have hrel : (DerivationConditionSnocCondition.castSuccEqLast P b).relation =
      DerivationConditionSnocCondition.valueEqZero_46 P.relation (P.σ b) := rfl
  refine ⟨DerivationConditionSnocCondition.castSuccEqLast P b, by rw [hvalImpl, hPx], fun p => ?_⟩
  rw [hvalImpl, hrel, DerivationConditionSnocCondition.aevalInProof_61 P.val b _ (P.aeval_val_σ b), AlgHom.comp_apply,
    AlgHom.comp_apply, DerivationConditionSnocCondition.mvPolynomialIdentity_388, hP]

end Arithmetic.SmoothCurve.NodalFamilyLemmas
