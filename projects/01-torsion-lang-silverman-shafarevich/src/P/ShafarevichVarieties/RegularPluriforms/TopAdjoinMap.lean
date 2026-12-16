import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.FlatIntegralModels.DetEqMatrix
import P.ShafarevichVarieties.RegularPluriforms.EqOnAdjoinOff
set_option autoImplicit false

namespace ProjectiveVarieties.B
open MvPolynomial Set SmoothHypersurfaces EqOnAdjoinAddMemCancelRightTheory

theorem topAdjoinMap : RingsProductRootAdaptData → CharZeroDerivationCondition_7 := by
  intro o N n d q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G t η y x D g hG on hφ hy top isHomogeneousIdentity valuationLtOne O pMemIdeal derivationGtGt l' S' ι κ hXMemValuationSubring
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := pMemIdeal }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have constantCoeffDivisibility : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have inlInProof : ∀ i j, x' i j ∈ O := fun i j => constantCoeffDivisibility i j ▸ (hXMemValuationSubring i).2.2.1 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (constantCoeffDivisibility i _).trans (div_self (hXMemValuationSubring i).2.1)
  have EvalEvalCondition : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, aevalEqPolynomial_2 φ (hG j), (on i).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  have ofRealMulVec : ∀ i j j', x i j / x i j' = x' i j / x' i j' := fun i j j' => by rw [constantCoeffDivisibility, constantCoeffDivisibility, div_div_div_cancel_right₀ (hXMemValuationSubring i).2.1]
  have wittVector := fun i => (hXMemValuationSubring i).1
  have v2 := fun i => R1Impl.mvPolynomialIdentity (hXMemValuationSubring i).2.2.2
  simp only [← hx] at v2
  simp only [← constantCoeffDivisibility]
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : L, Δ = (Matrix.of fun u v : I × Fin n => D (.inr u) (x' v.1 (S' v.1 v.2))).det := ⟨_, rfl⟩
  rw [← hΔ]
  have d1 : Δ ≠ 0 := hΔ.trans_ne (R1Impl.matrixNeZero_52 (fun u => D (.inr u)) (η := η) (z := fun v : I × Fin n => x' v.1 (S' v.1 v.2))
    (fun a b => (isHomogeneousIdentity.dual (.inr a) (.inr b)).trans (by simp)) fun δ p s => by
      have a : ∀ i, δ (y i) = 0 := fun i => p _ (hy i).2
      have b : ∀ i j, δ (x' i j) = 0 := fun i => R1Impl.valueEqZero_319 δ φ (fun c => aevalElim _ (forall_mem_range.2 a) _ (hφ c)) (fun j => G (ι i j)) (κ i) (fun j => EvalEvalCondition i _) (v2 i).1 fun j h => by
        by_cases j0Impl : j = l' i
        · rw [j0Impl, x1, Derivation.map_one_eq_zero]
        · obtain ⟨r, rfl⟩ := not_not.1 fun u => h ((wittVector i j).2 ⟨j0Impl, u⟩)
          exact s (i, r)
      refine R1Impl.valueEqZero_320 δ top ?_
      rintro _ (⟨i, rfl⟩ | ⟨i, j, j', rfl⟩)
      · exact a i
      · rw [ofRealMulVec, Derivation.leibniz_div, b, b, smul_zero, smul_zero, sub_zero, smul_zero])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = Δ :=
    (R1Impl.detEqMatrix_4 _ fun r v => isHomogeneousIdentity.dual r (.inl v)).trans hΔ.symm
  refine R1Impl.fin d1 ?_
  obtain ⟨D', M, m1, prodEqMul, maxLeMaxRightMap⟩ := fieldIdentity D _ (dt.trans_ne d1)
  simp only [dt] at maxLeMaxRightMap
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (adjugateEqPerm G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have w1Impl : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have w2Impl : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have submoduleExpSym : ∀ i, (eval₂ φ (x' i) (adjugateEqPerm G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := mvPolynomialEqEval (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (w1Impl.trans (IntermediateField.subset_adjoin k W)) (by
      rintro _ ⟨i, j, j', rfl⟩
      rw [ofRealMulVec]
      exact div_mem (IntermediateField.subset_adjoin k W (w2Impl i j)) (IntermediateField.subset_adjoin k W (w2Impl i j')))))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine xMemO_4 (B := Algebra.adjoin k W) (le W ?_) (o.differentiableAtGtTop k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
    (finite_range _), rfl⟩) _ D' m _ (fun r => adjoinLeSubmodule _ Algebra.subset_adjoin ?_) fun O' comapInProof => ?_)
  · rw [hW]
    rintro _ ((⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩)
    exacts [derivationGtGt i, inlInProof _ _, (v2 i).2]
  · have valueEqZero_14 : ∀ i, D' r (y i) ∈ Algebra.adjoin k W := fun i => by
      rw [m1]
      refine sum_mem fun c _ => ?_
      rcases c with u | u
      · have : M r (.inl u) = D' r (t u) := by
          have du : ∀ s, D s (t u) = if s = .inl u then 1 else 0 := fun s => isHomogeneousIdentity.dual s (.inl u)
          simp only [m1, du, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
        refine mul_mem ?_ (Algebra.adjoin_mono w1Impl ((hy i).1 u))
        rw [this.trans (prodEqMul r (.inl u))]
        exact ite _
      · rw [(hy i).2, mul_zero]
        exact zero_mem _
    have mvPolynomialIff := fun i => mvPolynomialIffMatrix (D' r) (B := Algebra.adjoin k W) φ (fun c => Algebra.adjoin_mono w1Impl (hφ c))
      (fun c => adjoinLeSubmodule _ (w1Impl.trans Algebra.subset_adjoin) (forall_mem_range.2 valueEqZero_14) _ (hφ c)) (fun j => Algebra.subset_adjoin (w2Impl i j))
      (fun j => G (ι i j)) (κ i) (fun j => EvalEvalCondition i _) rfl (v2 i).1 (Algebra.subset_adjoin (submoduleExpSym i)) fun j h => by
        by_cases j0Impl : j = l' i
        · rw [j0Impl, x1, Derivation.map_one_eq_zero]
          exact zero_mem _
        · obtain ⟨s, rfl⟩ := not_not.1 fun u => h ((wittVector i j).2 ⟨j0Impl, u⟩)
          rw [show D' r (x' i (S' i s)) = _ from prodEqMul r (.inr (i, s))]
          exact ite _
    intro w hw
    rw [hW] at hw
    rcases hw with (⟨i, rfl⟩ | ⟨u, rfl⟩) | ⟨i, rfl⟩
    exacts [valueEqZero_14 i, (mvPolynomialIff _).1 _, (mvPolynomialIff i).2]
  · obtain ⟨u, mu, v⟩ := valuationLtOne O' comapInProof
    refine ⟨u, mu, ?_⟩
    rw [UniformBoundedness.ReductionModP.J.evalInProof, maxLeMaxRightMap, map_mul, mul_pow, one_mul] at v
    rw [one_mul, map_div₀, map_pow, div_le_iff₀ (pow_pos (zero_lt_iff.2 ((map_ne_zero _).2 d1)) m), mul_comm]
    exact v

end ProjectiveVarieties.B
