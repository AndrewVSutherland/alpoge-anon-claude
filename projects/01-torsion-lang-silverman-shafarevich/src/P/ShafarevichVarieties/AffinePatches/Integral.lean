import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.FlatIntegralModels.DetEqMatrix
set_option autoImplicit false

namespace ProjectiveVarieties
open MvPolynomial Set SmoothHypersurfaces EqOnAdjoinAddMemCancelRightTheory

theorem integralInProof_28 : CramerGeneratesSolutionsGlobalData → UniformBoundsValuationIffUniformData → DerivationIsHomogeneousCondition → IsLocalRingIsHomogeneousCondition → OpensDifferentiableAtToMulData → Integral := by
  intro _ _ cc submoduleInProof_54 differentiableAtGtTop N n d a b e q m k A L J T I _ _ _ _ _ _ _ _ _ _ φ G γ l S t y x D g hG can on hφ hy top isHomogeneousIdentity valuationLtOne O l' pMemIdeal derivationGtGt hXMemValuationSubring
  have le : ∀ W : Set L, (∀ w ∈ W, w ∈ O) → ∀ w ∈ Algebra.adjoin k W, w ∈ O := fun W h =>
    Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := pMemIdeal }) h
  obtain ⟨x', hx⟩ : ∃ x' : I → Fin N → L, ∀ i, x' i = (x i (l' i))⁻¹ • x i := ⟨_, fun _ => rfl⟩
  have constantCoeffDivisibility : ∀ i j, x' i j = x i j / x i (l' i) := fun i j => by rw [hx, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  have inlInProof : ∀ i j, x' i j ∈ O := fun i j => constantCoeffDivisibility i j ▸ (hXMemValuationSubring i).2 j
  have x1 : ∀ i, x' i (l' i) = 1 := fun i => (constantCoeffDivisibility i _).trans (div_self (hXMemValuationSubring i).1)
  have EvalEvalCondition : ∀ i j, eval₂ φ (x' i) (G j) = 0 := fun i j => by
    rw [hx, aevalEqPolynomial_2 φ (hG j), (on i).1.2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero]
  obtain ⟨φ', hφ'⟩ : ∃ φ' : A →+* O, O.subtype.comp φ' = φ :=
    ⟨φ.codRestrict O fun c => le _ (forall_mem_range.2 derivationGtGt) _ (hφ c), RingHom.ext fun _ => rfl⟩
  have ev : ∀ i f, ((eval₂ φ' (fun j => ⟨x' i j, inlInProof i j⟩) f : O) : L) = eval₂ φ (x' i) f := fun i f =>
    (eval₂_comp_left O.subtype φ' _ f).trans (by rw [hφ']; rfl)
  choose S' ι κ u1 primrecGtUnpair wittVector using fun i => submoduleInProof_54 N n a b e d A O J φ' G γ (l' i) (fun j => ⟨x' i j, inlInProof i j⟩) hG can (Subtype.ext (x1 i))
    fun j => Subtype.ext ((ev i _).trans (EvalEvalCondition i j))
  have v1 := fun i => mvPolynomialIdentity (u1 i)
  have v2 := fun i => mvPolynomialIdentity (primrecGtUnpair i)
  simp only [ev] at v1 v2
  have mvPolynomialInProof : ∀ u c, D (.inr u) (φ c) = 0 := fun u c => aevalElim _ (forall_mem_range.2 fun i => (hy i).2 u) _ (hφ c)
  have ch := fun i => cc N n a b e d k A L J φ G γ l S (x i) (fun j => D (.inr (i, j))) hG can (on i).1 (on i).2 (fun j => mvPolynomialInProof _)
    fun j j' => (isHomogeneousIdentity.dual _ (.inr (i, j'))).trans (by simp)
  have c3Impl := fun i => (ch i).2.2 (l' i) (S' i) (hXMemValuationSubring i).1
  simp only [← hx, ← constantCoeffDivisibility] at c3Impl
  have toSubringInProof_2 : (∏ i, eval₂ φ (x' i) (gam γ (l' i) (S' i))) ^ m ∈ O := pow_mem (prod_mem fun i _ => ev i _ ▸ Subtype.prop _) m
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : I → L, ∀ i, Δ i = (Matrix.of fun j j' => D (.inr (i, j)) (x' i (S' i j'))).det := ⟨_, fun _ => rfl⟩
  simp only [← hΔ] at c3Impl
  have d0 : ∀ i, Δ i ^ a ≠ 0 := fun i => right_ne_zero_of_mul ((c3Impl i).symm.trans_ne (mul_ne_zero (v1 i).1 (pow_ne_zero _ (hXMemValuationSubring i).1)))
  have e1 : ∀ i, eval₂ φ (x i) (gam γ l S) / x i (l' i) ^ b = eval₂ φ (x' i) (gam γ (l' i) (S' i)) / Δ i ^ a := fun i =>
    (div_eq_div_iff (pow_ne_zero _ (hXMemValuationSubring i).1) (d0 i)).2 (c3Impl i).symm
  have e2 : g ^ a * (∏ i, eval₂ φ (x i) (gam γ l S) / x i (l' i) ^ b) ^ m =
      (g / (∏ i, Δ i) ^ m) ^ a * (∏ i, eval₂ φ (x' i) (gam γ (l' i) (S' i))) ^ m := by
    simp only [e1]
    rw [Finset.prod_div_distrib, Finset.prod_pow, div_pow, div_pow, ← pow_mul, ← pow_mul, mul_comm a m]
    ring
  rw [e2]
  refine mul_mem ?_ toSubringInProof_2
  rcases a.eq_zero_or_pos with a0 | a0
  · have z : ∀ w : L, w ^ a = 1 := fun w => by rw [a0, pow_zero]
    rw [z]
    exact one_mem O
  refine pow_mem ?_ a
  have d1 : ∏ i, Δ i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ z => d0 i (by rw [z, zero_pow a0.ne'])
  have dt : (Matrix.of fun r s => D r (Sum.elim t (fun u : I × Fin n => x' u.1 (S' u.1 u.2)) s)).det = ∏ i, Δ i := by
    refine (detEqMatrix_4 _ (fun r v => isHomogeneousIdentity.dual r (.inl v)) fun i j i' j' ne => ?_).trans (Finset.prod_congr rfl fun i _ => (hΔ i).symm)
    have z := (ch i').2.1 (D (.inr (i, j))) (mvPolynomialInProof _) fun s => (isHomogeneousIdentity.dual _ (.inr (i', s))).trans (by simp [ne])
    show D (.inr (i, j)) (x' i' (S' i' j')) = 0
    rw [constantCoeffDivisibility, Derivation.leibniz_div, z, z, smul_zero, smul_zero, sub_zero, smul_zero]
  obtain ⟨D', M, m1, prodEqMul, maxLeMaxRightMap⟩ := fieldIdentity D _ (dt.trans_ne d1)
  simp only [dt] at maxLeMaxRightMap
  obtain ⟨W, hW⟩ : ∃ W : Set L, W = (range y ∪ range fun u : I × Fin N => x' u.1 u.2) ∪
    range fun i => (eval₂ φ (x' i) (adjugateEqPerm G (ι i) (κ i)))⁻¹ := ⟨_, rfl⟩
  have w1Impl : range y ⊆ W := hW ▸ subset_union_left.trans subset_union_left
  have w2Impl : ∀ i j, x' i j ∈ W := fun i j => hW ▸ Or.inl (Or.inr ⟨(i, j), rfl⟩)
  have submoduleExpSym : ∀ i, (eval₂ φ (x' i) (adjugateEqPerm G (ι i) (κ i)))⁻¹ ∈ W := fun i => hW ▸ Or.inr ⟨i, rfl⟩
  have fr := mvPolynomialEqEval (k := k) (W := W) (top_unique (top.ge.trans (IntermediateField.adjoin_le_iff.2 (union_subset
    (w1Impl.trans (IntermediateField.subset_adjoin k W)) (range_subset_iff.2 fun u => by
      have := div_mem (IntermediateField.subset_adjoin k W (w2Impl u.1 u.2)) (IntermediateField.subset_adjoin k W (w2Impl u.1 l))
      rwa [constantCoeffDivisibility, constantCoeffDivisibility, div_div_div_cancel_right₀ (hXMemValuationSubring u.1).1, (on u.1).2, div_one] at this)))))
  have ite : ∀ (p : Prop) [Decidable p], (if p then 1 else 0 : L) ∈ Algebra.adjoin k W := fun p _ => by
    split_ifs
    exacts [one_mem _, zero_mem _]
  refine xMemO_4 (B := Algebra.adjoin k W) (le W ?_) (differentiableAtGtTop k L _ (Subalgebra.fg_def.2 ⟨W, hW ▸ ((finite_range _).union (finite_range _)).union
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

end ProjectiveVarieties
