import P.PointedCurveHeights.MarkedCurveCells.TableLinear
import P.PointedCurveHeights.PointedCurveNormalForms.AdjoinIdentity
import P.PointedCurveHeights.PointedCurveNormalForms.Preimage

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl

variable {R : Type} [CommRing R] {g : ℕ}

private theorem coeffEqZero_40 (y : R⸨X⸩) : ∃ N : ℕ, ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0 :=
  ⟨(-y.order).toNat + 1, fun _ _ => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩

private theorem valueEqRepr (p : ℕ → R) (y : R⸨X⸩) {N : ℕ} (hN : ∀ l ≥ N, y.coeff (-(l : ℤ)) = 0) :
    valueImpl p y = ∑ l ∈ Finset.range N, y.coeff (-(l : ℤ)) * p l := by
  unfold valueImpl
  refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
  rw [Finset.mem_coe, Finset.mem_range]
  by_contra h
  exact hl (by simp [hN l (by omega)])

private theorem iffValuationMapSubLt (p : ℕ → R) : valueImpl p 0 = 0 := by
  simp [valueImpl]

private theorem valueIdentity_2 (p : ℕ → R) (y z : R⸨X⸩) : valueImpl p (y + z) = valueImpl p y + valueImpl p z := by
  obtain ⟨M, hM⟩ := coeffEqZero_40 y
  obtain ⟨N, hN⟩ := coeffEqZero_40 z
  rw [valueEqRepr p y (N := M + N) fun l hl => hM l (by omega),
    valueEqRepr p z (N := M + N) fun l hl => hN l (by omega),
    valueEqRepr p (y + z) (N := M + N) fun l hl => by
      rw [HahnSeries.coeff_add, hM l (by omega), hN l (by omega), add_zero],
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_add, add_mul]

private theorem valueIdentity_3 (p : ℕ → R) (a : R) (y : R⸨X⸩) : valueImpl p (a • y) = a * valueImpl p y := by
  obtain ⟨N, hN⟩ := coeffEqZero_40 y
  rw [valueEqRepr p y hN, valueEqRepr p (a • y) (N := N) fun l hl => by
      rw [HahnSeries.coeff_smul, hN l hl, smul_zero], Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private def toFunValue (p : ℕ → R) : R⸨X⸩ →ₗ[R] R where
  toFun := valueImpl p
  map_add' := valueIdentity_2 p
  map_smul' := valueIdentity_3 p

private theorem valueIdentity_36 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R} (hp : ∀ j ∈ C.cardLeDistBound, p j = 0) (j : ℕ) :
    valueImpl p (C.f j) = p j := by
  by_cases hj : j ∈ C.cardLeDistBound
  · rw [hC.zero j hj, hp j hj, iffValuationMapSubLt]
  · unfold valueImpl
    rw [finsum_eq_single _ j fun l hl => ?_]
    · rw [hC.mvPolynomialEqCoeff j hj j hj]
      simp
    · by_cases hlg : l ∈ C.cardLeDistBound
      · rw [hp l hlg, mul_zero]
      · rw [hC.mvPolynomialEqCoeff j hj l hlg]
        simp [hl]

private theorem valueIdentity_60 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R} (hp : IsPointInProof C p)
    {y z : R⸨X⸩} (hy : y ∈ Submodule.span R (Set.range C.f)) (hz : z ∈ Submodule.span R (Set.range C.f)) :
    valueImpl p (y * z) = valueImpl p y * valueImpl p z := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, rfl⟩ := hx
      rw [← hp.2.2 a b, valueIdentity_36 hC hp.2.1, valueIdentity_36 hC hp.2.1]
    | zero => rw [mul_zero, iffValuationMapSubLt, mul_zero]
    | add u v _ _ hu hvImpl => rw [mul_add, valueIdentity_2, valueIdentity_2, hu, hvImpl, mul_add]
    | smul c u _ hu =>
      rw [← HahnSeries.C_mul_eq_smul, mul_left_comm, HahnSeries.C_mul_eq_smul, valueIdentity_3,
        HahnSeries.C_mul_eq_smul, valueIdentity_3, hu, mul_left_comm]
  | zero => rw [zero_mul, iffValuationMapSubLt, zero_mul]
  | add u v _ _ hu hvImpl => rw [add_mul, valueIdentity_2, valueIdentity_2, hu, hvImpl, add_mul]
  | smul c u _ hu =>
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc, HahnSeries.C_mul_eq_smul, valueIdentity_3, HahnSeries.C_mul_eq_smul,
      valueIdentity_3, hu, mul_assoc]

private theorem algebraMapEqHahnSeries_2 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.C r := by
  rw [HahnSeries.algebraMap_apply']
  simp

private theorem valueEqEval {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R} (hp : IsPointInProof C p) (r : R) :
    valueImpl p (algebraMap R R⸨X⸩ r) = r := by
  rw [algebraMapEqHahnSeries_2, ← mul_one (HahnSeries.C r), HahnSeries.C_mul_eq_smul, valueIdentity_3, ← hC.one, valueIdentity_36 hC hp.2.1, hp.1, mul_one]

private def toAffinePoint_14 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (p : ℕ → R) (hp : IsPointInProof C p) : C.ring →ₐ[R] R where
  toFun y := valueImpl p y.1
  map_one' := by
    show valueImpl p (1 : R⸨X⸩) = 1
    rw [← hC.one, valueIdentity_36 hC hp.2.1, hp.1]
  map_mul' y z := valueIdentity_60 hC hp ((FinsumInductionImageSubsetRangeTheory.submoduleIff_30 hC _).1 y.2)
    ((FinsumInductionImageSubsetRangeTheory.submoduleIff_30 hC _).1 z.2)
  map_zero' := iffValuationMapSubLt p
  map_add' y z := valueIdentity_2 p y.1 z.1
  commutes' r := valueEqEval hC hp r

private theorem isPointEqValue {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (χ : C.ring →ₐ[R] R) :
    ∃ p, IsPointInProof C p ∧ ∀ y, χ y = valueImpl p y.1 := by
  let e : ℕ → C.ring := fun j => ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  let p : ℕ → R := fun j => χ (e j)
  have key : ∀ y : C.ring, χ y = valueImpl p y.1 := by
    intro y
    obtain ⟨N, hN⟩ := coeffEqZero_40 y.1
    have hy : y = ∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l := by
      apply Subtype.ext
      refine ((FinsumInductionImageSubsetRangeTheory.valuationSubringAtPrimeIff hC y.1).1 y.2).trans ?_
      rw [finsum_eq_sum_of_support_subset _ (s := Finset.range N) fun l hl => ?_]
      · simp only [e, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Algebra.smul_def, algebraMapEqHahnSeries_2, HahnSeries.C_mul_eq_smul]
      · rw [Finset.mem_coe, Finset.mem_range]
        by_contra h
        exact hl (by simp [hN l (by omega)])
    rw [valueEqRepr p y.1 hN]
    calc χ y = χ (∑ l ∈ Finset.range N, y.1.coeff (-(l : ℤ)) • e l) := congrArg χ hy
      _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, p]
  refine ⟨p, ⟨?_, fun j hj => ?_, fun a b => ?_⟩, key⟩
  · show χ (e 0) = 1
    rw [show e 0 = 1 from Subtype.ext hC.one, map_one]
  · show χ (e j) = 0
    rw [show e j = 0 from Subtype.ext (hC.zero j hj), map_zero]
  · show χ (e a) * χ (e b) = _
    rw [← map_mul, key]
    rfl

private theorem rangeIdentity_255 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R} (hp : IsPointInProof C p) {j : ℕ}
    (hj : 4 * g + 1 < j) : p j = p (2 * g + 1) * p (j - (2 * g + 1)) -
      ∑ l ∈ Finset.range j, (C.f (2 * g + 1) * C.f (j - (2 * g + 1))).coeff (-(l : ℤ)) * p l := by
  have hm : CoeffCondition_2 j (C.f (2 * g + 1) * C.f (j - (2 * g + 1))) := by
    have h := FinsumInductionImageSubsetRangeTheory.coeffCondition_2 (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (j := 2 * g + 1) (by omega))
      (FinsumInductionImageSubsetRangeTheory.coeffCondition_3 hC (j := j - (2 * g + 1)) (by omega))
    rwa [show 2 * g + 1 + (j - (2 * g + 1)) = j by omega] at h
  rw [hp.2.2, valueEqRepr p _ (N := j + 1) fun l hl => hm.2 _ (by omega), Finset.sum_range_succ, hm.1, one_mul]
  ring

private theorem pIdentity_82 {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p p' : ℕ → R} (hp : IsPointInProof C p)
    (hp' : IsPointInProof C p') (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p' j = p j) : p' = p := by
  funext j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [rangeIdentity_255 hC hp hj, rangeIdentity_255 hC hp' hj, ih _ (by omega), ih _ (by omega)]
      exact congrArg _ (Finset.sum_congr rfl fun l hl => by rw [ih l (Finset.mem_range.1 hl)])
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1, hp'.1]
      · exact h j ⟨hj0, hj⟩

private theorem symMemGen {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) {p : ℕ → R} (hp : IsPointInProof C p) (S : Subring R)
    (hc : ∀ j w, C.c j w ∈ S) (h : ∀ j ∈ Set.Icc 1 (4 * g + 1), p j ∈ S) (j : ℕ) : p j ∈ S := by
  have hf : ∀ i n, (C.f i).coeff n ∈ S := fun i n => by
    simpa [MvPolynomialPolynomialConstBallData.c] using hc i (n + i)
  have hprodImpl : ∀ a b n, (C.f a * C.f b).coeff n ∈ S := fun a b n => by
    rw [HahnSeries.coeff_mul]
    exact S.sum_mem fun _ _ => S.mul_mem (hf _ _) (hf _ _)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.lt_or_ge (4 * g + 1) j with hj | hj
    · rw [rangeIdentity_255 hC hp hj]
      exact S.sub_mem (S.mul_mem (ih _ (by omega)) (ih _ (by omega)))
        (S.sum_mem fun l hl => S.mul_mem (hprodImpl _ _ _) (ih l (Finset.mem_range.1 hl)))
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [hp.1]
        exact S.one_mem
      · exact h j ⟨hj0, hj⟩

private theorem valueEqAlgebraMap {R' : Type} [CommRing R'] (ρ : R →+* R') (p : ℕ → R) (y : R⸨X⸩) :
    valueImpl (ρ ∘ p) (y.map ρ) = ρ (valueImpl p y) := by
  obtain ⟨N, hN⟩ := coeffEqZero_40 y
  rw [valueEqRepr p y hN, valueEqRepr (ρ ∘ p) (y.map ρ) (N := N) fun l hl => by
      rw [HahnSeries.map_coeff, hN l hl, map_zero], map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [HahnSeries.map_coeff, map_mul, Function.comp_apply]

private theorem isPointGt {C : MvPolynomialPolynomialConstBallData R g} {p : ℕ → R} (hp : IsPointInProof C p) {R' : Type} [CommRing R']
    (ρ : R →+* R') : IsPointInProof (C.map ρ) (ρ ∘ p) := by
  refine ⟨by rw [Function.comp_apply, hp.1, map_one], fun j hj => ?_, fun a b => ?_⟩
  · rw [Function.comp_apply, hp.2.1 j hj, map_zero]
  · rw [Function.comp_apply, Function.comp_apply, ← map_mul, hp.2.2, ← valueEqAlgebraMap]
    congr 1
    exact map_mul (BaseChange.toFunAlgebraMap ρ) (C.f a) (C.f b)

private theorem valueIdentity_39 {C C' : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring) {p p' : ℕ → R} (hp : IsPointInProof C p)
    (hp' : IsPointInProof C' p') (h : ∀ j, p j = valueImpl p' (Φ (C.f j))) : ∀ y ∈ C.ring, valueImpl p y = valueImpl p' (Φ y) := by
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  have hspanImpl : ∀ {D : MvPolynomialPolynomialConstBallData R g}, D.IsAdmissibleImpl → ∀ x ∈ D.ring, x ∈ Submodule.span R (Set.range D.f) :=
    fun hD x hx => (FinsumInductionImageSubsetRangeTheory.submoduleIff_30 hD x).1 hx
  intro y hy
  have hy' : y ∈ Algebra.adjoin R (Set.range C.f) := hy
  clear hy
  induction hy' using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    rw [valueIdentity_36 hC hp.2.1, h]
  | algebraMap r => rw [AlgEquiv.commutes, valueEqEval hC hp, valueEqEval hC' hp']
  | add x z _ _ hx hz => rw [map_add, valueIdentity_2, valueIdentity_2, hx, hz]
  | mul x z hx' hz' hx hz =>
    rw [map_mul, valueIdentity_60 hC hp (hspanImpl hC x hx') (hspanImpl hC z hz'),
      valueIdentity_60 hC' hp' (hspanImpl hC' _ (hmem x hx')) (hspanImpl hC' _ (hmem z hz')), hx, hz]

private theorem valueIdentity_61 {C C' : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl) {μ : Rˣ}
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.subsemiringDep C' μ Φ) {p : ℕ → R} (hp : IsPointInProof C p) :
    (∃! p', IsPointInProof C' p' ∧ ∀ j, p j = valueImpl p' (Φ (C.f j))) ∧
      ∀ p', IsPointInProof C' p' → (∀ j, p j = valueImpl p' (Φ (C.f j))) → ∀ y ∈ C.ring, valueImpl p y = valueImpl p' (Φ y) := by
  have hΦ := hiso.2
  have hmem : ∀ x ∈ C.ring, Φ x ∈ C'.ring := fun x hx => hΦ ▸ Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
  let E : C.ring ≃ₐ[R] C'.ring := (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ hΦ)
  have hE : ∀ x (hx : x ∈ C.ring), E.symm ⟨Φ x, hmem x hx⟩ = ⟨x, hx⟩ := fun x hx => by
    rw [AlgEquiv.symm_apply_eq]
    rfl
  obtain ⟨p', hp', hvImpl⟩ := isPointEqValue hC' ((toAffinePoint_14 C hC p hp).comp (E.symm : C'.ring →ₐ[R] C.ring))
  have key : ∀ x ∈ C.ring, valueImpl p x = valueImpl p' (Φ x) := fun x hx => by
    rw [← hvImpl ⟨Φ x, hmem x hx⟩, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hE x hx]
    rfl
  refine ⟨⟨p', ⟨hp', fun j => ?_⟩, fun p'' ⟨hp'', h''⟩ => ?_⟩,
    fun p'' hp'' h'' => valueIdentity_39 hC hC' hΦ hp hp'' h''⟩
  · rw [← key _ (Algebra.subset_adjoin ⟨j, rfl⟩), valueIdentity_36 hC hp.2.1]
  · have hagreeImpl := valueIdentity_39 hC hC' hΦ hp hp'' h''
    funext j
    have hj : C'.f j ∈ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) := hΦ ▸ Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨y, hy, hyjImpl⟩ := Subalgebra.mem_map.1 hj
    rw [AlgEquiv.coe_toAlgHom] at hyjImpl
    rw [← valueIdentity_36 hC' hp''.2.1, ← valueIdentity_36 hC' hp'.2.1, ← hyjImpl, ← hagreeImpl y hy, key y hy]

theorem valueIdentityHp : TagConditionCondition := by
  intro _ R _ g C hC
  exact ⟨isPointEqValue hC, fun p hp => ⟨⟨toAffinePoint_14 C hC p hp, fun _ => rfl⟩, valueIdentity_36 hC hp.2.1,
    fun _ hp' h => pIdentity_82 hC hp hp' h, fun S hc h => symMemGen hC hp S hc h,
    fun _ _ ρ => ⟨isPointGt hp ρ, fun y => valueEqAlgebraMap ρ p y⟩,
    fun _ _ _ hC' hiso => valueIdentity_61 hC hC' hiso hp⟩⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
