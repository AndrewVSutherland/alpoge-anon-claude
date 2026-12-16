import P.TranscendenceValuations.BoundedComplexityLifts.Grp
import P.TranscendenceValuations.BoundedComplexityLifts.FiniteDimensionalFinrankCondition
import P.TranscendenceValuations.BoundedComplexityLifts.CoeffUniqueAlgEquivSymmLeadingCoeff
import P.TranscendenceValuations.BoundedComplexityLifts.PowEqNatAbs
import P.TranscendenceValuations.BoundedComplexityLifts.IsTranscendenceBasisEqTrdeg
import P.TranscendenceValuations.BoundedComplexityLifts.AevalRenameCardEqFintypeCard
set_option autoImplicit false
noncomputable section
namespace GrpLeadingCoeffNeZeroTheory.UniqueAlgEquivFinprodInductionTheory
open Polynomial NumberField Height Module IntermediateField
open GrpAlgebraicClosureTheory (AlgebraicNumbersImpl affineHeightEqLogHeight)
open EffectiveElimination (T Le cMFieldProperties cardLeMinpoly boxInProof)
variable {g : ℕ} {a : AlgebraicNumbersImpl}
theorem matrixIffNatDegree : matrixInProof_2 g a ↔ ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ g ∧ expLeY p ≤ 2 ^ g ∧ aeval a p = 0 :=
  ⟨fun ⟨H, u, b, c⟩ => by
    obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    exact ⟨p, fun z => u (by rw [z, map_zero]), totalDegreeIffNatDegree.1 b.1, supportIdentity_22.symm.trans_le b.2, (mvPolynomialEqAeval_18 _).symm.trans c⟩,
  fun ⟨p, u, b, c, d⟩ => ⟨valuationStrictBound p, (map_ne_zero_iff _ (AlgEquiv.injective _)).2 u, ⟨totalDegreeIffNatDegree.2 b, supportIdentity_22.trans_le c⟩, (mvPolynomialEqAeval_18 _).trans d⟩⟩
theorem matrixInProof_455 (h : CardNatAbsCondition g a) : matrixInProof_2 (g + 2) a := let ⟨p, u, b, c, d⟩ := h; matrixIffNatDegree.2 ⟨p, u, by omega, powBoundInProof_179 b c, d⟩
theorem logLeFinrank (g : ℕ) : ∃ s : Finset AlgebraicNumbersImpl, {a | matrixInProof_2 g a} = ↑s ∧ s.card ≤ T 10 g := by
  classical
  have c := EffectiveElimination.B.LtRootMultiplicityIffIsRootIterateTheory.isTranscendenceBasisEqTrdeg Unit g
  have f := Set.finite_of_encard_le_coe c
  rw [f.encard_eq_coe_toFinset_card, Nat.cast_le, Fintype.card_unique] at c
  have t : T 8 (g + 1) ≤ T 9 g := (EffectiveElimination.succPowLePowRightLe 8 ((Nat.add_right_comm _ _ _).trans_le (EffectiveElimination.addBound_393 1 _))).trans_eq (EffectiveElimination.addIdentity_19 8 1 _)
  refine ⟨(f.toFinset.biUnion fun H => ((MvPolynomial.uniqueAlgEquiv ℤ Unit H).aroots AlgebraicNumbersImpl).toFinset).filter (matrixInProof_2 g),
    Set.ext fun a => ⟨fun h => Finset.mem_coe.2 (Finset.mem_filter.2 ⟨?_, h⟩), fun h => (Finset.mem_filter.1 (Finset.mem_coe.1 h)).2⟩,
    (Finset.card_filter_le _ _).trans ((Finset.card_biUnion_le_card_mul _ _ g fun H m => ?_).trans
      (cMFieldProperties 1 9 ((Le.subInProof_2 (c.trans t)).mul (Le.subInProof_2 (cardLeMinpoly 9 le_rfl)))))⟩
  · obtain ⟨p, u, b, c, d⟩ := matrixIffNatDegree.1 h
    refine Finset.mem_biUnion.2 ⟨valuationStrictBound p, f.mem_toFinset.2 ⟨totalDegreeIffNatDegree.2 b, supportIdentity_22.trans_le c⟩, ?_⟩
    rw [AlgEquiv.apply_symm_apply, Multiset.mem_toFinset, mem_aroots]
    exact ⟨u, d⟩
  · obtain ⟨p, rfl⟩ := (MvPolynomial.uniqueAlgEquiv ℤ Unit).symm.surjective H
    rw [AlgEquiv.apply_symm_apply]
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (totalDegreeIffNatDegree.1 (f.mem_toFinset.1 m).1)))
theorem supIdentity {K : Type} [Field K] [NumberField K] (x : K) (φ : K →+* ℂ) : ‖φ x‖ ≤ mulHeight₁ x := by
  classical
  rw [NumberField.mulHeight₁_eq, ← InfinitePlace.apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ (InfinitePlace.mk φ)), mul_assoc]
  exact ((le_max_left _ 1).trans (le_self_pow₀ (le_max_right _ _) InfinitePlace.mult_pos.ne')).trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun _ _ =>
      one_le_pow₀ (le_max_right _ _)) (finprod_induction (1 ≤ ·) le_rfl (fun _ _ => one_le_mul_of_one_le_of_one_le) fun _ => le_max_right _ _)))
theorem pNeNatDegree_2 {K : Type} [Field K] [NumberField K] {x : K} (r : finrank ℚ K ≤ T 12 g) (h : logHeight₁ x ≤ g * finrank ℚ K) :
    ∃ p : ℤ[X], p ≠ 0 ∧ p.natDegree ≤ T 19 g ∧ (∀ i, (p.coeff i).natAbs ≤ T 19 g) ∧ aeval x p = 0 := by
  have b : mulHeight₁ x ≤ (3 ^ (g * finrank ℚ K) : ℕ) := by
    rw [← Real.exp_log (mulHeight₁_pos x)]
    refine (Real.exp_le_exp.2 h).trans ?_
    rw [← Nat.cast_mul, ← Real.exp_one_pow, Nat.cast_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) _
  have logInProof_23 : Le 3 (T 12 g) (3 ^ (g * finrank ℚ K)) := Le.pow Le.ackBound ((Le.subInProof_2 (cardLeMinpoly 12 le_rfl)).mul (Le.subInProof_2 r))
  have H1 : 1 ≤ 3 ^ (g * finrank ℚ K) := Nat.one_le_pow _ _ three_pos
  generalize 3 ^ (g * finrank ℚ K) = H at b logInProof_23 H1
  obtain ⟨n, n0, l, i⟩ := exists_nat_le_mulHeight₁ x
  obtain ⟨d, c⟩ := PureShimuraBounds.K.CastNeZeroValInjectiveTheory.aevalEquivEqMinpoly i (Nat.mul_le_mul H1 H1) fun φ => by
    rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast, Nat.cast_mul]
    exact mul_le_mul (l.trans b) ((supIdentity x φ).trans b) (norm_nonneg _) (Nat.cast_nonneg _)
  refine ⟨(minpoly ℤ ((n : K) * x)).comp (C (n : ℤ) * X), fun z => ?_, (natDegree_le_iff_coeff_eq_zero.2 fun j u => ?_).trans (d.trans (boxInProof r)),
    fun j => ?_, by simp [aeval_comp]⟩
  · have := comp_C_mul_X_coeff (p := minpoly ℤ ((n : K) * x)) (r := n) (n := (minpoly ℤ ((n : K) * x)).natDegree)
    rw [z, coeff_zero, (minpoly.monic i).coeff_natDegree, one_mul] at this
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 n0) this.symm
  · rw [comp_C_mul_X_coeff, coeff_eq_zero_of_natDegree_lt u, zero_mul]
  rw [comp_C_mul_X_coeff]
  rcases lt_or_ge (minpoly ℤ ((n : K) * x)).natDegree j with u | u
  · simp [coeff_eq_zero_of_natDegree_lt u]
  have c' := c j
  rw [← Int.natCast_natAbs, Nat.cast_le] at c'
  rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
  refine (Nat.mul_le_mul c' (Nat.pow_le_pow_left (Nat.cast_le.1 (l.trans b)) j)).trans ((mul_assoc _ _ _).trans_le (cMFieldProperties 7 12 ?_))
  exact ((logInProof_23.mul logInProof_23).pow (Le.subInProof_2 r)).mul (((Le.subInProof_2 r).pow (Le.subInProof_2 r)).mul (logInProof_23.pow (Le.subInProof_2 ((u.trans d).trans r))))
end GrpLeadingCoeffNeZeroTheory.UniqueAlgEquivFinprodInductionTheory
namespace GrpLeadingCoeffNeZeroTheory
open UniqueAlgEquivFinprodInductionTheory Polynomial Module IntermediateField
open GrpAlgebraicClosureTheory (AlgebraicNumbersImpl affineHeightEqLogHeight)
open EffectiveElimination (T Le cMFieldProperties cardLeMinpoly boxInProof)
theorem ackBound : PrimrecPrimrecRelCondition_2 := fun g => by
  obtain ⟨s, e, c⟩ := logLeFinrank g
  choose! P p0 p1 p2 p3Impl using fun a (h : matrixInProof_2 g a) => matrixIffNatDegree.1 h
  have q : ∀ z ∈ s, ∃ q : ℚ[X], q ≠ 0 ∧ q.natDegree ≤ g ∧ aeval z q = 0 := fun z m => ⟨(P z).map (algebraMap ℤ ℚ),
    (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 (p0 z (e.ge m)), natDegree_map_le.trans (p1 z (e.ge m)),
    (aeval_map_algebraMap ℚ z _).trans (p3Impl z (e.ge m))⟩
  have fd : FiniteDimensional ℚ (intermediateFieldAlgebraicNumbers_2 g) := by
    rw [intermediateFieldAlgebraicNumbers_2, e]
    exact finiteDimensional_adjoin fun z m => let ⟨q, a, _, b⟩ := q z m; IsAlgebraic.isIntegral ⟨q, a, b⟩
  have r : finrank ℚ (intermediateFieldAlgebraicNumbers_2 g) ≤ T 12 g := by
    rw [intermediateFieldAlgebraicNumbers_2, e]
    exact (UniqueAlgEquivFinprodInductionTheory.uNeFinrank s q).trans (cMFieldProperties 2 10 ((Le.subInProof_2 (cardLeMinpoly 10 le_rfl)).pow (Le.subInProof_2 c)))
  haveI existsNumberFieldFinrank : NumberField (intermediateFieldAlgebraicNumbers_2 g) := { to_finiteDimensional := fd }
  have hq : ∀ x : intermediateFieldAlgebraicNumbers_2 g, affineHeightEqLogHeight x.1 = Height.logHeight₁ x / finrank ℚ (intermediateFieldAlgebraicNumbers_2 g) := GrpAlgebraicClosureTheory.xMemCard.heightIdentity_8 ⟨intermediateFieldAlgebraicNumbers_2 g, fd⟩
  have d0 : (0 : ℝ) < finrank ℚ (intermediateFieldAlgebraicNumbers_2 g) := Nat.cast_pos.2 finrank_pos
  have ev : ∀ (x : (intermediateFieldAlgebraicNumbers_2 g)) (p : ℤ[X]), aeval x.1 p = (aeval x p).1 := aeval_algHom_apply (algebraMap (intermediateFieldAlgebraicNumbers_2 g) AlgebraicNumbersImpl).toIntAlgHom
  have m : ∀ a, matrixInProof_2 g a → a ∈ (intermediateFieldAlgebraicNumbers_2 g) := fun a h => subset_adjoin ℚ {a | matrixInProof_2 g a} h
  have z : ∀ a h, aeval (⟨a, m a h⟩ : (intermediateFieldAlgebraicNumbers_2 g)) (P a) = 0 := fun a h => Subtype.ext ((ev _ _).symm.trans (p3Impl a h))
  refine ⟨by rw [e, Set.encard_coe_eq_coe_finsetCard]; exact Nat.cast_le.2 c,
    fun a h => (hq ⟨a, m a h⟩).trans_le ((div_le_iff₀ d0).2 (ht (p0 a h) (z a h) (p2 a h))), fun a u h => ?_,
    fun _ => matrixInProof_455, fun n h => ⟨MvPolynomial.X () - MvPolynomial.C n, fun o => ?_, ?_, by simp⟩, fun a h => ?_,
    existsNumberFieldFinrank, boxInProof r, ?_⟩
  · obtain ⟨p, a0, a1, a2, a3⟩ := pNeNatDegree_2 (K := (intermediateFieldAlgebraicNumbers_2 g)) (x := ⟨a, u⟩) r ((div_le_iff₀ d0).1 ((hq ⟨a, u⟩).symm.trans_le h))
    exact EffectiveElimination.B.Z.exceptionalInProof_2 (matrixInProof_455 ⟨p, a0, a1, a2, (ev ⟨a, u⟩ p).trans (congrArg Subtype.val a3)⟩) (cMFieldProperties 1 19 ((Le.subInProof_2 le_rfl).add Le.ackBound))
  · simpa using congrArg (MvPolynomial.eval fun _ => n + 1) o
  · rcases g with _ | g
    · rw [show n = 0 by omega, map_zero, sub_zero]; exact EffectiveElimination.B.Z.mvPolynomialBound_3 _
    · exact EffectiveElimination.B.Z.boundedDegree_17 (EffectiveElimination.B.Z.boundedDegree_10 (EffectiveElimination.B.Z.mvPolynomialBound_3 _)) (EffectiveElimination.B.Z.boundedDegreeMvPolynomial_6 (h.trans Nat.lt_two_pow_self.le))
  · rw [← InfiniteGalois.fixedField_fixingSubgroup (intermediateFieldAlgebraicNumbers_2 g), mem_fixedField_iff]
    exact fun σ u => h σ fun c v => (IntermediateField.mem_fixingSubgroup_iff _ _).1 u c (m c v)
  · have n : ∀ j, matrixInProof_2 g (s.equivFin.symm j).1 := fun j => e.ge (s.equivFin.symm j).2
    refine (metricStrictBound (K := (intermediateFieldAlgebraicNumbers_2 g)) (h := 2 ^ g) (t := T 12 g) (fun j => ((P (s.equivFin.symm j).1).leadingCoeff : (intermediateFieldAlgebraicNumbers_2 g)) * ⟨_, m _ (n j)⟩)
      (fun j => int (z _ (n j))) (fun φ ψ u => adjoin_algHom_ext ℚ fun x v => ?_)
      (fun φ j => (conj (p0 _ (n j)) (z _ (n j)) φ).trans (Nat.cast_le.2 (p2 _ (n j)))) (le_trans (by norm_num) (EffectiveElimination.containsSpecialLinear 12 g)) (boxInProof c)
      (cMFieldProperties 2 0 (Le.pow Le.ackBound (Le.subInProof_2 (cardLeMinpoly 0 le_rfl)))) r).trans (cMFieldProperties 4 12 (Le.pow Le.ackBound ((Le.subInProof_2 le_rfl).pow Le.ackBound)))
    have := u (s.equivFin ⟨x, e.le v⟩)
    simp only [Equiv.symm_apply_apply, map_mul, map_intCast] at this
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 (leadingCoeff_ne_zero.2 (p0 x v))) this
end GrpLeadingCoeffNeZeroTheory
