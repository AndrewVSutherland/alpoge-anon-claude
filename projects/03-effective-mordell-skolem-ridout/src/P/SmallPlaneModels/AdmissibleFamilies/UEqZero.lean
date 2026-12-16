module
public import P.SmallPlaneModels.ChartEquations.UnivEqCard
public import P.SmallPlaneModels.SectionLatticeNorms.LmulEqFinrank

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance instCharZeroInProof_3 (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem RelIndexCondition.pow {u : K} (hu : η.RelIndexCondition u) (k : ℕ) : η.RelIndexCondition (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem aevalIdentity_167 (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem injectiveAeval_3 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (aevalIdentity_167 Q).symm

omit [CharZero F] in
private theorem aevalIdentityEqZero_20 : η.aevalIdentity_20 0 = 0 := by
  simpa using aevalIdentityEqQ (η := η) (0 : F[X])

omit [CharZero F] in
private theorem aevalIdentityEqOne_6 : η.aevalIdentity_20 1 = 1 := by
  simpa using aevalIdentityEqQ (η := η) (1 : F[X])

private theorem rangeMonomialEqAevalIdentity (u : K) (j : ℕ) :
    (η.rangeMonomial u).coeff j = η.aevalIdentity_20 ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [rangeMonomial, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), aevalIdentityEqZero_20]

private theorem lmulEqOne (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.transcendentalEqFinrank = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem isIntegralLmul (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (isIntegralLmul_2 hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem RelIndexCondition.lmulCharpoly_3 {u : K} (hu : η.RelIndexCondition u) (j : ℕ) :
    η.RelIndexCondition ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  isIntegralLmul (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem RelIndexCondition.rangeMonomialAeval {u : K} (hu : η.RelIndexCondition u) :
    (η.rangeMonomial u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, rangeMonomialEqAevalIdentity]
  exact aevalEqMvPolynomial_3 (hu.lmulCharpoly_3 j)

theorem rangeMonomialIdentity (u : K) : (η.rangeMonomial u).natDegree = η.transcendentalEqFinrank := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [rangeMonomialEqAevalIdentity, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), aevalIdentityEqZero_20]
  · rw [rangeMonomialEqAevalIdentity, lmulEqOne, aevalIdentityEqOne_6]
    exact one_ne_zero

theorem rangeMonomialMonic (u : K) : (η.rangeMonomial u).Monic := by
  rw [Monic, leadingCoeff, rangeMonomialIdentity, rangeMonomialEqAevalIdentity, lmulEqOne, aevalIdentityEqOne_6]

theorem RelIndexCondition.aevalAevalEqZero_2 {u : K} (hu : η.RelIndexCondition u) : aevalAeval η.T u (η.rangeMonomial u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have hmapImpl : (η.rangeMonomial u).map (aeval (R := F) η.T).toRingHom =
      ((η.rangeMonomial u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.rangeMonomial u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [hmapImpl, aeval_map_algebraMap,
    hu.rangeMonomialAeval, Algebra.aeval_self_charpoly_lmul]

theorem AddSubmonoidTotalDegreeCondition.rangeMonomialLeMul {D : ℕ} {u : K} (hu : η.AddSubmonoidTotalDegreeCondition D u) (j : ℕ) :
    ((η.rangeMonomial u).coeff j).natDegree ≤ (η.transcendentalEqFinrank - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with submoduleInProof_696
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.transcendentalEqFinrank - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := isIntegralLmul _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [lmulEqFinrank] at h
  rw [rangeMonomialEqAevalIdentity]
  apply natDegreeLeD_3 (η := η)
  rw [aevalIdentity_167, aevalEqMvPolynomial_3 (hr.lmulCharpoly_3 j)]
  refine ⟨hr.lmulCharpoly_3 j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem RelIndexCondition.rangeEqRangeMonomial {u : K} (hu : η.RelIndexCondition u) {j : ℕ} (hj : j ≤ η.transcendentalEqFinrank) :
    ∑ i ∈ Finset.range j, (η.rangeMonomial u).coeff (η.transcendentalEqFinrank - i) * η.aevalIdentityTrace (u ^ (j - i)) =
      -(j : F[X]) * (η.rangeMonomial u).coeff (η.transcendentalEqFinrank - j) := by
  apply injectiveAeval_3 (η := η)
  unfold transcendentalEqFinrank at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, rangeMonomialEqAevalIdentity, aevalEqMvPolynomial_3 (hu.lmulCharpoly_3 _),
    ← rangeEqLmul (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, rangeMonomialEqAevalIdentity, aevalEqMvPolynomial_3 (hu.lmulCharpoly_3 _), ← (hu.pow _).algebraMapEqAeval_2]

theorem RelIndexCondition.lamIdentity_9 {u : K} (hu : η.RelIndexCondition u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.transcendentalEqFinrank * aeval (AdjoinSimple.gen F η.T) ((η.rangeMonomial u).coeff 0) := by
  rw [rangeMonomialEqAevalIdentity, aevalEqMvPolynomial_3 (hu.lmulCharpoly_3 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem RelIndexCondition.rangeMonomialIdentity_4 {u : K} (hu : η.RelIndexCondition u) (c : F) (j : ℕ) :
    (η.rangeMonomial (c • u)).coeff j = c ^ (η.transcendentalEqFinrank - j) • (η.rangeMonomial u).coeff j := by
  have hcu : η.RelIndexCondition (c • u) := IsIntegral.smul c hu
  apply injectiveAeval_3 (η := η)
  rw [rangeMonomialEqAevalIdentity, rangeMonomialEqAevalIdentity, aevalEqMvPolynomial_3 (hcu.lmulCharpoly_3 j), ← algebraMap_smul F⟮η.T⟯ c u,
    lmulEqFinrank, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), aevalEqMvPolynomial_3 (hu.lmulCharpoly_3 j),
    Algebra.smul_def, map_pow]
  rfl

theorem RelIndexCondition.uEqZero_8 {u : K} (hu : η.RelIndexCondition u)
    (h : ∀ j, j < η.transcendentalEqFinrank → η.aevalIdentityTrace (u ^ (j + 1)) = 0) : u = 0 := by
  refine uEqZero_9 (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).algebraMapEqAeval_2, h j hj, map_zero]

end Frame

end Arithmetic.CurveReduction
