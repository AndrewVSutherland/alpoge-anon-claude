import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.MulEqDiagonal

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData
open Matrix Polynomial Top.TopAdjoinIUnionTheory IntermediateField
open Top (dualNumber)

theorem finiteDimensionalLeNatDegree (D : ℕ) (s : Finset ℂ) (h : ∀ a ∈ s, IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ D) :
    Module.finrank ℚ (adjoin ℚ (s : Set ℂ)) ≤ D ^ s.card := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.coe_empty, adjoin_empty, IntermediateField.finrank_bot]; rfl
  | cons a s _ ih =>
    rw [Finset.coe_cons, ← Set.singleton_union, adjoin_union, Finset.card_cons, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (Finset.mem_cons_self _ _)).1).trans_le
      (h a (Finset.mem_cons_self _ _)).2) (ih fun b m => h b (Finset.mem_cons_of_mem m)))
theorem powIdentityFactorial : PrimeFiniteDimensionalCondition := fun charPIsLocalRing_2 mvPolynomialEqEval_4 subInProof_6 n => by
  classical
  obtain ⟨w, finsuppStrictBound, hw⟩ := powIdentity_6 ((n + 2) ^ (n + 2))
  refine ⟨n.factorial * w, mul_pos n.factorial_pos finsuppStrictBound, fun δ e N e0 inlInr_2 s d h => ?_⟩
  have pairIdentity : δ.charpoly * (X ^ 2 - C (-1)) ≠ 0 := (δ.charpoly_monic.mul (monic_X_pow_sub_C _ two_ne_zero)).ne_zero
  have dg : (δ.charpoly * (X ^ 2 - C (-1))).natDegree ≤ n + 2 := natDegree_mul_le.trans_eq (by
    rw [charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_X_pow_sub_C])
  have ch : ∀ a ∈ rtImpl δ, aeval a δ.charpoly = 0 := fun a => mulEqDiagonal_2 (aeval_self_charpoly δ)
  generalize hf : δ.charpoly * (X ^ 2 - C (-1)) = f at pairIdentity dg
  have it : ∀ a ∈ f.rootSet ℂ, IsIntegral ℚ a := fun a m => IsAlgebraic.isIntegral ⟨f, pairIdentity, (mem_rootSet.1 m).2⟩
  haveI := finiteDimensional_adjoin it
  have fr : Module.finrank ℚ (adjoin ℚ (f.rootSet ℂ)) ≤ (n + 2) ^ (n + 2) :=
    (finiteDimensionalLeNatDegree (n + 2) (f.aroots ℂ).toFinset fun a m => ⟨it a m, (natDegree_le_of_dvd (minpoly.dvd ℚ a (mem_rootSet.1 m).2) pairIdentity).trans dg⟩).trans
      (Nat.pow_le_pow_right (by omega) ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans dg))))
  have st : ∀ σ : valuationSubringArithmeticAction, ∀ x ∈ adjoin ℚ (f.rootSet ℂ), σ x ∈ adjoin ℚ (f.rootSet ℂ) := fun σ =>
    (adjoin_le_iff (T := (adjoin ℚ (f.rootSet ℂ)).comap (subringMonomial σ))).2 fun a m => subset_adjoin _ _ (onePointSubfield_5 σ m)
  have iffIdealMemSpanSingleton : Complex.I ∈ adjoin ℚ (f.rootSet ℂ) := subset_adjoin _ _ (mem_rootSet.2 ⟨pairIdentity, by simp [← hf]⟩)
  have matrixInProof_6 : ∀ a ∈ rtImpl δ, a ∈ adjoin ℚ (f.rootSet ℂ) := fun a m => subset_adjoin _ _ (mem_rootSet.2 ⟨pairIdentity, by
    rw [← hf, map_mul, ch a m, zero_mul]⟩)
  generalize adjoin ℚ (f.rootSet ℂ) = L at *
  have sp : ∀ a ∈ rtImpl δ, a ∈ spectrum ℂ (δ.map (algebraMap ℚ ℂ)) := fun a m => Matrix.mem_spectrum_iff_isRoot_charpoly.2 (by
    rw [charpoly_map, IsRoot, eval_map_algebraMap, ch a m])
  have a0 : ∀ a ∈ rtImpl δ, a ≠ 0 := fun a m z => (spectrum.zero_mem_iff ℂ).1 (z ▸ sp a m)
    (((isUnit_iff_isUnit_det δ).2 d.isUnit).map (algebraMap ℚ ℂ).mapMatrix)
  have ex : ∀ a ∈ rtImpl δ, ∃ b ∈ L, b ^ e = a ^ n.factorial := fun a m => subInProof_6 L _ e iffIdealMemSpanSingleton (pow_mem (matrixInProof_6 a m) _) ‹_› e0 fun τ t => by
    haveI : Finite {b : ℂ | b ^ e = a} := (nthRoots e a).finite_toSet.subset fun b x => (mem_nthRoots e0).2 x
    haveI := finiteDimensional_adjoin (K := ℚ) (S := {b : ℂ | b ^ e = a}) fun b x => IsIntegral.of_pow e0
      ((show b ^ e = a from x) ▸ ⟨_, δ.charpoly_monic, ch a m⟩)
    obtain ⟨p, v, c, o, q⟩ := charPIsLocalRing_2 L (L ⊔ adjoin ℚ {b : ℂ | b ^ e = a}) τ N inferInstance le_sup_left t inlInr_2
    obtain ⟨_, J, hJImpl⟩ := o.1
    obtain ⟨g, hg⟩ := h p c
    let ι : ℚ_[p] →+* ℂ := J.symm.toRingHom.comp (algebraMap ℚ_[p] ℂ_[p])
    have singleMembership : (v.σ : ℂ →+* ℂ).comp ι = ι := RingHom.ext fun x => sub_eq_zero.1 (v.ν.eq_zero.1 ((v.ν.nonneg _).eq_of_not_lt' fun l => by
      obtain ⟨r, y⟩ := Padic.rat_dense _ x l
      have z : v.ν (ι x - r) = ‖x - r‖ := by
        rw [hJImpl, ← map_ratCast ι, ← map_sub]
        exact (congrArg norm (J.apply_symm_apply _)).trans (norm_algebraMap' _ _)
      have := subStrictBound_2 v.sumLeMul (((v.fr _).1.trans z).trans_lt y) (z.trans_lt y)
      rw [map_sub v.σ, map_ratCast, sub_sub_sub_cancel_right] at this
      exact this.false))
    have k := sp a m
    rw [show δ.map (algebraMap ℚ ℂ) = g.map ι ^ e from ((Matrix.ext fun _ _ => (map_ratCast ι _).symm).trans
      (congrArg ι.mapMatrix hg.symm)).trans (map_pow ι.mapMatrix g e), spectrum.map_pow_of_pos _ e0] at k
    obtain ⟨β, x, rfl⟩ := k
    have z := (g.map ι).charpoly_monic.ne_zero
    have valuationLtOne_3 := mapsToIdentity (σ := v.σ) (S := (g.map ι).charpoly.roots.toFinset) (n := n) ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans_eq (by simp))) (fun b y => by
        rw [Multiset.mem_toFinset, mem_roots z, charpoly_map, IsRoot, eval_map] at y ⊢
        have := hom_eval₂ g.charpoly ι (v.σ : ℂ →+* ℂ) b
        rw [singleMembership, y, map_zero] at this
        exact this.symm) (Multiset.mem_toFinset.2 ((mem_roots z).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 x)))
    have r : ∀ i : ℕ, (v.σ ^ i) β ^ e = β ^ e := fun i => (map_pow _ _ _).symm.trans ((rangeIdentity_2 L).pow_mem o.aevalEqU i _ (matrixInProof_6 _ m))
    refine ⟨∏ i ∈ Finset.range n.factorial, (v.σ ^ i) β, by
      rw [← Finset.prod_pow, Finset.prod_congr rfl fun i _ => r i, Finset.prod_const, Finset.card_range], ?_⟩
    rw [← q _ (prod_mem fun i _ => le_sup_right (α := dualNumber) (subset_adjoin ℚ _ (r i))), map_prod]
    refine mul_right_cancel₀ (b := β) (fun y => a0 _ m (by simp only [y, zero_pow e0.ne'])) ?_
    have := (Finset.prod_range_succ' (fun i => (v.σ ^ i) β) n.factorial).symm.trans (Finset.prod_range_succ _ _)
    simp only [valuationLtOne_3, pow_succ'] at this
    exact this
  choose! B hB eB using ex
  have constantZeroImpl : ∀ a ∈ rtImpl δ, B a ≠ 0 := fun a m z => pow_ne_zero _ (a0 a m) (by rw [← eB a m, z, zero_pow e0.ne'])
  obtain ⟨P, hP⟩ := mvPolynomialEqEval_4 (minpoly ℚ δ) (fun a => B a ^ w) fun σ a m => (map_pow _ _ _).trans
    (hw L fr _ (st σ _ (hB a m)) _ (hB _ (onePointSubfield_5 σ m)) e e0 (constantZeroImpl _ (onePointSubfield_5 σ m)) (by rw [← map_pow, eB a m, eB _ (onePointSubfield_5 σ m), map_pow]))
  refine ⟨P, ?_, fun a m => ⟨hP a m ▸ pow_ne_zero _ (constantZeroImpl a m), fun b m' m'' => ?_⟩⟩
  · have := minpoly.dvd_iff.1 ((map_dvd_map' (algebraMap ℚ ℂ)).1 (polynomialDvdP s (P := (P ^ e - X ^ (n.factorial * w)).map _) fun a m => by
      rw [eval_map_algebraMap, map_sub, map_pow, map_pow, aeval_X, hP a m, pow_right_comm, eB a m, pow_mul, sub_self]))
    rwa [map_sub, map_pow, map_pow, aeval_X, sub_eq_zero] at this
  · rw [hP a m, hP b m', hP _ m'', ← mul_pow]
    exact hw L fr _ (hB _ m'') _ (mul_mem (hB a m) (hB b m')) e e0 (mul_ne_zero (constantZeroImpl a m) (constantZeroImpl b m'))
      (by rw [mul_pow, eB a m, eB b m', eB _ m'', mul_pow])

end PureShimura.SpecialPointFrobenius.SubgroupMatRangeMatData
