module
public import P.SerreUniformityBounds.PeriodLatticeEstimates.CorollariesCondition3

@[expose] public section

namespace Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3

open MvPolynomial Height Real Module NumberField

variable {K : Type} [Field K] {ι : Type}

private noncomputable def finsuppMapDomain (D : ℕ) (m : ι →₀ ℕ) : Option ι →₀ ℕ :=
  m.mapDomain some + Finsupp.single none (D - m.degree)

private lemma finsuppMapDomainApplyOfInjectiveEq (D : ℕ) (m : ι →₀ ℕ) (i : ι) : finsuppMapDomain D m (some i) = m i := by
  simp [finsuppMapDomain, Finsupp.mapDomain_apply_of_injective (Option.some_injective ι) m i]

private lemma injectiveInProof_50 (D : ℕ) : Function.Injective (finsuppMapDomain (ι := ι) D) := by
  intro m m' h
  ext i
  rw [← finsuppMapDomainApplyOfInjectiveEq D m i, ← finsuppMapDomainApplyOfInjectiveEq D m' i, h]

private lemma degreeEqD_2 {D : ℕ} {m : ι →₀ ℕ} (hm : m.degree ≤ D) :
    (finsuppMapDomain D m).degree = D := by
  simp only [finsuppMapDomain, map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
  omega

private noncomputable def polynomialMvPolynomial_35 (P : MvPolynomial ι ℤ) : MvPolynomial (Option ι) K :=
  ∑ m ∈ P.support, monomial (finsuppMapDomain P.totalDegree m) (P.coeff m : K)

private lemma isHomogeneousTotalDegree_2 (P : MvPolynomial ι ℤ) :
    (polynomialMvPolynomial_35 (K := K) P).IsHomogeneous P.totalDegree :=
  IsHomogeneous.sum _ _ _ fun _ hm =>
    isHomogeneous_monomial _ (degreeEqD_2 (le_totalDegree hm))

private lemma prodIdentity_110 (D : ℕ) (m : ι →₀ ℕ) (α : ι → K) :
    (finsuppMapDomain D m).prod (fun n e => (fun i : Option ι => i.elim 1 α) n ^ e) =
      m.prod fun i e => α i ^ e := by
  rw [finsuppMapDomain, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp only [Finsupp.prod_single_index, Option.elim_none, Option.elim_some, one_pow, pow_zero, mul_one]

private lemma evalEqAeval_38 (P : MvPolynomial ι ℤ) (α : ι → K) :
    eval (fun i : Option ι => i.elim 1 α) (polynomialMvPolynomial_35 P) = aeval α P := by
  rw [polynomialMvPolynomial_35, map_sum, aeval_def, eval₂_eq]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, prodIdentity_110, Finsupp.prod]
  simp

private lemma coeffTotalDegree_2 (P : MvPolynomial ι ℤ) (m : ι →₀ ℕ) :
    (polynomialMvPolynomial_35 (K := K) P).coeff (finsuppMapDomain P.totalDegree m) = (P.coeff m : K) := by
  classical
  rw [polynomialMvPolynomial_35, coeff_sum]
  simp_rw [coeff_monomial, (injectiveInProof_50 _).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.mp h, Int.cast_zero]

open scoped Classical in
private lemma supportImage_2 (P : MvPolynomial ι ℤ) :
    (polynomialMvPolynomial_35 (K := K) P).support ⊆ P.support.image (finsuppMapDomain P.totalDegree) := by
  classical
  refine support_sum.trans (Finset.biUnion_subset.mpr fun m hm => ?_)
  exact (support_monomial_subset).trans (Finset.singleton_subset_iff.mpr (Finset.mem_image_of_mem _ hm))

private lemma natAbsIsNonarchimedean_2 (v : AbsoluteValue K ℝ) (n : ℤ) : v (n : K) ≤ |(n : ℝ)| := by
  have hnatImpl : ∀ k : ℕ, v (k : K) ≤ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      calc v ((k : K) + 1) ≤ v k + v 1 := v.add_le _ _
        _ ≤ k + 1 := by rw [map_one]; linarith
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · simpa using hnatImpl k
  · simpa [map_neg_eq_map] using hnatImpl k

open scoped Classical in
private lemma addMonoidAlgebraCoeff (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) :
    (AddMonoidAlgebra.coeff (polynomialMvPolynomial_35 (K := K) P)).sum (fun _ c => v c) ≤
      ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
  classical
  calc (AddMonoidAlgebra.coeff (polynomialMvPolynomial_35 (K := K) P)).sum (fun _ c => v c)
      = ∑ d ∈ (polynomialMvPolynomial_35 (K := K) P).support, v ((polynomialMvPolynomial_35 (K := K) P).coeff d) := rfl
    _ ≤ ∑ d ∈ P.support.image (finsuppMapDomain P.totalDegree), v ((polynomialMvPolynomial_35 (K := K) P).coeff d) :=
        Finset.sum_le_sum_of_subset_of_nonneg (supportImage_2 P) fun _ _ _ => by positivity
    _ = ∑ m ∈ P.support, v ((P.coeff m : ℤ) : K) := by
        rw [Finset.sum_image fun a _ b _ h => injectiveInProof_50 _ h]
        simp_rw [coeffTotalDegree_2]
    _ ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := Finset.sum_le_sum fun m _ => natAbsIsNonarchimedean_2 v _

private noncomputable def mvPolynomialInProof_698 (P : MvPolynomial ι ℤ) : Fin 2 → MvPolynomial (Option ι) K :=
  ![polynomialMvPolynomial_35 P, X none ^ P.totalDegree]

private lemma mvPolynomialInProof_963 (P : MvPolynomial ι ℤ) (j : Fin 2) :
    (mvPolynomialInProof_698 (K := K) P j).IsHomogeneous P.totalDegree := by
  fin_cases j
  · exact isHomogeneousTotalDegree_2 P
  · simpa [mvPolynomialInProof_698] using (isHomogeneous_X K (none : Option ι)).pow P.totalDegree

private lemma evalEqAeval_42 (P : MvPolynomial ι ℤ) (α : ι → K) :
    (fun j => eval (fun i : Option ι => i.elim 1 α) (mvPolynomialInProof_698 P j)) = ![aeval α P, 1] := by
  ext j
  fin_cases j
  · simp [mvPolynomialInProof_698, evalEqAeval_38]
  · simp [mvPolynomialInProof_698]

private lemma supportCoeff_31 (P : MvPolynomial ι ℤ) {d : Option ι →₀ ℕ}
    (hd : d ∈ (polynomialMvPolynomial_35 (K := K) P).support) : ∃ n : ℤ, (polynomialMvPolynomial_35 (K := K) P).coeff d = n := by
  classical
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp (supportImage_2 P hd)
  exact ⟨_, coeffTotalDegree_2 P m⟩

private lemma addMonoidAlgebraEqOne (v : AbsoluteValue K ℝ) (i : Option ι) (D : ℕ) :
    (AddMonoidAlgebra.coeff (X i ^ D : MvPolynomial (Option ι) K)).sum (fun _ c => v c) = 1 := by
  classical
  change ∑ d ∈ (X i ^ D : MvPolynomial (Option ι) K).support, v ((X i ^ D : MvPolynomial (Option ι) K).coeff d) = 1
  rw [X_pow_eq_monomial, support_monomial, ite_eq_right one_ne_zero, Finset.sum_singleton, coeff_monomial,
    ite_eq_left rfl, map_one]

private lemma supportMvPolynomial (P : MvPolynomial ι ℤ) (j : Fin 2) {d : Option ι →₀ ℕ}
    (hd : d ∈ (mvPolynomialInProof_698 (K := K) P j).support) : ∃ n : ℤ, (mvPolynomialInProof_698 (K := K) P j).coeff d = n := by
  classical
  fin_cases j
  · exact supportCoeff_31 P hd
  · simp only [mvPolynomialInProof_698, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hd ⊢
    rw [coeff_X_pow]
    split_ifs
    · exact ⟨1, by simp⟩
    · exact ⟨0, by simp⟩

variable [NumberField K]

private lemma maxMulHeightBound (P : MvPolynomial ι ℤ) (hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)|) :
    max (mulHeightBound (mvPolynomialInProof_698 (K := K) P)) 1 ≤ (∑ m ∈ P.support, |(P.coeff m : ℝ)|) ^ finrank ℚ K := by
  set S := ∑ m ∈ P.support, |(P.coeff m : ℝ)|
  have hpowImpl : 1 ≤ S ^ finrank ℚ K := one_le_pow₀ hS
  refine max_le ?_ hpowImpl
  rw [mulHeightBound_eq]
  have hnon : (∏ᶠ v : AdmissibleAbsValues.nonarchAbsVal (K := K),
      ⨆ j, max (⨆ s : (mvPolynomialInProof_698 (K := K) P j).support, v.val ((mvPolynomialInProof_698 (K := K) P j).coeff s)) 1) = 1 := by
    calc _ = ∏ᶠ _ : AdmissibleAbsValues.nonarchAbsVal (K := K), (1 : ℝ) := finprod_congr fun v => ?_
      _ = 1 := finprod_one
    have hvImpl := AdmissibleAbsValues.isNonarchimedean v.val v.prop
    refine le_antisymm (ciSup_le fun j => max_le (Real.iSup_le (fun s => ?_) zero_le_one) le_rfl) ?_
    · obtain ⟨n, hn⟩ := supportMvPolynomial P j s.prop
      rw [hn]
      exact hvImpl.apply_intCast_le_one (by simp) (map_one _) (map_neg_eq_map _) 
    · exact Finite.le_ciSup_of_le 0 (le_max_right _ _)
  have hExpBound_8 : (AdmissibleAbsValues.archAbsVal.map fun v : AbsoluteValue K ℝ =>
      ⨆ j, (AddMonoidAlgebra.coeff (mvPolynomialInProof_698 (K := K) P j)).sum (fun _ c => v c)).prod ≤ S ^ finrank ℚ K := by
    calc _ ≤ (AdmissibleAbsValues.archAbsVal.map fun _ : AbsoluteValue K ℝ => S).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ => Real.iSup_nonneg fun j => Finsupp.sum_nonneg' fun _ => by positivity)
            (fun v _ => ciSup_le fun j => ?_)
      _ = S ^ finrank ℚ K := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← totalWeight_eq_finrank]
          rfl
    fin_cases j
    · exact addMonoidAlgebraCoeff v P
    · simpa [mvPolynomialInProof_698, addMonoidAlgebraEqOne] using hS
  rw [hnon, mul_one]
  exact hExpBound_8

theorem eqOrNeSupport : NumberFieldMvPolynomialCondition_92 := by
  intro K _ _ ι _ α P
  rcases eq_or_ne P 0 with rfl | hP
  · simp
  have hS : 1 ≤ ∑ m ∈ P.support, |(P.coeff m : ℝ)| := by
    obtain ⟨m, hm⟩ := support_nonempty.mpr hP
    calc (1 : ℝ) ≤ |(P.coeff m : ℝ)| := by
          rw [← Int.cast_abs]
          exact_mod_cast Int.one_le_abs (MvPolynomial.mem_support_iff.mp hm)
      _ ≤ _ := Finset.single_le_sum (f := fun m => |(P.coeff m : ℝ)|) (fun _ _ => abs_nonneg _) hm
  have h := logHeight_eval_le (mvPolynomialInProof_963 (K := K) P) (fun i : Option ι => i.elim 1 α)
  rw [evalEqAeval_42, ← logHeight₁_eq_logHeight] at h
  refine h.trans ?_
  gcongr
  calc Real.log (max (mulHeightBound (mvPolynomialInProof_698 (K := K) P)) 1)
      ≤ Real.log (_ ^ finrank ℚ K) :=
        Real.log_le_log (by positivity) (maxMulHeightBound P hS)
    _ = _ := Real.log_pow _ _

end Corollaries.EllipticTranscendence.PeriodPairWeierstrassPTheory_3
