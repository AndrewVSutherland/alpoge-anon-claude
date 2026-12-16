import P.MilnorWoodMethod.RootMonodromy.Curves

noncomputable section

open Set Polynomial

namespace Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition

variable {k d n : ℕ}

private lemma coeffEqP_4 {D : ℕ} {P : ℂ[X]} (hP : P.Monic) (hD : P.natDegree = D) :
    orderEqLeadingCoeff (fun i : Fin D => P.coeff i) = P := by
  conv_rhs => rw [hP.as_sum, hD]
  rw [orderEqLeadingCoeff, ← Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X ^ i) D]

private lemma monicEqD_4 (b : Fin d → ℂ) : (orderEqLeadingCoeff b).Monic ∧ (orderEqLeadingCoeff b).natDegree = d := by
  have h := degree_sum_fin_lt b
  refine ⟨monic_X_pow_add h, ?_⟩
  rw [orderEqLeadingCoeff, natDegree_add_eq_left_of_degree_lt]
  · simp
  · simpa using h

private lemma addEqProd_3 (u : TopologicalSpaceCarrier k d n) :
    orderEqLeadingCoeff (valuationLtOne_7 (d + n) u) = orderEqLeadingCoeff u.1.2 * ∏ i, (X - C (u.2 i).1) := by
  obtain ⟨hm, hd⟩ := monicEqD_4 u.1.2
  have hp : (∏ i, (X - C (u.2 i).1)).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  refine coeffEqP_4 (hm.mul hp) ?_
  rw [hm.natDegree_mul hp, hd, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C _]
  simp

private def AnalyticOnNhdCoeffCondition_2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℂ[X]) : Prop :=
  ∀ j, AnalyticOnNhd ℂ (fun u => (f u).coeff j) univ

private lemma AnalyticOnNhdCoeffCondition_2.const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : ℂ[X]) :
    AnalyticOnNhdCoeffCondition_2 (fun _ : E => p) := fun _ => analyticOnNhd_const

private lemma AnalyticOnNhdCoeffCondition_2.C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : AnalyticOnNhd ℂ g univ) : AnalyticOnNhdCoeffCondition_2 (fun u => C (g u)) := by
  intro j
  simp only [coeff_C]
  split_ifs
  · exact hg
  · exact analyticOnNhd_const

private lemma AnalyticOnNhdCoeffCondition_2.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : AnalyticOnNhdCoeffCondition_2 f) (hg : AnalyticOnNhdCoeffCondition_2 g) : AnalyticOnNhdCoeffCondition_2 (fun u => f u + g u) := by
  intro j
  simp only [coeff_add]
  exact (hf j).add (hg j)

private lemma AnalyticOnNhdCoeffCondition_2.intermediateFieldGt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : AnalyticOnNhdCoeffCondition_2 f) (hg : AnalyticOnNhdCoeffCondition_2 g) : AnalyticOnNhdCoeffCondition_2 (fun u => f u - g u) := by
  intro j
  simp only [coeff_sub]
  exact (hf j).sub (hg j)

private lemma AnalyticOnNhdCoeffCondition_2.mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ[X]}
    (hf : AnalyticOnNhdCoeffCondition_2 f) (hg : AnalyticOnNhdCoeffCondition_2 g) : AnalyticOnNhdCoeffCondition_2 (fun u => f u * g u) := by
  intro j
  simp only [coeff_mul]
  exact Finset.analyticOnNhd_fun_sum _ fun x _ => (hf x.1).mul (hg x.2)

private lemma AnalyticOnNhdCoeffCondition_2.mprInProof {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, AnalyticOnNhdCoeffCondition_2 (f i)) : AnalyticOnNhdCoeffCondition_2 (fun u => ∑ i ∈ s, f i u) := by
  intro j
  simp only [finsetSum_coeff]
  exact Finset.analyticOnNhd_fun_sum s fun i hi => hf i hi j

private lemma AnalyticOnNhdCoeffCondition_2.inlMemInr {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s : Finset ι)
    {f : ι → E → ℂ[X]} (hf : ∀ i ∈ s, AnalyticOnNhdCoeffCondition_2 (f i)) : AnalyticOnNhdCoeffCondition_2 (fun u => ∏ i ∈ s, f i u) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AnalyticOnNhdCoeffCondition_2.const (E := E) 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma analyticOnNhdUniv_3 (D : ℕ) : AnalyticOnNhd ℂ (valuationLtOne_7 D : TopologicalSpaceCarrier k d n → Fin D → ℂ) univ := by
  have hm : AnalyticOnNhdCoeffCondition_2 (fun u : TopologicalSpaceCarrier k d n => orderEqLeadingCoeff u.1.2) := by
    unfold orderEqLeadingCoeff
    refine (AnalyticOnNhdCoeffCondition_2.const _).add (AnalyticOnNhdCoeffCondition_2.mprInProof _ fun i _ => ?_)
    refine (AnalyticOnNhdCoeffCondition_2.C ?_).mul (AnalyticOnNhdCoeffCondition_2.const _)
    intro u _
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) i).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_fst)
  have hp : AnalyticOnNhdCoeffCondition_2 (fun u : TopologicalSpaceCarrier k d n => ∏ i, (X - C (u.2 i).1)) := by
    refine AnalyticOnNhdCoeffCondition_2.inlMemInr _ fun i _ => (AnalyticOnNhdCoeffCondition_2.const _).intermediateFieldGt (AnalyticOnNhdCoeffCondition_2.C ?_)
    intro u _
    exact analyticAt_fst.comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ × ℂ) i).analyticAt _ |>.comp analyticAt_snd)
  exact AnalyticOnNhd.pi fun i => (hm.mul hp) i

private lemma separableInProof_18 (nestedInProof_2 : RootMonodromy.TopBotFinrankBoundBotData) (hk : 0 < k) (u : TopologicalSpaceCarrier k d n)
    (hu : u.ValuationCondition) : (orderEqLeadingCoeff u.1.2 * ∏ i, (X - C (u.2 i).1)).Separable := by
  obtain ⟨⟨hnorm, hsep⟩, hon, hinj⟩ := hu
  refine hsep.mul ((separable_prod_X_sub_C_iff).2 hinj) (IsCoprime.prod_right fun i _ => ?_)
  have hF : (u.1.F (u.2 i).1).Separable := (hon i).2.1
  have hbrImpl := (nestedInProof_2 k d hk).2.2 u.1 |>.2.2.2.1 _ hF
  obtain ⟨m, hm, hmkImpl⟩ := hnorm (u.2 i).1
  obtain ⟨r, h1, h2⟩ := (hm.and hbrImpl).exists
  have hmult : (orderEqLeadingCoeff u.1.2).rootMultiplicity (u.2 i).1 = 0 := by omega
  have oneLeExpExp : ¬(orderEqLeadingCoeff u.1.2).IsRoot (u.2 i).1 := fun h =>
    (monicEqD_4 u.1.2).1.ne_zero (rootMultiplicity_eq_zero_iff.1 hmult h)
  exact ((irreducible_X_sub_C _).coprime_iff_not_dvd.2 (by rwa [dvd_iff_isRoot])).symm

private lemma prodIdentity_109 {D : ℕ} (hD : D = d + n) (l : ℂ) (b : Fin d → ℂ) (a : Fin n → ℂ)
    (y : Fin D → ℂ) (h : orderEqLeadingCoeff b * ∏ i, (X - C (a i)) = ∏ i, (X - C (y i))) :
    orderEqLeadingCoeff (fun i : Fin d => l ^ (d - i : ℕ) * b i) * ∏ i, (X - C (l * a i)) = ∏ i, (X - C (l * y i)) := by
  subst hD
  rcases eq_or_ne l 0 with rfl | hl
  · have hb : (fun i : Fin d => (0 : ℂ) ^ (d - i : ℕ) * b i) = 0 := by
      ext i
      simp [Nat.sub_ne_zero_of_lt i.2]
    rw [hb]
    simp [orderEqLeadingCoeff, pow_add]
  · set q : ℂ[X] := C l⁻¹ * X
    have hlinImpl : ∀ c : ℂ, X - C (l * c) = C l * (X - C c).comp q := fun c => by
      simp only [q, sub_comp, X_comp, C_comp, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hl, C_1,
        one_mul]
    have hmonImpl : orderEqLeadingCoeff (fun i : Fin d => l ^ (d - i : ℕ) * b i) = C l ^ d * (orderEqLeadingCoeff b).comp q := by
      rw [orderEqLeadingCoeff, orderEqLeadingCoeff, add_comp, X_pow_comp, sum_comp, mul_add, Finset.mul_sum]
      congr 1
      · simp only [q, ← mul_assoc, ← mul_pow, ← C_mul, mul_inv_cancel₀ hl, C_1, one_mul]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comp, C_comp, X_pow_comp, pow_sub₀ l hl i.2.le]
        have e : C l ^ d * (C (b i) * q ^ (i : ℕ)) = C (l ^ d * b i * l⁻¹ ^ (i : ℕ)) * X ^ (i : ℕ) := by
          simp only [q, map_mul, map_pow, mul_pow]
          ring
        rw [e, inv_pow]
        congr 2
        ring
    have hcomp : (orderEqLeadingCoeff b).comp q * ∏ i, (X - C (a i)).comp q = ∏ i, (X - C (y i)).comp q := by
      rw [← prod_comp, ← prod_comp, ← mul_comp, h]
    simp_rw [hmonImpl, hlinImpl, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← hcomp]
    ring

theorem curvesCondition_23 : CurvesCondition_13 := by
  intro fieldEqCorollaries k d n D hk hD
  subst hD
  refine ⟨analyticOnNhdUniv_3 _, fun u => ⟨addEqProd_3 u, fun hu => ?_, fun κ y hy => ?_⟩⟩
  · rw [addEqProd_3]
    exact separableInProof_18 fieldEqCorollaries.nestedInProof_2 hk u hu
  · rw [addEqProd_3] at hy ⊢
    have := prodIdentity_109 rfl (κ ^ k) u.1.2 (fun i => (u.2 i).1) y hy
    simpa [TopologicalSpaceCarrier.evalIff, ComputableIrreducibleCondition.evalIff, pow_mul] using this

end Arithmetic.MilnorWood.MarkedCurves.InjectiveElimCondition
