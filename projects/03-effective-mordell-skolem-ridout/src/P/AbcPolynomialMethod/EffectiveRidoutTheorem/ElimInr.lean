module
public import P.AbcPolynomialMethod.EffectiveRidoutTheorem.PrimeMvPolynomialCondition

@[expose] public section

noncomputable section
namespace Arithmetic.Roth
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

def elimInr_88 (R : ℕ) {n : ℕ} (v : elimInr fun _ : Option (Fin 3) => n) : elimInr fun _ : ArithmeticRothCarrier_2 R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def elimInr_36 (R : ℕ) {n : ℕ} (v : elimInr fun _ : Option (Fin 3) => n) : elimInr fun _ : ArithmeticRothCarrier R => n :=
  ⟨(Option.elim v.1.1 (inlCastSucc_2 R 0) (inlCastSucc_2 R), v.1.2), v.2⟩

private theorem finsuppIdentity_5 {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : elimInr dep → elimInr naturalInProof_37) (a : ProjectiveVarietiesCondition dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * natDegreeBound p (f v) = ω v.1.1 * natDegreeBound p v) :
    asIdealEqP p ω' (Finsupp.mapDomain f a) = asIdealEqP p ω a := by
  simp only [asIdealEqP, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < naturalInProof_37 v.1}) (c : ℕ) => c • (ω' i.1.1 * natDegreeBound p (dep := naturalInProof_37) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v hvImpl => by rw [hf v hvImpl]

private theorem filterIdentity_62 {p : ℕ} [Fact p.Prime] {n : ℕ} (a : ProjectiveVarietiesCondition fun _ : Option (Fin 3) => n) :
    asIdealEqP p arithmeticRoth_65 (a.filter fun v => v.1.1 = none) = asIdealEqP p arithmeticRoth_65 a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [mLeAdd]
  suffices h : asIdealEqP p arithmeticRoth_65 (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hvImpl => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
  have h0 : arithmeticRoth_65 v.1.1 = 0 := by simp [arithmeticRoth_65, hvImpl.2]
  rw [h0, zero_mul, smul_zero]

theorem submoduleMemInf_4 : PrimeMvPolynomialCondition_50 := by
  classical
  intro p _ n d k R F Q E hd _ naturalInProof_42 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hEvalEqZero : ∀ l, arithmeticRoth_65 l ≤ arithmeticRoth_45 d l := fun l => by
    unfold arithmeticRoth_65 arithmeticRoth_45; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ arithmeticRoth_45 d l := fun l => by
    unfold arithmeticRoth_45; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ arithmeticRoth_45 d l := fun l => by
    unfold arithmeticRoth_45; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hsmImpl : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : ResidueGeometry.PrimeFieldClosure p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hsmImpl, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have haE : asIdealEqP p (arithmeticRoth_45 d) a = E := depIffSupport_2.1 hE a ha
  have hagImpl : 1 ≤ asIdealEqP p arithmeticRoth_65 a := depIffSupport_3.1 hg a ha
  set elimMono := a.filter fun v => v.1.1 = none with elimMonoFilter
  set maximalSubsetQ := a.filter fun v => ¬ v.1.1 = none with filterInProof_62
  have hsplit : asIdealEqP p (arithmeticRoth_45 d) a = asIdealEqP p (arithmeticRoth_45 d) elimMono + asIdealEqP p (arithmeticRoth_45 d) maximalSubsetQ := by
    rw [← mLeAdd, elimMonoFilter, filterInProof_62, Finsupp.filter_add_filter_not]
  have hElimMonoEqDegreeNonneg : 0 ≤ asIdealEqP p (arithmeticRoth_45 d) elimMono := degreeNonneg hw0 elimMono
  have hElimMonoEqBy : asIdealEqP p arithmeticRoth_65 elimMono ≤ k := by
    rw [filterIdentity_62]
    exact (supportIdentitySumLeSumLe hEvalEqZero a).trans (haE.trans_le naturalInProof_42)
  have hByIdentity_813 : asIdealEqP p 1 maximalSubsetQ ≤ k := by
    refine (supportIdentitySumLeSumLe hw1 maximalSubsetQ).trans ?_
    linarith
  rw [subfieldInProof_50, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have hdegImpl : asIdealEqP p 1 (Finsupp.mapDomain (elimInr_88 R) elimMono) = asIdealEqP p arithmeticRoth_65 elimMono := by
      refine finsuppIdentity_5 arithmeticRoth_65 1 (elimInr_88 R (n := n)) elimMono fun v hvImpl => ?_
      rw [elimMonoFilter, Finsupp.support_filter, Finset.mem_filter] at hvImpl
      have h1 : arithmeticRoth_65 v.1.1 = 1 := by simp [arithmeticRoth_65, hvImpl.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (elimInr_88 R) elimMono) 1,
      Submodule.mem_inf.2 ⟨depIffSupport_3.2 fun b hb => ?_, depIffSupport.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [hdegImpl, filterIdentity_62]
      exact hagImpl
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [hdegImpl]
      exact hElimMonoEqBy
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v hvImpl => ?_
      rw [elimMonoFilter, Finsupp.support_filter, Finset.mem_filter] at hvImpl
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := hvImpl.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (elimInr_36 R) maximalSubsetQ) (1 : ResidueGeometry.PrimeFieldClosure p) ∈
        submoduleDep p (fun _ : ArithmeticRothCarrier R => n) (ResidueGeometry.PrimeFieldClosure p) 1 k := by
      refine depIffSupport.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [finsuppIdentity_5 1 1 (elimInr_36 R (n := n)) maximalSubsetQ fun v _ => rfl]
      exact hByIdentity_813
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v hvImpl => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hvImpl
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hvImpl.2
    rfl

end Arithmetic.Roth
