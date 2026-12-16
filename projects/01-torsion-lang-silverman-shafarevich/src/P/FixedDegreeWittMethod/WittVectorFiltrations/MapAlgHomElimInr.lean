import P.FixedDegreeWittMethod.WittVectorFiltrations.ArithmeticFixedDegreeCondition2

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier)

section erwInProof
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K : Type} [Field K]

private def depInProof_2 (p : ℕ) {κ : Type} (dep : κ → ℕ) (a : ProjectiveVarietiesCondition dep) : ℕ :=
  Finsupp.weight (fun v : elimInr dep => p ^ v.1.2) a

private def depPolynomial (p : ℕ) (K : Type) [Field K] {κ : Type} (dep : κ → ℕ) :
    idealMvPowerSeries K dep →ₐ[K] Polynomial (idealMvPowerSeries K dep) :=
  aeval fun v => Polynomial.X ^ (p ^ v.1.2) * Polynomial.C (X v)

private def baseChangeToAffine (p m : ℕ) [Fact p.Prime] (K ν : Type) [Field K] :
    Pt p ν (idealMvPowerSeries K fun _ : ν ⊕ ν => m + 1) :=
  fun i => aevalIdentity p (fun _ : ν ⊕ ν => m + 1) K (.inl i) + aevalIdentity p (fun _ : ν ⊕ ν => m + 1) K (.inr i)

private def equivSumCompl (m : ℕ) (K σ ν : Type) [Field K] :
    (idealMvPowerSeries K fun _ : ν ⊕ ν => m + 1) →ₐ[K] idealMvPowerSeries (idealMvPowerSeries K fun _ : ν => m + 1) fun _ : σ ⊕ ν => m + 1 :=
  aeval fun v => match v with
    | ⟨(.inl i, j), h⟩ => C (X ⟨(i, j), h⟩)
    | ⟨(.inr i, j), h⟩ => X ⟨(.inr i, j), h⟩

omit [Fact p.Prime] in
private theorem powEqFinsupp [Fact p.Prime] {κ : Type} (a : ProjectiveVarietiesCondition fun _ : κ => m + 1) :
    asIdealEqP p 1 a * (p : ℝ) ^ m = depInProof_2 p _ a := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [asIdealEqP, Finsupp.weight_apply, depInProof_2, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum,
    Finset.sum_mul, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hvImpl : v.1.2 ≤ m := Nat.lt_succ_iff.1 v.2
  have h1 : (p : ℝ) ^ (m + 1) = p ^ (v.1.2 + 1) * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  have h2 : (p : ℝ) ^ m = p ^ v.1.2 * p ^ (m - v.1.2) := by
    rw [← pow_add]; congr 1; omega
  simp only [natDegreeBound, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [h1, h2]
  field_simp

private theorem powLeDep_5 {κ : Type} {t k : ℕ} {M : idealMvPowerSeries K fun _ : κ => m + 1}
    (hM : M ∈ submoduleDep_3 p (fun _ : κ => m + 1) K 1 t ⊓ submoduleDep p (fun _ : κ => m + 1) K 1 k)
    {a : ProjectiveVarietiesCondition fun _ : κ => m + 1} (ha : a ∈ M.support) :
    t * p ^ m ≤ depInProof_2 p _ a ∧ depInProof_2 p _ a ≤ k * p ^ m := by
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have h1 : (t : ℝ) ≤ asIdealEqP p 1 a := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).1) ha
  have h2 : asIdealEqP p 1 a ≤ k := ((mem_restrictSupport_iff K).1 (Submodule.mem_inf.1 hM).2) ha
  have e := powEqFinsupp (p := p) a
  constructor
  · have := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [e] at this
    exact_mod_cast this
  · have := mul_le_mul_of_nonneg_right h2 hpos.le
    rw [e] at this
    exact_mod_cast this

private theorem monomialMemSubmoduleDep_4 {κ : Type} {k : ℕ} {a : ProjectiveVarietiesCondition fun _ : κ => m + 1} (c : K)
    (h1 : p ^ m ≤ depInProof_2 p _ a) (h2 : depInProof_2 p _ a ≤ k * p ^ m) :
    monomial a c ∈ submoduleDep_3 p (fun _ : κ => m + 1) K 1 1 ⊓ submoduleDep p (fun _ : κ => m + 1) K 1 k := by
  classical
  have hpos : (0 : ℝ) < (p : ℝ) ^ m :=
    pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
  have e := powEqFinsupp (p := p) a
  have h1Impl : (1 : ℝ) * (p : ℝ) ^ m ≤ asIdealEqP p 1 a * (p : ℝ) ^ m := by
    rw [e, one_mul]; exact_mod_cast h1
  have h2' : asIdealEqP p 1 a * (p : ℝ) ^ m ≤ (k : ℝ) * (p : ℝ) ^ m := by
    rw [e]; exact_mod_cast h2
  refine Submodule.mem_inf.2 ⟨(mem_restrictSupport_iff K).2 ?_, (mem_restrictSupport_iff K).2 ?_⟩
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h1Impl hpos
  · intro b hb
    obtain rfl := Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))
    exact le_of_mul_le_mul_right h2' hpos

omit [Fact p.Prime] in
private theorem depPolynomialEqPolynomial {κ : Type} {dep : κ → ℕ} (b : ProjectiveVarietiesCondition dep) (c : K) :
    depPolynomial p K dep (monomial b c) =
      Polynomial.monomial (depInProof_2 p dep b) (monomial b c) := by
  classical
  rw [depPolynomial, aeval_monomial, monomial_eq, depInProof_2, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_prod]
  simp only [map_pow, Polynomial.algebraMap_apply, algebraMap_eq]
  rw [Finset.sum_congr rfl fun i _ => mul_comm _ _]
  ring

omit [Fact p.Prime] in
private theorem depPolynomialEqDep {κ : Type} {dep : κ → ℕ} (P : idealMvPowerSeries K dep) (e : ℕ)
    (a : ProjectiveVarietiesCondition dep) :
    ((depPolynomial p K dep P).coeff e).coeff a = if depInProof_2 p dep a = e then P.coeff a else 0 := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    rw [depPolynomialEqPolynomial, Polynomial.coeff_monomial, coeff_monomial]
    by_cases hab : b = a
    · subst hab
      by_cases hk : depInProof_2 p dep b = e <;> simp [hk]
    · split_ifs <;> simp_all
  | add P P' hP hP' =>
    simp only [map_add, Polynomial.coeff_add] at hP hP' ⊢
    split_ifs with hk <;> simp_all

private theorem wittVectorIdentity_125 {κ : Type} (dep : κ → ℕ) (l : κ) :
    WittVector.map (depPolynomial p K dep).toRingHom (aevalIdentity p dep K l) =
      WittVector.teichmuller p Polynomial.X * WittVector.map Polynomial.C (aevalIdentity p dep K l) := by
  ext n
  rw [WittVectorDegrees.wittVectorEqCoeff, WittVector.map_coeff, WittVector.map_coeff]
  simp only [aevalIdentity, WittVector.coeff_mk]
  split_ifs with h
  · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, depPolynomial]
    erw [aeval_X]
  · simp

private theorem isWeightedHomogeneousGtAeval {κ : Type} (dep : κ → ℕ) (l l' : κ) (j : ℕ) :
    IsWeightedHomogeneous (fun v : elimInr dep => p ^ v.1.2)
      ((aevalIdentity p dep K l + aevalIdentity p dep K l').coeff j) (p ^ j) := by
  intro b hb
  have key : depPolynomial p K dep ((aevalIdentity p dep K l + aevalIdentity p dep K l').coeff j) =
      Polynomial.monomial (p ^ j) ((aevalIdentity p dep K l + aevalIdentity p dep K l').coeff j) := by
    have h := WittVector.map_coeff (depPolynomial p K dep).toRingHom (aevalIdentity p dep K l + aevalIdentity p dep K l') j
    rw [map_add, wittVectorIdentity_125, wittVectorIdentity_125, ← mul_add, ← map_add,
      WittVectorDegrees.wittVectorEqCoeff, WittVector.map_coeff] at h
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_comm]
    exact h.symm
  have h := depPolynomialEqDep (p := p) ((aevalIdentity p dep K l + aevalIdentity p dep K l').coeff j)
    (depInProof_2 p dep b) b
  rw [key, Polynomial.coeff_monomial, if_pos rfl] at h
  by_contra hNeInProof
  rw [if_neg fun h' => hNeInProof (h'.symm)] at h
  exact hb (by simpa using h.symm)

private theorem isWeightedHomogeneousGtMonomial {ν : Type} (a : ProjectiveVarietiesCondition fun _ : ν => m + 1)
    (c : K) :
    IsWeightedHomogeneous (fun v : elimInr fun _ : ν ⊕ ν => m + 1 => p ^ v.1.2)
      (ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) (monomial a c)) (depInProof_2 p _ a) := by
  rw [ev, aeval_monomial, algebraMap_eq, depInProof_2, Finsupp.weight_apply,
    ← zero_add (Finsupp.sum a _)]
  refine (isWeightedHomogeneous_C _ c).mul ?_
  rw [Finsupp.prod, Finsupp.sum]
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => ?_
  exact (isWeightedHomogeneousGtAeval _ _ _ _).pow _

private theorem depIdentity_58 {ν : Type} {M : MatrixCoeffCarrier K (m + 1) ν}
    {b : ProjectiveVarietiesCondition fun _ : ν ⊕ ν => m + 1}
    (hb : b ∈ (ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) M).support) :
    ∃ a ∈ M.support, depInProof_2 p _ b = depInProof_2 p _ a := by
  classical
  rw [M.as_sum, map_sum, mem_support_iff, coeff_sum] at hb
  obtain ⟨a, ha, hNeInProof⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact ⟨a, ha, isWeightedHomogeneousGtMonomial a _ hNeInProof⟩

private theorem monomialIdentity_17 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : ProjectiveVarietiesCondition fun _ : ν ⊕ ν => m + 1) :
    ∃ (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) (a : ProjectiveVarietiesCondition fun _ : ν => m + 1),
      equivSumCompl m K σ ν (monomial b 1) = monomial I (monomial a 1) ∧
      depInProof_2 p _ b = depInProof_2 p _ a + ∑ i, mapDomainEqDegree p I (.inr i) := by
  classical
  refine Finsupp.induction b ⟨0, 0, by simp, by simp [depInProof_2, mapDomainEqDegree]⟩ ?_
  rintro ⟨⟨i | i, j⟩, hvImpl⟩ n f - - ⟨I, a, h, hw⟩
  · refine ⟨I, Finsupp.single ⟨(i, j), hvImpl⟩ n + a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, equivSumCompl]
      erw [aeval_X]
      dsimp only
      rw [← map_pow, C_mul_monomial]
      erw [← monomial_single_add]
    · simp only [depInProof_2, map_add] at hw ⊢
      rw [hw]
      erw [Finsupp.weight_single, Finsupp.weight_single]
      simp only [smul_eq_mul]
      ring
  · refine ⟨Finsupp.single ⟨(.inr i, j), hvImpl⟩ n + I, a, ?_, ?_⟩
    · erw [monomial_single_add]
      rw [map_mul, h, map_pow, equivSumCompl]
      erw [aeval_X]
      dsimp only
      erw [← monomial_single_add]
    · simp only [depInProof_2, mapDomainEqDegree, map_add, Finset.sum_add_distrib] at hw ⊢
      rw [hw]
      have hs : ∀ i' : ν, (Finsupp.weight fun v : elimInr (fun _ : σ ⊕ ν => m + 1) =>
          if v.1.1 = Sum.inr i' then p ^ v.1.2 else 0) (Finsupp.single ⟨(.inr i, j), hvImpl⟩ n) =
          if i = i' then n * p ^ j else 0 := by
        intro i'
        erw [Finsupp.weight_single]
        by_cases h' : i = i'
        · subst h'; simp
        · simp [h']
      erw [Finsupp.weight_single, Finset.sum_congr rfl fun i' _ => hs i', Finset.sum_ite_eq,
        if_pos (Finset.mem_univ _)]
      simp only [smul_eq_mul]
      ring

private theorem monomialIdentity_13 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    (b : ProjectiveVarietiesCondition fun _ : ν ⊕ ν => m + 1) (c : K) :
    ∃ (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) (a : ProjectiveVarietiesCondition fun _ : ν => m + 1),
      equivSumCompl m K σ ν (monomial b c) = monomial I (monomial a c) ∧
      depInProof_2 p _ b = depInProof_2 p _ a + ∑ i, mapDomainEqDegree p I (.inr i) := by
  obtain ⟨I, a, h, hw⟩ := monomialIdentity_17 (p := p) (K := K) (σ := σ) b
  refine ⟨I, a, ?_, hw⟩
  have hb : (monomial b c : idealMvPowerSeries K fun _ : ν ⊕ ν => m + 1) = c • monomial b 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hb, map_smul, h, smul_monomial, smul_monomial, smul_eq_mul, mul_one]

private theorem coeffMemSubmoduleDep_15 {σ ν : Type} [Fintype ν] [DecidableEq σ] [DecidableEq ν]
    {t k : ℕ} {M : MatrixCoeffCarrier K (m + 1) ν}
    (hM : M ∈ submoduleDep_3 p (fun _ : ν => m + 1) K 1 t ⊓ submoduleDep p (fun _ : ν => m + 1) K 1 k)
    (I : ProjectiveVarietiesCondition fun _ : σ ⊕ ν => m + 1) (hI : ∑ i, mapDomainEqDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m) :
    (equivSumCompl m K σ ν (ev K _ (baseChangeToAffine p m K ν) M)).coeff I ∈
      submoduleDep_3 p (fun _ : ν => m + 1) K 1 1 ⊓ submoduleDep p (fun _ : ν => m + 1) K 1 k := by
  classical
  set Φ := ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) M with hΦ
  rw [Φ.as_sum, map_sum, coeff_sum]
  refine Submodule.sum_mem _ fun b hb => ?_
  obtain ⟨I', a, h, hw⟩ := monomialIdentity_13 (p := p) (σ := σ) b (Φ.coeff b)
  rw [h, coeff_monomial]
  split_ifs with hIooIdentity
  · subst hIooIdentity
    obtain ⟨a', ha', hwa⟩ := depIdentity_58 (p := p) hb
    obtain ⟨h1, h2⟩ := powLeDep_5 hM ha'
    have e1 : depInProof_2 p _ a + ∑ i, mapDomainEqDegree p I' (Sum.inr i) = depInProof_2 p _ a' := hw.symm.trans hwa
    have e2 : ∑ i, mapDomainEqDegree p I' (Sum.inr i) + p ^ m ≤ t * p ^ m := hI
    exact monomialMemSubmoduleDep_4 _ (by omega) (by omega)
  · exact Submodule.zero_mem _

private theorem coeffIdentity_34 {R : Type} [CommRing R] {x y x' y' : WittVector p R} (j : ℕ)
    (hx : ∀ i ≤ j, x.coeff i = x'.coeff i) (hy : ∀ i ≤ j, y.coeff i = y'.coeff i) :
    (x + y).coeff j = (x' + y').coeff j := by
  have htx : WittVector.truncate (j + 1) x = WittVector.truncate (j + 1) x' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hx i (Nat.lt_succ_iff.1 i.2)
  have intermediateFieldAdjoin_54 : WittVector.truncate (j + 1) y = WittVector.truncate (j + 1) y' :=
    TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
      exact hy i (Nat.lt_succ_iff.1 i.2)
  have h := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (show WittVector.truncate (j + 1) (x + y) = WittVector.truncate (j + 1) (x' + y') by
      rw [map_add, map_add, htx, intermediateFieldAdjoin_54])
  rwa [WittVector.coeff_truncate, WittVector.coeff_truncate] at h

end erwInProof

theorem mapAlgHomElimInr : PrimeCharPCondition_67 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ r M I hM hI
  set χ : (idealMvPowerSeries K fun _ : ν ⊕ ν => m + 1) →ₐ[K] idealMvPowerSeries S fun _ : σ ⊕ ν => m + 1 :=
    (mapAlgHom (ev K (fun _ : ν => m + 1) r)).comp (equivSumCompl m K σ ν) with hχ
  have hfunImpl : ∀ v : elimInr fun _ : ν => m + 1,
      χ ((baseChangeToAffine p m K ν v.1.1).coeff v.1.2) =
        (WittVector.map C (r v.1.1) + aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff v.1.2 := by
    rintro ⟨⟨i, j⟩, hj⟩
    have hj' : j < m + 1 := hj
    show χ ((baseChangeToAffine p m K ν i).coeff j) =
      (WittVector.map C (r i) + aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i)).coeff j
    rw [show χ ((baseChangeToAffine p m K ν i).coeff j) =
        (WittVector.map χ.toRingHom (baseChangeToAffine p m K ν i)).coeff j from
        (WittVector.map_coeff _ _ _).symm, baseChangeToAffine, map_add]
    refine coeffIdentity_34 j (fun j' hHyDistinct => ?_) (fun j' hHyDistinct => ?_)
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff, WittVector.map_coeff]
      simp only [aevalIdentity, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, equivSumCompl]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply, map_C, ev]
      erw [aeval_X]
    · have h3 : j' < m + 1 := by omega
      rw [WittVector.map_coeff]
      simp only [aevalIdentity, WittVector.coeff_mk, h3, dite_true, ↓reduceDIte, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, hχ, AlgHom.comp_apply, equivSumCompl]
      erw [aeval_X]
      dsimp only
      rw [mapAlgHom_apply]
      erw [map_X]
  have key : ev K (fun _ : ν => m + 1)
      (fun i => WittVector.map C (r i) + aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M =
      χ (ev K (fun _ : ν => m + 1) (baseChangeToAffine p m K ν) M) := by
    simp only [ev]
    rw [← AlgHom.comp_apply, comp_aeval, funext hfunImpl]
  rw [key, hχ, AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
  exact Submodule.mem_map_of_mem (coeffMemSubmoduleDep_15 hM I hI)

end Arithmetic.FixedDegree
