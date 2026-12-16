import P.NumberFieldAbc.FixedDegreeInequality.Chart
import P.NumberFieldAbc.FixedDegreeInequality.MulLeMax
import P.NumberFieldAbc.FixedDegreeInequality.FactorialConditionCondition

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
    ((depPolynomial p K dep P).coeff e).coeff a = if depInProof_2 p dep a =
        e then P.coeff a else 0 := by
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
        (WittVector.map C (r v.1.1) + aevalIdentity p (fun _ : σ ⊕ ν => m + 1) S (.inr v.1.1)).coeff
            v.1.2 := by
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

end

noncomputable section
namespace Arithmetic.FixedDegree
open MvPolynomial ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof (MatrixCoeffCarrier mvPolynomialWittVector)
open Arithmetic.V.UniformlyEncardCondition (submoduleInProof_17 OfEquivEquivCondition)

namespace PrimeConditionCondition_7

private lemma mulBoundInProof_174 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    {M N M' N' : Submodule K S}
    (h₁ : M ≤ M') (h₂ : N ≤ N') : M * N ≤ M' * N' :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

private lemma submoduleBound_43 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (a b : ℝ) :
    submoduleInProof_17 p K n w a * submoduleInProof_17 p K n w b ≤ submoduleInProof_17 p K n w (a + b) :=
  Submodule.mul_le.2 fun _ hy _ hz => (hS p K n η S w).2.2.1 a b _ _ hy hz

private lemma submoduleBound_53 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p] (n : ℕ)
    {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S) (A : Submodule K S) {a b c : ℝ}
    (h : a + b ≤ c) : A * submoduleInProof_17 p K n w a * submoduleInProof_17 p K n w b ≤ A * submoduleInProof_17 p K n w c := by
  rw [mul_assoc]
  exact mulBoundInProof_174 le_rfl ((submoduleBound_43 hS p K n w a b).trans ((hS p K n η S w).1 h))

private lemma submoduleBound_68 (hS : UniformlyEncardCondition.PrimeCharPCondition_2) (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
    [CharP K p]
    (n : ℕ) {η S : Type} [CommRing S] [Algebra K S] (w : η → WittVector p S)
    (A R : Submodule K S) {a : ℝ}
    (ha : 0 ≤ a) : A * submoduleInProof_17 p K n w a ⊔ R ≤ (A ⊔ R) * submoduleInProof_17 p K n w a := by
  refine sup_le (mulBoundInProof_174 le_sup_left le_rfl) fun x hx => ?_
  have h := Submodule.mul_mem_mul (le_sup_right (a := A) hx)
      ((hS p K n η S w).1 ha (hS p K n η S w).2.1)
  rwa [mul_one] at h

private lemma gcongrInProof (hS : UniformlyEncardCondition.PrimeCharPCondition_2) {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    [CharP K p] {n : ℕ}
    {η S : Type} [CommRing S] [Algebra K S] {w : η → WittVector p S} {c c' : ℝ} {a : WittVector p S}
    (h : OfEquivEquivCondition p K n w c a) (hc : c ≤ c') : OfEquivEquivCondition p K n w c' a := fun j hj =>
  (hS p K n η S w).1 (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity))
    (by positivity)) (h j hj)

private lemma powBoundInProof_740 {a b : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) : a ^ 10 + b ^ 5 + 2 * b ^ 10 ≤
    a ^ 11 := by
  have h₁ : b ^ 5 ≤ a ^ 10 := (Nat.pow_le_pow_left hb 5).trans
      (Nat.pow_le_pow_right (by omega) (by norm_num))
  have h₂ : b ^ 10 ≤ a ^ 10 := Nat.pow_le_pow_left hb 10
  have h₃ : 4 * a ^ 10 ≤ a * a ^ 10 := Nat.mul_le_mul_right _ ha
  rw [pow_succ]
  linarith

private lemma powBoundInProof_945 {a b x y z : ℕ} (ha : 4 ≤ a) (hb : b ≤ a) (hx : x ≤ a) (hy : y ≤ a)
    (hz : z ≤ a) :
    b ^ 5 + x * (y * z) ≤ a ^ 11 := by
  have h₀ : x * (y * z) ≤ a * (a * a) := Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)
  have h₁ : a * (a * a) ≤ a ^ 10 := by
    rw [← pow_two, ← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  have h₂ := powBoundInProof_740 ha hb
  calc b ^ 5 + x * (y * z) ≤ b ^ 5 + a ^ 10 := Nat.add_le_add_left (h₀.trans h₁) _
    _ ≤ a ^ 10 + b ^ 5 + 2 * b ^ 10 := by rw [Nat.add_comm (b ^ 5)]; exact Nat.le_add_right _ _
    _ ≤ a ^ 11 := h₂

end PrimeConditionCondition_7

open PrimeConditionCondition_7 in
theorem hcomapEqSubmodule : PrimeConditionCondition_7 := by
  intro hS hU hW hTop hCS hcomapEq p _ m D W T θ B e t g Γ θ' k K S η _ _ _ _ s r φ P ρ Q z w 𝔄 j f hc
      hΓ hk finrankLog_3
    hj₁ isAbovePlace_4
  set R := submoduleInProof_161 p m k ρ z
  set J := submoduleInProof_17 p K (m + 1) w
  have hg : 1 ≤ g := by have := hc.degree_lt; have := hc.size; omega
  have hT : 1 ≤ T := by have := hc.degree_lt; omega
  have ha4 : 4 ≤ 2 * g + k + 2 := by omega
  have hba : g + k + 2 ≤ 2 * g + k + 2 := by omega
  have hmono := (hS p K (m + 1) η S w).1
  have hPj : ∀ I' : ProjectiveVarietiesCondition fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
      ∑ i : Fin (s + r) with j.val ≤ i.val, mapDomainEqDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
      (filterInProof_3 p m z.x (P.matrixInProof_75 z j) Q).coeff I' ∈
        (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ) := by
    intro I' hI' hn
    rcases Nat.lt_or_ge (j : ℕ) s with hjs | hjs
    · have h := hcomapEq p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔄 j hc hΓ hk hj₁ hjs
        (isAbovePlace_4 (j + 1) (by omega) (by omega)) I' hI' hn
      exact mulBoundInProof_174 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) h
    · have hLeAntisymmIdentity : (j : ℕ) = s := le_antisymm (Nat.lt_succ_iff.1 j.isLt) hjs
      simp only [hLeAntisymmIdentity, Nat.add_sub_cancel_left] at hn
      have h := hTop p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w _ I' hc hΓ hk finrankLog_3 hI' hn
      have hcs : P.matrixInProof_75 z (j : ℕ) = P.matrixInProof_75 z s := by rw [hLeAntisymmIdentity]
      rw [hcs]
      have h' := mulBoundInProof_174 (submoduleBound_68 hS p K (m + 1) w 𝔄 R (by positivity)) le_rfl h
      refine submoduleBound_53 hS p K (m + 1) w _ ?_ h'
      push_cast
      linarith
  intro c hc'
  obtain ⟨I, hI, hK, rfl⟩ := hc'
  by_cases hcol : ∃ i, T * p ^ m ≤ mapDomainEqDegree p I i
  ·
    obtain ⟨i, hi⟩ := hcol
    have hQ : Q ∈ submoduleDep p _ K 1 (((s + r) * (D + 1) : ℕ) : ℝ) :=
        hW p m K (Fin s ⊕ Fin r) Q _ fun b hb => by
      calc ∑ l, mapDomainEqDegree p b l ≤ ∑ _l : Fin s ⊕ Fin r, (D + 1) * p ^ m :=
            Finset.sum_le_sum fun l _ => hc.primeCharP_3.2.1 b hb l
        _ = (s + r) * (D + 1) * p ^ m := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_sum, mul_assoc]
    have hframe : ∀ l a, OfEquivEquivCondition p K (m + 1) w (g : ℝ) (P.fieldIdentity z j l a) := by
      intro l a
      unfold ShapeKindData.fieldIdentity
      split_ifs
      · exact (hc.elements.1 l).2 _
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 1
        rw [Int.cast_one] at h
        exact gcongrInProof hS h (by positivity)
      · have h := (hS p K (m + 1) η S w).2.2.2.2.1 0
        rw [Int.cast_zero] at h
        exact gcongrInProof hS h (by positivity)
    have hcols : ∀ l a, OfEquivEquivCondition p K (m + 1) w ((g + g : ℕ) : ℝ) (P.matrixInProof_75 z j l a) := fun l a =>
      (hS p K (m + 1) η S w).2.2.2.2.2.2.1 g g _ _ (hc.elements.1 l).1 (hframe l a)
    have hspecInProof : 2 * Fintype.card (Fin s ⊕ Fin r) * ((s + r) * (D + 1)) < B := by
      have := hc.normLePow
      simp only [Fintype.card_sum, Fintype.card_fin]
      calc 2 * (s + r) * ((s + r) * (D + 1)) = 2 * (s + r) ^ 2 * (D + 1) := by ring
        _ < B := this
    have h := hU p m Γ θ' B (T - 1) ((s + r) * (D + 1)) (g + g) K S (Fin s ⊕ Fin r)
        (Fin (s + r)) η Q z.x
      (P.matrixInProof_75 z j) w _ I i (by omega)
          (by have := hc.size; have := hc.hGLtP; omega) hspecInProof hQ hc.aevalPderiv
      hcols finrankLog_3 hI (by rwa [Nat.sub_add_cancel hT])
    refine Submodule.mem_sup_right ?_
    have h' := mulBoundInProof_174 (mulBoundInProof_174 (le_sup_left : 𝔄 ≤ 𝔄 ⊔ R) le_rfl) le_rfl h
    refine submoduleBound_53 hS p K (m + 1) w _ ?_ h'
    have hsize := hc.size
    have hbalanced := hc.degree_lt
    exact_mod_cast powBoundInProof_945 ha4 hba (by omega) (by omega) (by omega)
  · simp only [not_exists, not_le] at hcol
    rcases hK with ⟨i, hi⟩ | hK | hK
    · exact absurd hi (not_le.2 (hcol i))
    ·
      have hb := powBoundInProof_740 ha4 hba
      refine Submodule.mem_sup_right (mulBoundInProof_174 le_rfl (hmono ?_) (hPj I hI hK))
      exact_mod_cast (Nat.le_add_right _ _).trans hb
    ·
      set 𝔅 := (𝔄 ⊔ R) * J (((2 * g + k + 2) ^ 10 + (g + k + 2) ^ 5 : ℕ) : ℝ)
      have hSubmoduleEqBy_5 : SubmoduleCondition p m Γ θ' z.x Q 𝔅 := fun I' hI' =>
        mulBoundInProof_174 le_sup_left (hmono (by exact_mod_cast Nat.le_add_left _ _)) (finrankLog_3 I' hI')
      have h := hCS p m D W T θ B e t g Γ θ' k K S η s r φ P ρ Q z w 𝔅 j f I hc hΓ hk hSubmoduleEqBy_5 hPj hI
        (fun i => (hcol i).le) hK
      have hE := (hS p K (m + 1) _ S (P.evalIdentity_2 z (some j) f)).1
      have hb := powBoundInProof_740 ha4 hba
      refine sup_le_sup (mulBoundInProof_174 le_rfl (hE ?_)) (submoduleBound_53 hS p K (m + 1) w _ ?_) h
      · exact_mod_cast (Nat.le_add_left _ _).trans hb
      · exact_mod_cast hb

end Arithmetic.FixedDegree

end

namespace Arithmetic.FixedDegree

namespace FinrankBoundCondition_3

theorem unfoldGcongrLe (d n : ℕ) {L L' : ℕ} (h : L ≤ L') :
    finrankBound_11 d n L ≤ finrankBound_11 d n L' := by
  unfold finrankBound_11 factorialInProof_16
  gcongr

end FinrankBoundCondition_3

theorem succMaxLe : FinrankBoundCondition_3 := by
  intro d n s
  induction s with
  | zero => intro L; simp [maxFinrankBound]
  | succ s ih =>
    intro L
    have hL : L + arithmeticFixedDegree_3 d + s * arithmeticFixedDegree_3 d = L + (s + 1) * arithmeticFixedDegree_3 d := by ring
    refine max_le ?_ ?_
    · exact Nat.pow_le_pow_right (by norm_num)
        (FinrankBoundCondition_3.unfoldGcongrLe d n (by omega))
    · simpa [hL] using ih (L + arithmeticFixedDegree_3 d)

end Arithmetic.FixedDegree
