module
public import P.DiophantineApplications.BinaryPolynomialValues.Quantitative
public import P.DiophantineApplications.BinaryPolynomialValues.NatDegreeBound
public import P.DiophantineApplications.BinaryPolynomialValues.EvalDistinct

@[expose] public section

noncomputable section

namespace Arithmetic.Deduction.BinaryValues
namespace IsIntegralAdjoinCondition.NatDegreeCLeadingCoeffSubOfDegreeTheory

open MvPolynomial
open scoped Polynomial

section Field

variable {K : Type*} [Field K]

abbrev intermediateFieldRatFunc (p q : K[X]) : IntermediateField K (RatFunc K) :=
  IntermediateField.adjoin K (Set.range fun i => algebraMap K[X] (RatFunc K) (![p, q] i))

theorem algebraMapNotMemIntermediateField {u : K[X]} (hu : 0 < u.natDegree) :
    algebraMap K[X] (RatFunc K) u ∉ (⊥ : IntermediateField K (RatFunc K)) := by
  rw [IntermediateField.mem_bot]
  rintro ⟨r, hr⟩
  rw [IsScalarTower.algebraMap_apply K K[X] (RatFunc K)] at hr
  have h := IsFractionRing.injective K[X] (RatFunc K) hr
  rw [← h, Polynomial.algebraMap_eq, Polynomial.natDegree_C] at hu
  exact lt_irrefl 0 hu

theorem polynomialEqAlgebraMap_9 (r c : K[X]) :
    Polynomial.aeval (algebraMap K[X] (RatFunc K) c) r =
      algebraMap K[X] (RatFunc K) (r.comp c) := by
  rw [Polynomial.comp_eq_aeval]
  simpa using Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c r

theorem aevalEqAlgebraMap_45 (F : MvPolynomial (Fin 2) K) (p q : K[X]) :
    aeval (fun i => algebraMap K[X] (RatFunc K) (![p, q] i)) F =
      algebraMap K[X] (RatFunc K) (aeval ![p, q] F) := by
  have h := DFunLike.congr_fun
    (MvPolynomial.comp_aeval (f := ![p, q]) (IsScalarTower.toAlgHom K K[X] (RatFunc K))) F
  simpa using h.symm

theorem algebraMapEqMinpoly {E : IntermediateField K (RatFunc K)} {u : K[X]} (hu : 0 < u.natDegree)
    (algebraMapRatFunc_6 : algebraMap K[X] (RatFunc K) u ∈ E) :
    ∃ Φ : K[X][X], Φ.map (algebraMap K[X] (RatFunc K)) =
      (minpoly E (RatFunc.X : RatFunc K)).map (algebraMap E (RatFunc K)) := by
  have hE : E ≠ ⊥ := fun h => algebraMapNotMemIntermediateField hu (h ▸ algebraMapRatFunc_6)
  have hint : IsIntegral E (RatFunc.X : RatFunc K) :=
    (RatFunc.IntermediateField.isAlgebraic_X hE).isIntegral
  set submoduleZMod : E[X] := Polynomial.C (algebraMap K E u.leadingCoeff⁻¹) *
    (u.map (algebraMap K E) - Polynomial.C ⟨_, algebraMapRatFunc_6⟩) with hfE
  have oneLeExpExp : Polynomial.aeval (RatFunc.X : RatFunc K) submoduleZMod = 0 := by
    have hX : Polynomial.aeval (RatFunc.X : RatFunc K) u = algebraMap K[X] (RatFunc K) u := by
      rw [← RatFunc.algebraMap_X, polynomialEqAlgebraMap_9, Polynomial.comp_X]
    simp [hfE, Polynomial.aeval_map_algebraMap, hX]
  have hdvd : minpoly E (RatFunc.X : RatFunc K) ∣ submoduleZMod := minpoly.dvd E _ oneLeExpExp
  set f : K[X][X] := Polynomial.C (Polynomial.C u.leadingCoeff⁻¹) *
    (u.map Polynomial.C - Polynomial.C u) with hf
  have hlead :
      (u.map Polynomial.C - Polynomial.C u).leadingCoeff = Polynomial.C u.leadingCoeff := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt, Polynomial.leadingCoeff_map_of_injective
      Polynomial.C_injective]
    rw [Polynomial.degree_map_eq_of_injective Polynomial.C_injective]
    refine lt_of_le_of_lt Polynomial.degree_C_le ?_
    rw [Polynomial.degree_eq_natDegree (Polynomial.ne_zero_of_natDegree_gt hu)]
    exact_mod_cast hu
  have hmonImpl : f.Monic := by
    apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [hlead, ← Polynomial.C_mul, inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.2
      (Polynomial.ne_zero_of_natDegree_gt hu)), Polynomial.C_1]
  have hmapImpl : submoduleZMod.map (algebraMap E (RatFunc K)) = f.map (algebraMap K[X] (RatFunc K)) := by
    simp only [hfE, hf, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C,
      Polynomial.map_map]
    congr 2
  have argumentInProof_7 : (minpoly E (RatFunc.X : RatFunc K)).map (algebraMap E (RatFunc K)) ∣
      f.map (algebraMap K[X] (RatFunc K)) := hmapImpl ▸ Polynomial.map_dvd _ hdvd
  obtain ⟨g, hg⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (RatFunc K) hmonImpl argumentInProof_7
  refine ⟨g, ?_⟩
  rw [← hg, ((minpoly.monic hint).map _).leadingCoeff, Polynomial.C_1, mul_one]

theorem natDegreeEqIntermediateField {p q : K[X]} (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) :
    ∃ c : K[X], 0 < c.natDegree ∧
      intermediateFieldRatFunc p q = IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c} := by
  obtain ⟨u, hu, algebraMapRatFunc_6⟩ : ∃ u : K[X], 0 < u.natDegree ∧
      algebraMap K[X] (RatFunc K) u ∈ intermediateFieldRatFunc p q := by
    rcases hpq with h | h
    exacts [⟨p, h, IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩⟩,
      ⟨q, h, IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩⟩]
  set E := intermediateFieldRatFunc p q
  have hE : E ≠ ⊥ := fun h => algebraMapNotMemIntermediateField hu (h ▸ algebraMapRatFunc_6)
  have hint : IsIntegral E (RatFunc.X : RatFunc K) :=
    (RatFunc.IntermediateField.isAlgebraic_X hE).isIntegral
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  obtain ⟨Φ, hΦ⟩ := algebraMapEqMinpoly hu algebraMapRatFunc_6
  have hPolynomialIdentity_12 : Φ.Monic := Polynomial.monic_of_injective hinj (hΦ ▸ (minpoly.monic hint).map _)
  have hcoeff : ∀ i, algebraMap K[X] (RatFunc K) (Φ.coeff i) =
      ((minpoly E (RatFunc.X : RatFunc K)).coeff i : RatFunc K) := fun i => by
    rw [← Polynomial.coeff_map, hΦ, Polynomial.coeff_map]
    rfl
  obtain ⟨i, hi⟩ : ∃ i, 0 < (Φ.coeff i).natDegree := by
    by_contra! h
    set Ψ : K[X] := Φ.map Polynomial.constantCoeff
    have hΨ : Ψ.map Polynomial.C = Φ := by
      ext1 n
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.constantCoeff_apply]
      exact (Polynomial.eq_C_of_natDegree_eq_zero (Nat.le_zero.1 (h n))).symm
    have hXIdentity_4 : Ψ ≠ 0 := by
      intro h0
      rw [h0, Polynomial.map_zero] at hΨ
      exact hPolynomialIdentity_12.ne_zero hΨ.symm
    apply RatFunc.transcendental_X (K := K)
    refine ⟨Ψ, hXIdentity_4, ?_⟩
    have h0 := minpoly.aeval E (RatFunc.X : RatFunc K)
    rw [← Polynomial.eval_map_algebraMap, ← hΦ, ← hΨ, Polynomial.map_map,
      ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_eq,
      Polynomial.eval_map_algebraMap] at h0
    exact h0
  set c := Φ.coeff i
  have hMulLeJ : algebraMap K[X] (RatFunc K) c ∈ E := by
    rw [hcoeff]
    exact SetLike.coe_mem _
  have oneLeExpExp : Polynomial.aeval (RatFunc.X : RatFunc K)
      (c.map (algebraMap K E) - Polynomial.C ⟨_, hMulLeJ⟩) = 0 := by
    have hX : Polynomial.aeval (RatFunc.X : RatFunc K) c = algebraMap K[X] (RatFunc K) c := by
      rw [← RatFunc.algebraMap_X, polynomialEqAlgebraMap_9, Polynomial.comp_X]
    simp [Polynomial.aeval_map_algebraMap, hX]
  have hdvd : Φ ∣ c.map Polynomial.C - Polynomial.C c := by
    rw [← Polynomial.map_dvd_map (algebraMap K[X] (RatFunc K)) hinj hPolynomialIdentity_12, hΦ]
    have hm := Polynomial.map_dvd (algebraMap E (RatFunc K)) (minpoly.dvd E _ oneLeExpExp)
    convert hm using 1
    simp only [Polynomial.map_sub, Polynomial.map_C, Polynomial.map_map]
    congr 1
  have hdegImpl : c.natDegree ≤ Φ.natDegree := natDegreeBound_17 rfl hi hdvd
  have hNatDegreeEqFinrank : Φ.natDegree = Module.finrank E (RatFunc K) := by
    rw [← Polynomial.natDegree_map_eq_of_injective hinj, hΦ,
      Polynomial.natDegree_map_eq_of_injective (algebraMap E (RatFunc K)).injective,
      ← (RatFunc.IntermediateField.adjoinXEquiv E).toLinearEquiv.finrank_eq,
      IntermediateField.adjoin.finrank hint]
  have hFinrankIntermediateField : Module.finrank (IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c})
      (RatFunc K) = c.natDegree := by
    rw [RatFunc.finrank_eq_max_natDegree, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
      Polynomial.natDegree_one, max_eq_left (Nat.zero_le _)]
  have : FiniteDimensional (IntermediateField.adjoin K {algebraMap K[X] (RatFunc K) c})
      (RatFunc K) := Module.finite_of_finrank_pos (by rw [hFinrankIntermediateField]; exact hi)
  refine ⟨c, hi, (IntermediateField.eq_of_le_of_finrank_le'
    (IntermediateField.adjoin_simple_le_iff.mpr hMulLeJ) ?_).symm⟩
  rw [hFinrankIntermediateField, ← hNatDegreeEqFinrank]
  exact hdegImpl

theorem uIdentity_47 {u r s c : K[X]} (hc : 0 < c.natDegree)
    (h : u * s.comp c = r.comp c) (hs : s.comp c ≠ 0) : ∃ u₁ : K[X], u = u₁.comp c := by
  classical
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hs
  have hg0 : gcd r s ≠ 0 := fun h0 => hs0 ((gcd_eq_zero_iff r s).1 h0).2
  have hcop := isCoprime_div_gcd_div_gcd (p := r) hs0
  have hr : r = gcd r s * (r / gcd r s) :=
    (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_left r s)).symm
  have hs' : s = gcd r s * (s / gcd r s) :=
    (EuclideanDomain.mul_div_cancel' hg0 (gcd_dvd_right r s)).symm
  set g := gcd r s
  set r' := r / g
  set s' := s / g
  rw [hr, hs', Polynomial.mul_comp, Polynomial.mul_comp] at h
  have hgcImpl : g.comp c ≠ 0 := fun h0 => hg0 (fEqZero_9 hc h0)
  have h' : u * s'.comp c = r'.comp c := mul_left_cancel₀ hgcImpl (by rw [← h]; ring)
  have hIsCoprimeEqPowLeft : IsCoprime (r'.comp c) (s'.comp c) := hcop.map (Polynomial.compRingHom c)
  have hunit : IsUnit (s'.comp c) := hIsCoprimeEqPowLeft.isUnit_of_dvd' ⟨u, by rw [← h']; ring⟩ dvd_rfl
  have hdegImpl : s'.natDegree = 0 := by
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [Polynomial.natDegree_comp] at h0
    exact (mul_eq_zero.1 h0).resolve_right hc.ne'
  obtain ⟨e, he⟩ : ∃ e : K, s' = Polynomial.C e := ⟨_, Polynomial.eq_C_of_natDegree_eq_zero hdegImpl⟩
  have he0 : e ≠ 0 := by
    intro h0
    rw [h0, Polynomial.C_0] at he
    rw [he, Polynomial.zero_comp] at hunit
    exact not_isUnit_zero hunit
  refine ⟨Polynomial.C e⁻¹ * r', ?_⟩
  rw [Polynomial.mul_comp, Polynomial.C_comp, ← h', he, Polynomial.C_comp, mul_comm u,
    ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ he0, Polynomial.C_1, one_mul]

theorem strictMonoMemSubalgebra {p q : K[X]} (hpq : 0 < p.natDegree ∨ 0 < q.natDegree) :
    ∃ (c p₁ q₁ : K[X]) (A B : MvPolynomial (Fin 2) K), 0 < c.natDegree ∧ p = p₁.comp c ∧
      q = q₁.comp c ∧
      aeval ![p₁, q₁] B ≠ 0 ∧ aeval ![p₁, q₁] A = Polynomial.X * aeval ![p₁, q₁] B := by
  obtain ⟨c, hc, hE⟩ := natDegreeEqIntermediateField hpq
  have hinj : Function.Injective (algebraMap K[X] (RatFunc K)) := IsFractionRing.injective _ _
  have hfac : ∀ u : K[X], algebraMap K[X] (RatFunc K) u ∈ intermediateFieldRatFunc p q →
      ∃ u₁ : K[X], u = u₁.comp c := by
    intro u hu
    rw [hE, IntermediateField.mem_adjoin_simple_iff] at hu
    obtain ⟨r, s, hrs⟩ := hu
    rw [polynomialEqAlgebraMap_9, polynomialEqAlgebraMap_9] at hrs
    by_cases hs : s.comp c = 0
    · rw [hs, map_zero, div_zero] at hrs
      exact ⟨0, by rw [Polynomial.zero_comp]; exact hinj (by rw [hrs, map_zero])⟩
    · refine uIdentity_47 (r := r) hc (hinj ?_) hs
      rw [map_mul, hrs, div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).2 hs)]
  have hcmem : algebraMap K[X] (RatFunc K) c ∈ intermediateFieldRatFunc p q := by
    rw [hE]
    exact IntermediateField.mem_adjoin_simple_self K _
  rw [IntermediateField.mem_adjoin_range_iff] at hcmem
  obtain ⟨A, B, hAB⟩ := hcmem
  rw [aevalEqAlgebraMap_45, aevalEqAlgebraMap_45] at hAB
  have hBDistinct : aeval ![p, q] B ≠ 0 := by
    intro h0
    rw [h0, map_zero, div_zero] at hAB
    have hc0 : c = 0 := hinj (by rw [hAB, map_zero])
    rw [hc0, Polynomial.natDegree_zero] at hc
    exact lt_irrefl 0 hc
  have hAB' : aeval ![p, q] A = c * aeval ![p, q] B := by
    apply hinj
    rw [map_mul, hAB, div_mul_cancel₀ _ ((map_ne_zero_iff _ hinj).2 hBDistinct)]
  obtain ⟨p₁, hp₁⟩ := hfac p (IntermediateField.subset_adjoin _ _ ⟨0, rfl⟩)
  obtain ⟨q₁, hq₁⟩ := hfac q (IntermediateField.subset_adjoin _ _ ⟨1, rfl⟩)
  subst hp₁ hq₁
  refine ⟨c, p₁, q₁, A, B, hc, rfl, rfl, ?_, ?_⟩
  · intro h0
    apply hBDistinct
    rw [aevalIdentity_27, h0, Polynomial.zero_comp]
  · rw [← sub_eq_zero]
    apply fEqZero_9 hc
    rw [Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp, ← aevalIdentity_27, ← aevalIdentity_27,
      hAB', sub_self]

end Field

end IsIntegralAdjoinCondition.NatDegreeCLeadingCoeffSubOfDegreeTheory

end Arithmetic.Deduction.BinaryValues
