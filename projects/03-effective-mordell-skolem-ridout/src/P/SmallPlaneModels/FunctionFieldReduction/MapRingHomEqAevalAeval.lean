module
public import P.SmallPlaneModels.FunctionFieldReduction.AlgebraMapEqOne

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

namespace NumberFieldFinrankCondition

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]
  {R : NumberFieldFinrankCondition k L cardFactorial FrameCondition}

private theorem aevalAevalEqAeval_3 {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B)
    (A : S[X][Y]) : aevalAeval x y A = (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).eval y := by
  have h : ((aevalAeval x y : S[X][Y] →ₐ[S] B) : S[X][Y] →+* B) =
      (evalRingHom y).comp (mapRingHom (aeval x : S[X] →ₐ[S] B).toRingHom) :=
    ringHom_ext (fun a => by simp) (by simp)
  exact congrArg (fun φ : S[X][Y] →+* B => φ A) h

private theorem aevalAevalEqRange {S B : Type} [CommRing S] [CommRing B] [Algebra S B] (x y : B) {n : ℕ}
    {A : S[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A = ∑ j : Fin n, aeval x (A.coeff j) * y ^ (j : ℕ) := by
  rcases eq_or_ne A 0 with rfl | h0
  · simp
  have hN : (A.map (aeval x : S[X] →ₐ[S] B).toRingHom).natDegree < n :=
    natDegree_map_le.trans_lt ((natDegree_lt_iff_degree_lt h0).mpr hA)
  rw [aevalAevalEqAeval_3, eval_eq_sum_range' hN, ← Fin.sum_univ_eq_sum_range]
  simp [coeff_map]

theorem OrthonormalCondition.aevalAevalIffCoeff {x y : L} {n : ℕ} (h : R.OrthonormalCondition x fun j : Fin n => y ^ (j : ℕ))
    {A : k[X][Y]} (hA : A.degree < n) :
    aevalAeval x y A ∈ R.W ↔ ∀ j i, (A.coeff j).coeff i ∈ R.valuationSubringInProof_11 := by
  rw [aevalAevalEqRange x y hA]
  constructor
  · intro hW j i
    rw [ValuationSubring.mem_comap, iffValuationLeOneIff]
    by_cases hj : j < n
    · exact (h.algebraMapLeAeval (fun j : Fin n => A.coeff j) ⟨j, hj⟩ i).trans (iffValuationLeOneIff.mp hW)
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      simp
  · intro hc
    refine R.W.sum_mem fun j _ => mul_mem ?_ (h.mem j)
    obtain ⟨q, hq, -⟩ := algebraMapEqNatDegree (R := R) (hc j)
    rw [← hq, aeval_map_algebraMap]
    exact (isLocalRingEqEval h.spanEqTop_2.mem q).1

theorem mapRingHomEqA {A : k[X][Y]} (hA : ∀ j i, (A.coeff j).coeff i ∈ R.valuationSubringInProof_11) :
    ∃ A' : R.valuationSubringInProof_11[X][Y], A'.map (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) = A := by
  have hl : A ∈ lifts (mapRingHom (algebraMap R.valuationSubringInProof_11 k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    obtain ⟨q, hq, -⟩ := algebraMapEqNatDegree (R := R) (hA j)
    exact ⟨q, by rw [coe_mapRingHom, hq]⟩
  exact (mem_lifts A).1 hl

theorem aevalIffCoeff {x : L} (hx : Transcendental cardFactorial (R.existsPresheafStalk x)) {p : k[X]} :
    aeval x p ∈ R.W ↔ ∀ i, p.coeff i ∈ R.valuationSubringInProof_11 := by
  have hxW : x ∈ R.W := iffValuationLeOneIff.mpr (oneIdentity_37 hx).le
  constructor
  · intro hW i
    rw [ValuationSubring.mem_comap, iffValuationLeOneIff]
    exact ((algebraMapIdentity_51 hx p).1 i).trans (iffValuationLeOneIff.mp hW)
  · intro hc
    obtain ⟨q, hq, -⟩ := algebraMapEqNatDegree (R := R) hc
    rw [← hq, aeval_map_algebraMap]
    exact (isLocalRingEqEval hxW q).1

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

private theorem algebraMapEqAevalAeval_4 (x y : K) (A : F[X][Y]) :
    algebraMap K L (aevalAeval x y A) =
      aevalAeval (algebraMap K L x) (algebraMap K L y) (A.map (mapRingHom (algebraMap F k))) := by
  have h : (algebraMap K L).comp ((aevalAeval x y : F[X][Y] →ₐ[F] K) : F[X][Y] →+* K) =
      ((aevalAeval (algebraMap K L x) (algebraMap K L y) : k[X][Y] →ₐ[k] L) : k[X][Y] →+* L).comp
        (mapRingHom (mapRingHom (algebraMap F k))) := by
    refine ringHom_ext (fun p => ?_) ?_
    · simp only [RingHom.comp_apply, RingHom.coe_coe, aevalAeval_C, coe_mapRingHom, map_C, aeval_map_algebraMap]
      exact (aeval_algebraMap_apply L x p).symm
    · simp
  exact congrArg (fun φ : F[X][Y] →+* L => φ A) h

theorem OrthonormalCondition.algebraMapIff_11 {x y : K} {n : ℕ}
    (h : R.OrthonormalCondition (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : F[X][Y]}
    (hA : A.degree < n) :
    algebraMap K L (aevalAeval x y A) ∈ R.W ↔ ∀ j i, algebraMap F L ((A.coeff j).coeff i) ∈ R.W := by
  have hA' : (A.map (mapRingHom (algebraMap F k))).degree < n := degree_map_le.trans_lt hA
  rw [algebraMapEqAevalAeval_4 (k := k), h.aevalAevalIffCoeff hA']
  simp only [coeff_map, coe_mapRingHom, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

theorem algebraMapIff_60 {x : K} (hx : Transcendental cardFactorial (R.existsPresheafStalk (algebraMap K L x))) {p : F[X]} :
    algebraMap K L (aeval x p) ∈ R.W ↔ ∀ i, algebraMap F L (p.coeff i) ∈ R.W := by
  rw [← aeval_algebraMap_apply, ← aeval_map_algebraMap k, aevalIffCoeff hx]
  simp only [coeff_map, ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply F k L]

variable (F) in
theorem OrthonormalCondition.mapRingHomEqAevalAeval [Algebra.IsPushout F K k L] {x y f : K} {n : ℕ}
    (h : R.OrthonormalCondition (algebraMap K L x) fun j : Fin n => algebraMap K L y ^ (j : ℕ)) {A : k[X][Y]}
    (hA : A.degree < n) (hf : aevalAeval (algebraMap K L x) (algebraMap K L y) A = algebraMap K L f) :
    ∃ A' : F[X][Y], A'.map (mapRingHom (algebraMap F k)) = A ∧ aevalAeval x y A' = f := by
  have h' : R.OrthonormalCondition (algebraMap K L x) fun j : Fin n => algebraMap K L (y ^ (j : ℕ)) := by
    simpa only [map_pow] using h
  have hc : algebraMap K L f =
      ∑ j : Fin n, aeval (algebraMap K L x) (A.coeff j) * algebraMap K L (y ^ (j : ℕ)) := by
    rw [← hf, aevalAevalEqRange _ _ hA]
    simp only [map_pow]
  obtain ⟨c', hc'⟩ := h'.existsBaseChangeToAffine (y := fun j : Fin n => y ^ (j : ℕ)) F hc
  have hl : A ∈ lifts (mapRingHom (algebraMap F k)) := (lifts_iff_coeff_lifts A).2 fun j => by
    by_cases hj : j < n
    · exact ⟨c' ⟨j, hj⟩, hc' ⟨j, hj⟩⟩
    · rw [coeff_eq_zero_of_degree_lt (hA.trans_le (by exact_mod_cast not_lt.mp hj))]
      exact ⟨0, map_zero _⟩
  obtain ⟨A', rfl⟩ := (mem_lifts A).1 hl
  refine ⟨A', rfl, (algebraMap K L).injective ?_⟩
  rw [algebraMapEqAevalAeval_4 (k := k), hf]

end NumberFieldFinrankCondition

end Arithmetic.CurveReduction
