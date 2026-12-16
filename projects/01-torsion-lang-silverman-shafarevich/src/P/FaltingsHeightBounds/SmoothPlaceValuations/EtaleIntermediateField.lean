module
public import P.FaltingsHeightBounds.SmoothPlaceValuations.ArithmeticAbelianHeightsCondition
public import P.FaltingsHeightBounds.SmoothPlaceValuations.HcommUnionComm
public import P.FaltingsHeightBounds.SmoothPlaceValuations.Submodule
public import P.FaltingsHeightBounds.SmoothPlaceValuations.AlgebraMapRingHom2

noncomputable section
namespace Arithmetic.AbelianHeights.SmoothPlaces
open Dual
open scoped NNReal

namespace FreeRing

theorem oneBound_116 {K L : Type} [Field K] [Field L] [Algebra K L] (v : Valuation L ℝ≥0) {p : Polynomial K}
    (hp : p.Monic) (hc : ∀ i, v (algebraMap K L (p.coeff i)) ≤ 1) {y : L} (hy : Polynomial.aeval y p = 0) :
    v y ≤ 1 := by
  by_contra h
  push_neg at h
  have hy0 : (0 : ℝ≥0) < v y := lt_trans zero_lt_one h
  rw [hp.as_sum] at hy
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at hy
  have heq := eq_neg_of_add_eq_zero_left hy
  have hlt : v (∑ i ∈ Finset.range p.natDegree, algebraMap K L (p.coeff i) * y ^ i) < v y ^ p.natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ hy0.ne')
    intro i hi
    rw [map_mul, map_pow]
    calc v (algebraMap K L (p.coeff i)) * v y ^ i ≤ 1 * v y ^ i := mul_le_mul_of_nonneg_right (hc i) zero_le
      _ = v y ^ i := one_mul _
      _ < v y ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have h2 := congrArg v heq
  rw [map_pow, Valuation.map_neg] at h2
  rw [← h2] at hlt
  exact lt_irrefl _ hlt

theorem mulIdentity_1554 {Ω : Type} [Field Ω] (w : Valuation Ω ℝ≥0) (R : Subring Ω) (S : Set Ω)
    (hS : ∀ s ∈ S, ∃ β ∈ R, w β = 1 ∧ s * β ∈ R) : ∀ x ∈ Subring.closure S, ∃ β ∈ R, w β = 1 ∧ x * β ∈ R := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx => exact hS x hx
  | zero => exact ⟨1, R.one_mem, map_one w, by simpa using R.zero_mem⟩
  | one => exact ⟨1, R.one_mem, map_one w, by simpa using R.one_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨β, hβ, hValuationIdentity_13, hOneStrictBound_6⟩ := hx
    obtain ⟨γ, hγ, hMulIdentity_98, hDistEqBy_4⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, hValuationIdentity_13, hMulIdentity_98, one_mul], ?_⟩
    rw [show (x + y) * (β * γ) = x * β * γ + y * γ * β by ring]
    exact R.add_mem (R.mul_mem hOneStrictBound_6 hγ) (R.mul_mem hDistEqBy_4 hβ)
  | neg x _ hx =>
    obtain ⟨β, hβ, hValuationIdentity_13, hOneStrictBound_6⟩ := hx
    exact ⟨β, hβ, hValuationIdentity_13, by rw [neg_mul]; exact R.neg_mem hOneStrictBound_6⟩
  | mul x y _ _ hx hy =>
    obtain ⟨β, hβ, hValuationIdentity_13, hOneStrictBound_6⟩ := hx
    obtain ⟨γ, hγ, hMulIdentity_98, hDistEqBy_4⟩ := hy
    refine ⟨β * γ, R.mul_mem hβ hγ, by rw [map_mul, hValuationIdentity_13, hMulIdentity_98, one_mul], ?_⟩
    rw [show x * y * (β * γ) = x * β * (y * γ) by ring]
    exact R.mul_mem hOneStrictBound_6 hDistEqBy_4

theorem coeffLeSupport_3 {E : Type} [Field E] {g : ℕ} (u : Valuation E ℝ≥0) (P : MvPolynomial (Fin g) E)
    (d : Fin g →₀ ℕ) : u (P.coeff d) ≤ P.support.sup fun d => u (P.coeff d) := by
  classical
  by_cases hd : d ∈ P.support
  · exact Finset.le_sup (f := fun d => u (P.coeff d)) hd
  · rw [MvPolynomial.notMem_support_iff.1 hd, map_zero]
    exact zero_le

theorem coeffEqMvPolynomial_13 {E F : Type} [Field E] [Field F] [Algebra E F] {g : ℕ} (u : Valuation E ℝ≥0)
    (v : Valuation F ℝ≥0) (T : Fin g → F) (hG : ContinuousOnPtsCondition u v T) (htop : IntermediateField.adjoin E (Set.range T) = ⊤)
    (x : F) (hx : v x ≤ 1) : ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
      v (MvPolynomial.aeval T B) = 1 ∧ x * MvPolynomial.aeval T B = MvPolynomial.aeval T A := by
  classical
  have hx' : x ∈ IntermediateField.adjoin E (Set.range T) := htop ▸ IntermediateField.mem_top
  obtain ⟨r, hr, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hx'
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hq
  change v (MvPolynomial.aeval T P / MvPolynomial.aeval T Q) ≤ 1 at hx
  change ∃ A B : MvPolynomial (Fin g) E, (∀ d, u (A.coeff d) ≤ 1 ∧ u (B.coeff d) ≤ 1) ∧
    v (MvPolynomial.aeval T B) = 1 ∧
      MvPolynomial.aeval T P / MvPolynomial.aeval T Q * MvPolynomial.aeval T B = MvPolynomial.aeval T A
  by_cases hQ : MvPolynomial.aeval T Q = 0
  · refine ⟨0, 1, fun d => ⟨by simp, ?_⟩, by simp, by simp [hQ]⟩
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  have hAevalGtElim : Q ≠ 0 := by rintro rfl; exact hQ (map_zero _)
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_mem_eq_sup Q.support (MvPolynomial.support_nonempty.2 hAevalGtElim)
    fun d => u (Q.coeff d)
  set c := Q.coeff d₀
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 hd₀
  have hValuationLtOne_3 : v (MvPolynomial.aeval T Q) = u c := by rw [hG Q, hmax]
  have hvc : ∀ e : E, v (algebraMap E F e) = u e := fun e => by
    by_cases he : e = 0
    · simp [he]
    have := hG (MvPolynomial.C e)
    rw [MvPolynomial.aeval_C, MvPolynomial.support_C, if_neg he] at this
    simpa using this
  have huc : u c ≠ 0 := by rw [← hValuationLtOne_3]; exact (Valuation.ne_zero_iff v).2 hQ
  refine ⟨MvPolynomial.C c⁻¹ * P, MvPolynomial.C c⁻¹ * Q, fun d => ⟨?_, ?_⟩, ?_, ?_⟩
  · have hA : v (MvPolynomial.aeval T (MvPolynomial.C c⁻¹ * P)) ≤ 1 := by
      rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀]
      rw [map_div₀, hValuationLtOne_3] at hx
      rwa [div_eq_inv_mul] at hx
    exact (coeffLeSupport_3 u _ d).trans ((hG _).symm.le.trans hA)
  · rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    calc (u c)⁻¹ * u (Q.coeff d) ≤ (u c)⁻¹ * u c := by gcongr; exact (coeffLeSupport_3 u Q d).trans hmax.le
      _ = 1 := inv_mul_cancel₀ huc
  · rw [map_mul, MvPolynomial.aeval_C, map_mul, hvc, map_inv₀, hValuationLtOne_3, inv_mul_cancel₀ huc]
  · rw [map_mul, map_mul, MvPolynomial.aeval_C, mul_comm (algebraMap E F c⁻¹), ← mul_assoc,
      div_mul_cancel₀ _ hQ, mul_comm]

end FreeRing

open FreeRing in
public theorem etaleIntermediateField : FilterConditionFreeRingCondition_6 := by
  classical
  intro hF hAlgebraMapMembership hSubmoduleLeM F E Ω _ _ _ _ _ _ a b s w hW g hP ⟨T, hT⟩ htargetInProof_2
  obtain ⟨y, hy⟩ := hT.etale
  have setInProof_4 := (hSubmoduleLeM F E Ω a b s w hW htargetInProof_2).2.1 g T hT.algebraicIndependentIdentity
  set K₀ : IntermediateField AlgebraicClosureCarrier F := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range T) with hK₀
  set E' : IntermediateField AlgebraicClosureCarrier Ω := IntermediateField.adjoin AlgebraicClosureCarrier (Set.range b ∪ a '' (K₀ : Set F)) with hEImpl
  have hEMembership : ∀ e, b e ∈ E' := fun e => IntermediateField.subset_adjoin _ _ (Or.inl ⟨e, rfl⟩)
  have haE : ∀ k : K₀, a k ∈ E' := fun k => IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, k.2, rfl⟩)
  let j₁ : E →+* E' := (b : E →+* Ω).codRestrict E' hEMembership
  letI : Algebra E E' := j₁.toAlgebra
  haveI : IsScalarTower AlgebraicClosureCarrier E E' := IsScalarTower.of_algebraMap_eq fun c => Subtype.ext (by
    change algebraMap AlgebraicClosureCarrier Ω c = b (algebraMap AlgebraicClosureCarrier E c)
    exact (b.commutes c).symm)
  have hT0Impl : ∀ i, T i ∈ K₀ := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let T' : Fin g → E' := fun i => ⟨a (T i), haE ⟨T i, hT0Impl i⟩⟩
  have hexpImpl : ∀ P : MvPolynomial (Fin g) E, algebraMap E' Ω (MvPolynomial.aeval T' P) =
      ∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i := by
    intro P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    simp only [map_sum, map_mul, map_prod, map_pow]
    rfl
  have kInProof_3 : ∀ P : MvPolynomial (Fin g) E,
      w (∑ d ∈ P.support, b (P.coeff d) * ∏ i ∈ d.support, a (T i) ^ d i) =
        P.support.sup fun d => filterInProof_3 w b (P.coeff d) := by
    intro P
    letI : Algebra E Ω := (b : E →+* Ω).toAlgebra
    have h := setInProof_4 P
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq] at h
    exact h
  have hG' : ContinuousOnPtsCondition (filterInProof_3 w b) (w.comap (algebraMap E' Ω)) T' := fun P => by
    rw [Valuation.comap_apply, hexpImpl]
    exact kInProof_3 P
  have htop : IntermediateField.adjoin E (Set.range T') = ⊤ := by
    let Q : IntermediateField AlgebraicClosureCarrier Ω :=
      ((IntermediateField.adjoin E (Set.range T')).restrictScalars AlgebraicClosureCarrier).map E'.val
    have hLogLePow_16 : ∀ i, a (T i) ∈ Q := fun i => (IntermediateField.mem_map _).2
      ⟨T' i, (IntermediateField.mem_restrictScalars AlgebraicClosureCarrier).2 (IntermediateField.subset_adjoin E _ ⟨i, rfl⟩), rfl⟩
    have hByIdentity_130 : K₀.map a ≤ Q := by
      rw [hK₀, IntermediateField.adjoin_map]
      exact IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hLogLePow_16 i)
    have hGt_9 : E' ≤ Q := IntermediateField.adjoin_le_iff.2 (Set.union_subset
      (by
        rintro _ ⟨e, rfl⟩
        exact (IntermediateField.mem_map _).2 ⟨algebraMap E E' e,
          (IntermediateField.mem_restrictScalars AlgebraicClosureCarrier).2 ((IntermediateField.adjoin E (Set.range T')).algebraMap_mem e),
          rfl⟩)
      (by rintro _ ⟨k, hk, rfl⟩; exact hByIdentity_130 ⟨k, hk, rfl⟩))
    refine eq_top_iff.2 fun e _ => ?_
    obtain ⟨m, hm, hme⟩ := (IntermediateField.mem_map _).1 (hGt_9 e.2)
    have hMEqSubtype : m = e := Subtype.ext hme
    rw [← hMEqSubtype]
    exact (IntermediateField.mem_restrictScalars AlgebraicClosureCarrier).1 hm
  let wittVector_5 : K₀ →+* E' := ((a : F →+* Ω).comp (algebraMap K₀ F)).codRestrict E' haE
  letI : Algebra K₀ E' := wittVector_5.toAlgebra
  have hb : ∀ k, algebraMap E' Ω (wittVector_5 k) = a k := fun k => rfl
  have hb' : ∀ k, ((wittVector_5 k : E') : Ω) = a k := fun k => rfl
  have hP' := ValuationCondition_6.hcommUnionComm _ _ _ _ _ _ _ _ hP
  have hcomp : IsCompositum (algebraMap K₀ F) (algebraMap K₀ E') (a : F →+* Ω) (algebraMap E' Ω) := by
    refine ⟨RingHom.ext fun k => rfl, fun n x hx => ?_, ?_⟩
    · letI := (a : F →+* Ω).toAlgebra
      rw [Fintype.linearIndependent_iff] at hx ⊢
      have key := ValuationCondition_6.rangeAdjoin AlgebraicClosureCarrier E F Ω b a K₀ hP' n (fun j => algebraMap E' Ω (x j))
        (fun j => (x j).2)
        (fun c hc => funext fun j => hx c ((algebraMap E' Ω).injective (by
          rw [map_sum, map_zero]
          simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra, hb, hb'] using hc)) j)
      intro f hf
      exact congrFun (key f (by simpa [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using hf))
    · rw [eq_top_iff, ← hP.2.2]
      refine Subfield.closure_mono (Set.union_subset ?_ ?_)
      · rintro _ ⟨e, rfl⟩
        exact Or.inr ⟨j₁ e, rfl⟩
      · rintro _ ⟨f, rfl⟩
        exact Or.inl ⟨f, rfl⟩
  have isAlgebraicInProof_148 : IsIntegralAlgebraMapCondition E' w (a y) := ValuationCondition_6.algebraMapRingHom K₀ F E' Ω a (filterInProof_3 w a) w y hcomp (fun _ => rfl) hy
  refine ⟨fun x _ hx => ?_, fun hplImpl => ?_⟩
  · set R : Subring Ω := Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1})
    have aevalEqEvalEval : ∀ P : MvPolynomial (Fin g) E, (∀ d, filterInProof_3 w b (P.coeff d) ≤ 1) →
        algebraMap E' Ω (MvPolynomial.aeval T' P) ∈ R := by
      intro P hP
      rw [hexpImpl]
      refine R.sum_mem fun d _ => R.mul_mem (Subring.subset_closure (Or.inr ⟨P.coeff d, hP d, rfl⟩)) ?_
      exact R.prod_mem fun i _ => R.pow_mem (Subring.subset_closure (Or.inl ⟨T i, hT.frame.mem i, rfl⟩)) _
    have hyv : w (a y) ≤ 1 := oneBound_116 (filterInProof_3 w a) (minpoly.monic hy.1) hy.2.2.1 (minpoly.aeval _ _)
    have hgen : ∀ z ∈ insert (a y) {z ∈ Set.range (algebraMap E' Ω) | w z ≤ 1}, ∃ β ∈ R, w β = 1 ∧ z * β ∈ R := by
      rintro z (rfl | ⟨⟨e, rfl⟩, he⟩)
      · exact ⟨1, R.one_mem, map_one w, by rw [mul_one]; exact Subring.subset_closure (Or.inl ⟨y, hyv, rfl⟩)⟩
      · obtain ⟨A, B, hAB, hB1, heq⟩ := coeffEqMvPolynomial_13 (filterInProof_3 w b) (w.comap (algebraMap E' Ω)) T' hG' htop e he
        refine ⟨_, aevalEqEvalEval B fun d => (hAB d).2, hB1, ?_⟩
        rw [← map_mul, heq]
        exact aevalEqEvalEval A fun d => (hAB d).1
    obtain ⟨α, hα, β, hβ, hValuationIdentity_13, hOneStrictBound_6⟩ := hAlgebraMapMembership E' Ω w (a y) isAlgebraicInProof_148 x hx
    obtain ⟨β₁, hβ₁, hMulIdentity_545, hMulIdentity_543⟩ := mulIdentity_1554 w R _ hgen α hα
    obtain ⟨β₂, hOneBound_49, hMulIdentity_541, hMulIdentity_544⟩ := mulIdentity_1554 w R _ hgen β hβ
    refine ⟨α * β₁ * β₂, R.mul_mem hMulIdentity_543 hOneBound_49, β * β₂ * β₁, R.mul_mem hMulIdentity_544 hβ₁, ?_, ?_⟩
    · rw [map_mul, map_mul, hValuationIdentity_13, hMulIdentity_545, hMulIdentity_541, one_mul, one_mul]
    · rw [← hOneStrictBound_6]
      ring
  · have errInProof_16 := (hF.dualInProof_25 E E' g T' s (filterInProof_3 w b) (w.comap (algebraMap E' Ω)) hplImpl htop hG').1
    exact (hF.dualInProof_26 E' Ω s w (a y) errInProof_16 isAlgebraicInProof_148).1

end Arithmetic.AbelianHeights.SmoothPlaces
