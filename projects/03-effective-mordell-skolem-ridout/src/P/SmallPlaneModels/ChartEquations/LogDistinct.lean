module
public import P.SmallPlaneModels.ChartEquations.GenusMvPolynomialNeZeroNatDegreeEq
public import P.SmallPlaneModels.ChartEquations.MulLeftWithZero

@[expose] public section

noncomputable section

open AlgebraicFunctionFields.V FunctionFieldDifferentials Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic.CurveReduction

variable {k K : Type} [Field k] [IsAlgClosed k] [Field K] [Algebra k K] [submoduleInProof_4 k K]
  {ξ s η : K} {π : k[X]} {r d m w : ℕ} {a : Fin r → k}

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalLeMax (P : valuationSubringInProof k K) (x : K) (q : k[X]) :
    P.1 (aeval x q) ≤ max 1 (P.1 x) ^ q.natDegree := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun i hi => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  refine mul_le_of_le_one_of_le ((P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero])) ?_
  exact (pow_le_pow_left₀ zero_le (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem aevalEqWithZero (P : valuationSubringInProof k K) {x : K} (hx : P.1 x = WithZero.exp 1) {q : k[X]}
    (hq : q.Monic) : P.1 (aeval x q) = WithZero.exp (q.natDegree : ℤ) := by
  have hlt : P.1 (aeval x (∑ i ∈ Finset.range q.natDegree, C (q.coeff i) * X ^ i)) <
      WithZero.exp (q.natDegree : ℤ) := by
    rw [map_sum]
    refine Valuation.map_sum_lt _ WithZero.exp_ne_zero fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, map_mul, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul,
      mul_one]
    refine (mul_le_of_le_one_left' ((P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero]))).trans_lt ?_
    exact WithZero.exp_lt_exp.2 (by have := Finset.mem_range.1 hi; omega)
  conv_lhs => rw [hq.as_sum]
  rw [map_add, Valuation.map_add_eq_of_lt_left] <;>
    rw [map_pow, aeval_X, map_pow, hx, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  exact hlt

private theorem existsMapSubFinsupp {A : Dv k K} (hA : 2 * (genusImpl k K : ℤ) ≤ A.degree) (Q : valuationSubringInProof k K) :
    ∃ f ∈ pImpl A, WithZeroExpCondition A f Q := by
  have h1 := canonicalHeightsEqDegree (D := A) (by omega)
  have h2 := canonicalHeightsEqDegree (D := A - mvPolynomialEqAeval Q) (by rw [map_sub, Finsupp.degree_single]; omega)
  rw [map_sub, Finsupp.degree_single] at h2
  have hlt : pImpl (A - mvPolynomialEqAeval Q) < pImpl A := Submodule.lt_of_le_of_finrank_lt_finrank
    (withZeroExpLeExpLe (sub_le_self _ (by simp))) (by change canonicalHeights_2 _ < canonicalHeights_2 _; omega)
  obtain ⟨f, hf, hf'⟩ := SetLike.exists_of_lt hlt
  exact ⟨f, hf, withZeroIdentity_2 hf hf'⟩

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem maxIdentity_32 (D : Dv k K) (P : valuationSubringInProof k K) : D⁻ P = max (-D P) 0 := by
  rw [negPart_def, Finsupp.sup_apply, Finsupp.neg_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem maxIdentity_110 (D : Dv k K) (P : valuationSubringInProof k K) : D⁺ P = max (D P) 0 := by
  rw [posPart_def, Finsupp.sup_apply, Finsupp.zero_apply]

omit [IsAlgClosed k] [submoduleInProof_4 k K] in
private theorem valuationSubringIff (P : valuationSubringInProof k K) {f : K} (hf : f ≠ 0) : P.1 f < 1 ↔ 0 < P.valuationIdentity f := by
  rw [P.subtypeIdentity hf, ← WithZero.exp_zero, WithZero.exp_lt_exp, neg_lt_zero]

theorem GenusMvPolynomialNeZeroNatDegreeEq.aevalAevalEqEvalEval (h : GenusMvPolynomialNeZeroNatDegreeEq ξ s π d a) (hValueNonneg_21 : η ≠ 0) (hη : η ∈ submoduleInProof_62 k ξ w) (i : Fin r)
    (hordImpl : ∀ P : valuationSubringInProof k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.valuationIdentity η + w * supportValuationSubring k ξ P = 1) {e v : ℕ}
    (hvImpl : 4 * d + 2 ≤ v) {Q : valuationSubringInProof k K} (hQ : Q.valuationIdentity (aeval ξ π - algebraMap k K (a i)) = e) (he : 0 < e) :
    ∃ T ∈ submoduleInProof_62 k ξ v, ∃ D ∈ submoduleInProof_62 k ξ (v + e * w), (aeval ξ π - algebraMap k K (a i)) * D = T * η ^ e ∧
      WithZeroExpCondition ((v : ℤ) • supportValuationSubring k ξ) T Q := by
  obtain ⟨inlInProof_57, hdegImpl, -, -, -⟩ := h.detLogIff (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  have hW := (degreeEqGenus (k := k) h.mvPolynomialInProof_17).1
  have hg := h.genusBound
  let E : Dv k K := (natDegreeBound k τ).mapRange (fun z => max (z - e) 0) (by simp)
  have hE : ∀ P, E P = max (P.valuationIdentity τ - e) 0 := fun P => by simp [E, valuationIdentityIdentity_3]
  have hE0 : 0 ≤ E := Finsupp.le_def.2 fun P => by simp [hE]
  have hc : (((8 * genusImpl k K - 8) * d : ℕ) : ℤ) = (8 * (genusImpl k K : ℤ) - 8) * d := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring
  have hEle : E.degree ≤ (8 * (genusImpl k K : ℤ) - 8) * d := by
    rw [← hc, ← hdegImpl]
    have := AlgebraicFunctionFields.V.OfSubmoduleQuotientExpEqOneTheory.degreeNonneg (D := (natDegreeBound k τ)⁺ - E) (Finsupp.le_def.2 fun P => by
      rw [Finsupp.coe_zero, Pi.zero_apply, Finsupp.sub_apply, maxIdentity_110, hE, valuationIdentityIdentity_3]
      exact sub_nonneg.2 (max_le_max (by omega) le_rfl))
    rw [map_sub] at this
    omega
  have hv' : (4 * d + 2 : ℤ) ≤ v := by exact_mod_cast hvImpl
  have hprodImpl := mul_le_mul_of_nonneg_right hv' (show (0 : ℤ) ≤ 2 * genusImpl k K - 2 by omega)
  obtain ⟨T, hT, hLogLePow_16⟩ := existsMapSubFinsupp (A := (v : ℤ) • supportValuationSubring k ξ - E) (by
    rw [map_sub, map_zsmul, hW, smul_eq_mul]
    nlinarith) Q
  have hGt_9 : E Q = 0 := by rw [hE, hQ]; simp
  have hT0Impl : T ≠ 0 := hLogLePow_16.lamNeZero
  have hD0 : T * η ^ e / τ ≠ 0 := div_ne_zero (mul_ne_zero hT0Impl (pow_ne_zero _ hValueNonneg_21)) inlInProof_57
  refine ⟨T, withZeroExpLeExpLe (sub_le_self _ hE0) hT, T * η ^ e / τ, ?_, by field_simp, ?_⟩
  · have existsCongr := (valuationIdentityIff_3 hValueNonneg_21).1 hη
    have hT' := (valuationIdentityIff_3 hT0Impl).1 hT
    refine (valuationIdentityIff_3 hD0).2 fun P => ?_
    have hordD : P.valuationIdentity (T * η ^ e / τ) + P.valuationIdentity τ = P.valuationIdentity T + e * P.valuationIdentity η := by
      rw [← P.orderIdentity_2 hD0 inlInProof_57, div_mul_cancel₀ _ inlInProof_57, P.orderIdentity_2 hT0Impl (pow_ne_zero _ hValueNonneg_21), ← zpow_natCast,
        P.valuationIdentityIdentity]
    have a1 := hT' P
    have a2 := existsCongr P
    have a3 := hE P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at a1 a2 ⊢
    push_cast
    by_cases hz : P.1 τ < 1
    · have h1 := hordImpl P hz
      have h2 := congrArg ((e : ℤ) * ·) h1
      have h3 : P.valuationIdentity τ - e ≤ E P := by rw [a3]; exact le_max_left _ _
      linarith
    · have h1 : P.valuationIdentity τ ≤ 0 := not_lt.1 fun c => hz ((valuationSubringIff P inlInProof_57).2 c)
      have h2 : 0 ≤ (e : ℤ) * (P.valuationIdentity η + w * supportValuationSubring k ξ P) := mul_nonneg (by positivity) (by linarith)
      have h3 : 0 ≤ E P := by rw [a3]; exact le_max_right _ _
      linarith
  · unfold WithZeroExpCondition at hLogLePow_16 ⊢
    rw [hLogLePow_16, Finsupp.sub_apply, hGt_9, sub_zero]

theorem GenusMvPolynomialNeZeroNatDegreeEq.logDistinct (h : GenusMvPolynomialNeZeroNatDegreeEq ξ s π d a) (hValueNonneg_21 : η ≠ 0) (i : Fin r)
    (hordImpl : ∀ P : valuationSubringInProof k K, P.1 (aeval ξ π - algebraMap k K (a i)) < 1 → P.valuationIdentity η + w * supportValuationSubring k ξ P = 1) {c M : ℕ}
    (hc : c = (8 * genusImpl k K - 8) * d) {v b : Fin c → ℕ} {T D : Fin c → K} (hT : ∀ e, T e ∈ submoduleInProof_62 k ξ (v e))
    (hD : ∀ e, D e ∈ submoduleInProof_62 k ξ (v e + (e.val + 1) * w))
    (hfac : ∀ e, (aeval ξ π - algebraMap k K (a i)) * D e = T e * η ^ (e.val + 1))
    (hex : ∀ (e : Fin c) (Q : valuationSubringInProof k K), Q.valuationIdentity (aeval ξ π - algebraMap k K (a i)) = e.val + 1 →
      WithZeroExpCondition ((v e : ℤ) • supportValuationSubring k ξ) (T e) Q)
    (hb : ∀ e, 4 * d + 4 ≤ b e) (hM : ∀ e, b e + v e + (v e + (e.val + 1) * w) = 4 * M) :
    ∃ α ∈ submoduleInProof_62 k ξ (4 * M), ∃ β : Fin c → K, (∀ e, β e ∈ submoduleInProof_62 k ξ (b e)) ∧
      s ^ M = (aeval ξ π - algebraMap k K (a i)) * α + ∑ e, β e * (T e * D e) := by
  classical
  obtain ⟨inlInProof_57, hdegImpl, hle, hfin, -⟩ := h.detLogIff (a i)
  set τ := aeval ξ π - algebraMap k K (a i) with hτ
  set W := supportValuationSubring k ξ with hWdef
  have hW := (degreeEqGenus (k := k) h.mvPolynomialInProof_17).1
  have hg := h.genusBound
  have hs0 := h.ne_zero
  have hq : (π - C (a i)).Monic := h.monic.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree h.monic.ne_zero, h.natDegree_eq]; exact_mod_cast h.pos))
  have hAevalEqMapSub : aeval ξ (π - C (a i)) = τ := by rw [map_sub, aeval_C]
  have hNatDegreeStrictBound : (π - C (a i)).natDegree = d := by rw [natDegree_sub_C, h.natDegree_eq]
  have valuationWithZero_4 : ∀ P : valuationSubringInProof k K, P.valuationIdentity ξ = -1 → P.valuationIdentity τ = -d := fun P hP => by
    have hValueNeZero_17 : ξ ≠ 0 := by rintro rfl; simp [valuationSubringInProof.valuationIdentity] at hP
    have := aevalEqWithZero P (x := ξ) (by rw [P.subtypeIdentity hValueNeZero_17, hP, neg_neg]) hq
    rw [hAevalEqMapSub, hNatDegreeStrictBound] at this
    exact valuationIdentityIdentity_10 this
  have hreg : ∀ P : valuationSubringInProof k K, 0 ≤ P.valuationIdentity ξ → 0 ≤ P.valuationIdentity τ := fun P hP => by
    have := aevalLeMax P ξ (π - C (a i))
    rw [hAevalEqMapSub, max_eq_left ((P.vAddIffValuation _).1 hP), one_pow] at this
    exact (P.vAddIffValuation _).2 this
  have hsP : ∀ P : valuationSubringInProof k K, P.valuationIdentity s + 4 * W P = max (-P.valuationIdentity ξ) 0 := fun P => by
    have := congrArg (fun D : Dv k K => D P) h.zeroAddEq
    simp only [maxIdentity_32, Finsupp.add_apply, Finsupp.smul_apply, valuationIdentityIdentity_3, smul_eq_mul] at this
    rw [this]; push_cast; ring
  have hPowEqCircleMap : ∀ n : ℕ, s ^ n ∈ pImpl (((4 * n : ℕ) : ℤ) • W) := fun n =>
    (valuationIdentityIff_3 (pow_ne_zero _ hs0)).2 fun P => by
      rw [← zpow_natCast, P.valuationIdentityIdentity, Finsupp.smul_apply, smul_eq_mul]
      have h1 : -(4 * W P) ≤ P.valuationIdentity s := by have := hsP P; have := le_max_right (-P.valuationIdentity ξ) 0; linarith
      have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n : (0 : ℤ) ≤ n)
      push_cast; linarith
  set U := τ * s ^ d with hUdef
  have hU0Impl : U ≠ 0 := mul_ne_zero inlInProof_57 (pow_ne_zero _ hs0)
  have hUBound_4 : ∀ P : valuationSubringInProof k K, 0 ≤ P.valuationIdentity U + 4 * d * W P ∧ (P.valuationIdentity τ ≤ 0 → P.valuationIdentity U + 4 * d * W P = 0) := by
    intro P
    have e1 : P.valuationIdentity U = P.valuationIdentity τ + d * P.valuationIdentity s := by
      rw [hUdef, P.orderIdentity_2 inlInProof_57 (pow_ne_zero _ hs0), ← zpow_natCast, P.valuationIdentityIdentity]
    have e2 := hsP P
    rcases (h.formallyUnramifiedLocalization P).eq_or_lt with h1 | h1
    · have e3Impl := valuationWithZero_4 P h1.symm
      have e4 : P.valuationIdentity s + 4 * W P = 1 := by rw [e2, ← h1]; norm_num
      have e5 : P.valuationIdentity U + 4 * d * W P = 0 := by linear_combination e1 + e3Impl + (d : ℤ) * e4
      exact ⟨e5.ge, fun _ => e5⟩
    · have e3Impl := hreg P (by omega)
      have e4 : P.valuationIdentity s + 4 * W P = 0 := by rw [e2]; exact max_eq_right (by omega)
      have e5 : P.valuationIdentity U + 4 * d * W P = P.valuationIdentity τ := by linear_combination e1 + (d : ℤ) * e4
      exact ⟨by rw [e5]; exact e3Impl, fun h' => by rw [e5]; omega⟩
  have hUmemImpl : U ∈ pImpl (((4 * d : ℕ) : ℤ) • W) := (valuationIdentityIff_3 hU0Impl).2 fun P => by
    rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith [(hUBound_4 P).1]
  let J : Fin c → ℤ := fun e => b e - 4 * d - 2
  let morGt : ℤ := 4 * M - 4 * d - 2
  have hJImpl : ∀ e, ((v e : ℕ) : ℤ) • W + ((v e + (e.val + 1) * w : ℕ) : ℤ) • W + J e • W = morGt • W := by
    intro e
    rw [← add_smul, ← add_smul]
    congr 1
    have := congrArg (Nat.cast : ℕ → ℤ) (hM e)
    push_cast at this ⊢
    simp only [J, morGt]
    linarith
  let φ : ((e : Fin c) → pImpl (J e • W)) →ₗ[k] K :=
    ∑ e, (LinearMap.mulLeft k (T e * D e)).comp ((pImpl (J e • W)).subtype.comp (LinearMap.proj e))
  have hφ : ∀ u, φ u = ∑ e, T e * D e * u e := fun u => by simp [φ, mul_assoc]
  have hLinearMapEqBy_3 : LinearMap.range φ ≤ pImpl (morGt • W) := by
    rintro _ ⟨u, rfl⟩
    rw [hφ]
    exact Submodule.sum_mem _ fun e _ => hJImpl e ▸ mulMemAdd_2 (mulMemAdd_2 (hT e) (hD e)) (u e).2
  have hS : {P : valuationSubringInProof k K | P.1 τ < 1}.Finite := Set.finite_coe_iff.1 hfin
  have hnot : ∀ Q ∈ hS.toFinset, ¬LinearMap.range φ ≤ pImpl (morGt • W - mvPolynomialEqAeval Q) := by
    intro Q hQ hle'
    rw [Set.Finite.mem_toFinset] at hQ
    have hn := (valuationSubringIff Q inlInProof_57).1 hQ
    have hnc : Q.valuationIdentity τ ≤ c := by rw [hc]; exact hle Q
    let e0 : Fin c := ⟨(Q.valuationIdentity τ - 1).toNat, by omega⟩
    have he0 : Q.valuationIdentity τ = e0.val + 1 := by simp only [e0]; omega
    have hLogLePow_16 := hex e0 Q he0
    have hT0Impl := hLogLePow_16.lamNeZero
    have hD0 : D e0 ≠ 0 := fun h0 => by
      have := hfac e0
      rw [h0, mul_zero] at this
      exact mul_ne_zero hT0Impl (pow_ne_zero _ hValueNonneg_21) this.symm
    have hQMembership_2 : WithZeroExpCondition (((v e0 + (e0.val + 1) * w : ℕ) : ℤ) • W) (D e0) Q := (valuationIdentityIff_6 hD0).2 (by
      have e1 := congrArg Q.valuationIdentity (hfac e0)
      rw [Q.orderIdentity_2 inlInProof_57 hD0, Q.orderIdentity_2 hT0Impl (pow_ne_zero _ hValueNonneg_21), ← zpow_natCast, Q.valuationIdentityIdentity] at e1
      have e2 := (valuationIdentityIff_6 hT0Impl).1 hLogLePow_16
      have e3Impl := hordImpl Q hQ
      simp only [Finsupp.smul_apply, smul_eq_mul] at e2 ⊢
      push_cast at e1 ⊢
      linear_combination e1 - he0 + e2 + ((e0.val : ℤ) + 1) * e3Impl)
    have hJ2 : 2 ≤ J e0 := by simp only [J]; have := hb e0; omega
    obtain ⟨u0, hu0, hWithZero_5⟩ := existsMapSubFinsupp (A := J e0 • W) (by
      rw [map_zsmul, hW, smul_eq_mul]
      nlinarith) Q
    have hx : T e0 * D e0 * u0 ∈ LinearMap.range φ :=
      ⟨Pi.single e0 ⟨u0, hu0⟩, by
        rw [hφ, Finset.sum_eq_single e0 (fun e _ he => by simp [Pi.single_eq_of_ne he]) (by simp),
          Pi.single_eq_same]⟩
    have hxQ := (hLogLePow_16.mul hQMembership_2).mul hWithZero_5
    rw [hJImpl e0] at hxQ
    exact fNotMemSub hxQ (hle' hx)
  obtain ⟨V, hV, hWiIdentity_2⟩ := withZeroIdentity_4 hLinearMapEqBy_3 hS.toFinset hnot
  obtain ⟨P₀, hP₀⟩ : ∃ P : valuationSubringInProof k K, P.1 τ < 1 := by
    by_contra hno
    simp only [not_exists, not_lt] at hno
    have h0 : (natDegreeBound k τ)⁺ = 0 := Finsupp.ext fun P => by
      rw [maxIdentity_110, Finsupp.zero_apply, valuationIdentityIdentity_3]
      exact max_eq_right (not_lt.1 fun c => (not_lt.2 (hno P)) ((valuationSubringIff P inlInProof_57).2 c))
    rw [h0, map_zero] at hdegImpl
    exact (Nat.cast_ne_zero.2 (Nat.mul_pos (by omega) h.pos).ne') hdegImpl.symm
  have hV0 : V ≠ 0 := WithZeroExpCondition.lamNeZero (A := morGt • W) (P := P₀)
    (hWiIdentity_2 P₀ (by rw [Set.Finite.mem_toFinset]; exact hP₀))
  have transcendentalAlgebraMap_9 : ∀ P, WithZeroExpCondition (((4 * d : ℕ) : ℤ) • W) U P ∨ WithZeroExpCondition (morGt • W) V P := fun P => by
    by_cases hz : P.1 τ < 1
    · exact .inr (hWiIdentity_2 P (by rw [Set.Finite.mem_toFinset]; exact hz))
    · refine .inl ((valuationIdentityIff_6 hU0Impl).2 ?_)
      have := (hUBound_4 P).2 (not_lt.1 fun c => hz ((valuationSubringIff P inlInProof_57).2 c))
      rw [Finsupp.smul_apply, smul_eq_mul]; push_cast; linarith
  have hsup := linearMapIdentity_10 (D := ((4 * M : ℕ) : ℤ) • W) hUmemImpl (hLinearMapEqBy_3 hV) hU0Impl hV0 transcendentalAlgebraMap_9 (by
    rw [← sub_smul, ← sub_smul, map_zsmul, hW, smul_eq_mul]
    have : ((4 * M : ℕ) : ℤ) - ((4 * d : ℕ) : ℤ) - morGt = 2 := by simp only [morGt]; push_cast; ring
    rw [this]; omega)
  have hOneLeSM : s ^ M ∈ pImpl (((4 * M : ℕ) : ℤ) • W) := hPowEqCircleMap M
  rw [hsup] at hOneLeSM
  obtain ⟨y, ⟨al, halImpl, rfl⟩, z, ⟨be, hbe, rfl⟩, hyz⟩ := Submodule.mem_sup.1 hOneLeSM
  obtain ⟨u, rfl⟩ := hV
  refine ⟨s ^ d * al, ?_, fun e => u e * be, fun e => ?_, ?_⟩
  · have := mulMemAdd_2 (hPowEqCircleMap d) halImpl
    rwa [add_sub_cancel] at this
  · have := mulMemAdd_2 (u e).2 hbe
    refine withZeroExpLeExpLe (le_of_eq ?_) this
    rw [← sub_smul, ← add_smul]
    congr 1
    simp only [J, morGt]; push_cast; ring
  · rw [← hyz, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, hφ, Finset.sum_mul, hUdef, mul_assoc]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

end Arithmetic.CurveReduction
