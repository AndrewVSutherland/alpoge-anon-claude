import P.FunctionFieldValuations.GaussValuationExtensions.ContractDataAtlasLocContractData

noncomputable section
namespace Arithmetic.FunctionFieldValuations.EqOfHeqPropertyTheory
open AlgebraicFunctionFields.V Module
open scoped Classical

theorem yMemSubmodule_12 {k A I : Type} [Field k] [AddCommGroup A] [Module k A] [FiniteDimensional k A] [Fintype I]
    (δ : A →ₗ[k] (I → k)) (hδ : Function.Surjective δ) {n : ℕ} (r : Fin n → A) (hr : LinearIndependent k r)
    (h0 : ∀ i, δ (r i) = 0) (hn : finrank k A ≤ n + Fintype.card I) {y : A} (hy : δ y = 0) :
    y ∈ Submodule.span k (Set.range r) := by
  have le : Submodule.span k (Set.range r) ≤ LinearMap.ker δ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact h0 i
  have e1 := LinearMap.finrank_range_add_finrank_ker δ
  rw [LinearMap.range_eq_top.2 hδ, finrank_top, finrank_fintype_fun_eq_card] at e1
  have e2 := finrank_span_eq_card hr
  rw [Fintype.card_fin] at e2
  rw [Submodule.eq_of_le_of_finrank_le le (by omega)]
  exact hy

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [submoduleInProof_4 k F]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem addBound_22 {D : Dv k F} {P : valuationSubringInProof k F} {t y : F} (ht : t ≠ 0) (hD : D P = -P.valuationIdentity t) (hy : y ∈ pImpl D) :
    P.1 (y / t) ≤ 1 := by
  rw [map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 ht), P.subtypeIdentity ht, ← hD]
  exact hy P

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem oneStrictBound_30 {P : valuationSubringInProof k F} {t y : F} {n : ℤ} (ht : t ≠ 0) (hD : n < -P.valuationIdentity t) (hy : P.1 y ≤ WithZero.exp n) :
    P.1 (y / t) < 1 := by
  rw [map_div₀, div_lt_one₀ ((Valuation.pos_iff _).2 ht), P.subtypeIdentity ht]
  exact hy.trans_lt (WithZero.exp_lt_exp.2 hD)

def valueImpl (D : Dv k F) (P : valuationSubringInProof k F) (t : F) (ht : t ≠ 0) (hD : D P = -P.valuationIdentity t) : pImpl D →ₗ[k] k where
  toFun y := P.ev (y / t)
  map_add' y z := by
    rw [Submodule.coe_add, add_div, P.addIdentity_16 (addBound_22 ht hD y.2) (addBound_22 ht hD z.2)]
  map_smul' a y := by
    rw [Submodule.coe_smul, Algebra.smul_def, mul_div_assoc, P.searchProcedureMvPolynomial (algebraMapLeOne P a) (addBound_22 ht hD y.2),
      P.optionEquivLeftEqAeval (a := a) (by simp)]
    rfl

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem sumIdentity_347 (A : Finset (valuationSubringInProof k F)) (P : valuationSubringInProof k F) : (∑ R ∈ A, mvPolynomialEqAeval R) P = if P ∈ A then 1 else 0 := by
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

omit [IsAlgClosed k] [submoduleInProof_4 k F] in
theorem degreeEqCard_3 (A : Finset (valuationSubringInProof k F)) : (∑ R ∈ A, mvPolynomialEqAeval R).degree = A.card := by
  simp [map_sum]

theorem separableEqEval [CharZero k] (hJImpl : ExpSymSubmoduleValuationSubringData) (D : Dv k F) (A : Finset (valuationSubringInProof k F)) (t : valuationSubringInProof k F → F)
    (ht : ∀ P, t P ≠ 0) (hD : ∀ P, D P = -P.valuationIdentity (t P)) (hd : 2 * (genusImpl k F : ℤ) - 1 + A.card ≤ D.degree)
    (w : valuationSubringInProof k F → k) : ∃ y ∈ pImpl D, ∀ P ∈ A, P.ev (y / t P) = w P := by
  obtain ⟨y, hy, h⟩ := (hJImpl k F).2 D (D - ∑ R ∈ A, mvPolynomialEqAeval R) (fun P => by
      rw [Finsupp.sub_apply, sumIdentity_347]; split_ifs <;> omega) (by rw [map_sub, degreeEqCard_3]; omega)
    (fun P => algebraMap k F (w P) * t P) (fun P => by
      rw [map_mul, P.subtypeIdentity (ht P), ← hD]
      exact mul_le_of_le_one_left' (algebraMapLeOne P _))
  refine ⟨y, hy, fun P hP => P.optionEquivLeftEqAeval ?_⟩
  have := oneStrictBound_30 (P := P) (ht P) (n := (D - ∑ R ∈ A, mvPolynomialEqAeval R) P) (by
    rw [Finsupp.sub_apply, sumIdentity_347, ite_eq_left hP, hD]; omega) (h P)
  rw [Valuation.map_sub_swap]
  simpa [sub_div, ht P] using this

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K}

theorem injectiveGt_22 (V : OrderEmbOfFinCondition L W) : Function.Injective fun P => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W) := fun _ _ e =>
  eq_of_heq (Sigma.mk.inj e).2

def detLogIff (N : Finset (AnalyticOnNhdSubfieldCondition L W)) (V : OrderEmbOfFinCondition L W) : Finset (valuationSubringInProof (IsLocalRing.ResidueField W) V.AlgebraicClosureMvPolynomialCarrier) :=
  N.preimage (fun P => ⟨V, P⟩) (injectiveGt_22 V).injOn

theorem pairIff {N : Finset (AnalyticOnNhdSubfieldCondition L W)} {V : OrderEmbOfFinCondition L W} {P} : P ∈ detLogIff N V ↔ ⟨V, P⟩ ∈ N := Finset.mem_preimage

theorem cardEqFilter {f : L} {m : ℕ} {Q : Fin m → valuationSubringInProof K L} (ν : ValuationSubringTranscendentalPair W f Q) (V : OrderEmbOfFinCondition L W) :
    ((detLogIff ν.N V).card : ℤ) ≤ ν.rangeBound V :=
  Int.ofNat_le.2 (Finset.card_le_card_of_injOn (fun P => (⟨V, P⟩ : AnalyticOnNhdSubfieldCondition L W))
    (fun P hP => by simpa using pairIff.1 hP) (injectiveGt_22 V).injOn)

theorem polynomialIdentityEqIsLocalRing (V : OrderEmbOfFinCondition L W) {n : ℕ} (e : Fin n → L) (he : ∀ i, e i ∈ V.V) (a : Fin n → W) :
    (∑ i, (a i : K) • e i) ∈ V.V ∧
      V.polynomialIdentity (∑ i, (a i : K) • e i) = ∑ i, IsLocalRing.residue W (a i) • V.polynomialIdentity (e i) := by
  have e1 : (∑ i, (a i : K) • e i) = ((∑ i, V.mvPolynomialIdentity_12 (a i) * ⟨e i, he i⟩ : V.V) : L) := by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun i _ => Algebra.smul_def _ _
  rw [e1, V.polynomialIdentityEqResidue_4, map_sum]
  refine ⟨Subtype.property _, Finset.sum_congr rfl fun i _ => ?_⟩
  rw [map_mul, V.polynomialIdentityEqResidue_3 (he i), Algebra.smul_def]
  rfl

end Arithmetic.FunctionFieldValuations.EqOfHeqPropertyTheory
