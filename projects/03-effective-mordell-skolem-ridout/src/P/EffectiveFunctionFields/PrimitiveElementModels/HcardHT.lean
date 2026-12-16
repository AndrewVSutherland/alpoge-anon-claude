module

public import P.EffectiveFunctionFields.PrimitiveElementModels.PolynomialMvPolynomialCondition
public import P.EffectiveFunctionFields.PrimitiveElementModels.HpqPrim
public import P.EffectiveFunctionFields.PrimitiveElementModels.AlgOfSizeOfDigitsFin

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2

open MvPolynomial Arithmetic.V.EffectiveForm Fintype Arithmetic.EffectiveAlgebra Arithmetic.AbelianHeights.ThetaNullHeight.LiftCondition_3

private theorem ringHomKer_23 {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ evalEqZero_4 v)
    (hgen : ∀ F ∈ evalEqZero_4 v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := MinimalPrimTheory.nNeMvPolynomial P
    have hQrel : Q ∈ evalEqZero_4 v := by
      rw [evalEqZero_4, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q hQrel
    have hmapImpl : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) hmapImpl
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem aevalNeZero_4 {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem polynomialInProof_9 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded g a) :
    NatDegreeBoundedDegreeCondition g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact MinimalPrimTheory.boundedDegreeMvPolynomial_3 g

private theorem polynomialInProof_81 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : Bounded g a) (hg : 1 ≤ g) :
    NatDegreeBoundedDegreeCondition g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact MinimalPrimTheory.boundedDegreeMvPolynomial_3 g

private theorem polynomialInProof_31 {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : Bounded g c) (hP : NatDegreeBoundedDegreeCondition g' P) :
    NatDegreeBoundedDegreeCondition (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact boundedDegree_25 hc (hP.2 k)

private theorem polynomialMvPolynomial_70 {σ : Type} (j : σ) :
    NatDegreeBoundedDegreeCondition 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := MinimalPrimTheory.boundedDegreeMvPolynomial (σ := σ) j
  have h1 : Bounded 1 (1 : MvPolynomial σ ℤ) := by
    simpa using MinimalPrimTheory.boundedDegreeMvPolynomial_4 (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : Bounded 1 (-(X j : MvPolynomial σ ℤ)) := (boundedDegree_2 σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using MinimalPrimTheory.boundedDegreeMvPolynomial_3 1

theorem hcardHT (hquotInProof_2 : ValuationConditionArithmetic_3) (hClosureMembership : CharZeroGenCondition_2)
    (hquotInProof : PolynomialMvPolynomialCondition_23) : ValuationConditionArithmetic.ValuationConditionArithmetic_2 := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨phiInProof_4, -⟩, -⟩, -, ⟨arithmeticAllDegreesForm, -, -, -, -, hHquot_2⟩, -, -, -⟩ := hT
  obtain ⟨heightLeFinrank, modelInProof_49, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.powLeSize h le_rfl
  let E' : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk L (Fin (n + 2)) (formsEncodeBound C) C.indep
  let finsuppStrictBound : Option (Fin (n + 2)) → L := fun o => o.elim C.y (formsEncodeBound C)
  have hMvPolynomialEqZero_3 : C.F.eval₂ (aeval (formsEncodeBound C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have nonnegativeGt : AlgOfSize (2 * s + 1) (formsEncodeBound C) C.y :=
    MinimalPrimTheory.toRingHomAlgOfSize _ C.F C.monic modelInProof_49 hMvPolynomialEqZero_3
  have hw0 : E'.FamImpl (G s) finsuppStrictBound := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact algOfSize hs1 nonnegativeGt
      · exact algOfSize (by omega) (algOfSize_3 (formsEncodeBound C) j)
  obtain ⟨z, iooCarrier_4, hz, hspanImpl⟩ := hHquot_2 E' (G s) (Option (Fin (n + 2))) finsuppStrictBound hw0
  let totalDegreeGt : β × α × α → L := fun q => (C.lead : L) * isHomogeneousEqEval_2 ρ θ u (encodeBound T w) q
  choose matrixSubmodule matrixSubmoduleIntegral_3 matrixSubmoduleIntegral_2 matrixSubmoduleIntegral using C.integral
  have hGenEqBy_6 : ∀ x ∈ IntermediateField.adjoin (gen (formsEncodeBound C)) {C.y}, x ∈ gen finsuppStrictBound := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (formsEncodeBound C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (formsEncodeBound C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have hGenEqBy_9 : ∀ q, totalDegreeGt q ∈ gen finsuppStrictBound := by
    intro q
    apply hGenEqBy_6
    have hl := C.residueNeEval.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have hSubsetAdjoinIdentity_6 : ∀ j, formsEncodeBound C j ∈ subalgebraInProof_16 finsuppStrictBound := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ subalgebraInProof_16 finsuppStrictBound := Algebra.subset_adjoin ⟨none, rfl⟩
  have hPolynomialMvPolynomial_2 : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (formsEncodeBound C)).toRingHom x = 0 → IsIntegral (subalgebraInProof_16 finsuppStrictBound) x := by
    intro W x maximalIdealValuation_2 hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* subalgebraInProof_16 finsuppStrictBound :=
      (aeval fun j => (⟨formsEncodeBound C j, hSubsetAdjoinIdentity_6 j⟩ : subalgebraInProof_16 finsuppStrictBound)).toRingHom
    have hφ : (algebraMap (subalgebraInProof_16 finsuppStrictBound) L).comp φ = (aeval (formsEncodeBound C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, maximalIdealValuation_2.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim totalDegreeGt z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.mulLeMax hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.mulLeMax h1 (hG.up ha (by norm_num))
    exact hG.add_memInProof (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (subalgebraInProof_16 fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ AlgOfSize (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨hGenEqBy_9 q, hPolynomialMvPolynomial_2 _ _ (matrixSubmoduleIntegral_3 q) (matrixSubmoduleIntegral q), algOfSize ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (MinimalPrimTheory.toRingHomAlgOfSize _ _ (matrixSubmoduleIntegral_3 q) (matrixSubmoduleIntegral_2 q) (matrixSubmoduleIntegral q))⟩
    · exact ⟨(hz i).1, (hz i).2, algOfSize h23 (iooCarrier_4.2.2 i)⟩
  obtain ⟨N, P, W, inlInr, hNle, hDiscrDistinct, hPW⟩ := hquotInProof_2 G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.bLePow 3 s)) hκ
    C.monic (boundedDegree_35 (hG.bLePow 3 s) modelInProof_49) C.minimal hx
  have hPowEqIterateAddApply : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [hPowEqIterateAddApply] at hNle hPW
  have hP1 : ∀ l, (P l).eval₂ (aeval (formsEncodeBound C)).toRingHom C.y = (N : L) *
      aeval (formsEncodeBound C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (hPW l).2.2.2.1
  have hW1Impl : ∀ l, (W l).eval₂ (aeval (formsEncodeBound C)).toRingHom ((N : L) * x l) = 0 := fun l => (hPW l).2.2.2.2
  obtain ⟨hDenLeH, hdb⟩ := hquotInProof (Fin (n + 2)) s C.wt C.F C.monic modelInProof_49 C.homogeneous
  set metricStrictBound := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with resultantPolynomial
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * metricStrictBound
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast inlInr.ne') hDiscrDistinct
  have hIsHomogeneousEqBy_3 : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul hDenLeH
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have hd0Impl : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at hMvPolynomialEqZero_3
    simp at hMvPolynomialEqZero_3
  have hDspan : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl hd0Impl)
    have hmem : Polynomial.C metricStrictBound ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [resultantPolynomial, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * metricStrictBound) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have hPowBound_85 : aeval (formsEncodeBound C) D = (N : L) * aeval (formsEncodeBound C) metricStrictBound := by simp [D]
  have hDne : aeval (formsEncodeBound C) D ≠ 0 := aevalNeZero_4 C.indep hD0
  let minSqrtMin : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let hEquiv_2 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim matrixSubmodule (fun i => W (Sum.inr i))))
  let finiteIndexInProof_72 : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (formsEncodeBound C) (fun o => o.elim C.y (Sum.elim totalDegreeGt (fun i => (N : L) * z i)))
  have hgvImpl : ∀ k, derivationInProof_2 C (minSqrtMin k) = aeval (formsEncodeBound C) D * finiteIndexInProof_72 k := by
    rintro (j | _ | q | i)
    · simp [derivationInProof_2, minSqrtMin, finiteIndexInProof_72]
    · simp [derivationInProof_2, minSqrtMin, finiteIndexInProof_72]
    · change (P (Sum.inl q)).eval₂ (aeval (formsEncodeBound C)).toRingHom C.y = aeval (formsEncodeBound C) D * totalDegreeGt q
      rw [hP1, hPowBound_85]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (formsEncodeBound C)).toRingHom C.y =
        aeval (formsEncodeBound C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, hPowBound_85]
      have hc : (aeval (formsEncodeBound C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (formsEncodeBound C) metricStrictBound * z i) = (N : L) * aeval (formsEncodeBound C) metricStrictBound * ((N : L) * z i)
      ring
  have hquot : ∀ k, derivationInProof_2 C (minSqrtMin k) / aeval (formsEncodeBound C) D = finiteIndexInProof_72 k := fun k => by
    rw [hgvImpl, mul_div_cancel_left₀ _ hDne]
  have hupImpl : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have hMulIdentityEqSqrt : Bounded (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    boundedDegreeMvPolynomial_22 _ (by rw [Int.natAbs_natCast]; exact hNle.trans Nat.lt_two_pow_self.le)
  have h8Impl : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.powBoundInProof_7 s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.mulLeMax (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.mulLeMax h1 h2) (by norm_num)
  have hDb : Bounded (G^[44] s) D :=
    boundedDegree_15 (hG.add_memInProof le_rfl h8Impl) (boundedDegree_25 hMulIdentityEqSqrt (boundedDegree_15 le_rfl hdb))
  have hPowEqLeTrans_90 : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.powBoundInProof_7 s) (by norm_num))
  have hgb : ∀ k, NatDegreeBoundedDegreeCondition (G^[45] s) (minSqrtMin k) ∧ NatDegreeBoundedDegreeCondition (G^[45] s) (hEquiv_2 k) := by
    have hLogIdentity_13 : G^[44] s ≤ G^[45] s := it (by norm_num)
    have idealInProof_69 : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨polynomialInProof_9 (boundedDegree_15 (hG.add_memInProof le_rfl hPowEqLeTrans_90) (boundedDegree_25 hDb (MinimalPrimTheory.boundedDegreeMvPolynomial j))),
        boundedDegree_35 (hPowEqLeTrans_90.trans hLogIdentity_13) (polynomialMvPolynomial_70 j)⟩
    · exact ⟨boundedDegree_35 hLogIdentity_13 (polynomialInProof_81 hDb hPowEqLeTrans_90),
        boundedDegree_35 ((hG.bLePow 45 s)) modelInProof_49⟩
    · exact ⟨boundedDegree_35 idealInProof_69 (hPW _).1, boundedDegree_35 (hG.bLePow 45 s) (matrixSubmoduleIntegral_2 q)⟩
    · exact ⟨boundedDegree_35 ((hG.add_memInProof (i := 43) (b := s) le_rfl le_rfl).trans hLogIdentity_13) (polynomialInProof_31 hMulIdentityEqSqrt (hPW _).1),
        boundedDegree_35 idealInProof_69 (hPW _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => finiteIndexInProof_72 (e.symm k)
  have hCardEqBy_31 : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.bLePow 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.add_memInProof hκ (le_trans (by omega) (hG.bLePow 3 s))
    exact hG.add_memInProof h1 h2
  have mvPolynomialCastRingHom_6 : ∀ i, AlgOfSize (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have hAlgOfSizeIdentity_45 : AlgOfSize (G^[43] s) E'.y (z i) := algOfSize (h23.trans (it (by norm_num))) (iooCarrier_4.2.2 i)
    have hc := (phiInProof_4 E' (G^[43] s) _ _ hAlgOfSizeIdentity_45 hAlgOfSizeIdentity_45).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact hNle.trans Nat.lt_two_pow_self.le)
    have hHquot := algOfSize (hG.valuationStrictBound_2 _).le hAlgOfSizeIdentity_45
    have hm := (phiInProof_4 E' (G (G^[43] s)) _ _ hc hHquot).2.1
    rw [Int.cast_natCast] at hm
    refine algOfSize ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have finInfLeD : E'.FamImpl (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.bLePow 45 s)
    · rw [Fintype.card_fin]; exact hCardEqBy_31.trans (it (by norm_num))
    · intro k
      show AlgOfSize _ (formsEncodeBound C) (finiteIndexInProof_72 (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact algOfSize (by omega) (algOfSize_3 (formsEncodeBound C) j)
      · exact algOfSize h2s nonnegativeGt
      · exact algOfSize h2s (MinimalPrimTheory.toRingHomAlgOfSize _ _ (matrixSubmoduleIntegral_3 q) (matrixSubmoduleIntegral_2 q) (matrixSubmoduleIntegral q))
      · exact mvPolynomialCastRingHom_6 i
  obtain ⟨f, hf, hgen⟩ := arithmeticAllDegreesForm E' (G^[45] s) _ v' finInfLeD
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have hPowEqPowBound_45 : G (G^[45] s) ≤ G^[2000] s := (hG.powBoundInProof_4 le_rfl).trans (it (by norm_num))
  have hfunImpl : (fun k => derivationInProof_2 C (minSqrtMin (e.symm k)) / aeval (formsEncodeBound C) D) = v' := funext fun k => hquot _
  have hSubalgebraEqBy_27 : ∀ l, finsuppStrictBound l ∈ subalgebraInProof_16 v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', finiteIndexInProof_72, finsuppStrictBound]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', finiteIndexInProof_72, finsuppStrictBound]⟩
  have hIntervalIntegrableEqBy_2 : ∀ k, v' k ∈ gen finsuppStrictBound ∧ IsIntegral (subalgebraInProof_16 finsuppStrictBound) (v' k) := by
    intro k
    show finiteIndexInProof_72 (e.symm k) ∈ gen finsuppStrictBound ∧ IsIntegral (subalgebraInProof_16 finsuppStrictBound) (finiteIndexInProof_72 (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨formsEncodeBound C j, hSubsetAdjoinIdentity_6 j⟩ : subalgebraInProof_16 finsuppStrictBound))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : subalgebraInProof_16 finsuppStrictBound))⟩
    · exact ⟨hGenEqBy_9 q, hPolynomialMvPolynomial_2 _ _ (matrixSubmoduleIntegral_3 q) (matrixSubmoduleIntegral q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := subalgebraInProof_16 finsuppStrictBound) (A := L) (x := (N : subalgebraInProof_16 finsuppStrictBound))).mul (hz i).2
      simpa [finiteIndexInProof_72] using h
  have hclosed : ∀ y ∈ gen finsuppStrictBound, IsIntegral (subalgebraInProof_16 finsuppStrictBound) y → y ∈ subalgebraInProof_16 v' := by
    intro y hy hi
    have hle : subalgebraInProof_16 finsuppStrictBound ≤ subalgebraInProof_16 v' := Algebra.adjoin_le (Set.range_subset_iff.mpr hSubalgebraEqBy_27)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast inlInr.ne'
    have hzvImpl : ∀ i, z i ∈ subalgebraInProof_16 v' := by
      intro i
      have h1 : (N : L) * z i ∈ subalgebraInProof_16 v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', finiteIndexInProof_72]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := hspanImpl y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact hzvImpl i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => minSqrtMin (e.symm k), fun k => hEquiv_2 (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨boundedDegree_15 (hG.up le_rfl (by norm_num : 44 ≤ 2000)) hDb, hupImpl (hCardEqBy_31.trans (it (by norm_num))),
      fun k => ⟨boundedDegree_35 (hupImpl le_rfl) (hgb _).1, boundedDegree_35 (hupImpl le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, hIsHomogeneousEqBy_3, hDspan, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact boundedDegree_15 hPowEqPowBound_45 (hf _).2
    · simp only [rel, dif_neg h]
      exact MinimalPrimTheory.boundedDegreeMvPolynomial_3 _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (hEquiv_2 (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact matrixSubmoduleIntegral_3 q
    · exact (hPW _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact hgvImpl (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact hgvImpl (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (hEquiv_2 (e.symm k)).eval₂ (aeval (formsEncodeBound C)).toRingHom (derivationInProof_2 C (minSqrtMin (e.symm k)) / aeval (formsEncodeBound C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (formsEncodeBound C)).toRingHom (formsEncodeBound C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact hMvPolynomialEqZero_3
    · exact matrixSubmoduleIntegral q
    · exact hW1Impl (Sum.inr i)
  · rw [hfunImpl, ringHomKer_23 v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [hfunImpl]
    exact hClosureMembership L (Option (Fin (n + 2))) _ finsuppStrictBound v' hSubalgebraEqBy_27 hIntervalIntegrableEqBy_2 hclosed

end Arithmetic.AbelianHeights.ThetaNullHeight.ValuationConditionArithmetic.ValuationConditionArithmetic_2
