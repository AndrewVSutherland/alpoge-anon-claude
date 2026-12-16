import P.PointedCurveHeights.SmoothPlaneCurves.PointedCech
import P.PointedCurveHeights.SmoothPlaneCurves.MvPolynomial
import P.PointedCurveHeights.SmoothPlaneCurves.MonomialNotMemIdeal
import P.PointedCurveHeights.SmoothPlaneCurves.IsHomogeneous
import P.PointedCurveHeights.SmoothPlaneCurves.SupportLePow

noncomputable section

open MvPolynomial Matrix

namespace Arithmetic.MilnorWood.PlaneCurves

open StepProofs.NumberFieldFinrankCondition_15.CardFinsuppAntidiagNatEqChooseCastTheory StepProofs.NumberFieldFinrankCondition_15.ProdXPowEqMonomialPowMemOfPowMemTheory
  StepProofs.NumberFieldFinrankCondition_15.CoeTsubCastChooseTwoTheory StepProofs.NumberFieldFinrankCondition_15.LeProdOfSubmultiplicativeChooseLeTheory


variable {R : Type*} [CommRing R]

private theorem univImageIffDegree {n : ℕ} {μ : Fin 3 →₀ ℕ} :
    μ ∈ univImage_5 n ↔ μ.degree = n := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem sumEqSub_8 {δ : ℕ} (hδ : 2 ≤ δ) (α : univImage_5 (δ - 2)) :
    ∑ i, α.1 i + 1 = δ - 1 := by
  have : ∑ i, α.1 i = δ - 2 := (Finset.mem_finsuppAntidiag.1 α.2).1
  omega

private theorem pEqUnivImage {n : ℕ} {p : MvPolynomial (Fin 3) R}
    (hp : p.IsHomogeneous n) : p = ∑ γ ∈ univImage_5 n, monomial γ (p.coeff γ) := by
  ext ν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact hp.coeff_eq_zero fun h' => h (univImageIffDegree.2 h')

private theorem mvPolynomialIdentity_441 {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (α : Fin 3 →₀ ℕ)
    (F : MvPolynomial (Fin 3) R) (j : Fin 3) :
    map φ (mvPolynomialInProof_280 n α F j) = mvPolynomialInProof_280 n α (map φ F) j := by
  simp only [mvPolynomialInProof_280, map_sum, apply_ite, map_monomial, map_zero, coeff_map]

private theorem pderivMapRingHomEq {S : Type*} [CommRing S] (φ : R →+* S) (δ : ℕ)
    (G : MvPolynomial (Fin 3) R) (r : UnivImageCarrier δ) :
    mvPolynomialInProof_347 δ (map φ G) r = map φ (mvPolynomialInProof_347 δ G r) := by
  rcases r with ⟨i, β⟩ | α
  · simp [mvPolynomialInProof_347, pderiv_map]
  · simp only [mvPolynomialInProof_347]
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [matrixMvPolynomial_12, mvPolynomialIdentity_441, pderiv_map]

private theorem aevalEqG {L : Type} [CommRing L] {δ : ℕ} {G : SubfieldWittVectorCondition L}
    (hG : G.IsHomogeneous δ) :
    map (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
      (mvPolynomialInProof_287 δ) = G := by
  conv_rhs => rw [pEqUnivImage hG]
  simp [mvPolynomialInProof_287, map_sum, map_monomial]

private theorem valueEqDet {L : Type} [CommRing L] {δ : ℕ} {G : SubfieldWittVectorCondition L}
    (hG : G.IsHomogeneous δ) : valueImpl (mvPolynomialInProof_323 δ) G = (matrixInProof_463 δ G).det := by
  set ψ := (aeval fun m => G.coeff m : MvPolynomial (Fin 3 →₀ ℕ) ℤ →ₐ[ℤ] L).toRingHom
  have : valueImpl (mvPolynomialInProof_323 δ) G = ψ (mvPolynomialInProof_323 δ) := rfl
  rw [this, mvPolynomialInProof_323, RingHom.map_det]
  congr 1
  ext c γ
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrixInProof_463, matrixInProof_245,
    Matrix.submatrix_apply, Matrix.of_apply, id]
  conv_rhs => rw [← aevalEqG hG]
  rw [pderivMapRingHomEq, coeff_map]

private theorem univImageEqEval {L : Type} [CommRing L] {n : ℕ} {p : MvPolynomial (Fin 3) L}
    (hp : p.IsHomogeneous n) (x : Fin 3 → L) :
    ∑ γ : univImage_5 n, p.coeff γ.1 * eval x (monomial γ.1 1) = eval x p := by
  conv_rhs => rw [pEqUnivImage hp]
  rw [map_sum]
  simp only [Finset.sum_coe_sort (univImage_5 n) (fun γ => p.coeff γ * eval x (monomial γ 1))]
  exact Finset.sum_congr rfl fun γ _ => by simp [eval_monomial]

private theorem evalEqZero_206 {L : Type} [Field L] {δ : ℕ} (hδ : 2 ≤ δ) {G : SubfieldWittVectorCondition L}
    (hG : G.IsHomogeneous δ) {x : Fin 3 → L} (hx : x ≠ 0) (evalPderiv_4 : evalLeUniv G x = 0)
    (r : UnivImageCarrier δ) : eval x (mvPolynomialInProof_347 δ G r) = 0 := by
  have hzeroImpl : ∀ i, eval x (pderiv i G) = 0 := fun i => by
    simpa [evalLeUniv, coe_aeval_eq_eval] using congrFun evalPderiv_4 i
  rcases r with ⟨i, β⟩ | α
  · simp [mvPolynomialInProof_347, hzeroImpl]
  · exact evalEqZero_94 (fun i => hG.pderiv) (sumEqSub_8 hδ α) hx hzeroImpl

private theorem degreeEqSub {δ : ℕ} {β : Fin 3 →₀ ℕ} (h : β ∈ univImage_6 δ) :
    β.degree = δ - 3 := by
  unfold univImage_6 at h
  split_ifs at h
  · exact univImageIffDegree.1 h
  · simp at h

private theorem cEqZero_30 {L : Type} [Field L] [IsAlgClosed L] (hSubMembership : IsAlgClosedIsHomogeneousCondition)
    (hSo : MatrixDetCondition_8) {δ : ℕ} (hδ : 2 ≤ δ) {G : SubfieldWittVectorCondition L} (hG : G.IsHomogeneous δ)
    (hzeroImpl : ∀ x : Fin 3 → L, evalLeUniv G x = 0 → x = 0) (c : UnivImageCarrier δ → L)
    (hc : ∑ r, c r • mvPolynomialInProof_347 δ G r = 0) : c = 0 := by
  set F : Fin 3 → SubfieldWittVectorCondition L := fun i => pderiv i G with hArgIdentity
  have hF : ∀ i, (F i).IsHomogeneous (δ - 1) := fun i => hG.pderiv
  have hzero' : ∀ x : Fin 3 → L, (∀ i, eval x (F i) = 0) → x = 0 := fun x hx =>
    hzeroImpl x (funext fun i => by simpa [evalLeUniv, coe_aeval_eq_eval] using hx i)
  have hOneBound_31 : ∀ α : univImage_5 (δ - 2), c (.inr α) = 0 := by
    intro α
    by_contra hNeInProof
    set I := Ideal.span (Set.range F)
    have hmem : ∀ r ≠ (.inr α : UnivImageCarrier δ),
        c r • (monomial α.1 1 * mvPolynomialInProof_347 δ G r) ∈ I := by
      intro r hr
      rw [smul_eq_C_mul]
      apply Ideal.mul_mem_left
      rcases r with ⟨i, β⟩ | α'
      · exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
      · apply monomialMemIdeal hF (sumEqSub_8 hδ α')
        · have := sumEqSub_8 hδ α; have := sumEqSub_8 hδ α'; omega
        · intro h
          exact hr (by rw [Subtype.ext h])
    have hsum : ∑ r, c r • (monomial α.1 1 * mvPolynomialInProof_347 δ G r) = 0 := by
      simp only [← mul_smul_comm, ← Finset.mul_sum, hc, mul_zero]
    have hα_mem : c (.inr α) • (monomial α.1 1 * mvPolynomialInProof_347 δ G (.inr α)) ∈ I := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (.inr α))] at hsum
      rw [eq_neg_of_add_eq_zero_left hsum]
      exact I.neg_mem (I.sum_mem fun r hr => hmem r (Finset.ne_of_mem_erase hr))
    apply monomialNotMemIdeal hSo hF (sumEqSub_8 hδ α) hzero'
    have := I.mul_mem_left (C (c (.inr α))⁻¹) hα_mem
    rw [smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hNeInProof, C_1, one_mul] at this
    exact this
  have hOneBound_24 : ∀ i (β : univImage_6 δ), c (.inl (i, β)) = 0 := by
    set q : Fin 3 → SubfieldWittVectorCondition L := fun i => ∑ β : univImage_6 δ, monomial β.1 (c (.inl (i, β)))
    have hq : q = 0 := by
      apply (hSubMembership L).2 (δ - 1) F q hF hzero'
      · intro i
        have hhom : (q i).IsHomogeneous (δ - 3) :=
          IsHomogeneous.sum _ _ _ fun β _ => isHomogeneous_monomial _
            (degreeEqSub β.2)
        exact lt_of_le_of_lt hhom.totalDegree_le (by omega)
      · rw [Fintype.sum_sum_type, Fintype.sum_prod_type] at hc
        simp only [hOneBound_31, zero_smul, Finset.sum_const_zero, add_zero] at hc
        rw [← hc]
        simp only [q, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun β _ => ?_
        simp only [mvPolynomialInProof_347]
        rw [← smul_mul_assoc, smul_monomial, smul_eq_mul, mul_one]
    intro i β
    have := congrArg (fun p => (p i).coeff β.1) hq
    simpa [q, coeff_sum, coeff_monomial] using this
  funext r
  rcases r with ⟨i, β⟩ | α
  · exact hOneBound_24 i β
  · exact hOneBound_31 α

private theorem valueEqZero_882 {L : Type} [Field L] [IsAlgClosed L] (hSubMembership : IsAlgClosedIsHomogeneousCondition)
    (hSo : MatrixDetCondition_8) {δ : ℕ} (hδ : 2 ≤ δ) {G : SubfieldWittVectorCondition L} (hG : G.IsHomogeneous δ) :
    (matrixInProof_463 δ G).det = 0 ↔ ∃ x ≠ (0 : Fin 3 → L), evalLeUniv G x = 0 := by
  have mulLeAdd := isHomogeneousInProof_39 hδ hG
  constructor
  · intro hdetImpl
    by_contra hno
    push Not at hno
    have hzeroImpl : ∀ x, evalLeUniv G x = 0 → x = 0 := fun x hx => by_contra fun h => hno x h hx
    obtain ⟨v, hvImpl, hExpIdentity_5⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdetImpl
    apply hvImpl
    have hc := cEqZero_30 hSubMembership hSo hδ hG hzeroImpl (fun r => v ((equivOfCardEqCardIdentity δ).symm r)) ?_
    · funext γ
      simpa using congrFun hc (equivOfCardEqCardIdentity δ γ)
    · ext ν
      rw [coeff_sum, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      simp only [coeff_smul, smul_eq_mul]
      by_cases hν : ν ∈ univImage_5 (2 * δ - 4)
      · have := congrFun hExpIdentity_5 ⟨ν, hν⟩
        simp only [vecMul, dotProduct, matrixInProof_463, matrixInProof_245, submatrix_apply, of_apply, id,
          Pi.zero_apply] at this
        rw [← Equiv.sum_comp (equivOfCardEqCardIdentity δ)]
        simpa using this
      · exact Finset.sum_eq_zero fun r _ => by
          rw [(mulLeAdd r).coeff_eq_zero fun h => hν (univImageIffDegree.2 h), mul_zero]
  · rintro ⟨x, hx, evalPderiv_4⟩
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun γ => eval x (monomial γ.1 1), ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      intro h0
      have hmem : Finsupp.single k (2 * δ - 4) ∈ univImage_5 (2 * δ - 4) := by
        generalize 2 * δ - 4 = n
        rw [univImageIffDegree, Finsupp.degree_eq_sum]
        simp [Finsupp.single_apply]
      have := congrFun h0 ⟨_, hmem⟩
      simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, one_mul, Pi.zero_apply] at this
      exact pow_ne_zero _ hk this
    · funext γ
      simp only [mulVec, dotProduct, matrixInProof_463, matrixInProof_245, submatrix_apply, of_apply, id,
        Pi.zero_apply]
      rw [univImageEqEval (mulLeAdd _) x]
      exact evalEqZero_206 hδ hG hx evalPderiv_4 _

theorem isHomogeneousInProof_37 : ArithmeticCondition_83 := by
  intro hSubMembership hSo δ hδ
  refine ⟨mvPolynomialInProof_323 δ, isHomogeneousInProof_35 hδ,
    supportLePow_2 hδ, fun L _ _ G hG => ?_⟩
  rw [valueEqDet hG]
  exact valueEqZero_882 hSubMembership hSo hδ hG

end Arithmetic.MilnorWood.PlaneCurves
