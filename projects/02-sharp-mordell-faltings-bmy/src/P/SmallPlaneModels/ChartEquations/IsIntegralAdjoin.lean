module
public import P.SmallPlaneModels.ChartEquations.TrivTranscendental
public import P.SmallPlaneModels.ChartEquations.DegreeEqNatDegree
public import P.SmallPlaneModels.ChartEquations.YMembership
public import P.SmallPlaneModels.FunctionFieldReduction.PowIff

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [submoduleInProof_4 k L]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem valuationSubringInProof.valuationIdentityIdentity_2 (P : valuationSubringInProof k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.valuationIdentity (f / g) = P.valuationIdentity f - P.valuationIdentity g := by
  rw [div_eq_mul_inv, P.orderIdentity_2 hf (inv_ne_zero hg), ← zpow_neg_one, valuationSubringInProof.valuationIdentityIdentity]
  ring

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem valuationSubringInProof.orderIdentity_3 (P : valuationSubringInProof k L) (f : L) (m : ℕ) : P.valuationIdentity (f ^ m) = m * P.valuationIdentity f := by
  rw [← zpow_natCast, valuationSubringInProof.valuationIdentityIdentity]

omit [IsAlgClosed k] [submoduleInProof_4 k L] in
theorem degreeBoundInProof {D : Dv k L} (hD : 0 ≤ D) (P : valuationSubringInProof k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem valuationIdentityLeDegree {D : Dv k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ pImpl D) (P : valuationSubringInProof k L) :
    P.valuationIdentity f ≤ D.degree := by
  have h0 := degreeBoundInProof ((addIff_4 hf).1 h) P
  rw [map_add, pderivLeTotalDegree, zero_add, Finsupp.add_apply, valuationIdentityIdentity_3] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem valuationIdentityLeFinrank_2 {x y : L} (hx : Transcendental k x) (hy : y ∈ pImpl (natDegreeBound k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : CoeffCondition_5 m q) (h0 : aevalAeval x y q ≠ 0) (P : valuationSubringInProof k L) :
    P.valuationIdentity (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := valuationIdentityLeDegree (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (aevalAevalMembership hx.ne_zero hy hq) P
  rwa [map_zsmul, degreeEqFinrank hx, smul_eq_mul] at h

theorem aevalAevalEqOne {A : Dv k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : CoeffConditionNatDegreeMvData A s G)
    (h' : CoeffConditionNatDegreeMvData A s' G') {P : valuationSubringInProof k L} (hP : MvPolynomialSubtypeCondition (arithmeticInProof_6 s) (arithmeticInProof_10 s) G P)
    (hP' : MvPolynomialSubtypeCondition (arithmeticInProof_6 s') (arithmeticInProof_10 s') G' P) :
    P.1 (aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (arithmeticInProof_6 s) (arithmeticInProof_10 s) (derivative G)) ^ 2 * derivationRatFunc k (arithmeticInProof_6 s) (arithmeticInProof_6 s')) = 1 := by
  have e0 := (h.iffMaxIdentityFinsupp P).1 hP.1
  have e0Impl := (h'.iffMaxIdentityFinsupp P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, e0Impl]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.mvPolynomialInProof_17
  have hsepImpl := h'.mvPolynomialInProof_17
  have oneMemPow := hP.valuationIdentityEqZero_3 h.finsuppEqAdd.monic h.finsuppEqAdd.aeval_eq_zero h.finsuppEqAdd.intermediateFieldEqTop
  have powBoundInProof := hP'.valuationIdentityEqZero_3 h'.finsuppEqAdd.monic h'.finsuppEqAdd.aeval_eq_zero h'.finsuppEqAdd.intermediateFieldEqTop
  have u1 := right_ne_zero_of_mul_eq_one (mulEqOne_45 hsep P)
  have primrecGtUnpair := right_ne_zero_of_mul_eq_one (mulEqOne_45 hsepImpl P)
  have hc := mulIdentity_36 (transcendentalIsSeparable P) hsep (arithmeticInProof_6 s')
  have hNeInProof : derivationRatFunc k (arithmeticInProof_6 s) (arithmeticInProof_6 s') ≠ 0 := fun h0 => primrecGtUnpair (by rw [hc, h0, mul_zero])
  have ho := P.orderIdentity_2 u1 hNeInProof
  rw [← hc] at ho
  unfold valuationIdentity_12 at oneMemPow powBoundInProof
  have hd : P.1 (derivationRatFunc k (arithmeticInProof_6 s) (arithmeticInProof_6 s')) = 1 := by
    rw [P.subtypeIdentity hNeInProof, show P.valuationIdentity (derivationRatFunc k (arithmeticInProof_6 s) (arithmeticInProof_6 s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [submoduleInProof_4 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem isIntegralInProof_31 {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (hvImpl : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, idealSpan_2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hvImpl
  exact isIntegral_trans v ⟨q, idealSpan_2, hvImpl⟩

theorem isIntegralAdjoin_27 {z u : K} (hz : Transcendental F z)
    (h : ∀ P : valuationSubringInProof k L, 0 ≤ P.valuationIdentity (algebraMap K L z) → 0 ≤ P.valuationIdentity (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set R := Algebra.adjoin F {z}
  have hR : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral R y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := R) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : R))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (isIntegralIffAddSubgroup (algebraMapInProof_13 k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    isIntegralInProof_31
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end Arithmetic.CurveReduction
