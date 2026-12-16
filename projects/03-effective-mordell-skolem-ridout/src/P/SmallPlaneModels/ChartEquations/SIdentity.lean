module
public import P.SmallPlaneModels.ChartEquations.DegreeLtDegreeCoeffConditionLaData
public import P.SmallPlaneModels.ChartEquations.ResultantDerivativeNeMonic

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

section Local

variable {k L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field L] [Algebra k L] [submoduleInProof_4 k L]

private theorem valuationIdentityLeNatDegree {U V : L} {G : k[X][Y]} (hplImpl : TranscendentalTranscendentalMonic U V G) {P : valuationSubringInProof k L}
    (hU : P.1 U ≤ 1) : valuationIdentity_12 k U P ≤ G.natDegree - 1 := by
  have hs := valuationSubringInProof.specMapIdentity P hU
  have rEqZero : U - algebraMap k L (P.ev U) ≠ 0 := fun h0 =>
    hplImpl.transcendental (by rw [sub_eq_zero.1 h0]; exact isAlgebraic_algebraMap _)
  have hpos : 0 < P.valuationIdentity (U - algebraMap k L (P.ev U)) := (P.valuationIdentityPos rEqZero).2 hs
  have hle := valuationIdentityLeFinrank hplImpl.transcendental P (P.ev U)
  rw [← hplImpl.natDegree_eq] at hle
  have hordImpl := (valuationIdentityDistinct_2 P rEqZero (Int.cast_ne_zero.2 hpos.ne')).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at hordImpl
  rw [valuationIdentity_12, hordImpl]
  omega

private theorem aevalAevalMemNatDegree {U V : L} {G : k[X][Y]} (hplImpl : TranscendentalTranscendentalMonic U V G) (hsep : CoeffSubfieldCondition k U)
    (hd : CoeffCondition_5 G.natDegree G) (hG : aevalAeval U V (derivative G) ≠ 0) {m : ℕ} (hm : 0 < m) {h : L}
    (hh : h ∈ submoduleInProof_62 k U m) :
    h * aevalAeval U V (derivative G) ^ (m * G.natDegree - 1) ∈
      pImpl ((((m * G.natDegree - 1) * (G.natDegree - 1) : ℕ) : ℤ) • (natDegreeBound k U)⁻) := by
  set n := G.natDegree
  set TopSubringTopEquivLeftInvEqRightData := aevalAeval U V (derivative G)
  have hn1 : 1 ≤ n := hplImpl.natDegreePos
  have hmn : 1 ≤ m * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hm.ne' (by omega))
  rcases eq_or_ne h 0 with rfl | listHeightLog
  · rw [zero_mul]
    exact zero_mem _
  have hU0Impl : U ≠ 0 := by
    rintro rfl
    exact hplImpl.transcendental isAlgebraic_zero
  have hV := yMembership_7 hU0Impl hplImpl.monic hd hplImpl.aeval_eq_zero
  have logMax_19 := Finsupp.le_def.1 ((addIff_4 hG).1 (aevalAevalMembership hU0Impl hV hd.derivPowerSeries))
  have hLogEqMulNonneg_2 := Finsupp.le_def.1 ((addIff_4 listHeightLog).1 hh)
  rw [addIff_4 (mul_ne_zero listHeightLog (pow_ne_zero _ hG)), Finsupp.le_def]
  intro P
  have a1 := hLogEqMulNonneg_2 P
  have a2 := logMax_19 P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul, valuationIdentityIdentity_3, supportValuationSubringEq hsep] at a1 a2 ⊢
  rw [P.orderIdentity_2 listHeightLog (pow_ne_zero _ hG), ← zpow_natCast, P.valuationIdentityIdentity]
  have hneg : (natDegreeBound k U)⁻ P = max (-P.valuationIdentity U) 0 := by
    rw [← valuationIdentityIdentity_3 (k := k)]
    rfl
  rw [hneg] at a2 ⊢
  have hM : ((m * n - 1 : ℕ) : ℤ) = m * n - 1 := by push_cast [Nat.cast_sub hmn]; ring
  have hn' : ((n - 1 : ℕ) : ℤ) = n - 1 := by omega
  push_cast [Nat.cast_mul, hM, hn'] at a2 ⊢
  have hM0Impl : (0 : ℤ) ≤ m * n - 1 := by rw [← hM]; positivity
  have hm0 : (0 : ℤ) ≤ m := by positivity
  by_cases hU : P.1 U ≤ 1
  · have hUo : 0 ≤ P.valuationIdentity U := (P.vAddIffValuation U).2 hU
    rw [max_eq_right (by omega)] at a2 ⊢
    have hV' := oneBound_18 P hplImpl.monic hplImpl.aeval_eq_zero hU
    have hDetEqBy := aevalAevalLeOne P hU hV' (derivative G)
    have hMapRingHomIdentity : 0 ≤ P.valuationIdentity TopSubringTopEquivLeftInvEqRightData := (P.vAddIffValuation _).2 hDetEqBy
    by_cases hgood : P.1 TopSubringTopEquivLeftInvEqRightData = 1
    · have h0 := MvPolynomialSubtypeCondition.valuationIdentityEqZero_3 ⟨hU, hgood⟩ hplImpl.monic hplImpl.aeval_eq_zero hplImpl.intermediateFieldEqTop
      rw [h0] at a1
      nlinarith [mul_nonneg hM0Impl hMapRingHomIdentity]
    · have hValuationIdentityEqLtOfLeOfNe : 1 ≤ P.valuationIdentity TopSubringTopEquivLeftInvEqRightData := (P.valuationIdentityPos hG).2 (lt_of_le_of_ne hDetEqBy hgood)
      have hdx := valuationIdentityLeNatDegree hplImpl hU
      have hSubEqValuation : valuationIdentity_12 k U P ≤ (n : ℤ) - 1 := by omega
      nlinarith [mul_le_mul_of_nonneg_left hSubEqValuation hm0, mul_le_mul_of_nonneg_left hValuationIdentityEqLtOfLeOfNe hM0Impl]
  · have hValuationEqMapMul : P.valuationIdentity U < 0 := lt_of_not_ge (mt (P.vAddIffValuation U).1 hU)
    rw [max_eq_left (by omega)] at a2 ⊢
    have hdx := (valuationIdentityDistinct_2 P hU0Impl (Int.cast_ne_zero.2 hValuationEqMapMul.ne)).2
    change valuationIdentity_12 k U P = _ at hdx
    rw [hdx] at a1
    nlinarith [mul_nonneg hM0Impl a2, mul_nonneg hm0 (show (0 : ℤ) ≤ 1 - P.valuationIdentity U by omega)]

end Local

namespace BaseRedAlgebraMapOnFunData

variable {g d : ℕ} {X : BaseRedAlgebraMapOnFunData g d} {c : ℕ} {α : Type} [Fintype α] {e : α → X.K}
  {la la' : Fin 3 → α → Fin (c + 1)} {G G' : X.F[X][Y]}

omit [Fintype α] in
private theorem algebraMapIdentity_385 (f : Fin 3 → X.K) :
    arithmeticInProof_6 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (arithmeticInProof_6 f) := by
  simp [arithmeticInProof_6]

omit [Fintype α] in
private theorem algebraMapIdentity_443 (f : Fin 3 → X.K) :
    arithmeticInProof_10 (fun i => algebraMap X.K X.L (f i)) = algebraMap X.K X.L (arithmeticInProof_10 f) := by
  simp [arithmeticInProof_10]

private theorem aevalAevalEqAlgebraMap_10 (u v : X.K) (q : X.F[X][Y]) :
    aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v) (q.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) =
      algebraMap X.K X.L (aevalAeval u v q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.map_add, map_add, hp, hq]
  | monomial j a =>
    induction a using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [(monomial j).map_add, Polynomial.map_add, map_add, map_add, hp, hq]
      exact (map_add _ _ _).symm
    | monomial i b =>
      simp [← IsScalarTower.algebraMap_apply]

private theorem AlgebraMapMapRingHomCondition.algebraMapMapRingHom (h : X.AlgebraMapMapRingHomCondition e la G) :
    TranscendentalTranscendentalMonic (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la))) (algebraMap X.K X.L (arithmeticInProof_10 (arithmeticInProof_11 e la)))
      (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) ∧
    CoeffSubfieldCondition X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la))) ∧
    CoeffCondition_5 (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))).natDegree
      (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) := by
  have h' : CoeffConditionNatDegreeMvData _ _ _ := h
  have h1 := h'.finsuppEqAdd
  have h2 := h'.mvPolynomialInProof_17
  rw [algebraMapIdentity_385, algebraMapIdentity_443] at h1
  rw [algebraMapIdentity_385] at h2
  exact ⟨h1, h2, h'.coeffConditionNatDegree⟩

theorem AlgebraMapMapRingHomCondition.existsCharZeroCharZeroOfInjective (hg : 2 ≤ g) (h : X.AlgebraMapMapRingHomCondition e la G) {k : ℕ} (hk : 0 < k) {s : X.K}
    (hs : s ∈ X.bijectiveKer k) :
    ∃ N, X.DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G k s N := by
  have : CharZero X.existsCharZeroIsAlgClosed_2 := charZero_of_injective_algebraMap (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective
  obtain ⟨hplImpl, hsep, hd⟩ := h.algebraMapMapRingHom
  obtain ⟨-, hG0Impl, hD0⟩ := h.lamNeZero
  set u := arithmeticInProof_6 (arithmeticInProof_11 e la)
  set v := arithmeticInProof_10 (arithmeticInProof_11 e la)
  set n := 8 * g - 8
  have hinj : Function.Injective (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)) :=
    Polynomial.map_injective _ (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective
  have hn : (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))).natDegree = n := by
    rw [natDegree_map_eq_of_injective hinj, h.natDegreeEqDegree hg]
  have polynomialEval_19 : aevalAeval (algebraMap X.K X.L u) (algebraMap X.K X.L v)
      (derivative (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2)))) =
      algebraMap X.K X.L (aevalAeval u v (derivative G)) := by
    rw [derivative_map, aevalAevalEqAlgebraMap_10]
  have hAlgebraMapIdentity_189 := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental
  have hdu := algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental u
  have hh := (powIff_16 hAlgebraMapIdentity_189 hsep k _).1 (algebraMapIff_8.1 hs)
  have hw := aevalAevalMemNatDegree hplImpl hsep hd (by rw [polynomialEval_19]; exact (_root_.map_ne_zero _).2 hG0Impl) hk hh
  obtain ⟨q, hq, hNatDegreeStrictBound, hqe⟩ := hplImpl.degreeEqAevalAeval hd hsep hw
  rw [hn] at hNatDegreeStrictBound hqe
  have hknImpl : 1 ≤ k * n := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
  obtain ⟨N, hN, hNe⟩ := hplImpl.existsBaseChangeToAffine (F := X.F) hq
    (w := s * aevalAeval u v (derivative G) ^ (k * n) / derivationRatFunc X.F X.x u ^ k) (by
      obtain ⟨j, hj⟩ : ∃ j, k * n = j + 1 := ⟨k * n - 1, by omega⟩
      rw [← hqe, polynomialEval_19, hj, Nat.add_sub_cancel, map_div₀, map_mul, map_pow, map_pow, hdu, pow_succ]
      ring)
  refine ⟨N, ⟨?_, ?_, ?_⟩⟩
  · rw [← hN, degree_map_eq_of_injective hinj, hn] at hq
    exact hq
  · refine (CoeffCondition_5.keyMvPolynomial (algebraMap X.F X.existsCharZeroIsAlgClosed_2).injective (hN ▸ hNatDegreeStrictBound)).mono ?_
    have hn1 : 1 ≤ n := by omega
    zify [hn1, hknImpl, le_add_left hn1]
    nlinarith
  · rw [hNe, div_mul_cancel₀ _ (pow_ne_zero _ hD0)]

private theorem AlgebraMapMapRingHomCondition.valuationIdentityNonneg_9 (h : X.AlgebraMapMapRingHomCondition e la G) {k : ℕ} {s : X.K} {N : X.F[X][Y]}
    (hN : X.DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G k s N) (hs : s ≠ 0)
    {P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L}
    (hP : MvPolynomialSubtypeCondition (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la))) (algebraMap X.K X.L (arithmeticInProof_10 (arithmeticInProof_11 e la)))
      (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))) P) :
    0 ≤ P.valuationIdentity (algebraMap X.K X.L s) + k * valuationIdentity_12 X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L X.x) P := by
  obtain ⟨hplImpl, hsep, -⟩ := h.algebraMapMapRingHom
  have hAlgebraMapIdentity_189 := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental
  have e1 := congrArg (algebraMap X.K X.L) hN.eq
  simp only [map_mul, map_pow] at e1
  rw [algebraMapIdentity_25 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental, ← aevalAevalEqAlgebraMap_10, ← aevalAevalEqAlgebraMap_10,
    ← derivative_map] at e1
  set TopSubringTopEquivLeftInvEqRightData := aevalAeval (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la)))
    (algebraMap X.K X.L (arithmeticInProof_10 (arithmeticInProof_11 e la))) (derivative (G.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))))
  have hP2 : P.1 TopSubringTopEquivLeftInvEqRightData = 1 := hP.2
  have polynomialEval_19 : P.valuationIdentity TopSubringTopEquivLeftInvEqRightData = 0 := by simp [valuationSubringInProof.valuationIdentity, hP2]
  have hAnalyticAt_3 : TopSubringTopEquivLeftInvEqRightData ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hP2
    exact zero_ne_one hP2
  have hr : algebraMap X.K X.L s * TopSubringTopEquivLeftInvEqRightData ^ (k * (8 * g - 8)) ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).2 hs) (pow_ne_zero _ hAnalyticAt_3)
  rw [← e1] at hr
  have o := congrArg P.valuationIdentity e1
  rw [P.orderIdentity_2 (left_ne_zero_of_mul hr) (right_ne_zero_of_mul hr), P.orderIdentity_2 ((_root_.map_ne_zero _).2 hs)
    (pow_ne_zero _ hAnalyticAt_3), ← zpow_natCast, P.valuationIdentityIdentity, ← zpow_natCast, P.valuationIdentityIdentity, polynomialEval_19] at o
  have hNo := (P.vAddIffValuation _).2 (aevalAevalLeOne P hP.1
    (oneBound_18 P hplImpl.monic hplImpl.aeval_eq_zero hP.1)
    (N.map (mapRingHom (algebraMap X.F X.existsCharZeroIsAlgClosed_2))))
  have hU := MvPolynomialSubtypeCondition.valuationIdentityEqZero_3 hP hplImpl.monic hplImpl.aeval_eq_zero hplImpl.intermediateFieldEqTop
  have haddImpl := congrArg (· P) (addIdentity_43 hAlgebraMapIdentity_189 hsep)
  simp only [Finsupp.coe_add, Pi.add_apply, valuationIdentityIdentity_3, supportValuationSubringEq hAlgebraMapIdentity_189, supportValuationSubringEq hsep, hU] at haddImpl
  have hD : P.valuationIdentity (derivationRatFunc X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L X.x) (algebraMap X.K X.L (arithmeticInProof_6 (arithmeticInProof_11 e la)))) =
      -valuationIdentity_12 X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L X.x) P := by omega
  rw [hD] at o
  linarith

theorem sMemBijectiveKer (h : X.AlgebraMapMapRingHomCondition e la G) (h' : X.AlgebraMapMapRingHomCondition e la' G')
    (hcov : X.ElimCondition_2 e la la' G G') {k : ℕ} {s : X.K} {N N' : X.F[X][Y]}
    (hN : X.DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 e la)) (arithmeticInProof_10 (arithmeticInProof_11 e la)) G k s N)
    (hN' : X.DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 e la')) (arithmeticInProof_10 (arithmeticInProof_11 e la')) G' k s N') : s ∈ X.bijectiveKer k := by
  rcases eq_or_ne s 0 with rfl | hs
  · exact zero_mem _
  have hAlgebraMapIdentity_189 := algebraMapInProof_13 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental
  rw [algebraMapIff_8, submoduleInProof_62, addIff_4 ((_root_.map_ne_zero _).2 hs), Finsupp.le_def]
  intro P
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply, smul_eq_mul,
    valuationIdentityIdentity_3, supportValuationSubringEq hAlgebraMapIdentity_189]
  rcases hcov P with hP | hP
  · exact h.valuationIdentityNonneg_9 hN hs hP
  · exact h'.valuationIdentityNonneg_9 hN' hs hP

omit [Fintype α] in
theorem sIdentity_47 (hg : 2 ≤ g) (he : Submodule.span X.F (Set.range e) = X.bijectiveKer 4) {s₀ s : X.K}
    (hs₀ : s₀ ≠ 0) (h : ∀ a, s * (e a / s₀) ∈ X.bijectiveKer 4) : ∃ t : X.F, s = t • s₀ := by
  have hspanImpl := submoduleEqAlgebraMap_2 (k := X.existsCharZeroIsAlgClosed_2) (L := X.L) X.transcendental he
  have hdegImpl : 2 * (genusImpl X.existsCharZeroIsAlgClosed_2 X.L : ℤ) ≤ X.singleEqMul_2.degree := by
    rw [degreeEqMul hg, X.genusIdentity]
    omega
  set f := s / s₀
  have hsfImpl : s = f * s₀ := (div_mul_cancel₀ s hs₀).symm
  have valuationWithZero_4 (P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L) : 0 ≤ P.valuationIdentity (algebraMap X.K X.L f) := by
    rcases eq_or_ne f 0 with hf | hf
    · simp [hf, valuationSubringInProof.valuationIdentity]
    obtain ⟨ε, hε, hε0, hSubMemIdentity⟩ := fNeValuationIdentity hdegImpl {P}
    have hMemSingletonSelfIdentity_2 := hSubMemIdentity P (Finset.mem_singleton_self P)
    obtain ⟨a, ha⟩ : ∃ a, algebraMap X.K X.L (e a) ∉ pImpl (X.singleEqMul_2 - mvPolynomialEqAeval P) := by
      by_contra! hallImpl
      have hle : pImpl X.singleEqMul_2 ≤ pImpl (X.singleEqMul_2 - mvPolynomialEqAeval P) := by
        change submoduleInProof_62 _ _ 4 ≤ _
        rw [← hspanImpl]
        exact Submodule.span_le.2 (Set.range_subset_iff.2 hallImpl)
      have := Finsupp.le_def.1 ((addIff_4 hε0).1 (hle hε)) P
      simp [valuationIdentityIdentity_3, hMemSingletonSelfIdentity_2] at this
    have hmem : algebraMap X.K X.L (e a) ∈ pImpl X.singleEqMul_2 := by
      change _ ∈ submoduleInProof_62 _ _ 4
      rw [← hspanImpl]
      exact Submodule.subset_span ⟨a, rfl⟩
    have hAlgebraMapNeZeroMem : algebraMap X.K X.L (e a) ≠ 0 := fun h0 => ha (h0 ▸ zero_mem _)
    have hSingleIdentityDivisibility : P.valuationIdentity (algebraMap X.K X.L (e a)) ≤ -X.singleEqMul_2 P := by
      by_contra! hlt
      apply ha
      rw [addIff_4 hAlgebraMapNeZeroMem, Finsupp.le_def]
      intro Q
      have := Finsupp.le_def.1 ((addIff_4 hAlgebraMapNeZeroMem).1 hmem) Q
      by_cases hQ : Q = P
      · subst hQ
        simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          valuationIdentityIdentity_3, Finsupp.single_eq_same] at this ⊢
        omega
      · simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.coe_sub, Pi.sub_apply,
          valuationIdentityIdentity_3] at this ⊢
        have hptImpl : (mvPolynomialEqAeval P) Q = 0 := Finsupp.single_eq_of_ne hQ
        omega
    have hprodImpl : algebraMap X.K X.L (f * e a) ∈ pImpl X.singleEqMul_2 := by
      have := h a
      rw [show s * (e a / s₀) = f * e a by ring] at this
      exact this
    have hFLNePolynomial : algebraMap X.K X.L f ≠ 0 := (_root_.map_ne_zero _).2 hf
    rw [map_mul] at hprodImpl
    have := Finsupp.le_def.1 ((addIff_4 (mul_ne_zero hFLNePolynomial hAlgebraMapNeZeroMem)).1 hprodImpl) P
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply, valuationIdentityIdentity_3,
      P.orderIdentity_2 hFLNePolynomial hAlgebraMapNeZeroMem] at this
    omega
  have hRangeNotMem : natDegreeBound X.existsCharZeroIsAlgClosed_2 (algebraMap X.K X.L f) = 0 :=
    (dEqE (Finsupp.le_def.2 fun P => by simpa [valuationIdentityIdentity_3] using valuationWithZero_4 P)
      (by rw [pderivLeTotalDegree]; simp)).symm
  obtain ⟨c, hc⟩ := rangeIff_8.1 hRangeNotMem
  have hmem : f ∈ Submodule.span X.F (Set.range fun _ : Unit => (1 : X.K)) := by
    refine wMemSubmodule_2 (k := X.existsCharZeroIsAlgClosed_2) (L := X.L) ?_
    have hc1 : algebraMap X.existsCharZeroIsAlgClosed_2 X.L c = c • algebraMap X.K X.L 1 := by
      rw [map_one, Algebra.algebraMap_eq_smul_one]
    rw [← hc, hc1]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun _ : Unit => algebraMap X.K X.L 1) ()))
  rw [Set.range_const, Submodule.mem_span_singleton] at hmem
  obtain ⟨t, ht⟩ := hmem
  exact ⟨t, by rw [hsfImpl, ← ht, smul_one_mul]⟩

end BaseRedAlgebraMapOnFunData

end Arithmetic.CurveReduction
