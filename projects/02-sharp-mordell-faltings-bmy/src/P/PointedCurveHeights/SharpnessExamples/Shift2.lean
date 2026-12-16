import P.PointedCurveHeights.SharpnessExamples.ArithmeticConditionCondition

noncomputable section

namespace Arithmetic.MilnorWood.SharpnessExamples

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open Arithmetic.MilnorWood.Field Arithmetic.MilnorWood.GenusImpl

namespace inlInrCastRingHom

theorem hahnSeriesIdentity_3 {k : Type} [Field k] (s : PowerSeries k)
    (hs : PowerSeries.constantCoeff s ≠ 0) :
    (HahnSeries.ofPowerSeries ℤ k s).order = 0 ∧
      (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
  have hc : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 = PowerSeries.constantCoeff s := by
    have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) s 0
    simpa using this
  have hc' : (HahnSeries.ofPowerSeries ℤ k s).coeff 0 ≠ 0 := by rw [hc]; exact hs
  refine ⟨le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hc') ?_, hc⟩
  have hNeInProof : HahnSeries.ofPowerSeries ℤ k s ≠ 0 := fun h => hc' (by rw [h]; rfl)
  by_contra hlt
  push Not at hlt
  obtain ⟨i, hi, hci⟩ := (HahnSeries.order_lt_iff_exists hNeInProof).1 hlt
  apply hci
  rw [HahnSeries.ofPowerSeries_apply]
  apply HahnSeries.embDomain_of_notMem_range
  rintro ⟨n, hn⟩
  simp at hn
  omega

def ratFunc_39 (k : Type) [Field k] : k[X] →ₐ[k] k⸨X⸩ :=
  Polynomial.aeval (HahnSeries.single 1 1)

theorem ratFuncEqHahnSeries_2 {k : Type} [Field k] (p : k[X]) :
    ratFunc_39 k p = HahnSeries.ofPowerSeries ℤ k (p : PowerSeries k) := by
  have e : (ratFunc_39 k : k[X] →+* k⸨X⸩) =
      (HahnSeries.ofPowerSeries ℤ k).comp Polynomial.coeToPowerSeries.ringHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ratFunc_39, LaurentSeries.algebraMap_apply]
    · simp [ratFunc_39]
  exact DFunLike.congr_fun e p

def shift {k : Type} [Field k] (a : k) : k[X] →ₐ[k] k⸨X⸩ :=
  (ratFunc_39 k).comp (Polynomial.aeval (X + C a))

theorem shiftEqWittVector {k : Type} [Field k] (a : k) :
    shift a X = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1 := by
  simp [shift, ratFuncEqHahnSeries_2, Polynomial.coe_X, Polynomial.coe_C,
    LaurentSeries.algebraMap_apply, add_comm]

theorem aevalIdentity_172 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (x : K)
    (a : k) (hj : j x = algebraMap k k⸨X⸩ a + HahnSeries.single 1 1) (p : k[X])
    (hp : p.eval a ≠ 0) : (j (aeval x p)).order = 0 ∧ (j (aeval x p)).coeff 0 = p.eval a := by
  have e : j (aeval x p) =
      HahnSeries.ofPowerSeries ℤ k ((aeval (X + C a) p : k[X]) : PowerSeries k) := by
    rw [← Polynomial.aeval_algHom_apply, hj, ← shiftEqWittVector, Polynomial.aeval_algHom_apply,
      Polynomial.aeval_X_left_apply, shift, AlgHom.comp_apply, ratFuncEqHahnSeries_2]
  have h0 : PowerSeries.constantCoeff ((aeval (X + C a) p : k[X]) : PowerSeries k) =
      p.eval a := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero, ← comp_eq_aeval, eval_comp]
    simp
  rw [e, ← h0]
  exact hahnSeriesIdentity_3 _ (by rw [h0]; exact hp)

theorem finrankIdentity_113 {k E K' : Type} [Field k] [Field E] [Field K'] [Algebra k E] [Algebra E K']
    [Algebra k K'] [IsScalarTower k E K'] (x : E) :
    finrank k⟮algebraMap E K' x⟯ K' = finrank k⟮x⟯ E * finrank E K' := by
  let φ := IsScalarTower.toAlgHom k E K'
  have hmapImpl : k⟮x⟯.map φ = k⟮algebraMap E K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  let i : k⟮x⟯ ≃+* k⟮algebraMap E K' x⟯ :=
    ((k⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq hmapImpl)).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl K') (by ext; rfl)).symm

theorem mvPolynomialIdentity_26 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (z : A) (p : ℤ[X]) :
    φ (aeval z p) = aeval (φ z) p :=
  (Polynomial.aeval_algHom_apply φ.toIntAlgHom z p).symm

theorem castRingHomIdentity_12 {k : Type} [Field k] :
    ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)).natDegree = 3 := by
  have : ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) = X ^ 3 - C 2 := by
    simp [map_ofNat C 2]
  rw [this, natDegree_X_pow_sub_C]

theorem castRingHomEqN {k : Type} [Field k] (n : ℕ) (hn : 0 < n) :
    ((existsDifferentiableOnEval n).map (Int.castRingHom k)).natDegree = n := by
  have : ((existsDifferentiableOnEval n).map (Int.castRingHom k)) = (X - C 3) ^ n + 1 := by
    simp [existsDifferentiableOnEval, map_ofNat C 3]
  rw [this]
  have hm : ((X - C (3 : k)) ^ n).natDegree = n := by
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hm, natDegree_one]; exact hn), hm]

theorem aevalEqAlgebraMap_15 {k E : Type} [Field k] [PerfectField k] [Field E] [Algebra k E]
    (errInProof_14 : EvalCondition_7) (ofPowerSeriesInProof_2 : SubMatrixLowRelEqCases) (ofPowerSeriesInProof_3 : PerfectFieldFiniteDimensional) (ofPowerSeriesInProof_6 : UpdateConditionCondition)
    (ofPowerSeriesInProof_4 : OrderCoeffCondition_2) (ofPowerSeriesInProof_5 : PerfectFieldSeparableCondition) (n : ℕ) (hn : 0 < n) (N : ℤ)
    (hN : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
      (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * existsDifferentiableOnEval n).map (Int.castRingHom κ)).Separable)
    (hk : (N : k) ≠ 0) (x y : E)
    (hxy : TranscendentalAevalCondition_2 ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k)) x y)
    (a b c : k) (hb : b ≠ 0) (hc : c ≠ 0) (hab : b ^ 2 = a ^ 3 - 2)
    (hac : c ^ 2 = aeval a (existsDifferentiableOnEval n)) :
    ∃ (K' : Type) (_ : Field K') (_ : Algebra E K') (_ : Algebra k K')
      (_ : IsScalarTower k E K') (w : K') (j : K' →ₐ[k] k⸨X⸩),
      SharpnessExamples.AlgebraMapFinrankCondition 2 (aeval x (existsDifferentiableOnEval n)) w ∧
      (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 ∧
      w ^ 2 = aeval (algebraMap E K' x) (existsDifferentiableOnEval n) ∧
      AlgebraMapHahnSeriesCondition j (algebraMap E K' x) (algebraMap E K' y) a b ∧ AlgebraMapHahnSeriesCondition j (algebraMap E K' x) w a c ∧
      finrank k⟮algebraMap E K' x⟯ K' = 4 ∧ AlgebraMapRangeCondition k K' (n + 1) := by
  obtain ⟨h10Impl, hsep⟩ := hN k hk
  have h2 : (2 : k) ≠ 0 := fun h => h10Impl (by rw [show (10 : k) = 5 * 2 by norm_num, h, mul_zero])
  set G := (X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom k) with hG
  set H := (existsDifferentiableOnEval n).map (Int.castRingHom k) with hH
  have hGH : (G * H).Separable := by rw [hG, hH, ← Polynomial.map_mul]; exact hsep
  have hRenameIdentity : G.natDegree = 3 := castRingHomIdentity_12
  have coeffInProof_60 : 0 < H.natDegree := by rw [hH, castRingHomEqN n hn]; exact hn
  have hAevalIdentity_5 : ∀ (A : Type) [CommRing A] [Algebra k A] (z : A),
      aeval z H = aeval z (existsDifferentiableOnEval n) := by
    intro A _ _ z; rw [hH, ← algebraMap_int_eq, aeval_map_algebraMap]
  have hEvalNeZero : aeval x G = x ^ 3 - 2 := by
    rw [hG, ← algebraMap_int_eq, aeval_map_algebraMap]; simp [map_ofNat]
  have overInProof_24 : UpdateCondition 2 (aeval x (existsDifferentiableOnEval n)) := by
    rw [← hAevalIdentity_5]; exact (ofPowerSeriesInProof_5 k E E G H x y inferInstance h2 hGH hRenameIdentity coeffInProof_60 hxy).1
  obtain ⟨K', _, _, w, hw⟩ := ofPowerSeriesInProof_6 E 2 (aeval x (existsDifferentiableOnEval n)) two_pos overInProof_24
  letI : Algebra k K' := ((algebraMap E K').comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hMatrixIdentity_2 : 0 < G.natDegree := by rw [hRenameIdentity]; norm_num
  obtain ⟨j, hj⟩ := errInProof_14 k E G x y h2 hGH.of_mul_left hMatrixIdentity_2 hxy a b hb (by rw [hab, hG]; simp)
  have hAnalyticOnNhdEqIsOpenBall : H.eval a = c ^ 2 := by rw [← coe_aeval_eq_eval, hAevalIdentity_5, hac]
  obtain ⟨hordImpl, hcoefImpl⟩ := aevalIdentity_172 j x a hj.1 H (by rw [hAnalyticOnNhdEqIsOpenBall]; exact pow_ne_zero 2 hc)
  rw [hAevalIdentity_5] at hordImpl hcoefImpl
  obtain ⟨j', hAeval_3, hAeval_5, hAeval_8⟩ := ofPowerSeriesInProof_4 k E K' 2 (aeval x (existsDifferentiableOnEval n)) w j c
    (by exact_mod_cast h2) hw hc hordImpl (by rw [hcoefImpl, hAnalyticOnNhdEqIsOpenBall])
  have hfin : finrank k⟮algebraMap E K' x⟯ K' = 4 := by
    rw [finrankIdentity_113, (ofPowerSeriesInProof_2 k E G x y h2 hGH.of_mul_left hMatrixIdentity_2 hxy).1, hw.2.2]
  have hfd : FiniteDimensional k⟮algebraMap E K' x⟯ K' :=
    Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
  have hunif : ∃ t, (j' t).order = 1 := by
    refine ⟨algebraMap E K' x - algebraMap k K' a, ?_⟩
    rw [map_sub, hAeval_3, hj.1, AlgHom.commutes, add_sub_cancel_left,
      HahnSeries.order_single one_ne_zero]
  obtain ⟨g, hg⟩ := ofPowerSeriesInProof_3 k K' (algebraMap E K' x) j' hfd hunif
  have hwH : SharpnessExamples.AlgebraMapFinrankCondition 2 (aeval x H) w := by rw [hAevalIdentity_5]; exact hw
  have hgn := (ofPowerSeriesInProof_5 k E K' G H x y inferInstance h2 hGH hRenameIdentity coeffInProof_60 hxy).2 w g hwH hg
  rw [hH, castRingHomEqN n hn] at hgn
  have hy2 : (algebraMap E K' y) ^ 2 = (algebraMap E K' x) ^ 3 - 2 := by
    rw [← map_pow, hxy.2.1, hEvalNeZero, map_sub, map_pow, map_ofNat]
  have hw2Impl : w ^ 2 = aeval (algebraMap E K' x) (existsDifferentiableOnEval n) := by
    rw [hw.1, mvPolynomialIdentity_26]
  have hAlgebraMapIdentity_117 : AlgebraMapHahnSeriesCondition j' (algebraMap E K' x) (algebraMap E K' y) a b :=
    ⟨by rw [hAeval_3]; exact hj.1, by rw [hAeval_3]; exact hj.2.1, by rw [hAeval_3]; exact hj.2.2.1, hb⟩
  have hMonoIdentity_33 : AlgebraMapHahnSeriesCondition j' (algebraMap E K' x) w a c := ⟨by rw [hAeval_3]; exact hj.1, hAeval_5, hAeval_8, hc⟩
  exact ⟨K', inferInstance, inferInstance, inferInstance, inferInstance, w, j', hw, hy2, hw2Impl,
    hAlgebraMapIdentity_117, hMonoIdentity_33, hfin, hgn ▸ hg⟩

end inlInrCastRingHom

theorem inlInrCastRingHom : ArithmeticConditionCondition_19 := by
  intro hB ofPowerSeriesInProof_3 ofPowerSeriesInProof_6 ofPowerSeriesInProof_4 ofPowerSeriesInProof_8 ofPowerSeriesInProof_7 ofPowerSeriesInProof_9 ofPowerSeriesInProof_5 n hn
  obtain ⟨N, inlInr, hN⟩ := ofPowerSeriesInProof_9 n hn
  refine ⟨N, inlInr, ?_⟩
  intro F _ _ a b c hb hc hab hac
  obtain ⟨E, _, _, x, y, hxy⟩ := hB.orderInProof_4 F ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom F))
  have hNF : (N : F) ≠ 0 := by exact_mod_cast inlInr
  obtain ⟨K', _, _, _, _, w, j, hw, hy2, hw2Impl, hAlgebraMapIdentity_117, hMonoIdentity_33, hfin, hgen⟩ :=
    inlInrCastRingHom.aevalEqAlgebraMap_15 hB.evalCondition hB.normal ofPowerSeriesInProof_3 ofPowerSeriesInProof_6 ofPowerSeriesInProof_4 ofPowerSeriesInProof_5 n hn N hN hNF
      x y hxy a b c hb hc hab hac
  refine ⟨K', inferInstance, inferInstance, algebraMap E K' x, algebraMap E K' y, w, j, hy2, hw2Impl,
    hAlgebraMapIdentity_117, hMonoIdentity_33, hfin, hgen, ?_⟩
  intro v hvImpl
  have hcondImpl : ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
      ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).Separable ∧
      0 < ((X ^ 3 - 2 : ℤ[X]).map (Int.castRingHom κ)).natDegree := by
    intro κ _ hκ
    obtain ⟨h10Impl, hsep⟩ := hN κ hκ
    refine ⟨fun h => h10Impl (by rw [show (10 : κ) = 5 * 2 by norm_num, h, mul_zero]), ?_, ?_⟩
    · rw [Polynomial.map_mul] at hsep; exact hsep.of_mul_left
    · rw [inlInrCastRingHom.castRingHomIdentity_12]; norm_num
  obtain ⟨V, κ, L, _, _, _, ρ, hx, hy, hOfPowerSeries_4, hMulEqLeCeil, hred, hhyp⟩ :=
    ofPowerSeriesInProof_8 F E (X ^ 3 - 2) N x y v hcondImpl hvImpl hxy
  obtain ⟨h10Impl, -⟩ := hN κ hMulEqLeCeil
  have h5 : (5 : κ) ≠ 0 := fun h => h10Impl (by rw [show (10 : κ) = 2 * 5 by norm_num, h, mul_zero])
  have h31 : (1 : κ) ^ 2 = aeval (3 : κ) (existsDifferentiableOnEval n) := by
    rw [existsDifferentiableOnEval, map_add, map_pow, map_sub, aeval_X, map_ofNat, map_one, sub_self,
      zero_pow hn.ne', zero_add, one_pow]
  obtain ⟨L', _, _, _, _, w', j0Impl, hw', -, -, -, -, -, hHw_4⟩ :=
    inlInrCastRingHom.aevalEqAlgebraMap_15 hB.evalCondition hB.normal ofPowerSeriesInProof_3 ofPowerSeriesInProof_6 ofPowerSeriesInProof_4 ofPowerSeriesInProof_5 n hn N hN hMulEqLeCeil
      (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩) hhyp 3 5 1 h5 one_ne_zero (by norm_num) h31
  let f : V := aeval (⟨x, hx⟩ : V) (existsDifferentiableOnEval n)
  have hf : (f : E) = aeval x (existsDifferentiableOnEval n) := inlInrCastRingHom.mvPolynomialIdentity_26 V.subtype _ _
  have hAevalIdentity_38 : ρ f = aeval (ρ ⟨x, hx⟩) (existsDifferentiableOnEval n) := inlInrCastRingHom.mvPolynomialIdentity_26 ρ _ _
  exact ofPowerSeriesInProof_7 F E K' κ L L' v.1 V ρ ⟨x, hx⟩ f (n + 1) 2 w w' two_pos hred (hf ▸ hw)
    (hAevalIdentity_38 ▸ hw') hHw_4

end Arithmetic.MilnorWood.SharpnessExamples
