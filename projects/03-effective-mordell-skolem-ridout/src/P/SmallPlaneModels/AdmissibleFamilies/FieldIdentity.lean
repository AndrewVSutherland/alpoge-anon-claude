module
public import P.SmallPlaneModels.ChartEquations.SpecCommRingCatCondition
public import P.SmallPlaneModels.ChartEquations.TrivTranscendental
public import P.SmallPlaneModels.ChartEquations.SIdentity

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement Polynomial IntermediateField AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem Frame.aevalInProof_77 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} {y : K}
    (hy : η.AddSubmonoidTotalDegreeCondition 1 y) {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) : η.AddSubmonoidTotalDegreeCondition D (aeval y Q) := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hQ)]
  refine Frame.sumMembership_48 _ fun i hi => ((hy.pow i).mono ?_).smul _
  rw [mul_one]
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)

private theorem isIntegralInProof_156 {K R : Type} [Field K] [CommRing R] [Algebra R K] {p : K[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {u : K} (hu : p.eval₂ (RingHom.id K) u = 0) :
    IsIntegral R u := by
  obtain ⟨q, hq, -, idealSpan_2⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R K) K)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at hu
  exact isIntegral_trans u ⟨q, idealSpan_2, hu⟩

private theorem Frame.isIntegralScaleRoots {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K}
    {D : ℕ} {u : K} {p : K[X]} (hp : p.Monic) (hu : p.eval u = 0)
    (hc : ∀ j, η.AddSubmonoidTotalDegreeCondition ((p.natDegree - j) * D) (p.coeff j)) : η.AddSubmonoidTotalDegreeCondition D u := by
  refine ⟨isIntegralInProof_156 hp (fun i => (hc i).1) hu, ?_⟩
  have oneLeExpExp : (p.scaleRoots (η.T⁻¹ ^ D)).eval₂ (RingHom.id K) (η.T⁻¹ ^ D * u) = 0 :=
    scaleRoots_eval₂_eq_zero (RingHom.id K) hu
  rw [div_eq_inv_mul, ← inv_pow]
  refine isIntegralInProof_156 ((monic_scaleRoots_iff _).2 hp) (fun i => ?_) oneLeExpExp
  rw [coeff_scaleRoots, ← pow_mul, inv_pow, ← div_eq_mul_inv, Nat.mul_comm D]
  exact (hc i).2

private theorem aevalAevalEqAeval_3 {F K : Type} [CommRing F] [CommRing K] [Algebra F K] (x y : K) (P : F[X][Y]) :
    aevalAeval x y P = (P.map (aeval x).toRingHom).eval y := by
  rw [eval_map]
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, eval₂_add]
  | monomial n a => simp [← C_mul_X_pow_eq_monomial]

private theorem valuationLeOne_90 {F : Type} [Field F] [NumberField F] {l : HeightOneSpectrum (𝓞 F)}
    {c : F} (h : (FinitePlace.mk l).1 c ≤ 1) : l.valuation F c ≤ 1 := by
  have h' : (FinitePlace.mk l) c ≤ 1 := h
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding] at h'
  exact (WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal l)).1
    (by rw [NumberField.HeightOneSpectrum.adicAbv_def] at h'; exact_mod_cast h')

private theorem natDegreeLeCard_10 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (r : arithmeticAbelianHeights_3 ι → R)
    (v : ArithmeticCarrier_5 ι) : (arithmeticInProof_43 r v).natDegree ≤ Fintype.card ι := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [Finset.card_univ.symm, Finset.card_eq_sum_ones]
  refine Finset.sum_le_sum fun m _ => ?_
  unfold RootParFinrankBoundJacData.arithmeticInProof_53
  split_ifs
  · exact natDegree_X_sub_C_le _
  · compute_degree

private theorem Frame.algebraMapInProof_125 {F K : Type} [Field F] [Field K] [Algebra F K] {η : Frame F K} (D : ℕ)
    (c : F) : η.AddSubmonoidTotalDegreeCondition D (algebraMap F K c) := by
  simpa using Frame.aevalInProof_31 (η := η) (Q := Polynomial.C c) ((natDegree_C c).le.trans (Nat.zero_le D))

namespace PairHeightOneSpectrumRangeLaData

variable {s : BasisBranchData} {d : ℕ} {la : s.σ.Γ → TendstoFinsetSumCondition s.σ.g d} {X : BaseRedAlgebraMapOnFunData s.σ.g d}
  {e : Fin (corollariesLogCotangent s.σ.g d) → X.K} (C : PairHeightOneSpectrumRangeLaData la X e)

theorem fieldIdentityEqMul (η : s.ArithmeticCarrierCarrier) : (C.fieldIdentity η).transcendentalEqFinrank = s.σ.irredInProof * s.elimInProof_23 η :=
  C.finrankEqElim η

theorem fieldIdentityLeMul (η : s.ArithmeticCarrierCarrier) : (C.fieldIdentity η).transcendentalEqFinrank ≤ s.σ.irredInProof * s.β.d := by
  rw [C.fieldIdentityEqMul]
  refine Nat.mul_le_mul_left _ ?_
  rcases η with c | v
  · exact s.β.d_pos
  · exact le_rfl

private theorem monicIdentity_5 : C.π.Monic ∧ C.π.natDegree = s.β.d := by
  have hn : C.π.natDegree = s.β.d :=
    natDegree_eq_of_le_of_coeff_ne_zero C.monic.2 (by rw [C.monic.1]; exact one_ne_zero)
  exact ⟨by rw [Monic, leadingCoeff, hn, C.monic.1], hn⟩

private theorem fieldIdentity_17 (η : s.ArithmeticCarrierCarrier) : (C.fieldIdentity η).AddSubmonoidTotalDegreeCondition 1 (C.toAffinePoint_4 (s.opensInProof_2 η)) := by
  rcases η with c | w
  · have h := Frame.aevalInProof_31 (η := C.fieldIdentity (.inl c)) (Q := Polynomial.X) natDegree_X_le
    rw [aeval_X] at h
    exact h
  set T := (C.fieldIdentity (.inr w)).T
  set x := C.toAffinePoint_4 s.σ.chartSize
  set a := C.a w.1.2.1
  set c := C.a w.1.2.2 - C.a w.1.2.1
  have hc : algebraMap X.F X.K c ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne (Ne.symm w.2.1)))
  have hT : T = (aeval x C.π - algebraMap X.F X.K a) / algebraMap X.F X.K c := rfl
  obtain ⟨hm, hn⟩ := C.monicIdentity_5
  have hlt : (Polynomial.C (algebraMap X.F X.K c * T + algebraMap X.F X.K a)).natDegree < (C.π.map (algebraMap X.F X.K)).natDegree := by
    rw [natDegree_C, hm.natDegree_map, hn]
    exact s.β.d_pos
  have hdegImpl := natDegree_sub_eq_left_of_natDegree_lt hlt
  refine Frame.isIntegralScaleRoots (u := x) ((hm.map _).sub_of_left (degree_lt_degree hlt)) ?_ fun j => ?_
  · rw [eval_sub, eval_map, eval_C, ← aeval_def, hT, mul_div_cancel₀ _ hc]
    ring
  · rw [hdegImpl, hm.natDegree_map, hn, mul_one, coeff_sub, coeff_map, coeff_C]
    split_ifs with hj
    · subst hj
      have h1 : (C.fieldIdentity (.inr w)).AddSubmonoidTotalDegreeCondition 1 (aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X)) :=
        Frame.aevalInProof_31 (by compute_degree!)
      have he : aeval T (Polynomial.C (C.π.coeff 0 - a) - Polynomial.C c * Polynomial.X) =
          algebraMap X.F X.K (C.π.coeff 0) - (algebraMap X.F X.K c * T + algebraMap X.F X.K a) := by
        simp only [map_sub, map_mul, aeval_C, aeval_X]
        ring
      rw [← he]
      exact h1.mono (by have := s.β.d_pos; omega)
    · rw [sub_zero]
      exact Frame.algebraMapInProof_125 _ _

theorem fieldIdentity_12 (η : s.ArithmeticCarrierCarrier) : (C.fieldIdentity η).AddSubmonoidTotalDegreeCondition 1 (C.toAffinePoint_5 (s.opensInProof_2 η)) := by
  have hx := C.fieldIdentity_17 η
  have hplImpl := (C.rangeInProof (s.opensInProof_2 η)).fieldIdentity_2
  have hd := (C.rangeInProof (s.opensInProof_2 η)).coeffCondition_5 s.σ.two_le
  have hn := (C.rangeInProof (s.opensInProof_2 η)).natDegreeEqDegree s.σ.two_le
  refine Frame.isIntegralScaleRoots
    (p := (C.G (s.opensInProof_2 η)).map (aeval (C.toAffinePoint_4 (s.opensInProof_2 η))).toRingHom) (hplImpl.monic.map _) ?_ fun j => ?_
  · rw [← aevalAevalEqAeval_3]
    exact hplImpl.aeval_eq_zero
  · rw [hplImpl.monic.natDegree_map, coeff_map, hn, mul_one]
    exact Frame.aevalInProof_77 hx (hd.coeffLeSub j)

theorem fieldIdentity_20 (η : s.ArithmeticCarrierCarrier) : (C.fieldIdentity η).AddSubmonoidTotalDegreeCondition s.irredInProof_3 (C.inlInr_31 η) := by
  rcases η with c | w
  · have hd := ((C.rangeInProof c).coeffCondition_5 s.σ.two_le).derivPowerSeries
    have hp : (C.fieldIdentity (.inl c)).AddSubmonoidTotalDegreeCondition (8 * s.σ.g - 8 - 1) (C.existsIsRelPrimePderiv c) :=
      Frame.aevalAevalInProof_4 (C.fieldIdentity_12 (.inl c)) hd
    refine (hp.pow s.σ.irredInProof).mono ?_
    unfold BasisBranchData.irredInProof_3 DepTauCardDepData.irredInProof
    rw [sq]
    exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _)
  · refine Frame.aevalInProof_31 ((natDegreeLeCard_10 _ w).trans ?_)
    rw [Fintype.card_fin]
    exact Nat.le_add_left _ _

theorem fieldIdentityMembership {l : HeightOneSpectrum (𝓞 X.F)} {η : s.ArithmeticCarrierCarrier}
    (hη : η ∈ inrInProof_6 (C.finitePlace_5 l)) : C.inlInr_31 η ∈ (C.fieldIdentity η).abc_and_logarithmicRadicalBound l := by
  obtain ⟨w, hw, rfl⟩ := hη
  have hC (c : X.F) (hc : l.valuation X.F c ≤ 1) : Polynomial.C c ∈ lifts (l.valuation X.F).integer.subtype :=
    (mem_lifts _).2 ⟨Polynomial.C ⟨c, hc⟩, by simp⟩
  have hL : arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 C.a) w ∈ lifts (l.valuation X.F).integer.subtype := by
    refine Subsemiring.prod_mem _ fun m _ => ?_
    unfold RootParFinrankBoundJacData.arithmeticInProof_53
    split_ifs with hm
    · rw [sub_eq_add_neg, ← C_neg]
      refine add_mem (X_mem_lifts _) (hC _ ?_)
      rw [Valuation.map_neg]
      exact valuationLeOne_90 (hw.2.2.2.1 m hm).2
    · rw [sub_eq_add_neg, ← neg_mul, ← C_neg]
      refine add_mem (one_mem _) (mul_mem (hC _ ?_) (X_mem_lifts _))
      rw [Valuation.map_neg]
      exact valuationLeOne_90 (hw.2.2.2.2 m hm).2
  refine Frame.aevalMemAbcAndLogarithmicRadical (η := C.fieldIdentity (.inr w)) fun i => ?_
  obtain ⟨q, hq⟩ := (mem_lifts _).1 hL
  rw [← hq, coeff_map]
  exact (q.coeff i).2

theorem fieldIdentityLePow {v : InfinitePlace X.F} {η : s.ArithmeticCarrierCarrier} (hη : η ∈ inrInProof_6 (C.cardInProof_35 v))
    (B : ℕ) : (C.fieldIdentity η).univSup v B (C.inlInr_31 η) ≤ (s.β.r + 2) ^ s.β.r := by
  obtain ⟨w, hw, rfl⟩ := hη
  obtain ⟨φ, hφ, he⟩ := (C.fieldIdentity (.inr w)).univSupEqNorm (v := v) (B := B) (C.inlInr_31 (.inr w))
  obtain ⟨j, -, hφ1, hSubmoduleIdentity_7⟩ := Set.mem_iUnion₂.mp hφ
  have hc (c : X.F) : φ (algebraMap X.F X.K c) = v.embedding c := RingHom.congr_fun hφ1 c
  have hb (q : arithmeticAbelianHeights_3 (Fin s.β.r)) (hq : q ∈ C.cardInProof_35 v) : v (RootParFinrankBoundJacData.arithmeticInProof_24 C.a q) ≤ s.β.r + 1 := by
    have h := hq.2
    rw [Fintype.card_fin] at h
    exact h
  rw [he]
  change ‖φ (aeval (C.fieldIdentity (.inr w)).T (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 C.a) w))‖ ≤ _
  rw [arithmeticInProof_43, RootParFinrankBoundJacData.mvPolynomialWittVector_6, map_prod, map_prod, norm_prod]
  calc _ ≤ ∏ _m : Fin s.β.r, ((s.β.r : ℝ) + 2) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun m _ => ?_
    _ = _ := by simp
  have hn := normLeOneInProof_7 j
  unfold RootParFinrankBoundJacData.arithmeticInProof_53
  split_ifs with hm
  · rw [map_sub, aeval_X, aeval_C, map_sub, hSubmoduleIdentity_7, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [InfinitePlace.norm_embedding_eq]
    linarith [hb _ (hw.2.2.2.1 m hm)]
  · rw [map_sub, map_one, map_mul, aeval_X, aeval_C, map_sub, map_one, map_mul, hSubmoduleIdentity_7, hc]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, InfinitePlace.norm_embedding_eq]
    have := mul_le_mul (hb _ (hw.2.2.2.2 m hm)) hn (norm_nonneg _) (by positivity)
    linarith

private theorem valuationIdentityEqAeval_7 (w : ArithmeticCarrier_5 (Fin s.β.r)) (P : valuationSubringInProof X.existsCharZeroIsAlgClosed_2 X.L)
    (hP : P.1 (algebraMap X.K X.L (C.fieldIdentity (.inr w)).T) ≤ 1) :
    P.valuationIdentity (algebraMap X.K X.L (C.fieldIdentity (.inr w)).T -
        algebraMap X.existsCharZeroIsAlgClosed_2 X.L (P.ev (algebraMap X.K X.L (C.fieldIdentity (.inr w)).T))) = 1 ∨
      aeval (P.ev (algebraMap X.K X.L (C.fieldIdentity (.inr w)).T)) (arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 C.a) w) = 0 := by
  set x := C.toAffinePoint_4 s.σ.chartSize
  set leRflLtPowSelf := algebraMap X.K X.L (C.fieldIdentity (.inr w)).T
  set t := algebraMap X.K X.L (aeval x C.π)
  set ι := algebraMap X.existsCharZeroIsAlgClosed_2 X.L
  set κ := algebraMap X.F X.existsCharZeroIsAlgClosed_2
  set i₀ := w.1.2.1
  set j₀ := w.1.2.2
  have hscImpl (z : X.F) : algebraMap X.K X.L (algebraMap X.F X.K z) = ι (κ z) := by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have hNeInProof (i j : Fin s.β.r) (h : i ≠ j) : κ (C.a i - C.a j) ≠ 0 :=
    (_root_.map_ne_zero _).2 (sub_ne_zero.2 (C.injective.ne h))
  have hc : ι (κ (C.a j₀ - C.a i₀)) ≠ 0 := (_root_.map_ne_zero _).2 (hNeInProof _ _ (Ne.symm w.2.1))
  have hT : leRflLtPowSelf = (t - ι (κ (C.a i₀))) / ι (κ (C.a j₀ - C.a i₀)) := by
    change algebraMap X.K X.L ((aeval x C.π - algebraMap X.F X.K (C.a i₀)) /
      algebraMap X.F X.K (C.a j₀ - C.a i₀)) = _
    rw [map_div₀, map_sub, hscImpl, hscImpl]
  have hconst (z : X.existsCharZeroIsAlgClosed_2) : P.1 (ι z) ≤ 1 := (P.vAddIffValuation _).1 (by rw [P.algebraMapEqZero])
  have ht : t = ι (κ (C.a j₀ - C.a i₀)) * leRflLtPowSelf + ι (κ (C.a i₀)) := by
    rw [hT, mul_div_cancel₀ _ hc]
    ring
  have htP : P.1 t ≤ 1 := by
    rw [ht]
    exact P.1.map_add_le ((map_mul P.1 _ _).trans_le (mul_le_one' (hconst _) hP)) (hconst _)
  have hx : P.1 (algebraMap X.K X.L x) ≤ 1 := by
    obtain ⟨hm, hn⟩ := C.monicIdentity_5
    have hlt : (Polynomial.C (Polynomial.X : X.existsCharZeroIsAlgClosed_2[X])).natDegree < ((C.π.map κ).map Polynomial.C).natDegree := by
      rw [natDegree_C, (hm.map κ).natDegree_map, hm.natDegree_map, hn]
      exact s.β.d_pos
    refine oneBound_18 P (x := t) (((hm.map κ).map _).sub_of_left (degree_lt_degree hlt)) ?_ htP
    have hr : ((aeval t).toRingHom.comp Polynomial.C).comp κ = algebraMap X.F X.L := by
      ext z
      simp [κ, ← IsScalarTower.algebraMap_apply]
    rw [aevalAevalEqAeval_3, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_map, hr, Polynomial.map_C,
      eval_sub, eval_map, eval_C, ← aeval_def, aeval_algebraMap_apply]
    simp [t]
  have hkeyImpl : leRflLtPowSelf - ι ((P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀)) = ι (κ (C.a j₀ - C.a i₀))⁻¹ * (t - ι (P.ev t)) := by
    simp only [hT, map_div₀, map_sub, map_inv₀]
    field_simp
    ring
  have logHeightLeFinrank : P.ev leRflLtPowSelf = (P.ev t - κ (C.a i₀)) / κ (C.a j₀ - C.a i₀) := by
    refine P.optionEquivLeftEqAeval ?_
    rw [hkeyImpl, map_mul]
    exact (mul_le_of_le_one_left' (hconst _)).trans_lt (P.specMapIdentity htP)
  by_cases hb : ∃ i, P.ev t = κ (C.a i)
  · right
    obtain ⟨i, hi⟩ := hb
    rw [logHeightLeFinrank, hi, arithmeticInProof_43, RootParFinrankBoundJacData.mvPolynomialWittVector_6, map_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold RootParFinrankBoundJacData.arithmeticInProof_53 RootParFinrankBoundJacData.arithmeticInProof_24
    split_ifs with hm
    · simp only [map_sub, aeval_X, aeval_C, map_div₀]
      rw [sub_self]
    · have hii := hNeInProof i i₀ (fun h => hm (by rw [h]; exact w.2.2.1))
      have hjj := hNeInProof _ _ (Ne.symm w.2.1)
      simp only [map_sub, map_one, map_mul, aeval_X, aeval_C, map_div₀, κ, i₀, j₀] at hii hjj ⊢
      field_simp
      ring
  · left
    push Not at hb
    have h1 := C.branch t rfl P hx hb
    change P.valuationIdentity (t - ι (P.ev t)) = 1 at h1
    have ht0Impl : t - ι (P.ev t) ≠ 0 := fun h0 => by
      rw [h0] at h1
      simp [valuationSubringInProof.valuationIdentity] at h1
    rw [logHeightLeFinrank, hkeyImpl, P.orderIdentity_2 (inv_ne_zero hc |> fun h => by rwa [map_inv₀]) ht0Impl, P.algebraMapEqZero, zero_add, h1]

private theorem fieldIdentityTriv (η : s.ArithmeticCarrierCarrier) {k : ℕ} {f : X.K} (hf : f ∈ X.bijectiveKer k) :
    (C.fieldIdentity η).AddSubmonoidTotalDegreeCondition (k * s.irredInProof_3) ((C.fieldIdentity η).triv k f) := by
  rcases η with c | w
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [zero_mul]
      refine Frame.transcendentalAlgebraMap_3 X.existsCharZeroIsAlgClosed_2 X.L fun P => ?_
      simp only [Nat.cast_zero, zero_mul, Frame.trivEqPow, pow_zero, mul_one]
      rcases eq_or_ne f 0 with rfl | rEqZero
      · simp [valuationSubringInProof.valuationIdentity]
      have h := (addIff_4 ((_root_.map_ne_zero _).2 rEqZero)).1 (algebraMapIff_8.1 hf)
      simpa [valuationIdentityIdentity_3] using h P
    obtain ⟨N, hN⟩ := (C.rangeInProof c).existsCharZeroCharZeroOfInjective s.σ.two_le hk hf
    have hd : derivationRatFunc X.F X.x (C.toAffinePoint_4 c) * derivationRatFunc X.F (C.toAffinePoint_4 c) X.x = 1 := by
      rw [mul_comm]
      exact (C.functionFieldDistinct (.inl c)).2
    have htrivImpl : (C.fieldIdentity (.inl c)).triv k f = aevalAeval (C.toAffinePoint_4 c) (C.toAffinePoint_5 c) N := by
      change f * (C.existsIsRelPrimePderiv c ^ s.σ.irredInProof * derivationRatFunc X.F (C.toAffinePoint_4 c) X.x) ^ k = _
      have he := hN.eq
      rw [mul_pow, ← pow_mul, mul_comm s.σ.irredInProof k, ← mul_assoc]
      change f * C.existsIsRelPrimePderiv c ^ (k * (8 * s.σ.g - 8)) * _ = _
      rw [← he, mul_assoc, ← mul_pow]
      exact (congrArg (_ * · ^ k) hd).trans (by rw [one_pow, mul_one])
    rw [htrivImpl]
    refine (Frame.aevalAevalInProof_4 (C.fieldIdentity_12 (.inl c)) hN.coeffCondition_5).mono ?_
    unfold BasisBranchData.irredInProof_3 DepTauCardDepData.irredInProof
    exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
  · refine Frame.trivInProof_3 X.existsCharZeroIsAlgClosed_2 X.L X.transcendental (Λ := arithmeticInProof_43 (RootParFinrankBoundJacData.arithmeticInProof_24 C.a) w)
      rfl ?_ (C.valuationIdentityEqAeval_7 w) hf
    refine (natDegreeLeCard_10 _ w).trans ?_
    rw [Fintype.card_fin]
    unfold BasisBranchData.irredInProof_3
    omega

theorem matrixCardBijectiveKer (hT : LogConditionLeafData) (k : ℕ) :
    (C.matrixCard hT).SubmoduleDegreeLeFrameTrivData (X.bijectiveKer k) k (s.σ.irredInProof * s.β.d) (k * s.irredInProof_3) :=
  ⟨C.fieldIdentityLeMul, fun η _ hf => C.fieldIdentityTriv η hf⟩

theorem fieldIdentity_4 {f : BranchCarrier s.σ.g → X.K} (hf : ∀ i, f i ∈ X.bijectiveKer i.1.1) (η : s.ArithmeticCarrierCarrier)
    (c : BranchCarrierCarrier s.σ.g) :
    (C.fieldIdentity η).AddSubmonoidTotalDegreeCondition ((8 * s.σ.irredInProof + 2) * s.irredInProof_3) (C.jumpInProof f η c) := by
  have hp : 1 ≤ s.irredInProof_3 := by
    unfold BasisBranchData.irredInProof_3
    have := C.two_le
    omega
  have hw : 1 ≤ 8 * s.σ.irredInProof + 2 := by omega
  rcases c with i | b
  · refine (C.fieldIdentityTriv η (hf i)).mono (Nat.mul_le_mul_right _ ?_)
    exact (Finset.mem_Icc.1 i.1.2).2
  · cases b
    · exact (C.fieldIdentity_12 η).mono (Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) (by omega)))
    · exact (C.fieldIdentity_20 η).mono (Nat.le_mul_of_pos_left _ (by omega))

end PairHeightOneSpectrumRangeLaData

end Arithmetic.CurveReduction
