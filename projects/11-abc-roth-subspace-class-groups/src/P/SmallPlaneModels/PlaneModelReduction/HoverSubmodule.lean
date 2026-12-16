import P.SmallPlaneModels.PlaneModelReduction.OverModel
import P.SmallPlaneModels.PlaneModelReduction.PolynomialMemAdjoin
import P.SmallPlaneModels.PlaneModelReduction.CanonicalHeightsIdentity
import P.SmallPlaneModels.PlaneModelReduction.RangeNatDegree

noncomputable section
namespace ExplicitBounds.PlaneModelReduction
open Arithmetic Arithmetic.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic.D

private theorem valuationIdentityNonneg {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] [AlgebraicFunctionFields.V.submoduleInProof_4 AlgebraicNumbers Ω] {t : Ω}
    (ht : Transcendental AlgebraicNumbers t) (v : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω) (hvImpl : 0 ≤ v.valuationIdentity t) :
    ∃ T : Ω, v.1 T = exp (-1) ∧ ∀ P : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω, 0 ≤ P.valuationIdentity t → 0 ≤ P.valuationIdentity T := by
  classical
  set E : AlgebraicFunctionFields.V.Dv AlgebraicNumbers Ω := (2 * AlgebraicFunctionFields.V.genusImpl AlgebraicNumbers Ω + 1) • (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers t)⁻ with polynomialAeval_29
  have hE0 : ∀ P : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω, 0 ≤ P.valuationIdentity t → E P = 0 := fun P hP => by
    have h1 : (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers t)⁻ P = (AlgebraicFunctionFields.V.natDegreeBound AlgebraicNumbers t P)⁻ := rfl
    rw [polynomialAeval_29, Finsupp.smul_apply, h1, AlgebraicFunctionFields.V.valuationIdentityIdentity_3, negPart_eq_zero.2 hP, smul_zero]
  have hE : 2 * (AlgebraicFunctionFields.V.genusImpl AlgebraicNumbers Ω : ℤ) + 1 ≤ E.degree := by
    have h1 := AlgebraicFunctionFields.V.degreeEqFinrank (k := AlgebraicNumbers) ht
    have : FiniteDimensional AlgebraicNumbers⟮t⟯ Ω := AlgebraicFunctionFields.V.finiteDimensionalInProof ht
    have h2 : 0 < finrank AlgebraicNumbers⟮t⟯ Ω := finrank_pos
    rw [polynomialAeval_29, map_nsmul, h1, nsmul_eq_mul]
    push_cast
    nlinarith
  have h2 := ExplicitBounds.FunctionFieldDifferentials.canonicalHeightsIdentity_4 hE v v
  have h3 := (AlgebraicFunctionFields.V.canonicalHeightsBound E v).2
  have hnle : ¬ AlgebraicFunctionFields.V.pImpl (E - AlgebraicFunctionFields.V.mvPolynomialEqAeval v) ≤ AlgebraicFunctionFields.V.pImpl (E - AlgebraicFunctionFields.V.mvPolynomialEqAeval v - AlgebraicFunctionFields.V.mvPolynomialEqAeval v) := fun h => by
    have := Submodule.finrank_mono h
    simp only [AlgebraicFunctionFields.V.canonicalHeights_2] at h2 h3
    omega
  obtain ⟨T, hT, hT'⟩ := SetLike.not_le_iff_exists.1 hnle
  refine ⟨T, ?_, fun P hP => ?_⟩
  · rw [AlgebraicFunctionFields.V.withZeroIdentity_2 hT hT', Finsupp.sub_apply, hE0 v hvImpl, Finsupp.single_eq_same]
    rfl
  · have zeroRe : T ∈ AlgebraicFunctionFields.V.pImpl E :=
      AlgebraicFunctionFields.V.withZeroExpLeExpLe (sub_le_self _ (Finsupp.single_nonneg.2 zero_le_one)) hT
    have := AlgebraicFunctionFields.V.withZeroIff.1 zeroRe P
    rw [hE0 P hP, WithZero.exp_zero] at this
    exact (AlgebraicFunctionFields.V.valuationSubringInProof.vAddIffValuation P T).2 this

theorem hoverSubmodule : NumberFieldFinitePlaceCondition_2 := by
  intro K _ _ δ Λ M i Ω _ _ comapIffValuation y v b e hgen hoverImpl he2Impl
  classical
  have : AlgebraicFunctionFields.V.submoduleInProof_4 AlgebraicNumbers Ω := ⟨⟨comapIffValuation.t, comapIffValuation.transcendental, comapIffValuation.finite⟩⟩
  have : FiniteDimensional AlgebraicNumbers⟮comapIffValuation.t⟯ Ω := comapIffValuation.finite
  have ht : ExplicitBounds.FunctionFieldDifferentials.CoeffSubfieldCondition AlgebraicNumbers comapIffValuation.t := ⟨comapIffValuation.transcendental, inferInstance⟩
  let w : AlgebraicFunctionFields.V.valuationSubringInProof AlgebraicNumbers Ω := v
  set ψ : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hψ
  set ev : AlgebraicNumbers[X][X] →+* Ω := eval₂RingHom (aeval comapIffValuation.t).toRingHom y with logHeightLeFinrank
  have hcoefImpl : (aeval comapIffValuation.t).toRingHom.comp (mapRingHom ψ) =
      eval₂RingHom (((algebraMap AlgebraicNumbers Ω).comp i).comp (algebraMap (𝓞 K) K)) comapIffValuation.t := by
    refine RingHom.ext fun q => ?_
    simp [aeval_def, eval₂_map, hψ, RingHom.comp_assoc]
  have hvalImpl : ∀ P, valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) comapIffValuation.t y P = ev (P.map (mapRingHom ψ)) := by
    intro P
    rw [logHeightLeFinrank, coe_eval₂RingHom, eval₂_map, hcoefImpl]
    rfl
  set matrixValuationSubring : AlgebraicNumbers[X][X] := M.g.map (mapRingHom ψ) with hgk
  set evalFinrankIdentity : AlgebraicNumbers[X][X] := M.B.map (mapRingHom ψ) with topInProof_63
  set hSpanBound_2 : AlgebraicNumbers[X] := M.Δ.map ψ with algebraicNumbers_26
  set aevalInProof_103 : Ω := aeval comapIffValuation.t hSpanBound_2 with hAevalNeDiscr
  have hgm : matrixValuationSubring.Monic := M.monic.map _
  have hN : matrixValuationSubring.natDegree = M.g.natDegree := M.monic.natDegree_map _
  have hg0 : ev matrixValuationSubring = 0 := by rw [← hvalImpl]; exact hgen.1
  have hPolynomialEqMvPolynomial : ∀ q : AlgebraicNumbers[X], ev (C q) = aeval comapIffValuation.t q := fun q => by
    rw [logHeightLeFinrank, coe_eval₂RingHom, eval₂_C]; rfl
  have hValueIdentity_7 : valueImpl ((algebraMap AlgebraicNumbers Ω).comp i) comapIffValuation.t y (.C M.Δ) = aevalInProof_103 := by
    rw [hvalImpl, Polynomial.map_C, hPolynomialEqMvPolynomial]; rfl
  have hrootsInProof_8 : aevalInProof_103 = ev evalFinrankIdentity * ev (derivative matrixValuationSubring) := by
    obtain ⟨Q, hQ⟩ := M.normIdentity_2
    have := congrArg (fun P => ev (P.map (mapRingHom ψ))) hQ
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, map_sub, map_mul] at this
    rw [← hgk, hg0, zero_mul, ← derivative_map, ← hgk, ← topInProof_63, hPolynomialEqMvPolynomial, sub_eq_zero] at this
    rw [this]
    rfl
  have injectiveInProof_268 : Function.Injective ψ := i.injective.comp (IsFractionRing.injective (𝓞 K) K)
  have hPolynomialDistinct_11 : hSpanBound_2 ≠ 0 := (Polynomial.map_ne_zero_iff injectiveInProof_268).2 M.ne_zero
  have hTranscendentalDistinct_4 : aevalInProof_103 ≠ 0 := fun h => comapIffValuation.transcendental ⟨hSpanBound_2, hPolynomialDistinct_11, h⟩
  have hIsIntegralIdentity_2 : IsIntegral (Algebra.adjoin AlgebraicNumbers {comapIffValuation.t}) y := by
    let ρ : AlgebraicNumbers[X] →+* Algebra.adjoin AlgebraicNumbers {comapIffValuation.t} :=
      (aeval (⟨comapIffValuation.t, Algebra.self_mem_adjoin_singleton AlgebraicNumbers comapIffValuation.t⟩ :
          Algebra.adjoin AlgebraicNumbers {comapIffValuation.t})).toRingHom
    refine ⟨matrixValuationSubring.map ρ, hgm.map ρ, ?_⟩
    have hρ : (algebraMap (Algebra.adjoin AlgebraicNumbers {comapIffValuation.t}) Ω).comp ρ = (aeval comapIffValuation.t).toRingHom :=
      RingHom.ext fun q => by simp [ρ, aeval_subalgebra_coe]
    rw [eval₂_map, hρ]
    exact hg0
  have hy := (ExplicitBounds.FunctionFieldDifferentials.isIntegralIffAddSubgroup ht y).1 hIsIntegralIdentity_2
  have hvt : w.1 comapIffValuation.t ≤ 1 := by
    have h1 : w.1 (comapIffValuation.t - algebraMap AlgebraicNumbers Ω b) ≤ 1 := by
      rw [show w.1 _ = v.1 _ from rfl, hoverImpl.2, ← WithZero.exp_zero, WithZero.exp_le_exp]
      omega
    simpa using w.1.map_add_le h1 (AlgebraicFunctionFields.V.algebraMapLeOne w b)
  have hvy : w.1 y ≤ 1 := (AlgebraicFunctionFields.V.valuationSubringInProof.vAddIffValuation w y).1 (hy w ((AlgebraicFunctionFields.V.valuationSubringInProof.vAddIffValuation w _).2 hvt))
  obtain ⟨T, hTvImpl, hValuationIdentity_12⟩ := valuationIdentityNonneg comapIffValuation.transcendental w
      ((AlgebraicFunctionFields.V.valuationSubringInProof.vAddIffValuation w _).2 hvt)
  let L := AlgebraicNumbers⟮comapIffValuation.t⟯
  let naturalInProof_4 : AlgebraicNumbers[X] →+* L := (aeval (AdjoinSimple.gen AlgebraicNumbers comapIffValuation.t)).toRingHom
  have hcomp : (algebraMap L Ω).comp naturalInProof_4 = (aeval comapIffValuation.t).toRingHom := RingHom.ext fun q => by
    simp [naturalInProof_4, ← aeval_algebraMap_apply]
  set gt : L[X] := matrixValuationSubring.map naturalInProof_4 with hgt
  have hComapAlgebraMap : aeval y gt = 0 := by rw [aeval_def, hgt, eval₂_map, hcomp]; exact hg0
  have hyL : IsIntegral L y := Algebra.IsIntegral.isIntegral y
  have hfieldImpl : L⟮y⟯ = ⊤ := by
    apply IntermediateField.restrictScalars_injective AlgebraicNumbers
    rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top,
      Set.singleton_union]
    exact hgen.2.1
  have hminImpl : minpoly L y = gt := by
    refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hyL) (hgm.map naturalInProof_4)
      (minpoly.dvd L y hComapAlgebraMap) ?_).symm
    rw [hgm.natDegree_map, hN, ← hgen.2.2, ← IntermediateField.adjoin.finrank hyL, hfieldImpl,
      IntermediateField.finrank_top']
    exact le_rfl
  have hgy : aeval y (derivative (minpoly L y)) = ev (derivative matrixValuationSubring) := by
    rw [hminImpl, hgt, derivative_map, aeval_def, eval₂_map, hcomp]
    rfl
  have hE := ExplicitBounds.FunctionFieldDifferentials.polynomialMemAdjoin ht hy hgen.2.1 T hValuationIdentity_12
  rw [hgy] at hE
  have hrep : ∀ f ∈ Algebra.adjoin AlgebraicNumbers {comapIffValuation.t, y}, ∃ F : AlgebraicNumbers[X][X], ev F = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨Polynomial.C X, by rw [hPolynomialEqMvPolynomial, aeval_X]⟩
      · exact ⟨X, by rw [logHeightLeFinrank, coe_eval₂RingHom, eval₂_X]⟩
    | algebraMap r => exact ⟨Polynomial.C (Polynomial.C r), by rw [hPolynomialEqMvPolynomial, aeval_C]⟩
    | add a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F + G, map_add _ _ _⟩
    | mul a c _ _ ha hc =>
      obtain ⟨F, rfl⟩ := ha
      obtain ⟨G, rfl⟩ := hc
      exact ⟨F * G, map_mul _ _ _⟩
  obtain ⟨subfieldInProof_4, hF0⟩ := hrep _ hE
  have hP : aevalInProof_103 * T = ev (evalFinrankIdentity * subfieldInProof_4) := by rw [map_mul, hF0, hrootsInProof_8]; ring
  have hAlgebraicNumbers : ∀ F : AlgebraicNumbers[X][X], w.1 (ev F) ≤ 1 := fun F => by
    rw [logHeightLeFinrank, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (AlgebraicFunctionFields.V.aevalLeOne w hvt _) (pow_le_one' hvy _)
  have hmem : ∀ F : AlgebraicNumbers[X][X], ev F ∈ Algebra.adjoin AlgebraicNumbers {comapIffValuation.t, y} := fun F => by
    rw [logHeightLeFinrank, coe_eval₂RingHom, eval₂_eq_sum_range]
    refine Subalgebra.sum_mem _ fun j _ => Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ _)
    · exact Algebra.adjoin_mono (by simp) (aeval_mem_adjoin_singleton AlgebraicNumbers comapIffValuation.t)
    · exact Algebra.subset_adjoin (by simp)
  have hordImpl : w.valuationIdentity (comapIffValuation.t - algebraMap AlgebraicNumbers Ω b) = e := by
    rw [AlgebraicFunctionFields.V.valuationIdentityIdentity_10 (n := -(e : ℤ)) hoverImpl.2, neg_neg]
  have hValuationIdentityEqNegNeg : w.valuationIdentity T = 1 := by rw [AlgebraicFunctionFields.V.valuationIdentityIdentity_10 hTvImpl, neg_neg]
  have hT0Impl : T ≠ 0 := fun h => by simp [h, AlgebraicFunctionFields.V.valuationSubringInProof.valuationIdentity] at hValuationIdentityEqNegNeg
  have boundedDegree_143 : hSpanBound_2.eval b = 0 := by
    by_contra hb0Impl
    set SizedSubringUnivDescPochhammerClass := ExplicitBounds.FunctionFieldDifferentials.derivationRatFunc AlgebraicNumbers w.u with hDz
    have hLe_59 : w.1 aevalInProof_103 = 1 := by
      have hdec := modByMonic_add_div hSpanBound_2 (X - Polynomial.C b)
      rw [modByMonic_X_sub_C_eq_C_eval] at hdec
      have hsplit : aevalInProof_103 = algebraMap AlgebraicNumbers Ω (hSpanBound_2.eval b) +
          (comapIffValuation.t - algebraMap AlgebraicNumbers Ω b) * aeval comapIffValuation.t (hSpanBound_2 /ₘ (X - Polynomial.C b)) := by
        conv_lhs => rw [hAevalNeDiscr, ← hdec]
        simp
      have h1 : w.1 (algebraMap AlgebraicNumbers Ω (hSpanBound_2.eval b)) = 1 := w.2.2 _ hb0Impl
      rw [hsplit, Valuation.map_add_eq_of_lt_left, h1]
      rw [h1, map_mul, show w.1 _ = v.1 _ from rfl, hoverImpl.2]
      refine (mul_le_of_le_one_right' (AlgebraicFunctionFields.V.aevalLeOne w hvt _)).trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hDt : w.1 (SizedSubringUnivDescPochhammerClass comapIffValuation.t) < 1 := by
      have h0 : comapIffValuation.t - algebraMap AlgebraicNumbers Ω b ≠ 0 := fun h => by
        have := hoverImpl.2
        rw [h, map_zero] at this
        exact WithZero.exp_ne_zero this.symm
      have := ExplicitBounds.FunctionFieldDifferentials.withZeroBound w h0
      rw [map_sub, Derivation.map_algebraMap, sub_zero, hordImpl] at this
      refine this.trans_lt ?_
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
    have hAdjoinMembership_3 : ∀ q : AlgebraicNumbers[X], w.1 (SizedSubringUnivDescPochhammerClass (aeval comapIffValuation.t q)) < 1 := fun q => by
      rw [Derivation.map_aeval, smul_eq_mul, map_mul]
      exact (mul_le_of_le_one_left' (AlgebraicFunctionFields.V.aevalLeOne w hvt _)).trans_lt hDt
    have hDy : w.1 (SizedSubringUnivDescPochhammerClass y) < 1 := by
      have hd := ExplicitBounds.FunctionFieldDifferentials.aevalEqRange_4 SizedSubringUnivDescPochhammerClass gt y
      rw [hComapAlgebraMap, map_zero, zero_sub, ← hminImpl, hgy, hminImpl] at hd
      have hsum : w.1 (ev (derivative matrixValuationSubring) * SizedSubringUnivDescPochhammerClass y) < 1 := by
        rw [← Valuation.map_neg, hd]
        refine w.1.map_sum_lt one_ne_zero fun j _ => ?_
        have hc : ((gt.coeff j : L) : Ω) = aeval comapIffValuation.t (matrixValuationSubring.coeff j) := by
          rw [hgt, coeff_map]
          exact congrArg (fun f => f (matrixValuationSubring.coeff j)) hcomp
        rw [hc, map_mul, map_pow]
        exact (mul_le_of_le_one_left' (pow_le_one' hvy _)).trans_lt (hAdjoinMembership_3 _)
      have : w.1 (aevalInProof_103 * SizedSubringUnivDescPochhammerClass y) < 1 := by
        rw [hrootsInProof_8, mul_assoc, map_mul]
        exact (mul_le_of_le_one_left' (hAlgebraicNumbers _)).trans_lt hsum
      rwa [map_mul, hLe_59, one_mul] at this
    let S : Subalgebra AlgebraicNumbers Ω :=
      { carrier := {f | w.1 f ≤ 1 ∧ w.1 (SizedSubringUnivDescPochhammerClass f) < 1}
        mul_mem' := fun {a c} ha hc => by
          refine ⟨by rw [map_mul]; exact mul_le_one' ha.1 hc.1, ?_⟩
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          refine w.1.map_add_lt ?_ ?_
          · rw [map_mul]; exact (mul_le_of_le_one_left' ha.1).trans_lt hc.2
          · rw [map_mul]; exact (mul_le_of_le_one_left' hc.1).trans_lt ha.2
        add_mem' := fun {a c} ha hc =>
          ⟨w.1.map_add_le ha.1 hc.1, by rw [map_add]; exact w.1.map_add_lt ha.2 hc.2⟩
        algebraMap_mem' := fun r =>
          ⟨AlgebraicFunctionFields.V.algebraMapLeOne w r, by rw [Derivation.map_algebraMap, map_zero]; exact zero_lt_one⟩ }
    have hASImpl : Algebra.adjoin AlgebraicNumbers {comapIffValuation.t, y} ≤ S := Algebra.adjoin_le (by
      rintro f (rfl | rfl)
      · exact ⟨hvt, hDt⟩
      · exact ⟨hvy, hDy⟩)
    have errInProof_14 := hASImpl (hmem (evalFinrankIdentity * subfieldInProof_4))
    have hSBound_10 : aevalInProof_103 ∈ S := by rw [hAevalNeDiscr, ← hPolynomialEqMvPolynomial]; exact hASImpl (hmem _)
    rw [← hP] at errInProof_14
    have hbalanced : w.1 (SizedSubringUnivDescPochhammerClass T) = 1 := by
      obtain ⟨h1, h2⟩ := ExplicitBounds.FunctionFieldDifferentials.valuationIdentityDistinct_2 w hT0Impl
          (by rw [hValuationIdentityEqNegNeg, Int.cast_one]; exact one_ne_zero)
      rw [AlgebraicFunctionFields.V.valuationSubringInProof.subtypeIdentity w h1, h2, hValuationIdentityEqNegNeg, sub_self, neg_zero, WithZero.exp_zero]
    have hlt : w.1 (T * SizedSubringUnivDescPochhammerClass aevalInProof_103) < w.1 (aevalInProof_103 * SizedSubringUnivDescPochhammerClass T) := by
      rw [map_mul, map_mul, hLe_59, hbalanced, one_mul]
      have coefficientNormInProof : w.1 T ≤ 1 := by rw [hTvImpl, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega
      exact (mul_le_of_le_one_left' coefficientNormInProof).trans_lt hSBound_10.2
    have := errInProof_14.2
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, w.1.map_add_eq_of_lt_left hlt, map_mul,
      hLe_59, hbalanced, one_mul] at this
    exact lt_irrefl _ this
  refine ⟨?_, ?_⟩
  · rw [valueImpl, eval₂_C, coe_eval₂RingHom, ← eval_map]
    exact boundedDegree_143
  set W : AlgebraicNumbers[X] := hSpanBound_2 * (X - Polynomial.C b) with hW
  have hPolynomialGtAlgebraMap : W ≠ 0 := mul_ne_zero hPolynomialDistinct_11 (X_sub_C_ne_zero b)
  have hNatDegreeIdentity : W.natDegree ≤ 2 * δ ^ 3 + 1 := by
    rw [hW, natDegree_mul hPolynomialDistinct_11 (X_sub_C_ne_zero b), natDegree_X_sub_C]
    have h1 : hSpanBound_2.natDegree ≤ M.Δ.natDegree := natDegree_map_le
    have h2 := (M.sized.2.2.1.2 0).1
    rw [coeff_C_zero] at h2
    omega
  have hWt : aeval comapIffValuation.t W = aevalInProof_103 * (comapIffValuation.t - algebraMap AlgebraicNumbers Ω b) := by simp [hW, hAevalNeDiscr]
  set R := (evalFinrankIdentity * subfieldInProof_4) %ₘ matrixValuationSubring with hR
  have hAevalEqAevalMembership : matrixValuationSubring ≠ 1 := fun h => by
    rw [h, map_one] at hg0
    exact one_ne_zero hg0
  have hDegreeLeMul : R.natDegree < matrixValuationSubring.natDegree := natDegree_modByMonic_lt _ hgm hAevalEqAevalMembership
  have hRingHomIdentity_8 : ev (evalFinrankIdentity * subfieldInProof_4) = ev R := by
    conv_lhs => rw [← modByMonic_add_div (evalFinrankIdentity * subfieldInProof_4) matrixValuationSubring]
    rw [map_add, map_mul, hg0, zero_mul, add_zero]
  set s : Ω := ∑ j ∈ Finset.range matrixValuationSubring.natDegree, aeval comapIffValuation.t (R.coeff j % W) * y ^ j with hs
  set h : Ω := ∑ j ∈ Finset.range matrixValuationSubring.natDegree, aeval comapIffValuation.t (R.coeff j / W) * y ^ j with hh
  have hsplit : ev R = s + aeval comapIffValuation.t W * h := by
    rw [logHeightLeFinrank, coe_eval₂RingHom, eval₂_eq_sum_range' _ hDegreeLeMul, hs, hh, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    conv_lhs => rw [← EuclideanDomain.mod_add_div (R.coeff j) W]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul]
    ring
  have hDerivativeIdentity_10 : s / aevalInProof_103 = T + -((comapIffValuation.t - algebraMap AlgebraicNumbers Ω b) * h) := by
    have h1 : aevalInProof_103 * T = s + aevalInProof_103 * (comapIffValuation.t - algebraMap AlgebraicNumbers Ω b) * h := by rw [hP, hRingHomIdentity_8, hsplit, hWt]
    rw [div_eq_iff hTranscendentalDistinct_4]
    linear_combination (-1 : Ω) * h1
  have hDegIdentity_2 : w.1 h ≤ 1 := by
    refine w.1.map_sum_le fun j _ => ?_
    rw [map_mul, map_pow]
    exact mul_le_one' (AlgebraicFunctionFields.V.aevalLeOne w hvt _) (pow_le_one' hvy _)
  have hsvImpl : w.1 (s / aevalInProof_103) = exp (-1) := by
    rw [hDerivativeIdentity_10, w.1.map_add_eq_of_lt_left, hTvImpl]
    rw [Valuation.map_neg, map_mul, show w.1 (comapIffValuation.t - _) = v.1 _ from rfl, hoverImpl.2, hTvImpl]
    refine (mul_le_of_le_one_right' hDegIdentity_2).trans_lt ?_
    rw [WithZero.exp_lt_exp]
    omega
  have hsmemImpl : s ∈ Submodule.span AlgebraicNumbers
      (Set.range fun p : Fin (2 * δ ^ 3 + 1) × Fin δ => comapIffValuation.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
    refine Submodule.sum_mem _ fun j hj => ?_
    have hMemRangeIdentity : j < δ := (Finset.mem_range.1 hj).trans_le (hN ▸ M.degree)
    have hdegImpl : (R.coeff j % W).natDegree < 2 * δ ^ 3 + 1 := by
      by_cases h0 : R.coeff j % W = 0
      · rw [h0, natDegree_zero]; omega
      · exact (natDegree_lt_natDegree h0 (degree_mod_lt _ hPolynomialGtAlgebraMap)).trans_le hNatDegreeIdentity
    rw [aeval_eq_sum_range' hdegImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [smul_mul_assoc]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span ⟨(⟨a, Finset.mem_range.1 ha⟩, ⟨j, hMemRangeIdentity⟩), rfl⟩)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun AlgebraicNumbers).1 hsmemImpl
  refine ⟨c, ?_⟩
  rw [hc, hValueIdentity_7]
  exact hsvImpl

end ExplicitBounds.PlaneModelReduction
