import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace discrDivisibility_4

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem iffUnfoldNegLeNegIff_2 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) : logLeNatAbs x ≤ logLeNatAbs y ↔ y ≤ x := by
  unfold logLeNatAbs
  rw [neg_le_neg_iff, Real.log_le_log_iff (by exact_mod_cast hy) (by exact_mod_cast hx)]
  exact NNReal.coe_le_coe

theorem xEqY_22 {x y : ℝ≥0} (hx : 0 < x) (hy : 0 < y) (h : logLeNatAbs x = logLeNatAbs y) : x = y :=
  le_antisymm ((iffUnfoldNegLeNegIff_2 hy hx).1 h.ge) ((iffUnfoldNegLeNegIff_2 hx hy).1 h.le)

theorem maxEqMin_3 {x : ℝ≥0} (hx : 0 < x) : logLeNatAbs (max 1 x) = min 0 (logLeNatAbs x) := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_right]
    simpa [valueEqZero_15] using (iffUnfoldNegLeNegIff_2 hx one_pos).2 h
  · rw [max_eq_left h, valueEqZero_15, min_eq_left]
    simpa [valueEqZero_15] using (iffUnfoldNegLeNegIff_2 one_pos hx).2 h

theorem andCongrRightEq {N : GenElimCondition L t} {b b' : FieldPointAbsoluteValueStrictData L t} (h : FieldPointAbsoluteValueStrictData.ReadCondition N b b') :
    b.mvPolynomialIdentity N = b'.mvPolynomialIdentity N := by
  unfold FieldPointAbsoluteValueStrictData.mvPolynomialIdentity
  congr 1
  ext s
  constructor
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [← h w hw]; exact e⟩
  · rintro ⟨hs, w, hw, e⟩
    exact ⟨hs, w, hw, by rw [h w hw]; exact e⟩

theorem tMemE (N : GenElimCondition L t) : t ∈ N.1 :=
  N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩

theorem supBound_3 (N : GenElimCondition L t) (b : Valuation Ω ℝ≥0) (hb : ∀ c : L, b (algebraMap L Ω c) ≤ 1)
    (S : Finset N.1) {f : N.1} (hf : f ∈ Submodule.span L (S : Set N.1)) :
    b f ≤ S.sup fun a => b a := by
  induction hf using Submodule.span_induction with
  | mem x hx => exact Finset.le_sup (f := fun a : N.1 => b a) hx
  | zero => simp
  | add x y _ _ hx hy =>
    calc b ((x + y : N.1) : Ω) = b ((x : Ω) + y) := rfl
      _ ≤ max (b x) (b y) := b.map_add _ _
      _ ≤ _ := max_le hx hy
  | smul c x _ hx =>
    calc b ((c • x : N.1) : Ω) = b (algebraMap L Ω c * x) := by
          rw [← Algebra.smul_def]; rfl
      _ = b (algebraMap L Ω c) * b x := b.map_mul _ _
      _ ≤ 1 * b x := mul_le_mul_of_nonneg_right (hb c) zero_le
      _ = b x := one_mul _
      _ ≤ _ := hx


theorem intermediateFieldEqTop_32 (_h : ElimInrCondition L t) :
    IntermediateField.adjoin L {(⟨t, tMemE GenElimCondition.numberFieldEqOne⟩ : (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1)} = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : (y : Ω) ∈ (⊥ : IntermediateField L⟮t⟯ Ω) := y.2
  rw [IntermediateField.mem_bot] at hy
  obtain ⟨x, hx⟩ := hy
  let ι : (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1 →ₐ[L] Ω :=
    { toRingHom := (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1.val.toRingHom, commutes' := fun _ => rfl }
  have hmapImpl := IntermediateField.adjoin_map L
    {(⟨t, tMemE GenElimCondition.numberFieldEqOne⟩ : (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1)} ι
  rw [Set.image_singleton] at hmapImpl
  have hx' : (y : Ω) ∈ IntermediateField.adjoin L {ι ⟨t, tMemE GenElimCondition.numberFieldEqOne⟩} := by
    rw [← hx]
    change (x : Ω) ∈ IntermediateField.adjoin L {t}
    exact x.2
  rw [← hmapImpl, IntermediateField.mem_map] at hx'
  obtain ⟨z, hz, hzy⟩ := hx'
  have : z = y := Subtype.ext (show (z : Ω) = y from hzy)
  exact this ▸ hz

theorem discrDivisibility (evalEqPow : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) :
    SubmoduleColIdentityCondition (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) ∧
      eNNRealLeBall (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) = -1 := by
  have ExpSpanBoundCondition := evalEqPow.meanInProof h
  have IsDomainHenselianLocalRingCondition := evalEqPow.aevalEqAlgebraMap
  obtain ⟨hc, π, -, -, hlg, hψ, -⟩ := ExpSpanBoundCondition.maximalIdealEqLog GenElimCondition.numberFieldEqOne
  let _ := hc
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set t0 : (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1 := ⟨t, tMemE _⟩ with pinf
  have ht0Impl : t0 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, t0 ≠ algebraMap L (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  let ψ : PlaceImpl L (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1 →₀ ℝ :=
    (evalLePow L t0).mapRange (fun n : ℤ => ((min 0 n : ℤ) : ℝ)) (by simp)
  have key : (fun b : FieldPointAbsoluteValueStrictData L t => logLeNatAbs (max 1 (b.1 t))) =
      fun b => ψ (π b) * b.mvPolynomialIdentity GenElimCondition.numberFieldEqOne := by
    funext b
    have hu := (ExpSpanBoundCondition.valuationIdentity_2 GenElimCondition.numberFieldEqOne b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : logLeNatAbs (b.1 t) = (π b).valuationIdentity t0 * b.mvPolynomialIdentity GenElimCondition.numberFieldEqOne := hlg b t0
    rw [maxEqMin_3 hpos, e1]
    simp only [ψ, Finsupp.mapRange_apply, valuationIdentityIdentity_4 IsDomainHenselianLocalRingCondition.ratFunc_4 ht0Impl, Int.cast_min, Int.cast_zero]
    rw [min_mul_of_nonneg _ _ hu.le, zero_mul]
  rw [key]
  refine ⟨(hψ ψ).1, ?_⟩
  rw [(hψ ψ).2]
  have hbot : finrank L⟮t⟯ (GenElimCondition.numberFieldEqOne : GenElimCondition L t).1 = 1 := IntermediateField.finrank_bot
  have hpd := (IsDomainHenselianLocalRingCondition.sumMax L _ t0 hnc).2
  rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr (intermediateFieldEqTop_32 h)] at hpd
  have hsum : ψ.sum (fun _ x => x) = -(((evalLePow L t0).sumMax : ℤ) : ℝ) := by
    rw [Finsupp.sum_mapRange_index (by simp)]
    unfold EqnLocallyOpensToBaseData.sumMax
    simp only [Finsupp.sum, Int.cast_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    have : min 0 ((evalLePow L t0) P) = -max 0 (-(evalLePow L t0) P) := by omega
    rw [this]
    push_cast
    ring
  rw [hsum, hpd, hbot]
  norm_num


theorem logLeFinrank_7 (evalEqPow : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (φ : FieldPointAbsoluteValueStrictData L t → ℝ≥0)
    (hφ : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ c, c ≠ 0 ∧ φ b = b.1 c) (hS : SubmoduleColIdentityCondition fun b => logLeNatAbs (φ b)) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ A : Finset Ω, ∀ b : FieldPointAbsoluteValueStrictData L t,
      A.sup b.1 = φ b * max 1 (b.1 t) ^ k := by
  have ExpSpanBoundCondition := evalEqPow.meanInProof h
  have IsDomainHenselianLocalRingCondition := evalEqPow.aevalEqAlgebraMap
  obtain ⟨⟨inlInr_2, inlInr⟩, a0, ha0, hA0Impl⟩ := hS
  replace inlInr : ∀ b b', FieldPointAbsoluteValueStrictData.ReadCondition inlInr_2 b b' → logLeNatAbs (φ b) = logLeNatAbs (φ b') := inlInr
  replace hA0Impl : ∀ b : FieldPointAbsoluteValueStrictData L t, b.1 a0 = 1 → logLeNatAbs (φ b) = 0 := hA0Impl
  obtain ⟨s0, hs0⟩ := ExpSpanBoundCondition.finite inlInr_2 (fun b => logLeNatAbs (φ b) = 0) ⟨a0, ha0, hA0Impl⟩
  choose c hc0 hc using hφ
  obtain ⟨N, hFind, hNsImpl, hLevelInlInr⟩ := ExpSpanBoundCondition.level inlInr_2 (s0.image c)
  have _ := h.closed
  have _ := h.alg
  have _ : Normal L⟮t⟯ Ω := Normal.mk fun x => IsAlgClosed.splits _
  have _ := hLevelInlInr
  have hnorm : ∀ σ : N.1 →ₐ[L⟮t⟯] Ω, σ.fieldRange ≤ N.1 :=
    IntermediateField.normal_iff_forall_fieldRange_le.mp inferInstance
  have hFinrankPosIdentity : ∀ b, 0 < φ b := fun b => by
    rw [hc b]; exact pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (hc0 b))
  have hint : ∀ b : FieldPointAbsoluteValueStrictData L t, ∃ n : ℤ, logLeNatAbs (φ b) = n * b.mvPolynomialIdentity N := by
    intro b
    rcases hs0 b with h0 | ⟨b', hb', hValuationIff⟩
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨γ, hγ⟩ := ExpSpanBoundCondition.conj inlInr_2 b b' hValuationIff
      have hc' : c b' ∈ N.1 := hNsImpl _ (Finset.mem_image_of_mem c hb')
      let σ : N.1 →ₐ[L⟮t⟯] Ω := ((γ.restrictScalars L⟮t⟯).toAlgHom).comp N.1.val
      have hmem : γ (c b') ∈ N.1 := hnorm σ (AlgHom.mem_fieldRange.2 ⟨⟨c b', hc'⟩, rfl⟩)
      obtain ⟨n, hn⟩ := (ExpSpanBoundCondition.valuationIdentity_2 N b).2.2 _ hmem
      refine ⟨n, ?_⟩
      rw [inlInr b b' hValuationIff, hc b', hγ (c b'), hn]
  obtain ⟨hcvImpl, π, hπ, hIsBlowupAlongIdealSheafIdentity, hlg, -, -⟩ := ExpSpanBoundCondition.maximalIdealEqLog N
  let _ := hcvImpl
  have ht : t ≠ 0 := fun e => h.trans (e ▸ isAlgebraic_zero)
  set matrixGt_3 : N.1 := ⟨t, tMemE N⟩ with matrixGt_98
  have hNormEqLtOfLeOfLt : matrixGt_3 ≠ 0 := fun e => ht (congrArg Subtype.val e)
  have hnc : ∀ c : L, matrixGt_3 ≠ algebraMap L N.1 c := by
    intro c e
    have e' : t = algebraMap L Ω c := congrArg Subtype.val e
    exact h.trans (e' ▸ isAlgebraic_algebraMap c)
  obtain ⟨hfin, hpd⟩ := IsDomainHenselianLocalRingCondition.sumMax L N.1 matrixGt_3 hnc
  have hp1 : 1 ≤ (finrank (IntermediateField.adjoin L {matrixGt_3}) N.1 : ℤ) := by
    have := Module.finrank_pos (R := IntermediateField.adjoin L {matrixGt_3}) (M := N.1)
    omega
  let Pinf : EqnLocallyOpensToBaseData L N.1 := (evalLePow L matrixGt_3).mapRange (fun n => max 0 (-n)) (by simp)
  have hPdeg : Pinf.asIdealEqP = finrank (IntermediateField.adjoin L {matrixGt_3}) N.1 := by
    rw [← hpd]
    unfold EqnLocallyOpensToBaseData.asIdealEqP EqnLocallyOpensToBaseData.sumMax
    rw [Finsupp.sum_mapRange_index (by simp)]
  have hPinfEqMax : ∀ P, Pinf P = max 0 (-(P.valuationIdentity matrixGt_3)) := fun P => by
    simp [Pinf, valuationIdentityIdentity_4 IsDomainHenselianLocalRingCondition.ratFunc_4 hNormEqLtOfLeOfLt]
  choose matrixInProof_86 hBNotMemRoots using hπ
  choose instProperSpaceMatrix hnPImpl using fun P => hint (matrixInProof_86 P)
  obtain ⟨s, hs⟩ := ExpSpanBoundCondition.finite N (fun b => logLeNatAbs (φ b) = 0) ⟨a0, ha0, hA0Impl⟩
  have hsupp : (Function.support fun P => -instProperSpaceMatrix P).Finite := by
    refine (s.image π).finite_toSet.subset ?_
    intro P hP
    simp only [Function.mem_support, ne_eq, neg_eq_zero] at hP
    rcases hs (matrixInProof_86 P) with h0 | ⟨b', hb', hsmImpl⟩
    · exfalso
      have e := hnPImpl P
      rw [h0] at e
      rcases mul_eq_zero.1 e.symm with e2 | e2
      · exact hP (by exact_mod_cast e2)
      · exact (ExpSpanBoundCondition.valuationIdentity_2 N (matrixInProof_86 P)).1.ne' e2
    · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨b', hb', by rw [← (hIsBlowupAlongIdealSheafIdentity _ _).2 hsmImpl, hBNotMemRoots]⟩)
  let subalgebraInProof_4 : EqnLocallyOpensToBaseData L N.1 := EqnLocallyOpensToBaseData.wittVector_11 fun P => -instProperSpaceMatrix P
  have hE0 : ∀ P, subalgebraInProof_4 P = -instProperSpaceMatrix P := EqnLocallyOpensToBaseData.wittVectorIdentity_3 _ hsupp
  have hvalImpl : ∀ b, logLeNatAbs (φ b) = instProperSpaceMatrix (π b) * b.mvPolynomialIdentity N := by
    intro b
    have hsmImpl : FieldPointAbsoluteValueStrictData.ReadCondition N (matrixInProof_86 (π b)) b := (hIsBlowupAlongIdealSheafIdentity _ _).1 (hBNotMemRoots _)
    rw [← andCongrRightEq hsmImpl, ← hnPImpl, inlInr _ _ fun a ha => hsmImpl a (hFind ha)]
  refine ⟨(2 * (genusImpl L N.1 : ℤ) - subalgebraInProof_4.asIdealEqP).toNat, fun k hk => ?_⟩
  let D : EqnLocallyOpensToBaseData L N.1 := subalgebraInProof_4 + (k : ℤ) • Pinf
  have hdegImpl : 2 * (genusImpl L N.1 : ℤ) ≤ D.asIdealEqP := by
    have e : D.asIdealEqP = subalgebraInProof_4.asIdealEqP + k * Pinf.asIdealEqP := by
      rw [EqnLocallyOpensToBaseData.mLeAdd, EqnLocallyOpensToBaseData.minpolyLeNatDegree]
    have h1 := Int.self_le_toNat (2 * (genusImpl L N.1 : ℤ) - subalgebraInProof_4.asIdealEqP)
    have h2 : ((2 * (genusImpl L N.1 : ℤ) - subalgebraInProof_4.asIdealEqP).toNat : ℤ) ≤ k := by exact_mod_cast hk
    rw [e, hPdeg]
    nlinarith
  have hD : ∀ b, logLeNatAbs (φ b * max 1 (b.1 t) ^ k) = -(D (π b)) * b.mvPolynomialIdentity N := by
    intro b
    have hu := (ExpSpanBoundCondition.valuationIdentity_2 N b).1
    have hpos : 0 < b.1 t := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 ht)
    have e1 : logLeNatAbs (b.1 t) = (π b).valuationIdentity matrixGt_3 * b.mvPolynomialIdentity N := hlg b matrixGt_3
    rw [mulBoundInProof_5 (hFinrankPosIdentity b).ne' (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne',
      subEqCard_2, maxEqMin_3 hpos, e1, hvalImpl b]
    simp only [D, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      hE0, hPinfEqMax]
    rcases le_total 0 ((π b).valuationIdentity matrixGt_3) with ho | ho
    · rw [min_eq_left (mul_nonneg (by exact_mod_cast ho) hu.le), max_eq_left (by omega)]
      push_cast
      ring
    · rw [min_eq_right (mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ho) hu.le),
        max_eq_right (by omega)]
      push_cast
      ring
  have _ := IsDomainHenselianLocalRingCondition.ratFunc_5 L N.1 D
  obtain ⟨S, spanInProof_20⟩ := (Submodule.fg_iff_finiteDimensional (pImpl L D)).2 inferInstance
  refine ⟨S.image fun x : N.1 => (x : Ω), fun b => ?_⟩
  have hbc : ∀ c : L, b.1 (algebraMap L Ω c) ≤ 1 := fun c => by
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  have hT : 0 < φ b * max 1 (b.1 t) ^ k :=
    mul_pos (hFinrankPosIdentity b) (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _)
  have hu := (ExpSpanBoundCondition.valuationIdentity_2 N b).1
  rw [Finset.sup_image]
  apply le_antisymm
  · refine Finset.sup_le fun a ha => ?_
    have hALeL : a ∈ pImpl L D := spanInProof_20 ▸ Submodule.subset_span ha
    show b.1 (a : Ω) ≤ _
    by_cases hz : a = 0
    · simp [hz]
    · have hgeImpl := ((IsDomainHenselianLocalRingCondition.placeCondition L N.1 D a).1 hALeL (π b)).resolve_left hz
      have hBMembershipEqLtOfLtOfLe : 0 < b.1 a :=
        pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => hz (Subtype.ext e))
      refine (iffUnfoldNegLeNegIff_2 hT hBMembershipEqLtOfLtOfLe).1 ?_
      rw [hD b, hlg b a]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hgeImpl) hu.le
  · have hnb := IsDomainHenselianLocalRingCondition.ratFunc_14 L N.1 D (π b) hdegImpl
    have hle : pImpl L (D - Finsupp.single (π b) 1) ≤ pImpl L D := withZeroExpLeExpLe IsDomainHenselianLocalRingCondition.placeCondition fun Q => by
      simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hnot : ¬ pImpl L D ≤ pImpl L (D - Finsupp.single (π b) 1) := fun h' => by
      rw [le_antisymm hle h'] at hnb
      omega
    obtain ⟨f, hfDImpl, hfnImpl⟩ := SetLike.not_le_iff_exists.1 hnot
    have hfSImpl : f ∈ Submodule.span L (S : Set N.1) := spanInProof_20 ▸ hfDImpl
    rw [IsDomainHenselianLocalRingCondition.placeCondition] at hfDImpl hfnImpl
    push Not at hfnImpl
    obtain ⟨Q, hQ⟩ := hfnImpl
    have hQP : Q = π b := by
      by_contra hNeInProof
      apply hQ
      have e : (D - Finsupp.single (π b) 1 : EqnLocallyOpensToBaseData L N.1) Q = D Q := by
        simp [Ne.symm hNeInProof]
      rw [e]
      exact hfDImpl Q
    rw [hQP] at hQ
    have e : (D - Finsupp.single (π b) 1 : EqnLocallyOpensToBaseData L N.1) (π b) = D (π b) - 1 := by simp
    rw [e] at hQ
    unfold PlaceImpl.oneLeFinrank at hQ
    push Not at hQ
    obtain ⟨rEqZero, hflt⟩ := hQ
    have hfge : -(D (π b)) ≤ (π b).valuationIdentity f := (hfDImpl (π b)).resolve_left rEqZero
    have hOrderEqCastGt : (π b).valuationIdentity f = -(D (π b)) := by omega
    have hfacInProof : 0 < b.1 f :=
      pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 fun e => rEqZero (Subtype.ext e))
    have hbf : b.1 f = φ b * max 1 (b.1 t) ^ k :=
      xEqY_22 hfacInProof hT (by rw [hlg b f, hD b, hOrderEqCastGt]; push_cast; ring)
    rw [← hbf]
    exact supBound_3 N b.1 hbc S hfSImpl

end discrDivisibility_4

theorem discrDivisibility_4 : ArithmeticConditionCondition_52 := by
  intro evalEqPow L Ω _ _ _ t h
  obtain ⟨h1, h2⟩ := discrDivisibility_4.discrDivisibility evalEqPow h
  exact ⟨h1, h2, fun φ hφ hS => discrDivisibility_4.logLeFinrank_7 evalEqPow h φ hφ hS⟩

end Arithmetic.Parshin.NodalReduction
