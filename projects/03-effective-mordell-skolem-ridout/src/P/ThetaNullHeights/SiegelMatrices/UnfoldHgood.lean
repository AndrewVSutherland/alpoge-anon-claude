module
public import P.ThetaNullHeights.SiegelMatrices.PowEqExp
public import P.ThetaNullHeights.SiegelMatrices.LogHeightNonnegIsEmptyOrNonempty
public import P.ThetaNullHeights.SiegelMatrices.LeftNeZeroOfMulRightNeZeroOfMul

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Matrix SizedThetaPresentations

theorem unfoldHgood_3 (hC : NumberFieldMvPolynomialCondition_95) (hK : MvPolynomialMatrixCondition_2) : LiftPositivityCondition_2 := by
  intro scaleInProof_5 M₁ M₂ M₃ G G' hL hLinearIndependentGt hOneLeMul_4 hPos
  unfold SpaceBallCondition BoundedDegreeConeCondition
  intro g M s T R U hgood hAevalIdentity_14 hR hU N hdvd τ hτ L _ _ i y a₀ hy hy1
  have hg2 : 2 ≤ g := hgood.1
  have hM : 0 < M := hgood.2.1
  have hd₁ : M₁ g N ∣ M := (dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₂ : M₂ g N ∣ M := (dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans hdvd)
  have hd₃ : M₃ g N ∣ M := (dvd_mul_left _ _).trans hdvd
  have logMax_19 := (hOneLeMul_4 g N hg2).2 M hM hd₂ τ hτ L i y hy
  dsimp only at logMax_19
  obtain ⟨E₀, distInProof_12⟩ := Function.ne_iff.mp logMax_19.1
  simp only [Pi.zero_apply] at distInProof_12
  obtain ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩ := hy
  obtain ⟨-, -, ⟨f₀, hf₀⟩, hArithmeticRothEqAdd⟩ := T.cardBoundBGt τ hτ
  have loopInProof : genFinsuppMembership M τ (T.hConeEquivFrame f₀) ≠ 0 := by
    intro h; apply hf₀; rw [hArithmeticRothEqAdd, h, mul_zero]
  have hθ : expInProof M τ ≠ 0 := by
    intro h0
    apply loopInProof
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have hValueNonneg_22 : infinitePlaceInProof ≠ 0 := by
    rintro rfl
    exact hθ (by rw [hInfinitePlaceNonneg, zero_smul])
  have hAlgebraMapIdentity_14 : ∀ b, infinitePlaceInProof⁻¹ * expInProof M τ b = i (y b) := by
    intro b
    rw [hInfinitePlaceNonneg, Pi.smul_apply, smul_eq_mul, Function.comp_apply, inv_mul_cancel_left₀ hValueNonneg_22]
  obtain ⟨pointSubmodule, hxI, hPointSubmodule, hAevalIdentity_98, hxW, hxD, ⟨α, hα⟩, hxTImpl⟩ :=
    scaleInProof_5 g M T τ infinitePlaceInProof⁻¹ hτ (inv_ne_zero hValueNonneg_22) ⟨_, distInProof_12⟩
  have hInlIdentity_48 : pointSubmodule ∘ Sum.inl = i ∘ (y ∘ T.hConeEquiv) := by
    funext a
    simp only [Function.comp_apply, hPointSubmodule, hAlgebraMapIdentity_14]
  obtain ⟨f, hf, -, hq, hchart⟩ := hAevalIdentity_14.valuationConditionIff
  have hspanI : Ideal.span (Set.range f) ≤ T.cone.I :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact (hf j).1)
  choose q hqm coeffInProof_55 hMaximalIdealIdentity using hq
  have evalRenameInProof : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ T.cone.I := fun j => hspanI (hMaximalIdealIdentity j)
  have hCardEqBy_89 : Fintype.card T.cone.η ≤ s := by
    obtain ⟨τ', _, matrixInProof_43, hyyImpl, -, hι, -⟩ := hAevalIdentity_14.sized
    rw [Fintype.card_sum, Fintype.card_sum] at hι
    omega
  let _ : Algebra L ℂ := i.toAlgebra
  have hcoefImpl : (aeval (R := ℤ) pointSubmodule).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ T.hConeEquiv)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval pointSubmodule (rename Sum.inl P) = i (aeval (y ∘ T.hConeEquiv) P)
    rw [aeval_rename, mvPolynomialIdentity_7, hInlIdentity_48]
  have oneLeExpExp : ∀ j, Polynomial.aeval (pointSubmodule (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ T.hConeEquiv)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) pointSubmodule).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := hxI _ (evalRenameInProof j)
    rw [Polynomial.hom_eval₂, hcoefImpl] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => pointSubmodule (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact oneLeExpExp j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : T.cone.η → L' := fun j => ⟨pointSubmodule (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  let x : T.cone.θ ⊕ T.cone.η → L' := T.cone.elimAlgebraMap (y ∘ T.hConeEquiv) y'
  have hptImpl : i' ∘ x = pointSubmodule := by
    funext u
    rcases u with a | j
    · exact (congrFun hInlIdentity_48 a).symm
    · rfl
  have hvalImpl : ∀ P : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ, i' (aeval x P) = aeval pointSubmodule P := fun P => by
    rw [mvPolynomialIdentity_7, hptImpl]
  have hii : i'.comp (algebraMap L L') = i := rfl
  have hlength : finrank L L' ≤ (s + 1) ^ s := by
    have hL := finrankLeProd (K := L) (fun j => pointSubmodule (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, oneLeExpExp j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (s + 1)
      fun j _ => (coeffInProof_55 j).1.trans s.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right s.succ_pos hCardEqBy_89
  have hfin : finrank ℚ L' = finrank ℚ L * finrank L L' := (Module.finrank_mul_finrank ℚ L L').symm
  set d := finrank ℚ L with hd
  set S := G' (s + N + d) with hSdef
  have hd1Impl : 1 ≤ d := Module.finrank_pos
  obtain ⟨hS1, hS2, frameInProof_2⟩ := addLeFactorial hL s N d hd1Impl
  have hGLeM : g + M ≤ s := by have := hAevalIdentity_14.level; omega
  have hBallMembership_3 : G (g + N + M) ≤ S := (hL.1.1 (by omega : g + N + M ≤ s + N)).trans hS1
  have hr0 : (0 : ℝ) < finrank L L' := by exact_mod_cast Module.finrank_pos
  have hcneImpl : (T.c : ℂ) ≠ 0 := by exact_mod_cast T.ofRealPosDef.ne'
  have hy₁ : ArithmeticAbelianHeightsCondition i' (expInProof M τ) (algebraMap L L' ∘ y) := ⟨infinitePlaceInProof, hInfinitePlaceNonneg⟩
  have hxh : logHeight (x ∘ Sum.inl) = logHeight (algebraMap L L' ∘ y) :=
    logHeight_comp_equiv T.hConeEquiv (algebraMap L L' ∘ y)
  have hyh : logHeight (algebraMap L L' ∘ y) = finrank L L' * logHeight y := Arithmetic.MatrixConditionSubmonoidSingleData.heightEqFinrank y
  have hS : (G (g + N + M) : ℝ) ≤ S := by exact_mod_cast hBallMembership_3
  refine ⟨L', inferInstance, inferInstance, inferInstance, x, E₀, ?_⟩
  refine ⟨?_, fun a => rfl, hy1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfin]
    calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ hlength
      _ = (s + 1) ^ s * d := Nat.mul_comm _ _
      _ ≤ S := hS2
  · obtain ⟨n, a, -, hΔ⟩ := (hU α).2
    refine ⟨fun P hP => i'.injective (by rw [hvalImpl, map_zero]; exact hxI P hP), α, Ne.isUnit ?_⟩
    show aeval x (U α) ≠ 0
    intro h
    apply hα
    rw [hΔ, map_nsmul, ← hvalImpl, h, map_zero, smul_zero]
  · refine ⟨fun h => ?_, f₀, fun h => ?_⟩
    · have h' := congrArg i' h
      rw [map_zero] at h'
      change i' (aeval x (T.D (Subtype.val ∘ E₀))) = 0 at h'
      rw [hvalImpl, hxD] at h'
      exact mul_ne_zero (mul_ne_zero hcneImpl (pow_ne_zero _ (inv_ne_zero hValueNonneg_22))) distInProof_12 h'
    · have h' := congrArg i' h
      rw [map_zero, hvalImpl, hxW] at h'
      exact mul_ne_zero (mul_ne_zero hcneImpl (pow_ne_zero _ (inv_ne_zero hValueNonneg_22))) loopInProof h'
  · intro v hvImpl hv0Impl pairInProof_27
    have hvc : ConeFintypeDecEqLabelData.EqnCondition T.cone pointSubmodule (i' ∘ v) := by
      intro P hP
      have h := congrArg i' (hvImpl P hP)
      rw [map_zero, map_sum] at h
      simpa [map_mul, hvalImpl] using h
    obtain ⟨μ, B, hB, integralClosureAdjoin⟩ := hxTImpl (i' ∘ v) hvc
    have resInProof_20 : infinitePlaceInProof⁻¹ * expInProof M τ (T.hConeEquiv a₀) = 1 := by
      rw [hAlgebraMapIdentity_14, hy1, map_one]
    have hB0 : B = 0 := by
      refine hK g M s R hR τ hτ E₀ distInProof_12 (T.hConeEquiv a₀) infinitePlaceInProof⁻¹ μ B (by rw [resInProof_20]; exact one_ne_zero) hB fun e e' => ?_
      have h := congrArg i' (pairInProof_27 e e')
      rw [map_zero] at h
      unfold ConeFintypeDecEqLabelData.conjIdentity at h
      rw [map_sum] at h
      rw [← h]
      refine (Fintype.sum_equiv T.hConeEquiv _ _ fun c => ?_).symm
      have hCone_10 := integralClosureAdjoin c
      simp only [Function.comp_apply] at hCone_10
      rw [map_mul, hvalImpl, hCone_10, hPointSubmodule]
      congr 1
      change aeval pointSubmodule (aeval _ _) = _
      rw [aevalIdentity_110]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => exact hAevalIdentity_98
      | some b => simp [hPointSubmodule]
    intro c
    apply i'.injective
    have h0 := integralClosureAdjoin a₀
    have h1 := integralClosureAdjoin c
    simp only [Function.comp_apply, hv0Impl, map_zero, hB0, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero, hPointSubmodule, resInProof_20, mul_one] at h0 h1
    have hμ : μ = 0 := by first | exact h0 | exact h0.symm | linear_combination -h0
    rw [h1, hμ, zero_mul, map_zero]
  · have hFG := (hLinearIndependentGt g hg2 N).2 M hM hd₁ τ hτ L L' i' y (fun fr => aeval x (T.cone.W (T.hConeEquivFrame.symm fr))) hy₁ ⟨(T.c * infinitePlaceInProof⁻¹ ^ arithmeticAbelianHeights_2 g)⁻¹, by
      funext fr
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hvalImpl, hxW, Equiv.apply_symm_apply]
      field_simp⟩
    have hw : logHeight (fun fr => aeval x (T.cone.W (T.hConeEquivFrame.symm fr))) = logHeight (fun f => aeval x (T.cone.W f)) :=
      logHeight_comp_equiv T.hConeEquivFrame.symm (fun f => aeval x (T.cone.W f))
    unfold logHeightFinrank_3 at hFG
    rw [hw] at hFG
    rw [T.k₁_eq, hxh, hyh]
    push_cast at hFG ⊢
    have valuationInProof_86 := logHeight_nonneg (fun f => aeval x (T.cone.W f))
    have key : finrank L L' * (((arithmeticAbelianHeights_2 g : ℝ) - 1 / (N + 1)) * logHeight y) ≤
        logHeight (fun f => aeval x (T.cone.W f)) + finrank L L' * ((G (g + N + M) : ℝ) * d) := by
      have := mul_le_mul_of_nonneg_left hFG hr0.le
      rwa [mul_add, mul_div_cancel₀ _ hr0.ne'] at this
    have hdr : (finrank ℚ L' : ℝ) = d * finrank L L' := by rw [hfin]; push_cast; ring
    rw [hdr]
    nlinarith [mul_le_mul_of_nonneg_right hS (by positivity : (0 : ℝ) ≤ d * finrank L L')]
  · have hLogIdentity_155 := (hOneLeMul_4 g N hg2).2 M hM hd₂ τ hτ L' i' (algebraMap L L' ∘ y) hy₁
    dsimp only at hLogIdentity_155
    have h2 := hLogIdentity_155.2 (fun E => aeval x (T.D (Subtype.val ∘ E))) ⟨(T.c * infinitePlaceInProof⁻¹ ^ (g + 2))⁻¹, by
      funext E
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, hvalImpl, hxD]
      field_simp⟩
    rw [hxh]
    have hfacInProof : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    change _ ≤ logHeight (fun E => aeval x (T.D (Subtype.val ∘ E))) + _
    nlinarith [mul_le_mul_of_nonneg_right hS hfacInProof]
  · intro D hD
    obtain ⟨Λ, hΛ⟩ := updateIdentity_20 τ (Subtype.val ∘ E₀) distInProof_12 (T.c * infinitePlaceInProof⁻¹ ^ (g + 2))
      (mul_ne_zero hcneImpl (pow_ne_zero _ (inv_ne_zero hValueNonneg_22)))
    have hH : ∀ e : EvenCarrier g M, prodCexp_4 τ e =
        (i' ∘ (coneInProof_16 T R U).isOfFinOrderEqValuationIdentity x E₀ e) ᵥ* Λ := by
      intro e
      show (fun j => prodCexp {j} M τ 0 e.1) = _
      rw [hΛ e.1]
      congr 1
      funext j
      simp only [Function.comp_apply]
      change _ = i' (aeval x (T.D (Subtype.val ∘ Function.update E₀ j e)))
      rw [hvalImpl, hxD, Function.comp_update]
    have hP := (hPos g N hg2).2 M hM hd₃ τ hτ L' i' (algebraMap L L' ∘ y) hy₁ _ Λ hH D hD
    refine arithmeticAbelianHeights_196 hP ?_
    rw [hxh]
    have hfacInProof : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hS hfacInProof]
  · set ζ := aeval x T.root with hζ
    have hCircleIdentity : i' ζ = expInProof_7 M := by rw [hζ, hvalImpl, hAevalIdentity_98]
    have hζ1 : ζ ^ (8 * M ^ 2) = 1 := i'.injective (by rw [map_pow, hCircleIdentity, powEqExp hM, map_one])
    have hb := hC L' (CharZeroDerivationRankGermData g M) (T.cone.θ × (coneInProof_16 T R U).E × (coneInProof_16 T R U).E × T.cone.θ)
      s (8 * M ^ 2) ζ (algebraMap L L' ∘ y) (fun q => R (T.hConeEquiv q.1) q.2.1 q.2.2.1 (T.hConeEquiv q.2.2.2)) (by positivity)
      hζ1 (fun q => (hR _ _ _).1 _)
    have heq : (fun q : T.cone.θ × (coneInProof_16 T R U).E × (coneInProof_16 T R U).E × T.cone.θ =>
        aeval x ((coneInProof_16 T R U).R q.1 q.2.1 q.2.2.1 q.2.2.2)) =
        fun q => aeval (fun o : Option (CharZeroDerivationRankGermData g M) => o.elim ζ (algebraMap L L' ∘ y))
          (R (T.hConeEquiv q.1) q.2.1 q.2.2.1 (T.hConeEquiv q.2.2.2)) := by
      funext q
      change aeval x (aeval _ _) = _
      rw [aevalIdentity_110]
      refine congrArg (fun F => aeval F _) (funext fun o => ?_)
      cases o with
      | none => rfl
      | some b => simp [x, Cone.elimAlgebraMap]
    rw [heq, hxh]
    have hsS : (s : ℝ) ≤ S := by
      have : s ≤ S := le_trans (by omega : s ≤ s + N) ((hL.1.valuationStrictBound_2 (s + N)).le.trans hS1)
      exact_mod_cast this
    have hfacInProof : (0 : ℝ) ≤ finrank ℚ L' := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsS hfacInProof]
  · have hConeMemRange : ∀ α i, T.cone.eqn α i ∈ Set.range f := fun α => (hchart α).1
    choose n Δ' hn hNatAbsIdentity boundedDegree_143 hMatrixGt hspanImpl using fun α => (hchart α).2
    have hΔ : ∀ α, ∃ n : ℕ, n ≠ 0 ∧ T.cone.Δ α = n • Δ' α := fun α => ⟨n α, by
      obtain ⟨a, ha⟩ := hn α
      intro h0
      rw [h0] at ha
      exact (pow_ne_zero a (Nat.factorial_ne_zero s)) (Nat.eq_zero_of_zero_dvd ha), hNatAbsIdentity α⟩
    have hfh : ∀ j, ∃ d, (f j).IsWeightedHomogeneous T.cone.expBound d := fun j => (hf j).2.2
    have hqs : ∀ j, ∃ q : Polynomial (MvPolynomial T.cone.θ ℤ), q.Monic ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ Ideal.span (Set.range f) :=
      fun j => ⟨q j, hqm j, hMaximalIdealIdentity j⟩
    have heightLeFinrank := coneHspan T f Δ' hfh hqs hConeMemRange hΔ hMatrixGt hspanImpl hAevalIdentity_14 (fun j => (hf j).2.1) boundedDegree_143
      (fun j => ⟨q j, hqm j, coeffInProof_55 j, hMaximalIdealIdentity j⟩)
    have hk : arithmeticAbelianHeights_2 g ≤ (s + 2) ^ 2 := powBoundInProof_379 (by omega)
    have hsz' := hstInProof heightLeFinrank (N' := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d)
      ((Nat.pow_le_pow_right two_pos (by omega)).trans (Nat.le_add_right _ _))
    have coeffInProof_54 : finrank ℚ L' ≤ 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d := by
      rw [hfin]
      calc d * finrank L L' ≤ d * (s + 1) ^ s := Nat.mul_le_mul_left _ hlength
        _ = (s + 1) ^ s * d := Nat.mul_comm _ _
        _ ≤ _ := Nat.le_add_left _ _
    have hadj : IntermediateField.adjoin L (Set.range y') = ⊤ := by
      apply IntermediateField.lift_injective
      have h1 : Subtype.val '' Set.range y' = Set.range fun j => pointSubmodule (Sum.inr j) := by
        rw [← Set.range_comp]
        rfl
      rw [IntermediateField.lift_adjoin, h1]
      ext z
      rw [IntermediateField.lift, IntermediateField.mem_map]
      exact ⟨fun hz => ⟨⟨z, hz⟩, IntermediateField.mem_top, rfl⟩, fun ⟨w, _, hw⟩ => hw ▸ w.2⟩
    have hrel : ∀ P ∈ (coneInProof_27 T f Δ' hfh hqs hConeMemRange hΔ hMatrixGt hspanImpl).I,
        aeval ((coneInProof_27 T f Δ' hfh hqs hConeMemRange hΔ hMatrixGt hspanImpl).elimAlgebraMap (y ∘ T.hConeEquiv) y') P = 0 := by
      intro P hP
      have h2 : i' (aeval x P) = 0 := (hvalImpl P).trans (hxI P (hspanI hP))
      exact (map_eq_zero_iff i' i'.injective).mp h2
    have hdisc := logBoundCard _ _ _ hsz' coeffInProof_54 L L' le_rfl (y ∘ T.hConeEquiv) y' hadj hrel
    have hA := logNonneg L
    have hh := logHeight_nonneg (y ∘ T.hConeEquiv)
    have hBallMembership : (finrank L L' : ℝ) ≤ S := by
      have : finrank L L' ≤ S := hlength.trans ((Nat.le_mul_of_pos_right _ hd1Impl).trans hS2)
      exact_mod_cast this
    have finiteDimensionalInProof_43 : (arithmeticAbelianHeights_26 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) * d ≤ S := by
      exact_mod_cast frameInProof_2
    have hF : (arithmeticAbelianHeights_26 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) ≤ S := by
      have : arithmeticAbelianHeights_26 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) ≤ S :=
        (Nat.le_mul_of_pos_right _ hd1Impl).trans frameInProof_2
      exact_mod_cast this
    have e1 := mul_le_mul_of_nonneg_right hBallMembership hA
    have e2 := mul_le_mul_of_nonneg_right hF hh
    have e3Impl : (arithmeticAbelianHeights_26 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) : ℝ) *
        (logHeight (y ∘ T.hConeEquiv) + d) ≤ S * logHeight (y ∘ T.hConeEquiv) + S := by
      rw [mul_add]
      exact add_le_add e2 finiteDimensionalInProof_43
    calc _ ≤ _ := hdisc
      _ ≤ S * Real.log |(discr L : ℝ)| + (S * logHeight (y ∘ T.hConeEquiv) + S) := add_le_add e1 e3Impl
      _ = _ := by ring

end Arithmetic.AbelianHeights.ThetaNullHeight.LiftPositivityCondition_2

namespace Arithmetic.AbelianHeights.ThetaNullHeight

public theorem unfoldHgood_2 : LiftPositivityCondition_2 :=
  LiftPositivityCondition_2.unfoldHgood_3 LiftPositivityCondition_2.logHeightNonnegIsEmptyOrNonempty LiftPositivityCondition_2.leftNeZeroOfMulRightNeZeroOfMul

end Arithmetic.AbelianHeights.ThetaNullHeight
