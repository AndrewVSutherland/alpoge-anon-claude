import P.IntegralShimuraModels.HeckeFrobenius.ToSubringConstantCoeff
set_option autoImplicit false
noncomputable section
namespace PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
open MvPowerSeries PureShimura.GradedRingModels PureShimura.IntegralExpansions PureShimura.distLeAdd.T
open PureShimura.GradedRingModels.subgroupInProof hiding X ext

theorem instIntermediateFieldDist (ge : SubfieldSubringCondition) (polynomialMvPolynomial : CardConditionSpanBoundCondition) (constantCoeffEqAdd : GeneralTypeIsAlgebraicCondition) (ijImpl : ValuationSubringAevalCondition) : MatrixSubringCondition_4 := by
  intro T m V p G Δ x I τ K k H
  have key : ∀ F ∈ m.A V ⊤, AevalNormCondition V Δ x F → ∀ η ∈ Δ, ∀ t : ℂˣ, V.valuation t.1 = 1 → ∀ τ', OverValuationCondition m V (t • η • x) I τ' →
      ∀ b, V.valuation (coeff (.single b 1) (τ' F)) < 1 := fun F a h η u t v τ' k' b => by
    have v' : V.valuation t⁻¹.1 = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, v, inv_one]
    obtain ⟨σ, s1, s2⟩ := submoduleMemSubring k'.2.2.1
    rw [← gamEqF F, Polynomial.eval_eq_sum_range, map_sum, map_sum]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    have h' : AevalNormCondition V Δ x ((T.gam F).coeff j) := fun g o s r => by
      have := sumEqSubmodule (V := V) (P := (T.gam F).map (T.ev (s • g • x) : T.R →+* ℂ)) (fun j => by
        rw [Polynomial.coeff_map]; exact m.vMembership (fixedFieldMemIcc K k.1 o r).1 _ (m.gamMemTop a j)) (fun s' r' => by
        rw [Polynomial.eval_map, gamIdentity_3, ← mul_smul]; exact h g o _ (by rw [Units.val_mul, map_mul, r, r', one_mul])) j
      rwa [Polynomial.coeff_map] at this
    have := (valuationStrictBound constantCoeffEqAdd G k (σ.comp (T.ρ η : T.R →ₐ[AlgebraicNumbersImpl] T.R)) (fun f => (s1 _).trans (T.algebraicNumbersIdentity ..)) (fun b => (s2 1 _ (matrixInProof_130 (m.z1Impl _))).symm ▸
      (coeffIff_12 (S := V.toSubring)).1 (mul_mem (coeffIff_12.2 ((K η u).2 _ _ _ k' _)) (mapCMem (pow_mem ((V.valuation_le_one_iff _).1 v'.le) _))))
      _).2 (H j _ (((K _ (inv_mem u)).1.1 _).2 (m.topBound bot_le (m.gamMemTop a j))) (matrixInProof_130 (matrixGam F j)) (fun y I τ c =>
        subringInProof_251 (τ.comp (T.ρ η⁻¹ : T.R →ₐ[AlgebraicNumbersImpl] T.R)) ((K _ (inv_mem u)).2 y I τ c) (m.gamMemTop a j)) (mulSmulMulMem h' (inv_mem u))) b
    change V.valuation (coeff _ (σ (T.ρ η _))) < 1 at this
    rwa [fIdentity_3, s2 j _ (matrixGam F j), coeff_mul_C, map_mul, map_pow, v', one_pow, mul_one, ← mul_one ((T.gam F).coeff j),
      ← one_pow j (M := T.R)] at this
  obtain ⟨c, hc, u⟩ := k.2.1
  obtain ⟨Θ, hΘ⟩ := polynomialMvPolynomial T m V p G c hc I fun e => by simp [e] at u
  let S := {s : Δ × ℂˣ // V.valuation s.2.1 = 1 ∧ V.valuation (T.ev (s.2 • s.1.1 • x) (prodMemF m c I)) = 1}
  choose P p1 p2 p3Impl using fun s : S => cenImpl (fixedFieldMemIcc K k.1 s.1.1.2 s.2.1)
  obtain ⟨L, _, χ, c1, c2⟩ := valueEqZero_99 G.1 (fun b => onePointSubfield m V (I b)) (I := ⨅ s, P s) (Ideal.mem_iInf.2 fun s => (p3Impl s _).2 (by
      obtain ⟨_, _, _, _, -, g⟩ := G
      simpa using g.existsMvPolynomialTotalDegree.1))
    (ne_top_of_le_ne_top (p1 ⟨(1, 1), by simp, by simpa using u⟩).ne_top (iInf_le _ _))
    (fun a h => Ideal.mem_iInf.2 fun s => (p1 s).mem_of_pow_mem _ (Ideal.mem_iInf.1 h s)) fun i Q h => Ideal.mem_iInf.2 fun s => by
      obtain ⟨τ', t, -⟩ := hΘ.ev (s.1.2 • s.1.1.1 • x) fun e => by simpa [e] using s.2.2
      have k' : OverValuationCondition m V _ I τ' := ⟨fixedFieldMemIcc K k.1 s.1.1.2 s.2.1, ⟨c, hc, s.2.2⟩, t⟩
      have := key _ (mul_mem (topMembership_3 G c I) (MvPolynomial.aeval (fun b => onePointSubfield m V (I b)) Q).2) (fun g o s r => by
        have a := m.vMembership (fixedFieldMemIcc K k.1 o r).1 _ (topMembership_3 G c I)
        rw [map_mul]
        by_cases e : V.valuation (T.ev (s • g • x) (prodMemF m c I)) < 1
        · exact submatrixIdentity_9 V e (m.vMembership (fixedFieldMemIcc K k.1 o r).1 _ (Subtype.prop _))
        · exact submatrixIdentity_14 V a ((p3Impl ⟨(⟨g, o⟩, s), r, (valuationIffCoeff V a).2 e⟩ _).1 (Ideal.mem_iInf.1 h _))) _ s.1.1.2 _ s.2.1 τ' k' i
      rw [map_mul, coeffEqConstantCoeff_4, t.1, t.1] at this
      have := V.valuation.map_sub_lt this (submatrixIdentity_14 V (((ijImpl T m V p G _).2 I τ' k' ⟨_, topMembership_3 G c I⟩).1 (.single i 1))
        ((p3Impl s _).1 (Ideal.mem_iInf.1 h s)))
      rw [add_sub_cancel_right, map_mul, s.2.2, one_mul] at this
      refine (p3Impl s _).2 ((congrArg _ ?_).trans_lt this)
      rw [← t.1]
      exact (coeffEqConstantCoeff_7 ((τ' : T.R →+* matrixInProof_9 T ℂ).comp (m.A V ⊤).subtype) (y := fun b => onePointSubfield m V (I b)) t.2 i Q).symm
  exact fun a h => ge T m V p G L χ _ I (fun _ => rfl) (fun a h => c1 a (le_iInf p2 h)) c2 a
    (c1 a (Ideal.mem_iInf.2 fun s => (p3Impl s _).2 (h _ s.1.1.2 _ s.2.1)))

end PureShimura.HeckeFrobenius.ValuationMapSumLtTheory
