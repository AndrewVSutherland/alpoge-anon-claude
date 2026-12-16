import P.EffectiveAbelianVarieties.SectionEvaluation.MvPolynomialCardCondition
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.Lift
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AckBound
import P.EffectiveAbelianVarieties.ProjectiveThetaEmbeddings.AckAckPos
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P.ValuationSubmonoidCondition
open Module NumberField
open Arithmetic.AbelianHeights (AbelianVariety TopFormModel)

theorem spanBound (he : CanonicalHeights.supportMonomial_2) (hk : CanonicalHeights.YPairCondition) : SubringSubmoduleCondition_2 fun {g} _ W ε θ => ∀ (R : ℕ) (H : ℝ), mvPolynomialWittVector_2 (ChartsAndUniformization.subIffIdeal 4 ε θ) H → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : ThetaCharacteristics.K.toLexInProof (Fin g) R → L), ExplicitAbelianVarieties.IdealSpanCondition i y (ExplicitAbelianVarieties.intermediateFieldInProof_3 R W) → Height.logHeight y ≤ finrank ℚ L * H := by
  intro g e W c ε θ minpolyIdentity R H jt L _ _ i y hy
  obtain ⟨κ, padicAlgCl_21, hy⟩ := hy
  obtain ⟨j, hj⟩ := hGt_28.intermediateFieldInProof_36 e i
  have wittVectorIdentity : ∀ b : ThetaCharacteristics.K.toLexInProof (Fin g) R, ThetaCharacteristics.K.mvPolynomialEqAeval b = ChartsAndUniformization.existsEncArr (ChartsAndUniformization.natDegreeEqEval b) := fun b =>
    Prod.ext (funext fun i => by simp [ThetaCharacteristics.K.mvPolynomialEqAeval, ChartsAndUniformization.existsEncArr, ChartsAndUniformization.natDegreeEqEval]) (funext fun i => by simp [ThetaCharacteristics.K.mvPolynomialEqAeval, ChartsAndUniformization.existsEncArr, ChartsAndUniformization.natDegreeEqEval])
  have eq : ∀ b, κ * i (y b) = ThetaCharacteristics.K.intermediateFieldInProof W (ThetaCharacteristics.K.mvPolynomialEqAeval b) := fun b => (congrFun hy b).symm
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin (ThetaCharacteristics.K.toLexInProof (Fin g) R)
  have val : ∀ b, ChartsAndUniformization.subIffIdeal 4 ε θ ((1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval (σ.symm (σ b))) 0 = 1 * θ (ChartsAndUniformization.natDegreeEqEval b) := fun b => by
    have p0 : ChartsAndUniformization.natDegreeEqEval (0 : ThetaCharacteristics.K.toLexInProof (Fin g) 4) = 0 := Prod.ext (funext fun i => by simp [ChartsAndUniformization.natDegreeEqEval]) (funext fun i => by simp [ChartsAndUniformization.natDegreeEqEval])
    have e0 : ε 0 = 1 := e.injective (by rw [minpolyIdentity.ex]; simp [ThetaCharacteristics.K.ex])
    have e1 : (4 : ℕ) • (1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval b = ChartsAndUniformization.natDegreeEqEval b := by
      rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num
    have e2 : ChartsAndUniformization.subIsSymm 0 (ChartsAndUniformization.natDegreeEqEval b) = 0 := by simp [ChartsAndUniformization.subIsSymm]
    rw [σ.symm_apply_apply, ChartsAndUniformization.subIffIdeal, p0, e1, add_zero, e2, e0]
  have hz : CanonicalHeights.ht (fun b : ThetaCharacteristics.K.toLexInProof (Fin g) R => θ (ChartsAndUniformization.natDegreeEqEval b)) ≤ H :=
    ((hk (Fin n × ThetaCharacteristics.K.toLexInProof (Fin g) 4) _ (fun p => ChartsAndUniformization.subIffIdeal 4 ε θ ((1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval (σ.symm p.1)) p.2) fun b => θ (ChartsAndUniformization.natDegreeEqEval b)).2.2.2.2.2.1
      fun b => .inr ⟨(σ b, 0), 1, isOfFinOrder_iff_pow_eq_one.2 ⟨1, one_pos, one_pow 1⟩,
        (one_mul _).symm.trans ((val b).symm.trans (one_mul _).symm)⟩).trans (jt n fun k => (1 / 4 : ℚ) • ChartsAndUniformization.natDegreeEqEval (σ.symm k))
  have hy' : CanonicalHeights.ht (j ∘ y) ≤ H := by
    rcases hGt_28.evalIffAeval e (y := j ∘ y) (z := fun b => θ (ChartsAndUniformization.natDegreeEqEval b)) (c := c) padicAlgCl_21
      (fun b => by rw [Function.comp_apply, hj, eq, wittVectorIdentity, minpolyIdentity.polynomialMvPolynomial]; try ring) with q | q
    · exact ((hk _ _ (fun b : ThetaCharacteristics.K.toLexInProof (Fin g) R => θ (ChartsAndUniformization.natDegreeEqEval b)) (j ∘ y)).2.2.2.2.2.1 fun b => .inl (congrFun q b)).trans hz
    · exact ((hk _ _ (j ∘ y) (j ∘ y)).2.1 _ q).trans_le hz
  rw [he _ L j y] at hy'
  exact (div_le_iff₀' (Nat.cast_pos.2 finrank_pos)).1 hy'

theorem mono {K : Ground} [NumberField K] {A : AbelianVariety K} {ω : TopFormModel K A.functionField A.dim} {H H' : ℝ} (l : H ≤ H')
    (h : Arithmetic.AbelianHeights.RelativeForm.HeightBelowInProof K A ω H) : Arithmetic.AbelianHeights.RelativeForm.HeightBelowInProof K A ω H' :=
  ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩, fun 𝒩 n => (h.2 𝒩 n).imp fun _ q => ⟨q.1, q.2.1, q.2.2.trans l⟩⟩

end CanonicalHeights.P.ValuationSubmonoidCondition

open Module NumberField CanonicalHeights.P.ValuationSubmonoidCondition in
theorem CanonicalHeights.P.rel (canonicalHeights_40 : CanonicalHeights.ElimInrDimCondition) (canonicalHeights_42 : CanonicalHeights.GroundNumberFieldCondition_17) (canonicalHeights_17 : CanonicalHeights.LogFinrankCondition) (evalEqFderiv : CanonicalHeights.SubringCharZeroCondition) (canonicalHeights_29 : CanonicalHeights.DimGeneratesCondition) (supportLeLog : CanonicalHeights.DimGeneratesCondition_2) (canonicalHeights_30 : CanonicalHeights.DimTopFormModelCondition) (can : CanonicalHeights.HeightCanonCondition)
    (reg : CanonicalHeights.IsOfFinAddOrderLinearIndependent) (canonicalHeights_32 : CanonicalHeights.GroundAbelianVarietyCondition_3) (canonicalHeights_6 : CanonicalHeights.FactorialAckCondition) (canonicalHeights_23 : CanonicalHeights.AckCondition_3) (he : CanonicalHeights.supportMonomial_2) (hk : CanonicalHeights.YPairCondition) (pts : CanonicalHeights.FamIsAlgClosedCondition) (derivationEqTop : CanonicalHeights.AlgebraicNumbersIsAlgebraicCondition)
    (fd : ExplicitAbelianVarieties.RelativeFormImpl.ValuationIdentityCondition_2) : CanonicalHeights.MvPolynomialCardCondition := by
  intro completionIdentity_16 completionIdentity K _ A m c g0Impl
  obtain ⟨s, z, z1Impl, z2Impl, powMemAddSubmonoid⟩ := canonicalHeights_40 K A m c
  have := s.fd.1
  have : NumberField s.k := ⟨⟩
  have d0 : 0 < finrank ℚ K := finrank_pos
  have gp := Nat.pos_of_ne_zero g0Impl
  have M0 : 0 < mvPolynomialInProof_3 (8 * A.dim) := Nat.mul_pos four_pos (Nat.factorial_pos _)
  obtain ⟨⟨f, free⟩, dep⟩ := @fd s.e.toAlgebra _ _ s.k _ z z2Impl M0.ne' dvd_rfl
  obtain ⟨n, n0, ln, law, aevalNeEval⟩ := @canonicalHeights_17 s.e.toAlgebra _ _ s.k _ z z2Impl M0.ne' dvd_rfl f free
  have rep := z.addSubgroupInProof_4
  rw [z1Impl] at free dep law aevalNeEval rep
  obtain ⟨comapIffValuation⟩ := evalEqFderiv K A m c s f n n0 free dep law aevalNeEval
  obtain ⟨-, T, _, x, τ, ρ, pt⟩ := pts _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity
  obtain ⟨Z, y1Impl, y2, hRLeY, maxInProof, ofRealInv, hAddEqCastAdd, hMulEqCastMul, hPowEqPowMul_4, hAevalIdentityEqMinpolyIdentity_2⟩ := contDiffAtEqFderiv_2 canonicalHeights_6.1 canonicalHeights_6.2.1 canonicalHeights_6.2.2.1 canonicalHeights_6.2.2.2.2.1 gp d0 s.fd.2
    (derivationEqTop K A m c s T x τ ρ pt g0Impl).le.1 (notInPrime.ackBound_6 A.dim) ((canonicalHeights_23 A.dim).1 gp).2.1 ((canonicalHeights_23 A.dim).2 _ d0)
  have last : ∀ t : ℝ, GeneratesInProof {P | c.canonInProof P ≤ t} → Poly.Over A (((2 * finrank ℚ K) ^ ack 32 A.dim : ℕ) * t) := fun t G => by
    obtain ⟨a1, J⟩ := canonicalHeights_29 K A m c s g0Impl t G
    rw [show (2 * finrank ℚ K : ℝ) ^ ack 11 A.dim = ((2 * finrank ℚ K) ^ ack 11 A.dim : ℕ) by push_cast; rfl] at a1 J
    have t0 : 0 ≤ t := le_of_not_gt fun h =>
      absurd (a1.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h.le)) (not_le.2 one_pos)
    obtain ⟨S, g1, g2⟩ := supportLeLog K A m c s g0Impl t _ t0 G J
    have valuationIdentity_7 : ∀ w : IsDedekindDomain.HeightOneSpectrum (𝓞 K), 0 < Ideal.absNorm w.asIdeal := fun w =>
      Nat.pos_of_ne_zero fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have supportEqUpdate := canonicalHeights_42 K s.k (mvPolynomialInProof_3 (8 * A.dim) * ∏ w ∈ S, Ideal.absNorm w.asIdeal) s.le (Nat.mul_pos M0 (Finset.prod_pos fun w _ => valuationIdentity_7 w))
      fun w γ hw hγ ⟨p, hp, e, h1, h2⟩ => by
        obtain ⟨v, v1, v2, v3⟩ := notInPrime.mvPolynomialIffValuation e
        have hAsIdealIdentity : w ∉ S := fun q => hw (w.asIdeal.mem_of_dvd (Nat.cast_dvd_cast
          ((Finset.dvd_prod_of_mem (fun w : IsDedekindDomain.HeightOneSpectrum (𝓞 K) => Ideal.absNorm w.asIdeal) q).mul_left _))
          (Ideal.absNorm_mem _))
        have nd : ∀ n : ℕ, (n : 𝓞 K) ∉ w.asIdeal → ¬ p ∣ n := fun n a d => a ((h1 _).2 (by simpa using (v3 n).1 d))
        have totalDegreeIffEval : ∀ n : ℕ, ¬ p ∣ n → (n : 𝓞 K) ∉ w.asIdeal := fun n a q => by
          have q1Impl : ‖e n‖ < 1 := by simpa using (h1 _).1 q
          rw [← v2, (v3 n).2 a] at q1Impl
          exact lt_irrefl _ q1Impl
        exact powMemAddSubmonoid (overSpec le_rfl (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) hγ)) p hp.out (fun q => nd _ hw (q.mul_right _))
          (fun n P a b => g1 w hAsIdealIdentity γ hγ ⟨p, hp, e, h1, h2⟩ n P (totalDegreeIffEval n a) b) fun n ζ a b =>
            castZeroMapZeroEq v v1 ((v3 n).2 a) (η := γ ζ) b (by rw [← map_pow, b, map_one]) fun q => by
              rw [v2] at q ⊢
              exact h2 ζ q
    refine ⟨a1.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.pow_le_pow_right (Nat.mul_pos two_pos d0)
      (ack_mono_left A.dim (by norm_num : 11 ≤ 32)))) t0), fun ω r => mono ?_
        (@completionIdentity_16 s.e.toAlgebra K s.k _ _ A _ _ _ _ _ _ n comapIffValuation g0Impl ω _ r (canonicalHeights_30 K A m c s g0Impl _ J ω r))⟩
    exact fin y1Impl y2 hRLeY maxInProof ofRealInv hAddEqCastAdd hMulEqCastMul hPowEqPowMul_4 hAevalIdentityEqMinpolyIdentity_2 t0 a1 g2 (logBound_184 S (fun w => Ideal.absNorm w.asIdeal) valuationIdentity_7 M0) supportEqUpdate
      (spanBound he hk _ s.e s.W s.κ s.ε s.θ s.minpolyIdentity _ _ J s.k z.i z.y rep) ln
  refine ⟨fun P G => last _ (canonicalHeights_32 K A _ _ 1 one_ne_zero (fun P' h => ?_) G), last, fun r P l G => ?_⟩
  · rw [one_smul, Set.mem_singleton_iff.1 h]
    exact AddSubgroup.subset_closure (le_refl (c.canonInProof P))
  · obtain ⟨-, t, N, inlInr_2, b, h⟩ := reg _ c.canonInProof _ r P (can K A m c s).1.2 (Nat.pow_pos (Nat.mul_pos two_pos d0)) (completionIdentity K A m c).1 l
    obtain ⟨oneMemPow, powBoundInProof⟩ := last t (canonicalHeights_32 K A _ _ N inlInr_2 (by
      rintro _ ⟨i, rfl⟩
      exact h i) G)
    exact ⟨oneMemPow.trans b, fun ω q => mono b (powBoundInProof ω q)⟩
