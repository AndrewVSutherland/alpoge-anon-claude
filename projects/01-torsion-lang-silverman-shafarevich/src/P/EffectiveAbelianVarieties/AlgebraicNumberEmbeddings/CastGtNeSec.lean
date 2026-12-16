import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClEqOne
import P.EffectiveAbelianVarieties.QuasiPeriodicFunctions.LinearMap
import P.EffectiveAbelianVarieties.AnalyticCones.MatrixAdjSymConstrData
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.AddMonoidHomMk2
import P.EffectiveAbelianVarieties.AnalyticCones.ProdIdentity
import P.EffectiveAbelianVarieties.AnalyticCones.PadicAlgClIso

open AlgebraicNumberSetting AllData ComplexTori.T ThetaCharacteristics.K ChartsAndUniformization subgroupInProof_3 Matrix Module
noncomputable section
namespace ThetaConstants.repEqZero

variable {K M L : snocLast} [NumberField K] [NumberField M] [NumberField L] {A : OverSpecGrpGaloisData K} {e : AlgebraicNumbers →+* ℂ}
  {ε : ℚ → AlgebraicNumbers} {g l : ℕ} {X : Ab M e ε (Fin g)} {π : ZmultiplesCarrier (Fin g) →+ AllData.MatrixMvPolynomialMatrixZeroLocus A} {n ι : Type} [Fintype n]
  [DecidableEq n] [Fintype ι] {W : Matrix n n ℂ} {φ : ι → ZmultiplesCarrier n →ₗ[ℚ] ZmultiplesCarrier (Fin g)}

theorem subfieldInProof_2.castGtNeSec (z : subfieldInProof_2 X π W φ l) :
    ∃ c θ, AlgebraicNumbersMatrixIntermediate e W c ε θ ∧ ∀ γ : DualCondition K, KInProof ε π φ γ → ∀ N : ℕ, N ≠ 0 → ∃ U, ComplexTori.SubmoduleCondition_5 ε θ γ.1 N U ∧
      ∀ a, N • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → ∀ i, γ • π (φ i a) = π (φ i (U a)) := by
  classical
  have h := z.factorialBoundIdentity
  have s := z.sg
  have iso := z.iso
  obtain ⟨d₀, G, y2⟩ : ∃ (d : ℂ) (G : ZmultiplesCarrier n → AlgebraicNumbers), ∀ a, intermediateFieldInProof W (existsEncArr a) = d * e (G a) :=
    let ⟨_, _, d, _, _, k⟩ := iso.affineHeightLeAdd s X.minpolyIdentity
    ⟨d, _, k⟩
  obtain ⟨β, hβ⟩ := algebraicNumbersNeZero ⟨s, X.minpolyIdentity.ex, y2⟩ 0
  have b1Impl := NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem two_ne_zero β
  generalize natDegreeEqEval β = b at b1Impl hβ
  have g0Impl : G b ≠ 0 := fun z => hβ (by simp [algebraicNumbers_10, z])
  obtain ⟨c, θ, minpolyIdentity, hEMembership_2⟩ : ∃ c θ, AlgebraicNumbersMatrixIntermediate e W c ε θ ∧ θ b = 1 := ⟨d₀ * e (G b), fun a => G a / G b,
    ⟨s, X.minpolyIdentity.ex, fun a => by rw [y2, mul_assoc, ← map_mul, mul_div_cancel₀ _ g0Impl]⟩, div_self g0Impl⟩
  have c0 := left_ne_zero_of_mul (algebraicNumbersNeZero minpolyIdentity 0).choose_spec
  have t' : EvenSubmoduleCardZmultiplesData 2 ε θ := EvenSubmoduleCardZmultiplesData.keyMvPolynomial e.injective (RingHom.id _) c0 (by
    convert intermediateFieldGt_2 s two_ne_zero using 2
    exacts [minpolyIdentity.ex _, (minpolyIdentity.polynomialMvPolynomial _).symm])
  obtain ⟨R, r₁, r₂⟩ := prodIdentity_92 iso s X.minpolyIdentity.sg
  refine ⟨c, θ, minpolyIdentity, fun γ ⟨f, k, mvPolynomialInProof, hk⟩ N inlInr_2 => ?_⟩
  have : Countable AlgebraicNumbers := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ AlgebraicNumbers).trans (by simp))
  obtain ⟨σ, hσ⟩ := ThetaCharacteristics.K.algebraicNumbersIdentity_3 e (e.comp (γ.1 : AlgebraicNumbers →+* AlgebraicNumbers))
  replace hσ : ∀ x, σ (e x) = e (γ.1 x) := hσ
  obtain ⟨F, f₁, f₂, f₃⟩ := h.valuationSubringInProof_3 f
  have analyticAtInProof := iso.ne
  obtain ⟨J, hJImpl⟩ : ∃ J, J = 16 * l * N := ⟨_, rfl⟩
  obtain ⟨U, d, hU⟩ := f₃ (k * (l * J)) (by rw [hJImpl]; positivity)
  obtain ⟨U', pu, fx⟩ := hk _ U (dvd_mul_right _ _) fun a m => ⟨(hU a m).1, (hU a m).2.2⟩
  have lv : ∀ a, J • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → ∀ i, π ((k * (l * J)) • φ i a) = 0 := fun a m i => by
    rw [mul_smul, map_nsmul, mul_smul, ← map_nsmul (φ i),
      show π (l • φ i _) = 0 from z.up _ m i, smul_zero]
  have ul : ∀ a ∈ ChartsAndUniformization.submoduleInProof_19 _, U' a ∈ ChartsAndUniformization.submoduleInProof_19 _ := fun a m => by simpa using add_mem (fx a (nsmul_mem m 8)) m
  have mvPolynomialSubring := sumEqProd_9 t' (Finset.univ : Finset ι)
  have sg : ∀ a, J • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → ∀ a', J • a' ∈ ChartsAndUniformization.submoduleInProof_19 _ → γ.1 (ε (subIsSymm a a')) = ε (subIsSymm (U' a) (U' a')) :=
    fun a m a' m' => by
      rw [← iso.sum, ← iso.sum (U' a), mvPolynomialSubring, mvPolynomialSubring, map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [pu, pu, (hU _ (lv a m i)).2.2 _ (lv a' m' i)]
  obtain ⟨V', hV⟩ := existsBasisFunProd U'
  have m0 : 16 * l ≠ 0 := by positivity
  have := NeZero.mk m0
  have pderivGt : ∀ x, ∃ a ∈ ChartsAndUniformization.submoduleInProof_19 n, existsEncArr a = weierstrassPIdentity x := fun x =>
    (PadicAlgClRingAutTheory.xIdentity_7 (SpanBoundArithmeticActionCondition.isRatInProof_2 x)).imp fun a k => ⟨PadicAlgClRingAutTheory.submoduleIff_7.2 ⟨x, k⟩, k⟩
  have submoduleExpIdentity_5 : 16 * l ∣ J := hJImpl ▸ dvd_mul_right _ _
  obtain ⟨d', hd⟩ := DsImpl.sMemEval (σ := σ) (m := 16 * l) s s ⟨8 * l, by ring⟩ (r₂ _ X.minpolyIdentity.sg.differentiableAtGtTop).1
    (r₂ F f₁).1 (by
      obtain ⟨β, k⟩ := algebraicNumbersNeZero X.minpolyIdentity 0
      obtain ⟨a, ha⟩ := z.gEqInl fun _ => natDegreeEqEval β
      refine Function.ne_iff.2 ⟨existsEncArr a, Finset.prod_ne_zero_iff.2 fun i _ => ?_⟩
      rw [r₁, ha, X.minpolyIdentity.polynomialMvPolynomial]
      intro o
      refine k ?_
      rw [algebraicNumbers_10, map_mul, mul_left_comm, zero_add, o, mul_zero])
    (fun x => by
      obtain ⟨a, m, q⟩ := pderivGt x
      rw [← q, ← subgroupEq]
      refine (r₂ _ X.minpolyIdentity.sg.differentiableAtGtTop).2 _ fun i => ?_
      obtain ⟨y, p⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 (nsmul_mem (iso.den i a m) 8)
      rw [map_nsmul, show 16 * l = 2 * (8 * l) by ring, mul_smul, subgroupEq, mul_smul, p]
      exact intermediateFieldIdentity_16 X.minpolyIdentity.sg y)
    (fun x => by
      obtain ⟨a, m, q⟩ := pderivGt x
      rw [← q, ← subgroupEq]
      refine (r₂ F f₁).2 _ fun i => ?_
      rw [map_nsmul, mul_smul]
      exact f₂ _ (z.up a m i))
    V'.toLinearMap (((ChartsAndUniformization.submoduleInProof_19 _).comap (nsmulAddMonoidHom J)).map addMonoidHomMk_4.toAddMonoidHom)
    (c := ∏ _i : ι, σ X.c * d)
    (fun x => by
      obtain ⟨a, m, q⟩ := pderivGt x
      obtain ⟨a, rfl⟩ := aIdentity_19 two_ne_zero a
      obtain ⟨y, p⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 (fx a (NatCastPosMemZmultiplesIffTheory.up (by decide) m))
      refine ⟨y, ?_⟩
      rw [SpanBoundArithmeticActionCondition.addIdentity_8, SpanBoundArithmeticActionCondition.symEq, ← p, ← q, Int.cast_ofNat, ← Nat.cast_ofNat (R := ℝ), ← subgroupEq,
        ← addIdentity_71, smul_sub, add_sub_cancel, ← map_nsmul]
      exact hV _)
    (fun x x' p => by
      obtain ⟨a, m, q⟩ := pderivGt x
      obtain ⟨a', m', q'⟩ := pderivGt x'
      obtain ⟨a, rfl⟩ := aIdentity_19 m0 a
      rw [← q, ← q', ← subgroupEq] at p
      obtain rfl : U' a = a' := nsmul_right_injective m0
        ((map_nsmul U' _ _).symm.trans (PadicAlgClRingAutTheory.injectiveInProof_20 ((hV _).symm.trans p)))
      obtain ⟨y, o⟩ := PadicAlgClRingAutTheory.submoduleIff_7.1 (aMemSubmodule_3 (a := a) fun w n => by
        obtain ⟨j, hj⟩ := NatCastPosMemZmultiplesIffTheory.zIdentity_10 m' (ul w n)
        have u := congrArg (fun t => t * t) (sg a (NatCastPosMemZmultiplesIffTheory.up submoduleExpIdentity_5 m) w (nsmul_mem n _))
        beta_reduce at u
        rw [← map_mul, ← t'.add, ← t'.add, hj, ← two_mul (j : ℚ), AddSubAssocZsmulOneTheory.mulEqOne_22 t', map_eq_one_iff _
          γ.1.injective] at u
        obtain ⟨i, hi⟩ := rEqK (r := (subIsSymm a w : ℚ)) (by
          rw [← map_one e, ← u, minpolyIdentity.ex]
          push_cast
          rw [two_mul])
        exact ⟨i, by exact_mod_cast hi⟩)
      exact ⟨y, by rw [← q, subgroupEq, o]⟩)
    (by
      rintro _ ⟨a, m, rfl⟩
      change σ (∏ i, intermediateFieldInProof X.Ω (R i (existsEncArr a))) = _ * ∏ i, F (R i (V' (existsEncArr a)))
      rw [hV, map_prod, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [r₁, r₁, X.minpolyIdentity.polynomialMvPolynomial, map_mul, hσ, (hU _ (lv a m i)).2.1, pu, mul_assoc])
    (by
      rintro _ ⟨a, m, rfl⟩ _ ⟨a', m', rfl⟩
      change σ (ex (sym (existsEncArr a) (existsEncArr a'))) = ex (sym (V' (existsEncArr a)) (V' (existsEncArr a')))
      rw [hV, hV, symIdentity_11, symIdentity_11, Complex.ofReal_ratCast, Complex.ofReal_ratCast, ← minpolyIdentity.ex, ← minpolyIdentity.ex,
        hσ, sg a m a' m'])
    (fun x => (pderivGt x).imp fun a k => ⟨nsmul_mem k.1 J, k.2⟩)
    fun β => ⟨natDegreeEqEval β, NatCastPosMemZmultiplesIffTheory.up submoduleExpIdentity_5 (NatCastPosMemZmultiplesIffTheory.castNeZeroFieldSimpMem m0 β), subgroupEq_2 β⟩
  have key : ∀ a, J • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → σ c * e (γ.1 (θ a)) = d' * c * e (θ (U' a)) := fun a m => by
    have : σ (intermediateFieldInProof W (existsEncArr a)) = d' * intermediateFieldInProof W (V' (existsEncArr a)) := hd _ ⟨a, m, rfl⟩
    rwa [hV, minpolyIdentity.polynomialMvPolynomial, minpolyIdentity.polynomialMvPolynomial, map_mul, hσ, ← mul_assoc] at this
  have mvPolynomialInProof := key b (NatCastPosMemZmultiplesIffTheory.up (Dvd.dvd.trans ⟨8 * l, by ring⟩ submoduleExpIdentity_5) b1Impl)
  obtain ⟨w, w1Impl, w2Impl, submoduleExpSym⟩ := addIdentity_110 t' two_ne_zero fx b1Impl
  rw [w2Impl, t'.mapsToIdentity b w w1Impl, submoduleExpSym, hEMembership_2, one_mul, map_one, map_one, mul_one, mul_one] at mvPolynomialInProof
  have up : ∀ {a : ZmultiplesCarrier n}, N • a ∈ ChartsAndUniformization.submoduleInProof_19 _ → J • a ∈ ChartsAndUniformization.submoduleInProof_19 _ := NatCastPosMemZmultiplesIffTheory.up (hJImpl ▸ dvd_mul_left _ _)
  refine ⟨U', ⟨ul, fun a m => ⟨e.injective (mul_left_cancel₀ ((_root_.map_ne_zero σ).2 c0) ?_),
    fun a' m' => sg a (up m) a' (up m')⟩⟩, fun a m i => (hU _ (lv a (up m) i)).1.trans
      (congrArg π (pu i a).symm)⟩
  rw [key a (up m), mvPolynomialInProof]

end ThetaConstants.repEqZero

end
