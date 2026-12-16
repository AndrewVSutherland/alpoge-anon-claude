import P.FaltingsHeightBounds.GaussValuationResidues.MonotoneFactorialCondition
import P.FaltingsHeightBounds.ThetaUniformization.IntermediateFieldAlgebraicClosure

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.NumberFieldAbelianVarietyCondition_4

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Filter Topology ExplicitAbelianVarieties

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem dualIdentity (Ω : Matrix (Fin g) (Fin g) ℂ) (b : ZmultiplesCarrier (Fin g)) :
    ThetaCharacteristics.K.mapsToIdentity Ω (existsEncArr b) = Dual.mapsToIdentity Ω (Sum.elim b.1 b.2) := by
  rw [Dual.mapsToIdentity, fromCols_mulVec, one_mulVec, ThetaCharacteristics.K.mapsToIdentity]
  congr 2 <;> exact funext fun i => by simp [re, ofRealIdentity]

theorem addSubgroupMembership_43 {a : V (Fin g)} (h : a ∈ addSubgroupInProof g) : ThetaCharacteristics.K.mapsToIdentity Ω a ∈ addSubgroupInProof_3 Ω := by
  obtain ⟨l, rfl⟩ := addSubgroupIff.1 h
  exact ⟨Sum.elim l.1 l.2, (inlEqFromCols Ω (Sum.elim l.1 l.2)).symm⟩

theorem sumIdentity_88 {M : ℕ} (b : toLexInProof (Fin g) M) : ∃ r : ℚ, phaseInProof_2 b = ex r :=
  ⟨∑ i, ((b.1 i : ℕ) : ℚ) / M * (((b.2 i : ℕ) : ℚ) / M), by
    simp [phaseInProof_2, mvPolynomialEqAeval, ofRealIdentity, dotProduct]⟩

theorem expDistinct_5 (s : subringMvPolynomial Ω) (z : Fin g → ℂ) : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ b : toLexInProof (Fin g) 4,
    expInProof_2 4 Ω ((4 : ℂ) • z) b = κ * (phaseInProof_2 b * periodPair 4 Ω z b) := by
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  obtain ⟨a, rfl⟩ := P.surjective z
  obtain ⟨d, d₀, hd⟩ := dNeValuationIdentity (M := 4) s ((4 : ℝ) • a)
  refine ⟨d * ex (4 ^ 2 * (ofRealIdentity a.1 ⬝ᵥ ThetaCharacteristics.K.mapsToIdentity Ω a)), mul_ne_zero d₀ (SpanBoundArithmeticActionCondition.valueNeZero _), fun b => ?_⟩
  have v := congrFun (s.inlIdentityEqPow 4 a) b
  simp only [ThetaCharacteristics.K.inlIdentity, Pi.smul_apply, smul_eq_mul, Nat.cast_ofNat] at v
  rw [hP, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← smulFstSmulSndEq, hd, valuationIdentityEqIntermediate s, v]
  push_cast
  ring

theorem minpolyIdentityElim {e : AlgebraicNumbers →+* ℂ} {c : ℂ} {E : ℚ → AlgebraicNumbers} {θ : ZmultiplesCarrier (Fin g) → AlgebraicNumbers} (minpolyIdentity : AlgebraicNumbersMatrixIntermediate e Ω c E θ) {σ : RingAut ℂ}
    (h : ∀ x, σ (e x) = e x) (a : ZmultiplesCarrier (Fin g)) : RingAutCondition (periodPair 4 Ω) σ (ThetaCharacteristics.K.mapsToIdentity Ω (existsEncArr a)) (ThetaCharacteristics.K.mapsToIdentity Ω (existsEncArr a)) := by
  have c₀ : c ≠ 0 := (algebraicNumbersNeZero minpolyIdentity 0).elim fun _ => left_ne_zero_of_mul
  have val (b) : inlIdentity 4 Ω (existsEncArr a) b = c * e (subIffIdeal 4 E θ a b) := by
    rw [← RingAutSumUpdateOfMemTheory.intermediateFieldEqInlIdentity, ChartsAndUniformization.subIffIdeal, ChartsAndUniformization.subIffIdeal, map_mul, minpolyIdentity.ex, minpolyIdentity.polynomialMvPolynomial, mul_left_comm]
  refine smulApplySmulEqMul_5 minpolyIdentity.sg (d := σ c / c) fun b => ?_
  rw [val, map_mul, h]
  field_simp

theorem addSubgroupFourNeZero (s : subringMvPolynomial Ω) {σ : RingAut ℂ} {z w w' : Fin g → ℂ} (h : RingAutCondition (periodPair 4 Ω) σ z w)
    (hw : w - w' ∈ addSubgroupInProof_3 Ω) : RingAutCondition (periodPair 4 Ω) σ z w' := by
  obtain ⟨d, hd⟩ := h
  obtain ⟨c, hc⟩ := ((addSubgroupInProof_9 s (by decide) four_ne_zero).fibre w w').2 hw
  exact ⟨d * c, by rw [hd, hc, mul_smul]⟩

end Arithmetic.AbelianHeights.Dual.NumberFieldAbelianVarietyCondition_4

namespace Arithmetic.AbelianHeights.Dual

open ThetaCharacteristics.K AlgebraicNumberSetting AllData ComplexTori.T ChartsAndUniformization subgroupInProof_3 ThetaConstants ThetaConstants.repEqZero Matrix Filter Topology ExplicitAbelianVarieties NumberFieldAbelianVarietyCondition_4 AlgebraicGeometry

theorem expPoints : NumberFieldAbelianVarietyCondition_4 := by
  intro _ K M _ A ε g X π factorialBoundIdentity
  obtain ⟨j, t, hπ⟩ := factorialBoundIdentity.analyticAtGtPolynomial
  obtain ⟨U, existsSubalgebraIsAlgebraic, u', N, hx, hN, hjuImpl⟩ := t.exp
  have s := t.sg
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  let u : (Fin g → ℂ) →+ A.points ((algebraMap AlgebraicClosureCarrier ℂ).comp (algebraMap K AlgebraicClosureCarrier)) :=
    u'.comp N.mulVecLin.toAddMonoidHom
  have hu (a) : j a = u (P a) := by rw [hP]; exact hjuImpl a
  have hAsIdealIff (z) : u z = j (P.symm z) := by rw [hu, P.apply_symm_apply]
  obtain ⟨m, m₀, hm⟩ := t.ker.2
  let B : OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  have inj := AllData.injectiveInProof_3 B (i := algebraMap K AlgebraicNumbers) (algebraMap AlgebraicClosureCarrier ℂ) rfl
  refine ⟨m, u, Nat.pos_of_ne_zero m₀, ⟨fun z hz => ?_, ?_, fun O ⟨v⟩ => ?_, fun σ h z => ?_⟩, fun b => ?_⟩
  · rw [hAsIdealIff] at hz
    obtain ⟨l, hl⟩ := addSubgroupIff.1 (t.ker.1 hz)
    refine ⟨Sum.elim l.1 l.2, ?_⟩
    rw [← P.apply_symm_apply z, hl, hP]
    refine (inlEqFromCols X.Ω (Sum.elim l.1 l.2)).trans ?_
    simp [Dual.mapsToIdentity]
  · rintro z ⟨n, rfl⟩
    have e : P.symm (Dual.mapsToIdentity X.Ω fun j => (m : ℚ) * n j) = m • weierstrassPIdentity (n ∘ Sum.inl, n ∘ Sum.inr) :=
      P.injective (by
        rw [P.apply_symm_apply, map_nsmul, hP, inlEqFromCols, Dual.mapsToIdentity, ← Nat.cast_smul_eq_nsmul ℂ, ← mulVec_smul]
        congr 1
        funext i
        simp)
    rw [hAsIdealIff, e]
    exact hm _ (addSubgroupIff.2 ⟨_, rfl⟩)
  · have hx' : AbelianVariety.AbelianVarietyToOverOpensToOverData (A := A) existsSubalgebraIsAlgebraic u' := ⟨hx.1, hx.2, hx.3, hx.4⟩
    let T := (N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).toContinuousLinearEquiv
    have op : IsOpen {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := (hx'.subalgebraBall O 0).1
    have de : Dense {w | ⊤ ≤ (Additive.toMul (u' w)).left ⁻¹ᵁ O} := fun w =>
      mem_closure_iff_frequently.2 (topLeAdditive hx' ⟨v.1, v.2⟩ w)
    exact residual_of_dense_open (op.preimage T.continuous) (de.preimage T.isOpenMap)
  · let τ : RingAut ℂ := σ.toRingEquiv
    have h₁ : ∀ x : AlgebraicNumbers, τ (algebraMap AlgebraicClosureCarrier ℂ x) = algebraMap AlgebraicClosureCarrier ℂ x := fun x => σ.commutes x
    have hσ : ∀ x ∈ K, τ (algebraMap AlgebraicClosureCarrier ℂ x) = algebraMap AlgebraicClosureCarrier ℂ x := fun x _ => h₁ x
    have mulEqIsOfFinOrder (n : ℕ) (a a' : V (Fin g)) (n₀ : n ≠ 0) (q : j (n • a) = 0) (p : cjImpl B hσ (j a) = j a') :
        RingAutCondition (periodPair 4 X.Ω) τ (ThetaCharacteristics.K.mapsToIdentity X.Ω a) (ThetaCharacteristics.K.mapsToIdentity X.Ω a') := by
      rw [qIdentity_6 h₁ (isOfFinAddOrder_iff_nsmul_eq_zero.2
        ⟨n, Nat.pos_of_ne_zero n₀, by rw [← map_nsmul]; exact q⟩)] at p
      obtain ⟨a₀, rfl⟩ := PadicAlgClRingAutTheory.xIdentity_7 ((addSubgroupIff.1 (t.ker.1 q)).elim fun l q' =>
        ⟨n, l, n₀, (Nat.cast_smul_eq_nsmul ℝ n _).trans q'⟩)
      refine addSubgroupFourNeZero s (minpolyIdentityElim X.minpolyIdentity h₁ a₀) ?_
      rw [← hP, ← map_sub, hP]
      exact addSubgroupMembership_43 (t.ker.1 (by rw [AddMonoidHom.mem_ker, map_sub, p, sub_self]))
    obtain ⟨a', ha'⟩ := t.gEqInl (cjImpl B hσ (j (P.symm z)))
    refine ⟨P a', ?_, ?_⟩
    · rw [← hu, ha', hAsIdealIff]
      rfl
    · have prodEvalIdentity := idealKey (hσ := hσ) t mulEqIsOfFinOrder ha'.symm
      rw [← hP, P.apply_symm_apply] at prodEvalIdentity
      obtain ⟨d, hd⟩ := prodEvalIdentity
      obtain ⟨κ, infinitePlaceInProof, hκ⟩ := expDistinct_5 s z
      obtain ⟨κ', hHy_4, hκ'⟩ := expDistinct_5 s (P a')
      refine ⟨τ κ * d / κ', funext fun b => ?_⟩
      obtain ⟨r, hr⟩ := sumIdentity_88 b
      have fix : τ (phaseInProof_2 b) = phaseInProof_2 b := by rw [hr, ← X.minpolyIdentity.ex, h₁]
      have hb := congrFun hd b
      simp only [Pi.smul_apply, smul_eq_mul] at hb ⊢
      change τ (expInProof_2 4 X.Ω ((4 : ℂ) • z) b) = _
      rw [hκ, hκ', map_mul, map_mul, fix, hb]
      field_simp
  · rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← dualIdentity, ← hP, ← hu, ← hπ]
    exact ⟨fun k => inj (k.trans (map_zero _).symm), fun k => by rw [k]; exact map_zero _⟩

end Arithmetic.AbelianHeights.Dual
