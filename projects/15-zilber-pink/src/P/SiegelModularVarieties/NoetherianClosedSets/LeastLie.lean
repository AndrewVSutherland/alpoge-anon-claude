import P.MumfordTateHeights.EffectiveLieBounds.ToRSubMemIffLeft

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixTopCondition
open Matrix Complex SiegelModularVarieties OptimalSubvarieties.PolynomialBounds Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {𝔩 : Lie (g + r)} {𝔥 : Lie g} {B : Submodule ℚ (subringInProof_9 g r ℚ)} {L : Sub r} {T T' : Pt (g + r)}
variable (l1 : coefficientNormImpl) (m1 : SubringSubalgebraCondition) (modelInProof : DetMatrixCondition) (hT : T ∈ detEqUniv g r)
include l1 m1 modelInProof hT

theorem minpolyIdentityIdentity (powerSeriesCardLe : IsSymmMatrixCondition) (hd : TwoFamGenSymData 𝔩 𝔥 B L) (hn : SubSubmoduleCondition 𝔩 T) :
    2 * minpolyIdentity 𝔩 T = 2 * SiegelModularVarieties.minpolyIdentity 𝔥 (rankLeMinpoly T) + finrank ℚ B + 2 * finrank ℚ L := by
  have h := inlInr_107 l1 m1 modelInProof hT hd hn
  have ge := mulIdentity_219 (modelInProof g r T hT).1
  obtain ⟨j2Impl, hImLm, -⟩ := (l1 g).1 (rankLeMinpoly T) hT.2
  have analyticAtGtPolynomial : ∀ a, a ∈ normLeSingle (rankLeMinpoly T) ↔ ofRealIdentity (rankLeMinpoly T) * a + a * ofRealIdentity (rankLeMinpoly T) = 0 := fun a => .rfl
  have analyticAtGt_6 : ∀ a, ofRealIdentity (rankLeMinpoly T) * a - a * ofRealIdentity (rankLeMinpoly T) ∈ normLeSingle (rankLeMinpoly T) := fun a => (analyticAtGtPolynomial _).2 (by
    rw [mul_sub, sub_mul, ← mul_assoc, j2Impl, mul_assoc a, j2Impl]; noncomm_ring)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (↥(submoduleInProof_2 𝔥 ⊓ normLeSingle (rankLeMinpoly T)) × submoduleMatrix_6 ℝ B × submoduleMatrix_6 ℂ L) →ₗ[ℝ] Pt (g + r),
      ∀ x, Φ x = laurentPolynomial T (analyticAtIdentity 0 (matrixInProof_12 x.1.1) (matrixInProof_12 x.2.1.1) x.2.2.1) :=
    ⟨⟨⟨fun x => laurentPolynomial T (analyticAtIdentity 0 (matrixInProof_12 x.1.1) (matrixInProof_12 x.2.1.1) x.2.2.1), fun x y => by
      rw [← map_add, addIdentity_33 _ _ _ _ _ _ _ _ m1, add_zero]; congr 2 <;> ext <;> simp [matrixInProof_12]⟩, fun t x => by
      rw [RingHom.id_apply, ← Complex.coe_smul, ← map_smul, mulIdentity_42 _ _ _ _ _ m1, mul_zero]
      refine congrArg (laurentPolynomial T) ?_
      congr 1 <;> ext <;> simp [matrixInProof_12]⟩, fun _ => rfl⟩
  have inj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).2 fun ⟨⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩⟩ e => by
    have e1 := (ge _).2 ((hΦ _).symm.trans e)
    have mulBoundInProof := submoduleIffLinearMap h.1.2.1 a1
    obtain rfl : a = 0 := by
      obtain ⟨X, Y, e2⟩ := matrixIdentity_792 l1 m1 modelInProof hT 0 mulBoundInProof (matrixInProof_12 b) S
      obtain ⟨X', Y', e3Impl⟩ := matrixIdentity_792 l1 m1 modelInProof hT 0 (transposeSubTransposeMul hImLm mulBoundInProof) X Y
      rw [e2, e3Impl, mulIdentity_42 _ _ _ _ _ m1, bIdentity_2 _ _ _ _ _ _ _ _ m1] at e1
      have e4 : ofRealIdentity (rankLeMinpoly T) * a - a * ofRealIdentity (rankLeMinpoly T) = 0 := by
        ext i j
        simpa [matrixInProof_12, -ofReal_sub, -Matrix.sub_apply] using congrArg (fun M => (M i j).im) e1.2.1
      have e5 : (2 : ℝ) • (ofRealIdentity (rankLeMinpoly T) * (ofRealIdentity (rankLeMinpoly T) * a)) = 0 := by
        rw [two_smul, ← mul_add, ← mul_zero (ofRealIdentity (rankLeMinpoly T)), ← (analyticAtGtPolynomial a).1 a2, ← sub_eq_zero.1 e4]
      simpa [← mul_assoc, j2Impl] using e5
    have k : ∀ (b : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ), ⁅grImpl T, analyticAtIdentity 0 0 b S⁆ = analyticAtIdentity 0 0 (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T)) * b - I • b)
        (bkImpl (I • matrixInProof_12 (morGt T) - matrixInProof_12 (ofRealIdentity (rankLeMinpoly T) * morGt T)) b - (2 * I) • S) := fun b S => by
      rw [(modelInProof g r T hT).2.2.1, mulEqAdd_4 _ _ _ _ _ _ m1 (a := matrixInProof_12 _) (mapMatrixIdentity_5 ofRealHom hImLm) filterUpwardsEventuallyGeAtTopGt]; simp
    simp only [matrixEqZero_78, k, mulIdentity_42 _ _ _ _ _ m1, bIdentity_2 _ _ _ _ _ _ _ _ m1] at e1
    obtain rfl : b = 0 := by
      have e2 := e1.2.2.1
      rw [Matrix.mul_sub, Matrix.mul_smul, ← matrixIdentity_25, ← matrixIdentity_25, ← Matrix.mul_assoc, j2Impl] at e2
      ext i j
      have := congrArg (fun M => (M i j).re) e2
      simp [matrixInProof_12] at this
      show b i j = 0
      linarith
    obtain rfl : S = 0 := by
      have e2 := e1.2.2.2
      simp only [matrixEqZero_78, Matrix.mul_zero, smul_zero, sub_zero, valueEqZero_73, zero_sub] at e2
      ext i j
      have e3Impl : -(2 * I * -(2 * I * S i j)) = 2 * I * -(2 * I * S i j) := congrFun (congrFun e2 i) j
      show S i j = 0
      linear_combination (-1 / 8 : ℂ) * e3Impl + S i j * I_mul_I
    rfl
  have p1 : ∀ a ∈ submoduleInProof_2 𝔥, a ∈ normLeSingle (rankLeMinpoly T) → ∀ b ∈ submoduleMatrix_6 ℝ B, ∀ S ∈ submoduleMatrix_6 ℂ L, laurentPolynomial T (analyticAtIdentity 0 (matrixInProof_12 a) (matrixInProof_12 b) S) ∈ LinearMap.range Φ :=
    fun a a1 a2 b hb S hS => ⟨(⟨a, a1, a2⟩, ⟨b, hb⟩, ⟨S, hS⟩), hΦ _⟩
  have p2 : ∀ a (b : subringInProof_9 g r ℂ) (S : subalgebraInProof_3 r ℂ), a ∈ normLeSingle (rankLeMinpoly T) → analyticAtIdentity 0 (matrixInProof_12 a) b S ∈ integralBound 𝔩 → laurentPolynomial T (analyticAtIdentity 0 (matrixInProof_12 a) b S) ∈ LinearMap.range Φ :=
    fun a b S a2 hm => by
      obtain ⟨a1, hb, hS⟩ := hd.comapIdentity.1 hm
      obtain ⟨b1Impl, b2Impl⟩ := existsComapIdentityOfReal hb
      convert sub_mem (p1 a a1 a2 _ b1Impl S hS) (p1 0 (zero_mem _) (zero_mem _) _ (h.matrixDep b2Impl) _
        (mulMemIcc.2 ⟨h.toSubmoduleAlg b2Impl, h.bjImpl l1 hT b2Impl⟩)) using 1
      have e := (ge (analyticAtIdentity 0 (matrixInProof_12 0) (matrixInProof_12 (b.map im)) 0)).1
      rw [sumIdentity_20 l1 m1 modelInProof hT filterUpwardsEventuallyGeAtTopGt, ← map_smul, mulIdentity_42 _ _ _ _ _ m1, ← sub_eq_zero, ← map_sub] at e
      rw [← sub_eq_zero, ← e, ← map_sub, ← map_sub]
      simp only [existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1, matrixEqZero_78, Matrix.mul_zero, Matrix.zero_mul, sub_zero, smul_zero, sub_self,
        mul_zero, sub_sub_cancel]
      clear * -
      congr 2
      ext i j
      simp [matrixInProof_12, Complex.ext_iff]
      ring
  have coeffIffRange : LinearMap.range Φ = (evalEqCoeff 𝔩 T).restrictScalars ℝ := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      exact hΦ x ▸ vMembership_15 (U := 𝔩.toSubmodule) (V := evalEqCoeff 𝔩 T) (laurentPolynomial T) (fun A hA => Submodule.subset_span ⟨A, hA, rfl⟩)
        (hd.comapIdentity.2 ⟨x.1.2.1, matrixIffSubmoduleMatrix x.2.1.2, x.2.2.2⟩)
    refine one_smul ℂ x ▸ (?_ : ∀ t : ℂ, t • x ∈ LinearMap.range Φ) 1
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ a b => exact fun t => smul_add t x y ▸ add_mem (a t) (b t)
    | smul s x _ a => exact fun t => smul_smul t s x ▸ a (t * s)
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have c1 : ⁅grImpl T, toC A⁆ ∈ integralBound 𝔩 := hn.2.2 A hA
      have c2 : ⁅grImpl T, ⁅grImpl T, toC A⁆⁆ ∈ integralBound 𝔩 := vMembership_15 (U := 𝔩.toSubmodule) (LieAlgebra.ad ℂ _ (grImpl T)) hn.2.2 c1
      have e1 := (ge (toC A)).1
      have e2 := (ge ⁅grImpl T, toC A⁆).1
      rw [e1] at e2
      obtain ⟨c, a, v, S, mulBoundInProof, -, eA⟩ := (aevalIff_7 m1).1 (hn.2.1 A hA)
      obtain ⟨X, Y, e3Impl⟩ := matrixIdentity_792 l1 m1 modelInProof hT c (a := toR a) (mapMatrixIdentity_5 (Rat.castHom ℝ) mulBoundInProof) (matrixInProof_12 (matrixInProof_4 v)) (matrixInProof_12 (matrixInProof_4 S))
      obtain ⟨X', Y', e4⟩ := matrixIdentity_792 l1 m1 modelInProof hT 0 (transposeSubTransposeMul hImLm (b := toR a) (mapMatrixIdentity_5 (Rat.castHom ℝ) mulBoundInProof)) X Y
      rw [← toCIdentity_4, ← eA] at e3Impl
      rw [e3Impl] at c1 c2 e1 e2
      rw [e4] at c2 e2
      intro t
      convert add_mem (Submodule.smul_mem _ (-t.im / 2) (p2 _ _ _ (analyticAtGt_6 _) c1))
        (Submodule.smul_mem _ (-t.re / 4) (p2 _ _ _ (analyticAtGt_6 _) c2)) using 1
      rw [e1, e2, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul, smul_smul, smul_smul, ← add_smul]
      congr 1
      push_cast
      linear_combination (t.re : ℂ) * I_mul_I - re_add_im t
  have f := LinearMap.finrank_range_of_inj inj
  have f2 : ∀ {k : Type} [Fintype k] (W : Submodule ℂ (Matrix k k ℂ)), finrank ℝ W = 2 * finrank ℂ W :=
    fun W => by rw [← finrank_mul_finrank ℝ ℂ W, finrank_real_complex]
  rw [coeffIffRange, finrank_prod, finrank_prod, f2 (submoduleMatrix_6 ℂ L), finrankIdentity_41, finrankIdentity_41, ((powerSeriesCardLe g (rankLeMinpoly T) hT.2).2.2.2 𝔥 h.1).2.2.2] at f
  exact ((f2 (evalEqCoeff 𝔩 T)).symm.trans f).trans (add_assoc _ _ _).symm

omit hT in
theorem leastLie (logLeMul : ModelSequenceOfBlowupsCondition) (powerSeriesCardLe : IsSymmMatrixCondition) (prodEqMul : CharZeroSymplecticGroupCondition) (sizeInProof : LieIntegralBoundCondition) (modelInProof_3 : SubDerivationCondition) : IsSymmSubDepCondition := by
  intro g r T hT
  obtain ⟨ad, least, -⟩ := (sizeInProof g r).2.2 T hT
  have analyticAtEqEval : ∀ 𝔩 : Lie (g + r), (∀ A ∈ 𝔩, LowLieCondition A) → submatrixIdentity_2 g r ∈ 𝔩.normalizer → TwoFamGenSymData 𝔩 (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) ∧
      ConstVarSaturationData (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) ∧ mk false (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) ≤ 𝔩 ∧
      (submatrixIdentity_2 g r ∈ 𝔩 → 𝔩 = mk true (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩)) := fun 𝔩 hp hw => by
    have hd : TwoFamGenSymData 𝔩 (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) := fun a v S => ⟨fun h => (submoduleIdentity m1 hp hw h).imp_left (valuationBoundIff_2 m1 hp).2,
      fun h => aMemSubring m1 ((valuationBoundIff_2 m1 hp).1 h.1) h.2.1 h.2.2⟩
    have sp : MatrixMatrixCondition (valuationBound_7 𝔩) := fun a ha => (isSymmInProof_4 m1 (hp _ ((valuationBoundIff_2 m1 hp).1 ha))).1
    have k := fun a (ha : a ∈ valuationBound_7 𝔩) v (hvImpl : v ∈ valuationEqOne_3 𝔩) v' (hv' : v' ∈ valuationEqOne_3 𝔩) => (hd _ _ _).1
      (mulEqAdd_4 _ _ _ _ _ _ m1 (sp a ha) filterUpwardsEventuallyGeAtTopGt ▸ 𝔩.lie_mem ((hd a v 0).2 ⟨ha, hvImpl, zero_mem _⟩) ((iffSubmoduleSpanLe_2 m1).1 hv'))
    have ht : ConstVarSaturationData (valuationBound_7 𝔩) (valuationEqOne_3 𝔩) (subInProof_7 𝔩) := ⟨sp, fun S hS => (isSymmInProof_4 m1 (hp _ ((iffSubmoduleSpanLe m1).1 hS))).2,
      fun a ha v hvImpl => by simpa using (k a ha 0 (zero_mem _) v hvImpl).2.1,
      fun v hvImpl v' hv' => by simpa using (k 0 (zero_mem _) v hvImpl v' hv').2.2⟩
    refine ⟨hd, ht, fun A hA => ?_, fun w => LieSubalgebra.ext _ _ fun A => ?_⟩
    · obtain ⟨c, hc, a, ha, v, hvImpl, S, hS, rfl⟩ := (((m1 g r).2.2.2 _ _ _ _ ht).1 A).1 hA
      exact hc rfl ▸ (hd a v S).2 ⟨ha, hvImpl, hS⟩
    have sh : ∀ c a v S, analyticAtIdentity c a v S ∈ 𝔩 ↔ analyticAtIdentity 0 a v S ∈ 𝔩 := fun c a v S => by
      have := 𝔩.toSubmodule.sub_mem_iff_left (x := analyticAtIdentity c a v S) (𝔩.smul_mem c w)
      rw [submatrixIdentity_2, mulIdentity_42 _ _ _ _ _ m1, existsAevalCompAevalApply _ _ _ _ _ _ _ _ m1] at this
      simpa using this.symm
    rw [((m1 g r).2.2.2 _ _ _ _ ht).1]
    refine ⟨fun hA => ?_, fun ⟨c, _, a, ha, v, hvImpl, S, hS, e⟩ => e ▸ (sh c a v S).2 ((hd a v S).2 ⟨ha, hvImpl, hS⟩)⟩
    obtain ⟨c, a, v, S, -, -, rfl⟩ := (aevalIff_7 m1).1 (hp A hA)
    obtain ⟨ha, hvImpl, hS⟩ := (hd a v S).1 ((sh c a v S).1 hA)
    exact ⟨c, nofun, a, ha, v, hvImpl, S, hS, rfl⟩
  refine ⟨?_, fun 𝔥 B L ht => ⟨isSymmEqMatrix m1 modelInProof hT ht, inlInr_107 l1 m1 modelInProof hT (bIdentityMem m1 _ ht).1, toCIdentityCastZero l1 m1 modelInProof hT ht⟩,
    fun 𝔩 hp hw => ?_, fun w => ?_⟩
  · obtain ⟨ψ, hψ⟩ := (LinearMap.toSpanSingleton ℚ ℝ 1).exists_leftInverse_of_injective
      (LinearMap.ker_toSpanSingleton ℚ one_ne_zero)
    have natAddIdentity : ψ 1 = 1 := by simpa using LinearMap.congr_fun hψ 1
    obtain ⟨v, S, h⟩ : ∃ v S, analyticAtIdentity 1 0 v S ∈ subDep T := by
      have h := (submoduleMatrixIff_2 (U := (subDep T).toSubmodule)).1 ad.2.2 (ψ ∘ₗ imLm.restrictScalars ℚ)
      rw [(modelInProof g r T hT).2.2.1] at h
      have h' := (congrArg (· ∈ subDep T) (mulIdentitySurjectiveEq (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom _ _ _ _)).mp h
      rw [show (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom I = 1 from natAddIdentity,
        show (matrixInProof_12 (ofRealIdentity (rankLeMinpoly T))).map (ψ ∘ₗ imLm.restrictScalars ℚ).toAddMonoidHom = 0 from
          Matrix.ext fun _ _ => map_zero ψ] at h'
      exact ⟨_, _, h'⟩
    have hs := (isSymmInProof_4 m1 (ad.2.1 _ h)).2.smul (-(2 : ℚ)⁻¹)
    have u : ∀ T : Pt (g + r), lieInProof_2 ⊥ T = subDep T := fun T => sup_eq_left.2 fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((m1 g r).2.2.1 ⊥ A).1 hA
      rw [(Submodule.mem_bot ℚ).1 hS, subringEqZero m1]
      exact zero_mem _
    have cjImpl := (modelInProof_3 g r _ (mulMembership_2 prodEqMul (one_mem _) (-v) hs)).2.2.1 ⊥ T hT
    rw [u, u] at cjImpl
    refine ⟨-v, _, hs, ?_⟩
    convert (cjImpl _).1 h using 1
    rw [mulMembershipEqAdd_2 prodEqMul (one_mem _) (-v) hs, submatrixIdentity_2]
    clear * -
    simp [reindexIdentity, valueEqZero_72, smul_smul]
  · obtain ⟨hd, ht, h1, h2⟩ := analyticAtEqEval 𝔩 hp hw
    refine ⟨ht, h1, h2, fun hn => ?_⟩
    have h := inlInr_107 l1 m1 modelInProof hT hd hn
    exact ⟨toCIdentityCastZero l1 m1 modelInProof hT ht h, Set.ext fun T' => and_congr_right (integralBoundIffSubmoduleSubmodule l1 m1 modelInProof hT hd ht h),
      minpolyIdentityIdentity l1 m1 modelInProof hT powerSeriesCardLe hd hn⟩
  · obtain ⟨hd, ht, -, h2⟩ := analyticAtEqEval (subDep T) ad.2.1 ((subDep T).le_normalizer w)
    obtain ⟨a, b⟩ := (isSymmEqMatrix m1 modelInProof hT ht).1 (h2 w ▸ ad)
    obtain ⟨c, d⟩ := (logLeMul g).2.2.2.2 (rankLeMinpoly T) hT.2
    have le := d _ a.2.2
    have ht' : ConstVarSaturationData (SiegelModularVarieties.subDep (rankLeMinpoly T)) (valuationEqOne_3 (subDep T)) (subInProof_7 (subDep T)) := ⟨c.2.1, ht.2.1, fun x hx => ht.2.2.1 x (le hx), ht.2.2.2⟩
    exact le_antisymm (fun x hx => (((bIdentityMem m1 _ ht').1 x 0 0).1 (least _ ((isSymmEqMatrix m1 modelInProof hT ht').2 ⟨c, b⟩).2.2
      ((hd x 0 0).2 ⟨hx, zero_mem _, zero_mem _⟩))).1) le

end OptimalSubvarieties.MatrixTopCondition
