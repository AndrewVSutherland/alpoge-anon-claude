import P.MixedShimuraVarieties.MixedSiegelBounds.ContainsSpecialLinearNumberField

set_option autoImplicit false

noncomputable section
namespace MixedSiegelBounds.P
open SiegelModularVarieties OptimalSubvarieties Matrix Complex MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht rtImpl sInfAlg submoduleField)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] SiegelOptimalBounds.E
variable {g r M R : ℕ}

theorem evalIdentity_39 (G : DomIntegralIdentityFinFaceData) (l : submoduleFrame) {𝔲 : Sub r} (D : distLeAdd g r M 𝔲) {p : Pt (g + r)} (hp : p ∈ detEqUniv g r) {n N : ℕ}
    (h : D.EncArrTopEncData (D.aevalIdentity_2 p) n) (hn : n ≤ N) : ∃ 𝔥, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership (0 : Pt (0 + 0)) p) ∧ TotalDegreeCondition 𝔥 N ∧
      ∀ T ∈ detEqUniv g r, OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 (boundedDegreeMembership (0 : Pt (0 + 0)) T) → T ∈ D.aevalIdentity_2 p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : Pt (g + r) → Pt (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ lieInProof_140 : Lie (g' + r'),
        (∀ T, OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_140 (β T) ↔ OptimalSubvarieties.IntegralIdentityLogCondition 𝔥 T) ∧ ∀ N, TotalDegreeCondition 𝔥 N → TotalDegreeCondition lieInProof_140 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = elimBoxEq 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [elimBoxEq]
  obtain ⟨𝔥, T₀, a4Impl, ackBound_2, ackBound_3⟩ := h
  obtain ⟨γ, b1Impl, T, b2Impl, rfl⟩ := ackBound_3.le (xMembership _ (yMemSubmoduleSubmodule _ hp))
  obtain ⟨𝔨, b3Impl⟩ := existsDerivation G γ 𝔥
  obtain ⟨b4Impl, -, pointSubmoduleLePow⟩ := traceDivisibility G l (baseVarInProof_2 l b1Impl) b3Impl
  obtain ⟨-, phiInProof, phiInProof_2, -⟩ := pointSubmoduleLePow T b2Impl.1
  obtain ⟨lieInProof_140, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (boundedDegreeMembership 0) (fun T i j => by simp [e, boundedDegreeMembership]) 𝔨
  replace phiInProof := phiInProof (a4Impl.submoduleSubmoduleIff.1 b2Impl)
  refine ⟨lieInProof_140, (c1 _).2 phiInProof, c2 _ (prodLeDegree (b4Impl _ ackBound_2) hn), fun T' _ h => ?_⟩
  obtain ⟨T', c3Impl, rfl⟩ := phiInProof_2.ge (phiInProof.submoduleSubmoduleIff.2 ((c1 _).1 h))
  exact ackBound_3.ge ⟨γ, b1Impl, T', a4Impl.matrixIdentity_28 (a4Impl.submoduleSubmoduleIff.1 b2Impl) ▸ c3Impl, rfl⟩

theorem dimBound_3 (l : submoduleFrame) {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (al : D.AlgImpl) {p : Pt (g + r)} (hp : p ∈ detEqUniv g r) :
    D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.extInProof_3 g r).2.1
  have c := minpolyIdentityBound (show lieInProof_2 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.extInProof_3 g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := distLeAdd.aevalIdentityEqMinpolyIdentity l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (inlInr_2 : 0 ≤ N) (ContainsSpecialLinearPtsCondition : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg inlInr_2 _
  have z1Impl : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) ContainsSpecialLinearPtsCondition c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow inlInr_2 (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (z1Impl.trans hY) (sq_nonneg C)]

theorem isoMatrixCons (H : filterInProof_5) : ModelSpecCondition_6 := by
  intro valuationLtOne iso cutExistsInjective cutHsPolynomialIdentity rBoundContainsSpecialLinear isIntegralDistinct huFactorialBound offInProof_3 g M lv r 𝔲 D R mulEqCard μ hμ 𝒢 h𝒢 a d t ar p hp isAlgebraicInProof_151 matrixCons
  classical
  have cl : ∀ s, ContainsSpecialLinearNumberField g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact polynomialIdentity_2 H valuationLtOne iso cutExistsInjective isIntegralDistinct huFactorialBound offInProof_3 lv ih
  obtain ⟨factorialBound, CoreConditionGeneralPosition⟩ := containsSpecialLinearLeR_2 lv mulEqCard.1
  have subringInProof_214 := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := matrixLeT H.h0 ar
  obtain ⟨z1Impl, -⟩ := pNeNatDegree H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = mvPolynomialInProof_7 M by rw [mvPolynomialInProof_7]; push_cast; rfl] at z1Impl
  obtain ⟨k, _, k1Impl, k2Impl⟩ := a1.elim z1Impl
  have := ThetaGaloisOrbits.numberFieldIntermediateField k isAlgebraicInProof_151
  have fin := (ThetaGaloisOrbits.ncardLeFinrank k _ (ThetaGaloisOrbits.adjoinIffMvPolynomial k (rtImpl (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (ThetaGaloisOrbits.numberFieldHeight k (rtImpl (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : matrixInProof_16 (Sum.elim a (rtImpl (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (ThetaGaloisOrbits.valuationIffTotalDegree
    (fun L c => (H.G.f.coeffX_5 L c).1) k isAlgebraicInProof_151 hn.ge).trans (Nat.mul_le_mul_left n k1Impl), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (k2Impl (.inl i)), ThetaGaloisOrbits.adjoinIffMvPolynomial k _ i]⟩
  have hb := cl _ 𝔲 D R mulEqCard μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg matrixCons (dimBound_3 H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := SiegelOptimalBounds.rBound (600 * ((g + r) ^ 2 + 1)) R
  have spanUniv_9 : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (SiegelOptimalBounds.stepIffWIdentityLe 45 lR)).trans_eq hU.symm
  have hRBoundIdentity := spanUniv_9 (SiegelOptimalBounds.rBound 45 R)
  have hMemOfMemNhdsWithinIdentity := factorialBound.mono hRBoundIdentity
  have primrecGtUnpair : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hMemOfMemNhdsWithinIdentity
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (spanUniv_9 (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin factorialBound (Le.mono (j := 3) (Le.mul Le.ackBound (Le.pow (Le.subInProof_2 CoreConditionGeneralPosition) Le.ackBound))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hNeZeroIffDistinct : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have logLeSubmodule : (2 : ℝ) ≤ d + t + 2 := by linarith
  have hMap_4 : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have hMap_6 : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have hMap_26 : Y ≤ n * (U * (d + t + 2)) := by
    have b1Impl : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right b1Impl (show 0 ≤ t + 2 by linarith)]
  have ofRealIdentity : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ detEqUniv g r, (rtImpl (D.θ p') = fun i => σ (rtImpl (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.EncArrTopEncData (D.aevalIdentity_2 p') N := fun σ p' m e => by
    have w := finrankEqSubmodule hMemOfMemNhdsWithinIdentity hMap_6 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (SiegelOptimalBounds.rBound 45 _).trans_eq hU.symm)
    have w1Impl := finrankEqSubmodule (y := Y) (e := 1) hMemOfMemNhdsWithinIdentity hMap_6 (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) hMemOfMemNhdsWithinIdentity)
    obtain ⟨N, b1Impl, b2Impl⟩ := rBoundContainsSpecialLinear g M subringInProof_214 r 𝔲 D R mulEqCard p' m _ _ (sumLeCardNsmulNsmulEqMul H.h0 (U := U)
      ((dg.map σ).subringLinearMap le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (finCasesEq_4 H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact spanUniv_9 (SiegelOptimalBounds.up (SiegelOptimalBounds.integralBoundEqMin factorialBound (Le.mono (j := 1) (Le.mul (Le.subInProof_2 mulEqCard.2.1) (Le.subInProof_2 mulEqCard.2.1)))))))
    refine ⟨N, b1Impl.trans ?_, b2Impl⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (ackBound hMemOfMemNhdsWithinIdentity hMap_6 ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (spanUniv_9 le_rfl))
    generalize (U * Y) ^ U = W at w1Impl ⊢
    have w2Impl : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right primrecGtUnpair (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ ThetaGaloisOrbits.numberFieldHeight k (rtImpl (D.θ p)), ∃ p', rtImpl (D.θ p') = ξ ∧ D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p') = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p) ∧
      p' ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a ∧ ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.EncArrTopEncData (D.aevalIdentity_2 p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (mvPolynomialInProof_7 M) = mvPolynomialInProof_7 M := x _ (k2Impl (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.overSpec σ s2 p hp.1
    obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := aevalIdentityIdentity_85 H.G al h𝒢 (fun i => x _ (k2Impl (.inl i))) s2 c hp matrixCons
    exact ⟨p', hPowerSeriesGt, j1Impl, j2Impl, hValuationSubringGtPowerSeries, ofRealIdentity σ p' j2Impl.1 hPowerSeriesGt⟩
  choose! f f1 f2 f3Impl f4 f5 using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (hMemOfMemNhdsWithinIdentity.E 1)) (lt_of_lt_of_le (by norm_num) hMemOfMemNhdsWithinIdentity)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    SiegelOptimalBounds.polynomialIdentity_2 hMemOfMemNhdsWithinIdentity (Le.mono (j := 2) (Le.mul Le.ackBound (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 (SiegelOptimalBounds.rBound 1 U)))))
  have y0Impl : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := cutHsPolynomialIdentity g M subringInProof_214 r 𝔲 D _ (leTransSubmodule mulEqCard (SiegelOptimalBounds.cardLeMinpoly 2 hRBoundIdentity)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (mvPolynomialCastRingHom_2 _ _ h𝒢 (SiegelOptimalBounds.cardLeMinpoly 2 hRBoundIdentity) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := Pt 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, b1Impl, b2Impl⟩ := f5 ξ x
        exact ⟨f3Impl ξ x, f2 ξ x, evalIdentity_39 H.G H.l D (f3Impl ξ x).1 b2Impl (Nat.le_floor b1Impl)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨finiteIndexInProof, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((mulDivMulLeftEq e).symm.trans
          (f1 finiteIndexInProof (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x finiteIndexInProof x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 finiteIndexInProof (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact f4 ξ (fin.mem_toFinset.1 x) j
  have bindEqAdd := solve c0 hNeZeroIffDistinct (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key hMap_26
  obtain ⟨N, b1Impl, b2Impl⟩ := ofRealIdentity (RingEquiv.refl ℂ) p hp.1 rfl
  have hSolve := hMemOfMemNhdsWithinIdentity.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [SiegelOptimalBounds.addIdentity_3]
    exact_mod_cast SiegelOptimalBounds.polynomialIdentity_2 hMemOfMemNhdsWithinIdentity (Le.mono (j := 1) (Le.mul (Le.subInProof_2 le_rfl) (Le.subInProof_2 (SiegelOptimalBounds.rBound 32 U))))
  have c3Impl : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (hMap_26.trans (mul_le_mul_of_nonneg_right bindEqAdd (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (xLePow_19 hSolve logLeSubmodule ?_).trans (pow_le_pow_right₀ (by linarith) ?_), b2Impl⟩
  · refine ((b1Impl.trans (pow_le_pow_left₀ (by linarith) c3Impl _)).trans ((pow_mul _ _ _).ge.trans
      (finrankEqSubmodule hSolve logLeSubmodule (by positivity) le_rfl (SiegelOptimalBounds.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) hSolve)
  · simp only [hU, SiegelOptimalBounds.addIdentity_3]
    exact SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by omega) R

end MixedSiegelBounds.P
