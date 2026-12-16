import P.MixedShimuraVarieties.MixedSiegelBounds.Chart
import P.MixedShimuraVarieties.MixedSiegelBounds.LeAddRightSelfLeFactorial

set_option autoImplicit false

noncomputable section
namespace MixedSiegelBounds.P
open SiegelModularVarieties OptimalSubvarieties Matrix Complex MvPolynomial
open SiegelOptimalBounds (ContainsSpecialLinearImpl E iteratedTower Le)
open OptimalSubvarieties.ThetaGaloisOrbits (snocLast ht rtImpl sInfAlg submoduleField)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] SiegelOptimalBounds.E
variable {g r M R : ℕ}

structure filterInProof_5 : Prop where
  G : DomIntegralIdentityFinFaceData
  l : submoduleFrame
  rk : ratFuncAlgebraicClosure
  submoduleInProof_8 : MBImpl
  fderivGt : SubringMonomialIsOfFinAdCondition
  h0 : submoduleField
  good : SubringSubCondition_2
  alg : ∀ g M, subringInProof 9 g M → ∀ r 𝔲 (D : distLeAdd g r M 𝔲), D.AlgImpl
  pair : ∀ g M, subringInProof 9 g M → ∀ r (𝔮 𝔟 lieInProof_139 : Lie (g + r)) subInProof_23 (a a' : Pt (g + r)), LieSubNormalizerClsData 𝔮 𝔟 lieInProof_139 subInProof_23 → OptimalSubvarieties.IntegralIdentityLogCondition 𝔮 a →
    a' ∈ OptimalSubvarieties.submoduleSubmodule 𝔟 a → OptimalSubvarieties.IntegralIdentityLogCondition lieInProof_139 a' → ∀ 𝔲 (D : distLeAdd g r M 𝔲) (D₁ : distLeAdd g r M subInProof_23), detNeAlgebraMap g 𝔲 ≤ 𝔟 → IsAlgebraicDetIdentityCondition F.AlgebraicNumbersImpl (D.θ a) (D₁.θ a')

theorem matrixCastNeZero {R' : ℕ} (h : repEqTop g r M R) (l : R ≤ R') : repEqTop g r M R' := ⟨h.1.trans l, h.2.trans l⟩
theorem leTransSubmodule {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} {R' : ℕ} (h : MatrixPosCardBitsData D R) (l : R ≤ R') : MatrixPosCardBitsData D R' :=
  ⟨matrixCastNeZero h.1 l, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, le_trans h.2.2.2 (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Int.ofNat_le.2 l), c⟩)⟩
theorem containsSpecialLinearLeR_2 {k : ℕ} (lv : subringInProof k g M) (h : repEqTop g r M R) : ContainsSpecialLinearImpl R ∧ M ≤ R :=
  ⟨((subringInProof.factorialBound g).E k).mono (lv.le.trans ((SiegelOptimalBounds.rBound 95 M).trans h.1)), (SiegelOptimalBounds.rBound 95 M).trans h.1⟩

theorem cardLePow_10 (h1 : M ≤ R) (h2 : g + r ≤ R) : Le 4 R (Fintype.card (elimAddCases g r M)) := by
  have a : Le 0 R r := Le.subInProof_2 (by omega)
  have b : Le 0 R g := Le.subInProof_2 (by omega)
  refine Le.lamInProof_2 (b := (r * r + 1) * M ^ (g + g)) ?_ (((a.mul a).add Le.ackBound).mono.mul ((Le.subInProof_2 h1).pow (b.add b)))
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)

theorem aevalIdentityIdentity_85 (G : DomIntegralIdentityFinFaceData) {𝔲 : Sub r} {D : distLeAdd g r M 𝔲} (al : D.AlgImpl) {μ : ℕ}
    {𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ)} (h : MatrixAttributeFromColsData R 𝒢) {a : Fin μ → ℂ} {σ : ℂ ≃+* ℂ} (s1 : ∀ i, σ (a i) = a i)
    (s2 : σ (mvPolynomialInProof_7 M) = mvPolynomialInProof_7 M) {p p' : Pt (g + r)} (c : F.ClosedConditionDimCondition_2 (detEqUniv g r) D.θ σ p p') (m : p ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a)
    (matrixCons : ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) p) : D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p') = D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p) ∧ p' ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a ∧
      ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) p' ∧ rtImpl (D.θ p') = fun i => σ (rtImpl (D.θ p) i) := by
  obtain ⟨j1Impl, j2Impl⟩ := ((G.f.subIff_5 _ _ _ D.θ D.𝒯 _ _ _ _ D.model al.1).2.2 σ s2).2 p p' c
  obtain ⟨hValuationSubringGtPowerSeries, hPowerSeriesGt⟩ := (j2Impl ((σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) fun y h => h).2 _
    ((mvPolynomialCastRingHom_2 _ _ h le_rfl (K := (σ : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) s1).nontrivialTensorProduct subset_rfl)
  exact ⟨j1Impl, hValuationSubringGtPowerSeries.1 m, fun k => matrixCons (hPowerSeriesGt k), (mulDivMulLeftEq c.2.2).trans (funext fun i => (map_div₀ σ _ _).symm)⟩

theorem finrankEqSubmodule {U e : ℕ} {y X : ℝ} (hU : ContainsSpecialLinearImpl U) (hX : 2 ≤ X) (y0Impl : 0 ≤ y) (h : y ≤ U * X) (he : e ≤ U) :
    y ^ e ≤ (U * X) ^ U := (pow_le_pow_left₀ y0Impl h e).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.2 (le_trans (by norm_num) hU)) (by linarith)) he)

theorem xLePow_19 {U : ℕ} (hU : ContainsSpecialLinearImpl U) {X x : ℝ} (hX : 2 ≤ X) (h : x ≤ U * (U * X) ^ U) : x ≤ X ^ E 1 U := by
  have u1 : (1 : ℝ) ≤ U := Nat.one_le_cast.2 (le_trans (by norm_num) hU)
  have w : 0 ≤ U * (U * X) ^ U := by positivity
  exact ackBound hU hX (by nlinarith [mul_le_mul_of_nonneg_right u1 w])

def ContainsSpecialLinearNumberField (g r M s : ℕ) : Prop := ∀ 𝔲 (D : distLeAdd g r M 𝔲) R, MatrixPosCardBitsData D R → ∀ μ ≤ R,
  ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ Fin D.n) ℤ), MatrixAttributeFromColsData R 𝒢 → ∀ a (d : ℕ) (t : ℝ), ∀ p ∈ ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a, 0 ≤ t →
    CoeffWeightedHomogeneousComponent a t → matrixInProof_16 (Sum.elim a (rtImpl (D.θ p))) d → ¬ D.ClosedConditionDimCondition (ZModTailDistSigData (detEqUniv g r) D.θ 𝒢 a) p → D.zilberPinkConjectureEqToL (D.aevalIdentity_2 p) < s →
    CoeffWeightedHomogeneousComponent (rtImpl (D.θ p)) ((d + t + 2) ^ E (600 * s) R)

theorem polynomialIdentity_2 (H : filterInProof_5) (valuationLtOne : ContainsSpecialLinearCardCondition_3) (iso : ContainsSpecialLinearCardCondition_2) (cutExistsInjective : SubringMvPolynomialCondition_2) (isIntegralDistinct : SubringConditionMvPolynomial) (huFactorialBound : SubringSubCondition_6) (offInProof_3 : SubringLieCondition_5) (lv : subringInProof 9 g M) {s : ℕ}
    (ih : ContainsSpecialLinearNumberField g r M s) : ContainsSpecialLinearNumberField g r M (s + 1) := by
  intro 𝔲 D R mulEqCard μ hμ 𝒢 h𝒢 a d t p hp t0 ha dg matrixCons sd
  obtain ⟨factorialBound, CoreConditionGeneralPosition⟩ := containsSpecialLinearLeR_2 lv mulEqCard.1
  have hMonoIdentity_36 := lv.mono (show 6 ≤ 9 by norm_num) le_rfl
  have go := (H.good g M hMonoIdentity_36).good
  have al := H.alg g M lv r
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have logLeSubmodule : (2 : ℝ) ≤ d + t + 2 := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = E 190 (E 20 (E 350 R)) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = E (600 * s) (E 6 b) := ⟨_, rfl⟩
  have fin : (d + t + 2) ^ E 1 U ≤ (d + t + 2) ^ E (600 * (s + 1)) R := pow_le_pow_right₀ (by linarith) (by
    simp only [hU, hb, SiegelOptimalBounds.addIdentity_3]
    exact SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by omega) R)
  have l1 : E 20 (E 350 R) ≤ b := (SiegelOptimalBounds.rBound 190 _).trans_eq hb.symm
  have analyticAtInProof : E 350 R ≤ b := (SiegelOptimalBounds.rBound _ _).trans l1
  have lR : R ≤ b := (SiegelOptimalBounds.rBound _ _).trans analyticAtInProof
  have bbImpl := factorialBound.mono lR
  have spanUniv_9 : ∀ {x}, x ≤ E 6 b → x ≤ U := fun h => (SiegelOptimalBounds.cardLeMinpoly _ h).trans_eq hU.symm
  have containsSpecialLinear_16 : b ≤ U := spanUniv_9 (SiegelOptimalBounds.rBound _ _)
  have hCastLeIdentity_4 : (b : ℝ) ≤ U := Nat.cast_le.2 containsSpecialLinear_16
  have hMemOfMemNhdsWithinIdentity := bbImpl.mono containsSpecialLinear_16
  have primrecGtUnpair : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hMemOfMemNhdsWithinIdentity
  rcases isIntegralDistinct g M (lv.mono (by norm_num) le_rfl) r 𝔲 D R mulEqCard μ hμ 𝒢 h𝒢 a d (U * t) _ p hp
    (sumLeCardNsmulNsmulEqMul H.h0 (dg.subringLinearMap le_rfl fun k h i => h (.inl i)) ha t0 (by rw [Fintype.card_fin]; omega)) (leOfEqSumDiv H.h0 dg) matrixCons with
    h | ⟨σ, p', 𝔫, s1, s2, cjImpl, n1, n2Impl, toNNRealSubmodule, powBoundInProof_3, addLePow⟩
  · refine fun i => (((matrixLeT H.h0 h).2.1 (.inr i)).trans (xLePow_19 hMemOfMemNhdsWithinIdentity logLeSubmodule ?_)).trans fin
    exact (finrankEqSubmodule hMemOfMemNhdsWithinIdentity logLeSubmodule (by positivity) (by nlinarith) (analyticAtInProof.trans containsSpecialLinear_16)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  obtain ⟨j1Impl, j2Impl, hValuationSubringGtPowerSeries, hMatrixCons⟩ := aevalIdentityIdentity_85 H.G (al 𝔲 D) h𝒢 s1 s2 cjImpl hp matrixCons
  have kLeFinrank : matrixInProof_16 (Sum.elim a (rtImpl (D.θ p'))) d := (dg.map σ).subringLinearMap le_rfl fun k h => by
    rintro (i | i)
    · have : σ (a i) ∈ k := h (.inl i)
      rwa [s1] at this
    · rw [hMatrixCons]
      exact h (.inr i)
  obtain ⟨𝔮, 𝔟, lieInProof_139, subInProof_23, D₁, γ, q1Impl, q2Impl, q3Impl, q4Impl, q5, q6, hSubmoduleIdentity_4⟩ := huFactorialBound g M hMonoIdentity_36 r _ (matrixCastNeZero mulEqCard.1 (SiegelOptimalBounds.rBound _ _)) 𝔲 𝔫 p' n1 n2Impl addLePow
  obtain ⟨q, w, aMembership, -⟩ := q4Impl.ex p' q1Impl
  obtain ⟨ν, hν, ρ, 𝒬, inlEqA, inrEqB, hOff_4⟩ := offInProof_3 g M lv r _ q5.1 𝔮 𝔟 lieInProof_139 subInProof_23 γ p' q4Impl q1Impl q6 hSubmoduleIdentity_4
  rw [← hb] at hν inlEqA inrEqB
  obtain ⟨realInProof_37, impCastHomEq, -⟩ := matrixLeT H.h0 inrEqB
  obtain ⟨z1Impl, z2Impl⟩ := pNeNatDegree H.h0 (n := 8 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((8 * M ^ 2 : ℕ) : ℂ)) = ThetaGaloisOrbits.mvPolynomialInProof_7 M by rw [ThetaGaloisOrbits.mvPolynomialInProof_7]; push_cast; rfl] at z1Impl z2Impl
  obtain ⟨m', hm, a', e₁, e₂, e₃, rfl, rfl, ez, evalEqFderiv⟩ : ∃ m' ≤ μ + ν + 1, ∃ (a' : Fin m' → ℂ) (e₁ : Fin μ → Fin m')
      (e₂ : Fin ν → Fin m') (e₃ : Fin m'), a = a' ∘ e₁ ∧ ρ = a' ∘ e₂ ∧ a' e₃ = ThetaGaloisOrbits.mvPolynomialInProof_7 M ∧ ∀ P : ℂ → Prop,
        (∀ i, P (a i)) → (∀ i, P (ρ i)) → P (ThetaGaloisOrbits.mvPolynomialInProof_7 M) → ∀ i, P (a' i) :=
    ⟨_, le_rfl, Fin.cons (ThetaGaloisOrbits.mvPolynomialInProof_7 M) (Fin.append a ρ), fun i => (Fin.castAdd ν i).succ, fun i => (Fin.natAdd μ i).succ, 0,
      funext fun i => by simp, funext fun i => by simp, rfl, fun P h1 h2 h3 i => Fin.cases h3 (fun i =>
        Fin.addCases (fun i => by simpa using h1 i) (fun i => by simpa using h2 i) i) i⟩
  have off := (H.submoduleInProof_8 g r M _ _ go).off
  obtain ⟨c, hc⟩ := (off p' q1Impl.1).2 none
  obtain ⟨c', hc'⟩ := (off q aMembership.1).2 none
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (D.evalIffFilter q1Impl.1)
  obtain ⟨i', hi'⟩ := Function.ne_iff.1 (D₁.evalIffFilter aMembership.1)
  have nb : OptimalSubvarieties.SubSubmoduleCondition 𝔟 p' := (((H.l.extInProof_3 g r).2.2 p' q1Impl.1).2.2.2.1 𝔟 fun A h => q1Impl.2.1 A (q4Impl.le.1 h)).2
    ((q1Impl.subDepLeU H.l).trans q4Impl.le.2.1)
  have full := minpolyIdentityBound_3 H.l nb ((((H.l.extInProof_3 g r).2.2 p' q1Impl.1).2.2.2.2.2 𝔲 D.symm).1.inlEqMvPolynomial H.l) (q3Impl.subset.trans toNNRealSubmodule)
  have pos := (minpolyIdentityBound_3 H.l n1 nb q3Impl.superset).trans (minpolyIdentityBound inf_le_right p')
  have quotientCarrier : Le 0 b b := Le.subInProof_2 le_rfl
  have f1 := leTransSubmodule mulEqCard lR
  have f2 := leTransSubmodule q5 l1
  have b4Impl : 4 * b ≤ E 1 b := SiegelOptimalBounds.integralBoundEqMin bbImpl (Le.mul Le.ackBound quotientCarrier).mono
  have hOff : 65536 ≤ b := bbImpl
  have n0 := f1.2.1
  have hValueNeZero_40 := f2.2.1
  have cardBound_4 : Fintype.card (elimAddCases g r M ⊕ elimAddCases g r M) + b ≤ E 1 b := by
    have k := cardLePow_10 (CoreConditionGeneralPosition.trans lR) f1.1.2
    rw [Fintype.card_sum]
    exact SiegelOptimalBounds.integralBoundEqMin bbImpl ((k.add k).add (Le.subInProof_2 le_rfl)).mono
  let S : SubringGenEvalCanData g r M (E 1 b) :=
    { 𝔲 := 𝔲, subInProof_23 := subInProof_23, D := D, D₁ := D₁, 𝔮 := 𝔮, 𝔟 := 𝔟, lieInProof_139 := lieInProof_139, p := p', q := q, m := μ, n := ν, m' := m', b := b
      𝒢 := 𝒢, 𝒬 := 𝒬, a := a', e₁ := e₁, e₂ := e₂, e₃ := e₃, c := (none, c), c' := (none, c'), i := i, i' := i'
      G := H.G, l := H.l, rk := H.rk
      eq := fun c₀ => (cutExistsInjective g M hMonoIdentity_36 r R mulEqCard.1 c₀).imp fun _ h => ⟨fun f hf =>
        have : E 9 R ≤ E 1 b := SiegelOptimalBounds.cardLeMinpoly 1 ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) R).trans analyticAtInProof)
        ⟨submoduleInProof_170 (h.1 f hf).1 this this, (h.1 f hf).2⟩, h.2⟩
      off := off
      al := ⟨al _ _, al _ _⟩
      aevalLeMul := fun T h => ⟨(((H.fderivGt g r M _ _ go 𝔲 D).2.1 F.AlgebraicNumbersImpl).2.2 T h).2.2.1 inferInstance,
        (((H.fderivGt g r M _ _ go subInProof_23 D₁).2.1 F.AlgebraicNumbersImpl).2.2 T h).2.2.1 inferInstance⟩
      pMemIdeal := fun T T' x y z => H.pair g M lv r _ _ _ _ T T' q4Impl x y z 𝔲 D D₁ q2Impl
      dg := ⟨fun j => by have := f1.2.2.1 j; omega, fun j => by have := f2.2.2.1 j; omega⟩
      sl := q4Impl, hu := q2Impl, hp := q1Impl, hq := aMembership, natDegreeEqEval := w, full := full, hb := by omega
      h𝒢 := fun P h => ⟨submoduleInProof_170 (h𝒢 P h).1 lR lR, (h𝒢 P h).2⟩
      offInProof := inlEqA, pair := hOff_4
      alg := evalEqFderiv (· ∈ F.AlgebraicNumbersImpl) (fun j => dg.vanishingIdealIff (.inl j)) realInProof_37.vanishingIdealIff (z1Impl.vanishingIdealIff ())
      mvPolynomialInProof_7 := ez, mem := j2Impl, matrixCons := hValuationSubringGtPowerSeries, ne := ⟨hc, hc', hi, hi'⟩ }
  have hAckBound := bbImpl.E 1
  have c1 : Fintype.card (Fin m' ⊕ Fin D.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c2 : Fintype.card (Fin m' ⊕ Fin D₁.n) ≤ E 1 b := by rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]; omega
  have c3Impl : ∀ n ≤ b, Fintype.card ((elimAddCases g r M ⊕ elimAddCases g r M) ⊕ Fin n) ≤ E 1 b := fun n h => by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have D1 : matrixInProof_16 (Sum.elim a' S.y) (d * b * (8 * M ^ 2)) := ((kLeFinrank.elim realInProof_37).elim z1Impl).subringLinearMap le_rfl fun k h => by
    rintro (j | j)
    exacts [evalEqFderiv (· ∈ k) (fun j => h (.inl (.inl (.inl j)))) (fun j => h (.inl (.inr j))) (h (.inr ())) j,
      h (.inl (.inl (.inr (j, i))))]
  have e5 : E 4 (E 1 b) = E 5 b := SiegelOptimalBounds.addIdentity_3 4 1 b
  have D2 : matrixInProof_16 (Sum.elim a' S.y') (U * d) := (matrixLeT H.h0 (iso _ _ _ _ hAckBound c1 (c3Impl _ hValueNeZero_40)
    (by rw [Fintype.card_fin]; omega) (Sum.elim a' S.y) (Sum.elim (Sum.elim S.x S.x') S.y') Sum.inr _ _ (leOfEqSumDiv H.h0 D1)
    fun I hI coeffEqSupport j => S.inrMemI (fun j => D1.vanishingIdealIff (.inr j)) hI coeffEqSupport j)).1.subringLinearMap (by
      have : E 5 b * (b * (8 * M ^ 2)) ≤ U := spanUniv_9 (SiegelOptimalBounds.polynomialIdentity_2 bbImpl (Le.mono (j := 5) (Le.mul (Le.subInProof_2 le_rfl)
        (Le.mul (Le.subInProof_2 (SiegelOptimalBounds.rBound 5 b)) (Le.mul Le.ackBound (Le.pow (Le.subInProof_2 (SiegelOptimalBounds.cardLeMinpoly 5 (CoreConditionGeneralPosition.trans lR))) Le.ackBound))))))
      rw [e5]
      exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_right d this)) fun k h => by
    rintro (j | j)
    exacts [h (.inl (.inl j)), h (.inr j)]
  have H1 : CoeffWeightedHomogeneousComponent a' (t + U) := evalEqFderiv (prodMemF · ≤ t + U) (fun j => (ha j).trans (by linarith))
    (fun j => (impCastHomEq j).trans (by linarith)) (by rw [z2Impl]; linarith)
  have H2 := ih subInProof_23 D₁ (E 3 (E 1 b)) (leTransSubmodule f2 (SiegelOptimalBounds.cardLeMinpoly 3 (SiegelOptimalBounds.rBound 1 b))) m' (SiegelOptimalBounds.cardLeMinpoly 3 (by omega)) (S.valueEqZero_46 _)
    (fun _ h => h.1) a' (U * d) (t + U) q ⟨aMembership.1, fun _ h => h.2⟩ (by linarith) H1 (D2.subringLinearMap le_rfl fun k h => by
      rintro (j | j)
      · exact h (.inl j)
      · exact (congrFun (mulDivMulLeftEq (invNeZeroDivEqInvMul hi')) j).subst (motive := (· ∈ k)) (div_mem (h (.inr j.1)) (h (.inr j.2))))
    (S.lift valuationLtOne hAckBound c2 (c3Impl _ n0)) (by
      have m1 := (H.l.conjInProof_7 g r _ _ _ _ _ _ _ q4Impl q2Impl q1Impl w aMembership).1
      have prodEqMul := distLeAdd.aevalIdentityEqMinpolyIdentity H.l (al 𝔲 D) q1Impl.1
      have maxLeMaxRightMap := distLeAdd.aevalIdentityEqMinpolyIdentity H.l (al subInProof_23 D₁) aMembership.1
      omega)
  have H3Impl : CoeffWeightedHomogeneousComponent (Sum.elim a' S.y') ((U * (d + t + 2)) ^ U) := by
    rintro (j | j)
    · exact (H1 j).trans (le_trans (pow_one _).ge (finrankEqSubmodule hMemOfMemNhdsWithinIdentity logLeSubmodule (by linarith) (by nlinarith) (by omega)))
    · refine (H2 (j, i')).trans (finrankEqSubmodule hMemOfMemNhdsWithinIdentity logLeSubmodule (by positivity) (by push_cast; nlinarith) ?_)
      rw [hU, SiegelOptimalBounds.addIdentity_3 3]
      exact SiegelOptimalBounds.stepIffWIdentityLe _ (SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe (by norm_num) b)
  obtain ⟨B1Impl, B2Impl, -⟩ := matrixLeT H.h0 (iso _ _ _ _ hAckBound c2 (c3Impl _ n0) (by rw [Fintype.card_fin]; omega)
    (Sum.elim a' S.y') (Sum.elim (Sum.elim S.x S.x') S.y) Sum.inr _ _
    (sumLeCardNsmulNsmulEqMul H.h0 D2 H3Impl (by positivity) (spanUniv_9 (SiegelOptimalBounds.up c2))) fun I hI coeffEqSupport j => S.inrMemI_2 hI coeffEqSupport j)
  have MatrixDetCondition := heightLogHeight_6 H.h0 (x := S.y) (B1Impl.subringLinearMap le_rfl fun k h j => h (.inr j)) fun j => B2Impl (.inr j)
  rw [show rtImpl S.y = _ from (mulDivMulLeftEq (invNeZeroDivEqInvMul hi)).trans hMatrixCons, e5] at MatrixDetCondition
  have e6 : ((E 5 b : ℕ) : ℝ) ≤ U := Nat.cast_le.2 (spanUniv_9 (SiegelOptimalBounds.up le_rfl))
  exact fun j => ((finCasesEq_4 H.h0 σ _).ge.trans (ackBound hMemOfMemNhdsWithinIdentity logLeSubmodule ((MatrixDetCondition j).trans (by gcongr)))).trans fin

end MixedSiegelBounds.P
