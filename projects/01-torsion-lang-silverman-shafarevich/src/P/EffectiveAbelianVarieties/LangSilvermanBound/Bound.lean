import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.ComputableUniformBounds.HasFDerivAtIdentity
import P.EffectiveAbelianVarieties.CoordinateChartHeights.NumberFieldCondition
import P.EffectiveAbelianVarieties.AlgebraicNumberEmbeddings.GMembership

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace DownUpEquationsTheory

open AlgebraicGeometry CategoryTheory

section
variable [Algebra AlgebraicNumbers ℂ] {K L : GroundImpl}

theorem mulActionIff (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : ArithmeticAbelianHeightsCondition_2 σ L) : σ ∈ GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 ((algebraMap AlgebraicNumbers ℂ) '' (K : Set AlgebraicNumbers)) := by
  rintro _ ⟨x, hx, rfl⟩
  exact h ⟨x, le hx⟩

theorem computableGtSize_2 (le : K ≤ L) {σ : ℂ ≃+* ℂ} (h : ArithmeticAbelianHeightsCondition_2 σ L) : (σ : ℂ →+* ℂ).comp (algebraMapIdentity K) = algebraMapIdentity K :=
  RingHom.ext fun x => h ⟨x, le x.2⟩

theorem pointsConditionIffAdditive {A : Arithmetic.AbelianHeights.AbelianVariety K} {σ : ℂ ≃+* ℂ} (hσ : (σ : ℂ →+* ℂ).comp (algebraMapIdentity K) = algebraMapIdentity K)
    {P P' : A.points (algebraMapIdentity K)} : PointsCondition σ P P' ↔
      (Additive.toMul P').left = Spec.map (CommRingCat.ofHom (σ : ℂ →+* ℂ)) ≫ (Additive.toMul P).left := by
  constructor
  · rintro ⟨h, rfl⟩
    rfl
  · intro e
    exact ⟨hσ, Over.OverMorphism.ext e.symm⟩

end

theorem finrankLeLog (K L : snocLast) [NumberField K] [NumberField L] (D : ℕ) (S : Finset (MatrixSubmoduleArithmeticAction K)) (le : K ≤ L)
    (hD : finrank ℚ L ≤ D) (h : ∀ w ∉ S, ¬ Dv w D.factorial → ∀ g, ValuationCondition_2 w g → ∀ z ∈ L, g.1 z = z) :
    Real.log |(discr L : ℝ)| ≤ D * ((∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|) +
      (D.factorial + BotLtDvdMulTheory.factorialInProof_70 D : ℕ)) := by
  have r := BotLtDvdMulTheory.logBound_193 K L D S le hD h
  set Y := ∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)|
  have Y₀ : 0 ≤ Y := add_nonneg (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _) (by
    rw [Real.log_abs]
    exact Real.log_intCast_nonneg _)
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have F₀ : (0 : ℝ) ≤ ((D.factorial + BotLtDvdMulTheory.factorialInProof_70 D : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_le_iff₀ hL] at r
  calc _ ≤ (Y / finrank ℚ K + _) * finrank ℚ L := r
    _ ≤ (Y + _) * finrank ℚ L := by gcongr; exact div_le_self Y₀ hK
    _ ≤ (Y + _) * D := by gcongr
    _ = _ := mul_comm _ _

theorem cardLeOne (G D : ℕ) : Fintype.card (toLexInProof (Fin G) 4) * denseInProof G 4 ≤ relativeForm G D := by
  simp only [relativeForm, toLexInProof, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  have h₁ : 4 ^ G * 4 ^ G ≤ G + denseInProof G 4 + 16 ^ G + D := by
    rw [← mul_pow]
    norm_num
    omega
  have h₂ : denseInProof G 4 ≤ G + denseInProof G 4 + 16 ^ G + D :=
    (Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  generalize G + denseInProof G 4 + 16 ^ G + D = t at h₁ h₂ ⊢
  calc 4 ^ G * 4 ^ G * denseInProof G 4 ≤ t * t := Nat.mul_le_mul h₁ h₂
    _ ≤ (t + 2) ^ 2 := by nlinarith
    _ ≤ (t + 2) ^ (2 * t + 14) := Nat.pow_le_pow_right (by omega) (by omega)

theorem degreeBoundInProof_4 (G M d : ℕ) (G₀ : G ≠ 0) (d₀ : d ≠ 0) : 2 * M ^ 4 ≤ d * factorialInProof_15 G 1 M := by
  unfold factorialInProof_15
  calc 2 * M ^ 4 = 2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1 := by ring
    _ ≤ (2 * (M ^ 2 * 1 ^ 2) ^ 2 * 1) ^ (2 * G) := Nat.le_self_pow (by omega) _
    _ ≤ _ := Nat.self_le_factorial _
    _ ≤ _ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero d₀)

theorem bound {dBImpl C' D F₁ F₂ : ℕ} {s addSubmonoidInProof_2 matrixIdentityToLieHom hgt ln : ℝ} (hOneBound_67 : 1 ≤ dBImpl) (s₀ : 0 ≤ s) (hAddSubmonoidNonneg : 0 ≤ addSubmonoidInProof_2) (hValueNonneg_162 : 0 ≤ matrixIdentityToLieHom)
    (algebraMapInProof_150 : matrixIdentityToLieHom ≤ D * (s + addSubmonoidInProof_2 + (F₁ + F₂ : ℕ))) (hh : hgt ≤ C' * (1 + matrixIdentityToLieHom)) (hn : ln ≤ dBImpl * (1 + hgt)) :
    max ln matrixIdentityToLieHom ≤ (dBImpl * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) : ℕ) * (1 + s + addSubmonoidInProof_2) := by
  push_cast at algebraMapInProof_150 ⊢
  have hOneLeCastIdentity_3 : (1 : ℝ) ≤ dBImpl := Nat.one_le_cast.2 hOneBound_67
  have C₀ : (0 : ℝ) ≤ C' := Nat.cast_nonneg _
  have D₀ : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have F₀ : (0 : ℝ) ≤ F₁ + F₂ := by positivity
  set R := (1 + (D : ℝ) * (1 + F₁ + F₂)) * (1 + s + addSubmonoidInProof_2)
  have hQ : 1 + matrixIdentityToLieHom ≤ R := by
    have : (D : ℝ) * (F₁ + F₂) * (s + addSubmonoidInProof_2) ≥ 0 := by positivity
    nlinarith
  have R₁ : 1 ≤ R := le_add_of_nonneg_right hValueNonneg_162 |>.trans hQ
  have e : (dBImpl : ℝ) * ((C' + 1) * (1 + D * (1 + F₁ + F₂))) * (1 + s + addSubmonoidInProof_2) = dBImpl * (C' + 1) * R := by ring
  rw [e]
  refine max_le ?_ ?_
  · calc ln ≤ dBImpl * (1 + hgt) := hn
      _ ≤ dBImpl * (1 + C' * (1 + matrixIdentityToLieHom)) := by gcongr
      _ ≤ dBImpl * ((C' + 1) * (1 + matrixIdentityToLieHom)) := by gcongr; nlinarith
      _ ≤ dBImpl * (C' + 1) * R := by rw [mul_assoc]; gcongr
  · calc matrixIdentityToLieHom ≤ R := by linarith
      _ = 1 * 1 * R :=      by ring
      _ ≤ dBImpl * (C' + 1) * R := by gcongr; linarith

end DownUpEquationsTheory

open AlgebraicGeometry CategoryTheory DownUpEquationsTheory in
theorem logInProof_28 : BoxConditionCondition → BoxConditionRealCondition → ArithmeticAbelianHeightsCondition_206 → NumberFieldAlgebraicNumbersCondition_13 → AlgebraicClosureAbelianVariety → ValuationIdentityCondition_2 → AlgebraicNumbersGenusCondition →
    PrimeWittVectorCondition → ArithmeticAbelianHeightsCondition_5 := by
  intro principal realInProof_27 formLattice kernel inertia principalReal denom specIdentity freeRingFilterCondition M₀ C mono hOneBound_23 theta K _ A S good
    iffInProof_6
  have : Algebra.IsAlgebraic ℚ AlgebraicNumbers := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e⟩ : Nonempty (AlgebraicNumbers →+* ℂ) := ⟨(IsAlgClosed.lift : AlgebraicNumbers →ₐ[ℚ] ℂ).toRingHom⟩
  let _ : Algebra AlgebraicNumbers ℂ := e.toAlgebra
  let B : OverSpecGrpGaloisData K := ⟨A.toOver, A.grp, A.proper, A.integral⟩
  obtain ⟨U, t, u, hu⟩ := hasFDerivAtIdentity_2 B (e.comp (algebraMap K AlgebraicNumbers))
  obtain ⟨m, ⟨DifferentiableOnBallCondition_2⟩⟩ := (factorialDvdMulRight.2 K B e).choose_spec 16 (by decide) dvd_rfl
  obtain ⟨k, ⟨Z⟩⟩ := neZeroKer K B e m DifferentiableOnBallCondition_2.valuationConditionIff U t u hu
  obtain ⟨X, hX⟩ := periodLatticeIff K B e m DifferentiableOnBallCondition_2.valuationConditionIff U t u hu k Z
  have inf := inertia K B e m DifferentiableOnBallCondition_2.valuationConditionIff U t u hu k Z X hX
  have toNNRealInProof := spanMemMap valuationIdentityEquivFin
  have sU := zeroMemAddSubCancelMap valuationIdentityEquivFin
  have lift := (twoNeZeroEvenTwoMap valuationIdentityEquivFin toNNRealInProof sU) K B e m DifferentiableOnBallCondition_2.valuationConditionIff U t u hu k Z X hX
  set G := 8 * dim B with hG
  set M := factorialInProof_118 M₀ G with hM
  obtain ⟨W, ψ, χ, i₀, hsum⟩ := principal _ _ _ X
  have sl := realInProof_27 _ _ _ X _ W ψ χ i₀ hsum
  have G₀ : G ≠ 0 := mul_ne_zero (by norm_num) iffInProof_6
  have M₀' : M ≠ 0 := mul_ne_zero (hOneBound_23 G) (by positivity)
  have hdivImpl : 4 * (denseInProof G 4).factorial ∣ M := dvd_mul_left _ _
  obtain ⟨L, _, z, hKL, hdegImpl, hPullEqBy, hzi, hMem_20⟩ := kernel K e G M W G₀ M₀' (dvd_mul_of_dvd_right (dvd_mul_right 4 _) _)
    (sl.1 e inf.1)
  obtain ⟨⟨f, hf⟩, hDepPos_3⟩ := principalReal G M L z hzi M₀' hdivImpl
  set D := finrank ℚ K * factorialInProof_15 G 1 M with hD
  obtain ⟨n, n₀, hn, haddImpl, u₀, l, Φ, heq⟩ := denom G M L z hzi M₀' hdivImpl f D hf hdegImpl
  have hθ := theta G M M₀' (dvd_mul_right _ _) L z
  rw [hPullEqBy] at hf hDepPos_3 haddImpl heq
  have hinImpl : ∀ w ∉ S, ¬ Dv w D.factorial → ∀ g : DualCondition K, ValuationCondition_2 w g → ∀ x ∈ L, g.1 x = x := by
    intro w hw hDw g ⟨E, hE⟩ x hx
    obtain ⟨σ, hσ⟩ := ComplexTori.T.existsHeightOneSpectrumAsIdeal e g.1
    have hKEquiv : σ ∈ GaloisIsCommMonObjOfIsProperOfTheory.submoduleMatrix_2 (e '' (K : Set AlgebraicNumbers)) := by
      rintro _ ⟨y, hy, rfl⟩
      rw [hσ, g.2 y hy]
    have hHEIdentity_5 : MvPolynomialSubtypeCondition B w := fun g' ⟨E', hEImpl⟩ j P hj hP => by
      let γ : AlgebraicNumbers ≃ₐ[ℚ] AlgebraicNumbers := AlgEquiv.ofRingEquiv (f := g'.1) fun q => by
        rw [eq_ratCast (algebraMap ℚ AlgebraicNumbers), map_ratCast]
      exact good w hw γ (fun y => g'.2 y y.2) ⟨E'.p, E'.prime, E'.e, E'.above, fun y hy => by
        have := hEImpl y hy
        rwa [pow_one] at this⟩ j P (by simpa [Dv] using hj) hP
    have submoduleInProof_37 := (sl.2 ⟨σ, hKEquiv⟩).2 E.p E.prime.1 (inf.2 w E g ⟨σ, hKEquiv⟩ hHEIdentity_5 hE hσ)
    have sumInProof : D < E.p := by
      by_contra h
      exact hDw ((valuationIff_4 E _).2 (Nat.dvd_factorial E.prime.1.pos (not_lt.1 h)))
    have hp : ¬ E.p ∣ 2 * M ^ 4 := fun h => by
      have := Nat.le_of_dvd (by positivity) h
      have := degreeBoundInProof_4 G M (finrank ℚ K) G₀ finrank_pos.ne'
      omega
    have mem := (hMem_20 ⟨σ, hKEquiv⟩).2 fun y hy => submoduleInProof_37 _ y hp hy
    apply e.injective
    rw [← hσ]
    exact mem _ ⟨x, hx, rfl⟩
  have surj : Function.Surjective Z.cover := by
    intro P
    obtain ⟨v, rfl⟩ := hu.surj P
    obtain ⟨R, hR⟩ := Z.pNeEval.algebraMapEqAeval
    refine ⟨R.symm (Z.linear⁻¹ *ᵥ v), ?_⟩
    rw [Z.baseIdentity, ← hR, R.apply_symm_apply, mulVec_mulVec, mul_nonsing_inv _ Z.det_ne_zero.isUnit, one_mulVec]
  choose x hx using surj
  have hRealIdentity_5 : ∀ a, χ.real ((ψ i₀).real a) = a := by
    obtain ⟨d, d₁, hd⟩ := hsum.scalar
    intro a
    rw [hd, d₁, one_smul]
  have iff : ∀ σ (h : ArithmeticAbelianHeightsCondition_2 σ L) b b', W.ArithmeticAbelianHeightsCondition_4 ⟨σ, mulActionIff hKL h⟩ b b' ↔ ArithmeticAbelianHeightsCondition_4 (valuationIdentity_24 W.Ω) σ b b' :=
    fun σ h b b' => formLattice G _ W ⟨σ, mulActionIff hKL h⟩ b b' ((hMem_20 ⟨σ, mulActionIff hKL h⟩).1 (mulActionIff le_rfl h))
  refine ⟨e.toAlgebra, L, ‹_›, V (Fin G), toLexInProof (Fin G) 4, inferInstance, inferInstance, G, denseInProof G 4, n,
    ⟨{ p := valuationIdentity_24 W.Ω
       down := Z.cover.comp χ.real.toAddMonoidHom
       up := fun a => (ψ i₀).real (x a)
       f := f
       le := hKL
       ne := n₀
       valueNeZero_53 := fun b h => by
         obtain ⟨i, hi⟩ := (subfieldInProof_32 _ _ _ W 4 (by norm_num) ⟨2, rfl⟩).2.1 b
         exact hi (congrFun h i)
       down_up := fun a => by
         change Z.cover (χ.real ((ψ i₀).real (x a))) = a
         rw [hRealIdentity_5]
         exact hx a
       hMap_36 := fun σ h b => (toNNRealInProof _ _ _ W ⟨σ, mulActionIff hKL h⟩ b).imp fun b' hb => (iff σ h b b').1 hb
       hMap_96 := fun σ h b b' c c' hb hc => (iff σ h _ _).1 (spanEmbMap valuationIdentityEquivFin toNNRealInProof sU _ _ _ W _ _ _ _ _
         ((iff σ h _ _).2 hb) ((iff σ h _ _).2 hc))
       pointsConditionDown := fun σ h b b' hb => (pointsConditionIffAdditive (computableGtSize_2 hKL h)).2
         ((lift.2.2 ⟨σ, mulActionIff hKL h⟩ _ _).1 ((sl.2 ⟨σ, mulActionIff hKL h⟩).1 b b' ((iff σ h b b').2 hb)))
       pointsCondition_5 := fun σ h a a' ha => (iff σ h _ _).1 (ComputableCondition_5.realInProof_24 (hsum.embedding i₀)
         ((lift.2.2 ⟨σ, mulActionIff hKL h⟩ _ _).2 (by
           have h₁ := congrArg Pt.xIdentity_2 (hx a)
           have h₂ := congrArg Pt.xIdentity_2 (hx a')
           exact h₂.trans (((pointsConditionIffAdditive (computableGtSize_2 hKL h)).1 ha).trans (congrArg (_ ≫ ·) h₁.symm)))))
       fourNeZeroFwd := haddImpl
       dependent := hDepPos_3
       equations := ⟨u₀, l, Φ, heq⟩
       specIdentity := by
         obtain ⟨b, hb₁, hb₂, hMulIdentity_15⟩ := specIdentity K B e m DifferentiableOnBallCondition_2.valuationConditionIff U t u hu k Z X G W χ f hX
           (fun a => ⟨_, hRealIdentity_5 a⟩) hf
         obtain ⟨χ', hχ'⟩ := (freeRingFilterCondition K ℂ A (algebraMapIdentity K)).2.2.1 (Z.cover (χ.real b)) hMulIdentity_15
         exact ⟨b, χ', hb₁, hb₂, hχ'⟩ }⟩, ?_, ?_⟩
  · exact (cardLeOne G D).trans (Nat.le_mul_of_pos_right _ (by positivity))
  · have hValueNonneg_162 : 0 ≤ Real.log |(discr L : ℝ)| := by
      rw [Real.log_abs]
      exact Real.log_intCast_nonneg _
    have hh : logHeight z.y ≤ C (G + M + D) * (1 + Real.log |(discr L : ℝ)|) :=
      hθ.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (mono (by omega))) (by linarith))
    exact bound (Nat.one_le_pow _ _ (by positivity)) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
      (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) hValueNonneg_162 (finrankLeLog K L D S hKL hdegImpl hinImpl) hh hn

end ExplicitAbelianVarieties.RelativeFormImpl
