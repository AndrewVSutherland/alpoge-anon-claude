import P.ArithmeticHyperbolicity.GeneralTypeModels.CountSizeCharZeroMap
import P.ArithmeticHyperbolicity.GeneralTypeModels.PowBoundFilterCondition

noncomputable section

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module Height
open Arithmetic.BombieriLang.CiSupLeHasFiniteMulSupportTheory Arithmetic.BombieriLang.HwxValNegTheory

namespace Arithmetic.GeneralTypeModels

theorem smoothOpens : ArithmeticCondition_86 := by
  classical
  intro smoothOpens_3 integralExistsLift_2 smooth iSupConstZero_3 opensInProof smoothOpens_4 L K _ _ _ _ _ X Δ n E Y hspImpl hgt
  have hLogHeight : SmoothChartCondition X := hspImpl.2.1
  obtain ⟨hYne, p, -, hMaxEqBy, -⟩ := id hgt
  obtain ⟨m, τ, f, htf⟩ := ((smoothOpens_3 L K X Δ n hspImpl).2 E p hYne hMaxEqBy).1 hgt
  have hSLeUniv : Δ.IndependentRatiosValuationSubring m (fun a => (τ a : K)) fun i => (f i : K) := (integralExistsLift_2 L K X Δ n p m _ _ hspImpl).1 htf
  obtain ⟨r, t, subgroupInProof_4, G₀, hti, hT₀, hbound⟩ :=
    countSizeCharZeroMap iSupConstZero_3 L K X Δ p m E τ f (Finset.univ.image fun i => Y.x i / Y.x 0) hMaxEqBy hSLeUniv
  haveI hr : IsEmpty (Fin r) := ⟨fun i => hti.transcendental i (Algebra.IsAlgebraic.isAlgebraic (t i))⟩
  obtain ⟨G, g, hG, hDetIdentityDistinct, hbo⟩ := opensInProof L K X E Y G₀
  obtain ⟨A₀, hA₀⟩ := smooth L K X hLogHeight
  let DifferentiableOnBallCondition_2 : Finset K := subgroupInProof_4 ∪ G₀.image (fun a : E => (a : K)) ∪ Finset.univ.image (fun i => (Y.x i : K)) ∪
    Finset.univ.image (fun symInProof : Fin Δ.count × Fin Δ.size => aeval X.x (Δ.eqn symInProof.1 symInProof.2))
  obtain ⟨A₁, hA₁⟩ := iSupConstZero_3 L K (Set.range X.x) DifferentiableOnBallCondition_2
  refine ⟨G, g, A₀ ∪ A₁, hG, hDetIdentityDistinct, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hbound d
  refine ⟨(Y.M + 1) * |C| * (1 + d), fun F _ _ _ hd hA S y Q hcp hmaps hMvPolynomialIdentity_14 => ?_⟩
  letI : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  haveI : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hMemUnionRightIdentity_5 := hA₁ F fun a ha => hA a (Finset.mem_union_right _ ha)
  have hdefImpl : ∀ a ∈ DifferentiableOnBallCondition_2, a ∈ subfieldInProof_26 X F := fun a ha =>
    aMemSubfield_2 ((hMemUnionRightIdentity_5 a ha).1 (by rw [X.adjoin_x]; trivial))
  obtain ⟨B, φ, hcen⟩ := hA₀ F (fun a ha => hA a (Finset.mem_union_left _ ha)) y hcp.1
  set s : PointImpl K F := ⟨B, φ⟩ with hs
  have hcen' : SubfieldMvPolynomialCondition_2 X s.A s.φ y := hcen
  obtain ⟨T, hFactorialIdentity_2, isPreconnectedInProof_12⟩ := smoothOpens_4 F S
  have hcoImpl : AlgebraMapCountCondition Δ T y := isPreconnectedInProof_12 L K X Δ y hcp
  set z := comp (pointInProof_8 F) s with hz
  have hzAImpl : ∀ a ∈ s.A, a ∈ z.A := fun a ha => iffIff_2.2 ⟨ha, Subring.mem_top _⟩
  have hzvImpl : ∀ a, z.val a = s.val a := fun a => by rw [hz, pointEqIffIffEq, pointEqA]
  have hgood : ∀ w : FinitePlace F, (∀ c ∈ T, w c ≤ 1) → Δ.countSize.IsSmoothIsSaturatedCondition z w := fun w hw =>
    powBoundFilterCondition L K X Δ F F s (pointInProof_8 F) y T w hcen' hcoImpl (pointInProof_7 F)
      (fun j l => hdefImpl _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (j, l)))))
      (fun c hc => ⟨Subring.mem_top c, by rw [pointEqA]; exact hw c hc⟩)
  have hdec : BombieriLang.ArithmeticCondition_305 z subgroupInProof_4 := fun a ha => by
    rcases hcen'.1 a (hdefImpl a (by simp [DifferentiableOnBallCondition_2, ha])) with h | ⟨h, h0⟩
    · exact Or.inl (hzAImpl a h)
    · exact Or.inr ⟨hzAImpl _ h, by rw [hzvImpl, pointEq s h]; exact h0⟩
  obtain ⟨hAevalGtElim, hAlgebraMapHmaps, hStarIdentity_2⟩ := hbo F B φ y (algebraMap F L ∘ Q) hcp.1 hcen hmaps hMvPolynomialIdentity_14
  have hLogHeight_8 : ∀ a ∈ G₀, (a : K) ∈ z.A := fun a ha => hzAImpl _ (hAlgebraMapHmaps a ha (hdefImpl _ (by simp [DifferentiableOnBallCondition_2, ha])))
  have hq : ∀ q : ℚ, (q : K) ∈ z.A := fun q => by
    have e : (q : K) = algebraMap L K (algebraMap F L (q : F)) := by rw [map_ratCast, map_ratCast]
    rw [e]
    exact hzAImpl _ (hcen'.algebraMapEqC (q : F)).1
  have hLogHeight_11 : Q 0 ≠ 0 := fun h => hAevalGtElim (by simp [h])
  have hvImpl : ∀ i, z.val ((Y.x i / Y.x 0 : E) : K) = Q i / Q 0 := fun i => by
    have e1 : ((Y.x i / Y.x 0 : E) : K) = (Y.x i : K) := by rw [Y.x_zero, div_one]
    obtain ⟨h, hQi⟩ := hStarIdentity_2 i (hdefImpl _ (by simp [DifferentiableOnBallCondition_2]))
    have e2 : Q i = Q 0 * s.val (Y.x i : K) :=
      (algebraMap F L).injective (by rw [map_mul, pointEq s h]; exact hQi)
    rw [e1, hzvImpl, e2, mul_div_cancel_left₀ _ hLogHeight_11]
  have hL : 0 ≤ Real.log |(discr F : ℝ)| := logNonneg F
  have hW : 0 ≤ ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) :=
    Finset.sum_nonneg fun w _ => Real.log_nonneg (idealStrictBound w).le
  have hLogHeightEqSumNonneg_3 : 0 ≤ ∑ c ∈ T, logHeight₁ c := Finset.sum_nonneg fun c _ => zero_le_logHeight₁ c
  have hT : ∑ c ∈ T, logHeight₁ c ≤ d * ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    rw [← hd]
    exact hFactorialIdentity_2
  have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have htermImpl : ∀ i, logHeight₁ (Q i / Q 0) ≤ |C| * (1 + d) *
      (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := fun i => by
    have h1 := hC F z T hd hdec hLogHeight_8 hq hgood (Y.x i / Y.x 0)
      (hT₀ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h1
    rw [hvImpl] at h1
    have hClosedBallMembership : 0 ≤ 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c := by positivity
    have hXLeMax : 1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c ≤ (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) := by
      nlinarith
    calc logHeight₁ (Q i / Q 0) ≤ C * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) := h1
      _ ≤ |C| * (1 + Real.log |(discr F : ℝ)| + ∑ c ∈ T, logHeight₁ c) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hClosedBallMembership
      _ ≤ |C| * ((1 + d) * (1 + Real.log |(discr F : ℝ)| +
          ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ))) :=
          mul_le_mul_of_nonneg_left hXLeMax (abs_nonneg _)
      _ = _ := by ring
  have comapAlgebraMap_11 : Q = Q 0 • fun i => Q i / Q 0 := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  calc logHeight Q = logHeight (fun i => Q i / Q 0) := by
        conv_lhs => rw [comapAlgebraMap_11]
        exact logHeight_smul_eq_logHeight _ hLogHeight_11
    _ ≤ ∑ i, logHeight₁ (Q i / Q 0) := BombieriLang.LastTotalWeightTheory.heightBound_2 _
    _ ≤ ∑ _i : Fin (Y.M + 1), |C| * (1 + d) *
        (1 + Real.log |(discr F : ℝ)| + ∑ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)) :=
        Finset.sum_le_sum fun i _ => htermImpl i
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

end Arithmetic.GeneralTypeModels
