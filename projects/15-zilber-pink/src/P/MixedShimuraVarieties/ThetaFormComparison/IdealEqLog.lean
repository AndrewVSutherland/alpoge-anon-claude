import P.MixedShimuraVarieties.ThetaFormComparison.DynamicalSetting
import P.MixedShimuraVarieties.ThetaFormComparison.StarRingEndOfRealHom
import P.MixedShimuraVarieties.ThetaFormComparison.Den

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.commuteInProof
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.RankTransposeToCTheory SubmoduleFinAttributeCandData
open SiegelModularVarieties (matrixSymplecticGroup Pt matrixInProof_36)
open OptimalSubvarieties (bkImpl matrixInProof_12 analyticAtIdentity SubringSubalgebraCondition)
section
variable {n g r : ℕ} {D : Datum n} {μ₀ x : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
theorem existsUnivIdentityConvLhs (a : SubmoduleFrameSubalgebraEmbGraphData) (o : subgroupEquiv_4 D ℂ *ᵥ x = 0) : ∃ S, matrixZModIdentity e x = analyticAtIdentity 0 0 (comapIffValuation_3 e x) S := by
  obtain ⟨v, S, h⟩ := cartanMatrixIdentity e a.l.extInProof_7 (matrixEqOne_4 x)
  obtain ⟨S', h'⟩ := univIdentity_2 e a.l.extInProof_7 (prodEqMul x)
  have : matrixZModIdentity e x = analyticAtIdentity 0 0 v (S + S') := by
    conv_lhs => rw [← mulEqSubring (D := D) x, o, zero_add, map_add, h, h', addIdentity_262 _ _ _ _ a.l.extInProof_7]
    simp
  exact ⟨_, vIdentity_30 e this ▸ this⟩
theorem linearMapEqMvPolynomial_2 {q d : ℕ} (ε : Fin r → Fin q) (M : SubringSubalgebraCondition) {lam : Pt (g + r) →ₗ[ℂ] G D ℂ 2} (hl : ∀ T (s : G D ℂ 2), lam (Y e T s) = s)
    {subgroupEquiv_3 : MatrixMvPolynomialCondition g ℂ →ₗ[ℂ] Fin q → MatrixMvPolynomialCondition n ℂ} (hm : ∀ b, (∀ t, subgroupEquiv_3 b t ∈ G D ℂ 1) ∧
      scalarColumnImage e ε (subgroupEquiv_3 b) = fromRows (1 : Pt g) (0 : Pt g) *ᵥ b) (K : Matrix (Fin d) (Fin B.D.n) ℂ) (C₁ : Matrix (Fin n) (Fin d) ℂ)
    (T : Pt (g + r)) {Γ : FlipCondition n ℂ} {δ : FlipCondition B.D.n ℂ} {γ : matrixSymplecticGroup g ℂ} (ha : mvPolynomialInProof_5 ℂ e.α * Γ = δ * mvPolynomialInProof_5 ℂ e.α)
    (hr : ∀ x ∈ G D ℂ 1, ∃ S, matrixZModIdentity e (Γ *ᵥ x) = analyticAtIdentity 0 0 (γ * comapIffValuation_3 e x) S) (h2 : ∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) :
    LinearMap.det (nonUnitalSubalgebra e ε lam (K * mvPolynomialInProof_5 ℂ e.α) T ∘ₗ renameEqCoeff q Γ ∘ₗ RangeStepCondition_4 C₁ subgroupEquiv_3) =
      (K * δ * (mvPolynomialInProof_5 ℂ e.α * C₁)).det ^ q * (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly T) * γ * fromRows (1 : Pt g) (0 : Pt g)).det := by
  rw [linearMapIdentity_8 _ (renameEqCoeff q (K * δ * (mvPolynomialInProof_5 ℂ e.α * C₁))), linearMapEqDet, linearMapIdentity_8 _ (toLin' (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly T) * γ * fromRows (1 : Pt g) (0 : Pt g))),
    LinearMap.det_toLin', (LinearMap.ext fun c => funext fun t => ?_ : LinearMap.snd ℂ (MatrixMvPolynomialCondition g ℂ) _ ∘ₗ _ = LinearMap.id),
    LinearMap.det_id, mul_one]
  · change lam (Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (subgroupEquiv_3 0 t + c t)))) = c t
    rw [mulVec_zero, map_zero, Pi.zero_apply, zero_add, zero_add, h2 _ (c t).2, hl]
  · refine fun b c => funext fun i => ?_
    change ∑ j, Y e T (Γ *ᵥ (C₁ *ᵥ 0 + (subgroupEquiv_3 b (ε j) + c (ε j)))) _ _ = (_ *ᵥ b) i
    choose v S hvImpl using fun t => cartanMatrixIdentity e M ((hm b).1 t)
    choose S' hS using fun t => univIdentity_2 e M (c t).2
    choose S'' hT using fun t => hr _ ((hm b).1 t)
    rw [← mulVec_mulVec, ← (hm b).2, scalarColumnImageEqSum e ε hvImpl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mulVec_zero, zero_add, prodSingleGt, mulVec_add, h2 _ (c _).2, map_add, hT, hS, addIdentity_262 _ _ _ _ M, add_zero, add_zero, add_zero, matrixIdentity_440,
      Matrix.mul_assoc, vIdentity_30 e (hvImpl _)]
  · refine fun x y => funext fun t => ?_
    change (K * mvPolynomialInProof_5 ℂ e.α) *ᵥ Γ *ᵥ (C₁ *ᵥ x t + (subgroupEquiv_3 y.1 t + y.2 t)) = _ *ᵥ x t
    rw [mulVec_mulVec, Matrix.mul_assoc, ha]
    simp only [← mulVec_mulVec, mulVec_add, mvPolynomialEqZero_17 e ((hm _).1 _), mvPolynomialEqZero_17 e (y.2 t).2, mulVec_zero, add_zero]
end

theorem idealEqLog (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (auImpl : SubfieldCountableCondition) : PtsTailGtCondition := fun n D μ₀ h₀ g r B 𝔲 e => by
  obtain ⟨M1Impl, M2, M3Impl, NumberFieldValuationCondition, l1, l2Impl, hc⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨a.l.extInProof_7, a.l.extInProof_10, a.l.extInProof_8, a.l.extInProof_9, a.G.f.coefficientNormInProof_4, a.G.f.coeffX, x.hc⟩
  obtain ⟨q, ε, q0, hε, hs⟩ : ∃ (q : ℕ) (ε : Fin r → Fin q), (0 < q ∧ q ≤ r + 1) ∧ Function.Injective ε ∧
      ∀ t, (∃ j, ε j = t) ∨ IsEmpty (Fin r) := by
    cases r with
    | zero => exact ⟨1, isEmptyElim, ⟨one_pos, le_rfl⟩, fun j => isEmptyElim j, fun _ => .inr inferInstance⟩
    | succ r => exact ⟨_, id, ⟨r.succ_pos, Nat.le_succ _⟩, fun _ _ => id, fun t => .inl ⟨t, rfl⟩⟩
  obtain ⟨B₀, _, d, c₀, c0, -, ⟨C, hC⟩, fr⟩ := x.existsIdealSpan B.D
  replace hC : ∀ F : Matrix _ _ ℂ, d F = (C * F).det := hC
  obtain ⟨β, hβ⟩ := mvPolynomialEqOne_7 e
  obtain ⟨subgroupEquiv_3, hm⟩ := subgroupEquivEqFromRows e ε hε
  obtain ⟨lam, hl⟩ := lamEqS e M1Impl
  have top : ∀ (F : Matrix (Fin B.D.n) (Fin (PureShimura.complexDimension B.D.L B.D.y₀)) ℂ) (δ δ' : FlipCondition B.D.n ℂ), δᵀ * isKillingDistinct B.D.L ℂ * δ = isKillingDistinct B.D.L ℂ → δ * δ' = 1 →
      (Fᵀ * isKillingDistinct B.D.L ℂ * δ * (mvPolynomialInProof_5 ℂ e.α * (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)))).det = (C * (δ' * F)).det := fun F δ δ' a b => by
    have : isKillingDistinct B.D.L ℂ * δ = δ'ᵀ * isKillingDistinct B.D.L ℂ := by
      conv_rhs => rw [← a, ← mul_assoc, ← mul_assoc, ← transpose_mul, b, transpose_one, one_mul]
    rw [← Matrix.mul_assoc (mvPolynomialInProof_5 ℂ e.α), hβ, Matrix.one_mul, Matrix.mul_assoc Fᵀ, this, ← Matrix.mul_assoc Fᵀ, Matrix.mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (detNeZero B.D.mem).isUnit, ← transpose_mul, ← transpose_mul, det_transpose]
  have d1 : ∀ y ∈ B.D.X, (C * mvPolynomialInProof_2.starIdentity_3 B.D B₀ y).det = 1 := fun y m => by
    obtain ⟨-, u, a, b, c⟩ := (fr y m).2.2.2.2.2 _ (fr y m).1
    replace b : mvPolynomialInProof_2.starIdentity_3 B.D B₀ y = mvPolynomialInProof_2.starIdentity_3 B.D B₀ y * u := b
    rw [hC] at c
    have := c
    rw [congrArg (C * ·) b, ← Matrix.mul_assoc, det_mul] at this
    exact mul_right_cancel₀ a (this.trans (one_mul _).symm)
  have d0 : ∀ μ ∈ hermitianDomain D μ₀, LinearMap.det (nonUnitalSubalgebra e ε lam ((mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ).2)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) (e.σ μ).1 ∘ₗ
      RangeStepCondition_4 (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)) subgroupEquiv_3) = 1 := fun μ h => by
    rw [← LinearMap.id_comp (RangeStepCondition_4 _ _), show LinearMap.id = renameEqCoeff q (1 : FlipCondition n ℂ) from
      LinearMap.ext fun _ => funext fun _ => (one_mulVec _).symm, linearMapEqMvPolynomial e ε M1Impl hl hm _ _ _ (δ := 1) (γ := 1) (b₀ := 0) (by simp)
      (fun x v S k => by simp [k, bkImpl]), top _ 1 1 (by simp) (one_mul _), Matrix.one_mul, d1 _ (mvPolynomialEqComapIdentity e h).2.1, matrixInProof_36]
    simp [fromCols_mul_fromRows]
  have A := fun μ F (f : IsFrame D μ₀ μ F) => linearMapIdentity_13 (renameEqCoeff q (of F)ᵀ) _ _ (fun p =>
    (matrixZModEqOne (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)).elim fun R a =>
      ⟨renameEqCoeff q R p, funext fun t => by rw [matrixLinearMapEq, matrixLinearMapEq, mulVec_mulVec, a, one_mulVec]⟩)
    (lamIff_2 e ε M1Impl hl NumberFieldValuationCondition l1 hc auImpl h₀ hs f (fr _ (mvPolynomialEqComapIdentity e f.1).2.1).1) ((d0 μ f.1).trans_ne one_ne_zero)
  obtain ⟨κ⟩ := let ⟨_, l, _⟩ := (isAlgebraicFieldDual a x auImpl n D μ₀ h₀ g r B 𝔲 e _ (mem_connectedComponentIn h₀)).2; (A _ _ l).1
  obtain ⟨s, ev⟩ := mNePolynomial (κ := Fin n × Fin (complexDimension D μ₀))
    { toFun c := renameEqCoeff q (of fun i j => c (i, j))ᵀ ∘ₗ RangeStepCondition_4 (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)) subgroupEquiv_3 ∘ₗ κ.toLinearMap
      map_add' a b := LinearMap.ext fun _ => funext fun _ => add_mulVec (of fun i j => a (i, j))ᵀ (of fun i j => b (i, j))ᵀ _
      map_smul' t a := LinearMap.ext fun _ => funext fun _ => smul_mulVec t (of fun i j => a (i, j))ᵀ _ }
  replace ev : ∀ F, mvPolynomialInProof_9 s F = LinearMap.det (renameEqCoeff q Fᵀ ∘ₗ RangeStepCondition_4 (β * ((isKillingDistinct B.D.L ℂ)⁻¹ * Cᵀ)) subgroupEquiv_3 ∘ₗ κ.toLinearMap) := fun _ => ev _
  choose c k using fun μ F f => (A μ F f).2 κ
  have h1 : ∀ μ F f, 1 = c μ F f * mvPolynomialInProof_9 s (of F) := fun μ F f => ((d0 μ f.1).symm.trans (k μ F f LinearMap.id)).trans (by rw [ev]; rfl)
  have key : ∀ μ F, IsFrame D μ₀ μ F → ∀ (Γ : FlipCondition n ℂ) (δ δ' : FlipCondition B.D.n ℂ) (γ : matrixSymplecticGroup g ℂ), mvPolynomialInProof_5 ℂ e.α * Γ = δ * mvPolynomialInProof_5 ℂ e.α → δ * δ' = 1 → MvPolynomialIsHomogeneousCondition B.D.L δ →
      (∀ x ∈ G D ℂ 1, ∃ S, matrixZModIdentity e (Γ *ᵥ x) = OptimalSubvarieties.analyticAtIdentity 0 0 (γ * comapIffValuation_3 e x) S) → (∀ s ∈ G D ℂ 2, Γ *ᵥ s = s) → mvPolynomialInProof_9 s (Γᵀ * of F) =
        (C * (δ' * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ).2)).det ^ q * (matrixInProof_36 (OptimalSubvarieties.rankLeMinpoly (e.σ μ).1) * γ * fromRows (1 : Pt g) (0 : Pt g)).det * mvPolynomialInProof_9 s (of F) :=
    fun μ F f Γ δ δ' γ ha i hδ hr h2 => by
      have h2 := (linearMapEqMvPolynomial_2 e ε M1Impl hl hm _ _ _ ha hr h2).symm.trans (k μ F f (renameEqCoeff q Γ))
      rw [← LinearMap.comp_assoc, ← mulEqLinearMap, ← transpose_transpose Γ, ← transpose_mul, ← ev, top _ _ _ (hδ.isKillingDistinct i) i] at h2
      exact (fun (a b c X : ℂ) (u : 1 = c * a) (v : X = c * b) => show b = X * a by linear_combination b * u - a * v) _ _ _ _ (h1 μ F f) h2
  refine ⟨q, s, q0, fun F u => by
    rw [ev, ev, transpose_mul, mulEqLinearMap, LinearMap.comp_assoc, LinearMap.det_comp, linearMapEqDet, det_transpose],
    fun μ F f z => by simpa [z] using h1 μ F f, fun μ F f => ?_, fun μ F f t m => ?_, fun μ F f => ?_⟩
  · rintro γ β' δ matrixInProof hδ ha hr μ' h' (rfl : μ = idealIdentity ℂ γ *ᵥ μ')
    replace h1 := h1 _ F f
    replace k := k _ F f
    generalize c _ F f = c at h1 k
    obtain ⟨finsuppAntidiagIffDegree, ha, γ₀, b₀, hr, h4⟩ := matrixEqExp e M2 M3Impl NumberFieldValuationCondition l2Impl matrixInProof hδ ha hr h'
    have h2 := (linearMapEqMvPolynomial e ε M1Impl hl hm _ _ _ ha hr).symm.trans (k (renameEqCoeff q (idealIdentity ℂ γ)))
    rw [← LinearMap.comp_assoc, ← mulEqLinearMap, ← transpose_transpose (idealIdentity ℂ γ), ← transpose_mul, ← ev, transpose_transpose,
      top _ _ _ (idealIdentityIdentity_4 hδ) (idealIdentityIdentity δ).1, finsuppAntidiagIffDegree] at h2
    have my := (mvPolynomialEqComapIdentity e h').2.1
    have hMeasurableIdentity : arithmeticAction δ (e.σ μ').2 ∈ B.D.X := hδ.2.subset ⟨_, my, rfl⟩
    obtain ⟨-, u, -, b, du⟩ := (fr _ hMeasurableIdentity).2.2.2.2.2 (idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2 :) ⟨hMeasurableIdentity, by
      change (ad B.D.L ℝ (arithmeticAction δ (e.σ μ').2)).map ofReal * (idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2) = I • (idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2)
      rw [← comapIdentityEqOfRealHom, comapIdentityEqIdealIdentity, ← Matrix.mul_assoc, ← idealIdentityIdentity_3 hδ, Matrix.mul_assoc, comapIdentityEqOfRealHom, ← Matrix.mul_smul]
      exact congrArg _ (fr _ my).1.2.1,
      (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse (idealIdentityIdentity δ).1)).trans (fr _ my).1.2.2⟩
    replace b : idealIdentity ℂ δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2 = mvPolynomialInProof_2.starIdentity_3 B.D B₀ (arithmeticAction δ (e.σ μ').2) * u := b
    have h3 : (C * (idealIdentity ℂ δ⁻¹ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (arithmeticAction δ (e.σ μ').2))).det * B.D.castGt (idealIdentity ℂ δ) (e.σ μ').2 = 1 := by
      rw [← (fr _ my).2.2.2.2.1, du, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc (idealIdentity ℂ δ⁻¹), (idealIdentityIdentity δ).2,
        Matrix.one_mul, d1 _ my]
    have fin : ∀ s s' c X j m t : ℂ, 1 = c * s → X ^ q * m = c * s' → X * j = 1 → m * t = 1 → s' * t * j ^ q = s :=
      fun s s' c X j m t h1 h2 h3 h4 => by
        have : X ^ q * j ^ q = 1 := by rw [← mul_pow, h3, one_pow]
        linear_combination s' * t * j ^ q * h1 - s * t * j ^ q * h2 + s * m * t * this + s * h4
    exact ⟨finsuppAntidiagIffDegree, fin _ _ _ _ _ _ _ h1 h2 h3 h4⟩
  · rw [key μ F f _ 1 1 1 (by rw [Matrix.mul_add, mvPolynomialIdentity_246, mvPolynomialEqZero_17 e (k := 1) m, valueEqZero]; simp) (one_mul _) (fun _ => by simp)
      (fun x u => by rw [add_mulVec, one_mulVec, valueEqZero_108 m u, add_zero, Matrix.one_mul]; exact existsUnivIdentityConvLhs e a (subgroupEquivEqBinaryPolynomial u).1)
      (fun x u => by rw [add_mulVec, one_mulVec, valueEqZero_90 m u, add_zero]), Matrix.one_mul, d1 _ (mvPolynomialEqComapIdentity e f.1).2.1, matrixInProof_36]
    simp [fromCols_mul_fromRows]
  rintro A h μ' h' (rfl : μ = matrixInProof_12 A *ᵥ μ')
  obtain ⟨δ, δ', ha, i, hδ, re⟩ := endInProof_2 e h₀ h
  obtain ⟨γ, g1, g2, continuousLinearMapInProof⟩ := gam e a (existsUnivIdentityConvLhs e a) h₀ h
  have my := (mvPolynomialEqComapIdentity e h').2.1
  have hMeasurableIdentity := (mvPolynomialEqComapIdentity e f.1).2.1
  have eyImpl : comapIdentity (e.σ (matrixInProof_12 A *ᵥ μ')).2 = δ *ᵥ comapIdentity (e.σ μ').2 := by
    rw [((e.pt _ _).1 ⟨f.1, rfl⟩).2.1, ((e.pt _ _).1 ⟨h', rfl⟩).2.1, mulVec_smul, mulVec_mulVec, mulVec_mulVec]
    exact congrArg (I • · *ᵥ μ') ha
  have m := matrixEqDet_13 l1 (τ := OptimalSubvarieties.rankLeMinpoly (e.σ (matrixInProof_12 A *ᵥ μ')).1) (τ' := OptimalSubvarieties.rankLeMinpoly (e.σ μ').1) (mvPolynomialEqComapIdentity e f.1).1.2 (mvPolynomialEqComapIdentity e h').1.2 g1 (continuousLinearMapInProof _ h')
  erw [key _ F f (matrixInProof_12 A) δ δ' (matrixInProof_12 γ) ha i hδ (fun x u => g2 x (subgroupEquivEqBinaryPolynomial u).1 ▸ existsUnivIdentityConvLhs e a (hi0Impl h₀ h (subgroupEquivEqBinaryPolynomial u).1)) fun _ => S.isCartanSubalgebraEqC h.2.2.1]
  generalize (e.σ (matrixInProof_12 A *ᵥ μ')) = z at *
  obtain ⟨-, u, -, b, -⟩ := (fr _ hMeasurableIdentity).2.2.2.2.2 (δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2 :) ⟨hMeasurableIdentity, by
    change (ad B.D.L ℝ z.2).map ofReal * (δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2) = I • (δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2)
    rw [← comapIdentityEqOfRealHom, eyImpl, ← Matrix.mul_assoc, ← hδ, Matrix.mul_assoc, comapIdentityEqOfRealHom, ← Matrix.mul_smul]
    exact congrArg _ (fr _ my).1.2.1,
    (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse i)).trans (fr _ my).1.2.2⟩
  replace b : δ * mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ μ').2 = mvPolynomialInProof_2.starIdentity_3 B.D B₀ z.2 * u := b
  have h3 : ‖(C * (δ' * mvPolynomialInProof_2.starIdentity_3 B.D B₀ z.2)).det‖ * ‖u.det‖ = 1 := by
    rw [← norm_mul, ← det_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← b, ← Matrix.mul_assoc δ', mul_eq_one_comm.1 i,
      Matrix.one_mul, d1 _ my, norm_one]
  have h4 : AutomorphicForms.cardEqT B.D (e.σ μ').2 = ‖u.det‖ ^ 2 * AutomorphicForms.cardEqT B.D z.2 := mul_left_cancel₀ c0.ne' (by
    rw [mul_left_comm, ← (fr _ my).2.2.2.1, ← (fr _ hMeasurableIdentity).2.2.2.1]
    conv_lhs => rw [← hδ.isKillingDistinct i]
    rw [← re, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← conjTranspose_mul, Matrix.mul_assoc _ δ, b, conjTranspose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc, det_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, det_mul, det_conjTranspose, norm_mul, norm_mul, norm_star]
    ring)
  rw [h4, detLaw, detLaw, ← m, norm_mul, norm_mul, norm_pow]
  exact (fun (X m S Y U γ : ℝ) (h : (X * U) ^ (2 * q) = 1) => show (X ^ q * m * S) ^ 2 * (Y * (U ^ 2 * γ) ^ q) = S ^ 2 * (m ^ 2 * Y * γ ^ q) by
    linear_combination (m ^ 2 * S ^ 2 * Y * γ ^ q) * h) _ _ _ _ _ _ (by rw [h3, one_pow])
end MixedShimuraBounds.commuteInProof
