import P.MixedShimuraVarieties.ThetaFormComparison.ZeroMulVecToC

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace MixedShimura.RankTransposeToCTheory
open Matrix Complex PureShimura PureShimura.L MixedShimura.S SubmoduleFinAttributeCandData
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData matrixInProof_36 matrixInProof_37)
open OptimalSubvarieties (analyticAtIdentity bkImpl subringInProof_9 subalgebraInProof_3 SubringSubalgebraCondition CharZeroSymplecticGroupCondition MorGtIsSymmCondition DetMatrixCondition e3Impl matrixInProof_12)
variable {n g r k : ℕ} {D : Datum n} {μ₀ μ x y s s' : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)

section
variable (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D)
include auImpl h₀
theorem detNeMul {F F' : FrameMatrix D μ₀} (f : IsFrame D μ₀ μ F) (f' : IsFrame D μ₀ μ F') :
    ∃ u : FlipCondition (complexDimension D μ₀) ℂ, u.det ≠ 0 ∧ of F' = of F * u := by
  have k : ∀ {F F' : FrameMatrix D μ₀}, IsFrame D μ₀ μ F → IsFrame D μ₀ μ F' → ∃ (R : Matrix (Fin n) (Fin (complexDimension D μ₀)) ℂ) (u : FlipCondition (complexDimension D μ₀) ℂ),
      (of F)ᵀ * R = 1 ∧ of F' = of F * u := fun {F F'} f f' => by
    obtain ⟨R, a⟩ := matrixZModEqOne (((rank_transpose _).trans f.2.2).trans (Fintype.card_fin _).symm)
    refine ⟨R, ((of F')ᵀ * R)ᵀ, a, transpose_injective (aEqB_2 fun x => ?_)⟩
    rw [transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, addIff_15 auImpl h₀ f',
      ← addIff_15 auImpl h₀ f, mulVec_sub, mulVec_mulVec ((of F)ᵀ *ᵥ x), a, one_mulVec, sub_self]
  obtain ⟨R, u, a, b⟩ := k f f'
  obtain ⟨-, u', -, b'⟩ := k f' f
  replace a := congrArg transpose a
  rw [transpose_mul, transpose_transpose, transpose_one] at a
  exact ⟨u, (isUnit_det_of_right_inverse (B := u') (by
    rw [← one_mul u, ← a, Matrix.mul_assoc Rᵀ, ← b, Matrix.mul_assoc, ← b'])).ne_zero, b⟩
theorem existsFrame (h : μ ∈ hermitianDomain D μ₀) : ∃ F, IsFrame D μ₀ μ F := by
  have : Module.finrank ℂ (LinearMap.ker (ad D.L ℂ μ + 1)ᵀ.mulVecLin) = complexDimension D μ₀ := by
    have a := (ad D.L ℂ μ + 1)ᵀ.mulVecLin.finrank_range_add_finrank_ker
    have b := finrankLeMinpoly auImpl h₀ h
    rw [← rank_transpose] at b
    rw [Module.finrank_fin_fun] at a
    unfold rank at b
    omega
  let b := Module.finBasisOfFinrankEq ℂ _ this
  refine ⟨fun i j => (b j).1 i, h, Matrix.ext fun i j => eq_neg_of_add_eq_zero_left ?_, (rank_transpose _).symm.trans
    ((LinearIndependent.rank_matrix (b.linearIndependent.map' _ (Submodule.ker_subtype _))).trans (Fintype.card_fin _))⟩
  have : ∀ z, (ad D.L ℂ μ + 1)ᵀ *ᵥ z = 0 → (ad D.L ℂ μ)ᵀ *ᵥ z + z = 0 := fun z a => by
    rwa [transpose_add, transpose_one, add_mulVec, one_mulVec] at a
  exact congrFun (this _ (b j).2) i
theorem mvPolynomialIdentity_301 (NumberFieldValuationCondition : DetMatrixCondition) (hc : Lie.PtsBijOnCondition) (existsIdealSpan : mvPolynomialInProof_2.SubringAddSubgroupCondition) (h : μ ∈ hermitianDomain D μ₀) :
    ∃ L : Matrix (Fin n) (Fin (complexDimension D μ₀)) (MvPolynomial (OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n) ℂ),
      IsFrame D μ₀ μ (L.map (MvPolynomial.eval (contDiffAtEqFderiv (e.σ μ))) :) ∧ ∀ ν ∈ hermitianDomain D μ₀,
        (ad D.L ℂ ν)ᵀ * L.map (MvPolynomial.eval (contDiffAtEqFderiv (e.σ ν))) = -L.map (MvPolynomial.eval (contDiffAtEqFderiv (e.σ ν))) := by
  obtain ⟨B₀, _, _, _, -, -, -, fr⟩ := existsIdealSpan B.D
  obtain ⟨F, f⟩ := existsFrame auImpl h₀ h
  let T := fun c : OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ => (of fun i j => c (.inl (i, j)) : Pt (g + r))
  let N := fun c : OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ => fromRows ((B.D.e2 (c ∘ .inr) * of B₀)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α)
    (of fun (p : OptimalSubvarieties.AlgebraicNumbersCondition (g + r)) a => Y e (T c) (Pi.single a 1) p.1 p.2)
  have ap : ∀ ν x, N (contDiffAtEqFderiv (e.σ ν)) *ᵥ x = Sum.elim (((mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ ν).2)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α) *ᵥ x)
      fun p => Y e (e.σ ν).1 x p.1 p.2 := fun ν x => (fromRows_mulVec _ _ _).trans (congrArg _ (funext fun p => by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    simp only [mulVec, dotProduct, of_apply, Matrix.sum_apply, map_smul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _))
  have n0 : ∀ ν ∈ hermitianDomain D μ₀, N (contDiffAtEqFderiv (e.σ ν)) * (ad D.L ℂ ν + 1) = 0 := fun ν m => aEqB_2 fun z => by
    have : (mvPolynomialInProof_2.starIdentity_3 B.D B₀ (e.σ ν).2)ᵀ * isKillingDistinct B.D.L ℂ * mvPolynomialInProof_5 ℂ e.α * (ad D.L ℂ ν + 1) = 0 := mvPolynomialEqZero_29 e m (fr _ (mvPolynomialEqComapIdentity e m).2.1).1
    rw [← mulVec_mulVec, ap, mulVec_mulVec, this, addEqZero_8 e NumberFieldValuationCondition m]
    ext (i | i) <;> simp
  obtain ⟨k, hk⟩ := cardEqAlgebraMap (toLin' (of F)ᵀ) (toLin' (N (contDiffAtEqFderiv (e.σ μ)))) fun x z => by
    obtain ⟨x', w, a, rfl⟩ := split e NumberFieldValuationCondition h x
    rw [toLin'_apply, mulVec_add, mulVec_mulVec, n0 μ h, zero_mulVec, add_zero, ap] at z
    rw [expEqX e (valueEqZero_676 e NumberFieldValuationCondition h a (Matrix.ext fun i j => congrFun z (.inr (i, j))))
      (mvPolynomialEqZero_35 e h (fr _ (mvPolynomialEqComapIdentity e h).2.1).1 hc a (funext fun i => congrFun z (.inl i))), zero_add]
    exact (addIff_15 auImpl h₀ f).2 ⟨w, rfl⟩
  have pa : submonoidInProof_3 fun c : OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ => ad B.D.L ℂ (c ∘ .inr) :=
    (submonoidInProof_3.natDegreeNeEval (matrixInProof_14 B.D.L ℂ ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)).congr fun c => (matrixIdentity_13 _).symm
  have valuationLtOne_3 : submonoidInProof_3 fun c : OptimalSubvarieties.AlgebraicNumbersCondition (g + r) ⊕ Fin B.D.n → ℂ => B.D.e2 (c ∘ .inr) :=
    (((submonoidInProof_3.k 1).add pa).add ((submonoidInProof_3.k ((2 : ℂ)⁻¹ • 1)).mul (pa.mul pa))).congr fun c => by rw [Dt.e2, smul_one_mul, pow_two]
  have lieInProof_7 : submonoidInProof_3 fun c => matrixInProof_36 (T c) := .existsNeZeroInjective (by
    rintro i (j | j)
    exacts [⟨.C ((1 : Pt _) i j), fun _ => MvPolynomial.eval_C _⟩, ⟨-.X (.inl (i, j)), fun _ => by simp [matrixInProof_36, T]⟩])
  have powBoundInProof_76 : submonoidInProof_3 fun c => matrixInProof_37 (T c) := .existsNeZeroInjective (by
    rintro (i | i) j
    exacts [⟨.X (.inl (i, j)), fun _ => MvPolynomial.eval_X _⟩, ⟨.C ((1 : Pt _) i j), fun _ => MvPolynomial.eval_C _⟩])
  have filterIdentity : submonoidInProof_3 N := .existsNeZeroInjective (by
    rintro (i | p) a
    exacts [(((valuationLtOne_3.mul (.k (of B₀))).algebraicIndependentEqZero.mul (.k (isKillingDistinct B.D.L ℂ))).mul (.k (mvPolynomialInProof_5 ℂ e.α))).mvPolynomialIdentity_293 i a,
      ((lieInProof_7.mul (.k (matrixZModIdentity e (Pi.single a 1)))).mul powBoundInProof_76).mvPolynomialIdentity_293 p.1 p.2])
  obtain ⟨L, hL⟩ := ((submonoidInProof_3.k (LinearMap.toMatrix' k)).mul filterIdentity).algebraicIndependentEqZero
  refine ⟨L, ?_, fun ν m => ?_⟩
  · have : (of F)ᵀ = LinearMap.toMatrix' k * N (contDiffAtEqFderiv (e.σ μ)) := aEqB_2 fun x => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact hk x
    rw [hL]; beta_reduce; rw [← this]; exact f
  · have := n0 ν m
    rw [Matrix.mul_add, Matrix.mul_one, add_eq_zero_iff_eq_neg] at this
    rw [hL, ← transpose_mul, Matrix.mul_assoc, this, Matrix.mul_neg, transpose_neg]
end
theorem logHeightBound {a b E : Type} [Fintype a] [Fintype b] [NormedAddCommGroup E] [NormedSpace ℂ E] (Λ : Matrix a b ℂ →ₗ[ℂ] E) :
    ∃ K, 0 ≤ K ∧ ∀ m : Matrix a b ℝ, ‖Λ (matrixInProof_12 m)‖ ≤ K * ∑ i, ∑ j, |m i j| := by
  classical
  refine ⟨∑ p : a × b, ‖Λ (single p.1 p.2 1)‖, by positivity, fun m => ?_⟩
  rw [matrix_eq_sum_single (matrixInProof_12 m), map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => ?_
  rw [map_sum, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun j _ => ?_
  rw [← mul_one (matrixInProof_12 m i j), ← smul_eq_mul, ← smul_single, map_smul, norm_smul, mul_comm]
  exact mul_le_mul (Finset.single_le_sum (f := fun p : a × b => ‖Λ (single p.1 p.2 1)‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_univ (i, j))) (norm_real _).le (norm_nonneg _) (by positivity)
theorem comapIdentityIdentity_15 (h : s ∈ G D ℂ k) : re ∘ s ∈ G D ℝ k ∧ im ∘ s ∈ G D ℝ k := by
  rw [iffSubmoduleMemIInf, ← mapMatrixIdentity_15 ofRealHom] at h
  refine ⟨iffSubmoduleMemIInf.2 (funext fun i => ?_), iffSubmoduleMemIInf.2 (funext fun i => ?_)⟩
  · simpa [mulVec, dotProduct] using congrArg re (congrFun h i)
  · simpa [mulVec, dotProduct] using congrArg im (congrFun h i)
theorem isCartanSubalgebraEqC {a : FlipCondition n ℝ} (h : ArithmeticActionCondition_2 D μ₀ a) (m : s ∈ G D ℂ 2) : a.map ofReal *ᵥ s = s := by
  rw [existsComapIdentityOfReal s, mulVec_add, mulVec_smul, ← comapIdentityEqOfReal, ← comapIdentityEqOfReal, h.2.2.1 _ (comapIdentityIdentity_15 m).1, h.2.2.1 _ (comapIdentityIdentity_15 m).2]
theorem ofRealEqComapIdentity (t : MatrixMvPolynomialCondition n ℝ) : (1 + ad D.L ℝ t).map ofReal = 1 + ad D.L ℂ (comapIdentity t) := by
  rw [Matrix.map_add _ ofReal_add, Matrix.map_one _ ofReal_zero ofReal_one, comapIdentityEqOfRealHom]
theorem mulIdentityAddIdentity (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D) {t : MatrixMvPolynomialCondition n ℝ} (m : t ∈ G D ℝ 2) : ArithmeticActionCondition_2 D μ₀ (1 + ad D.L ℝ t) := by
  have c : comapIdentity t ∈ G D ℂ 2 := generalLinearGroupMembership ofRealHom m
  refine ⟨(isUnit_det_of_right_inverse (addEqOne_10 m).2).ne_zero, (addEqOne_10 m).1, fun s q => by
    rw [add_mulVec, one_mulVec, valueEqZero_90 m q, add_zero], ?_⟩
  rw [ofRealEqComapIdentity]
  exact (Set.image_subset_iff.2 fun μ q => ((auImpl n D μ₀ h₀).2.1 μ q).1 _ c).antisymm fun μ q =>
    ⟨_, ((auImpl n D μ₀ h₀).2.1 μ q).1 _ (neg_mem c), (mulVec_mulVec _ _ _).trans (by rw [(addEqOne_10 c).2, one_mulVec])⟩
theorem starEqComapIdentity {m : ℕ} (t : MatrixMvPolynomialCondition m ℝ) : star (comapIdentity t) = comapIdentity t := funext fun _ => conj_ofReal _
section
variable (M1Impl : SubringSubalgebraCondition) (NumberFieldValuationCondition : DetMatrixCondition) (l1 : SiegelModularVarieties.coefficientNormImpl)
include M1Impl NumberFieldValuationCondition l1
theorem zzImpl (h : μ ∈ hermitianDomain D μ₀) : matrixZModIdentity e (ad D.L ℂ μ *ᵥ star μ) = analyticAtIdentity 0 0 0 ((2 * I) • matrixInProof_12 ((OptimalSubvarieties.ssImpl (e.σ μ).1).map im)) ∧
    ad D.L ℂ μ *ᵥ star μ ∈ G D ℂ 2 := by
  have a : mvPolynomialInProof_5 ℂ e.α *ᵥ ad D.L ℂ μ *ᵥ star μ = 0 := by
    rw [mvPolynomialIdentity_220, show mvPolynomialInProof_5 ℂ e.α *ᵥ star μ = star (mvPolynomialInProof_5 ℂ e.α *ᵥ μ) by ext; simp [mvPolynomialInProof_5, mulVec, dotProduct], (mvPolynomialEqComapIdentity e h).2.2.1, star_smul,
      starEqComapIdentity, matrixMapSmulEq, smul_mulVec, mulVec_smul, valueEqZero_5, smul_zero, smul_zero]
  refine (and_iff_left_of_imp fun b => inj e ((artinLSeriesCutOutInWeight e M1Impl spanIdentity_13 b).trans ?_) ?_).2 ?_
  · rw [map_smul, b, mulIdentity_239 _ _ _ _ M1Impl]; simp
  · rw [W, mvPolynomialIdentity_220, mulVec_smul, a, mulVec_zero, smul_zero]
  have c : -(2 * I) • matrixZModIdentity e (star μ) = (OptimalSubvarieties.grImpl (e.σ μ).1).map (starRingEnd ℂ) := by
    rw [(mvPolynomialEqComapIdentity e h).2.2.2]; ext; simp [matrixZModIdentity, Fintype.linearCombination_apply, Matrix.sum_apply, OptimalSubvarieties.toC, map_ofNat]
  refine smul_right_injective _ countInProof (smul_right_injective _ (neg_ne_zero.2 countInProof) ?_)
  have p := matrixInProof_471 e l1 h
  have q := (NumberFieldValuationCondition g r _ (mvPolynomialEqComapIdentity e h).1).2.2.1
  beta_reduce
  rw [← mulIdentity_238 e h, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, c, mulIdentity_239 _ _ _ _ M1Impl, mulIdentity_239 _ _ _ _ M1Impl]
  generalize (e.σ μ).1 = T at *
  have q' : (OptimalSubvarieties.grImpl T).map (starRingEnd ℂ) = analyticAtIdentity (-I) (matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly T))) (-I • matrixInProof_12 (OptimalSubvarieties.morGt T) - matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly T) * OptimalSubvarieties.morGt T))
      (-(2 * I) • (OptimalSubvarieties.ssImpl T - (2 * I) • matrixInProof_12 ((OptimalSubvarieties.ssImpl T).map im)) - (2 : ℂ)⁻¹ • matrixInProof_12 (bkImpl (OptimalSubvarieties.morGt T) (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly T) * OptimalSubvarieties.morGt T))) := by
    rw [q, mulIdentitySurjectiveEq, conj_I]
    congr 1 <;> ext i j <;> simp [matrixInProof_12, map_ofNat]
    linear_combination (norm := (push_cast; ring1)) -sub_conj (OptimalSubvarieties.ssImpl T i j)
  rw [q', q, ((M1Impl g r).1 ℂ _ _ 0 _ _ _ _ _ _).2.2.2.2 p p, show matrixInProof_12 (bkImpl _ _) = bkImpl (matrixInProof_12 _) (matrixInProof_12 _) from matrixMapSubEq ofRealHom _ _,
    show matrixInProof_12 (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly T) * OptimalSubvarieties.morGt T) = matrixInProof_12 _ * matrixInProof_12 _ from ofRealIdentity_25 _ _]
  congr 1
  · simp
  · simp
  · simp only [Matrix.mul_sub, Matrix.mul_smul]; module
  · simp only [bkImpl, transpose_sub, transpose_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul]; module
theorem existsComapIdentityOfReal_2 (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D) : ∃ (l : matrixSymplecticGroup (g + r) ℂ × MatrixMvPolynomialCondition B.D.n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ) (C : ℝ), ∀ μ ∈ hermitianDomain D μ₀,
    μ = l (OptimalSubvarieties.grImpl (e.σ μ).1, comapIdentity (e.σ μ).2) ∧ ∃ a t, ArithmeticActionCondition_2 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • comapIdentity t ∧
      ‖t‖ ≤ C * (1 + ∑ i, ∑ j, |(OptimalSubvarieties.ssImpl (e.σ μ).1 i j).im|) ∧ ∀ F, IsFrame D μ₀ μ₀ F → IsFrame D μ₀ (a.map ofReal *ᵥ μ₀)
        ((a⁻¹.map ofReal)ᵀ * of F :) ∧ IsFrame D μ₀ μ ((1 + ad D.L ℂ (-(I • comapIdentity t)))ᵀ * ((a⁻¹.map ofReal)ᵀ * of F) :) := by
  obtain ⟨l, hl⟩ := (LinearMap.prod ((2 * I) • matrixZModIdentity e) (I • (mvPolynomialInProof_5 ℂ e.α).mulVecLin)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun x z => expEqX e ((smul_eq_zero.1 (congrArg Prod.fst z)).resolve_left countInProof)
      ((smul_eq_zero.1 (congrArg Prod.snd z)).resolve_left I_ne_zero))
  replace hl : ∀ x, l ((2 * I) • matrixZModIdentity e x, I • mvPolynomialInProof_5 ℂ e.α *ᵥ x) = x := LinearMap.congr_fun hl
  let E : subalgebraInProof_3 r ℂ →ₗ[ℂ] matrixSymplecticGroup (g + r) ℂ :=
    { toFun S := analyticAtIdentity 0 0 0 ((2 * I) • S)
      map_add' _ _ := by simp [addIdentity_262 _ _ _ _ M1Impl]
      map_smul' t _ := by simp [mulIdentity_239 _ _ _ _ M1Impl, smul_comm t] }
  let Λ := l ∘ₗ LinearMap.inl ℂ _ _ ∘ₗ E
  obtain ⟨K, K0, hK⟩ := logHeightBound Λ
  have m₀ : μ₀ ∈ hermitianDomain D μ₀ := mem_connectedComponentIn h₀
  have nu : ∀ ν ∈ hermitianDomain D μ₀, ∀ s ∈ G D ℂ 2, (1 + ad D.L ℂ s) *ᵥ ν = ν + s := fun ν m s q => by
    rw [add_mulVec, one_mulVec, mulVecDotProductEq, valuationBound_18 e NumberFieldValuationCondition m M1Impl l1 q, neg_neg]
  refine ⟨l, K + ‖Λ (matrixInProof_12 ((OptimalSubvarieties.ssImpl (e.σ μ₀).1).map im))‖, fun μ h => ⟨?_, ?_⟩⟩
  · rw [(mvPolynomialEqComapIdentity e h).2.2.2, ((e.pt μ _).1 ⟨h, rfl⟩).2.1]; exact (hl μ).symm
  obtain ⟨a, t, p, q, o⟩ : ∃ a t, ArithmeticActionCondition_2 D μ₀ a ∧ t ∈ G D ℝ 2 ∧ μ = a.map ofReal *ᵥ μ₀ + I • comapIdentity t := by
    obtain ⟨a, s, p, q, o⟩ := ((auImpl n D μ₀ h₀).2.1 μ h).2.1
    refine ⟨_, _, ((auImpl n D μ₀ h₀).1 _ _ (mulIdentityAddIdentity auImpl h₀ (comapIdentityIdentity_15 q).1) p).1, (comapIdentityIdentity_15 q).2, ?_⟩
    rw [ofRealIdentity_25, ofRealEqComapIdentity, ← mulVec_mulVec, nu _ (p.2.2.2.subset ⟨_, m₀, rfl⟩) (comapIdentity _) (generalLinearGroupMembership ofRealHom (comapIdentityIdentity_15 q).1), add_assoc, ← existsComapIdentityOfReal, o,
      ← mulVec_mulVec, nu _ m₀ _ q, mulVec_add, isCartanSubalgebraEqC p q]
  have m : a.map ofReal *ᵥ μ₀ ∈ hermitianDomain D μ₀ := p.2.2.2.subset ⟨_, m₀, rfl⟩
  have c : comapIdentity t ∈ G D ℂ 2 := generalLinearGroupMembership ofRealHom q
  refine ⟨a, t, p, q, o, ?_, fun F f => ⟨rankMulEqRightOfIsUnitDetDet (ofRealEqOne_3 p) f m, ?_⟩⟩
  swap
  · rw [← nu _ m _ (Submodule.smul_mem _ I c)] at o
    subst o
    exact rankMulEqRightOfIsUnitDetDet (addEqOne_10 (Submodule.smul_mem _ I c)) (rankMulEqRightOfIsUnitDetDet (ofRealEqOne_3 p) f m) h
  have z : (2 * I) • comapIdentity t = ad D.L ℂ μ *ᵥ star μ - ad D.L ℂ μ₀ *ᵥ star μ₀ := by
    have b := valuationBound_18 e NumberFieldValuationCondition m M1Impl l1 c
    rw [← isCartanSubalgebraEqC p (zzImpl e M1Impl NumberFieldValuationCondition l1 m₀).2, (ofRealEqOne_3 p).1.colIdentity, show a.map ofReal *ᵥ star μ₀ = star (a.map ofReal *ᵥ μ₀) by
      ext; simp [mulVec, dotProduct], o]
    generalize a.map ofReal *ᵥ μ₀ = ν at b ⊢
    have b' : ad D.L ℂ (comapIdentity t) *ᵥ star ν = comapIdentity t := by
      rw [show ad D.L ℂ (comapIdentity t) *ᵥ star ν = star (ad D.L ℂ (comapIdentity t) *ᵥ ν) by rw [comapIdentityEqOfRealHom]; ext; simp [mulVec, dotProduct], mulVecDotProductEq, b,
        neg_neg, starEqComapIdentity]
    simp only [star_add, star_smul, starEqComapIdentity, addIdentity_2, matrixMapSmulEq, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, b, b', valueEqZero_5,
      star_def, conj_I]
    module
  have w : comapIdentity t = Λ (matrixInProof_12 ((OptimalSubvarieties.ssImpl (e.σ μ).1).map im)) - Λ (matrixInProof_12 ((OptimalSubvarieties.ssImpl (e.σ μ₀).1).map im)) := by
    rw [← hl (comapIdentity t), mvPolynomialEqZero_17 e c, smul_zero, ← map_smul, z, map_sub, (zzImpl e M1Impl NumberFieldValuationCondition l1 h).1, (zzImpl e M1Impl NumberFieldValuationCondition l1 m₀).1, ← map_sub]
    exact congrArg (fun X => l (X, 0)) (map_sub E _ _).symm
  have b : ‖t‖ ≤ ‖comapIdentity t‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (norm_real _).ge.trans (norm_le_pi_norm (comapIdentity t) i)
  have b1Impl := hK ((OptimalSubvarieties.ssImpl (e.σ μ).1).map im)
  have b2Impl : 0 ≤ ∑ i, ∑ j, |(OptimalSubvarieties.ssImpl (e.σ μ).1 i j).im| := by positivity
  simp only [map_apply] at b1Impl
  rw [w] at b
  nlinarith [b.trans (norm_sub_le _ _), mul_nonneg (norm_nonneg (Λ (matrixInProof_12 ((OptimalSubvarieties.ssImpl (e.σ μ₀).1).map im)))) b2Impl]
end
end MixedShimura.RankTransposeToCTheory
