import P.MixedShimuraVarieties.MixedShimuraData.SolveMulVecAdd

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace MixedShimura.ComapIdentityIsGaloisCondition
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.ModelSequenceOfBlowupsCondition
open SiegelModularVarieties (idealMvPowerSeries_2 matrixSymplecticGroup Pt SubringIsHomogeneousOneData pNeEval ofRealIdentity coefficientNormImpl matrixInProof_36 matrixInProof_37)
open SiegelModularVarieties.SequenceOfBlowupsCondition (isTranscendenceBasisEqTrdeg sym)
open OptimalSubvarieties (analyticAtIdentity bkImpl SubringSubalgebraCondition MorGtIsSymmCondition DetMatrixCondition matrixInProof_12 rankLeMinpoly morGt ssImpl detEqUniv subringInProof_9 subalgebraInProof_3 e3Impl)
variable {n : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {χ χ' : MatrixMvPolynomialCondition n ℚ} {φ φ' : MatrixMvPolynomialCondition n ℂ → ℂ}
abbrev logHeightLeFinrank_2 (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (a : {a // ArithmeticActionCondition_2 D μ₀ a}) : ℝ := ∑ i, ∑ j, |a.1 i j|
structure TwoFamGenSymData (D : Datum n) (μ₀ : MatrixMvPolynomialCondition n ℂ) (χ : MatrixMvPolynomialCondition n ℚ) (φ : MatrixMvPolynomialCondition n ℂ → ℂ) : Prop where
  ho : ∃ f : FrameMatrix D μ₀ → ℂ, ∀ μ F, IsFrame D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  subInProof_6 : ∀ μ ∈ hermitianDomain D μ₀, (fun a => φ (matrixInProof_12 a.1⁻¹ *ᵥ μ)) ∈ PbImpl (logHeightLeFinrank_2 D μ₀)
  ixImpl : ∀ s ∈ G D ℂ 2, ∀ μ ∈ hermitianDomain D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ χ ⬝ᵥ s) * φ μ
theorem oneIdentity_132 (s : MatrixMvPolynomialCondition n ℂ) : OptimalSubvarieties.eeImpl (ofRealIdentity_3 ℂ 0 ⬝ᵥ s) = 1 := by simp [OptimalSubvarieties.eeImpl, ofRealIdentity_3, dotProduct]
theorem TwoFamGenSymData.c (c : ℂ) : TwoFamGenSymData D μ₀ 0 fun _ => c :=
  ⟨⟨fun _ => c, fun _ _ _ => ⟨analyticAt_const, rfl⟩⟩, fun _ _ => (PbImpl _).algebraMap_mem c, fun _ _ _ _ => by rw [oneIdentity_132, one_mul]⟩
theorem TwoFamGenSymData.mul (h : TwoFamGenSymData D μ₀ χ φ) (h' : TwoFamGenSymData D μ₀ χ' φ') : TwoFamGenSymData D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩,
    fun μ m => mul_mem (h.subInProof_6 μ m) (h'.subInProof_6 μ m), fun s a μ m => by
      rw [h.ixImpl s a μ m, h'.ixImpl s a μ m, show ofRealIdentity_3 ℂ (χ + χ') = ofRealIdentity_3 ℂ χ + ofRealIdentity_3 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        OptimalSubvarieties.eeImpl, OptimalSubvarieties.eeImpl, OptimalSubvarieties.eeImpl, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
theorem TwoFamGenSymData.mprInProof {ι : Type} (t : Finset ι) {φ : ι → MatrixMvPolynomialCondition n ℂ → ℂ} (h : ∀ i ∈ t, TwoFamGenSymData D μ₀ χ (φ i)) : TwoFamGenSymData D μ₀ χ fun μ => ∑ i ∈ t, φ i μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (TwoFamGenSymData D μ₀ χ) (fun _ _ h h' => ⟨h.ho.elim fun f p => h'.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩, fun μ m => add_mem (h.subInProof_6 μ m) (h'.subInProof_6 μ m),
      fun s a μ m => by rw [Pi.add_apply, h.ixImpl s a μ m, h'.ixImpl s a μ m, Pi.add_apply, mul_add]⟩)
    ⟨(TwoFamGenSymData.c 0).ho, (TwoFamGenSymData.c 0).subInProof_6, fun _ _ _ _ => (mul_zero _).symm⟩ h
theorem TwoFamGenSymData.optionEquivLeftEqZero {ι : Type} {χ : ι → MatrixMvPolynomialCondition n ℚ} {φ : ι → MatrixMvPolynomialCondition n ℂ → ℂ} (h : ∀ i, TwoFamGenSymData D μ₀ (χ i) (φ i)) (β : ι → ℕ) (t : Finset ι) :
    TwoFamGenSymData D μ₀ (∑ i ∈ t, β i • χ i) fun μ => ∏ i ∈ t, φ i μ ^ β i := by
  induction t using Finset.cons_induction with
  | empty => exact .c 1
  | cons i t _ ih =>
    simp only [Finset.sum_cons, Finset.prod_cons]
    refine .mul ?_ ih
    induction β i with
    | zero => simpa using TwoFamGenSymData.c 1
    | succ k ikImpl => simpa only [pow_succ, succ_nsmul] using ikImpl.mul (h i)
variable (auImpl : SubfieldCountableCondition) (h₀ : μ₀ ∈ pts D)
include auImpl h₀
theorem matrixMembership_35 (a : {a // ArithmeticActionCondition_2 D μ₀ a}) {μ} (m : μ ∈ hermitianDomain D μ₀) : matrixInProof_12 a.1⁻¹ *ᵥ μ ∈ hermitianDomain D μ₀ :=
  ((auImpl n D μ₀ h₀).1 _ _ a.2 a.2).2.2.2.2.le ⟨μ, m, rfl⟩
theorem TwoFamGenSymData.isIntegralIdeal (h : TwoFamGenSymData D μ₀ χ φ) : ∃ f, FrameAnalyticOnDetBijOnData D μ₀ 0 χ f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = φ μ := by
  obtain ⟨f, p⟩ := h.ho
  refine ⟨f, ⟨fun F ⟨μ, m⟩ => (p μ F m).1.analyticWithinAt, fun μ F m u d => ?_, fun s a μ F m => ?_, fun μ F m => ?_⟩, fun μ F m => (p μ F m).2⟩
  · rw [pow_zero, mul_one, (p μ F m).2]
    refine (p μ (of F * u :) ⟨m.1, ?_, (rank_mul_eq_left_of_isUnit_det u (of F) d.isUnit).trans m.2.2⟩).2
    change _ * (of F * u) = -(of F * u)
    rw [← Matrix.mul_assoc, m.2.1, Matrix.neg_mul]
  · rw [(p μ F m).2, ← h.ixImpl s a μ m.1]
    exact (p _ _ (finrankIdentity (hm2Impl a) m (((auImpl n D μ₀ h₀).2.1 μ m.1).1 _ ((G D ℂ 2).neg_mem a)))).2
  · obtain ⟨C, N, b⟩ := h.subInProof_6 μ m.1
    refine ⟨C, N, fun a ha => (congrArg _ (p _ _ (finrankIdentity (hmcImpl ha) m (matrixMembership_35 auImpl h₀ ⟨a, ha⟩ m.1))).2).trans_le ((b ⟨a, ha⟩).trans_eq ?_)⟩
    rw [abs_of_nonneg (by positivity)]
theorem matrixGt_80 {μ} (m : μ ∈ hermitianDomain D μ₀) : ConstAlgebraMapMemCondition (PbImpl (logHeightLeFinrank_2 D μ₀)) fun a => matrixInProof_12 a.1⁻¹ *ᵥ μ := by
  obtain ⟨C, N, b⟩ := ((auImpl n D μ₀ h₀).2.1 μ m).2.2
  have k : PrimrecConstCondition (PbImpl (logHeightLeFinrank_2 D μ₀)) fun a => matrixInProof_12 a.1 := fun i j => ⟨1, 1, fun a => (norm_real _).trans_le (by
    rw [one_mul, pow_one, Real.norm_eq_abs]; linarith [oneLeTrace (fun i j => abs_nonneg (a.1 i j)) i j, le_abs_self (logHeightLeFinrank_2 D μ₀ a)])⟩
  have p := ((evalIdentity_12 1).add (normedFieldEqNorm fun i => k.zMod_7.singleIdentity_8 (.const μ) toLin'.toLinearMap (LinearMap.proj i))).finrankEqSubmodule C N
  exact (PrimrecConstCondition.zMod_7 (F := fun a : {a // ArithmeticActionCondition_2 D μ₀ a} => matrixInProof_12 a.1⁻¹) fun i j => p.le fun a => (norm_real _).trans_le
    ((le_add_of_nonneg_left (abs_nonneg _)).trans (b a.1 a.2 i j))).singleIdentity_8 (.const μ) toLin'.toLinearMap
omit auImpl h₀ in
theorem differentiableAtGtTop {κ : Type} [Fintype κ] {p : MatrixMvPolynomialCondition n ℂ → κ → ℂ} (h : ∀ k, (fun z => p z.1 k) ∈
    totalDegreeEqAeval {z : MatrixMvPolynomialCondition n ℂ × FrameMatrix D μ₀ | IsFrame D μ₀ z.1 z.2} fun z (p : _ × _) => z.2 p.1 p.2) {ψ : (κ → ℂ) → ℂ}
    (a : ∀ μ ∈ hermitianDomain D μ₀, AnalyticAt ℂ ψ (p μ) ∧ ψ (p μ) = φ μ) : ∃ f : FrameMatrix D μ₀ → ℂ, ∀ μ F, IsFrame D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ := by
  obtain ⟨ω, q⟩ := analyticAtIdentity_5 h
  exact ⟨fun F => ψ (ω fun p => F p.1 p.2), fun μ F m => ⟨(a μ m.1).1.comp_of_eq' ((q (μ, F) m).1.comp_of_eq'
    ((ContinuousLinearMap.pi fun p : _ × _ => (ContinuousLinearMap.proj p.2).comp (ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ => MatrixMvPolynomialCondition (complexDimension D μ₀) ℂ) p.1)).analyticAt F) rfl) (q (μ, F) m).2, (congrArg ψ (q (μ, F) m).2).trans (a μ m.1).2⟩⟩
variable {g r : ℕ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲) (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData)
def comapDistinct (v : MatrixMvPolynomialCondition r ℚ) (i : Fin n) : ℚ := -(v ⬝ᵥ constantCoeffEqAdd (e.ρ (Pi.single i 1)) *ᵥ v) / 2
omit auImpl h₀ in
theorem comapDistinctIdentity_3 {R : Type} [Field R] [CharZero R] (v : MatrixMvPolynomialCondition r ℚ) (s : MatrixMvPolynomialCondition n R) :
    ofRealIdentity_3 R (comapDistinct e v) ⬝ᵥ s = -(ofRealIdentity_3 R v ⬝ᵥ constantCoeffEqAdd (toPArithmeticAction e R s) *ᵥ ofRealIdentity_3 R v) / 2 := by
  rw [show constantCoeffEqAdd (toPArithmeticAction e R s) = ∑ i, s i • mvPolynomialInProof_5 R (constantCoeffEqAdd (e.ρ (Pi.single i 1))) by
    ext; simp [constantCoeffEqAdd, toPArithmeticAction, mvPolynomialInProof_5, Fintype.linearCombination_apply, Matrix.sum_apply], sum_mulVec, dotProduct_sum, ← Finset.sum_neg_distrib,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, mvPolynomialIdentity_34]
  simp only [ofRealIdentity_3, comapDistinct, dotProduct, smul_eq_mul]
  push_cast; ring
include a x
theorem comapDistinctGt (M : ℕ) (k) : TwoFamGenSymData D μ₀ (comapDistinct e (OptimalSubvarieties.inlIdentity k.1)) fun μ => OptimalSubvarieties.co M (e.σ μ).1 k := by
  obtain ⟨-, -, 𝓗, h1, -, -, h2, -⟩ := a.valuationBound g r
  have finsuppAntidiagIffDegree := (h1 _).1 (h2 M k)
  have c := fun μ m => aevalEqPolynomial_2 (mvPolynomialEqAeval e (μ := μ) m).1.1
  refine ⟨differentiableAtGtTop (p := fun μ => isTranscendenceBasisEqTrdeg (e.σ μ).1) (fun p => (evalIdentity_58 e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 auImpl h₀ x.ch x.aut).1 _ _) fun μ m =>
    ⟨finsuppAntidiagIffDegree.1 _ ((c μ m).symm ▸ (mvPolynomialEqAeval e m).1 :), by rw [c μ m]⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · have := matrixEqFinitePlace a.l.extInProof_7 a.l.extInProof_8 a.l.extInProof_9 (fun b => (mvPolynomialEqAeval e (matrixMembership_35 auImpl h₀ b m)).1) (by
      simp only [fun b => (mvPolynomialEqAeval e (matrixMembership_35 auImpl h₀ b m)).2.2.2]
      exact valuationBound ((matrixGt_80 auImpl h₀ m).natDegreeNeEval ((2 * I) • toPArithmeticAction e ℂ)))
      (fun b => matrixIdentity_139 e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 ((auImpl n D μ₀ h₀).1 _ _ b.2 b.2).2 m) finsuppAntidiagIffDegree
    simpa only [fun b => c _ (matrixMembership_35 auImpl h₀ b m)] using this
  · have h' := (G D ℂ 2).neg_mem h
    obtain ⟨-, p1, p2, p3Impl⟩ := shift e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 auImpl h₀ m h'
    rw [(((a.b.hB1 g r).1 _ (mvPolynomialEqAeval e (((auImpl n D μ₀ h₀).2.1 μ m).1 _ h')).1).2.2.2 M k).1, (((a.b.hB1 g r).1 _ (mvPolynomialEqAeval e m).1).2.2.2 M k).1,
      p1, p2, p3Impl, comapDistinctIdentity_3, map_neg, show ∀ X : matrixSymplecticGroup (g + r) ℂ, constantCoeffEqAdd (-X) = -constantCoeffEqAdd X from fun _ => rfl, add_mulVec, neg_mulVec, dotProduct_add,
      dotProduct_neg, add_div, SiegelModularVarieties.ex, mul_add, Complex.exp_add, ← mul_assoc, mul_comm]
    rfl
theorem evalIdentityCoefficientNormGt {θ} (h : θ ∈ B.D.castGtDet) : TwoFamGenSymData D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.differentiableMulVecLin B.D).2.1 θ h.1).2.1
  obtain ⟨C, N, b⟩ := h.2
  refine ⟨differentiableAtGtTop (fun k => (evalIdentity_58 e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 auImpl h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (mvPolynomialEqAeval e m).2.1, rfl⟩, (q _ (mvPolynomialEqAeval e m).2.1).symm⟩, fun μ m => ?_, fun s h μ m => ?_⟩
  · refine (((evalIdentity_12 1).add (normedFieldEqNorm fun i => (matrixGt_80 auImpl h₀ m).natDegreeNeEval (I • (mvPolynomialInProof_5 ℂ e.α).mulVecLin) (LinearMap.proj i))).finrankEqSubmodule C N).le fun t =>
      (b _ (mvPolynomialEqAeval e (matrixMembership_35 auImpl h₀ t m)).2.1).trans_eq ?_
    congr 3
    exact Eq.trans (by simp [Pi.norm_def, comapIdentity]) (congrArg _ (mvPolynomialEqAeval e (matrixMembership_35 auImpl h₀ t m)).2.2.1)
  · rw [(shift e a.G.f.coefficientNormInProof_4 a.l.extInProof_7 a.l.extInProof_9 auImpl h₀ m ((G D ℂ 2).neg_mem h)).1, oneIdentity_132, one_mul]
theorem existsValFderivOnePos_2 (M : ℕ) (k) : ∃ χ f, FrameAnalyticOnDetBijOnData D μ₀ 0 χ f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = OptimalSubvarieties.co M (e.σ μ).1 k :=
  ⟨_, (comapDistinctGt auImpl h₀ e a x M k).isIntegralIdeal auImpl h₀⟩
theorem existsValFderivOnePos {θ} (h : θ ∈ B.D.castGtDet) : ∃ f, FrameAnalyticOnDetBijOnData D μ₀ 0 0 f ∧ ∀ μ F, IsFrame D μ₀ μ F → f F = θ (e.σ μ).2 :=
  (evalIdentityCoefficientNormGt auImpl h₀ e a x h).isIntegralIdeal auImpl h₀
omit h₀ in
theorem valFderiv : AddSubgroupMatrixCondition_3 := fun g => ⟨1, one_pos, fun M _ _ r 𝔲 𝒟 _ B κ _ θ 𝒯 b n D μ₀ e Γ h₀ _ W ⟨T, s, eW⟩ => ⟨T, fun F m => by
  classical
  obtain ⟨k, P, hP, -, rfl⟩ := s m
  obtain ⟨χ, G, t⟩ : ∃ χ : Fin 𝒟.n × κ → MatrixMvPolynomialCondition n ℚ, (∀ i, TwoFamGenSymData D μ₀ (χ i) fun μ => SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ (e.σ μ) i) ∧
      ∀ y ∈ D.u, ∀ i j, χ i ⬝ᵥ y = χ j ⬝ᵥ y := by
    refine ⟨_, fun i => (TwoFamGenSymData.optionEquivLeftEqZero (comapDistinctGt auImpl h₀ e a x M) (𝒟.α i.1) _).mul (evalIdentityCoefficientNormGt auImpl h₀ e a x (b.differentiableAtGtTop i.2)), fun y m i j => ?_⟩
    obtain ⟨S, hS, q⟩ := ((a.l.extInProof_7 g r).2.2.1 𝔲 _).1 ((e.subIsSymm.2 _).2 ⟨y, m, rfl⟩)
    have := fun v => comapDistinctIdentity_3 e v y
    simp only [xIdentity_38, convRhsPiEqSumUnivEq, q, sIdentity_22] at this
    simp only [add_zero, sum_dotProduct, smul_dotProduct, this]
    simp only [nsmul_eq_mul, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    exact congrArg (-· / 2) ((𝒟.hom _ _).2 S hS)
  let ι := fun β : Fin 𝒟.n × κ →₀ ℕ => 0 + ∑ i ∈ β.support, β i • χ i
  choose f p q using fun c => (TwoFamGenSymData.mprInProof (χ := c) (P.support.filter (ι · = c))
    (φ := fun β μ => P.coeff β * ∏ i ∈ β.support, SubmoduleFinAttributeCandData.intermediateFieldIdentity 𝒟.θ θ (e.σ μ) i ^ β i) fun β m => by
      rw [← (Finset.mem_filter.1 m).2]; exact (TwoFamGenSymData.c _).mul (TwoFamGenSymData.optionEquivLeftEqZero G β β.support)).isIntegralIdeal auImpl h₀
  refine ⟨0, P.support.image ι, f, fun c m => ⟨p c, fun c' m' y u => ?_⟩, fun μ F h => ?_⟩
  · obtain ⟨τ, z⟩ : ∃ τ, ∀ i, χ i ⬝ᵥ y = τ := (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => t y u i j⟩
    suffices ∀ c ∈ P.support.image ι, c ⬝ᵥ y = k • τ from (this c m).trans (this c' m').symm
    refine Finset.forall_mem_image.2 fun β m => ?_
    simp only [ι, zero_add, sum_dotProduct, smul_dotProduct, z, ← Finset.sum_smul, ← hP.degree_eq_sum_deg_support m]
  · simp only [fun c => q c μ F h]
    rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem ι m, MvPolynomial.eval_eq], eW⟩⟩
end MixedShimura.ComapIdentityIsGaloisCondition
