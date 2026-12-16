import P.SiegelModularVarieties.UniformizingMaps.FromBlocksSym
import P.PureShimuraVarieties.ShimuraDatumOperations.HconnMulKroneckerMul
import P.SiegelModularVarieties.PureShimuraAssembly.RowIdentity
import P.SiegelModularVarieties.UniformizingMaps.AnalyticAt
import P.PureShimuraVarieties.AdicGaloisImages.NoncommRingTwoSmul

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura Filter Topology Metric
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym isTranscendenceBasisEqTrdeg AnalyticOnNhdMatrixCondition matrixInProof_35 HsInProof zilberPinkHeightsIdentity castAddNatAdd submoduleInProof_11)
open OptimalSubvarieties.UniformizingMaps (cardIdentity_2 matrixCardIdentity)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus MatrixSubmodulePosIsConnectedData)
variable {g : MatrixMvPolynomialMatrixZeroLocus} {p q κ : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [Fintype κ]

def scaleRootsIffEval (R : MatrixSubmodulePosIsConnectedData g p) (R' : MatrixSubmodulePosIsConnectedData g q) : MatrixSubmodulePosIsConnectedData g (p ⊕ q) where
  ρ := ⟨⟨fun γ => fromBlocks (R.ρ γ) 0 0 (R'.ρ γ), by simp⟩, fun γ δ => by simp [fromBlocks_multiply]⟩
  K v := fromBlocks (R.K v) 0 0 (R'.K v)
  H v := fromBlocks (R.H v) 0 0 (R'.H v)
  analyticAtGtPolynomial := ⟨fromBlocksGt R.analyticAtGtPolynomial.1 R'.analyticAtGtPolynomial.1, fromBlocksGt R.analyticAtGtPolynomial.2 R'.analyticAtGtPolynomial.2⟩
  pos v hvImpl := ⟨by
    have h1 := (R.pos v hvImpl).1
    have h2 := (R'.pos v hvImpl).1
    refine posDef_iff_dotProduct_mulVec.2 ⟨IsHermitian.fromBlocks h1.1 (by simp) h2.1, fun x hx => ?_⟩
    rw [← Sum.elim_comp_inl_inr x] at hx ⊢
    simp only [star_trivial, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, add_zero, zero_add,
      sumElim_dotProduct_sumElim]
    by_cases h : x ∘ Sum.inl = 0
    · exact add_pos_of_nonneg_of_pos (h1.posSemidef.dotProduct_mulVec_nonneg _)
        (h2.dotProduct_mulVec_pos fun h' => hx (by rw [h, show x ∘ Sum.inr = 0 from h', Sum.elim_zero_zero]))
    · exact add_pos_of_pos_of_nonneg (h1.dotProduct_mulVec_pos h) (h2.posSemidef.dotProduct_mulVec_nonneg _),
    fun w => by rw [matrixEqFromBlocks_2, matrixEqFromBlocks_2, fromBlocksIdentity_2, (R.pos v hvImpl).2, (R'.pos v hvImpl).2]⟩
  inv γ v hvImpl := by
    rw [← R.inv γ v hvImpl, ← R'.inv γ v hvImpl]
    simp [cardIdentity_2, fromBlocks_map, fromBlocks_transpose, fromBlocks_multiply]
  matrixEqFinitePlace β h h' := by
    obtain ⟨C, c, h1⟩ := R.matrixEqFinitePlace β h h'
    obtain ⟨C', c', h2⟩ := R'.matrixEqFinitePlace β h h'
    refine ⟨|C| + |C'|, c + c', fun u hu => ?_⟩
    have k := MonodromyFramework.intermediateFieldInProof_13.powBoundInProof_265 hu
    have mvPolynomialInProof : (0 : ℝ) ≤ zilberPinkHeightsIdentity u := zero_le_one.trans k
    have k1Impl : C * zilberPinkHeightsIdentity u ^ c ≤ (|C| + |C'|) * zilberPinkHeightsIdentity u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_right _ _)) (by positivity) (by positivity)
    have k2Impl : C' * zilberPinkHeightsIdentity u ^ c' ≤ (|C| + |C'|) * zilberPinkHeightsIdentity u ^ (c + c') := mul_le_mul ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _)))
      (pow_le_pow_right₀ k (Nat.le_add_left _ _)) (by positivity) (by positivity)
    have k3 : |(0 : ℝ)| ≤ (|C| + |C'|) * zilberPinkHeightsIdentity u ^ (c + c') := abs_zero.trans_le (by positivity)
    rw [inv_eq_left_inv ((fromBlocksIdentity_2 (R.H (β u))⁻¹ _ (R'.H (β u))⁻¹ _).trans (by
      rw [nonsing_inv_mul _ (R.pos _ (h' hu)).1.det_pos.ne'.isUnit, nonsing_inv_mul _ (R'.pos _ (h' hu)).1.det_pos.ne'.isUnit,
        fromBlocks_one]))]
    rintro (i | i) (l | l)
    exacts [(h1 u hu i l).imp (·.trans k1Impl) (·.trans k1Impl), ⟨k3, k3⟩, ⟨k3, k3⟩, (h2 u hu i l).imp (·.trans k2Impl) (·.trans k2Impl)]

def hpullImpl (ρ : MonodromyFramework.submoduleAddSubmonoid g →* Matrix p p ℤ) (φ : κ → MonodromyFramework.matrixInProof_34 g) {s : Set (κ → ℂ)} (K H : (κ → ℂ) → Matrix p p ℝ)
    (m : ∀ v ∈ g.X, v ∘ φ ∈ s) (analyticAtGtPolynomial : AnalyticOnNhdMatrixCondition ℝ K s ∧ AnalyticOnNhdMatrixCondition ℝ H s) (pos : ∀ v ∈ s, (H v).PosDef ∧ ∀ w, matrixInProof_35 ℝ H v w = H v * matrixInProof_35 ℝ K v (I • w))
    (inv : ∀ γ, ∀ v ∈ g.X, (cardIdentity_2 (ρ γ))ᵀ * H (MonodromyFramework.submoduleInProof_13 γ v ∘ φ) * cardIdentity_2 (ρ γ) = H (v ∘ φ))
    (matrixEqFinitePlace : ∀ β, AnalyticOnNhd ℂ β HsInProof → Set.MapsTo β HsInProof s → ∃ (C : ℝ) (c : ℕ), ∀ u ∈ HsInProof, ∀ i j,
      |H (β u) i j| ≤ C * zilberPinkHeightsIdentity u ^ c ∧ |(H (β u))⁻¹ i j| ≤ C * zilberPinkHeightsIdentity u ^ c) : MatrixSubmodulePosIsConnectedData g p :=
  have a : ∀ {F : (κ → ℂ) → Matrix p p ℝ}, AnalyticOnNhdMatrixCondition ℝ F s → AnalyticOnNhdMatrixCondition ℝ (fun v => F (v ∘ φ)) g.X ∧
      ∀ v ∈ g.X, ∀ w, matrixInProof_35 ℝ (fun v => F (v ∘ φ)) v w = matrixInProof_35 ℝ F (v ∘ φ) (w ∘ φ) := fun h =>
    ⟨fun i j v hvImpl => AnalyticAt.comp (f := fun y : MonodromyFramework.submoduleInProof_9 g => y ∘ φ) (h i j _ (m v hvImpl)) (((continuousLinearMapProj_2 φ).restrictScalars ℝ).analyticAt v),
      fun v hvImpl w => Matrix.ext fun i j => congrArg (· w)
        ((h i j _ (m v hvImpl)).differentiableAt.hasFDerivAt.comp v ((continuousLinearMapProj_2 φ).restrictScalars ℝ).hasFDerivAt).fderiv⟩
  ⟨ρ, fun v => K (v ∘ φ), fun v => H (v ∘ φ), ⟨(a analyticAtGtPolynomial.1).1, (a analyticAtGtPolynomial.2).1⟩, fun v hvImpl => ⟨(pos _ (m v hvImpl)).1, fun w => by
    rw [(a analyticAtGtPolynomial.1).2 v hvImpl, (a analyticAtGtPolynomial.2).2 v hvImpl, (pos _ (m v hvImpl)).2]; rfl⟩, inv,
    fun β h h' => matrixEqFinitePlace _ (fun u hu => (analyticAtInProof_9 φ _).comp (h u hu)) fun u hu => m _ (h' hu)⟩

theorem fromBlocksEqCardIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g} (G : AddSubmonoidAevalCondition B r L M) :
    ∃ R : MatrixSubmodulePosIsConnectedData G.aMemIntermediateField ((SiegelModularVarieties.idealMvPowerSeries_2 g ⊕ Fin B.D.n) ⊕ Unit), (∀ γ, R.ρ γ = fromBlocks (fromBlocks (OptimalSubvarieties.coeffMembership γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
      (∀ v, R.K v = fromBlocks (fromBlocks (SiegelModularVarieties.ofRealIdentity (OptimalSubvarieties.rankLeMinpoly (G.mvPolynomialEqAeval v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.mvPolynomialEqAeval v).2)) 0 0 0) ∧
      ∀ γ, ∀ v ∈ G.aMemIntermediateField.X, R.K (MonodromyFramework.submoduleInProof_13 γ v) = cardIdentity_2 (R.ρ γ) * R.K v * cardIdentity_2 (R.ρ γ⁻¹) := by
  obtain ⟨π, hπ⟩ := coeffMembershipIdentity a j g r L
  obtain ⟨a₂, ρ₂, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := matrixEqMul_6 G.c M
  obtain ⟨R₂, r1, r2⟩ := MonodromyFramework.FderivConstAddOfLinearEquivTheory.subgroupZMod_3 SiegelModularVarieties.SequenceOfBlowupsCondition.hfInProof x.subringInProof_42 B.D G.c M a₂ ρ₂ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt
  obtain ⟨R₁, s1, s2, s3Impl⟩ := (j.hvImpl g).1
  let φ : matrixInProof_34 g → MonodromyFramework.matrixInProof_34 G.aMemIntermediateField := fun p => .inl (SiegelModularVarieties.SequenceOfBlowupsCondition.comapDistinct (Fin.castAdd r p.1.1) (Fin.castAdd r p.1.2))
  have e0 : ∀ v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField, v ∘ φ = isTranscendenceBasisEqTrdeg (OptimalSubvarieties.rankLeMinpoly (sym (v ∘ .inl))) := fun v => funext fun p => (SiegelModularVarieties.SequenceOfBlowupsCondition.symEqComapDistinct (v ∘ .inl) _ _).symm
  have e1 : ∀ v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField, sym (v ∘ φ) = OptimalSubvarieties.rankLeMinpoly (sym (v ∘ .inl)) := fun v =>
    (congrArg sym (e0 v)).trans (SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 (congrArg OptimalSubvarieties.rankLeMinpoly (SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_13 (v ∘ .inl))))
  have m : ∀ v ∈ G.aMemIntermediateField.X, v ∘ φ ∈ submoduleInProof_11 g := fun v h => (congrArg (· ∈ SiegelModularVarieties.pNeEval g) (e1 v)).mpr h.1.2
  have e2 : ∀ γ, ∀ v ∈ G.aMemIntermediateField.X, MonodromyFramework.submoduleInProof_13 γ v ∘ φ = SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 (π γ.1) (v ∘ φ) := fun γ v h => by
    rw [e0, arithmeticActionIdentity_9 G γ h, SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13, SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13, e1]
    exact congrArg isTranscendenceBasisEqTrdeg ((hπ γ.1).2 _ h.1).2.2
  have e3Impl := fun γ v h => (congrArg (· ∘ Sum.inr) (arithmeticActionIdentity_9 G γ (v := v) h)).trans
    ((MonodromyFramework.submoduleIdentity_12 (g := ⟨_, _, _, _, a₂, ρ₂, TotalDegreeValuationSubringCondition, matrixInProof_24, _, G.c.op.1, h₁, h₂⟩) γ.2 h.2).trans (integrableGt.1 _ _).1).symm
  refine ⟨scaleRootsIffEval (scaleRootsIffEval (hpullImpl (R₁.ρ.comp (π.comp (.fst _ _))) φ castAddNatAdd matrixCardIdentity m ⟨(j.hValuationSubringGtPowerSeries g).2.1, fun i l =>
    (((SiegelModularVarieties.SequenceOfBlowupsCondition.hfInProof ℝ _ _).1 _ _ _ _ _ (MonodromyFramework.intermediateFieldInProof_13.analyticOnNhdConstMatrixGt _) (j.hValuationSubringGtPowerSeries g).2.1).1 i l).neg⟩
    (fun v h => ⟨s3Impl v ▸ R₁.pos v h, fun w => by simpa only [s2, s3Impl] using R₁.aevalEqPolynomial v h w⟩)
    (fun γ v h => by rw [e2 γ v h, ← s3Impl, ← s3Impl]; exact R₁.inv _ _ (m v h)) fun β h h' => ?_)
    (hpullImpl (R₂.ρ.comp (.snd _ _)) .inr R₂.K R₂.H (fun _ h => h.2) R₂.analyticAtGtPolynomial R₂.pos
      (fun γ v h => by rw [e3Impl γ v h]; exact R₂.inv _ _ h.2) R₂.matrixEqFinitePlace)) (MonodromyFramework.intermediateFieldInProof_13.triv _ _), fun γ => ?_, fun v => ?_, fun γ v h => ?_⟩
  · obtain ⟨C, hC⟩ := j.invMem g β h h'
    refine ⟨C, 1, fun u hu => ?_⟩
    have b := (hC u hu).2
    rw [pow_one, inv_eq_right_inv (B := -(castAddNatAdd (β u) * J (Fin g) ℝ)) (by
      rw [matrixCardIdentity, neg_mul_neg, mul_assoc, ← mul_assoc (castAddNatAdd _), show castAddNatAdd (β u) * castAddNatAdd (β u) = -1 from (j.j1Impl g _ (h' hu)).2.1.1, neg_one_mul,
        mul_neg, J_squared, neg_neg]), matrixCardIdentity, ← fromBlocks_toBlocks (castAddNatAdd (β u))]
    rintro (i | i) (l | l) <;> simp [J, fromBlocks_multiply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂, b]
  · show fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1 = _
    rw [s1, r1, (hπ _).1]
    rfl
  · show fromBlocks (fromBlocks (SiegelModularVarieties.ofRealIdentity (sym (v ∘ φ))) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 = _
    rw [e1, r2]
    rfl
  · show fromBlocks (fromBlocks (castAddNatAdd (MonodromyFramework.submoduleInProof_13 γ v ∘ φ)) 0 0 (R₂.K (MonodromyFramework.submoduleInProof_13 γ v ∘ .inr))) 0 0 0 = cardIdentity_2 (fromBlocks (fromBlocks (R₁.ρ (π γ.1)) 0 0 (R₂.ρ γ.2)) 0 0 1) *
      fromBlocks (fromBlocks (castAddNatAdd (v ∘ φ)) 0 0 (R₂.K (v ∘ .inr))) 0 0 0 * cardIdentity_2 (fromBlocks (fromBlocks (R₁.ρ (π γ.1⁻¹)) 0 0 (R₂.ρ γ.2⁻¹)) 0 0 1)
    have auImpl := MonodromyFramework.AlgImpl.canonicalHeightsMulNonneg γ.2.2
    rw [e2 γ v h, ((j.hValuationSubringGtPowerSeries g).2.2 _).2 _ (m v h), arithmeticActionIdentity_9 G γ h, s1, s1, r1, r1, r2, r2, map_inv, Sum.elim_comp_inr,
      (G.c.bij.2 _ (MonodromyFramework.AlgImpl.arithmeticActionMembership auImpl (G.c.bij.1 _ h.2).1)).2.1, arithmeticAction, PureShimura.L.idealIdentityIdentity_5 auImpl]
    simp only [cardIdentity_2, fromBlocks_map, Matrix.map_zero _ Int.cast_zero, fromBlocksIdentity_2, mul_smul_comm, smul_mul_assoc, mul_zero, zero_mul]
    rfl

theorem onePosImp_3 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) : FromBlocksCoeffMembershipCondition := fun _ => ⟨1, one_pos, fun _ _ _ _ _ _ G _ _ _ =>
  (fromBlocksEqCardIdentity a x j G).imp fun _ h => ⟨h.1, h.2.1⟩⟩
end MixedShimura.A
