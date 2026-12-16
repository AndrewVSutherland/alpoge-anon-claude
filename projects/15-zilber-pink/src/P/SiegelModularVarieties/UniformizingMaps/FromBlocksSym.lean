import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.PureShimuraVarieties.LieLattices.LieIMulI
import P.SiegelModularVarieties.UniformizingMaps.SymFromRows
import P.SiegelModularVarieties.UniformizingMaps.MatrixIdentity
import P.MixedShimuraVarieties.MixedSiegelBounds.DistLeAddSpec

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt idealMvPowerSeries_2)
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym isTranscendenceBasisEqTrdeg AnalyticOnNhdMatrixCondition matrixInProof_35)
open OptimalSubvarieties.UniformizingMaps (submoduleZModIdentity)
open PureShimura.MonodromyFramework (MatrixMvPolynomialMatrixZeroLocus ArithmeticActionMvPolynomial)

structure Jb : Prop where
  (j1Impl : SiegelModularVarieties.SequenceOfBlowupsCondition.LamAlgebraicNumbersCondition) (exactsSubmoduleIdentity : SiegelModularVarieties.SequenceOfBlowupsCondition.SubmoduleSubalgebraSubringCondition) (hValuationSubringGtPowerSeries : SiegelModularVarieties.SequenceOfBlowupsCondition.IdealCondition) (hvImpl : OptimalSubvarieties.UniformizingMaps.ArithmeticUnivCondition) (invMem : OptimalSubvarieties.UniformizingMaps.AnalyticOnNhdMapsToCondition_2) (rangeMemSubring : AutomorphicForms.AtTopDetCondition)

section
variable {a b : Type} [Fintype a] [Fintype b]
def continuousLinearMapProj_2 (φ : a → b) : (b → ℂ) →L[ℂ] a → ℂ := ContinuousLinearMap.pi fun i => .proj (φ i)
theorem analyticAtInProof_9 (φ : a → b) (v : b → ℂ) : AnalyticAt ℂ (fun y : b → ℂ => y ∘ φ) v := (continuousLinearMapProj_2 φ).analyticAt v
theorem analyticAtGt_4 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) : AnalyticAt ℂ (fun y => f (y ∘ φ)) v := AnalyticAt.comp (f := fun y : b → ℂ => y ∘ φ) h (analyticAtInProof_9 φ v)
theorem analyticAtGtElim {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → a → ℂ} {f' : E → b → ℂ} {v : E}
    (h : AnalyticAt ℂ f v) (h' : AnalyticAt ℂ f' v) : AnalyticAt ℂ (fun y => Sum.elim (f y) (f' y)) v :=
  AnalyticAt.pi fun p => p.rec (analyticAt_pi_iff.1 h) (analyticAt_pi_iff.1 h')
theorem fderivIdentity_28 {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : (a → ℂ) → F} (φ : a → b) {v : b → ℂ}
    (h : AnalyticAt ℂ f (v ∘ φ)) (w : b → ℂ) : fderiv ℂ (fun y => f (y ∘ φ)) v w = fderiv ℂ f (v ∘ φ) (w ∘ φ) :=
  congrArg (· w) (h.differentiableAt.hasFDerivAt.comp v (continuousLinearMapProj_2 φ).hasFDerivAt).fderiv
end

section
variable {𝕜 : Type} [RCLike 𝕜] {E p q : Type} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {A : E → Matrix p p 𝕜} {A' : E → Matrix q q 𝕜}
theorem matrixEqFromBlocks_2 (v w : E) : matrixInProof_35 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) v w = fromBlocks (matrixInProof_35 𝕜 A v w) 0 0 (matrixInProof_35 𝕜 A' v w) := by
  ext (i | i) (k | k) <;> simp [matrixInProof_35]
theorem fromBlocksGt {s : Set E} (h : AnalyticOnNhdMatrixCondition 𝕜 A s) (h' : AnalyticOnNhdMatrixCondition 𝕜 A' s) : AnalyticOnNhdMatrixCondition 𝕜 (fun y => fromBlocks (A y) 0 0 (A' y)) s := by
  rintro (i | i) (k | k)
  exacts [h i k, analyticOnNhd_const, analyticOnNhd_const, h' i k]
end
theorem fromBlocksIdentity_5 {p q R : Type} [DecidableEq p] [DecidableEq q] [Ring R] (A : Matrix p p R) (A' : Matrix q q R) :
    1 - fromBlocks A 0 0 A' = fromBlocks (1 - A) 0 0 (1 - A') := by
  ext (i | i) (k | k) <;> simp [one_apply]
theorem fromBlocksIdentity_2 {p q R : Type} [Fintype p] [Fintype q] [Ring R] (A B : Matrix p p R) (A' B' : Matrix q q R) :
    fromBlocks A 0 0 A' * fromBlocks B 0 0 B' = fromBlocks (A * B) 0 0 (A' * B') := by simp [fromBlocks_multiply]
theorem fromBlocksIdentity_10 {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {A : Matrix p p ℂ} {A' : Matrix q q ℂ} (h : (fromBlocks A 0 0 A').det ≠ 0) :
    (fromBlocks A 0 0 A')⁻¹ = fromBlocks A⁻¹ 0 0 A'⁻¹ := by
  rw [det_fromBlocks_zero₂₁, mul_ne_zero_iff] at h
  exact inv_eq_left_inv (by rw [fromBlocksIdentity_2, nonsing_inv_mul _ h.1.isUnit, nonsing_inv_mul _ h.2.isUnit, fromBlocks_one])

theorem coeffMembershipIdentity (a : SubmoduleFrameSubalgebraEmbGraphData) (j : Jb) (g r L : ℕ) : ∃ π : OptimalSubvarieties.subgroupInProof_5 g r L →* SiegelModularVarieties.submoduleAddSubmonoid g, ∀ γ, (π γ).1 = OptimalSubvarieties.coeffMembership γ.1.1 ∧ ∀ v ∈ submoduleZModIdentity g r,
    (SiegelModularVarieties.den γ.1.1 (sym v)).det ≠ 0 ∧ SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1 v ∈ submoduleZModIdentity g r ∧
      OptimalSubvarieties.rankLeMinpoly (sym (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1 v)) = SiegelModularVarieties.arithmeticActionImpl (π γ).1 (OptimalSubvarieties.rankLeMinpoly (sym v)) := by
  have prodEqMul := a.l.extInProof_10 g r
  have maxLeMaxRightMap := a.l.extInProof_8 g r
  have l2Impl := a.G.f.coeffX
  have ex : ∀ γ : OptimalSubvarieties.subgroupInProof_5 g r L, ∃ (γ₀ : SiegelModularVarieties.submoduleAddSubmonoid g) (b : OptimalSubvarieties.subringInProof_9 g r ℚ) (c : OptimalSubvarieties.subalgebraInProof_3 r ℚ), γ₀.1 = OptimalSubvarieties.coeffMembership γ.1.1 ∧ c.IsSymm ∧
      SiegelModularVarieties.derivationInProof γ.1.1 = OptimalSubvarieties.mulMembership (SiegelModularVarieties.derivationInProof γ₀.1) b c := fun γ => by
    obtain ⟨h1, γ₀, -, -, h2, -⟩ := prodEqMul.2.2.1 γ.1 (OptimalSubvarieties.baseVarInProof_2 a.l γ.2)
    obtain ⟨α, h3, b, c, h4, h5⟩ := ((prodEqMul.1 ℚ).1 _).1 h1
    refine ⟨γ₀, b, c, h2, h4, h5.trans ?_⟩
    rw [h2, show SiegelModularVarieties.derivationInProof (OptimalSubvarieties.coeffMembership γ.1.1) = OptimalSubvarieties.coeffMembership (SiegelModularVarieties.derivationInProof γ.1.1) from rfl, h5, ((prodEqMul.1 ℚ).2.2 α h3 b c).1]
  choose π b c e1 e2 e3Impl using ex
  have sp := fun γ : SiegelModularVarieties.submoduleAddSubmonoid g => ((l2Impl g).2.1 γ).1
  refine ⟨MonoidHom.mk' π fun γ δ => Subtype.ext (Matrix.map_injective (Int.cast_injective (α := ℚ)) ?_),
    fun γ => ⟨e1 γ, fun v hvImpl => ?_⟩⟩
  · have := congrArg OptimalSubvarieties.coeffMembership ((e3Impl (γ * δ)).symm.trans ((Matrix.map_mul (f := Int.castRingHom ℚ)).trans
      ((congrArg₂ (· * ·) (e3Impl γ) (e3Impl δ)).trans (((prodEqMul.1 ℚ).2.2 _ (sp _) _ _).2.1 _ _ _))))
    rw [((prodEqMul.1 ℚ).2.2 _ (sp _) _ _).1, ((prodEqMul.1 ℚ).2.2 _ (mul_mem (sp _) (sp _)) _ _).1] at this
    exact this.trans (Matrix.map_mul (f := Int.castRingHom ℚ)).symm
  · have d : (SiegelModularVarieties.den γ.1.1 (sym v)).det ≠ 0 := by
      rw [maxLeMaxRightMap.2.2.1 _ (OptimalSubvarieties.baseVarInProof_2 a.l γ.2), ← e1]
      exact (((l2Impl g).2.1 _).2 _ hvImpl.2).1
    obtain ⟨a0, a1, -⟩ := maxLeMaxRightMap.1 _ hvImpl
    have a2 := (maxLeMaxRightMap.2.1 (OptimalSubvarieties.rankLeMinpoly _) hvImpl.2 (OptimalSubvarieties.morGt (sym v)) _ a1).2.2.2.2 _ (sp (π γ)) (b γ) _ (e2 γ)
    rw [a0, ← e3Impl] at a2
    obtain ⟨b1Impl, b2Impl, -⟩ := maxLeMaxRightMap.2.1 _ (((l2Impl g).2.2.2 _ (sp (π γ))).2 (OptimalSubvarieties.rankLeMinpoly _) hvImpl.2).1
      (SiegelModularVarieties.toR (SiegelModularVarieties.derivationInProof (π γ).1) * OptimalSubvarieties.morGt (sym v) + OptimalSubvarieties.matrixInProof_4 (b γ)) _ (a1.add ((((e2 γ).map (Rat.cast : ℚ → ℝ)).add
        (((a.l.extInProof_7 g r).1 ℝ 0 0 0 0 0 (OptimalSubvarieties.matrixInProof_4 (b γ)) (SiegelModularVarieties.toR (SiegelModularVarieties.derivationInProof (π γ).1) * OptimalSubvarieties.morGt (sym v)) 0 0).2.2.2.1.smul
          (2 : ℝ)⁻¹)).map ofReal))
    refine ⟨d, ?_⟩
    rw [submoduleZModIdentity, Set.mem_setOf, ((j.exactsSubmoduleIdentity _ _).2 _ d).2.1, (l2Impl _).1, a2, (l2Impl g).1]
    exact ⟨b1Impl, b2Impl⟩

open PureShimura.MonodromyFramework.AlgImpl in
theorem matrixEqMul_6 {D : Dt} (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) (M : ℕ) : ∃ a ρ TotalDegreeValuationSubringCondition matrixInProof_24, ArithmeticActionMvPolynomial c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24 ∧ (∀ v ∈ c.Ω, a 1 v = v ∧ ∀ γ, a γ v ∈ c.Ω ∧
    AnalyticAt ℂ (a γ) v ∧ ∀ δ, a (δ * γ) v = a δ (a γ v)) ∧ matrixInProof_24 * TotalDegreeValuationSubringCondition = 1 ∧ D.natDegreeNeEval_2 D.y₀ * D.natDegreeNeEval_2 D.y₀ = D.natDegreeNeEval_2 D.y₀ := by
  let P := MvPolynomial (Fin c.N) ℂ
  let Z : MatrixMvPolynomialCondition D.n P := c.B.map C *ᵥ MvPolynomial.X
  let e : MatrixMvPolynomialCondition D.n P → FlipCondition D.n P := fun Z => 1 + ad D.L P Z + (C (2 : ℂ)⁻¹ : P) • ad D.L P Z ^ 2
  have he : ∀ v Z, (eval v).mapMatrix (e Z) = D.e2 fun i => eval v (Z i) := fun v Z => by
    have a : (eval v).mapMatrix (ad D.L P Z) = ad D.L ℂ fun i => eval v (Z i) := by
      ext p q; simp [ad, Matrix.sum_apply]
    rw [map_add, map_add, map_one, Dt.e2, ← a, ← map_pow]
    generalize ad D.L P Z ^ 2 = Q
    exact congrArg _ (Matrix.ext fun p q => (map_mul (eval v) _ (Q p q)).trans
      (congrArg (· * eval v (Q p q)) (eval_C _)))
  have hZImpl : ∀ v i, eval v (Z i) = (c.B *ᵥ v) i := fun v i => by simp [Z, mulVec, dotProduct]
  have e1 : ∀ v, (eval v).mapMatrix (e Z) = D.e2 (c.B *ᵥ v) := fun v => (he v Z).trans (congrArg _ (_root_.funext (hZImpl v)))
  have e2 : ∀ v, (eval v).mapMatrix (e (-Z)) = D.e2 (-(c.B *ᵥ v)) := fun v =>
    (he v _).trans (congrArg _ (_root_.funext fun i => (map_neg _ _).trans (congrArg _ (hZImpl v i))))
  refine ⟨fun γ v => c.cd (arithmeticAction γ.1 (c.pt v)), (Units.coeHom _).comp (D.subMembership M).subtype, e Z, e (-Z),
    ⟨fun _ _ => ⟨rfl, rfl⟩, fun v => ⟨e1 v, e2 v⟩⟩, fun v h => ⟨?_, fun γ => ?_⟩,
    Matrix.ext fun p q => MvPolynomial.funext fun v => ?_, mulIdentity_73 D.mem⟩
  · exact (congrArg c.cd (congrFun SymplecticEmbeddingZilberPink.matrixInProof_7.arithmeticActionEqEval _)).trans (c.bij.1 v h).2
  · have m := c.bij.2 _ (arithmeticActionMembership (canonicalHeightsMulNonneg γ.2) (c.bij.1 v h).1)
    refine ⟨m.1, c.differentiableAtGtTop _ (canonicalHeightsMulNonneg γ.2) v h, fun δ => ?_⟩
    beta_reduce
    rw [m.2.1]
    exact congrArg c.cd (congrFun (SymplecticEmbeddingZilberPink.matrixInProof_7.arithmeticActionIdentity _ _) _)
  · have : (eval v).mapMatrix (e (-Z) * e Z) = (eval v).mapMatrix 1 := by
      rw [map_mul, e1, e2, map_one]
      exact mulEqOne_11 D.mem (by rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact mulVecSmulMulVecSubEq D.mem _)
    exact congrFun (congrFun this p) q

theorem subringMatrix_8 (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) : BaseCondition_6 := fun g r L M B ε => by
  obtain ⟨c, h⟩ := x.subringInProof_26 B.D
  obtain ⟨a₂, ρ₂, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := h M
  obtain ⟨π, hπ⟩ := coeffMembershipIdentity a j g r L
  let S : Matrix (Fin (g + r)) (Fin (g + r)) (MvPolynomial (matrixInProof_34 (g + r) ⊕ Fin c.N) ℂ) :=
    of fun i k => MvPolynomial.X (.inl (SiegelModularVarieties.SequenceOfBlowupsCondition.comapDistinct i k))
  have e : ∀ v (T : FlipCondition B.D.n (MvPolynomial _ ℂ)), (T.map (rename Sum.inr)).map (eval (σ := matrixInProof_34 (g + r) ⊕ Fin c.N) v) = T.map (eval (v ∘ .inr)) :=
    fun v T => Matrix.ext fun _ _ => eval_rename _ _ _
  have eSImpl : ∀ v, S.map (eval v) = sym (v ∘ .inl) := fun v => Matrix.ext fun i k => (eval_X _).trans (SiegelModularVarieties.SequenceOfBlowupsCondition.symEqComapDistinct (v ∘ .inl) i k).symm
  refine ⟨⟨c, ε, fun γ v => Sum.elim (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1.1 (v ∘ .inl)) (a₂ γ.2 (v ∘ .inr)),
    ⟨⟨fun γ => fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1, by simp⟩, fun γ δ => by simp [fromBlocks_multiply, smul_smul, mul_comm, -zsmul_eq_mul]⟩,
    fromBlocks (fromBlocks 1 S 0 1) 0 0 (TotalDegreeValuationSubringCondition.map (rename .inr)), fromBlocks (fromBlocks 1 (-S) 0 1) 0 0 (matrixInProof_24.map (rename .inr)),
    ((a.valuationBound g r).1.preimage (continuousLinearMapProj_2 Sum.inl).continuous).inter (c.op.1.preimage (continuousLinearMapProj_2 Sum.inr).continuous), fun v hvImpl => ⟨?_, fun γ => ?_⟩,
    ⟨?_, by simp [fromBlocks_multiply, h₂.2]⟩, fun γ v => ⟨by rw [(integrableGt.1 _ _).1], rfl⟩, fun v => ?_⟩, rfl⟩
  · rw [Prod.snd_one, (h₁ _ hvImpl.2).1]
    exact (congrArg (Sum.elim · _) (j.exactsSubmoduleIdentity _ _).1).trans (Sum.elim_comp_inl_inr v)
  · obtain ⟨b1Impl, b2Impl, -⟩ := (hπ γ.1).2 _ hvImpl.1
    obtain ⟨b3Impl, -, -, b4Impl⟩ := (j.exactsSubmoduleIdentity _ _).2 _ b1Impl
    obtain ⟨pointSubmoduleLePow, phiInProof, phiInProof_2⟩ := (h₁ _ hvImpl.2).2 γ.2
    exact ⟨⟨b2Impl, pointSubmoduleLePow⟩, analyticAtGtElim (analyticAtGt_4 _ b3Impl) (analyticAtGt_4 _ phiInProof), fun δ => congrArg₂ Sum.elim (b4Impl _).2 (phiInProof_2 _)⟩
  · have := congrArg (rename (R := ℂ) (Sum.inr : _ → matrixInProof_34 (g + r) ⊕ Fin c.N)).mapMatrix h₂.1
    rw [map_mul, map_one, AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply] at this
    simp [fromBlocks_multiply, this]
  · simp only [fromBlocks_map, e, (integrableGt.2 _).1, (integrableGt.2 _).2, Matrix.map_neg _ (map_neg (eval v)), eSImpl,
      Matrix.map_one _ (map_zero (eval v)) (map_one _), Matrix.map_zero _ (map_zero (eval v)), and_self]

variable {g r L M : ℕ} {B : SubmoduleFinAttributeCandData g} (G : AddSubmonoidAevalCondition B r L M)
theorem arithmeticActionIdentity_9 (γ : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField) {v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField} (h : v ∈ G.aMemIntermediateField.X) :
    MonodromyFramework.submoduleInProof_13 γ v = Sum.elim (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1.1 (v ∘ .inl)) (G.c.cd (arithmeticAction γ.2.1 (G.c.pt (v ∘ .inr)))) :=
  (MonodromyFramework.submoduleIdentity_12 γ h).trans (G.ha γ v).1
theorem castMatrixFromBlocks (R : Type) [CommRing R] (γ : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField) :
    MonodromyFramework.castMatrix R γ = fromBlocks (((G.ε γ.1 : ℤ) : R) • SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix R γ.1.1) 0 0 (γ.2.1.1.map (Int.cast : ℤ → R)) := by
  rw [MonodromyFramework.castMatrix, show G.aMemIntermediateField.ρ γ = _ from (G.ha γ 0).2]
  ext (i | i) (k | k) <;> simp [SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix, -zsmul_eq_mul]
end MixedShimura.A
