import P.SiegelModularVarieties.UniformizingMaps.FromBlocksSym
import P.SiegelModularVarieties.UniformizingMaps.SubgroupIdentity
import P.PureShimuraVarieties.ShimuraDatumOperations.UniformBounds

set_option autoImplicit false
noncomputable section
namespace MixedShimura.A
open Matrix Complex PureShimura Filter Topology Metric MvPolynomial SubmoduleFinAttributeCandData Function
open SiegelModularVarieties.SequenceOfBlowupsCondition (matrixInProof_34 sym isTranscendenceBasisEqTrdeg AnalyticOnNhdMatrixCondition matrixInProof_35 PolynomialMvPolynomialCondition_2 subInProof_4)

theorem mulEqSubmonoid (j : Jb) {G : ℕ} {m : Type} [Fintype m] {U : SiegelModularVarieties.SequenceOfBlowupsCondition.IooCarrierCondition G m} {v1} {C : SiegelModularVarieties.SequenceOfBlowupsCondition.submonoidMatrix U v1} (h : OptimalSubvarieties.UniformizingMaps.FullImpl U C) {Γ}
    (e : U.Γ = Γ) : ∃ ε : Γ →* ℤˣ, ∀ γ : Γ, ∀ v ∈ U.Ω, C.subgroupInProof_15 (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1 v) = ((ε γ : ℤ) : ℂ) • (SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ γ.1 * C.subgroupInProof_15 v) := by
  subst e
  by_cases z : ∀ v ∈ U.Ω, C.subgroupInProof_15 v = 0
  · exact ⟨1, fun γ v hvImpl => by rw [z _ (U.intermediateFieldAlgebraicNumbers γ γ.2 v hvImpl).1, z v hvImpl, mul_zero, smul_zero]⟩
  simp only [not_forall] at z
  obtain ⟨v, hvImpl, n⟩ := z
  have : ∀ γ : U.Γ, ∃ ε : ℤˣ, ∀ v ∈ U.Ω, C.subgroupInProof_15 (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1 v) = ((ε : ℤ) : ℂ) • (SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ γ.1 * C.subgroupInProof_15 v) := fun γ => by
    obtain ⟨s, s1, s2⟩ := h.sign γ γ.2
    rcases mul_self_eq_one_iff.1 ((sq s).symm.trans s1) with rfl | rfl
    exacts [⟨1, by simpa using s2⟩, ⟨-1, by simpa using s2⟩]
  choose ε e using this
  have mu : ∀ γ δ : SiegelModularVarieties.submoduleAddSubmonoid G, SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ (γ * δ) = SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ γ * SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ δ := fun _ _ =>
    Matrix.map_mul (f := Int.castRingHom ℂ)
  refine ⟨MonoidHom.mk' ε fun γ δ => ?_, e⟩
  have := e (γ * δ) v hvImpl
  rw [Subgroup.coe_mul, (((j.exactsSubmoduleIdentity _ _).2 _ (U.arrGt_2 δ δ.2 v hvImpl)).2.2.2 _).2, e γ _ (U.intermediateFieldAlgebraicNumbers δ δ.2 v hvImpl).1, e δ v hvImpl, mul_smul_comm,
    smul_smul, ← mul_assoc, ← mu] at this
  refine Units.ext (Int.cast_injective (α := ℂ) ((smul_left_injective ℂ (fun z => n ?_) this).symm.trans (Int.cast_mul _ _).symm))
  rw [← one_mul (C.subgroupInProof_15 v), ← Matrix.map_one _ Int.cast_zero Int.cast_one, ← mul_zero (SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ (γ.1 * δ.1)⁻¹), ← z, ← mul_assoc, ← mu,
    inv_mul_cancel]
  rfl

section
variable {a b m m' : Type} [Fintype a] [Fintype b] [Fintype m] [Fintype m']
theorem elimGt_46 {x : (a → ℂ) → m → ℂ} {x' : (b → ℂ) → m' → ℂ} {f : a → m} {f' : b → m'} {v : a ⊕ b → ℂ}
    (h : AnalyticAt ℂ x (v ∘ .inl)) (h' : AnalyticAt ℂ x' (v ∘ .inr)) (i : Injective (fderiv ℂ (fun y p => x y (f p)) (v ∘ .inl)))
    (i' : Injective (fderiv ℂ (fun y p => x' y (f' p)) (v ∘ .inr))) :
    Injective (fderiv ℂ (fun (y : a ⊕ b → ℂ) p => Sum.elim (x (y ∘ .inl)) (x' (y ∘ .inr)) (Sum.map f f' p)) v) := fun w w' e => by
  rw [fderiv_pi fun p => (analyticAt_pi_iff.1 (analyticAtGtElim (analyticAtGt_4 _ h) (analyticAtGt_4 _ h')) _).differentiableAt] at e
  replace h := analyticAt_pi_iff.1 h
  replace h' := analyticAt_pi_iff.1 h'
  rw [fderiv_pi fun p => (h _).differentiableAt] at i
  rw [fderiv_pi fun p => (h' _).differentiableAt] at i'
  rw [← Sum.elim_comp_inl_inr w, ← Sum.elim_comp_inl_inr w', i (_root_.funext fun p => (fderivIdentity_28 _ (h _) w).symm.trans
    ((congrFun e (.inl p)).trans (fderivIdentity_28 _ (h _) w'))), i' (_root_.funext fun p => (fderivIdentity_28 _ (h' _) w).symm.trans
    ((congrFun e (.inr p)).trans (fderivIdentity_28 _ (h' _) w')))]
end
theorem elimRenameGt {d d' : Type} {W W'} {ξ : (d → ℂ) → d → ℂ} {finiteIndexInProof : (d' → ℂ) → d' → ℂ} {φ : (d → ℂ) → ℂ} {ι : d → d'}
    (i : Injective ι) (h : PolynomialMvPolynomialCondition_2 W ξ φ) (e : ∀ v ∈ W', v ∘ ι ∈ W ∧ finiteIndexInProof v ∘ ι = ξ (v ∘ ι)) : PolynomialMvPolynomialCondition_2 W' finiteIndexInProof fun v => φ (v ∘ ι) :=
  h.elim fun P p => ⟨P.map (rename ι).toRingHom, (Polynomial.map_ne_zero_iff (rename_injective ι i)).2 p.1, fun v hvImpl => by
    rw [← p.2 _ (e v hvImpl).1, subInProof_4, subInProof_4, Polynomial.map_map, ← (e v hvImpl).2]
    exact congrArg (fun f => (P.map f).eval _) (RingHom.ext fun _ => eval_rename _ _ _)⟩
theorem zeroGt_9 {E d : Type} {W : Set E} {ξ : E → d → ℂ} : PolynomialMvPolynomialCondition_2 W ξ fun _ => 0 :=
  ⟨Polynomial.X, Polynomial.X_ne_zero, fun _ _ => by simp [subInProof_4]⟩

section
variable {g r L M M' : ℕ} {B : SubmoduleFinAttributeCandData g} {G : AddSubmonoidAevalCondition B r L M} {m₁ m : Type} [Fintype m₁] [Fintype m]
  {U₁ : SiegelModularVarieties.SequenceOfBlowupsCondition.IooCarrierCondition (g + r) m₁} (mu : OptimalSubvarieties.UniformizingMaps.SubmoduleCompletionMeasureCondition U₁) (gam : U₁.Γ = OptimalSubvarieties.subgroupInProof_5 g r L)
  {a ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂} (integrableGt : MonodromyFramework.ArithmeticActionMvPolynomial G.c M a ρ TotalDegreeValuationSubringCondition matrixInProof_24) {U : MonodromyFramework.IooCarrierCondition ⟨Fin G.c.N, Fin B.D.n, B.D.subMembership M, G.c.Ω, a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, B.D.natDegreeNeEval_2 B.D.y₀, G.c.op.1, h₁, h₂⟩ m}
  (hΓ : U.Γ = ⊤)
theorem ofRealIdentity_6 {a b : Type} : Continuous fun p : (a → ℂ) × (b → ℂ) => Sum.elim p.1 p.2 :=
  continuous_pi fun i => i.rec (fun i => (continuous_apply i).comp continuous_fst) fun i => (continuous_apply i).comp continuous_snd
theorem optionEquivLeftEqAeval_3 {a b : Type} [Fintype a] [Fintype b] {s t} (h : IsOpen s) (h' : IsOpen t) :
    IsOpen {v : a ⊕ b → ℂ | v ∘ .inl ∈ s ∧ v ∘ .inr ∈ t} := (h.preimage (continuousLinearMapProj_2 Sum.inl).continuous).inter (h'.preimage (continuousLinearMapProj_2 Sum.inr).continuous)
include mu integrableGt in
theorem ac (γ : MonodromyFramework.submoduleAddSubmonoid G.aMemIntermediateField) {v : MonodromyFramework.submoduleInProof_9 G.aMemIntermediateField} (h : v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω) :
    MonodromyFramework.submoduleInProof_13 γ v = Sum.elim (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1.1 (v ∘ .inl)) (MonodromyFramework.submoduleInProof_13 (g := ⟨_, _, _, _, a, ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, _, G.c.op.1, h₁, h₂⟩) γ.2 (v ∘ .inr)) :=
  have m := U.arrGt_2 1 (one_mem _) _ h.2
  (arithmeticActionIdentity_9 G γ ⟨mu.mem _ h.1, m⟩).trans (congrArg (Sum.elim _) ((MonodromyFramework.submoduleIdentity_12 _ m).trans (integrableGt.1 _ _).1).symm)
def inrGtEqMatrix : MonodromyFramework.IooCarrierCondition G.aMemIntermediateField (m₁ ⊕ m) where
  Γ := ⊤
  Ω := {v | v ∘ .inl ∈ U₁.Ω ∧ v ∘ .inr ∈ U.Ω}
  x v := Sum.elim (U₁.x (v ∘ .inl)) (U.x (v ∘ .inr))
  isOpen := optionEquivLeftEqAeval_3 U₁.isOpen U.isOpen
  arrGt_2 _ _ v h := ⟨mu.mem _ h.1, U.arrGt_2 1 (one_mem _) _ h.2⟩
  intermediateFieldAlgebraicNumbers γ _ v h := by
    rw [ac mu integrableGt γ h]
    have b1Impl := U₁.intermediateFieldAlgebraicNumbers _ (gam.ge γ.1.2) _ h.1
    have b2Impl := U.intermediateFieldAlgebraicNumbers γ.2 (hΓ.ge trivial) _ h.2
    exact ⟨⟨b1Impl.1, b2Impl.1⟩, congrArg₂ Sum.elim b1Impl.2 b2Impl.2⟩
  analyticAtGtPolynomial v h := analyticAtGtElim (analyticAtGt_4 _ (U₁.analyticAtGtPolynomial _ h.1)) (analyticAtGt_4 _ (U.analyticAtGtPolynomial _ h.2))
  imm v h := (U₁.imm _ h.1).elim fun _ i₁ => (U.imm _ h.2).elim fun _ i₂ => ⟨_, elimGt_46 (U₁.analyticAtGtPolynomial _ h.1) (U.analyticAtGtPolynomial _ h.2) i₁ i₂⟩
  proper K hK := by
    obtain ⟨K₁, b1Impl, b2Impl, b3Impl⟩ := U₁.proper _ (hK.image (continuousLinearMapProj_2 Sum.inl).continuous)
    obtain ⟨K₂, b4Impl, pointSubmoduleLePow, phiInProof⟩ := U.proper _ (hK.image (continuousLinearMapProj_2 Sum.inr).continuous)
    refine ⟨_, ?_, (b2Impl.prod pointSubmoduleLePow).image ofRealIdentity_6, fun v h k => ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨b1Impl hp.1, b4Impl hp.2⟩
    · obtain ⟨γ, c1, c2⟩ := b3Impl _ h.1 ⟨_, k, rfl⟩
      obtain ⟨δ, -, c3Impl⟩ := phiInProof _ h.2 ⟨_, k, rfl⟩
      exact ⟨(⟨γ, gam.le c1⟩, δ), trivial, (_, _), ⟨c2, c3Impl⟩, (ac mu integrableGt (⟨γ, gam.le c1⟩, δ) h).symm⟩
theorem gamIntegrableGt (sep : MonodromyFramework.SubmoduleLiftCondition U) : MonodromyFramework.SubmoduleLiftCondition (inrGtEqMatrix mu gam integrableGt hΓ) := fun v h v' h' e => by
  obtain ⟨γ, c1, c2⟩ := mu.sep _ h.1 _ h'.1 (congrArg (· ∘ Sum.inl) e)
  obtain ⟨δ, -, c3Impl⟩ := sep _ h.2 _ h'.2 (congrArg (· ∘ Sum.inr) e)
  exact ⟨(⟨γ, gam.le c1⟩, δ), trivial, (Sum.elim_comp_inl_inr v').symm.trans ((congrArg₂ Sum.elim c2 c3Impl).trans
    (ac mu integrableGt (⟨γ, gam.le c1⟩, δ) h).symm)⟩
theorem existsGamIntegrableGt {P₁ P} (hP₁ : OptimalSubvarieties.UniformizingMaps.IsPrimeMvPolynomialCondition_2 U₁ P₁) (hP : MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P) (cn : IsPreconnected U.Ω) (ne : (inrGtEqMatrix mu gam integrableGt hΓ).Ω.Nonempty) : ∃ P, MonodromyFramework.IsPrimeMvPolynomialCondition_2 (inrGtEqMatrix mu gam integrableGt hΓ) P := by
  set V := inrGtEqMatrix mu gam integrableGt hΓ
  refine ⟨vanishingIdeal ℂ (V.x '' V.Ω), ⟨(Ideal.ne_top_iff_one _).2 fun h => ne.elim fun v hvImpl =>
    one_ne_zero ((map_one _).symm.trans (h _ ⟨v, hvImpl, rfl⟩)), fun {p q} h => or_iff_not_imp_left.2 fun n => ?_⟩,
    Set.ext fun y => ⟨fun h => ?_, fun h p hp => hp _ h⟩⟩
  · have pc : IsPreconnected V.Ω := by
      convert (mu.conn.prod cn).image _ ofRealIdentity_6.continuousOn
      exact Set.ext fun v => ⟨fun h => ⟨(_, _), h, Sum.elim_comp_inl_inr v⟩, by rintro ⟨p, hp, rfl⟩; exact hp⟩
    have analyticAtGtPolynomial : ∀ p : MvPolynomial _ ℂ, AnalyticOnNhd ℂ (fun v => aeval (V.x v) p) V.Ω := fun p v hvImpl =>
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.1 (V.analyticAtGtPolynomial v hvImpl)) p
    simp only [mem_vanishingIdeal_iff, Set.forall_mem_image, not_forall, map_mul] at n h ⊢
    obtain ⟨v, hvImpl, n⟩ := n
    exact (analyticAtGtPolynomial q).eqOn_zero_of_preconnected_of_eventuallyEq_zero pc hvImpl ((((analyticAtGtPolynomial p v hvImpl).continuousAt.eventually_ne n).and
      (V.isOpen.mem_nhds hvImpl)).mono fun y hy => (mul_eq_zero.1 (h hy.2)).resolve_left hy.1)
  · obtain ⟨v₁, b1Impl, b2Impl⟩ := hP₁.2.le (show y ∘ .inl ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, hvImpl, rfl⟩
      exact (aeval_rename _ _ _).trans (hP₁.2.ge ⟨_, hvImpl.1, rfl⟩ p hp))))
    obtain ⟨v₂, b3Impl, b4Impl⟩ := hP.2.le (show y ∘ .inr ∈ _ from fun p hp => (aeval_rename _ _ _).symm.trans (h _ (by
      rintro _ ⟨v, hvImpl, rfl⟩
      exact (aeval_rename _ _ _).trans (hP.2.ge ⟨_, hvImpl.2, rfl⟩ p hp))))
    exact ⟨Sum.elim v₁ v₂, ⟨b1Impl, b3Impl⟩, (congrArg₂ Sum.elim b2Impl b4Impl).trans (Sum.elim_comp_inl_inr y)⟩
def evalIdentity_12 {c₀} (X : OptimalSubvarieties.UniformizingMaps.MatrixIsOpenConvexIsConnectedData g r M' L c₀) {v₁ v₂} (m1 : v₁ ∈ X.U.Ω) (C : MonodromyFramework.submonoidMatrix U v₂) (specOfHom : C.μ = 1) (hDLeG : ∀ γ, ∀ v ∈ U.Ω, C.subgroupInProof_15 (MonodromyFramework.submoduleInProof_13 γ v) = MonodromyFramework.castMatrix ℂ γ * C.subgroupInProof_15 v)
    (hε : ∀ γ : OptimalSubvarieties.subgroupInProof_5 g r L, ∀ v ∈ X.U.Ω, X.C.subgroupInProof_15 (SiegelModularVarieties.SequenceOfBlowupsCondition.submoduleInProof_13 γ.1 v) = ((G.ε γ : ℤ) : ℂ) • (SiegelModularVarieties.SequenceOfBlowupsCondition.castMatrix ℂ γ.1 * X.C.subgroupInProof_15 v)) :
    MonodromyFramework.submonoidMatrix (inrGtEqMatrix X.mu X.gam integrableGt hΓ) (Sum.elim v₁ v₂) where
  subgroupInProof_15 v := fromBlocks (X.C.subgroupInProof_15 (v ∘ .inl)) 0 0 (C.subgroupInProof_15 (v ∘ .inr))
  μ := 1
  f := Sum.map X.C.f C.f
  W := {v | v ∘ .inl ∈ X.C.W ∧ v ∘ .inr ∈ C.W}
  B := Sum.elim (fun k v => fromBlocks (X.C.B k (v ∘ .inl)) 0 0 0) fun k v => fromBlocks 0 0 0 (C.B k (v ∘ .inr))
  subgroupInProof_30 := fromBlocksGt (fun i k _ h => analyticAtGt_4 _ (X.C.subgroupInProof_30 i k _ h.1)) fun i k _ h => analyticAtGt_4 _ (C.subgroupInProof_30 i k _ h.2)
  zMod_5 γ _ v h := ⟨1, one_ne_zero, by
    rw [one_smul, castMatrixFromBlocks, fromBlocksIdentity_2, ac X.mu integrableGt γ h, smul_mul_assoc, ← hε _ _ h.1, ← (integrableGt.1 γ.2 0).2]
    exact congrArg _ (hDLeG _ _ h.2)⟩
  flag v h := by
    have b1Impl := X.C.flag _ h.1
    have b2Impl : _ * matrixInProof_24.map _ * _ * _ = _ := C.flag _ h.2
    rw [(integrableGt.2 _).2] at b2Impl
    change (1 - fromBlocks _ 0 0 _) * G.matrixInProof_24.map _ * _ * fromBlocks _ 0 0 _ = 0
    rw [(G.hT v).2, fromBlocksIdentity_5, fromBlocksIdentity_5, fromBlocksIdentity_2, fromBlocksIdentity_2, fromBlocksIdentity_2, b2Impl, ← fromBlocks_toBlocks (X.C.subgroupInProof_15 _), b1Impl]
    simp [fromBlocks_multiply]
  isOpen := optionEquivLeftEqAeval_3 X.C.isOpen C.isOpen
  mem := ⟨X.full.all.1.ge m1, C.mem⟩
  sub _ h := ⟨X.C.sub h.1, C.sub h.2⟩
  chartImpl _ h := elimGt_46 (X.U.analyticAtGtPolynomial _ (X.C.sub h.1)) (U.analyticAtGtPolynomial _ (C.sub h.2)) (X.C.chartImpl _ h.1) (C.chartImpl _ h.2)
  analyticOnNhdInProof_7 := analyticOnNhd_const
  ne _ h := ⟨one_ne_zero, (det_fromBlocks_zero₂₁ _ _ _).trans_ne (mul_ne_zero (X.C.ne _ h.1).2 (C.ne _ h.2).2)⟩
  complexInProof_3 k := k.rec (fun k => fromBlocksGt (fun i l _ h => analyticAtGt_4 _ (X.C.complexInProof_3 k i l _ h.1)) fun _ _ => analyticOnNhd_const)
    fun k => fromBlocksGt (fun _ _ => analyticOnNhd_const) fun i l _ h => analyticAtGt_4 _ (C.complexInProof_3 k i l _ h.2)
  conn v h w := by
    have b1Impl := X.C.conn _ h.1 (w ∘ .inl)
    have b2Impl := C.conn _ h.2 (w ∘ .inr)
    simp only [specOfHom, X.full.all.2, Pi.one_apply, _root_.inv_one, one_smul] at b1Impl b2Impl ⊢
    rw [matrixEqFromBlocks_2, show matrixInProof_35 ℂ (fun y => X.C.subgroupInProof_15 (y ∘ .inl)) v w = _ from
      (Matrix.ext fun i k => fderivIdentity_28 _ (X.C.subgroupInProof_30 i k _ (X.C.sub h.1)) w).trans b1Impl, show matrixInProof_35 ℂ (fun y => C.subgroupInProof_15 (y ∘ .inr)) v w = _ from
      (Matrix.ext fun i k => fderivIdentity_28 _ (C.subgroupInProof_30 i k _ (C.sub h.2)) w).trans b2Impl, ← fromBlocksIdentity_2, Fintype.sum_sum_type]
    simp only [← fderivIdentity_28 _ (analyticAt_pi_iff.1 (X.U.analyticAtGtPolynomial _ (X.C.sub h.1)) _), ← fderivIdentity_28 _ (analyticAt_pi_iff.1 (U.analyticAtGtPolynomial _ (C.sub h.2)) _)]
    congr 1
    ext (i | i) (k | k) <;> simp [Matrix.sum_apply, inrGtEqMatrix]
  coeffNeEval := by
    rintro (l | l)
    exacts [elimRenameGt Sum.inl_injective (X.C.coeffNeEval l) fun _ h => ⟨h.1, rfl⟩, elimRenameGt Sum.inr_injective (C.coeffNeEval l) fun _ h => ⟨h.2, rfl⟩]
  algB := by
    rintro (k | k) (i | i) (l | l)
    exacts [elimRenameGt Sum.inl_injective (X.C.algB k i l) fun _ h => ⟨h.1, rfl⟩, zeroGt_9, zeroGt_9, zeroGt_9, zeroGt_9, zeroGt_9, zeroGt_9,
      elimRenameGt Sum.inr_injective (C.algB k i l) fun _ h => ⟨h.2, rfl⟩]
end

theorem fullGam (a : SubmoduleFrameSubalgebraEmbGraphData) (x : LieCanonicalHeightsAddBoundGraphData) (j : Jb) : BaseSubmonoidMatrixCondition := by
  intro g r L M M' B c₀ X κ _ θ 𝒯 k₀ hM h3 hB z hz m1 n0
  obtain ⟨ε, hε⟩ := mulEqSubmonoid j X.full X.gam
  obtain ⟨G, rfl⟩ := subringMatrix_8 a x j g r L M B ε
  obtain ⟨a₂, ρ₂, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := matrixEqMul_6 G.c M
  obtain ⟨T, hT, 𝒰, s1, s2, s3Impl⟩ := MonodromyFramework.valueEqZero_7 hB.model hz.2 n0
  obtain ⟨U, hΓ, mvPowerSeriesPderiv, hx, sep, cn, zc, im⟩ := x.ub B.D G.c M a₂ ρ₂ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 hM hB T hT 𝒰 s1 k₀ s2
  have bjImpl := G.c.bij.2 _ hz.2
  have prodEqMul : G.c.cd z.2 ∈ U.Ω := mvPowerSeriesPderiv ▸ ⟨bjImpl.1, by rwa [Set.mem_preimage, bjImpl.2.1]⟩
  obtain ⟨P, hP⟩ := zc ⟨_, prodEqMul⟩
  obtain ⟨f, hf⟩ := im _ prodEqMul
  have hU : ∀ v ∈ U.Ω, θ (G.c.pt v) k₀ ≠ 0 ∧ ∀ k, U.x v (some k) = SiegelModularVarieties.F.totalDegreeEqAeval θ k₀ (G.c.pt v) k := fun v hvImpl =>
    ⟨Finset.prod_ne_zero_iff.1 (mvPowerSeriesPderiv.subset hvImpl).2.2 _ s2, fun k => by rw [hx]; rfl⟩
  obtain ⟨C, eCImpl, specOfHom, hDLeG⟩ := subgroupIdentity_6 x.ch x.aut j.rangeMemSubring x.mod x.analyticAtLeTrans B.D G.c M a₂ ρ₂ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ 𝒯 U P k₀ f hM h3 hB hP hU _ prodEqMul hf
  exact ⟨G, inrGtEqMatrix X.mu X.gam integrableGt hΓ, _, evalIdentity_12 integrableGt hΓ X m1 C specOfHom hDLeG hε, Prod.ext (SiegelModularVarieties.SequenceOfBlowupsCondition.symIdentity_2 hz.1.1) bjImpl.2.1, rfl, gamIntegrableGt X.mu X.gam integrableGt hΓ sep,
    existsGamIntegrableGt X.mu X.gam integrableGt hΓ X.evalIdentity_18 hP cn ⟨Sum.elim (isTranscendenceBasisEqTrdeg z.1) (G.c.cd z.2), m1, prodEqMul⟩, fun v h => ⟨h.1, rfl, hU _ h.2⟩,
    fun p => ⟨f p, congrArg Sum.inr (congrFun eCImpl p)⟩, fun p => rfl, fun v h => ⟨_, show (1 : ℂ)⁻¹ • _ = _ by rw [_root_.inv_one, one_smul]; rfl⟩⟩
end MixedShimura.A
