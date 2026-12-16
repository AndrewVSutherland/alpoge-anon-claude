import P.MixedShimuraVarieties.MixedShimuraData.Split

set_option autoImplicit false
noncomputable section
namespace MixedShimura.ModelSequenceOfBlowupsCondition
open Matrix Complex PureShimura Filter Topology SubmoduleFinAttributeCandData MixedShimura.L
open SiegelModularVarieties (Pt IdealIndRenameBindData ofRealIdentity)
open SiegelModularVarieties.SequenceOfBlowupsCondition (sym isTranscendenceBasisEqTrdeg submoduleInProof_100 symIdentity_2 symEqV HsInProof zilberPinkHeightsIdentity)
open OptimalSubvarieties (co matrixInProof_12 rankLeMinpoly morGt zzImpl ssImpl detEqUniv)
open OptimalSubvarieties.UniformizingMaps (elimCard_4 elimCard_2 prodNeElimCard)
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition B.D.n ℝ → κ → ℂ} {W : Set (B.P r)} {G : MonodromyFramework.MatrixMvPolynomialMatrixZeroLocus} {Φ : MonodromyFramework.submoduleInProof_9 G → B.P r}

theorem subgroupMemComapMem (a : SubmoduleFrameSubalgebraEmbGraphData) {A : Set ℂ} {T : ℂ → Pt (g + r)} (m : ∀ u ∈ HsInProof, T u ∈ detEqUniv g r) (h : ConstAlgebraMapMemCondition (ex A) T)
    (j : ConstAlgebraMapMemCondition (ex A) fun u => matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T u)))) : ConstAlgebraMapMemCondition (ex A) fun u => OptimalSubvarieties.grImpl (T u) := by
  have mu : ∀ {a b c : Type} [Fintype b] (P : Matrix a b ℝ) (Q : Matrix b c ℝ), matrixInProof_12 (P * Q) = matrixInProof_12 P * matrixInProof_12 Q :=
    fun _ _ => Matrix.map_mul (f := ofRealHom)
  have injectiveIdentity : ∀ {a b : Type} (P Q : Matrix a b ℝ), matrixInProof_12 (P - Q) = matrixInProof_12 P - matrixInProof_12 Q := fun _ _ => Matrix.ext fun _ _ => ofReal_sub _ _
  have z : ConstAlgebraMapMemCondition (ex A) fun u => zzImpl (T u) := .algebraMapLeMul fun i j => h.existsNeZeroInjective _ _
  have z' : ∀ f : ℂ → ℝ, (∀ t, |f t| ≤ ‖t‖) → ConstAlgebraMapMemCondition (ex A) fun u => matrixInProof_12 (fromRows ((zzImpl (T u)).map f) (0 : Matrix (Fin g) _ ℝ)) := fun f b =>
    .algebraMapLeMul (Sum.rec (fun i j => sumLeCard (z.existsNeZeroInjective i j) fun u _ _ => (norm_real _).trans_le (b _)) fun i j => (ex A).zero_mem)
  have v : ConstAlgebraMapMemCondition (ex A) fun u => matrixInProof_12 (morGt (T u)) := ((z' re abs_re_le_norm).intermediateFieldGt (j.mul (z' im abs_im_le_norm))).evalInProof_2 fun u _ => by
    rw [← mu, ← injectiveIdentity, ofRealIdentity, fromBlocks_mul_fromRows]
    congr 1
    ext (i | i) k <;> simp [morGt, Matrix.mul_assoc]
  have v2 : ConstAlgebraMapMemCondition (ex A) fun u => matrixInProof_12 (morGt (T u)).toRows₂ := .algebraMapLeMul fun i j => v.existsNeZeroInjective (Sum.inr i) j
  have s : ConstAlgebraMapMemCondition (ex A) fun u => ssImpl (T u) := (ConstAlgebraMapMemCondition.algebraMapLeMul fun i j => h.existsNeZeroInjective _ _).add (((v2.algebraicIndependentEqZero.mul z).add (z.algebraicIndependentEqZero.mul v2)).smul _)
  have w : ConstAlgebraMapMemCondition (ex A) fun u => matrixInProof_12 (ofRealIdentity (rankLeMinpoly (T u)) * morGt (T u)) := (j.mul v).evalInProof_2 fun u _ => mu _ _
  have b : ConstAlgebraMapMemCondition (ex A) fun u => matrixInProof_12 (OptimalSubvarieties.bkImpl (morGt (T u)) (ofRealIdentity (rankLeMinpoly (T u)) * morGt (T u))) :=
    (((w.algebraicIndependentEqZero.mul (.const (matrixInProof_12 (J (Fin g) ℝ)))).mul v).intermediateFieldGt ((v.algebraicIndependentEqZero.mul (.const (matrixInProof_12 (J (Fin g) ℝ)))).mul w)).evalInProof_2 fun u _ => by
      rw [OptimalSubvarieties.bkImpl, injectiveIdentity, mu _ (morGt _), mu _ (J _ _), mu _ (_ * _), mu _ (J _ _)]; rfl
  have p := (v.smul I).intermediateFieldGt w
  refine ConstAlgebraMapMemCondition.evalInProof_2 (.algebraMapLeMul fun i k => ?_) fun u h => (a.l.extInProof_9 g r _ (m u h)).2.2.1
  obtain ⟨i, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective i
  obtain ⟨k, rfl⟩ := (OptimalSubvarieties.e3Impl g r).surjective k
  simp only [OptimalSubvarieties.analyticAtIdentity, OptimalSubvarieties.detEqFromCols, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  have c := (ex A).algebraMap_mem
  rcases i with i | i | i <;> rcases k with k | k | k
  exacts [j.existsNeZeroInjective i k, c _, p.existsNeZeroInjective i k, neg_mem ((p.algebraicIndependentEqZero.mul (.const _)).existsNeZeroInjective i k), c _, ((s.smul _).intermediateFieldGt (b.smul _)).existsNeZeroInjective i k, c _, c _, c _]

variable (θ Φ) in
structure Loc (c₀ : OptimalSubvarieties.elimAddCases g r M × κ) (𝒰 : Finset (OptimalSubvarieties.elimAddCases g r M × κ)) (U : MonodromyFramework.IooCarrierCondition G (Option (OptimalSubvarieties.elimAddCases g r M × κ))) : Prop where
  top : U.Γ = ⊤
  om : U.Ω = G.X ∩ Φ ⁻¹' elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰
  x : U.x = fun v => elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (Φ v)
  analyticAtGtPolynomial : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v
  evalIdentity_18 : U.Ω.Nonempty → ∃ P, MonodromyFramework.IsPrimeMvPolynomialCondition_2 U P
  conn : IsPreconnected U.Ω
  sep : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → Φ v' ∈ fixedFieldMemIcc M {Φ v}
  canonicalHeights_11 : ∀ β, MonodromyFramework.AnalyticOnNhdMapsToCondition_4 U β → (ConstAlgebraMapMemCondition (ex mulEqDiagonal) fun u => (OptimalSubvarieties.grImpl (Φ (β u)).1, comapIdentity (Φ (β u)).2)) ∧
    (∀ i j, (fun u => (Real.exp |(ssImpl (Φ (β u)).1 i j).im| : ℂ)) ∈ ex mulEqDiagonal) ∧
    (fun u => (co M (Φ (β u)).1 c₀.1)⁻¹) ∈ ex mulEqDiagonal ∧ (fun u => (θ (Φ (β u)).2 c₀.2)⁻¹) ∈ ex mulEqDiagonal
theorem memSep {𝒯 finiteSet} (y : LieCanonicalHeightsAddBoundGraphData) (submoduleInProof_8 : OptimalSubvarieties.OffMonoBaseVarTData g r M 𝒯) (b : B.D.Base M θ finiteSet) {z z' : B.P r} (m : z ∈ B.X r) (h : z' ∈ fixedFieldMemIcc M {z}) :
    IdealIndRenameBindData (intermediateFieldIdentity (co M) θ z) (intermediateFieldIdentity (co M) θ z') ∧ IdealIndRenameBindData (intermediateFieldIdentity (co M) θ z') (intermediateFieldIdentity (co M) θ z) := by
  obtain ⟨γ, u, δ, v, _, rfl, rfl⟩ := h
  obtain ⟨s, s0, e⟩ := ((submoduleInProof_8.mem γ).1 u).2 _ m.1
  obtain ⟨t, t0, e'⟩ := (b.sep _ m.2 _ ((((y.lv _ M).1 δ).1 v).1.2.le ⟨_, m.2, rfl⟩)).2 ⟨δ, v, rfl⟩
  refine ⟨⟨s * t, mul_ne_zero s0 t0, funext fun i => ?_⟩, s⁻¹ * t⁻¹, by simp [s0, t0], funext fun i => ?_⟩ <;>
    simp only [intermediateFieldIdentity, e, e', Pi.smul_apply, smul_eq_mul] <;> field_simp
theorem valuationIdentity_2 (a : SubmoduleFrameSubalgebraEmbGraphData) (y : LieCanonicalHeightsAddBoundGraphData) (subringInProof_19 : subringInProof_16) (M0 : 0 < M) {c hMinpolyIdentityPar hBaseInProof_4 𝒯} (valuationLtOne : OptimalSubvarieties.ValuationCondition g M c hMinpolyIdentityPar) (b : B.D.Base M θ hBaseInProof_4)
    (finsuppAntidiagIffDegree : SiegelModularVarieties.F.ModelInProof (B.X r) (intermediateFieldIdentity (co M) θ) 𝒯) {p} (pXImpl : p ∈ B.X r) : ∃ c₀ 𝒰, c₀ ∈ 𝒰 ∧ p ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 ∧
      ∀ W G Φ π, subalgebraInProof_8 M W G Φ π → SiegelModularVarieties.F.Subvariety (B.X r) (SiegelModularVarieties.F.isHomogeneousIdentity (intermediateFieldIdentity (co M) θ)) (fixedFieldMemIcc M W) → ∃ U, Loc θ Φ c₀ 𝒰 U := by
  classical
  have submoduleInProof_8 := a.b.extInProof_2 g r M c hMinpolyIdentityPar valuationLtOne
  obtain ⟨c₀, n₀⟩ := Function.ne_iff.1 (finsuppAntidiagIffDegree.ne p pXImpl)
  obtain ⟨finiteSet_8, u₁⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ co M p.1 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  obtain ⟨finiteSet_7, lamSubmodule⟩ : ∃ 𝒰 : Finset _, ∀ k, k ∈ 𝒰 ↔ θ p.2 k ≠ 0 := ⟨Finset.univ.filter _, fun k => Finset.mem_filter_univ k⟩
  have u : ∀ k, k ∈ finiteSet_8 ×ˢ finiteSet_7 ↔ intermediateFieldIdentity (co M) θ p k ≠ 0 := fun k => by rw [Finset.mem_product, u₁, lamSubmodule, intermediateFieldIdentity, mul_ne_zero_iff]
  have c0 := (u c₀).2 n₀
  obtain ⟨c1, c2⟩ := Finset.mem_product.1 c0
  refine ⟨c₀, _, c0, ⟨pXImpl, Finset.prod_ne_zero_iff.2 fun k => (u k).1⟩, fun W G Φ π h mvPolynomialInProof_9 => ?_⟩
  have X : ∀ v ∈ G.X, Φ v ∈ B.X r := fun v m => h.im.2 (h.im.1.le ⟨v, m, rfl⟩)
  have om : ∀ z, z ∈ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) (finiteSet_8 ×ˢ finiteSet_7) ↔ z.1 ∈ elimCard_4 (detEqUniv g r) (co M) finiteSet_8 ∧ z.2 ∈ elimCard_4 B.D.X θ finiteSet_7 := fun z => by
    simp only [elimCard_4, Set.mem_ofPred, Finset.prod_ne_zero_iff, Finset.mem_product, intermediateFieldIdentity, mul_ne_zero_iff]
    exact ⟨fun m => ⟨⟨m.1.1, fun k i => (m.2 (k, c₀.2) ⟨i, c2⟩).1⟩, m.1.2, fun k i => (m.2 (c₀.1, k) ⟨c1, i⟩).2⟩,
      fun m => ⟨⟨m.1.1, m.2.1⟩, fun k i => ⟨m.1.2 _ i.1, m.2.2 _ i.2⟩⟩⟩
  have factorialBound : OptimalSubvarieties.UniformizingMaps.ContainsSpecialLinearImpl hMinpolyIdentityPar finiteSet_8 := ⟨(submoduleInProof_8.off _ pXImpl.1).1.imp fun T i => ⟨i.1, fun k j => (u₁ _).2 (Finset.prod_ne_zero_iff.1 i.2 k j)⟩,
    fun o => ((submoduleInProof_8.off _ pXImpl.1).2 o).imp fun k => (u₁ _).2⟩
  obtain ⟨U₁, i₁, mu, -⟩ := (subringInProof_19.mulNotMemNonunits g r M c hMinpolyIdentityPar valuationLtOne).2 _ factorialBound _ c1
  obtain ⟨C, hC⟩ := y.subringInProof_26 B.D
  obtain ⟨a', ρ, TotalDegreeValuationSubringCondition, matrixInProof_24, integrableGt, h₁, h₂⟩ := hC M
  obtain ⟨T, t1, t2⟩ := b.model.aevalIdentity_3 _ pXImpl.2
  obtain ⟨U₂, -, j1Impl, j2Impl, -⟩ := y.ub B.D C M a' ρ TotalDegreeValuationSubringCondition matrixInProof_24 h₁ h₂ integrableGt κ θ hBaseInProof_4 M0 b T t1 finiteSet_7
    (fun k j => (lamSubmodule _).2 (Finset.prod_ne_zero_iff.1 t2 k j)) _ c2
  obtain ⟨Q₁, q₁⟩ := elimCardEqEval (.sectL _ c₀.2) (𝒰 := finiteSet_8 ×ˢ finiteSet_7) (𝒰' := finiteSet_8) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c2])
  obtain ⟨Q₂, q₂⟩ := elimCardEqEval (.sectR c₀.1 _) (𝒰 := finiteSet_8 ×ˢ finiteSet_7) (𝒰' := finiteSet_7) (Finset.map_subset_iff_subset_preimage.2 fun k i => by simpa [c1])
  obtain ⟨L₁, L₂, R, s⟩ := split (r := r) C
  have e1 := fun v m => symIdentity_2 (X v m).1.1
  have e2 := fun v m => C.bij.2 _ (X v m).2
  have a1 : ∀ v ∈ G.X, AnalyticAt ℂ (fun v => isTranscendenceBasisEqTrdeg (Φ v).1) v ∧ AnalyticAt ℂ (fun v => C.cd (Φ v).2) v := fun v m =>
    ⟨((L₁.analyticAt _).comp (h.analyticAtGtPolynomial v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).1),
      ((L₂.analyticAt _).comp (h.analyticAtGtPolynomial v m).1).congr ((G.op.eventually_mem m).mono fun v m => (s _ (X v m)).2.1)⟩
  have analyticAtGtPolynomial : ∀ v ∈ G.X, (∀ k, AnalyticAt ℂ (fun v => co M (Φ v).1 k) v) ∧ ∀ i, AnalyticAt ℂ (fun v => θ (Φ v).2 i) v := fun v m => by
    obtain ⟨-, -, 𝓗, H, -, -, H', -⟩ := a.valuationBound g r
    obtain ⟨hHMod, -, -, -, H''⟩ := y.mod B.D C
    exact ⟨fun k => ((((H _).1 (H' M k)).1 _ ((e1 v m).symm.subst (motive := (· ∈ detEqUniv g r)) (X v m).1)).comp
      (f := fun v => isTranscendenceBasisEqTrdeg (Φ v).1) (a1 v m).1).congr ((G.op.eventually_mem m).mono fun v m => congrArg (co M · k) (e1 v m)), fun i =>
      (((H'' _).1 (b.differentiableAtGtTop i).1 _ (e2 v m).1).comp (f := fun v => C.cd (Φ v).2) (a1 v m).2).congr
        ((G.op.eventually_mem m).mono fun v m => congrArg (θ · i) (e2 v m).2.1)⟩
  have a2 : ∀ k, ∀ v ∈ G.X, AnalyticAt ℂ (fun v => intermediateFieldIdentity (co M) θ (Φ v) k) v := fun k v m => ((analyticAtGtPolynomial v m).1 k.1).mul ((analyticAtGtPolynomial v m).2 k.2)
  have a3 : AnalyticOnNhd ℂ (fun v => ∏ k ∈ finiteSet_8 ×ˢ finiteSet_7, intermediateFieldIdentity (co M) θ (Φ v) k) G.X := fun v m =>
    Finset.analyticAt_fun_prod _ fun k _ => a2 k v m
  generalize finiteSet_8 ×ˢ finiteSet_7 = 𝒰 at *
  set Ω := G.X ∩ Φ ⁻¹' elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰
  have o : IsOpen Ω := isOpen_iff_mem_nhds.2 fun v m => ((G.op.eventually_mem m.1).and
    ((a3 v m.1).continuousAt.eventually_ne m.2.2)).mono fun v m => ⟨m.1, X v m.1, m.2⟩
  have n := fun v (m : v ∈ Ω) => Finset.prod_ne_zero_iff.1 m.2.2 _ c0
  have a4Impl : AnalyticOnNhd ℂ (fun v => elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (Φ v)) Ω := fun v m => analyticAt_pi_iff.2 (Option.rec
    (((a2 _ v m.1).pow _).div (a3 v m.1) m.2.2) fun k => (a2 k v m.1).div (a2 _ v m.1) (n v m))
  have f1 : ∀ v ∈ Ω, isTranscendenceBasisEqTrdeg (Φ v).1 ∈ U₁.Ω ∧ U₁.x (isTranscendenceBasisEqTrdeg (Φ v).1) = fun o => MvPolynomial.eval (elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (Φ v)) (Q₁ o) :=
    fun v m => by
      simp only [i₁.2.1, i₁.2.2, Set.mem_preimage, e1 v m.1]
      exact ⟨((om _).1 m.2).1, q₁ _ _ _ _ _ _ _ (θ (Φ v).2 c₀.2) c1 (fun _ => rfl) m.2.2⟩
  have f2 : ∀ v ∈ Ω, C.cd (Φ v).2 ∈ U₂.Ω ∧ U₂.x (C.cd (Φ v).2) = fun o => MvPolynomial.eval (elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (Φ v)) (Q₂ o) :=
    fun v m => by
      simp only [j1Impl, j2Impl, Set.mem_inter_iff, Set.mem_preimage, (e2 v m.1).2.1]
      exact ⟨⟨(e2 v m.1).1, ((om _).1 m.2).2⟩, q₂ _ _ _ _ _ _ _ _ c2 (fun k => mul_comm (co M (Φ v).1 c₀.1) (θ (Φ v).2 k)) m.2.2⟩
  have pa := fun z m z' i => prodNeElimCard c₀ 𝒰 (memSep y submoduleInProof_8 b (z := z) (z' := z') m i).1
  refine ⟨⟨⊤, Ω, _, o, fun _ _ _ m => m.1, fun γ _ v m => ?g1, a4Impl, fun v m => ?g2, fun K k => ?continuousLinearMapInProof⟩,
    rfl, rfl, rfl, analyticAtGtPolynomial, fun ne => ?subgroupInProof_2, ?decayLog, fun v m v' m' e => ?liftExistsNatGe, fun β xl => ?impLieMem⟩
  case g1 =>
    have i := (((MonodromyFramework.exactsSubmoduleIdentity G v).2 γ m.1).2.2.2 1).1
    have j := ((h.mulMemLinearMap _).1 ⟨γ, rfl⟩).1
    have := pa _ m.2.1 _ ⟨_, j.1, _, j.2, _, rfl, (h.analyticAtGtPolynomial v m.1).2.2 γ⟩
    exact ⟨⟨i, X _ i, this.1 m.2.2⟩, this.2⟩
  case g2 =>
    have d := fun k => (analyticAt_pi_iff.1 (a4Impl v m) k).differentiableAt
    obtain ⟨f, hf⟩ := OptimalSubvarieties.UniformizingMaps.zEqZero (fun k => (fderiv ℂ (fun v => elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (Φ v) k) v).toLinearMap)
      fun z e => (h.analyticAtGtPolynomial v m.1).2.1 (by
        replace e : fderiv ℂ (fun v => elimCard_2 (intermediateFieldIdentity (co M) θ) c₀ 𝒰 (Φ v)) v z = 0 := by rw [fderiv_pi d]; exact funext e
        rw [((R.hasFDerivAt.comp v ((a1 v m.1).1.differentiableAt.hasFDerivAt.prodMk (a1 v m.1).2.differentiableAt.hasFDerivAt)
          ).congr_of_eventuallyEq ((G.op.eventually_mem m.1).mono fun v m => (s _ (X v m)).2.2.symm)).fderiv, map_zero]
        exact (congrArg R (Prod.ext (totalDegreeEqElim (a4Impl v m) (a1 v m.1).1 (U₁.analyticAtGtPolynomial _ (f1 v m).1) ((o.eventually_mem m).mono fun v m => (f1 v m).2)
          (U₁.imm _ (f1 v m).1) e) (totalDegreeEqElim (a4Impl v m) (a1 v m.1).2 (U₂.analyticAtGtPolynomial _ (f2 v m).1) ((o.eventually_mem m).mono fun v m => (f2 v m).2)
            (U₂.imm _ (f2 v m).1) e))).trans R.map_zero)
    refine ⟨f, ?_⟩
    rw [fderiv_pi fun p => d (f p)]
    exact (injective_iff_map_eq_zero _).2 fun z e => hf z (congrFun e)
  case continuousLinearMapInProof =>
    obtain ⟨K₁, k1Impl, k2Impl, k3⟩ := U₁.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₁ o)))
    obtain ⟨K₂, l1, l2Impl, expLeNorm⟩ := U₂.proper _ (k.image (continuous_pi fun o => MvPolynomial.continuous_eval (Q₂ o)))
    have i : (sym '' K₁) ×ˢ (C.pt '' K₂) ⊆ elimCard_4 (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 := fun z ⟨⟨_, i, e⟩, _, j, e'⟩ =>
      (om z).2 ⟨e ▸ i₁.2.1.le (k1Impl i), e' ▸ (j1Impl.le (l1 j)).2⟩
    obtain ⟨K', m1, prodEqMul, maxLeMaxRightMap⟩ := h.mvPolynomialIffAeval _ (fun z m => (i m).1) ((k2Impl.image submoduleInProof_100.continuous_of_finiteDimensional).prod
      (l2Impl.image_of_continuousOn (C.analyticAtGtPolynomial.1.continuousOn.mono fun v m => (j1Impl.le (l1 m)).1)))
    refine ⟨K', fun v m => ?_, prodEqMul, fun v m e => ?_⟩
    · obtain ⟨m, γ, u, δ, w, z, j, e⟩ := m1 m
      exact ⟨m, X v m, (pa z (i j).1 _ ⟨γ, u, δ, w, z, rfl, e⟩).1 (i j).2⟩
    · obtain ⟨γ, u, j⟩ := k3 _ (f1 v m).1 ⟨_, e, (f1 v m).2.symm⟩
      obtain ⟨δ, -, j'⟩ := expLeNorm _ (f2 v m).1 ⟨_, e, (f2 v m).2.symm⟩
      refine (maxLeMaxRightMap v m.1 γ (i₁.1.le u) δ.1 δ.2 ⟨⟨_, j, ?_⟩, _, j', ?_⟩).imp fun _ i => ⟨trivial, i⟩
      · exact ((subringInProof_19.j2Impl _ _).2 γ (U₁.arrGt_2 γ u _ (f1 v m).1)).2.1.trans (congrArg _ (e1 v m.1))
      · exact ((congrArg _ (MonodromyFramework.submoduleIdentity_12 δ (e2 v m.1).1)).trans (integrableGt.mvPolynomialEqAeval δ (e2 v m.1).1)).trans (congrArg _ (e2 v m.1).2.1)
  case subgroupInProof_2 =>
    obtain ⟨v₀, m₀⟩ := ne
    obtain ⟨T, t1, t2⟩ := finsuppAntidiagIffDegree.aevalIdentity_3 p pXImpl
    obtain ⟨P, p1, p2, p3Impl⟩ := (OptimalSubvarieties.UniformizingMaps.elimMvPolynomial_2 _ _ (B.X r) (intermediateFieldIdentity (co M) θ) 𝒰 c₀ c0).2 (fun x e => finsuppAntidiagIffDegree.image x
      (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 e _ c0⟩) ⟨T, t1, Finset.prod_ne_zero_iff.2 fun k i =>
        Finset.prod_ne_zero_iff.1 e _ ((u k).2 (Finset.prod_ne_zero_iff.1 t2 k i))⟩) _ mvPolynomialInProof_9
      ⟨_, xMembership (h.im.1.le ⟨v₀, m₀.1, rfl⟩), m₀.2⟩
    refine ⟨P, p1, Set.ext fun x => ⟨fun i => ?_, fun ⟨v, m, e⟩ => e ▸ (p3Impl _ m.2).2 (xMembership (h.im.1.le ⟨v, m.1, rfl⟩))⟩⟩
    obtain ⟨z, m, rfl⟩ := p2 i
    obtain ⟨γ, u, δ, w, z', j, e⟩ := (p3Impl z m).1 i
    obtain ⟨v, j', rfl⟩ := h.im.1.ge j
    have := prodNeElimCard c₀ 𝒰 (memSep y submoduleInProof_8 b (X v j') ⟨γ, u, δ, w, _, rfl, e⟩).2
    exact ⟨v, ⟨j', X v j', this.1 m.2⟩, this.2⟩
  case decayLog =>
    convert OptimalSubvarieties.UniformizingMaps.P.analyticAtAnalyticAtConst _ _ _ G.op h.convexOnIcc a3 using 1
    exact Set.ext fun v => and_congr_right fun m => and_iff_right (X v m)
  case liftExistsNatGe =>
    have i := fun k => (div_eq_div_iff (n v m) (n v' m')).1 (congrFun e (some k))
    obtain ⟨n1, n2Impl⟩ := mul_ne_zero_iff.1 (n v m)
    obtain ⟨toNNRealSubmodule, powBoundInProof_3⟩ := mul_ne_zero_iff.1 (n v' m')
    obtain ⟨γ, u, e⟩ := submoduleInProof_8.sep _ m.2.1.1 _ m'.2.1.1 ⟨_, div_ne_zero toNNRealSubmodule n1, funext fun k => by
      have := i (k, c₀.2); simp only [intermediateFieldIdentity, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    obtain ⟨δ, w, e'⟩ := (b.sep _ m.2.1.2 _ m'.2.1.2).1 ⟨_, div_ne_zero powBoundInProof_3 n2Impl, funext fun k => by
      have := i (c₀.1, k); simp only [intermediateFieldIdentity, Pi.smul_apply, smul_eq_mul] at this ⊢; field_simp at this ⊢; linear_combination -this⟩
    exact ⟨γ, u, δ, w, _, rfl, Prod.ext e e'⟩
  case impLieMem =>
    obtain ⟨b1Impl, b2Impl, t, b3Impl⟩ := xl
    have d1 : AnalyticOnNhd ℂ (fun u => isTranscendenceBasisEqTrdeg (Φ (β u)).1) HsInProof := fun u m => (a1 _ (b2Impl m).1).1.comp (b1Impl u m)
    obtain ⟨t', -, b4Impl⟩ := normIff_6.2 fun o => evalIffArithmeticAction (normIff_6.1 (algebraMapMembership_6 (A := HsInProof) fun u m _ =>
      ((norm_real _).trans (norm_norm _)).trans_le (b3Impl u m))) (Q₁ o)
    have xl : OptimalSubvarieties.UniformizingMaps.AnalyticOnNhdMapsToCondition_4 U₁ fun u => isTranscendenceBasisEqTrdeg (Φ (β u)).1 := ⟨d1, fun u m => (f1 _ (b2Impl m)).1, t', fun u m =>
      (f1 _ (b2Impl m)).2 ▸ ((norm_real _).trans (norm_norm _)).symm.trans_le (b4Impl u m m)⟩
    obtain ⟨t1, -, s1⟩ := subringInProof_19.canonicalHeights_11 g r _ U₁ mu _ xl
    obtain ⟨𝓜, -, s2, s3Impl, -⟩ := subringInProof_19.lieInProof_5 g r M c hMinpolyIdentityPar valuationLtOne _ factorialBound _ c1 U₁ i₁ mu
    have e3Impl := fun u (m : u ∈ HsInProof) => symIdentity_2 (A := rankLeMinpoly (Φ (β u)).1) (b2Impl m).2.1.1.2.1
    obtain ⟨t2, s4Impl⟩ := subringInProof_19.invMem g (fun u => isTranscendenceBasisEqTrdeg (rankLeMinpoly (Φ (β u)).1)) (fun u m => analyticAt_pi_iff.2 fun p => analyticAt_pi_iff.1
      ((h.analyticAtGtPolynomial _ (b2Impl m).1).1.comp (b1Impl u m)) (Sum.inl (_, _))) fun u m => (e3Impl u m).symm.subst (motive := (· ∈ SiegelModularVarieties.pNeEval g)) (b2Impl m).2.1.1.2
    obtain ⟨t3Impl, k, cardGt⟩ := y.subringInProof_42 B.D (fun u => (Φ (β u)).2) (fun u m => (b2Impl m).2.1.2) fun u m => analyticAt_pi_iff.2 fun i =>
      analyticAt_pi_iff.1 ((h.analyticAtGtPolynomial _ (b2Impl m).1).1.comp (b1Impl u m)) (Sum.inr i)
    have isNonarchimedeanFactorial : ∀ (t : ℝ) (k : ℕ), (fun u => ((t * zilberPinkHeightsIdentity u ^ k : ℝ) : ℂ)) ∈ ex mulEqDiagonal := fun t k => by
      simp only [ofReal_mul, ofReal_pow]; exact (ex mulEqDiagonal).smul_mem (pow_mem normRealNormOfNonnegMem k) (t : ℂ)
    obtain ⟨-, univPiFinset, k', synthInstanceCheckSynthOrder⟩ := b.differentiableAtGtTop c₀.2
    refine ⟨(((subgroupMemComapMem a (fun u m => (b2Impl m).2.1.1) (((ConstAlgebraMapMemCondition.productSubmodules fun p => .subringLinearMap (expConditionIff.2 ⟨t1, fun u i j => (s1 u i j).2.1 p⟩)).natDegreeNeEval submoduleInProof_100).evalInProof_2
      fun u m => (e1 _ (b2Impl m).1).symm) (.algebraMapLeMul fun i j => fMembership_9 (isNonarchimedeanFactorial t2 1) fun u _ m => (norm_real _).trans_le ?_)).natDegreeNeEval (.inl ℂ _ _)).add
        ((ConstAlgebraMapMemCondition.productSubmodules fun i => .subringLinearMap (fMembership_9 (isNonarchimedeanFactorial t3Impl k) fun u _ m => (norm_real _).trans_le ((norm_le_pi_norm _ i).trans (cardGt u m)))).natDegreeNeEval
          (.inr ℂ _ _))).evalInProof_2 fun u _ => Prod.ext (add_zero _).symm (zero_add _).symm, fun i j => algebraMapMembership_6 (C := t1) fun u m m' => ?_,
      sumLeCard (expConditionIff.2 ((s3Impl _ (s2 _ c1)).1 _ xl)) fun u _ m => by simp only [e1 _ (b2Impl m).1, le_refl], oneLePowNormMulMem subringInProof_19.k3 (C := |univPiFinset| * (1 + |t3Impl|) ^ k') (c := k * k')
        (fun u m => (((analyticAtGtPolynomial _ (b2Impl m).1).2 _).comp (b1Impl u m)).differentiableAt.differentiableWithinAt)
        (fun u m => right_ne_zero_of_mul (n _ (b2Impl m))) fun u m => (synthInstanceCheckSynthOrder _ (b2Impl m).2.1.2).trans ?_⟩
    · rw [pow_one, ← e3Impl u m]; exact (s4Impl u m).2 i j
    · rw [norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← e1 _ (b2Impl m').1]; exact (s1 u m.1 m.2).2.2 i j
    · have i : 1 ≤ zilberPinkHeightsIdentity u ^ k := one_le_pow₀ (by
        rw [zilberPinkHeightsIdentity, le_div_iff₀ m, Complex.sq_norm, normSq_apply]; simp; nlinarith [mul_self_nonneg u.re, show 0 < u.im from m])
      rw [pow_mul, mul_assoc, ← mul_pow, add_mul, one_mul]
      exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by positivity) (add_le_add i ((cardGt u m).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans i)))) _) (by positivity) (abs_nonneg _)
end MixedShimura.ModelSequenceOfBlowupsCondition
