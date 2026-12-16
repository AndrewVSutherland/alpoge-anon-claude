import P.EffectiveAbelianVarieties.EtaleCoordinates.FoundationsLemmas
import P.EffectiveAbelianVarieties.EtaleCoordinates.AlgSmulPointsData
import P.EffectiveAbelianVarieties.EtaleCoordinates.ProductMapOfId
import P.EffectiveAbelianVarieties.EtaleCoordinates.RangeIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.MvPolynomialEqAeval
import P.EffectiveAbelianVarieties.EtaleCoordinates.OpensDimCondition
import P.EffectiveAbelianVarieties.EtaleCoordinates.AllData
import P.EffectiveAbelianVarieties.EtaleCoordinates.PullbackAssoc
import P.EffectiveAbelianVarieties.EtaleCoordinates.LEqZero
import P.EffectiveAbelianVarieties.EtaleCoordinates.MulVecIdentity
import P.EffectiveAbelianVarieties.EtaleCoordinates.FinSuccEquivGtScalarColumnImage

namespace TotalDegreeMatrixCondition.B.G

open Filter Topology Matrix MvPolynomial TotalDegreeMatrixCondition.DiffNegOneZsmulTheory
variable {I ν ι A : Type} [Fintype I] [Fintype ν] [Fintype ι] [AddCommGroup A] {π : (ν → ℂ) →+ A}
  {f : (ν → ℂ) → ι → ℂ}

omit [Fintype ι] in
theorem countableInProof_32 (d : MatrixFrameCondition π) {T : Set A} (t : T.Finite) : (π ⁻¹' T).Countable := by
  rw [← Set.biUnion_preimage_singleton]
  refine t.countable.biUnion fun y _ => ?_
  have : DiscreteTopology (π ⁻¹' {y}) := discreteTopology_subtype_iff.2 fun x m => by
    rw [inf_principal_eq_bot]
    have k : Tendsto (fun z => z - x) (𝓝[≠] x) (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2
      ⟨by simpa using ((continuous_sub_right x).tendsto x).mono_left nhdsWithin_le_nhds,
        eventually_mem_nhdsWithin.mono fun z a => sub_ne_zero.2 a⟩
    filter_upwards [k.eventually d] with z a b
    exact a (by rw [map_sub, show π z = y from b, show π x = y from m, sub_self])
  exact Set.countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)

theorem submodulePiMem (e : DiffNegOneZsmulTheory.RankMatrixCondition π f) {R : Set ℂ} (r : R.Finite) (j : ι) :
    (π '' {w | f w j ≠ 0 ∧ ∀ i, f w i / f w j ∈ R}).Finite := by
  choose! g hg using fun y (h : ∃ w, submoduleInProof_12.SubmoduleCondition_40 y (f w)) => h
  refine ((Set.Finite.pi' fun _ : ι => r).image fun y => π (g y)).subset ?_
  rintro _ ⟨w, ⟨a, b⟩, rfl⟩
  have p : submoduleInProof_12.SubmoduleCondition_40 (fun i => f w i / f w j) (f w) :=
    ⟨(f w j)⁻¹, inv_ne_zero a, funext fun i => div_eq_inv_mul ..⟩
  exact ⟨_, b, (e.inj _ _).1 (mulNeZeroSmulSmul_3 (invNeZeroSmulSmul_2 (hg _ ⟨w, p⟩)) p)⟩

omit [Fintype I] in
theorem evalIdentity_328 {P : MvPolynomial (Option I) ℂ} {t : I → ℂ} {z : ℂ} (h : eval (fun o => o.elim z t) P ≠ 0) :
    {z | eval (fun o => o.elim z t) P = 0}.Finite := by
  have k : ∀ z, (aeval (fun o : Option I => o.elim Polynomial.X fun i => Polynomial.C (t i)) P).eval z =
      eval (fun o => o.elim z t) P := fun z => by
    rw [← Polynomial.coe_aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    congr 2
    funext o
    cases o <;> simp
  simp only [← k] at h ⊢
  exact Polynomial.finite_setOf_isRoot fun o => h (by rw [o, Polynomial.eval_zero])

theorem valueEqZero_997 (δ : (I → ℂ) →+ A) (h : (Set.range δ).Finite) (x : I → ℂ) : δ x = 0 := by
  have : Finite δ.range := h
  have n : (Nat.card δ.range : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  have := congrArg Subtype.val (card_nsmul_eq_zero' (x := δ.rangeRestrict ((Nat.card δ.range : ℂ)⁻¹ • x)))
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ n] at this
  exact this

theorem existsMatrix_20 (e : DiffNegOneZsmulTheory.RankMatrixCondition π f) (μ : (I → ℂ) →+ A) {τ : (I → ℂ) → I → ℂ} (a : AnalyticAt ℂ τ 0)
    (d : HasFDerivAt τ (ContinuousLinearMap.id ℂ _) 0) {P : MvPolynomial (Option I) ℂ} (n : P ≠ 0)
    (h : ∀ᶠ x in 𝓝 0, ∀ w i j, π w = μ x → f w j ≠ 0 →
      eval (fun o => o.elim (f w i / f w j) (τ x)) P = 0) :
    ∃ M : Matrix ν I ℂ, ∀ x, μ x = π (M *ᵥ x) := by
  obtain ⟨O, hO, isOpenInProof_34, MatrixDecData⟩ := eventually_nhds_iff.1 (h.and a.eventually_analyticAt)
  have st : HasStrictFDerivAt τ (ContinuousLinearEquiv.refl ℂ (I → ℂ) : (I → ℂ) →L[ℂ] I → ℂ) 0 := by
    have := a.hasStrictFDerivAt
    rwa [d.fderiv] at this
  obtain ⟨r, tendstoGtAtTop, hr⟩ := Metric.mem_nhds_iff.1 (st.map_nhds_eq_of_equiv ▸ image_mem_map (isOpenInProof_34.mem_nhds MatrixDecData))
  obtain ⟨x₀, m₀, z, hz⟩ : ∃ x ∈ O, ∃ z, eval (fun o => o.elim z (τ x)) P ≠ 0 := by
    by_contra! k
    refine n (funext_set (fun o => o.elim Set.univ fun i => Metric.ball (τ 0 i) r) (fun o => ?_) fun y m => ?_)
    · cases o
      exacts [Set.infinite_univ, infinite_of_mem_nhds _ (Metric.ball_mem_nhds _ tendstoGtAtTop)]
    obtain ⟨x, p, q⟩ := hr ((dist_pi_lt_iff tendstoGtAtTop).2 fun i => m (some i) trivial : y ∘ some ∈ Metric.ball _ _)
    have := k x p (y none)
    rw [q, show (fun o : Option I => o.elim (y none) (y ∘ some)) = y from funext fun o => by cases o <;> rfl]
      at this
    rw [this, map_zero]
  have submoduleZMod_10 := evalIdentity_328 hz
  have analyticAtGtPolynomial : ∀ i j, ∀ x ∈ O, ∀ w, f w j ≠ 0 → AnalyticAt ℂ (fun p : (I → ℂ) × (ν → ℂ) =>
      eval (fun o => o.elim (f p.2 i / f p.2 j) (τ p.1)) P) (x, w) := fun i j x m w k => by
    have afImpl := (ThetaCharacteristics.K.analyticOnNhdInProof isOpen_univ e.diff.differentiableOn w trivial).comp
      (x := (x, w)) analyticAt_snd
    refine AnalyticAt.aeval_mvPolynomial (fun o => ?_) P
    cases o
    · exact (analyticAt_pi_iff.1 afImpl i).div (analyticAt_pi_iff.1 afImpl j) k
    · exact analyticAt_pi_iff.1 ((hO x m).2.comp (x := (x, w)) analyticAt_fst) _
  let S₀ := (π.comp (AddMonoidHom.snd (I → ℂ) _)).eqLocus (μ.comp (AddMonoidHom.fst _ (ν → ℂ)))
  obtain ⟨w₀, hw⟩ := e.gEqInl (μ x₀)
  obtain ⟨T, submoduleInProof_51, hT⟩ : ∃ T : Set A, T.Finite ∧ ∀ b, (0, b) ∈ S₀.topologicalClosure → π b ∈ T := by
    refine ⟨_, (Set.finite_iUnion (submodulePiMem e submoduleZMod_10)).image (· - π w₀), fun b m => ⟨π (b + w₀), ?_, by simp⟩⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (e.ne (b + w₀))
    refine Set.mem_iUnion.2 ⟨j, _, ⟨hj, fun i => ?_⟩, rfl⟩
    have m' := add_mem m (S₀.le_topologicalClosure (show (x₀, w₀) ∈ S₀ from hw))
    rw [Prod.mk_add_mk, zero_add] at m'
    have ev : ∀ᶠ p : (I → ℂ) × (ν → ℂ) in 𝓝 (x₀, b + w₀), p.1 ∈ O ∧ f p.2 j ≠ 0 :=
      (continuous_fst.continuousAt.eventually (isOpenInProof_34.mem_nhds m₀)).and
        ((((continuous_apply j).comp e.diff.continuous).comp continuous_snd).continuousAt.eventually_ne hj)
    exact tendsto_nhds_unique_of_frequently_eq (analyticAtGtPolynomial i j x₀ m₀ _ hj).continuousAt tendsto_const_nhds
      (((mem_closure_iff_frequently.1 m').and_eventually ev).mono fun p k =>
        (hO _ k.2.1).1 _ i j k.1 k.2.2)
  obtain ⟨K, toXInProof, hK⟩ := e.existsValuationSubringAlgebraMap
  obtain ⟨L, hL⟩ := sMembership_26 S₀.isClosed_topologicalClosure toXInProof (fun x => by
    obtain ⟨w, p⟩ := e.gEqInl (μ x)
    obtain ⟨b, m, q⟩ := hK w
    exact ⟨b, m, S₀.le_topologicalClosure (q.symm.trans p)⟩) ((countableInProof_32 e.finSuccEquivGtScalarColumnImage submoduleInProof_51).mono hT)
  have eq : ∀ x, π (L x) = μ x := fun x => sub_eq_zero.1 (valueEqZero_997 (π.comp L.toAddMonoidHom - μ)
    (submoduleInProof_51.subset (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨w, p⟩ := e.gEqInl (μ x)
      have := sub_mem (hL x) (S₀.le_topologicalClosure (show (x, w) ∈ S₀ from p))
      rw [Prod.mk_sub_mk, sub_self] at this
      have := hT _ this
      rwa [map_sub, p] at this)) x)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (e.ne (L x₀))
  have cjImpl := (continuous_apply j).comp e.diff.continuous
  obtain ⟨M, hM⟩ := mulVecIdentity L (fun i => analyticAtGtPolynomial i j x₀ m₀ _ hj) (U := {w | f w j ≠ 0}) (by
    filter_upwards [isOpenInProof_34.mem_nhds m₀,
      (cjImpl.comp L.continuous_of_finiteDimensional).continuousAt.eventually_ne hj] with x p q i
    exact (hO x p).1 _ i j (eq x) q) (cjImpl.continuousAt.eventually_ne hj)
    ((countableInProof_32 e.finSuccEquivGtScalarColumnImage (submodulePiMem e submoduleZMod_10 j)).mono fun w m => Set.mem_image_of_mem π m)
  exact ⟨M, fun x => by rw [← eq, hM]⟩

end TotalDegreeMatrixCondition.B.G
