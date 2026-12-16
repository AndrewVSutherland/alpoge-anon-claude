import P.SpecialClosureComplexity.AuxiliaryModularForms.SmulLeftAddLeft
import P.PureShimuraVarieties.HermitianSymmetricDomains.ScalarColumnImage
import P.PureShimuraVarieties.AdelicGaloisAction.TransposeMulEquivFun

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module Filter Topology PureShimura.AdelicGaloisAction MvPolynomial
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open E (snocLast DualCondition subringInProof_13 canonicalHeights_3 subfieldInProof_2)
open scoped IntermediateField
variable {l : ℕ} [Fact l.Prime] {D : Dt} {x y : MatrixMvPolynomialCondition D.n ℝ} {k : snocLast} {S : EvenAevalIdentityValuationData} {C : D.BaseBaseIsAlgebraicYData} {U 𝔱 : CoeffConstantZeroCondition D.n} {ε : FlipCondition D.n (intermediateFieldInProof_12 l)}
  {g : FlipCondition D.n ℚ_[l]}
omit [Fact l.Prime] in
theorem submoduleIffSubmoduleMembershipMem (c : D.cenImpl 𝔱 = 𝔱) {z} (u : z ∈ submoduleInProof_2 𝔱) : ∀ a ∈ 𝔱, HdImpl D z a := fun a v =>
  submoduleIff_4.1 (c.symm ▸ submoduleMembership v : isAdicCompleteIdeal a ∈ submoduleInProof_2 (D.cenImpl 𝔱)) z u
omit [Fact l.Prime] in
theorem aevalIffIff_3 (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) {δ : FlipCondition D.n ℚ} (h : D.IntegralIdentityLogCondition 𝔱 x) (c : D.cenImpl 𝔱 = 𝔱) (f : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) :
    ∀ z ∈ D.X, W.aevalIff_2 δ z = z ↔ z = x := by
  have a : ∀ z, W.aevalIff_2 δ z = z ↔ z ∈ submoduleInProof_2 𝔱 := fun z => ⟨fun e => toRMemSubmodule.2 fun φ => (f _).2 ((matrixIdentity_24 φ δ z).symm.trans
    (congrArg _ e)), fun u => (submoduleIff (W := LinearMap.eqLocus (matrixInProof_4 δ).mulVecLin LinearMap.id)).2 (fun b v =>
      (matrixIdentity_8 δ b).trans (congrArg isAdicCompleteIdeal ((f b).1 v))) u⟩
  have b : ∀ z ∈ submoduleInProof_2 𝔱, AdelicGaloisAction.IntermediateFieldMatrixSubmoduleData D 𝔱 0 z := fun z u => ⟨aevalIff_16 ▸ zero_mem _, fun c' v _ => submoduleIffSubmoduleMembershipMem c u c' v⟩
  exact fun z u => (a z).trans ⟨fun v => LeAddOneMapMonoTheory.xEqY_17 dimInProof_3 (submoduleSpanInduction h) ⟨u, sub_mem v h.2.2⟩ (b z v) (b x h.2.2), fun e => e ▸ h.2.2⟩
theorem ackBoundIdentity_3 (h : ProjectiveVarietiesCondition_3 D g) {X} (c : X ∈ prodGt D.L (intermediateFieldInProof_12 l)) : g.map (ackBound_6 l) * X = X * g.map (ackBound_6 l) := commuteInProof_22 (fun ω w => by
  rw [← mvPolynomialIdentity_44 (ackBound_6 l), ← Matrix.map_mul, ← Matrix.map_mul]
  exact congrArg (·.map (ackBound_6 l)) (h ω (mvPolynomialIff_2.1 w))) c
theorem ackBoundMembership_4 {V : Set (MatrixMvPolynomialCondition D.n ℚ_[l])} {a} (h : a ∈ Submodule.span ℚ_[l] V) : ε *ᵥ (ackBound_6 l ∘ a) ∈ algebraMapMemV ε V :=
  (Submodule.span_le (p := ((algebraMapMemV ε V).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (intermediateFieldInProof_12 l)).compLeft _))).2 (fun _ => ackBoundMembership) h
omit [Fact l.Prime] in
theorem vEqZero_3 (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (s : W.IsStarProjectionCondition D) {K : Type} [Field K] [CharZero K] {ε : FlipCondition D.n K} (c : ε ∈ prodGt D.L K) (z : ε ≠ 0)
    (σ₀ : ℂ ≃+* K) {v : MatrixMvPolynomialCondition D.n ℂ} (h : ∀ σ : ℂ ≃+* K, ε *ᵥ (σ ∘ v) = 0) : v = 0 := by
  have c' := coeffIdentity_19 σ₀.symm.toRingHom c
  let f := (ε.map σ₀.symm).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℂ).compLeft (Fin D.n)
  have q : ∀ x, f (zeroLocusGt x) = ε.map σ₀.symm *ᵥ LT.A.adjoinEqA x := fun x => congrArg _ (funext fun _ => Rat.cast_intCast _)
  refine LT.A.algebraMapIdentity_4 a2 (Θ := ε.map σ₀.symm) (fun a b e => injectiveMatrix (LinearMap.ker_eq_bot (f := f).1 ((s.2 _ fun a b (u : _ *ᵥ subIffIdeal ℂ b = 0) =>
    show _ *ᵥ subIffIdeal ℂ _ = 0 from ?_).resolve_right fun t => z (Matrix.map_injective σ₀.symm.injective ?_))
      ((q a).trans (e.trans (q b).symm)))) v fun σ => ?_
  · rw [← mvPolynomialIdentity_22, ← mvPolynomialIdentity_24]
    exact (polynomialIdentity_9 c' _ _).trans ((congrArg _ u).trans (mulVec_zero _))
  · refine (ext_iff_mulVec.2 fun w => ?_).trans (Matrix.map_zero _ (map_zero _)).symm
    exact (yMemV (V := LinearMap.ker (ε.map σ₀.symm).mulVecLin) (fun v => t.ge (Submodule.mem_top (x := v))) w).trans (zero_mulVec w).symm
  · have := (mapMatrixIdentity σ₀.symm.toRingHom _ _).symm.trans (congrArg _ (h (σ.trans σ₀)))
    exact (congrArg _ (funext fun i => (σ₀.symm_apply_apply _).symm)).trans (this.trans (funext fun _ => map_zero _))
variable (ε C k y) in
def subringMvPolynomial : Set (FlipCondition D.n (intermediateFieldInProof_12 l)) := {s | ∃ g ∈ subfieldOneMem l C k y, s = epImpl ε (g.map (ackBound_6 l))}
theorem isGaloisLeFinrank (evalIdentity_18 : MatrixIsPreconnectedCondition) (addBoundContinuous : NormedFieldCharZeroCondition) (normedFieldEqNorm : MvPolynomialCharZeroCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (ht : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S) (h : (S.C D).subalgebraInProof k y) (pr : SubgroupCondition D ε)
    (isHomogeneousIdentity : Top.SubfieldWittVectorCondition D (D.aevalEqPolynomial (D.subDep y))) {m : ℕ} (hm : ∀ s ∈ subringMvPolynomial y k (S.C D) ε, (spectrum (intermediateFieldInProof_12 l) s).ncard ≤ m) :
    ∃ minimalInProof_3, algebraMapMemV ε (lieSub l (S.C D) k y) ≤ minimalInProof_3 ∧ minimalInProof_3 ≤ LinearMap.range ε.mulVecLin ⊓ inlEqMvPolynomial D.L (algebraMapMemV ε (lieSub l (S.C D) k y)) ∧ Lie.Sub D.L minimalInProof_3 ∧
      (∀ σ : ℂ ≃+* intermediateFieldInProof_12 l, ∃ (s : ℕ) (Z : Fin s → MatrixMvPolynomialCondition D.n ℂ) (b : _), (∀ i, ad D.L ℂ (Z i) ^ 3 = 0) ∧
        b = ε *ᵥ (σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • comapIdentity y))) ∧ b ∈ minimalInProof_3 ∧ ad D.L _ b ^ 3 = ad D.L _ b) ∧
      ∀ b ∈ minimalInProof_3, (spectrum (intermediateFieldInProof_12 l) (ad D.L _ b)).ncard ≤ m := by
  have c := mvPolynomialIff_2.2 pr.2.1
  have i := pr.1
  have cm := fun g (u : g ∈ subfieldOneMem l (S.C D) k y) => ackBoundIdentity_3 (fderivExpCondition tendstoGtAtTop_2 u) c
  obtain ⟨𝒮, hMem_30⟩ := evalIdentity_18 (intermediateFieldInProof_12 l) D.n ⟨⟨subringMvPolynomial y k (S.C D) ε, by
    rintro _ _ ⟨g, u, rfl⟩ ⟨g', u', rfl⟩
    exact ⟨_, mulMembership_45 u u', by rw [Matrix.map_mul, mulIdentity_376 i (cm g u)]⟩⟩, 1, oneMembership_3 h.1, by
      rw [Matrix.map_one _ (map_zero _) (map_one _), oneIdentity_100]⟩
  replace hMem_30 : ∀ g, g ∈ 𝒮 ↔ ZcImpl (subringMvPolynomial y k (S.C D) ε) g := hMem_30
  let 𝒢 : Submonoid (FlipCondition D.n (intermediateFieldInProof_12 l)) := ⟨⟨{s | MvPolynomialIsHomogeneousCondition D.L s ∧ s * ε = ε * s ∧ s ∈ 𝒮 ∧ ∃ s' ∈ 𝒮, s * s' = 1},
    fun {a b} ⟨a1, a2, a3, a', a4Impl, ackBound_2⟩ ⟨b1Impl, b2Impl, b3Impl, b', b4Impl, pointSubmoduleLePow⟩ => ⟨a1.mul b1Impl, Commute.mul_left a2 b2Impl, mul_mem a3 b3Impl, _, mul_mem b4Impl a4Impl,
      by rw [mul_assoc, ← mul_assoc b, pointSubmoduleLePow, one_mul, ackBound_2]⟩⟩, (submonoidInProof_14 D.L).one_mem.2, Commute.one_left ε, one_mem _, 1, one_mem _, mul_one 1⟩
  let T : Set (MatrixMvPolynomialCondition D.n (intermediateFieldInProof_12 l)) := {b | ε *ᵥ b = b ∧ ∃ g : ℕ → _, (∀ j, g j ∈ 𝒢) ∧
    Tendsto (fun j => (ackBound_6 l (l ^ (j + 1)))⁻¹ • (g j - 1)) atTop (𝓝 (ad D.L _ b))}
  have mvPolynomialIff : ∀ V : adjoinFiniteDimensional D.n (intermediateFieldInProof_12 l), (∀ s ∈ 𝒢, ∀ v ∈ V, s *ᵥ v ∈ V) → Submodule.span _ T ≤ inlEqMvPolynomial D.L V := fun V e =>
    Submodule.span_le.2 fun b ⟨_, g, u, t⟩ => subDepIff.2 fun v w => vMembership_16 t fun j => sub_mem (e _ (u j) v w) w
  have g1 : ∀ g ∈ subfieldOneMem l (S.C D) k y, epImpl ε (g.map (ackBound_6 l)) ∈ 𝒢 := fun g u => by
    obtain ⟨g', u', e⟩ := mulEqOne_62 u
    exact ⟨mulAssocAddMulVec c i (mapMatrixInProof_3 (ackBound_6 l) (expConditionAdjugateMatrix u)), (mulIdentity_470 i (cm g u)).trans (mulIdentity_808 i).symm, (hMem_30 _).2 fun Q q => q _ ⟨g, u, rfl⟩, _,
      (hMem_30 _).2 fun Q q => q _ ⟨g', u', rfl⟩, by
        rw [← mulIdentity_376 i (cm g u), ← Matrix.map_mul, mul_eq_one_comm.1 e, Matrix.map_one _ (map_zero _) (map_one _), oneIdentity_100]⟩
  refine ⟨Submodule.span _ T, nBound_2 (lieSubLeV (V := ((Submodule.span _ T).restrictScalars ℚ_[l]).comap (ε.mulVecLin.restrictScalars ℚ_[l] ∘ₗ
    (Algebra.linearMap ℚ_[l] (intermediateFieldInProof_12 l)).compLeft _)) fun ω w g u a ⟨e, e0, t⟩ => show ε *ᵥ (ackBound_6 l ∘ _) ∈ Submodule.span _ T from ?_),
    le_inf (Submodule.span_le.2 fun b u => ⟨b, u.1⟩) (mvPolynomialIff _ fun s u => ?_), fun a u => subDepIff.1 (mvPolynomialIff _ (fun s u => ?_) u),
    fun σ => ?_, fun b u => ?_⟩
  · obtain ⟨z, q⟩ := mulIdentity_344 D.mem c i pr.2.2 (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w))
    rw [mapMatrixIdentity, mulVec_mulVec, show (canonicalHeights_3 ω).map _ = _ from mvPolynomialIdentity_44 _ ω, q, smul_mulVec]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨by rw [mulVec_mulVec, i], fun j => epImpl ε ((g ^ (e * l ^ (j + 1))).map (ackBound_6 l)),
      fun j => g1 _ (pow_mem (S := (⟨⟨subfieldOneMem l (S.C D) k y, mulMembership_45⟩, oneMembership_3 h.1⟩ : Submonoid _)) u _), ?_⟩)
    rw [polynomialEqCastHom c, ← algebraMapIdentity_2]
    refine (transcendentalAlgebraMap tendsto_const_nhds ((((continuous_id.matrix_map continuousAckBound).tendsto _).comp t).comp (tendsto_add_atTop_nat 1))).congr fun j => ?_
    beta_reduce
    rw [epImpl, add_sub_assoc, sub_sub_cancel_left, ← sub_eq_add_neg, ← mul_sub_one, ← mul_smul_comm]
    exact congrArg _ (Matrix.ext fun p q => by simp [one_apply, apply_ite (ackBound_6 l)])
  · refine show s ∈ E.ContinuousOnPiNormIntLeOneTheory.submoduleInProof_31 _ _ from ((hMem_30 s).1 u.2.2.1).natDegreeNeEval ?_
    rintro _ ⟨g, u, rfl⟩
    refine fun v m => Submodule.mem_comap.1 (nBound_2 (N := Submodule.comap (mulVecLin (epImpl ε (g.map (ackBound_6 l)))) _) (fun a w => ?_) m)
    rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, mulIdentity_470 i (cm g u), ← mulVec_mulVec, ← mapMatrixIdentity]
    exact ackBoundMembership (lieSubMembership tendstoGtAtTop_2 u a w)
  · obtain ⟨a1, a2, a3, s', a4Impl, ackBound_2⟩ := id u
    have ackBound_3 := mul_eq_one_comm.1 ackBound_2
    refine (Submodule.span_le (s := T) (p := Submodule.comap s.mulVecLin (Submodule.span _ T))).2 fun b ⟨e, g, v, t⟩ => Submodule.subset_span ⟨by
      rw [mulVecLin_apply, mulVec_mulVec, ← a2, ← mulVec_mulVec, e], fun j => s * g j * s', fun j => mul_mem (mul_mem u (v j))
        ⟨a1.fderivIdentity ackBound_2, by rw [← mul_one (s' * ε), ← ackBound_2, ← mul_assoc, mul_assoc s', ← a2, ← mul_assoc, ackBound_3, one_mul], a4Impl, s, a3, ackBound_3⟩, ?_⟩
    rw [mulVecLin_apply, a1.singleIdentity_3 ackBound_2]
    refine (transcendentalAlgebraMap (transcendentalAlgebraMap tendsto_const_nhds t) tendsto_const_nhds).congr fun j => ?_
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, ackBound_2]
  · obtain ⟨s, Z, b, hZImpl, e, b3Impl, H⟩ := mulIdentity_19 ht h σ
    obtain ⟨A, A1, A2⟩ := mulMemLinearMap (D.aevalEqPolynomial (D.subDep y))
    choose f hf using fun j => yMemV (V := fractionRingAlgebraMap D.L (mvPolynomialInProof_5 (intermediateFieldInProof_12 l) A)) (fun v => symplecticGroupMembership (by
      rintro _ ⟨ω, w, a, u, rfl⟩
      rw [← A2 a u, ← mvPolynomialIdentity_22, ← mvPolynomialIdentity_22]
      exact mulVecLinMulVecBilinMem (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)) _) v (isHomogeneousIdentity.2 trivial)) (Pi.single j 1)
    let F := LinearMap.mulLeft _ ε ∘ₗ (transposeLinearEquiv _ _ (intermediateFieldInProof_12 l) _).toLinearMap ∘ₗ (ofLinearEquiv (intermediateFieldInProof_12 l)).toLinearMap ∘ₗ LinearMap.pi f
    have hF : ∀ g, (∀ X ∈ prodGt D.L (intermediateFieldInProof_12 l), g * X = X * g) → F (g * mvPolynomialInProof_5 _ A) + (1 - ε) = epImpl ε g := fun g q =>
      congrArg (ε * · + (1 - ε)) (Matrix.ext fun p j => (congrFun (hf j g q) p).trans (by simp))
    have hInlIdentity_14 : ad D.L _ (ε *ᵥ b) ^ 3 = ad D.L _ (ε *ᵥ b) := by
      rw [polynomialEqCastHom c, Commute.mul_pow (mvPolynomialIff_2.1 c b), b3Impl, pow_three, i, i]
    have m : ∀ z ≠ 0, evalGtIdentity (ad D.L _ (ε *ᵥ b)) z ∈ 𝒮 := fun z z0 => (hMem_30 _).2 (by
      rw [polynomialEqCastHom c, ← mulIdentity_674 i (mvPolynomialIff_2.1 c b), ← hF _ fun X q => mulIdentity_469 (mvPolynomialIff_2.1 q b).symm]
      exact (H A A1 z z0).map F _ fun _ ⟨g, u, e⟩ => ⟨g, u, e ▸ hF _ fun X => ackBoundIdentity_3 (fderivExpCondition tendstoGtAtTop_2 u)⟩)
    exact ⟨s, Z, _, fun i => (hZImpl i).2, congrArg _ e, Submodule.subset_span ⟨by rw [mulVec_mulVec, i], _, fun j => ⟨powIdentityCharZero hInlIdentity_14 (tendstoGtCoeff j).2,
      mulIdentity_469 (mvPolynomialIff_2.1 c _).symm, m _ (tendstoGtCoeff j).2, _, m _ (inv_ne_zero (tendstoGtCoeff j).2), mulEqOne_46 hInlIdentity_14 (tendstoGtCoeff j).2⟩, tendstoGtAtTop_53 _ tendstoGtCoeff tendstoGtAckBound⟩, hInlIdentity_14⟩
  · obtain ⟨𝒬, q⟩ := normedFieldEqNorm D.n m
    refine addBoundContinuous _ _ m 𝒢 _ (fun j => (tendstoGtCoeff j).1) tendstoGtAckBound (fun s u => (q _ s).2 fun Q v => ?_) _
      (Submodule.span_mono (Set.image_subset_iff.2 fun _ u => u.2) (Submodule.apply_mem_span_image_of_mem_span (matrixInProof_14 D.L _) u))
    simp only [aeval_def, eval₂_eq_eval_map] at q ⊢
    exact (hMem_30 s).1 u.2.2.1 _ fun a w => (q _ a).1 (hm a w) Q v
theorem normLeSpectrum (normedFieldEqNorm : MvPolynomialCharZeroCondition) (g₀ : FlipCondition D.n ℚ_[l]) : ∃ J, ∀ g : FlipCondition D.n ℚ_[l], ‖g - g₀‖ ≤ ‖(l : ℚ_[l])‖ ^ J →
    (spectrum (intermediateFieldInProof_12 l) (epImpl ε (g₀.map (ackBound_6 l)))).ncard ≤ (spectrum (intermediateFieldInProof_12 l) (epImpl ε (g.map (ackBound_6 l)))).ncard := by
  rcases e : (spectrum (intermediateFieldInProof_12 l) (epImpl ε (g₀.map (ackBound_6 l)))).ncard with _ | m
  · exact ⟨0, fun _ _ => Nat.zero_le _⟩
  obtain ⟨𝒬, q⟩ := normedFieldEqNorm D.n m
  simp only [aeval_def, eval₂_eq_eval_map] at q
  obtain ⟨Q, u⟩ := not_forall.1 ((q _ _).not.1 (m.lt_succ_self.trans_eq e.symm).not_ge)
  obtain ⟨r, p, b⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun ((continuous_eval (map (algebraMap ℤ (intermediateFieldInProof_12 l)) Q)).comp (continuous_pi
    fun i : Fin D.n × Fin D.n => (((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map continuousAckBound)).add
      (continuous_const (y := 1 - ε))).matrix_elem i.1 i.2)) (continuous_const (y := 0))) g₀ (Classical.not_imp.1 u).2
  obtain ⟨J, j⟩ := (evalEqZero_8 (l := l) 1 p).exists
  exact ⟨J, fun g d => not_le.1 fun w => b (mem_ball_iff_norm.2 (d.trans_lt (mul_one (‖(l : ℚ_[l])‖ ^ J) ▸ j)))
    ((q _ _).1 w Q (Classical.not_imp.1 u).1)⟩
theorem spectrumBound (c : ε ∈ prodGt D.L (intermediateFieldInProof_12 l)) (i : ε * ε = ε) {a v} (m : g ∈ Algebra.adjoin ℚ_[l] {ad D.L ℚ_[l] a}) (z : v ≠ 0)
    (e : g *ᵥ v = v) (e' : ad D.L ℚ_[l] a *ᵥ v = 0) :
    (spectrum (intermediateFieldInProof_12 l) (epImpl ε (g.map (ackBound_6 l)))).ncard ≤ (spectrum (intermediateFieldInProof_12 l) (ad D.L _ (ε *ᵥ (ackBound_6 l ∘ a)))).ncard := by
  obtain ⟨P, t, e1, e2⟩ : ∃ (P : Polynomial (intermediateFieldInProof_12 l)) (t : ℚ_[l]), g *ᵥ v = t • v ∧
      ε * g.map (ackBound_6 l) + ackBound_6 l t • (1 - ε) = Polynomial.aeval (ε * ad D.L _ (ackBound_6 l ∘ a)) P ∧ g.map (ackBound_6 l) * ε = ε * g.map (ackBound_6 l) := by
    clear e
    induction m using Algebra.adjoin_induction with
    | mem g m => exact ⟨.X, 0, by rw [m, e', zero_smul], by rw [m, algebraMapIdentity_2, map_zero, zero_smul, add_zero, Polynomial.aeval_X],
        by rw [m, algebraMapIdentity_2, mvPolynomialIff_2.1 c]⟩
    | algebraMap t =>
      have : (algebraMap ℚ_[l] (FlipCondition D.n ℚ_[l]) t).map (ackBound_6 l) = ackBound_6 l t • 1 := Matrix.ext fun p q => by
        rw [map_apply, algebraMap_matrix_apply, Matrix.smul_apply, one_apply]
        split_ifs
        exacts [(mul_one _).symm, (map_zero _).trans (mul_zero _).symm]
      exact ⟨Polynomial.C (ackBound_6 l t), t, by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec], by
        rw [this, Polynomial.aeval_C, mul_smul_comm, ← smul_add, mul_one, add_sub_cancel, Algebra.algebraMap_eq_smul_one (ackBound_6 l t)],
        by rw [this, mul_smul_comm, smul_mul_assoc, mul_one, one_mul]⟩
    | add a b _ _ p q =>
      obtain ⟨P, t, p1, p2, p3Impl⟩ := p
      obtain ⟨Q, s, q1Impl, q2Impl, q3Impl⟩ := q
      rw [Matrix.map_add _ (map_add _)]
      exact ⟨P + Q, t + s, by rw [add_mulVec, p1, q1Impl, add_smul], by rw [map_add, map_add, ← p2, ← q2Impl, mul_add, add_smul]; abel,
        by rw [add_mul, mul_add, p3Impl, q3Impl]⟩
    | mul a b _ _ p q =>
      obtain ⟨P, t, p1, p2, p3Impl⟩ := p
      obtain ⟨Q, s, q1Impl, q2Impl, q3Impl⟩ := q
      have h : ε * a.map (ackBound_6 l) * ε = ε * a.map (ackBound_6 l) := by rw [mul_assoc, p3Impl, ← mul_assoc, i]
      rw [Matrix.map_mul]
      refine ⟨P * Q, t * s, by rw [← mulVec_mulVec, q1Impl, mulVec_smul, p1, smul_smul, mul_comm], ?_, Commute.mul_left p3Impl q3Impl⟩
      rw [map_mul, map_mul, ← p2, ← q2Impl]
      simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module
  obtain rfl : t = 1 := smul_left_injective _ z (e1.symm.trans (e.trans (one_smul _ v).symm))
  haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 z).choose⟩
  rw [map_one, one_smul] at e2
  rw [epImpl, e2.1, polynomialEqCastHom c, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ _)]
  exact Set.ncard_image_le (finite_spectrum _)

theorem existsInjective (a2 : SiegelModularVarieties.F.SubfieldCountableCondition_2) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (univPiFinset : ArithmeticActionSpanBoundCondition) (tendstoGtAtTop_2 : ExpSymSubgroupCondition) (evalIdentity_18 : MatrixIsPreconnectedCondition) (addBoundContinuous : NormedFieldCharZeroCondition) (normedFieldEqNorm : MvPolynomialCharZeroCondition) (logLeNatAbs : EncArrCondition)
    (subInProof_11 : SubalgebraExpSymCondition) (fr : PrimeLogCondition_2) (factorialBoundIdentity : MulFinTwoEtaFinTwoTheory.TopPrimeCondition) (prodEqZero : ToMonoidHomUnderTheory.PrimeTopCondition S) (ht : MulFinTwoEtaFinTwoTheory.SubalgebraSubmoduleCondition S) (valuationLtOne : E.SubMembershipValuationCondition S) (iso : ContainsSpecialLinearCardCondition_2 S) : ElimPushCondition S := by
  intro D U₀ y k l _ ε selImpl cr mt aevalEqZero ikImpl pr lieSub_15
  have c := mvPolynomialIff_2.2 pr.2.1
  have framePowBound : l.Prime := Fact.out
  obtain ⟨r₀, _, r2, smImpl⟩ := factorialBoundIdentity D U₀ selImpl
  obtain ⟨c₀, c', ζ, -, az, H⟩ := prodEqZero D (let ⟨_, E, p, a, _⟩ := selImpl; ⟨E, p, a⟩) r₀ r2
  have := ikImpl.2.1
  have := IntermediateField.adjoin.finiteDimensional az.isIntegral
  obtain ⟨k₁, k1Impl, i1Impl, n1⟩ := subInProof_11 D _ (k ⊔ ℚ⟮ζ⟯) y (r₀ * l ^ 2) (valuationLeOne_6 ikImpl le_sup_left inferInstance) (Nat.mul_pos (by omega) (mvPolynomialPolynomial 2))
  obtain ⟨g₀, ⟨u₀, ⟨σ₀, f₀, m₀⟩, t₀⟩, e₀⟩ := Nat.sSup_mem (s := (fun g => (spectrum (intermediateFieldInProof_12 l) (epImpl ε (g.map (ackBound_6 l)))).ncard) '' subfieldOneMem l (S.C D) k₁ y)
    ⟨_, 1, oneMembership_3 ikImpl.1, rfl⟩ ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ spectrumLeN _⟩
  obtain ⟨minimalInProof_3, h1, h2, h3, h4, h5⟩ := isGaloisLeFinrank evalIdentity_18 addBoundContinuous normedFieldEqNorm tendstoGtAtTop_2 ht i1Impl pr (by rw [mt, ((dimInProof_2 D U₀ y).2 aevalEqZero.1.1).2.1]; exact selImpl.1)
    fun _ ⟨g, u, e⟩ => e₀.ge.trans' (le_csSup ⟨D.n, fun _ ⟨_, _, e⟩ => e ▸ spectrumLeN _⟩ ⟨g, u, congrArg (fun s => (spectrum (intermediateFieldInProof_12 l) s).ncard) e.symm⟩)
  obtain ⟨J, hJImpl⟩ := normLeSpectrum (ε := ε) normedFieldEqNorm g₀
  obtain ⟨k₂, k2Impl, i2Impl, n2Impl⟩ := subInProof_11 D _ k₁ y (l ^ J) i1Impl (mvPolynomialPolynomial J)
  obtain ⟨η, hη⟩ := existsNeIffBase i1Impl
  obtain ⟨r, tendstoGtAtTop, -, hg⟩ := (valuationLtOne D).choose_spec y k₁ η i1Impl hη
  obtain ⟨p, v, cp, pd, stepSub⟩ := fr k₂ σ₀ (r * (c'.factorial * (15 * l))) i2Impl.2.1 (by have := framePowBound.pos; positivity)
  rw [v.hp.1.dvd_mul, v.hp.1.dvd_mul, not_or, not_or, v.hp.1.dvd_factorial, ← v.hp.1.coprime_iff_not_dvd (n := 15 * l)] at pd
  have fv1 : ∀ a ∈ k₁, v.σ a = a := fun a u => (stepSub a (k2Impl u)).trans (f₀ a u)
  obtain ⟨γ, mγ⟩ := (univPiFinset D _ k₁ y i1Impl).2.1 v.σ fv1
  obtain ⟨g, tg⟩ := existsSubfield (l := l) mγ
  have gg : g ∈ subfieldOneMem l (S.C D) k₁ y := ⟨γ, ⟨_, fv1, mγ⟩, tg⟩
  have submoduleExpSym := ((S.C D).wf _ _ _ _ mγ).2.2.2.1
  obtain ⟨E, e, x, w, 𝔱, δ₀, δ, L, -⟩ := H p v y γ cp (smImpl y ikImpl.1 (mt ▸ (subDep_2 ikImpl.1).2.2)) (expSym_2 (submoduleExpSym _ _ (Nat.mul_pos (by omega)
    (mvPolynomialPolynomial 2)) (dvd_mul_right _ _)) (expSym_4 (dvd_mul_right _ _) (n1 γ ⟨_, fv1, mγ⟩))) (not_le.1 pd.2.1)
    (fv1 ζ (k1Impl (le_sup_right (a := k) (IntermediateField.mem_adjoin_simple_self ℚ ζ)))) (hg p v pd.1 fv1) mγ
  have addBound_2 : D.cenImpl 𝔱 = 𝔱 := Submodule.ext fun b => cenIff.trans (L.tor.2.1 b).symm
  have lv : ∀ i, SubgroupZModCondition.subringInProof p (15 ^ 3 * l ^ i) := fun i => ⟨Nat.mul_pos (by norm_num) (mvPolynomialPolynomial i), Dvd.dvd.mul_right (by decide) _,
    Nat.Coprime.mul_left (pd.2.2.coprime_mul_right_right.symm.pow_left 3) (pd.2.2.coprime_mul_left_right.symm.pow_left i)⟩
  have padicIntDistinct : ∀ j, w (15 ^ 3 * l ^ j) ∈ D.subMembership 3 ∧ expSym (l ^ j) (w (15 ^ 3 * l ^ j)).1 (w (15 ^ 3 * l ^ (j + 1))).1 := fun j =>
    ⟨(L.zModIdentity _ (lv j)).1, expSym_4 (dvd_mul_left _ _) ((L.zModIdentity _ (lv j)).2 _ (lv _) (mul_dvd_mul_left _ (pow_dvd_pow l j.le_succ)))⟩
  obtain ⟨W, rangeIdentity_4⟩ := existsExpCondition (l := l) fun j => (padicIntDistinct j).2
  have valueEqZero_52 := (adjugateMatrix_6 padicIntDistinct rangeIdentity_4).1
  obtain ⟨subtypeRange, hZeroX, artinLSeriesCutOutInWeight_3⟩ := mulEqLie valueEqZero_52
  obtain ⟨N, -, sumSubDistribSubEqAddNegGt⟩ := L.reg.2
  obtain ⟨k₃, i3Impl, -⟩ := (iso D cr).choose_spec x δ₀ N L.reg.1 sumSubDistribSubEqAddNegGt L.tor.1.1 (aevalIffIff_3 dimInProof_3 L.tor.1 addBound_2 L.tor.2.2)
  have := i1Impl.2.1
  have := i3Impl.2.1
  have le : ∀ k' : snocLast, FiniteDimensional ℚ k' → lieSub l (S.C D) k' y = lieSub l (S.C D) k y := fun k' f =>
    (lieSubBound_2 logLeNatAbs ikImpl.2.1).antisymm (lieSubBound_2 logLeNatAbs f)
  rw [le k₁ i1Impl.2.1] at h1 h2
  obtain ⟨⟨a, la⟩, lq⟩ := logLeNatAbs _ D.L l g ⟨_, D.mem⟩ (adjugateMatrix_3 gg)
  have fx : ∀ t ∈ 𝔱, g *ᵥ W *ᵥ submoduleMatrixProjectiveVarieties t = W *ᵥ submoduleMatrixProjectiveVarieties t := fun t u => (mulVec_mulVec _ _ _).trans (ExpCondition_3.on (ExpCondition_3.mul tg rangeIdentity_4) rangeIdentity_4 (fun A q j i => by
    have := dvd_add (subDivisibility (submoduleExpSym _ _ (lv j).1 (dvd_mul_left _ _)) ((w (15 ^ 3 * l ^ j)).1 *ᵥ A) i)
      ((Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (L.fix _ (lv j) A q i))
    rwa [← Pi.add_apply, sub_add_sub_cancel, mulVec_mulVec] at this) u)
  obtain ⟨t, u, t0⟩ := (Submodule.ne_bot_iff 𝔱).1 fun z => aevalEqZero.1.2 (eq_bot_iff.2 fun b _ => z.le ((L.tor.2.1 b).2 fun a u => by
    rw [(Submodule.mem_bot ℚ).1 (z.le u), valueEqZero, zero_mulVec]))
  have valuationBound : ∀ b ∈ minimalInProof_3, (spectrum (intermediateFieldInProof_12 l) (ad D.L _ b)).ncard ≤ (spectrum (intermediateFieldInProof_12 l) (ad D.L _ (ε *ᵥ (ackBound_6 l ∘ a)))).ncard := fun b q => by
    obtain ⟨u', m', e'⟩ := (S.C D).inv _ _ _ _ m₀
    obtain ⟨g', t'⟩ := existsSubfield (l := l) m'
    have i' := mul_eq_one_comm.1 (((ExpCondition_3.mul t' t₀).eq (.const 1) fun j => e' _ (mvPolynomialPolynomial j)).trans oneIdentity_30)
    refine ((h5 b q).trans (hJImpl g ?_)).trans (spectrumBound c pr.1 ((lq a la).2.2 (unitMapOne (j := 0) (normBoundInProof_37 (fun u q =>
      ⟨_, Nat.mul_pos (by omega) (mvPolynomialPolynomial 2), dvd_mul_left _ _, n1 u q⟩) gg))) (fun z => t0 (funext fun i => Rat.cast_eq_zero.1
        (congrFun (show submoduleMatrixProjectiveVarieties (l := l) t = 0 by rw [← one_mulVec (submoduleMatrixProjectiveVarieties t), ← hZeroX, ← mulVec_mulVec, z, mulVec_zero]) i))) (fx t u)
          (valueEqZero_136 la (fx t u)))
    rw [show g - g₀ = g₀ * (g' * g - 1) by rw [mul_sub, ← mul_assoc, i', one_mul, mul_one]]
    exact (nlImpl ((normLeHouse zero_le_one).2 (ExpCondition_3.valuationLePow t₀)) _).trans ((normLeHouse (by positivity)).2 (normBoundInProof_37 (fun u q => ⟨_, mvPolynomialPolynomial J, dvd_rfl, n2Impl u q⟩)
      ⟨_, ⟨v.σ.trans σ₀.symm, fun z q => σ₀.symm_apply_eq.2 (stepSub z q), (S.C D).mul _ _ _ _ _ _ _ mγ m'⟩, ExpCondition_3.mul t' tg⟩))
  have a0 : ε *ᵥ (ackBound_6 l ∘ a) ∈ lieSub_15 := ackBoundMembership (le k₁ i1Impl.2.1 ▸ lie_mem' gg la)
  refine ⟨k₁ ⊔ k₃, p, v, E, x, fun j => w (15 ^ 3 * l ^ j), 𝔱, W, minimalInProof_3, _, ⟨a0, ?_⟩, ⟨⟨selImpl, cr, mt, aevalEqZero, pd.2.2⟩,
    ⟨valuationLeOne_6 i1Impl le_sup_left inferInstance, valuationLeOne_6 i3Impl le_sup_right inferInstance, L.tor.1, addBound_2⟩, fun j => ⟨(padicIntDistinct j).1, (padicIntDistinct j).2, by
      rw [mul_pow, ← pow_mul, mul_comm j]; exact (L.step _ (lv _)).2⟩, rangeIdentity_4.congr fun _ => (mvPolynomialCast _).symm⟩, le _ inferInstance,
    fun z => ?_, h1, h2, h3, fun σ => let ⟨s, Z, _, a, b, c, _⟩ := h4 σ; ⟨s, Z, a, b ▸ c⟩, valuationBound⟩
  · have := yMemSubmodule_4 (U := 𝔱) (y := W⁻¹ *ᵥ a) fun t u => by
      rw [← one_mulVec (subIffIdeal _ t), ← hZeroX, ← mulVec_mulVec, ← MvPolynomialIsHomogeneousCondition.colIdentity artinLSeriesCutOutInWeight_3.2, mulVecDotProductEq, show _ *ᵥ W *ᵥ subIffIdeal _ t = 0 from valueEqZero_136 la (fx t u),
        neg_zero, mulVec_zero]
    rw [← one_mulVec a, ← subtypeRange, ← mulVec_mulVec]
    rw [addBound_2] at this
    generalize W⁻¹ *ᵥ a = b at this
    exact ackBoundMembership_4 (Submodule.apply_mem_span_image_of_mem_span W.mulVecLin this)
  · rw [(Submodule.mem_bot _).1 (z.le a0), valueEqZero] at valuationBound
    haveI : Nonempty (Fin D.n) := ⟨(Function.ne_iff.1 t0).choose⟩
    rw [spectrum.zero_eq, Set.ncard_singleton] at valuationBound
    have y0Impl := vEqZero_3 a2 (cutNBound cr) c (fun z => pr.2.2.1.1 (by simp [z])) (PureShimura.E.ContinuousMapMemZmultiplesOfPrimeTheory.exists_iso l).some (v := -I • comapIdentity y) fun σ => by
      obtain ⟨s, Z, b, hZImpl, e, m, b3Impl⟩ := h4 σ
      have b0Impl : b = 0 := by_contra fun z => by
        have u : ∀ t : intermediateFieldInProof_12 l, t ≠ 0 → IsUnit (algebraMap _ _ t - ad D.L _ b) := fun t t0 => by_contra fun q => t0
          ((Set.ncard_le_one (finite_spectrum _)).1 (valuationBound b m) t q 0 (spectrum.zero_mem _ fun q => z
            ((mulVec_injective_iff_isUnit.2 q) ((valueEqZero_5 b).trans (mulVec_zero _).symm))))
        refine z (xEqZero_2 D.mem (((u 1 one_ne_zero).mul (u (-1) (by simp))).mul_right_eq_zero.1 ?_))
        rw [map_neg, map_one, ← sub_eq_zero.2 b3Impl]
        noncomm_ring
      have q := ofFnMemP hZImpl (P := submonoidInProof_14 D.L ⊓ Submonoid.centralizer (prodGt D.L ℂ)) fun i a => ⟨a, fun X q => ((Commute.one_right X).add_right
        (mvPolynomialIff_2.1 q (Z i))).add_right ((Commute.pow_right (mvPolynomialIff_2.1 q (Z i)) 2).smul_right _)⟩
      have q2Impl := congrArg (·.map σ.toRingHom) (q.2 _ (coeffIdentity_19 σ.symm.toRingHom c))
      simp only [Matrix.map_mul] at q2Impl
      rw [show (ε.map σ.symm.toRingHom).map σ.toRingHom = ε from Matrix.ext fun _ _ => σ.apply_symm_apply _] at q2Impl
      refine mulVec_injective_iff_isUnit.2 (lieInProof_21 σ.toRingHom q.1).1 ?_
      rw [mulVec_zero, mulVec_mulVec, ← q2Impl, ← mulVec_mulVec, ← b0Impl, e]
      exact congrArg _ (mapMatrixIdentity σ.toRingHom _ _).symm
    refine aevalEqZero.1.2 (mt ▸ le_bot_iff.1 (sInf_le ⟨(TorCondition.submoduleMemBot ikImpl.1).2.1, ?_⟩))
    rw [show y = 0 from funext fun i => by simpa [comapIdentity] using congrFun y0Impl i]
    exact zero_mem _
end PureShimura.E7
