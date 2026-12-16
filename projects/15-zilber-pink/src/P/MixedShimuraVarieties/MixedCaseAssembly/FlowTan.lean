import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.SiegelModularVarieties.TangentSpaceHeights.TanFlow2
import P.SiegelModularVarieties.TangentSpaceHeights.EvalIffAeval

set_option autoImplicit false
noncomputable section
namespace MixedShimura.NumberFieldFinrankCondition_4
open Matrix Complex SiegelModularVarieties Filter Topology OptimalSubvarieties OptimalSubvarieties.ThetaGaloisOrbits OptimalSubvarieties.ThetaGaloisOrbits.AffineHeightSubfieldCondition
open MvPolynomial (aeval eval X C rename bind₁ aeval_X aeval_rename aeval_bind₁)
variable {g r M : ℕ} {𝔲 : OptimalSubvarieties.Sub r} {ι κ : Type}

theorem ht0Impl [Fintype κ] {k : snocLast} [NumberField k] (y : κ → k) : 0 ≤ ht y :=
  (Finset.sum_nonneg fun i _ => decreasingByNonneg (y i)).trans (AffineHeightSubfieldCondition.logIdentity_2 y).ge
theorem spec {F : MvPolynomial (ι ⊕ κ) ℤ} {k : ℕ} (h : F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ) :
    ∃ P : MvPolynomial κ ℂ, P.IsHomogeneous k ∧ ∀ x, eval x P = aeval (Sum.elim a x) F := by
  refine ⟨aeval (Sum.elim (fun i => C (a i)) X) F, ?_, fun x => ?_⟩
  · rw [F.as_sum, map_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
    rw [MvPolynomial.aeval_monomial, ← h (MvPolynomial.mem_support_iff.1 hd), Finsupp.weight_apply, eq_intCast, ← map_intCast (C : ℂ →+* MvPolynomial κ ℂ)]
    refine (MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ => ?_).C_mul _
    beta_reduce
    rw [smul_eq_mul, mul_comm]
    cases i
    exacts [(MvPolynomial.isHomogeneous_C _ _).pow _, (MvPolynomial.isHomogeneous_X _ _).pow _]
  · refine (MvPolynomial.comp_aeval_apply _ (eval x).toIntAlgHom F).trans (congrArg (aeval · F) (funext ?_))
    exact Sum.rec (fun _ => MvPolynomial.eval_C _) fun _ => MvPolynomial.eval_X _
theorem aevalIff_7 {F : MvPolynomial (ι ⊕ κ) ℤ} (h : ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) (a : ι → ℂ)
    {x y : κ → ℂ} (e : IdealIndRenameBindData x y) : aeval (Sum.elim a x) F = 0 ↔ aeval (Sum.elim a y) F = 0 := by
  obtain ⟨s, s0, rfl⟩ := e
  obtain ⟨P, p1, p2⟩ := spec h.choose_spec a
  rw [← p2, ← p2, mvPolynomialIdentity_2 p1, mul_eq_zero, or_iff_right (pow_ne_zero _ s0)]

def idealMvPolynomial_9 (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)) (a : ι → ℂ) : Set (Pt (g + r)) :=
  {p ∈ detEqUniv g r | ∀ F ∈ 𝒢, aeval (Sum.elim a (D.θ p)) F = 0}
theorem mvPolynomialNeAeval_15 (D : OptimalSubvarieties.distLeAdd g r M 𝔲) (c₀ : Ox r → SiegelModularVarieties.toLexInProof g M) {T₀ : Pt (g + r)} (h : T₀ ∈ detEqUniv g r) : ∃ (e : Fin D.n → Ox r → ℤ)
    (φ : Fin D.n → MvPolynomial (elimAddCases g r M ⊕ Fin D.n) ℤ), (∀ i, PpImpl 𝔲 (e i)) ∧ ∀ T, (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) →
      IdealIndRenameBindData (fun i => aeval (genIdentity c₀ e T) (φ i)) (D.θ T) := by
  classical
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (D.model.ne _ h)
  let b : Fin D.n → Ox r → ℕ := fun i o => ∑ c, D.α i (o, c)
  refine ⟨fun i o => (b i o : ℤ) - b i₀ o, fun i => (∏ k, X (.inl k) ^ D.α i k) * X (.inr i), fun i => ?_, fun T hNeInProof => ?_⟩
  · obtain ⟨a1, a2⟩ := D.hom i i₀
    refine ⟨?_, fun S hS => ?_⟩
    · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type] at a1
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast a1
    · have := a2 S hS
      rw [Finsupp.sum_fintype _ _ (by simp), Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
        Fintype.sum_prod_type] at this
      simp only [inlIdentityEqElim, ← Finset.sum_mul] at this
      push_cast [b]
      simp only [sub_mul, Finset.sum_sub_distrib]
      exact sub_eq_zero.2 this
  have n1 : ∀ i, ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i o ≠ 0 := fun i => Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (hNeInProof o)
  refine ⟨_, n1 i₀, funext fun i => ?_⟩
  have hFactorialIdentity_3 : D.θ T i = ∏ k, OptimalSubvarieties.co M T k ^ D.α i k := Finsupp.prod_fintype _ _ fun _ => pow_zero _
  have n2Impl : ∏ k : elimAddCases g r M, OptimalSubvarieties.co M T (k.1, c₀ k.1) ^ D.α i k = ∏ o, OptimalSubvarieties.co M T (o, c₀ o) ^ b i o := by
    rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun o _ => Finset.prod_pow_eq_pow_sum _ (fun c => D.α i (o, c)) (OptimalSubvarieties.co M T (o, c₀ o))
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, map_prod, map_pow, aeval_X, genIdentity, Sum.elim_inl,
    Sum.elim_inr, div_pow, zpow_sub₀ (hNeInProof _), zpow_natCast, Finset.prod_div_distrib, hFactorialIdentity_3, n2Impl]
  rw [div_mul_div_cancel₀ (n1 i), mul_div_cancel₀ _ (n1 i₀)]
theorem neIffZeroApplyEq (sizeInProof : LieIntegralBoundCondition) {D : OptimalSubvarieties.distLeAdd g r M 𝔲} {𝒢 : Finset (MvPolynomial (ι ⊕ Fin D.n) ℤ)}
    (h : ∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) {c₀ : Ox r → SiegelModularVarieties.toLexInProof g M}
    {ψ : Pt (g + r) → Fin D.n → ℂ} (hψ : ∀ T, (∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) → IdealIndRenameBindData (ψ T) (D.θ T)) {a : ι → ℂ} {T Δ : Pt (g + r)}
    (hT : T ∈ idealMvPolynomial_9 D 𝒢 a) (ne : ∀ o, OptimalSubvarieties.co M T (o, c₀ o) ≠ 0) {S : Pt r} (h1 : Δ.IsSymm) (h2 : rankLeMinpoly Δ = 0) (h3 : S.IsSymm)
    (sumLeMul : MetricBallCondition_4 𝔲 (idealMvPolynomial_9 D 𝒢 a) T) (h4 : ∀ F ∈ 𝒢, ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim a (ψ (constantCoeffEqAlgebraMap T Δ S s))) F = 0) {Y : Type}
    {e : Y → Ox r → ℤ} (he : ∀ χ, PpImpl 𝔲 (e χ)) (j) : ∀ᶠ s in 𝓝 (0 : ℂ), genIdentity c₀ e (constantCoeffEqAlgebraMap T Δ S s) j = genIdentity c₀ e T j := by
  obtain ⟨_, 𝒢', -, k⟩ := evalIffAeval sizeInProof g r M 𝔲 D ⊤ (idealMvPolynomial_9 D 𝒢 a) c₀ ⟨(fun F p => aeval (Sum.elim a (D.θ p)) F) '' 𝒢,
    Set.forall_mem_image.2 fun F m => (spec (h F m).choose_spec a).elim fun P u => ⟨_, P, u.1, fun _ => trivial,
      funext fun p => (u.2 _).symm⟩, Set.ext fun p => and_congr_right fun _ => ⟨fun u _ ⟨F, m, e⟩ => e ▸ u F m, fun u F m => u _ ⟨F, m, rfl⟩⟩⟩
  have ac := differentiableOnGtBall (M := M) hT.1 h1 h2 h3
  have differentiableOnGtEval : ∀ o c, Differentiable ℂ fun s => OptimalSubvarieties.co M (constantCoeffEqAlgebraMap T Δ S s) (o, c) := fun o c => by
    simp only [fun s => (ac s).2 o c]
    exact (differentiableGtAdd hT.1.2 c _ _).mul (by unfold ex; fun_prop)
  refine (k T hT ne).2 Δ S h1 h2 h3 sumLeMul (fun f m => ?_) Y e he j
  filter_upwards [(eventually_all_finset 𝒢).2 h4, eventually_all.2 fun o =>
    (differentiableOnGtEval o (c₀ o)).continuous.continuousAt.eventually_ne (by rw [tIdentity]; exact ne o)] with s s1 s2
  exact (k _ ⟨(ac s).1, fun F u => (aevalIff_7 (h F u) a (hψ _ s2)).1 (s1 F u)⟩ s2).1 f m

theorem mvPolynomialEqZero_113 (flow : UltrafilterSubfieldCondition) [Fintype ι] [Fintype κ] {𝒰 : Ultrafilter ℕ} {F : Subfield (Germ (𝒰 : Filter ℕ) ℂ)}
    (δ : Derivation F (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) (hK : ∀ a ∈ (⊥ : Subfield ℂ), δ (germFilter 𝒰 fun _ => a) = 0)
    {a : ℕ → ι → ℂ} (ha : ∀ i, δ (germFilter 𝒰 (a · i)) = 0) {x : ℕ → ℂ → κ → ℂ} (tr : ∀ j, (fun s m => x m s j) ∈ subringInProof_7 δ)
    {𝒟 : κ → MvPolynomial κ ℚ} (primrecSucc : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), ∀ j, HasDerivAt (x m · j) (aeval (x m s) (𝒟 j)) s) :
    ∀ᶠ m in (𝒰 : Filter ℕ), ∀ f : MvPolynomial (ι ⊕ κ) ℤ, (∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0) →
      ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (x m s)) f = 0 := by
  replace primrecSucc : ∀ m, ∀ᶠ s in 𝓝 (0 : ℂ), HasDerivAt (fun s => Sum.elim (a m) (x m s)) (fun j => aeval (Sum.elim (a m) (x m s))
      (Sum.elim (fun _ => 0) (fun j => rename .inr (MvPolynomial.map (algebraMap ℚ (⊥ : Subfield ℂ)) (𝒟 j))) j)) s := fun m =>
    (primrecSucc m).mono fun s hs => hasDerivAt_pi.2 (Sum.rec (fun i => (hasDerivAt_const s (a m i)).congr_deriv (map_zero _).symm) fun j =>
      (hs j).congr_deriv (by simp only [Sum.elim_inr, aeval_rename, Sum.elim_comp_inr, MvPolynomial.aeval_map_algebraMap]))
  replace tr : ∀ j, (fun s m => Sum.elim (a m) (x m s) j) ∈ subringInProof_7 δ := Sum.rec (fun i => inrEqZero (ha i)) tr
  refine (flow 𝒰 ⊥ _ (fun m => Sum.elim (a m) (x m 0)) _ (δ.restrictScalars ℤ) {f | ∀ m, aeval (Sum.elim (a m) (x m 0)) f = 0} hK
    (fun j => germFilterIdentity (tr j) (.of_forall fun m => hasDerivAt_pi.1 (primrecSucc m).self_of_nhds j)) fun _ h => h).mono fun m hm f hf => ?_
  simpa only [MvPolynomial.aeval_map_algebraMap] using hm _ (analyticAt_iff_eventually_differentiableAt.2 ((primrecSucc m).mono
    fun s h => h.differentiableAt)) rfl (primrecSucc m) (MvPolynomial.map (algebraMap ℤ _) f) fun m =>
      (MvPolynomial.aeval_map_algebraMap _ _ _).trans (hf m)
theorem powLeAck {Y : Type} [Fintype Y] [Fintype ι] {S : UltrafilterNumberFieldPosGermData} {D : CardSubMembershipCondition S (Ox r) (SiegelModularVarieties.toLexInProof g M) Y} {T : ℕ → Pt (g + r)} {𝒟} (L : SubmoduleParSubalgebraMatrixBindData D T 𝒟)
    (hD : D.SubringLamCondition) [Nonempty (SiegelModularVarieties.toLexInProof g M)] (h0 : submoduleField) (tanInProof : SubfieldDerivationCondition) (algebraicIndependentIdentity : SubfieldMatrixCondition_2) (flow : UltrafilterSubfieldCondition) (tan : UltrafilterDerivationCondition_3 g M)
    (hK : ∀ a ∈ (⊥ : Subfield ℂ), germFilter S.𝒰 (fun _ => a) ∈ D.k₀) (a : ℕ → ι → ℂ) (ha : ∀ i, germFilter S.𝒰 (a · i) ∈ D.k₀)
    (h : ∀ m (Δ : Pt (g + r)) (Z : Pt r), Δ.IsSymm → rankLeMinpoly Δ = 0 → Z.IsSymm → (∀ f : MvPolynomial (ι ⊕ (elimAddCases g r M ⊕ Y)) ℤ,
      (∀ m, aeval (Sum.elim (a m) (genIdentity D.c₀ D.e (T m))) f = 0) →
        ∀ᶠ s in 𝓝 (0 : ℂ), aeval (Sum.elim (a m) (genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) Δ Z s))) f = 0) →
      ∀ j, ∀ᶠ s in 𝓝 (0 : ℂ), genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) Δ Z s) j = genIdentity D.c₀ D.e (T m) j) : False := by
  obtain ⟨δ, ⟨j, hj⟩, h1, h2⟩ := hD.sMemEval h0 tanInProof algebraicIndependentIdentity
  obtain ⟨Δ, G⟩ := L.degreeEqValuation tan δ
  obtain ⟨Z, hZImpl, tr⟩ := L.totalDegreeEqTrace G h1 h2
  have ci := fun m => genIdentityIdentity D.c₀ D.e (L.mem m) (G.1 m) (hZImpl m)
  have ev := mvPolynomialEqZero_113 flow δ (fun a ha => CardSubMembershipCondition.toSubringInProof δ (hK a ha)) (fun i => CardSubMembershipCondition.toSubringInProof δ (ha i)) (x := fun m => comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m)) tr
    (𝒟 := filterInProof_4 D.c₀ D.e 𝒟 D.W) fun m => (eventually_all.2 fun o => valueNeZero_13 (L.mem m).2 _ (valueNonpos (Δ m) o) (L.valueNonposIff.2 (L.ne m o))).mono
      fun s hs => expIdentity_11 _ _ (L.mem m) (G.1 m) (hZImpl m) (L.jt m) hs
  have e : ∀ m s (f : MvPolynomial (ι ⊕ (elimAddCases g r M ⊕ Y)) ℤ), aeval (Sum.elim (a m) (comapIffValuation D.c₀ D.e (T m) (Δ m) (Z m) s))
      (rename (Sum.map id lieLeNorm) f) = aeval (Sum.elim (a m) (genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) (Δ m) (Z m) s))) f := fun m s f => by
    rw [aeval_rename, Sum.elim_comp_map, ci, Function.comp_id]
  have lamGt_3 : (fun s m => genIdentity D.c₀ D.e (constantCoeffEqAlgebraMap (T m) (Δ m) (Z m) s) j) ∈ subringInProof_7 δ := by
    simp only [← ci]
    exact tr (lieLeNorm j)
  have := germFilterIdentity (d := 0) lamGt_3 (ev.mono fun m hm => (hasDerivAt_const _ _).congr_of_eventuallyEq (h m _ _ (G.1 m).1 (G.1 m).2 (hZImpl m)
    (fun f hf => (hm _ fun m => (e m 0 f).trans (by rw [tIdentity, hf])).mono fun s u => (e m s f).symm.trans u) j))
  simp only [tIdentity, map_zero] at this
  rcases j with p | χ
  · exact hj ((congrArg δ (aevalIdentityIdentity_6 (L.x p.1 p.2))).trans this)
  · exact hj ((congrArg δ (aevalIdentityIdentity_6 (L.l χ))).trans this)

theorem hbpImpl (𝔞 : SubmoduleFrameSubalgebraEmbGraphData) (sz : NumberFieldMvPolynomialCondition_51) (u1 : U1Impl) (tanInProof : SubfieldDerivationCondition) (flow : UltrafilterSubfieldCondition) (supportMemIdeal : ThetaGaloisOrbits.MvPolynomialSpanBoundCondition) (expEqSum : AbsoluteValueMvPolynomialCondition_2) (tan : UltrafilterDerivationCondition) (redInProof_8 : SubringMvPolynomialCondition_7)
    (algebraicIndependentIdentity : SubfieldMatrixCondition_2) : InfinitePlaceMvPolynomialCondition := by
  classical
  intro g
  have h0 := 𝔞.h0
  have good := 𝔞.b.extInProof_13
  have submoduleInProof_8 := 𝔞.b.extInProof_2
  refine OptimalSubvarieties.PrimesPminLogPminData.mono (OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (sz g) (tan g)) (OptimalSubvarieties.PrimesPminLogPminData.depGt (OptimalSubvarieties.PrimesPminLogPminData.depGt (redInProof_8 g) (good g))
    (show PrimesPminLogPminData fun M => 4 ∣ M from ⟨4, by norm_num, fun _ _ h => h⟩))) ?_
  rintro M hM ⟨⟨⟨CsImpl, sz⟩, tan⟩, ⟨redInProof_8, c, 𝒯, hg⟩, h4⟩ r 𝔲 D ι _ 𝒢 h𝒢
  suffices H : ∀ θ, ∃ C : ℝ, ∀ a (p : RangeIsAlgClosedCondition D ⊥ (idealMvPolynomial_9 D 𝒢 a) θ) (α : ι → p.k), (∀ i, (α i : ℂ) = a i) →
      ht p.y ≤ C * (logDiscr_2 p.k + p.t + Module.finrank ℚ p.k + ht α) by
    choose C hC using H
    refine ⟨∑ θ, |C θ|, fun k k₁ _ _ α V hV T hT y t a2 a3 a4Impl ⟨s, c, b1Impl, b2Impl, b3Impl⟩ ackBound_2 ackBound_3 => ?_⟩
    subst hV
    have primrecGtPair := ht0Impl α
    choose c' hc' using ((submoduleInProof_8 g r M _ 𝒯 hg).off T a4Impl.1).2
    obtain ⟨p1, p2, p3Impl⟩ := logDiscrNonneg k ackBound_3
    refine (hC (s, fun o => if OptimalSubvarieties.co M T (o, c o) = 0 then c' o else c o, {j | OptimalSubvarieties.co M T j = 0}) _
      ⟨T, k, k₁, inferInstance, inferInstance, y, t, hT, bot_le, a2, a3, a4Impl, ackBound_2, ackBound_3, b1Impl, fun o => ?_, fun μ hμ => ?_,
        fun _ => Iff.rfl⟩ α fun _ => rfl).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (Finset.single_le_sum (fun θ _ => abs_nonneg (C θ)) (Finset.mem_univ _))) (by positivity))
    · dsimp only
      split_ifs with h
      exacts [hc' o, h]
    · dsimp only
      rw [if_neg b2Impl, if_neg ((b3Impl μ hμ).trans_ne b2Impl), b3Impl μ hμ]
  clear hg
  rintro ⟨s, c₀, Z⟩
  by_contra hn
  simp only [not_exists, not_forall] at hn
  choose a p α hα hp using fun m : ℕ => hn ((m : ℝ) + 1)
  clear hn
  have q4Impl := fun m => ht0Impl (α m)
  have q3Impl := fun m => logDiscrNonneg _ (p m).wt
  have q0 : ∀ m, 0 < logDiscr_2 (p m).k + (p m).t + Module.finrank ℚ (p m).k + ht (α m) := fun m => by
    linarith [(q3Impl m).1, (q3Impl m).2.1, (q3Impl m).2.2, q4Impl m]
  have aevalLeMul := fun a C a0 ha => tendstoGtHyperfilter (a := a) (C := C) a0 ha q0 fun m => not_le.1 (hp m)
  let S : UltrafilterNumberFieldPosGermData := ⟨hyperfilter ℕ, fun m => (p m).k, fun m => (p m).existsNumberFieldFinrank, fun m => ht (p m).y,
    fun m => (mul_pos (by positivity) (q0 m)).trans (not_le.1 (hp m)),
    aevalLeMul _ 1 (fun m => add_nonneg (q3Impl m).1 (q3Impl m).2.2.le) fun m => by linarith [(q3Impl m).2.1, q4Impl m]⟩
  obtain ⟨k₀, k₁, u1, primrecGtUnpair, wittVector, u4⟩ := u1 S
  obtain ⟨e₁, he₁⟩ := aevalIdentity_3 r 𝔲 s (p 0).bij
  obtain ⟨e₂, φ, he₂, hφ⟩ := mvPolynomialNeAeval_15 D c₀ (p 0).pts.1
  have pp : ∀ χ, PpImpl 𝔲 (Sum.elim e₁ e₂ χ) := Sum.forall.2 ⟨fun μ => (he₁ μ).1, he₂⟩
  have hT : ∀ m, (p m).T ∈ detEqUniv g r := fun m => (p m).pts.1
  have ikImpl := fun m c => genIdentityMemK (fun e => (redInProof_8 r 𝔲 D).1 _ (hT m) _ e (p m).ζ (p m).rat) c pp
  have cn := fun m => spanBoundIdentity (M := M) (hT m).1
  obtain ⟨z, hz⟩ : ∃ z : elimAddCases g r M ⊕ (PrimrecConstCondition r ⊕ Fin D.n) → ∀ m, (p m).k,
      ∀ j m, (z j m : ℂ) = genIdentity c₀ (Sum.elim e₁ e₂) (p m).T j := ⟨fun j m => ⟨_, ikImpl m c₀ j⟩, fun _ _ => rfl⟩
  have inlEqPow : ∀ o c m, (z (.inl (o, c)) m : ℂ) = OptimalSubvarieties.co M (p m).T (o, c) / OptimalSubvarieties.co M (p m).T (o, c₀ o) := fun o c m => by
    rw [hz, genIdentity, Sum.elim_inl]
  have elimMvPolynomial : ∀ c m, (z (.inl (none, c)) m : ℂ) = matrixIdentity_3 M (c₀ none) (rankLeMinpoly (p m).T) c := fun c m => by
    rw [inlEqPow, cn, cn, matrixIdentity_3]
  have injectiveIdentity : ∀ c, toFunInvFun_3 S (z (.inl (none, c))) ∈ k₀ := fun c => by
    refine u1.ge (tendstoIff_6.2 (aevalLeMul (fun m => decreasingByInProof (z (.inl (none, c)) m)) |CsImpl| (fun m => decreasingByNonneg _) fun m => ?_))
    obtain ⟨y, hy⟩ : ∃ y : SiegelModularVarieties.toLexInProof g M × SiegelModularVarieties.toLexInProof g M → (p m).k,
        ∀ c, (y c : ℂ) = spanBound M (rankLeMinpoly (p m).T) c.1 / spanBound M (rankLeMinpoly (p m).T) c.2 :=
      ⟨fun c => ⟨spanBound M (rankLeMinpoly (p m).T) c.1 / spanBound M (rankLeMinpoly (p m).T) c.2, by
        have := ikImpl m (fun _ => c.2) (.inl (none, c.1))
        rwa [genIdentity, Sum.elim_inl, cn, cn] at this⟩, fun _ => rfl⟩
    rw [show z (.inl (none, c)) m = y (c, c₀ none) from Subtype.ext (by rw [elimMvPolynomial, hy, matrixIdentity_3])]
    exact (decreasingByBound y _).trans ((sz _ (hT m).2 _ y (p m).ζ hy).trans (mul_le_mul (le_abs_self _)
      (by linarith [(q3Impl m).2.1, q4Impl m]) (add_nonneg (q3Impl m).1 (q3Impl m).2.2.le) (abs_nonneg _)))
  have coeffEqSupport : ∀ a (h : ∀ m, a ∈ (p m).k), toFunInvFun_3 S (fun m => ⟨a, h m⟩) ∈ k₀ := fun a h => u4 _
    (isAlgebraicInProof_51 k₀ (((germFilter S.𝒰).comp (Pi.constRingHom ℕ ℂ)).comp (algebraMap (p 0).k ℂ)) ⟨a, h 0⟩)
  have matrixInProof_26 : ∀ m o, tendstoGtAtTop_2 M (rankLeMinpoly (p m).T) (c₀ o) (valueNonpos (p m).T o) ≠ 0 := fun m o =>
    left_ne_zero_of_mul (addIdentity_11 (M := M) (hT m).1 o _ ▸ (p m).ne o)
  obtain ⟨n, hn⟩ := expEqSum g M h4 hM
  choose v v1 v2 using fun m => triv (p m).k
  choose A _ hA using fun m o => hn (rankLeMinpoly (p m).T) (hT m).2 (p m).k (c₀ none) (c₀ o) (valueNonpos (p m).T o)
    (fun c => z (.inl (none, c)) m) (fun c => z (.inl (o, c)) m) (v m) 0 (p m).ζ (cn m _ ▸ (p m).ne none) (matrixInProof_26 m o)
    (fun c => ⟨elimMvPolynomial c m, by rw [inlEqPow, addIdentity_11 (hT m).1, addIdentity_11 (hT m).1, mul_div_mul_right _ _ (ThetaGaloisAction.valueNeZero _)], v1 m _⟩)
    le_rfl (v2 m)
  choose 𝒟 W hJImpl using supportMemIdeal g M h4 hM {c | (none, c) ∈ Z} (c₀ none)
  let Dt : CardSubMembershipCondition S (Ox r) (SiegelModularVarieties.toLexInProof g M) (PrimrecConstCondition r ⊕ Fin D.n) := ⟨k₀, fun o c => z (.inl (o, c)), fun χ => z (.inr χ), Sum.elim e₁ e₂,
    c₀, fun m => ⟨_, (p m).ζ⟩, fun c => z (.inl (none, c)), fun o b c m => A m o b c, W, fun m => DimFinrankCondition M 𝔲 (p m).T,
    fun m => (p m).t, fun m => ValueNonposPosLogCondition (c₀ none) (p m).T (p m).k⟩
  have L : SubmoduleParSubalgebraMatrixBindData Dt (fun m => (p m).T) 𝒟 := ⟨hT, fun m => (p m).ne, fun o c => hz (.inl (o, c)), fun χ => hz (.inr χ),
    fun χ => (pp χ).1,
    fun _ => rfl, elimMvPolynomial, hA, fun m c₁ => hJImpl c₁ _ (hT m).2 (Set.ext fun c => (cn m c ▸ (p m).evalGt (none, c) :))
      fun h => (p m).ne none (((p m).evalGt _).2 h), coeffEqSupport _ fun m => (p m).ζ, injectiveIdentity⟩
  have hg := fun m => decreasingByLeNatAbs (c₀ := c₀) h0 (p m).pts.2.2 (p m).ne (fun χ => (pp χ).1) (z · m) (hz · m)
  have ge : ∀ j, Dt.gen j = toFunInvFun_3 S (z j) := Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩
  haveI : Nonempty (SiegelModularVarieties.toLexInProof g M) := ⟨c₀ none⟩
  refine powLeAck L (L.subalgebraSubring tan expEqSum h4 hM u1 u4 (fun a ha => primrecGtUnpair.le ((IntermediateField.adjoin_le_iff
    (T := k₁.toIntermediateField fun x => wittVector x.2)).2 ?_ ha)) ?_
    ⟨fun m => (p m).wt, aevalLeMul _ 1 (fun m => (q3Impl m).2.1) fun m => by linarith [(q3Impl m).1, (q3Impl m).2.2, q4Impl m]⟩
    (fun j m m' h h' => h (((p m).evalGt j).2 (((p m').evalGt j).1 h'))) (fun _ => rfl) (fun _ => rfl) pp) h0 tanInProof algebraicIndependentIdentity flow tan
    (fun a ha => coeffEqSupport a fun m => bot_le (a := (p m).k.toSubfield) ha) a (fun i => aevalIdentityIdentity_6 (S := S) (hα · i) ▸ u1.ge (tendstoIff_6.2
      (aevalLeMul (fun m => decreasingByInProof (α m i)) 1 (fun m => decreasingByNonneg _) fun m => by linarith [(q3Impl m).1, (q3Impl m).2.1, (q3Impl m).2.2, decreasingByBound (α m) i])))
    fun m Δ Y a1 a2 a3 a4Impl => neIffZeroApplyEq 𝔞.l.extInProof_3 h𝒢 hφ (p m).mem (p m).ne a1 a2 a3 (p m).constantCoeffEqAlgebraMap (fun f hf => ?_) pp
  · rintro _ ⟨j, rfl⟩
    rw [ge]
    exact primrecGtUnpair.ge (ofForallDivLeIffMem fun m => (hg m).1 j)
  · by_contra hc
    have t1 : ∀ j, Tendsto (fun m => decreasingByInProof (z j m) / ht (p m).y) (hyperfilter ℕ) (𝓝 0) := fun j => by
      have a1 : Dt.gen j ∈ k₀ := not_not.1 (not_exists.1 hc j)
      rw [ge] at a1
      have a2 := (tendstoIff_6 (S := S) (z := z j)).1 (u1.le a1)
      exact a2
    have t0 := ((tendsto_finset_sum Finset.univ fun j _ => t1 j).const_mul 4).const_mul
      (Fintype.card (elimAddCases g r M × elimAddCases g r M) : ℝ)
    rw [Finset.sum_const_zero, mul_zero, mul_zero] at t0
    refine absurd (ge_of_tendsto' t0 fun m => ?_) (not_le.2 zero_lt_one)
    refine ((one_le_div (show 0 < ht (p m).y from S.pos m)).2 ((hg m).2 ?_)).trans (le_of_eq ?_)
    · rintro (_ | μ)
      · exact .inl rfl
      by_cases hμ : μ ∈ s
      · exact .inl ((p m).nm μ hμ)
      refine .inr ⟨.inl μ, (he₁ μ).2.1 hμ, ?_⟩
      rintro (_ | μ') h
      · exact .inr rfl
      by_cases hμ' : μ' ∈ s
      · exact .inr ((p m).nm μ' hμ')
      · exact .inl ((he₁ μ).2.2 μ' hμ' fun e => h (congrArg some e))
    · rw [mul_div_assoc, mul_div_assoc, AffineHeightSubfieldCondition.logIdentity_2 (z · m), Finset.sum_div]
  · have e : ∀ a (T : Pt (g + r)), aeval (Sum.elim a (genIdentity c₀ (Sum.elim e₁ e₂) T)) (bind₁ (Sum.elim (fun i => X (.inl i))
        fun i => rename (.inr ∘ Sum.map id .inr) (φ i)) f) = aeval (Sum.elim a fun i => aeval (genIdentity c₀ e₂ T) (φ i)) f := fun a T => by
      rw [aeval_bind₁]
      refine congrArg (aeval · f) (funext (Sum.rec (fun i => aeval_X _ _) fun i => (aeval_rename _ _ _).trans ?_))
      exact congrArg (aeval · _) (funext (Sum.rec (fun _ => rfl) fun _ => rfl))
    exact (a4Impl _ fun m => (e _ _).trans ((aevalIff_7 (h𝒢 f hf) _ (hφ _ (p m).ne)).2 ((p m).mem.2 f hf))).mono
      fun s u => (e _ _).symm.trans u

end MixedShimura.NumberFieldFinrankCondition_4
