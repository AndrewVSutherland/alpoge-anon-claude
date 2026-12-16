import P.ShafarevichVarieties.CompactComplexManifolds.EtaleCoordinates

noncomputable section
open Filter Topology Complex
open scoped ContDiff
open SmoothHypersurfaces SmoothHypersurfaces.Hodge

namespace ProjectiveVarieties.Hodge.repCondition
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : NormedAddCommGroupNormedSpaceCond n V} {Z : submonoidInProof_2 n} {K : ModelInProof G Z}
  {X Y : K.S →L[ℂ] K.S} {a b : Z.M → V →L[ℂ] V}

theorem modelDifPos (h : ∃ X, K.SubmoduleCondition_5 X a) : K.SubmoduleCondition_5 (K.optionEquivLeftEqAeval_3 a) a := by
  rw [ModelInProof.optionEquivLeftEqAeval_3, dif_pos h]
  exact h.choose_spec
theorem toPIdentity (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y a) : X = Y :=
  ContinuousLinearMap.ext fun s => K.inj (funext fun x => (h s x).trans (h' s x).symm)
theorem add (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y b) : K.SubmoduleCondition_5 (X + Y) (a + b) := fun s x => by simp [h s x, h' s x]
theorem intermediateFieldGt (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y b) : K.SubmoduleCondition_5 (X - Y) (a - b) := fun s x => by simp [h s x, h' s x]
theorem smul (c : ℂ) (h : K.SubmoduleCondition_5 X a) : K.SubmoduleCondition_5 (c • X) (c • a) := fun s x => by simp [h s x]
theorem mul (h : K.SubmoduleCondition_5 X a) (h' : K.SubmoduleCondition_5 Y b) : K.SubmoduleCondition_5 (X * Y) (a * b) := fun s x =>
  (h (Y s) x).trans (congrArg (a x) (h' s x))
theorem coeffEqSupport (c : ℂ) : K.SubmoduleCondition_5 (algebraMap ℂ _ c) (c • 1) := fun s x => by simp [Algebra.algebraMap_eq_smul_one]
theorem polynomialIdentity_3 (f : Polynomial ℂ) (h : K.SubmoduleCondition_5 X a) : K.SubmoduleCondition_5 (Polynomial.aeval X f) fun x => Polynomial.aeval (a x) f := by
  induction f using Polynomial.induction_on with
  | C c => exact fun s x => by simp [Algebra.algebraMap_eq_smul_one]
  | add p q u v => simp only [map_add]; exact add u v
  | monomial k c u => simp only [pow_succ, ← mul_assoc, map_mul _ _ Polynomial.X, Polynomial.aeval_X]; exact mul u h
theorem argInl (h : K.SubmoduleCondition_5 X a) : K.SubmoduleCondition_5 (mvPolynomialPolynomial_3 n X) fun x => mvPolynomialPolynomial_3 n (a x) := by
  simpa only [map_sum, map_smul, mvPolynomialPolynomial_3, degreeOfEqMinpoly] using polynomialIdentity_3 (∑ k ∈ Finset.range (n + 1), (-1 : ℂ) ^ k • Lagrange.basis (Finset.range (n + 1)) (existsIdealMvPolynomial n) k) h

theorem mk (h : ∀ s, SourceContDiffAtCondition_2 (G.rep fun x => a x (K.ι s x))) {ε : ℝ} (k : ∀ s s', (K.ι s' = fun x => a x (K.ι s x)) → ‖s'‖ ≤ ε * ‖s‖) : ∃ X, K.SubmoduleCondition_5 X a := by
  choose f e using fun s => (K.range _).2 (h s)
  exact ⟨LinearMap.mkContinuous ⟨⟨f, fun s t => K.inj (funext fun x => by simp [e])⟩, fun c s => K.inj (funext fun x => by simp [e])⟩ ε fun s => k s _ (e s),
    fun s => congrFun (e s)⟩

theorem existsValuationSubringAlgebraMap {M ι : Type} [TopologicalSpace M] [CompactSpace M] {f g : ι → M → ℝ} (g0Impl : ∀ u x, 0 ≤ g u x)
    (h : ∀ x₀, ∃ ε, ∀ᶠ x in 𝓝 x₀, ∀ u, f u x ≤ ε * g u x) : ∃ ε ≥ (0 : ℝ), ∀ u x, f u x ≤ ε * g u x := by
  choose ε h using h
  obtain ⟨t, e⟩ := finite_cover_nhds h
  refine ⟨∑ x ∈ t, |ε x|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun u x => ?_⟩
  obtain ⟨y, m, k⟩ := Set.mem_iUnion₂.1 (e.ge (Set.mem_univ x))
  exact (k u).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (f := fun x => |ε x|) (fun _ _ => abs_nonneg _) m)) (g0Impl u x))

theorem ev {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {R : EtaleCoordinates n Z.M → E n → F} (R' : EtaleCoordinates n Z.M → E n → F) (hs : ∀ x : Z.M, SourceChartAtCondition_2 (chartAt (E n) x))
    (h : ∀ c, SourceChartAtCondition_2 c → ∀ y ∈ c.target, ContDiffAt ℝ ∞ (R' c) y ∧ R c y = R' c y) (x : Z.M) : ∃ c, SourceChartAtCondition_2 c ∧ x ∈ c.source ∧ ContDiffAt ℝ ∞ (R c) (c x) :=
  ⟨_, hs x, mem_chart_source _ x, (h _ (hs x) _ (mem_chart_target _ x)).1.congr_of_eventuallyEq
    (mem_of_superset (chart_target_mem_nhds _ x) fun y m => (h _ (hs x) y m).2)⟩

theorem eNNRealIdentity {A : E n → V →L[ℂ] V} {f : E n → V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ f y) : ContDiffAt ℝ ∞ (fun y => A y (f y)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y (h.prodMk k)
theorem coeffMemW {A B : E n → V →L[ℂ] V} {y : E n} (h : ContDiffAt ℝ ∞ A y) (k : ContDiffAt ℝ ∞ B y) : ContDiffAt ℝ ∞ (fun y => A y * B y) y := h.mul k
theorem addIdentity_113 (c : EtaleCoordinates n Z.M) (y : E n) : G.toPChartAt (a + b) c y = G.toPChartAt a c y + G.toPChartAt b c y := by simp only [NormedAddCommGroupNormedSpaceCond.toPChartAt, Pi.add_apply, mul_add, add_mul]
theorem smulApplyMulSmulCommEq (r : ℂ) (c : EtaleCoordinates n Z.M) (y : E n) : G.toPChartAt (r • a) c y = r • G.toPChartAt a c y := by simp only [NormedAddCommGroupNormedSpaceCond.toPChartAt, Pi.smul_apply, mul_smul_comm, smul_mul_assoc]

theorem mulEqZero (w : ∀ j, submoduleInProof_3 G.N (G.a j) 1 ∧ submoduleInProof_3 G.N (G.b j) (-1)) {f g : E n → V} {y : E n} (h : DifferentiableAt ℝ f y) (e : g =ᶠ[𝓝 y] fun z => G.N (f z)) :
    G.N (G.contDiffAtInProof f y) - G.contDiffAtInProof g y = G.contDiffAtInProof_3 f y - G.linearEquivOfLinearMap f y := by
  have d : ∀ v, fderiv ℝ g y v = G.N (fderiv ℝ f y v) := fun v =>
    DFunLike.congr_fun (e.fderiv_eq.trans ((G.N.restrictScalars ℝ).hasFDerivAt.comp y h.hasFDerivAt).fderiv) v
  have z : ∀ j, primrecGtEncode j g y = G.N (primrecGtEncode j f y) ∧ isPullbackSpec j g y = G.N (isPullbackSpec j f y) := fun j => by simp [primrecGtEncode, isPullbackSpec, d]
  have u : ∀ j v, G.N (G.a j v) = G.a j v + G.a j (G.N v) ∧ G.N (G.b j v) = -G.b j v + G.b j (G.N v) := fun j v =>
    ⟨eq_add_of_sub_eq ((DFunLike.congr_fun (w j).1 v).trans (one_smul _ _)), eq_add_of_sub_eq ((DFunLike.congr_fun (w j).2 v).trans (neg_one_smul ℂ (G.b j v)))⟩
  simp only [NormedAddCommGroupNormedSpaceCond.contDiffAtInProof, NormedAddCommGroupNormedSpaceCond.contDiffAtInProof_3, NormedAddCommGroupNormedSpaceCond.linearEquivOfLinearMap, map_add, map_sum, z, u, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

theorem mulMemOfReal (c : EtaleCoordinates n Z.M) (s : K.S) (y : E n) {p q : V} (h : G.rep (K.ι (K.d s)) c y = p + q)
    (k : G.rep (K.ι (K.P.N (K.d s))) c y - G.rep (K.ι (K.d (K.P.N s))) c y = p - q) : G.rep (K.ι (K.P.grpOver s)) c y = q ∧ G.rep (K.ι (K.P.endInProof_2 s)) c y = p := by
  have e1 : K.P.grpOver s = (1 / 2 : ℂ) • (K.d s - (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  have e2 : K.P.endInProof_2 s = (1 / 2 : ℂ) • (K.d s + (K.P.N (K.d s) - K.d (K.P.N s))) := rfl
  simp only [e1, e2, NormedAddCommGroupNormedSpaceCond.rep, map_smul, map_sub, map_add, Pi.smul_apply, Pi.sub_apply, Pi.add_apply] at h k ⊢
  rw [h, k]
  constructor <;> module

end ProjectiveVarieties.Hodge.repCondition
