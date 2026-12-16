import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion
import P.ShafarevichVarieties.HarmonicForms.CompletionCompletion3
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open SmoothHypersurfaces SmoothHypersurfaces.Hodge
namespace ProjectiveVarieties.Hodge
open NormedAddCommGroupInnerProductData
namespace matrixCondition_14
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : NormedAddCommGroupInnerProductData S} {P₀ : NormedAddCommGroupInnerProductData S₀}

theorem subsetAdjoinInlMem (P : NormedAddCommGroupInnerProductData S) : P.N ∈ P.vanishingIdealIff := Algebra.subset_adjoin (.inl rfl)

theorem mvPolynomialIffHyperfilter (h : P.CommuteSubmoduleCompletionData) (u a z c : Completion S) (h1 : subfieldInProof_3 P.d u a) (h2 : subfieldInProof_3 P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => supportIdentity P.σ P.d h.hEqInProof_9 p.1 p.2 q.1 q.2

theorem aevalIff_3 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.NEqCompletionData P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪depInProof_6 e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (depInProof_6 e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem computableGtPow_7 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖depInProof_6 e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem depIdentity_8 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : depInProof_6 e e' (y + y') = depInProof_6 e e' y + depInProof_6 e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem ackMembership (condInrFilterGt : GrpOverSubmoduleCondition) (matrixIdentity_5 : CompletionFinrankCondition) (h : P.CompletionCondition_2) {r : ℕ} {b : Fin r → Completion S} (f : P.OrthonormalCondition b) :
    matrixInProof_100 b P.T = matrixInProof_100 b P.N + I • (matrixInProof_100 b P.L - matrixInProof_100 b P.Λ) ∧ star (matrixInProof_100 b P.T) = matrixInProof_100 b P.T ∧ matrixInProof_100 b P.σ = (matrixInProof_100 b P.σ)ᴴ ∧ matrixInProof_100 b P.σ * matrixInProof_100 b P.σ = 1 ∧
    Commute (matrixInProof_100 b P.N) (matrixInProof_100 b P.L - matrixInProof_100 b P.Λ) ∧ (∀ y c, submoduleInProof_3 P.N y c → matrixInProof_100 b P.N * matrixInProof_100 b y - matrixInProof_100 b y * matrixInProof_100 b P.N = c • matrixInProof_100 b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → matrixInProof_100 b y' = matrixInProof_100 b P.σ * (matrixInProof_100 b y)ᴴ * matrixInProof_100 b P.σ) ∧
    ∃ y ∈ P.vanishingIdealIff, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, prodEqMul, maxLeMaxRightMap, -⟩ := matrixIdentity_5 S P h r b f
  obtain ⟨-, -, -, k1Impl, k2Impl, k3, -⟩ := condInrFilterGt S P h.1
  have e : matrixInProof_100 b P.T = matrixInProof_100 b P.N + I • (matrixInProof_100 b P.L - matrixInProof_100 b P.Λ) := by rw [NormedAddCommGroupInnerProductData.T, map_add, map_smul, map_sub]
  have ssImpl : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) k2Impl
  have s2 : matrixInProof_100 b P.σ * matrixInProof_100 b P.σ = 1 := by rw [← ((prodEqMul _ k3).1 P.σ).1, k2Impl, m1]
  have cm : ∀ y, Commute P.N y → Commute (matrixInProof_100 b P.N) (matrixInProof_100 b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((prodEqMul _ (subsetAdjoinInlMem P)).1 y).1, ← ((prodEqMul _ (subsetAdjoinInlMem P)).1 y).2, c.eq]
  refine ⟨e, ?_, maxLeMaxRightMap _ _ k1Impl, s2, (cm _ h.1.commuteInProof_2).sub_right (cm _ h.1.commuteInProof_12), fun y c w => ?_, fun y y' a => valuationIdentity_10 s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem k3 (subsetAdjoinInlMem P)) k3, fun u w => ?_⟩
  · rw [e]
    exact wIdentity_2 (maxLeMaxRightMap _ _ h.1.completionInProof_2) (maxLeMaxRightMap _ _ h.1.completionInProof)
  · rw [← ((prodEqMul _ (subsetAdjoinInlMem P)).1 y).1, ← ((prodEqMul _ (subsetAdjoinInlMem P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((prodEqMul _ k3).1 y').1, ← ((prodEqMul _ k3).1 (P.σ * y')).2]
    refine maxLeMaxRightMap _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [ssImpl] at q
    exact q
  · have q1Impl : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := k1Impl _ _
    have q2Impl : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.completionInProof_2 _ _
    have q3Impl : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := k1Impl _ _
    rw [ssImpl] at q1Impl
    exact q1Impl.trans (q2Impl.trans q3Impl)
end matrixCondition_14
open matrixCondition_14

theorem matrixCondition_48 : ProjectiveVarietiesCondition_7 → GrpOverSubmoduleCondition → CompletionFinrankCondition → MatrixCondition_5 → ContinuousOnRepCondition → MatrixMatrixCondition_8 := by
  intro pl condInrFilterGt matrixIdentity_5 tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb pairIdentity θ hθ valuationLePow
  have A := fun t (h : t ∈ O) => ackMembership condInrFilterGt matrixIdentity_5 (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (matrixIdentity_5 (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.completionCondition (F.iso t h) (fb t h) pairIdentity).2
  have toSubringInProof := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb pairIdentity
  have hM : ∀ t ∈ O, matrixInProof_315 b₀ (b t) (e t) * (matrixInProof_100 (b t) (P t).L - matrixInProof_100 (b t) (P t).Λ) * matrixInProof_315 (b t) b₀ (e' t) = matrixInProof_100 b₀ P₀.L - matrixInProof_100 b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (matrixInProof_315 b₀ (b t) (e t) * matrixInProof_100 (b t) (P t).N * matrixInProof_315 (b t) b₀ (e' t) - matrixInProof_315 b₀ (b s) (e s) * matrixInProof_100 (b s) (P s).N * matrixInProof_315 (b s) b₀ (e' s) -
      (2 : ℂ) • (matrixInProof_315 b₀ (b s) (e s) * (θ s (t - s) + matrixInProof_100 (b s) (P s).σ * (θ s (t - s))ᴴ * matrixInProof_100 (b s) (P s).σ) * matrixInProof_315 (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := valuationLePow s h
    obtain ⟨y, y1Impl, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine subIdentity_106 (ackMembership condInrFilterGt matrixIdentity_5 F.completionCondition pairIdentity).2.2.2.1 fun i j => (sMemEval s P₀.σ (fun t => depInProof_6 (e t) (e' t) (P t).N) (fun v => depInProof_6 (e s) (e' s) (x s v))
      (fun v => depInProof_6 (e s) (e' s) (x' s v)) (fun v => depInProof_6 (e s) (e' s) (x s v + x' s v)) (fun v => depIdentity_8 _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((toSubringInProof j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => computableGtPow_7 _ _ (hC v))
      fun v => aevalIff_3 (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (equivPerm P₀.σ.completion (mvPolynomialIffHyperfilter F.completionCondition.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (subsetAdjoinInlMem _))).1
    have e2 := (equivPerm P₀.σ.completion (mvPolynomialIffHyperfilter F.completionCondition.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ y1Impl)).2
    rw [completionIdentity_3 (aevalIff_3 (F.iso s h) y2), completionIdentity_3 (aevalIff_3 (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, coeffMemW, coeffMemW, coeffMemW, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, submoduleInProof_3 (matrixInProof_100 (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := commuteInProof_4 (θ s) (M := matrixInProof_100 (b s) (P s).L - matrixInProof_100 (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (commuteGtMul (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact commuteGtMul (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (matrixInProof_315 (b t) b₀ (e' t)) * mvPolynomialPolynomial_3 P₀.n (matrixInProof_100 (b t) (P t).T) * matrixInProof_315 (b t) b₀ (e' t) = matrixInProof_100 b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (matrixInProof_100 (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [existsCharZeroIsAlgClosed (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, oneLtLog (hM t ht), oneLtLog (hM s h), add_sub_add_right_eq_sub]

end ProjectiveVarieties.Hodge
