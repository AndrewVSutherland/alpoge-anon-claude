import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.MemFinsuppAntidiagInterLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.SubringMvPolynomialCarrier
open MvPolynomial Matrix W W.LtPowSelfAddOneLeExpTheory AlgebraicCoordinates.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def inlGtInr (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem isHomogeneousInProof_11 (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem evalIdentity_88 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = inlGtInr a x o := by
  simp [L, inlGtInr]
theorem evalIdentity_66 (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (inlGtInr a x) F := by
  simp only [evalIdentity_19, evalIdentity_88]
theorem aevalIsHomogeneous (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact NsmulLeNsmulLeftAddNsmulTheory.isWeightedHomogeneousAeval (w := 1) (w' := 1) (isHomogeneousInProof_11 a) h
theorem filterGtEval {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : filterInProof d fun a => eval (inlGtInr a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (NsmulLeNsmulLeftAddNsmulTheory.isWeightedHomogeneousAeval (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [evalIdentity_19]
  exact congrArg (eval · F) (funext fun o => by simp [inlGtInr, mul_comm])
theorem mvPolynomialIdentity_11 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) h t x
theorem mulSumMulLeftCommEq_2 (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : inlGtInr a (t • x) = t • inlGtInr a x := by
  funext o
  simp [inlGtInr, Finset.mul_sum, mul_left_comm]
theorem continuousInProof_63 (a : σ × κ → ℂ) : Continuous (inlGtInr a) := by
  unfold inlGtInr; fun_prop

section
omit [Fintype κ]
theorem aevalIdentity_5 {P : MvPolynomial κ ℂ} (h : polynomialMvPolynomial_6 Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (coneEqEval Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [logHeightFinrank_5.1 h]; rfl
theorem evalIdentity_67 : ZcImpl Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => evalEqZero_36 hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (aevalIdentity_5 (evalIff_5.2 hP) j)
theorem evalIff_20 {P : MvPolynomial κ ℂ} : polynomialMvPolynomial_6 Y 1 z P = 0 ↔ ∀ x ∈ ZcImpl Y 1 z, eval x P = 0 := by
  exact evalIff_5.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem torsionPointsEq (x : κ → ℂ) (hx : x ∈ ZcImpl Y 1 z) (t : ℂ) : t • x ∈ ZcImpl Y 1 z := by
  rw [evalIdentity_67] at hx ⊢
  exact fun j P hP h0 => (NsmulLeNsmulLeftAddNsmulTheory.evalIdentity_28 (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem isClosedInProof_13 : IsClosed (ZcImpl Y 1 z) := by
  simp only [ZcImpl, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem mvPolynomialEqAeval {x : κ → ℂ} (hx : x ∈ ZcImpl Y 1 z) : ∃ χ : subringPadicAlgCl Y 1 z →+* ℂ, ∀ P, χ (polynomialMvPolynomial_6 Y 1 z P) = eval x P := by
  exact ⟨(polynomialMvPolynomial_6 Y 1 z).toRingHom.liftOfSurjective surjectiveInProof_7 ⟨eval x, fun P hP => evalIff_20.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def subalgebraInProof_9 (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ ZcImpl Y 1 z, eval (inlGtInr a x) F = 0
theorem subalgebraIffMul {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : polynomialMvPolynomial_6 Y 1 z (aeval (L a) F) = 0 ↔ subalgebraInProof_9 Y z a F := by
  simp only [evalIff_20, evalIdentity_66, subalgebraInProof_9]
variable (Y z) in
def mvPolynomialInProof_9 (a : Option τ × κ → ℂ) (j : τ) : subringPadicAlgCl Y 1 z := polynomialMvPolynomial_6 Y 1 z (L a (some j))
variable (Y z) in
def nonUnitalSubalgebra (a : Option τ × κ → ℂ) : Prop := ∀ T, submoduleResidueField T → (∀ j, mvPolynomialInProof_9 Y z a j ∈ T) → ∀ x, x ∈ T
theorem aevalEqEval_76 {x : κ → ℂ} {χ : subringPadicAlgCl Y 1 z →+* ℂ} (h : ∀ P, χ (polynomialMvPolynomial_6 Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (mvPolynomialInProof_9 Y z a) F) = eval (inlGtInr a x ∘ some) F := by
  rw [show aeval (mvPolynomialInProof_9 Y z a) F = _ from (comp_aeval_apply _ (polynomialMvPolynomial_6 Y 1 z) F).symm, h, evalIdentity_19]
  simp only [evalIdentity_88]
  rfl
theorem nonUnitalSubalgebra.int {a : Option τ × κ → ℂ} (h : nonUnitalSubalgebra Y z a) : (aeval (mvPolynomialInProof_9 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (mvPolynomialInProof_9 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (subringPadicAlgCl Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact isIntegralInProof_19 _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem nonUnitalSubalgebra.ringHomBound {a : Option τ × κ → ℂ} (h : nonUnitalSubalgebra Y z a) (c : τ → ℂ) : {x ∈ ZcImpl Y 1 z | inlGtInr a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (polynomialMvPolynomial_6 Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := mvPolynomialEqAeval hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (inlGtInr a x ∘ some) from RingHom.ext (aevalEqEval_76 hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem nonUnitalSubalgebra.aevalIff {a : Option τ × κ → ℂ} (h : nonUnitalSubalgebra Y z a) (x : κ → ℂ) (hx : x ∈ ZcImpl Y 1 z) (h0 : inlGtInr a x = 0) : x = 0 := by
  by_contra hn
  exact (h.ringHomBound 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨torsionPointsEq x hx t, by rw [mulSumMulLeftCommEq_2, h0, smul_zero]; rfl⟩)

def opMvPolynomial (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem aIdentity_95 (a : Option τ × κ → ℂ) : opMvPolynomial a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem differentiableInProof_10 [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (opMvPolynomial a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem ackMembershipElim [Fintype τ] [DecidableEq τ] [Nontrivial (subringPadicAlgCl Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ subalgebraInProof_9 Y z a F) (a) (ha : ℓ a ≠ 0) : nonUnitalSubalgebra Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (opMvPolynomial a b) ≠ 0 → polynomialMvPolynomial_6 Y 1 z (L (opMvPolynomial a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, f3Impl⟩ := h _ hb
    refine ackMembership f1 _ f2 T hT (fun o => o.elim 0 (mvPolynomialInProof_9 Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (subalgebraIffMul.2 f3Impl))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (opMvPolynomial a b) ≠ 0 := by rwa [aIdentity_95]
  have h2 : Continuous fun t : ℂ => ℓ (opMvPolynomial a (b + t • Pi.single i 1)) := c.comp ((differentiableInProof_10 a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine xMemT_4 T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, opMvPolynomial, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (inlGtInr a · ∘ some) (𝓝[ZcImpl Y 1 z] x₀) = 𝓝 (inlGtInr a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[ZcImpl Y 1 z] x₀, Ψ (inlGtInr a x ∘ some) = x
theorem detLog [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[ZcImpl Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : filterInProof d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have countableMvPolynomial : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (countableMvPolynomial.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.evalNeZero_8 [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (subfieldInProof_4 : F ≠ 0) :
    ∃ᶠ x in 𝓝[ZcImpl Y 1 z] x₀, eval (inlGtInr a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := filterNeZero F subfieldInProof_4
  have := h1.algebraMapIdentity_17 hc (inlGtInr a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.adjoinEqTop [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (mvPolynomialInProof_9 Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun subfieldInProof_4 => ?_
  obtain ⟨x, x1, hx⟩ := ((h.evalNeZero_8 F subfieldInProof_4).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := mvPolynomialEqAeval hx
  exact x1 (by rw [← aevalEqEval_76 hχ, hF, map_zero])

theorem oneIdentity_77 : (valuationSubringInProof_3 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem aevalIdentity_17 {e Δ : ℕ} [IsDomain (subringPadicAlgCl Y 1 z)] (hd : TotalDegreeTopCondition Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : nonUnitalSubalgebra Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ ZcImpl Y 1 z, inlGtInr a x = inlGtInr a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ subalgebraInProof_9 Y z a H ∧ eval (inlGtInr a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, finsuppAntidiagIffDegree, natDegreeBound⟩ := aevalEquivEqMinpoly hd _ h.adjoinEqTop 1 (L a) (fun o => by rw [oneIdentity_77]; exact isHomogeneousInProof_11 a o) nn
  have pderivGt := subalgebraIffMul.1 ((natDegreeBound H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [oneIdentity_77, mul_one, IsHomogeneous] using finsuppAntidiagIffDegree.hom, pderivGt, fun h0 => ?_⟩
  have finsuppStrictBound : polynomialMvPolynomial_6 Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((natDegreeBound _).1 e0)
    have h2 := (finsuppAntidiagIffDegree.deg ▸ finsuppAntidiagIffDegree.pos).ne'
    rw [optionEquivLeftIdentity] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, subfieldInProof_4, b, hb⟩ : ∃ F ≠ 0, polynomialMvPolynomial_6 Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (mvPolynomialInProof_9 Y z a) F := by
    let _ := (aeval (mvPolynomialInProof_9 Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero finsuppStrictBound)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := totalDegreeEqAeval_2 isClosedInProof_13 torsionPointsEq (inlGtInr a) (continuousInProof_63 a) (mulSumMulLeftCommEq_2 a) nn.aevalIff hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (inlGtInr a x) (inlGtInr a x₀) < η / 2 := Metric.tendsto_nhds.1 (continuousInProof_63 a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (inlGtInr a x) (pderiv none H)) (eval (inlGtInr a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (continuousInProof_63 a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, x2Impl, powBoundInProof_2⟩ := ((h.evalNeZero_8 F subfieldInProof_4).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := mvPolynomialEqAeval hx
  rw [← aevalEqEval_76 hχ, hb, map_mul, hχ, evalIdentity_66, ← aevalIdentityEqMvPolynomial, aevalIdentityIdentity_48] at x1
  rw [h0, dist_zero_right, ← aevalIdentityEqMvPolynomial, aevalIdentityIdentity_48] at powBoundInProof_2
  refine absurd (aevalEqPolynomial _ (finsuppAntidiagIffDegree.mon.map _) _ ((aevalIdentityEqMvPolynomial H _).trans (pderivGt x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun addBound => r2 ?_) (by rw [finsuppAntidiagIffDegree.mon.natDegree_map, finsuppAntidiagIffDegree.deg]; exact powBoundInProof_2.not_ge)
  obtain ⟨v, hvImpl, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (inlGtInr a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (natDegreeBound F).1 hF
    rw [map_mul, ← aevalIdentityEqMvPolynomial]
    exact mul_eq_zero_of_left r1 _
  simp only [evalIdentity_88] at v1
  have v2 : dist (inlGtInr a v) (inlGtInr a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact addBound
    · simpa using n0
  have v3 : Ψ (inlGtInr a v ∘ some) = v := hη v hvImpl (by linarith [dist_triangle (inlGtInr a v) (inlGtInr a x) (inlGtInr a x₀)])
  have gLePow : Ψ (inlGtInr a x ∘ some) = x := hη x hx (by linarith)
  rw [show inlGtInr a v ∘ some = inlGtInr a x ∘ some from funext fun j => v1 (some j), gLePow] at v3
  rw [v3]
  exact (v1 none).symm

end PureShimura.InvariantKernel.SubringMvPolynomialCarrier
