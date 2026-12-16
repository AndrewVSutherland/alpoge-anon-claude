import P.SpecialClosureComplexity.AdicGaloisRepresentations.ArtinLSeries
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FiniteSpectrumSpectrum
import P.PureShimuraVarieties.AdelicGaloisAction.ArithmeticAction
import P.PureShimuraVarieties.HermitianSymmetricDomains.ExpMembership

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace PureShimura.GaloisRepresentations.B1Impl
open Matrix PureShimura.L PureShimura.LT PureShimura.LT.A.K PureShimura.SpecialClosureComplexity.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open SpecialClosureComplexity (adjoinFiniteDimensional inlEqMvPolynomial mvPolynomialXCharpoly aevalIdentity_2 SubgroupCondition)
open InvariantKernel (matrixInProof_8)
variable {n : ℕ} {L : LieLattice n} {A B M N X e ω : FlipCondition n ℂ} {S W : adjoinFiniteDimensional n ℂ} {a b u v w x : MatrixMvPolynomialCondition n ℂ} {μ : ℂ}

theorem aevalEqZero_9 (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem valueEqZero_348 (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := polynomialIdentity_3 N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem comapValuation (c : Commute A B) (v : MatrixMvPolynomialCondition n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem vDistinct_2 (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := specIffRange.1 m
  obtain ⟨w, p, q⟩ := vDistinct (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] MatrixMvPolynomialCondition n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [comapValuation c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem ackMembership (c : Commute A B) (h : ∀ z : ℂ, mvPolynomialXCharpoly (A + z • B) ≤ mvPolynomialXCharpoly A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨specIffRange.2 ⟨v, k.1, k.2.1⟩, specIffRange.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => specIffRange.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := vDistinct_2 c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := existsAdjoinCast A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, aevalEqZero_9 fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := vDistinct_2 (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem mNePolynomial (mvPolynomialBound_4 : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : FlipCondition n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c mvPolynomialBound_4)) h
  have t3Impl := z ((Commute.refl _).sub_right (c' (cN.add_left mvPolynomialBound_4))) h'
  have ltOfLeOfNeSubAddCancel := z ((c (cN.add_left mvPolynomialBound_4)).symm.sub_right d) h'
  have powBoundInProof_10 := z ((c' mvPolynomialBound_4).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c mvPolynomialBound_4).eq, (c' mvPolynomialBound_4).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 t3Impl ltOfLeOfNeSubAddCancel powBoundInProof_10
  linear_combination (t3Impl - t1 + powBoundInProof_10 - ltOfLeOfNeSubAddCancel) / 2
theorem mEqZero (d : matrixInProof_16 A) (d' : matrixInProof_16 B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := existsAdjoinCast A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [comapValuation (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem aevalNeIdeal (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem idealMembership_2 (a : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] FlipCondition n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : FlipCondition n ℂ →L[ℂ] MatrixMvPolynomialCondition n ℂ →L[ℂ] MatrixMvPolynomialCondition n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : FlipCondition n ℂ →L[ℂ] FlipCondition n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : MatrixMvPolynomialCondition n ℂ →L[ℂ] MatrixMvPolynomialCondition n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def addSubgroupLam : adjoinFiniteDimensional n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem iffSubmoduleMemIInf_4 : x ∈ addSubgroupLam L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [addSubgroupLam, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem rEqZero_3 (s : SubringCoeffCondition L S) (m : x ∈ addSubgroupLam L S) (h : ∀ y ∈ addSubgroupLam L S, lamNeZero_2 L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, c3Impl⟩ := s.inv
  exact c3Impl x (h _ (iffSubmoduleMemIInf_4.2 fun a k => c3Impl _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (iffSubmoduleMemIInf_4.1 m _ (c2 a k)), lamNeZero_2, mulVec_zero, dotProduct_zero])))
theorem mulIdentityAckMonoRight (d : matrixInProof_16 (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → lamNeZero_2 L x y = 0) : ∀ y ∈ W, lamNeZero_2 L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.oneLtLog
  have := h _ (sub_mem m (adjoinLeSubmodule p N _ (N y m))) (q y).1
  rwa [lamNeZero_2, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← vecMulTransposeDotProductMulVecEq, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def diagonalFMembership : Prop := e * e = e ∧ (∀ a b, lamNeZero_2 L (e *ᵥ a) b = lamNeZero_2 L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem diagonalFMembership.zModIff (p : diagonalFMembership L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem diagonalFMembership.le (p : diagonalFMembership L e S) (x : MatrixMvPolynomialCondition n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem diagonalFMembership.mvPolynomialNeAeval (p : diagonalFMembership L e W) (s : SubringCoeffCondition L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.zModIff.1 (N _ (p.le x)), p.2.1, p.2.1, lamNeZero_2, lamNeZero_2, vecMulTransposeDotProductMulVecEq, vecMulTransposeDotProductMulVecEq]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.zModIff.1 (N _ (p.le y)))))
theorem lamGt_7 (x : MatrixMvPolynomialCondition n ℚ) : ad L ℂ (linearMapCompLeft n x) = matrixInProof_8 (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, matrixInProof_8, Matrix.sum_apply]
theorem existsMatrixTrace (φ : ℂ →ₗ[ℚ] ℚ) {x : MatrixMvPolynomialCondition n ℚ} (h : ad L ℂ (linearMapCompLeft n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [lamGt_7] at h
  exact funext fun i => by simpa [matrixInProof_8, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem bMemLinearMap (s : SubringCoeffCondition L S) (d : matrixInProof_16 (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ addSubgroupLam L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ addSubgroupLam L S := by
  obtain ⟨e, valuationLtOne_3 : diagonalFMembership L e S⟩ := proj (M := S) fun w => s.aEqZero_2
  obtain ⟨g, subringInProof_22 : diagonalFMembership L g (S ⊔ addSubgroupLam L S)⟩ := proj (L := L) (M := S ⊔ addSubgroupLam L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.aEqZero_2 p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [lamNeZero_2, add_dotProduct, show c ⬝ᵥ _ = 0 from s.mapsToIdentity c (iffSubmoduleMemIInf_4.1 q) z o, add_zero] at this
    exact rEqZero_3 s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => subringInProof_22.mvPolynomialNeAeval s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, iffSubmoduleMemIInf_4.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, primrecGtUnpair⟩ := mulEqSubring s.sub (fun w => s.aEqZero_2) N
  replace primrecGtUnpair : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← subIdentity, (primrecGtUnpair y k).2]
  have wittVector := (primrecGtUnpair u u1).trans (valueEqZero_5 u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (subringInProof_22.zModIff.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (primrecGtUnpair y p).trans ?_⟩ q
    rw [← h u u1 wittVector, mulVec_add, iffSubmoduleMemIInf_4.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.oneLtLog
  have ce := valuationLtOne_3.mvPolynomialNeAeval s N
  have o := idealMembership_2 (M := 1 - M * ad L ℂ a * e) (u := u) (matrixInProof_14 L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [mulVecDotProductEq, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← primrecGtUnpair _ (adjoinLeSubmodule p N _ (valuationLtOne_3.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, subringInProof_22.1, sub_self]
  obtain ⟨w, finsuppStrictBound, k⟩ := exists_mulVec_eq_zero_iff.2 (aevalNeIdeal (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, y1Impl, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (adjoinLeSubmodule p N _ (valuationLtOne_3.le v)), k⟩
      have g0Impl : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← comapValuation (cg y y1Impl).exp_left, mulVec_sub, mulVec_mulVec, subringInProof_22.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (expEqOne_2 (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← matrixMapSmulEq, ← addIdentity_2, ← valuationLtOne_3.zModIff.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← comapValuation (valuationLtOne_3.mvPolynomialNeAeval s (s.sub y y1Impl)).exp_left, add_mulVec, g0Impl, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, g0Impl, sub_zero, one_mulVec,
        ← MvPolynomialIsHomogeneousCondition.colIdentity (rangeEqExp y), mulVec_sub, comapValuation (cg _ (valuationLtOne_3.le _)), h _ (valuationLtOne_3.le _) (by
          rw [mulVec_add, valuationLtOne_3.zModIff.1 u1, mulVec_add, wittVector, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            valuationLtOne_3.zModIff.1 (adjoinLeSubmodule p N _ (N _ (valuationLtOne_3.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← addIdentity_2, add_sub_cancel] at k
  have g0Impl := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, subringInProof_22.1, mulVec_zero] at g0Impl
  rw [mul_assoc, gg, mul_zero, add_zero] at g0Impl
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, g0Impl, zero_add, sub_zero, one_mulVec] at k
  exact finsuppStrictBound ((subringInProof_22.zModIff.1 (r w k)).symm.trans g0Impl)

variable {D : Dt} {V : CoeffConstantZeroCondition D.n}
theorem integralBoundIffColIdentity : integralBound (D.cenImpl V) = addSubgroupLam D.L (integralBound V) := by
  refine le_antisymm (fun x m => iffSubmoduleMemIInf_4.2 fun a k => (integralBoundLeLinearMap (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (linearMapCompLeft D.n)))
    (integralBoundMembership (W' := ⊥) (fun a k b m => cenIff.1 m a k) a k x m)) fun x m => toCMemIntegralBound.2 fun φ => cenIff.2 fun a k =>
      existsMatrixTrace φ (iffSubmoduleMemIInf_4.1 m _ (qParamIff k))
theorem existsCommute {a : MatrixMvPolynomialCondition D.n ℂ} {X : FlipCondition D.n ℂ} (m : X ∈ vanishingIdealIff D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (integralBoundLeLinearMap (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (matrixInProof_8 ω) ∘ₗ matrixInProof_14 D.L ℂ)
        (LinearMap.mulRight ℂ (matrixInProof_8 ω) ∘ₗ matrixInProof_14 D.L ℂ))).2 (fun x _ => ?_) (toCMemIntegralBound.2 fun _ => trivial), fun _ _ => rfl⟩
      change matrixInProof_8 ω * ad D.L ℂ _ = ad D.L ℂ _ * matrixInProof_8 ω
      rw [lamGt_7]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg matrixInProof_8 (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← comapValuation (q.1 a), k, mulVec_zero])]⟩
theorem replaceMatrix (dimInProof_2 : F.LieValuationPrimesCondition) : ValuationPrimesAevalIdentity := by
  intro D U y a tiImpl ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := endIsSemisimpleOfSquarefreeAevalEq tiImpl.1 ((dimInProof_2 D _ y).2 tiImpl).2.1.ge
  replace d := matrixInProof_204 d
  rw [integralBoundIffColIdentity]
  refine ⟨fun b h t p => ?_, fun b h => bMemLinearMap s d (normalizerIffMul.1 N) (qParamIff m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := existsCommute (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [mulVecDotProductEq, ← comapValuation (c v), mulVecDotProductEq v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.mulEqZero fun v => mulIdentityAckMonoRight (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← comapValuation (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((vecMulTransposeDotProductMulVecEq t b v).trans (congrArg _ ?_))) v trivial
    rw [lamNeZero_2, e b h, e v q, traceIdentity, traceIdentity, o, o, ← mul_assoc, (c b).eq]
  · rw [← integralBoundIffColIdentity]
    refine (integralBoundLeLinearMap (W := aevalIdentity_2 D U ⊔ D.cenImpl (aevalIdentity_2 D U))).2 (fun v o => ?_) (toCMemIntegralBound.2 fun φ => r _ (existsMatrixTrace φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (linearMapCompLeft D.n) v c).symm ▸ Submodule.add_mem_sup (qParamIff p) (qParamIff q)
theorem sepMatrix (dimInProof_2 : F.LieValuationPrimesCondition) (algebraMapIdentity_3 : CenLieCondition) : ValuationPrimesAevalIdentity_2 := by
  refine fun D U y a tiImpl N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := endIsSemisimpleOfSquarefreeAevalEq tiImpl.1 ((dimInProof_2 D _ y).2 tiImpl).2.1.ge
  have d := matrixInProof_204 sep
  replace N := normalizerIffMul.1 N
  generalize integralBound (aevalIdentity_2 D U) = S at *
  obtain ⟨-, E, e1, e2, e3Impl, -⟩ := algebraMapIdentity_3 D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (commuteInProof_25 k))
  have o := fun ε p b (m : b ∈ S) k => ackMembership (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← matrixMapSmulEq, ← addIdentity_2]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, t3Impl⟩ := adjoinMembership_9 D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => valueEqZero_82 (by
    rw [subIdentity, sub_mulVec, q, valueEqZero_130 D.mem t1 q, sub_self])
  obtain ⟨u, u1, primrecGtUnpair⟩ := mulEqSubring (z := b - t) s.sub (fun w => s.aEqZero_2) fun w q => by
    rw [subIdentity, sub_mulVec]; exact sub_mem (s.sub b m w q) (adjoinLeSubmodule t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (rEqZero_3 s (iffSubmoduleMemIInf_4.2 fun w q => valueEqZero_82 (primrecGtUnpair w q).2) fun v q => by
    rw [lamNeZero_2, traceIdentityTraceMulCommEq, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((valueEqZero_214 (z v (iffSubmoduleMemIInf_4.1 q b m)) t3Impl).trans (s.mapsToIdentity v (iffSubmoduleMemIInf_4.1 q) u u1).symm))
  have k' := z a (valueEqZero_82 k)
  obtain rfl := sub_eq_zero.1 (s.aEqZero_2 u1 (mulIdentityAckMonoRight d N k' fun v p q => by
    rw [lamNeZero_2, traceIdentity, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (mNePolynomial (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left t3Impl) (o ε r v p q) (by
        rw [← mul_add, ← addIdentity_2]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ vanishingIdealIff D (ad D.L ℂ a) := (Submodule.span_le (p := (vanishingIdealIff D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (e3Impl.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := existsCast p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← comapValuation (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := mEqZero (M := (ε * ad D.L ℂ b - M) * ε) d t2 (commuteInProof_25 k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact valueEqZero_348 (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end PureShimura.GaloisRepresentations.B1Impl
