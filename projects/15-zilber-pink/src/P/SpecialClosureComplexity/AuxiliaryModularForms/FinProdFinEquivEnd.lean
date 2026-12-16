import P.SpecialClosureComplexity.AuxiliaryModularForms.IsSimpleEigenspace
import P.SpecialClosureComplexity.AuxiliaryModularForms.SpanIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.R
open Matrix Complex Module PureShimura.L PureShimura.AdelicGaloisAction PureShimura.E PureShimura.LT PureShimura.E.TraceCompCommExtIffMulVecTheory
open InvariantKernel (matrixInProof_8)

theorem aevalEqZero_8 {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : Dt} {U V W 𝔱 : CoeffConstantZeroCondition D.n} {x y : MatrixMvPolynomialCondition D.n ℝ} {e : FlipCondition D.n ℂ}
theorem integralBoundIff_12 {a : MatrixMvPolynomialCondition D.n ℚ} : linearMapCompLeft D.n a ∈ integralBound W ↔ a ∈ W := ⟨fun h => submoduleIff_8.1 (toRMemSubmodule.2 fun φ => by
  rw [comapIdentityIdentity_6] at h; exact toCMemIntegralBound.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), qParamIff⟩
theorem symDistinct (h : x ∈ D.X) {a : MatrixMvPolynomialCondition D.n ℚ} (u : HdImpl D x a) {z} (k : colIdentity D.L (linearMapCompLeft D.n a) (colIdentity D.L (linearMapCompLeft D.n a) z) = 0) :
    colIdentity D.L (linearMapCompLeft D.n a) z = 0 := by
  rw [comapIdentityIdentity_6] at k ⊢
  exact (equivPerm_3 (l := 0) (TorCondition.xMemPts h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → MatrixMvPolynomialCondition D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, HdImpl D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := aevalEqZero_8 (toLin'.toLinearMap ∘ₗ matrixInProof_14 D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (integralBoundIff_12 (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((algebraMapMapMulVecEq _ b).trans (symDistinct h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [colIdentity, colIdentity, ← algebraMapMapMulVecEq, ← algebraMapMapMulVecEq, u, map_zero]))) (zero_mem (integralBound ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (arithmeticEqMvPolynomial (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, valueEqZero, zero_mulVec, zero_add]; rfl)
theorem cenBound (h : U ≤ D.cenImpl V) : V ≤ D.cenImpl U := fun a u => cenIff.2 fun b v => by rw [mulVecDotProductEq, cenIff.1 (h v) a u, neg_zero]
theorem wLeCen (l : W ≤ V) (c : W ≤ D.cenImpl W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.cenImpl 𝔱 ∧ V ⊓ D.cenImpl 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.cenImpl A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (cenBound (sup_le m.1.2 k))
    (cenBound (sup_le (cenBound k) ((Submodule.span_singleton_le_iff_mem z _).2 (CountGeneralPositionCondition.cenIff_3.2 (valueEqZero_5 z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem integralBoundBound_2 (l : U ≤ V) : integralBound U ≤ integralBound V := integralBoundLeLinearMap.2 fun _ u => qParamIff (l u)
theorem integralBoundIffColIdentity {z} : z ∈ integralBound (D.cenImpl W) ↔ ∀ t ∈ W, colIdentity D.L (linearMapCompLeft D.n t) z = 0 := toCMemIntegralBound.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((algebraMapIdentity_14 t ▸ algebraMapIdentity_49 φ _ z :).trans (cenIff.1 (k φ) t u)) i,
  fun k φ => cenIff.2 fun t u => by rw [← algebraMapIdentity_49, ← algebraMapIdentity_14, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem addBound_2 (h : x ∈ D.X) (m : x ∈ submoduleInProof_2 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.cenImpl 𝔱) (h3 : W ⊓ D.cenImpl 𝔱 ≤ 𝔱) :
    MvPolynomialTotalDegreeCondition D.L (integralBound W) (integralBound 𝔱) :=
  ⟨fun t u => ⟨integralBoundMembership h1 t u, fun _ v => valueEqZero_49 (S := ⊥) (integralBoundIffColIdentity.1 (integralBoundBound_2 h2 v)) t u⟩, fun _ u k => integralBoundBound_2 h3 (integralBoundIdentity.ge
    ⟨u, integralBoundIffColIdentity.2 fun t v => symDistinct h (submoduleIff_4.1 (submoduleMembership (h2 v)) x m) (k _ (qParamIff v))⟩)⟩
theorem integralBound_27 (h : x ∈ D.X) (m : x ∈ submoduleInProof_2 𝔱) (h2 : 𝔱 ≤ D.cenImpl 𝔱) (h3 : ⊤ ⊓ D.cenImpl 𝔱 ≤ 𝔱) : MvPolynomialTotalDegreeCondition D.L ⊤ (integralBound 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.integralBoundEqTop x : integralBound (⊤ : CoeffConstantZeroCondition D.n) = ⊤) ▸ addBound_2 h m (fun _ _ _ _ => trivial) h2 h3
theorem xMemSubmodule_10 {X : FlipCondition D.n ℂ} (h : X ∈ prodGt D.L ℂ) : X ∈ Submodule.span ℂ (matrixInProof_8 '' PureShimura.W.TrdegOverCondition_2 D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    MatrixMvPolynomialCondition (D.n * D.n) K →ₗ[K] FlipCondition D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (integralBoundLeLinearMap (W := (prodGt D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (matrixInProof_8 '' PureShimura.W.TrdegOverCondition_2 D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, mvPolynomialIff_2.1 u, rfl⟩) (toCMemIntegralBound.2 fun φ => show (r ℂ v).map φ ∈ prodGt D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact mvPolynomialIff_2.2 fun a => Matrix.ext fun i j => by
    simpa only [algebraMapIdentity_14, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (mvPolynomialIff_2.1 h (linearMapCompLeft D.n a)) i j)
theorem inlEqOne (s : SubringCoeffCondition D.L (integralBound (aevalIdentity_2 D U))) (h : subalgebraValuationSubring D.L (integralBound (aevalIdentity_2 D U)) e) : ∃ ε, subalgebraValuationSubring D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (matrixInProof_8 '' PureShimura.W.TrdegOverCondition_2 D) ∧ ∀ ω ∈ PureShimura.W.TrdegOverCondition_2 D, ∃ z : ℂ, ε * matrixInProof_8 ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.mulEqSubring
  obtain ⟨x, x1, x2Impl⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne x2Impl)
  have f := (t1 ε).1 u
  have c : ε ∈ prodGt D.L ℂ := mvPolynomialIff_2.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.specIdentity_2 s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.cenImpl s c fun a v => (Submodule.span_le (p := (integralBound (aevalIdentity_2 D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => matrixMemIntegralBound (mvPolynomialIff_2.2 w) a v) (xMemSubmodule_10 c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), xMemSubmodule_10 c,
    fun ω w => (f.cenImpl s.top (ω := matrixInProof_8 ω) (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem torsionPoints (h : x ∈ D.X) (m : x ∈ submoduleInProof_2 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • comapIdentity x) ∈ integralBound 𝔱 ∧ ∀ y, colIdentity D.L (σ ∘ (-I • comapIdentity x))
    (colIdentity D.L (σ ∘ (-I • comapIdentity x)) (colIdentity D.L (σ ∘ (-I • comapIdentity x)) y)) = colIdentity D.L (σ ∘ (-I • comapIdentity x)) y :=
  ⟨integralBoundMembership_2 σ (Submodule.smul_mem _ _ (comapIdentityMemIntegralBound m)), mulVecDotProduct σ fun y => by
    simp only [colIdentity, ← mulVecDotProductEq_9]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', matrixMapSmulEq, smul_pow, comapIdentityIdentity (TorCondition.xMemPts h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem keyIntegralBound (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (dimInProof_2 : F.LieValuationPrimesCondition) (lieClosure : F.LieClosureCondition) (on : SymplecticEmbeddingZilberPink.ForAllDataFrameCondition_2) (S : EvenAevalIdentityValuationData) : ExtCondition_3 S := fun X D U y ex => by
  have s := integralBoundAevalIdentity dimInProof_2 ex.1
  have key := fun e ε V x 𝔱 hKeyIntegralBound (h : subalgebraValuationSubring D.L (integralBound (aevalIdentity_2 D U)) e) (h₀ : subalgebraValuationSubring D.L ⊤ ε) (eeImpl : ε * e = e) (a : D.IntegralIdentityLogCondition V y)
    (o : ∀ a ∈ V, ∀ b ∈ aevalIdentity_2 D U, ad D.L ℚ a *ᵥ b ∈ aevalIdentity_2 D U) (w : x ∈ D.submoduleSubmodule V y) (m : x ∈ submoduleInProof_2 hKeyIntegralBound) (l : hKeyIntegralBound ≤ 𝔱) (l' : hKeyIntegralBound ≤ V)
    (c1 : 𝔱 ≤ D.cenImpl 𝔱) (c2 : ⊤ ⊓ D.cenImpl 𝔱 ≤ 𝔱) (c3Impl : aevalIdentity_2 D U ⊓ D.cenImpl hKeyIntegralBound ≤ hKeyIntegralBound) =>
    colIdentityEqFinrank X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ eeImpl (integralBound_27 w.1 (submoduleIff_2.2 l m) c1 c2) (addBound_2 w.1 m (fun t u => o t (l' u))
      (l.trans (cenBound (l.trans c1))) c3Impl) (integralBoundBound_2 l) (torsionPoints w.1 m) fun ι _ _ R r1 r2 addBound => LinearMap.ext fun b =>
        have ho : IsOpenAnalyticOnNhdCondition D.L R (integralBound V) := fun a u b _ => r2 a (integralBoundMembership o a u) b
        (h.gEqInl s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact depEqZero X addBound_3 dimInProof_3 dimInProof_2 on ex (ex.2.1.trans (subDepLeU a)) ho
            (subgroupInProof.move a w ho fun σ => (addBound σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := aevalIdentity_71 ex.1.1
    have a := matrixInProof_313 n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (lieClosure D).2.2 _ y a⟩
    obtain ⟨hKeyIntegralBound, a1, a2, a3, a4Impl⟩ := wLeCen (subDepLeU ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      cenIff.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, b1Impl, -, b3Impl, b4Impl⟩ := wLeCen le_top a3
    have m := submoduleIff_2.2 a1 (subDep_2 w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (aevalIdentity_2 D U ⊓ hKeyIntegralBound))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => submoduleIff_4.1 (submoduleMembership (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.mulEqSubring
    refine ⟨_, c1.1, fun b u => matrixLeCen n (submoduleIffMul.2 fun d v => integralBoundIff_12.1 ?_)⟩
    rw [algebraMapMapMulVecEq, ← t2 _ (qParamIff v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := inlEqOne s f
    obtain ⟨_, ⟨p, rfl⟩, q, q1Impl, q2Impl⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 hKeyIntegralBound f e1 e2 a (fun _ => submoduleIffMul.1) w m b1Impl a2 b3Impl b4Impl
      fun z v => a4Impl ⟨submoduleIffMul.2 (n.2.1 z v.1), v.2⟩).1 (linearMapCompLeft D.n b) fun t v v' => valueEqZero_49 (S := ⊥) (fun z k => (algebraMapMapMulVecEq z b).symm.trans (by
        rw [c2 z k (cenIff.1 (a3 c1.2) z k.2) b u, map_zero])) t (integralBoundIdentity.ge ⟨v' ▸ f.le t, v⟩))
    rw [← q2Impl, addIdentity_2, add_mulVec, mulVecDotProductEq q, show ad D.L ℂ (e *ᵥ linearMapCompLeft D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 q1Impl _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, e3Impl, e4⟩ := inlEqOne s (integralBoundIff_2.1 f)
    obtain ⟨-, k1Impl, σ, ν, k2Impl⟩ := key e ε V x 𝔱 𝔱 (integralBoundIff_2.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨k1Impl, ε, σ, _, ν, e1.id, e2, e3Impl, e4, rfl, k2Impl⟩

end PureShimura.SpecialClosureComplexity.R
