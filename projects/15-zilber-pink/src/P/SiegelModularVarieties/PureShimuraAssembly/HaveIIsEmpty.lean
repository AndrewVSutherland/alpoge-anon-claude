import Mathlib
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.SubgroupZModModelCondition
import P.PureShimuraVarieties.AdelicGaloisAction.DiagonalConstMulVecMemRootSetOfNe
import P.PureShimuraVarieties.RootsAndWeights.BaseSuppBaseSupportEquiv
import P.SiegelModularVarieties.PureShimuraAssembly.Gen
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.PowSubOneMulLagrange
import P.PadicFrobeniusMethod.FrobeniusEigenvalues.Matrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialPointFrobenius
open Matrix Polynomial

section baseSuppInProof
variable {n : ℕ}

theorem aevalIdentity_242 {M : FlipCondition n ℂ} {w : Fin n → ℂ} {μ : ℂ} (h : M *ᵥ w = μ • w) (P : ℂ[X]) :
    aeval M P *ᵥ w = aeval μ P • w := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [Matrix.add_mulVec, hp, hq, add_smul]
  | monomial k c =>
    have hk : M ^ k *ᵥ w = μ ^ k • w := by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, pow_succ', mul_smul]
    rw [aeval_monomial, aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_mulVec, hk, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_assoc]

theorem addIdentity_446 (L : LieLattice n) {z u v : Fin n → ℂ} {l m : ℂ} (hu : ad L ℂ z *ᵥ u = l • u)
    (hvImpl : ad L ℂ z *ᵥ v = m • v) : ad L ℂ z *ᵥ (ad L ℂ u *ᵥ v) = (l + m) • (ad L ℂ u *ᵥ v) := by
  rw [PureShimura.L.arithmeticEqMvPolynomial, hu, hvImpl, PureShimura.L.matrixMapSmulEq, Matrix.smul_mulVec, Matrix.mulVec_smul, add_smul]

theorem algebraMapIdentity_271 (σ : ℂ ≃+* ℂ) (M : FlipCondition n ℚ) (z : Fin n → ℂ) :
    σ ∘ (M.map (algebraMap ℚ ℂ) *ᵥ z) = M.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ z) := by
  funext i; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem minpolyNeZeroMem (M : FlipCondition n ℚ) {μ : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z) :
    μ ∈ rtImpl M := by
  have m0 := minpoly.ne_zero (isIntegralInProof_36 M)
  have e1 := aevalIdentity_163 h (minpoly ℚ M)
  rw [← aevalIdentity_234, minpoly.aeval, Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec] at e1
  exact mem_rootSet.2 ⟨m0, by by_contra hNeInProof; exact hz ((smul_eq_zero.1 e1.symm).resolve_left hNeInProof)⟩

theorem algebraMapDistinct_10 (M : FlipCondition n ℚ) {μ : ℂ} (hμ : μ ∈ rtImpl M) : ∃ z : Fin n → ℂ, z ≠ 0 ∧ M.map (algebraMap ℚ ℂ) *ᵥ z = μ • z := by
  have hb' := (mem_rootSet.1 hμ).2
  have hch : eval μ ((M.map (algebraMap ℚ ℂ)).charpoly) = 0 := by
    rw [Matrix.charpoly_map, eval_map_algebraMap]
    obtain ⟨g, hg⟩ := Matrix.minpoly_dvd_charpoly M
    rw [hg, map_mul, hb', zero_mul]
  rw [Matrix.eval_charpoly] at hch
  obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hch
  refine ⟨v, hv0Impl, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hvImpl
  rw [← hvImpl]; ext i; simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem lamIdentity_39 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : FlipCondition n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {μ : ℂ} {z : Fin n → ℂ} (hz : M *ᵥ z = μ • z) :
    ∀ j, B.repr z j ≠ 0 → lam j = μ := by
  have h1 : M *ᵥ z = ∑ k, (B.repr z k * lam k) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Matrix.mulVec_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mulVec_smul, hB, smul_smul]
  have h2 : μ • z = ∑ k, (B.repr z k * μ) • B k := by
    conv_lhs => rw [← B.sum_repr z]
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_smul, mul_comm]
  have h3 : ∑ k, (B.repr z k * (lam k - μ)) • B k = 0 := by
    simp only [mul_sub, sub_smul, Finset.sum_sub_distrib]
    rw [← h1, ← h2, hz, sub_self]
  intro j hj
  have := Fintype.linearIndependent_iff.1 B.linearIndependent _ h3 j
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hj)

theorem zEqRepr {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M : FlipCondition n ℂ} {lam : I → ℂ}
    (hB : ∀ j, M *ᵥ B j = lam j • B j) {j : I} (hj : ∀ k, lam k = lam j → k = j) {z : Fin n → ℂ}
    (hz : M *ᵥ z = lam j • z) : z = B.repr z j • B j := by
  have hc := lamIdentity_39 B hB hz
  conv_lhs => rw [← B.sum_repr z]
  rw [Finset.sum_eq_single j]
  · intro k _ hk
    by_cases h : B.repr z k = 0
    · rw [h, zero_smul]
    · exact absurd (hj k (hc k h)) hk
  · simp

theorem aevalEqW {A : FlipCondition n ℚ} {P : ℚ[X]} (hq0Impl : aeval (0 : ℚ) P = 1) {R : Type} [Field R] [Algebra ℚ R]
    {w : Fin n → R} (hw : A.map (algebraMap ℚ R) *ᵥ w = 0) : (aeval A P).map (algebraMap ℚ R) *ᵥ w = w := by
  rw [aevalIdentity_234, aevalIdentity_163 (μ := (0 : R)) (by rw [hw, zero_smul]) P, ← map_zero (algebraMap ℚ R),
    aeval_algebraMap_apply, hq0Impl, map_one, one_smul]

theorem mEqN_8 {I : Type} [Fintype I] (B : Module.Basis I ℂ (Fin n → ℂ)) {M N : FlipCondition n ℂ}
    (h : ∀ j, M *ᵥ B j = N *ᵥ B j) : M = N :=
  Matrix.toLin'.injective (B.ext fun j => by rw [Matrix.toLin'_apply, Matrix.toLin'_apply, h])

end baseSuppInProof

theorem haveIIsEmpty : PolynomialNatDegreeCondition := by
  classical
  intro D 𝔱 x hmax
  obtain ⟨⟨hx, hsub, hxr⟩, hcen⟩ := hmax
  by_cases hn : D.n = 0
  · haveI : IsEmpty (Fin D.n) := by rw [hn]; exact Fin.isEmpty'
    have mvPolynomialInProof_9 : ∀ (R : Type) (u v : Fin D.n → R), u = v := fun _ u v => funext fun i => isEmptyElim i
    have smImpl : ∀ (R : Type) (u v : FlipCondition D.n R), u = v := fun _ u v => Matrix.ext fun i => isEmptyElim i
    refine ⟨1, ⟨⟨⟨fun a => smImpl _ _ _, fun y hy => by rwa [mvPolynomialInProof_9 ℝ (_ *ᵥ y) y]⟩, by simp, fun a _ => mvPolynomialInProof_9 _ _ _⟩,
      fun a _ => by rw [mvPolynomialInProof_9 ℚ a 0]; exact 𝔱.zero_mem, ?_, by omega⟩,
      fun δ _ => ⟨0, smImpl _ _ _⟩, ⟨0, smImpl _ _ _⟩⟩
    exact separable_one.of_dvd (minpoly.dvd ℚ _ (smImpl _ _ _))
  have hxp : x ∈ pts D.L := connectedComponentIn_subset _ _ hx
  have hab : ∀ t ∈ 𝔱, ∀ u ∈ 𝔱, ad D.L ℚ t *ᵥ u = 0 := fun t ht u hu => (hcen u).1 hu t ht
  have ty : ∀ t ∈ 𝔱, ad D.L ℝ (isAdicCompleteIdeal t) *ᵥ x = 0 := fun t u => PureShimura.L.wMembership (W := ⊥) (fun y v => by
    rw [PureShimura.L.matrixIdentityMapNegEq_2, hab t u y v]; exact funext fun _ => Rat.cast_zero) x hxr
  have sk := fun t u (z : MatrixMvPolynomialCondition D.n ℂ) (l : ℂ) =>
    PureShimura.LT.equivPerm_3 (x := z) (l := l) hxp ((PureShimura.L.mulVecDotProductEq _ _).trans (neg_eq_zero.2 (ty t u)))
  simp only [← PureShimura.LT.comapIdentityIdentity_6] at sk
  set H₀ : Submodule ℂ (MatrixMvPolynomialCondition D.n ℂ) := Submodule.span ℂ (PureShimura.LT.linearMapCompLeft D.n '' (𝔱 : Set (MatrixMvPolynomialCondition D.n ℚ))) with memSpanPair
  have hc : ∀ z, z ∈ H₀ ↔ ∀ t ∈ 𝔱, ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n t) *ᵥ z = 0 := fun z =>
    (PureShimura.L.submoduleIff_3 (R := ℂ)).trans ⟨fun k t u => funext fun i => (Module.forall_dual_apply_eq_zero_iff ℚ _).1
      fun φ => congrFun ((PureShimura.LT.algebraMapIdentity_14 (L := D.L) t ▸ PureShimura.L.algebraMapIdentity_49 φ _ z :).trans ((hcen _).1 (k φ) t u)) i,
      fun k φ => (hcen _).2 fun t u => by
        rw [← PureShimura.L.algebraMapIdentity_49, ← PureShimura.LT.algebraMapIdentity_14, k t u]; exact funext fun _ => φ.map_zero⟩
  have hlinImpl : ∀ z, z ∈ H₀ → ∀ u ∈ H₀, ad D.L ℂ u *ᵥ z = 0 := by
    intro z hz u hu
    have k := (hc z).1 hz
    rw [memSpanPair] at hu
    induction hu using Submodule.span_induction with
    | mem u hu => obtain ⟨t, ht, rfl⟩ := hu; exact k t ht
    | zero => rw [PureShimura.L.valueEqZero, Matrix.zero_mulVec]
    | add u v _ _ hu hvImpl => rw [PureShimura.L.addIdentity_2, Matrix.add_mulVec, hu, hvImpl, add_zero]
    | smul c u _ hu => rw [PureShimura.L.matrixMapSmulEq, Matrix.smul_mulVec, hu, smul_zero]
  have hBaseSupp : ∀ u ∈ H₀, ∀ v ∈ H₀, ad D.L ℂ u *ᵥ v = 0 := fun u hu v hvImpl => hlinImpl v hvImpl u hu
  have ha' : ∀ y, (∀ u ∈ H₀, ad D.L ℂ u *ᵥ (ad D.L ℂ u *ᵥ y) = 0) → y ∈ H₀ := fun y k =>
    (hc y).2 fun t u => (sk t u y 0).2 (k _ (Submodule.subset_span ⟨t, u, rfl⟩))
  have hxH : comapIdentity x ∈ H₀ := (hc _).2 fun t u => by
    rw [PureShimura.LT.comapIdentityIdentity_6, PureShimura.L.comapIdentityEqOfRealHom, ← PureShimura.L.comapIdentityEqOfReal, ty t u]; exact funext fun _ => Complex.ofReal_zero
  have hVIdentity_2 : ∀ v : MatrixMvPolynomialCondition D.n ℚ, PureShimura.LT.linearMapCompLeft D.n v = 0 → v = 0 := fun v h => funext fun i => by
    have := congrFun h i; simpa [PureShimura.LT.linearMapCompLeft] using this
  have hAlgebraMapIdentity_138 : ∀ δ : FlipCondition D.n ℚ, (∀ t ∈ 𝔱, δ *ᵥ t = t) → ∀ z ∈ H₀, δ.map (algebraMap ℚ ℂ) *ᵥ z = z := by
    intro δ hδ z hz
    rw [memSpanPair] at hz
    induction hz using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨t, ht, rfl⟩ := hu
      calc _ = PureShimura.LT.linearMapCompLeft D.n (δ *ᵥ t) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ t i).symm
        _ = _ := by rw [hδ t ht]
    | zero => rw [Matrix.mulVec_zero]
    | add u v _ _ hu hvImpl => rw [Matrix.mulVec_add, hu, hvImpl]
    | smul c u _ hu => rw [Matrix.mulVec_smul, hu]
  letI := PureShimura.LT.mulMemToSubmodule D.L ℂ
  letI := PureShimura.LT.la D.L ℂ
  haveI : LieAlgebra.IsKilling ℂ (MatrixMvPolynomialCondition D.n ℂ) := PureShimura.LT.letIInProof_2 D.L ℂ hxp
  let H : LieSubalgebra ℂ (MatrixMvPolynomialCondition D.n ℂ) :=
    { toSubmodule := H₀
      lie_mem' := fun {u v} hu hvImpl => by
        show ad D.L ℂ u *ᵥ v ∈ H₀
        rw [hBaseSupp u hu v hvImpl]; exact H₀.zero_mem }
  haveI : IsLieAbelian H := ⟨fun u v => Subtype.ext (hBaseSupp _ u.2 _ v.2)⟩
  haveI : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => ha' y fun u k =>
    hBaseSupp u k _ ((LieSubalgebra.mem_normalizer_iff' H y).1 m u k)) H.le_normalizer⟩
  haveI : IsAddTorsionFree (MatrixMvPolynomialCondition D.n ℂ) := .of_isTorsionFree ℂ _
  obtain ⟨ι, _, ⟨b⟩⟩ : ∃ (ι : Type) (_ : Fintype ι), Nonempty (LieAlgebra.Basis ι H) :=
    ⟨_, inferInstance, (LieAlgebra.exists_basis_of_base (LieAlgebra.IsKilling.rootSystem H).nonempty_base.some).nonempty⟩
  obtain ⟨I, _, B, w, W⟩ := PureShimura.LT.existsBasisSubmodule b

  choose α hα using fun k => LinearMap.exists_extend (p := H.toSubmodule) (b.baseSupp k)
  replace hα : ∀ k (h : H), b.baseSupp k h = α k h := fun k h => (LinearMap.congr_fun (hα k) h).symm
  set V : Finset (ι → ℤ) := ((Finset.univ ×ˢ Finset.univ).image (fun p : I × I => w p.1 - w p.2) ∪
    Finset.univ.image w).filter (· ≠ 0) with hV
  let f : (ι → ℤ) → (MatrixMvPolynomialCondition D.n ℂ →ₗ[ℂ] ℂ) := fun v => ∑ k, ((v k : ℤ) : ℂ) • α k
  let g : (ι → ℤ) → (𝔱 →ₗ[ℚ] ℂ) := fun v => ((f v).restrictScalars ℚ) ∘ₗ (PureShimura.LT.linearMapCompLeft D.n) ∘ₗ 𝔱.subtype
  have hfv : ∀ v z, f v z = ∑ k, ((v k : ℤ) : ℂ) * α k z := fun v z => by
    simp [f, LinearMap.sum_apply]
  have hg : ∀ v ∈ V, LinearMap.ker (g v) ≠ ⊤ := by
    intro v hvImpl htop
    have hv0Impl : v ≠ 0 := (Finset.mem_filter.1 hvImpl).2
    obtain ⟨h, hh⟩ := PureShimura.LT.baseSuppIdentity_2 b (fun k => ((v k : ℤ) : ℂ))
    have hvan : ∀ z ∈ H₀, f v z = 0 := by
      intro z hz
      rw [memSpanPair] at hz
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨t, ht, rfl⟩ := hz
        exact LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top : (⟨t, ht⟩ : 𝔱) ∈ LinearMap.ker (g v))
      | zero => exact map_zero _
      | add u v' _ _ hu hv' => rw [map_add, hu, hv', add_zero]
      | smul c u _ hu => rw [map_smul, hu, smul_zero]
    have e1 := hvan h.1 h.2
    rw [hfv] at e1
    have e2 : ((∑ k, v k * v k : ℤ) : ℂ) = 0 := by
      rw [← e1]; push_cast; refine Finset.sum_congr rfl fun k _ => ?_; rw [← hα, hh]
    have e3Impl : ∑ k, v k * v k = 0 := by exact_mod_cast e2
    apply hv0Impl; funext k
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_self_nonneg (v k))).1 e3Impl k (Finset.mem_univ _)
    simpa using this
  obtain ⟨a', -, ha'⟩ := Set.exists_of_ssubset (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt (K := ℚ) (M := 𝔱)
    (Finset.univ : Finset V) (fun v => LinearMap.ker (g v.1)) (fun v => hg v.1 v.2)
    (by rw [ENat.card_eq_top_of_infinite]; exact ENat.coe_lt_top _))
  have hgvImpl : ∀ v ∈ V, f v (PureShimura.LT.linearMapCompLeft D.n a'.1) ≠ 0 := fun v hvImpl h0 =>
    ha' (Set.mem_iUnion₂.2 ⟨⟨v, hvImpl⟩, Finset.mem_univ _, (LinearMap.mem_ker.2 h0 : a' ∈ LinearMap.ker (g v))⟩)
  set a : MatrixMvPolynomialCondition D.n ℚ := a'.1 with mvPowerSeriesSlice
  have ha : a ∈ 𝔱 := a'.2
  set hA : H := ⟨PureShimura.LT.linearMapCompLeft D.n a, Submodule.subset_span ⟨a, ha, rfl⟩⟩ with submoduleSubfield_5
  set lam : I → ℂ := fun j => ∑ k, ((w j k : ℤ) : ℂ) * b.baseSupp k hA with hlam
  have hLamIdentity_16 : ∀ j, lam j = f (w j) (PureShimura.LT.linearMapCompLeft D.n a) := fun j => by
    rw [hfv]; exact Finset.sum_congr rfl fun k _ => by rw [hα]
  have hsepImpl : ∀ j j', w j ≠ w j' → lam j ≠ lam j' := by
    intro j j' hNeInProof heq
    have hvImpl : w j - w j' ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(j, j'), by simp, rfl⟩),
      sub_ne_zero.2 hNeInProof⟩
    apply hgvImpl _ hvImpl
    have e : f (w j - w j') (PureShimura.LT.linearMapCompLeft D.n a) = lam j - lam j' := by
      rw [hLamIdentity_16, hLamIdentity_16, hfv, hfv, hfv, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul]
    rw [e, heq, sub_self]
  have hnz : ∀ j, w j ≠ 0 → lam j ≠ 0 := by
    intro j hNeInProof heq
    have hvImpl : w j ∈ V := Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩), hNeInProof⟩
    exact hgvImpl _ hvImpl (by rw [← hLamIdentity_16]; exact heq)
  have hWeierstrassPIdentity : ∀ j, ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n a) *ᵥ B j = lam j • B j := fun j => W.mulEqDiagonal_2 hA j
  have hasCompactSupportInProof_5 : (ad D.L ℚ a).map (algebraMap ℚ ℂ) = ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n a) := (PureShimura.LT.algebraMapIdentity_14 a).symm
  have weierstrassPInProof_12 : ∀ j, (ad D.L ℚ a).map (algebraMap ℚ ℂ) *ᵥ B j = lam j • B j := fun j => by rw [hasCompactSupportInProof_5]; exact hWeierstrassPIdentity j
  have hr : ∀ j, lam j ∈ rtImpl (ad D.L ℚ a) := fun j => minpolyNeZeroMem _ (B.ne_zero j) (weierstrassPInProof_12 j)

  set A := ad D.L ℚ a with hAEqAdd
  have modelInProof_13 := minpoly.ne_zero (isIntegralInProof_36 A)
  obtain ⟨P, hInjectiveEqBy_2, hP⟩ := PureShimura.AdelicGaloisAction.SplittingFieldNormalBasisTheory.aevalIdentity_3 (minpoly ℚ A) modelInProof_13
  set δ₀ := aeval A P with hδ₀
  have traceInProof_6 : δ₀.map (algebraMap ℚ ℂ) = aeval (A.map (algebraMap ℚ ℂ)) P := aevalIdentity_234 A P
  have hAlgebraMapEqAeval_3 : ∀ j, δ₀.map (algebraMap ℚ ℂ) *ᵥ B j = aeval (lam j) P • B j := fun j => by
    rw [traceInProof_6]; exact aevalIdentity_163 (weierstrassPInProof_12 j) P
  obtain ⟨t₀, ht₀, hCastNonnegIdentity_2⟩ : ∃ t ∈ 𝔱, t ≠ 0 := by
    by_contra hcon; push_neg at hcon
    have i0 : Fin D.n := ⟨0, Nat.pos_of_ne_zero hn⟩
    have hm : (Pi.single i0 (1 : ℚ) : MatrixMvPolynomialCondition D.n ℚ) ∈ 𝔱 := (hcen _).2 fun t ht => by
      rw [hcon t ht, PureShimura.L.valueEqZero, Matrix.zero_mulVec]
    have := congrFun (hcon _ hm) i0
    simp at this
  have hByIdentity_269 : (0 : ℂ) ∈ rtImpl A := by
    refine minpolyNeZeroMem A (z := PureShimura.LT.linearMapCompLeft D.n t₀) (fun h => hCastNonnegIdentity_2 (hVIdentity_2 _ h)) ?_
    rw [hasCompactSupportInProof_5, ← PureShimura.LT.algebraMapMapMulVecEq, hab a ha t₀ ht₀, map_zero, zero_smul]
  have hP0 : aeval (0 : ℂ) P = 1 := by
    have := (hP 0 hByIdentity_269).2 0 hByIdentity_269 (by rwa [add_zero])
    rw [add_zero] at this
    exact (mul_eq_left₀ (hP 0 hByIdentity_269).1).1 this.symm
  have hq0Impl : aeval (0 : ℚ) P = 1 := by
    apply (algebraMap ℚ ℂ).injective
    rw [← aeval_algebraMap_apply, map_zero, hP0, map_one]
  have hMulIdentity_192 : ∀ u, δ₀ * ad D.L ℚ u = ad D.L ℚ (δ₀ *ᵥ u) * δ₀ := by
    have hF : matrixInProof_482 D.L (δ₀.map (algebraMap ℚ ℂ)) = 0 := by
      refine B.ext fun j => ?_
      rw [LinearMap.zero_apply]
      refine Matrix.toLin'.injective (B.ext fun j' => ?_)
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.zero_mulVec, matrixEqMul_39, Matrix.sub_mulVec,
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAlgebraMapEqAeval_3, hAlgebraMapEqAeval_3, PureShimura.L.matrixMapSmulEq, Matrix.smul_mulVec, Matrix.mulVec_smul,
        smul_smul, sub_eq_zero]
      by_cases h0 : ad D.L ℂ (B j) *ᵥ B j' = 0
      · rw [h0, Matrix.mulVec_zero, smul_zero]
      have hb := addIdentity_446 D.L (hWeierstrassPIdentity j) (hWeierstrassPIdentity j')
      rw [← hasCompactSupportInProof_5] at hb
      rw [traceInProof_6, aevalIdentity_163 hb, (hP _ (hr j)).2 _ (hr j') (minpolyNeZeroMem A h0 hb)]
    intro u
    have e := congrArg (fun F => F (fun i => algebraMap ℚ ℂ (u i))) hF
    simp only [matrixEqMul_39, LinearMap.zero_apply, sub_eq_zero] at e
    rw [← sumIdentityMapSumGt,
      show (δ₀.map (algebraMap ℚ ℂ)) *ᵥ (fun i => algebraMap ℚ ℂ (u i)) =
        fun i => algebraMap ℚ ℂ ((δ₀ *ᵥ u) i) from
        funext fun k => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ u k).symm,
      ← sumIdentityMapSumGt, ← Matrix.map_mul, ← Matrix.map_mul] at e
    exact Matrix.map_injective (algebraMap ℚ ℂ).injective e
  have hdetImpl : δ₀.det ≠ 0 := aevalNeZero_20 fun b hb => (hP b hb).1
  have hAx : A.map (algebraMap ℚ ℝ) *ᵥ x = 0 := by
    rw [sumIdentityMapSumGt]
    have : (fun i => algebraMap ℚ ℝ (a i)) = isAdicCompleteIdeal a := funext fun i => by simp [isAdicCompleteIdeal]
    rw [this]; exact ty a ha
  have hfx : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by rw [algebraMapIdentity_149]; exact aevalEqW hq0Impl hAx
  have hFamIdentity_3 : ∀ t ∈ 𝔱, δ₀ *ᵥ t = t := fun t ht => by
    have := aevalEqW (R := ℚ) (w := t) hq0Impl (by simpa using hab a ha t ht)
    simpa using this
  have hSubsemiringDepIdentity_2 : PadicFrobenius.DetTopCondition D 𝔱 δ₀ := ⟨(subsemiringDep_21 D hx hMulIdentity_192 hdetImpl hfx).2.2, hdetImpl, hFamIdentity_3⟩
  have hMinpolyIdentity_20 : (minpoly ℚ δ₀).Separable := (hfxAlgebraMap D x hx δ₀ hMulIdentity_192 hdetImpl hfx).2.1
  have hwl : ∀ j j', lam j = lam j' → w j = w j' := fun j j' h => by
    by_contra hNeInProof; exact hsepImpl j j' hNeInProof h
  have hPl : ∀ j j', aeval (lam j) P = aeval (lam j') P → w j = w j' := fun j j' h => hwl j j' (hInjectiveEqBy_2 (hr j) (hr j') h)
  have hAevalEqNeZero : ∀ j, aeval (lam j) P ∈ rtImpl δ₀ := fun j => minpolyNeZeroMem δ₀ (B.ne_zero j) (hAlgebraMapEqAeval_3 j)
  have hByIdentity_272 : ∀ v, δ₀ *ᵥ v = v → v ∈ 𝔱 := by
    intro v hvImpl
    have hvc : δ₀.map (algebraMap ℚ ℂ) *ᵥ PureShimura.LT.linearMapCompLeft D.n v = (1 : ℂ) • PureShimura.LT.linearMapCompLeft D.n v := by
      rw [one_smul]
      calc _ = PureShimura.LT.linearMapCompLeft D.n (δ₀ *ᵥ v) := funext fun i => (RingHom.map_mulVec (algebraMap ℚ ℂ) δ₀ v i).symm
        _ = _ := by rw [hvImpl]
    have hcoImpl := lamIdentity_39 B hAlgebraMapEqAeval_3 hvc
    have hmem : PureShimura.LT.linearMapCompLeft D.n v ∈ H₀ := by
      rw [← B.sum_repr (PureShimura.LT.linearMapCompLeft D.n v)]
      refine Submodule.sum_mem _ fun j _ => ?_
      by_cases h : B.repr (PureShimura.LT.linearMapCompLeft D.n v) j = 0
      · rw [h, zero_smul]; exact H₀.zero_mem
      · have e1 : aeval (lam j) P = aeval (0 : ℂ) P := by rw [hcoImpl j h, hP0]
        have e2 : lam j = 0 := hInjectiveEqBy_2 (hr j) hByIdentity_269 e1
        have e3Impl : w j = 0 := by by_contra hw; exact hnz j hw e2
        exact H₀.smul_mem _ (W.tor j e3Impl)
    refine (hcen v).2 fun t ht => hVIdentity_2 _ ?_
    rw [PureShimura.LT.algebraMapMapMulVecEq]; exact (hc _).1 hmem t ht
  have hcountImpl : D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 := by
    have hI : Fintype.card I = D.n := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
    have hz := W.card
    have hrk := PureShimura.LT.finrankEqCard_4 b
    have hle : Module.finrank ℂ H₀ ≤ Module.finrank ℚ 𝔱 := by
      set e := Module.finBasis ℚ 𝔱
      have hspImpl : H₀ ≤ Submodule.span ℂ (Set.range fun i => PureShimura.LT.linearMapCompLeft D.n (e i : MatrixMvPolynomialCondition D.n ℚ)) := by
        rw [memSpanPair, Submodule.span_le]
        rintro _ ⟨t, ht, rfl⟩
        have ht' : t = ∑ i, e.repr ⟨t, ht⟩ i • (e i : MatrixMvPolynomialCondition D.n ℚ) := by
          have := congrArg Subtype.val (e.sum_repr ⟨t, ht⟩)
          simp only [Submodule.coe_sum, Submodule.coe_smul] at this
          exact this.symm
        rw [ht', map_sum]
        exact Submodule.sum_mem _ fun i _ => by
          rw [map_smul]; exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      calc Module.finrank ℂ H₀ ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range fun i => PureShimura.LT.linearMapCompLeft D.n (e i : MatrixMvPolynomialCondition D.n ℚ))) :=
            Submodule.finrank_mono hspImpl
        _ ≤ Fintype.card (Fin (Module.finrank ℚ 𝔱)) := finrank_range_le_card _
        _ = _ := Fintype.card_fin _
    have hH : Module.finrank ℂ H.toSubmodule = Module.finrank ℂ H₀ := rfl
    have hCardEqBy_103 : 0 < Fintype.card ι := by
      rw [← hrk, hH]
      exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨_, Submodule.subset_span ⟨t₀, ht₀, rfl⟩⟩,
        fun h => hCastNonnegIdentity_2 (hVIdentity_2 _ (congrArg Subtype.val h))⟩
    obtain ⟨j₀, hMulLeAdd⟩ : ∃ j, w j = 0 := by
      by_contra hcon; push_neg at hcon
      have : (Finset.univ.filter fun j => w j = 0).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ => hcon j
      omega
    set T := Finset.univ.filter fun j => w j ≠ 0 with hT
    have isPreconnectedInProof_12 : T.card + Fintype.card ι = D.n := by
      rw [← hz, ← hI, add_comm]
      exact Finset.card_filter_add_card_filter_not _
    have hinj : Set.InjOn (fun j => aeval (lam j) P) (insert j₀ T : Finset I) := by
      intro j hj j' hj' h
      have e := hPl j j' h
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, hT, Finset.mem_filter] at hj hj'
      by_cases hw : w j = 0
      · rcases hj with rfl | hj; rcases hj' with rfl | hj'
        · rfl
        · exact absurd (e.symm.trans hw) hj'.2
        · exact absurd hw hj.2
      · exact W.inj j j' e hw
    have hsub : (insert j₀ T).image (fun j => aeval (lam j) P) ⊆ ((minpoly ℚ δ₀).aroots ℂ).toFinset := by
      intro μ hμ
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hμ
      rw [Multiset.mem_toFinset, mem_aroots]
      exact ⟨minpoly.ne_zero (isIntegralInProof_36 δ₀), (mem_rootSet.1 (hAevalEqNeZero j)).2⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, Finset.card_insert_of_notMem (by simp [hT, hMulLeAdd])] at h1
    have h2 : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ (minpoly ℚ δ₀).natDegree :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le))
    omega

  have hAevalIdentity_114 : ∀ δ, PadicFrobenius.DetTopCondition D 𝔱 δ → ∃ Q : ℚ[X], δ = aeval δ₀ Q := by
    intro δ hδ
    obtain ⟨⟨hAddStrictBound_2, -⟩, -, hOneIdentity_18⟩ := hδ
    have hcmImpl : δ * A = A * δ := by rw [hAEqAdd, hAddStrictBound_2 a, hOneIdentity_18 a ha]
    have hAlgebraMapIdentity_123 : ∀ z, ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n a) *ᵥ (δ.map (algebraMap ℚ ℂ) *ᵥ z) =
        δ.map (algebraMap ℚ ℂ) *ᵥ (ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n a) *ᵥ z) := fun z => by
      rw [← hasCompactSupportInProof_5, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.map_mul, hcmImpl]
    have hact : ∀ j, ∃ c : ℂ, δ.map (algebraMap ℚ ℂ) *ᵥ B j = c • B j ∧ (w j = 0 → c = 1) := by
      intro j
      by_cases hw : w j = 0
      · exact ⟨1, by rw [one_smul]; exact hAlgebraMapIdentity_138 δ hOneIdentity_18 (B j) (W.tor j hw), fun _ => rfl⟩
      · refine ⟨_, zEqRepr B hWeierstrassPIdentity (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw)) ?_,
          fun h => absurd h hw⟩
        rw [hAlgebraMapIdentity_123, hWeierstrassPIdentity, Matrix.mulVec_smul]
    choose c hCBound_2 hc1 using hact
    let F : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then c h.choose else 0
    have hFc : ∀ j, F (aeval (lam j) P) = c j := by
      intro j
      have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
      simp only [F, dif_pos h]
      have hw := hPl _ _ h.choose_spec
      by_cases h0 : w j = 0
      · rw [hc1 _ (hw.trans h0), hc1 _ h0]
      · rw [W.inj _ _ hw (by rwa [hw])]
    have hroots : ∀ μ ∈ rtImpl δ₀, ∃ j, aeval (lam j) P = μ := by
      intro μ hμ
      obtain ⟨z, hz0Impl, hz⟩ := algebraMapDistinct_10 δ₀ hμ
      obtain ⟨j, hj⟩ : ∃ j, B.repr z j ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply hz0Impl
        rw [← B.sum_repr z]; simp [hcon]
      exact ⟨j, lamIdentity_39 B hAlgebraMapEqAeval_3 hz j hj⟩
    have hequiv : ∀ σ : valuationSubringArithmeticAction, ∀ μ ∈ (minpoly ℚ δ₀).rootSet ℂ, σ (F μ) = F (σ μ) := by
      intro σ μ hμ
      obtain ⟨j, rfl⟩ := hroots μ hμ
      have hPowLeMul_2 : A.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (lam j) • (σ ∘ B j) := by
        rw [← algebraMapIdentity_271, weierstrassPInProof_12 j, PureShimura.LT.powIdentity_23]
      have algebraMapInProof_146 : σ ∘ B j ≠ 0 := PureShimura.LT.coeffReverseNe σ (B.ne_zero j)
      obtain ⟨k, hk⟩ : ∃ k, B.repr (σ ∘ B j) k ≠ 0 := by
        by_contra hcon; push_neg at hcon; apply algebraMapInProof_146
        rw [← B.sum_repr (σ ∘ B j)]; simp [hcon]
      have hlk : lam k = σ (lam j) := lamIdentity_39 B weierstrassPInProof_12 hPowLeMul_2 k hk
      rw [polynomialIdentity_3, ← hlk, hFc, hFc]
      by_cases hwk : w k = 0
      · have hLamIdentity_21 : lam k = 0 := by simp [hlam, hwk]
        have hlj : lam j = 0 := by rw   [hLamIdentity_21] at hlk; exact (map_eq_zero σ).1 hlk.symm
        have hwjImpl : w j = 0 := by by_contra hw; exact hnz j hw hlj
        rw [hc1 j hwjImpl, hc1 k hwk, map_one]
      · have hLogBound_36 := zEqRepr B weierstrassPInProof_12 (j := k)
          (fun k' hk' => W.inj k' k (hwl k' k hk') (by rw [hwl k' k hk']; exact hwk)) (z := σ ∘ B j) (by rw [hlk]; exact hPowLeMul_2)
        have e1 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = σ (c j) • (σ ∘ B j) := by
          rw [← algebraMapIdentity_271, hCBound_2, PureShimura.LT.powIdentity_23]
        have e2 : δ.map (algebraMap ℚ ℂ) *ᵥ (σ ∘ B j) = c k • (σ ∘ B j) := by
          conv_lhs => rw [hLogBound_36]
          rw [Matrix.mulVec_smul, hCBound_2, smul_smul, mul_comm, ← smul_smul, ← hLogBound_36]
        exact smul_left_injective ℂ algebraMapInProof_146 (e1.symm.trans e2)
    obtain ⟨Q, hQ⟩ := univGtPow (minpoly ℚ δ₀) F hequiv
    refine ⟨Q, Matrix.map_injective (algebraMap ℚ ℂ).injective (mEqN_8 B fun j => ?_)⟩
    show δ.map (algebraMap ℚ ℂ) *ᵥ B j = (aeval δ₀ Q).map (algebraMap ℚ ℂ) *ᵥ B j
    rw [hCBound_2, aevalIdentity_234, aevalIdentity_163 (hAlgebraMapEqAeval_3 j) Q, hQ _ (hAevalEqNeZero j), hFc]
  have hComapIdentityIdentity : ∀ z, ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n a) *ᵥ (ad D.L ℂ (comapIdentity x) *ᵥ z) =
      ad D.L ℂ (comapIdentity x) *ᵥ (ad D.L ℂ (PureShimura.LT.linearMapCompLeft D.n a) *ᵥ z) := fun z => by
    rw [PureShimura.L.arithmeticEqMvPolynomial, (hc _).1 hxH a ha, PureShimura.L.valueEqZero, Matrix.zero_mulVec, zero_add]
  have hDIdentity_2 : ∀ j, ∃ d : ℂ, ad D.L ℂ (comapIdentity x) *ᵥ B j = d • B j ∧ (w j = 0 → d = 0) := by
    intro j
    by_cases hw : w j = 0
    · exact ⟨0, by rw [zero_smul]; exact hBaseSupp _ hxH _ (W.tor j hw), fun _ => rfl⟩
    · exact ⟨_, zEqRepr B hWeierstrassPIdentity (fun k hk => W.inj k j (hwl k j hk) (by rw [hwl k j hk]; exact hw))
        (by rw [hComapIdentityIdentity, hWeierstrassPIdentity, Matrix.mulVec_smul]), fun h => absurd h hw⟩
  choose d hdB hd0Impl using hDIdentity_2
  let G : ℂ → ℂ := fun μ => if h : ∃ j, aeval (lam j) P = μ then d h.choose else 0
  have differentiableAtInProof_33 : ∀ j, G (aeval (lam j) P) = d j := by
    intro j
    have h : ∃ j', aeval (lam j') P = aeval (lam j) P := ⟨j, rfl⟩
    simp only [G, dif_pos h]
    have hw := hPl _ _ h.choose_spec
    by_cases h0 : w j = 0
    · rw [hd0Impl _ (hw.trans h0), hd0Impl _ h0]
    · rw [W.inj _ _ hw (by rwa [hw])]
  set S : Finset ℂ := Finset.univ.image fun j => aeval (lam j) P
  refine ⟨δ₀, ⟨hSubsemiringDepIdentity_2, hByIdentity_272, hMinpolyIdentity_20, hcountImpl⟩, hAevalIdentity_114, Lagrange.interpolate S id G, ?_⟩
  have hqc : matrixInProof_3.idealEqFinrank δ₀ = δ₀.map (algebraMap ℚ ℂ) := by
    ext i j; show (((δ₀ i j : ℚ) : ℝ) : ℂ) = algebraMap ℚ ℂ (δ₀ i j); simp
  rw [hqc]
  refine mEqN_8 B fun j => ?_
  show ad D.L ℂ (comapIdentity x) *ᵥ B j = _
  have elimNode := Lagrange.eval_interpolate_at_node (s := S) (v := id) G (Set.injOn_id _)
    (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  simp only [id] at elimNode
  rw [hdB, aevalIdentity_242 (hAlgebraMapEqAeval_3 j), Polynomial.coe_aeval_eq_eval, elimNode, differentiableAtInProof_33]

end PureShimura.SpecialPointFrobenius
