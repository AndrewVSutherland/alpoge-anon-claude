import P.SpecialClosureComplexity.Eigenspaces.MemEigenspaceIffIsNilpotent

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT.A.K
open Matrix PureShimura.L Module Polynomial
open PureShimura.SpecialClosureComplexity (adjoinFiniteDimensional wt rangeIdentity_2 inlEqMvPolynomial IsComplToBilinCondition isMaximalIffAlgebraMap PlaceSubmoduleCondition LieSubCondition_3 ColIdentityCharpolyCondition)
open Algebra (adjoin)
variable {n : ℕ} {L : LieLattice n} {K : Type} [Field K] [CharZero K] {A M N : FlipCondition n K} {V W I minimalInProof_3 : adjoinFiniteDimensional n K} {a b c s h u v w x y z : MatrixMvPolynomialCondition n K}
  {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L)
variable (L I) in
def idealMvPolynomial_6 : Prop := ∀ x, ∀ y ∈ I, ad L K x *ᵥ y ∈ I
omit [CharZero K] in
theorem normalizerIffMul : x ∈ inlEqMvPolynomial L V ↔ ∀ y ∈ V, ad L K x *ᵥ y ∈ V := by
  simp only [inlEqMvPolynomial, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, mulVecDotProductEq x, neg_mem_iff]
omit [CharZero K] in
theorem topIff_5 : inlEqMvPolynomial L I = ⊤ ↔ idealMvPolynomial_6 L I := Submodule.eq_top_iff'.trans (forall_congr' fun _ => normalizerIffMul)
omit [CharZero K] in
theorem idealMvPolynomial_6.r (i : idealMvPolynomial_6 L I) (m : x ∈ I) (y : MatrixMvPolynomialCondition n K) : ad L K x *ᵥ y ∈ I := by rw [mulVecDotProductEq]; exact neg_mem (i y x m)
omit [CharZero K] in
theorem mulEqSubring (s : Lie.Sub L V) (nd : ∀ x ∈ V, (∀ y ∈ V, subalgebraInProof_15 L x y = 0) → x = 0) (e : ∀ w ∈ V, ad L K z *ᵥ w ∈ V) :
    ∃ u ∈ V, ∀ w ∈ V, subalgebraInProof_15 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 := by
  obtain ⟨u, u1, primrecGtUnpair⟩ := subEqZero_6 V nd z
  refine ⟨u, u1, fun w d => ⟨primrecGtUnpair w d, nd _ (by rw [subIdentity, sub_mulVec]; exact sub_mem (e w d) (s u u1 w d)) fun x f => ?_⟩⟩
  rw [mulVecDotProductEq, map_neg, LinearMap.neg_apply, mulIdentity_83, neg_neg]
  exact primrecGtUnpair _ (s w d x f)
variable (L I a) in
def inrInl : adjoinFiniteDimensional n K := I ⊓ (adjoin K {ad L K a}).toSubmodule.comap (matrixInProof_14 L K)
include hJImpl
theorem schemeSettingMemNhds (d : matrixInProof_16 A) (e : ∀ μ ν u v, A *ᵥ u = (μ : K) • u → A *ᵥ v = (ν : K) • v →
    M *ᵥ ad L K u *ᵥ v = ad L K (M *ᵥ u) *ᵥ v + ad L K u *ᵥ M *ᵥ v) : ∃ s, M = ad L K s :=
  existsIsUnitTraceLinearMap hJImpl (d (LinearMap.eqLocus (matrixInProof_14 L K ∘ₗ M.mulVecLin) ((LinearMap.mulLeft K M - LinearMap.mulRight K M) ∘ₗ matrixInProof_14 L K))
    fun μ u f => d.ext (M := ad L K (M *ᵥ u)) (N := M * ad L K u - ad L K u * M) fun ν v g => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e μ ν u v f g, add_sub_cancel_right])
theorem rep (d : matrixInProof_16 (ad L K s)) (f : K →+ K) : ∃ t, castInProof_2 (ad L K s) (ad L K t) f := by
  obtain ⟨M, -, k⟩ := existsAdjoinCast (ad L K s) f
  obtain ⟨t, rfl⟩ := schemeSettingMemNhds hJImpl d (M := M) fun μ ν u v g g' => by
    rw [k (μ + ν) _ (by rw [arithmeticEqMvPolynomial, g, g', matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]), k μ u g, k ν v g', matrixMapSmulEq, smul_mulVec,
      mulVec_smul, map_add, add_smul]
  exact ⟨t, k⟩
theorem kNeRangeIdentity (d : matrixInProof_16 (ad L K s)) (φ : K →ₗ[ℚ] ℚ) :
    ∃ (k : ℤ) (t : MatrixMvPolynomialCondition n K), k ≠ 0 ∧ rangeIdentity_2 L t = ⊤ ∧ castInProof_2 (ad L K s) (ad L K t) fun μ => k * φ μ := by
  have := (ad L K s).finite_spectrum.to_subtype
  obtain ⟨⟨k, mvPolynomialInProof⟩, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun μ : spectrum K (ad L K s) => φ μ
  obtain ⟨t, f⟩ := rep hJImpl d (.mk' (fun μ => k * φ μ) fun _ _ => by rw [map_add, Rat.cast_add, mul_add])
  refine ⟨k, t, nonZeroDivisors.ne_zero mvPolynomialInProof, Submodule.eq_top_iff'.2 (d _ fun μ v g => ?_), f⟩
  obtain rfl | v0 := eq_or_ne v 0
  · exact zero_mem _
  obtain ⟨i, e⟩ := e ⟨μ, specIffRange.2 ⟨v, v0, g⟩⟩
  replace e : (i : ℚ) = k * φ μ := e.trans (zsmul_eq_mul _ _)
  exact rangeIdentityIffSubgroup.2 (vMemSubgroup_2 (i := i) trivial ((f μ v g).trans (congrArg (· • v) (show (k : K) * φ μ = i by exact_mod_cast e.symm))))
theorem xEqY_25 {m : ℕ} (e : Basis (Fin m) K (MatrixMvPolynomialCondition n K)) (k : ∀ i, ad L K x *ᵥ e i = ad L K y *ᵥ e i) : x = y :=
  injectiveLieAlgebra hJImpl (ext_iff_mulVec.2 (LinearMap.congr_fun (e.ext (f₁ := evalFinrankIdentity L x) (f₂ := evalFinrankIdentity L y) k)))
theorem addIdentity_591 (d : matrixInProof_16 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → subalgebraInProof_15 L s t = 0) : s = 0 := by
  obtain ⟨m, e, t, f⟩ := d.linearIndependentMemSubmodule
  refine xEqY_25 hJImpl e fun i => ?_
  rw [f, (forall_dual_apply_eq_zero_iff ℚ (t i)).1 fun φ => ?_, valueEqZero, zero_smul, zero_mulVec]
  obtain ⟨u, g⟩ := rep hJImpl d (.mk' (fun μ => φ μ) fun _ _ => by rw [map_add, Rat.cast_add])
  have := congrArg φ ((traceEqSum_4 e (t := fun i => φ (t i) • t i) fun i => by
    rw [← mulVec_mulVec, g _ _ (f i), mulVec_smul, f, smul_smul, Rat.smul_def]; rfl).symm.trans ((traceIdentity s u).symm.trans (k u (d.zModIff g))))
  simp only [map_sum, map_smul, map_zero, smul_eq_mul] at this
  exact mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 this i (Finset.mem_univ i))
theorem sMemW (d : matrixInProof_16 (ad L K s)) (k : ∀ t, ad L K t ∈ adjoin K {ad L K s} → rangeIdentity_2 L t = ⊤ → t ∈ W) : s ∈ W := by
  obtain ⟨m, e, t, f⟩ := d.linearIndependentMemSubmodule
  let P : Submodule K (Fin m → K) := (W.map (LinearMap.pi fun i => (evalFinrankIdentity L).flip (e i))).comap
    (LinearMap.pi fun i => (LinearMap.proj i : (Fin m → K) →ₗ[K] K).smulRight (e i))
  obtain ⟨u, g, g'⟩ : t ∈ P := Submodule.span_le.2 (by rintro _ ⟨x, g, rfl⟩; exact g) ((submoduleIff_3
    (U := (P.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 fun φ => by
      obtain ⟨l, u, analyticAtInProof, g, g'⟩ := kNeRangeIdentity hJImpl d φ
      exact ⟨(l : K)⁻¹ • u, W.smul_mem _ (k u (d.zModIff g') g), funext fun i => show ad L K _ *ᵥ e i = (φ (t i) : K) • e i by
        rw [matrixMapSmulEq, smul_mulVec, g' _ _ (f i), smul_smul, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 analyticAtInProof)]⟩)
  rwa [xEqY_25 hJImpl e fun i => (f i).trans (congrFun g' i).symm]
theorem idealMemAdjoin (d : matrixInProof_16 (ad L K s)) : ∃ t, ad L K t ∈ adjoin K {ad L K s} ∧ rangeIdentity_2 L t = ⊤ ∧ ∀ v, ad L K t *ᵥ v = 0 → ad L K s *ᵥ v = 0 := by
  have := ((ad L K s).finite_spectrum.diff (t := {0})).to_subtype
  obtain ⟨φ, e⟩ := exists_dual_forall_apply_ne_zero (K := ℚ) (fun μ : ↥(spectrum K (ad L K s) \ {0}) => μ.1) fun μ => μ.2.2
  obtain ⟨k, t, mvPolynomialInProof, f, g⟩ := kNeRangeIdentity hJImpl d φ
  obtain ⟨M, -, l⟩ := existsAdjoinCast (ad L K s) fun μ => μ / (k * φ μ)
  refine ⟨t, d.zModIff g, f, fun v o => ?_⟩
  rw [d.ext (M := ad L K s) (N := M * ad L K t) fun μ v o => ?_, ← mulVec_mulVec, o, mulVec_zero]
  rw [← mulVec_mulVec, g μ v o, mulVec_smul, l μ v o, o, smul_smul]
  obtain rfl | v0 := eq_or_ne v 0
  · simp
  obtain rfl | m0 := eq_or_ne μ 0
  · simp
  rw [mul_div_cancel₀ _ (mul_ne_zero (Int.cast_ne_zero.2 mvPolynomialInProof) (Rat.cast_ne_zero.2 (e ⟨μ, specIffRange.2 ⟨v, v0, o⟩, m0⟩)))]
theorem adjoinMembership_9 [IsAlgClosed K] (b : MatrixMvPolynomialCondition n K) : ∃ s, ad L K s ∈ adjoin K {ad L K b} ∧ matrixInProof_16 (ad L K s) ∧ IsNilpotent (ad L K (b - s)) := by
  obtain ⟨S, s1, s2, l, s3Impl⟩ : ∃ S ∈ adjoin K {ad L K b}, matrixInProof_16 S ∧ IsNilpotent (ad L K b - S) := by
    obtain ⟨u, -, t, t1, u1, t2, e⟩ := End.exists_isNilpotent_isSemisimple (f := toLinAlgEquiv' (ad L K b))
    rw [Algebra.adjoin_singleton_eq_range_aeval] at t1
    obtain ⟨f, rfl⟩ := t1
    have k := aeval_algHom_apply toLinAlgEquiv' (ad L K b) f
    exact ⟨_, aeval_mem_adjoin_singleton K _, nIdentity_9 (k ▸ t2), (IsNilpotent.map_iff toLinAlgEquiv'.injective).1 (by
      rw [map_sub, ← k]; exact (sub_eq_of_eq_add e).symm ▸ u1)⟩
  obtain ⟨N, e⟩ : ∃ N, ad L K b = N + S := ⟨_, (sub_add_cancel _ S).symm⟩
  have c : Commute N S := by
    rw [eq_sub_of_add_eq e.symm]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute s1 (.refl _)).sub_left (.refl S)
  rw [e, add_sub_cancel_right] at s3Impl
  have evalEqOne : ∀ (μ : K) v, S *ᵥ v = μ • v → S *ᵥ N *ᵥ v = μ • N *ᵥ v := fun μ v f => by
    rw [mulVec_mulVec, ← c.eq, ← mulVec_mulVec, f, mulVec_smul]
  have k : ∀ (μ ν : K) (i j : ℕ) u v, S *ᵥ u = μ • u → S *ᵥ v = ν • v → N ^ i *ᵥ u = 0 → N ^ j *ᵥ v = 0 →
      (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v = 0 := fun μ ν i => by
    obtain ⟨M, m1, prodEqMul⟩ := s2.fderivIdentity (μ + ν)
    have un := mulVec_injective_iff_isUnit.2 ((Algebra.commute_of_mem_adjoin_singleton_of_commute m1 c).symm.isNilpotent_mul_left
      ⟨l, s3Impl⟩).isUnit_one_add
    have matrixInProof_26 := (c.sub_right ((Commute.one_right N).smul_right (μ + ν))).eq
    induction i with
    | zero => exact fun j u v _ _ f _ => by rw [← one_mulVec u, ← pow_zero N, f, valueEqZero, zero_mulVec, mulVec_zero]
    | succ i ih =>
      intro j u
      induction j with
      | zero => exact fun v _ _ _ f => by rw [← one_mulVec v, ← pow_zero N, f, mulVec_zero, mulVec_zero]
      | succ j ih' =>
        intro v f g f' g'
        have t := arithmeticEqMvPolynomial (L := L) b u v
        rw [e, add_mulVec, add_mulVec, add_mulVec, f, g, addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul] at t
        have t' : (S - (μ + ν) • 1) *ᵥ ad L K u *ᵥ v + N *ᵥ ad L K u *ᵥ v = ad L K (N *ᵥ u) *ᵥ v + ad L K u *ᵥ N *ᵥ v := by
          rw [sub_mulVec, smul_mulVec, one_mulVec]; linear_combination (norm := module) t
        refine un ?_
        rw [add_mulVec, one_mulVec, ← mulVec_mulVec, mulVec_mulVec _ N, matrixInProof_26, ← mulVec_mulVec, ← prodEqMul, ← mulVec_add, ← mulVec_add, t',
          mulVec_add, ih _ _ v (evalEqOne μ u f) g (by rwa [mulVec_mulVec, ← pow_succ]) g',
          ih' _ f (evalEqOne ν v g) f' (by rwa [mulVec_mulVec, ← pow_succ]), add_zero, mulVec_zero, mulVec_zero]
  obtain ⟨s, rfl⟩ := schemeSettingMemNhds hJImpl s2 (M := S) fun μ ν u v f g => by
    have := k μ ν l l u v f g (by rw [s3Impl, zero_mulVec]) (by rw [s3Impl, zero_mulVec])
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at this
    rw [this, f, g, matrixMapSmulEq, smul_mulVec, mulVec_smul, add_smul]
  exact ⟨s, s1, s2, l, by rw [subIdentity, e, add_sub_cancel_right, s3Impl]⟩

variable (i : idealMvPolynomial_6 L I)
include i
theorem wEqZero_4 (m : w ∈ I) (e : ∀ y ∈ I, ad L K w *ᵥ y = 0) : w = 0 := xEqZero_9 hJImpl fun z => (traceIdentity w z).trans
  (isNilpotent_trace_of_isNilpotent ⟨2, ext_iff_mulVec.2 fun v => by
    rw [sq, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e _ (i z _ (i.r m _)), zero_mulVec]⟩).eq_zero
theorem wEqZero_6 : ∀ w ∈ I, (∀ y ∈ I, subalgebraInProof_15 L w y = 0) → w = 0 := fun _ m e => wEqZero_4 hJImpl i m fun y f => valueEqZero_82 (xEqZero_9 hJImpl fun z => by
  rw [mulIdentity_83, e _ (i.r f z), neg_zero])
theorem subIdentity_143 (z : MatrixMvPolynomialCondition n K) : ∃ u ∈ I, ∀ w ∈ I, subalgebraInProof_15 L (z - u) w = 0 ∧ ad L K (z - u) *ᵥ w = 0 :=
  mulEqSubring (fun x _ => i x) (wEqZero_6 hJImpl i) (i z)
theorem iccMembership_2 (m : b ∈ I) (e : ad L K s ∈ adjoin K {ad L K b}) : s ∈ I := by
  obtain ⟨u, u1, primrecGtUnpair⟩ := subIdentity_143 hJImpl i s
  rwa [sub_eq_zero.1 (xEqZero_2 hJImpl (x := s - u) (ext_iff_mulVec.2 fun y => ?_))]
  obtain ⟨v, v1, v2⟩ := subIdentity_143 hJImpl i y
  rw [← sub_add_cancel y v, zero_mulVec, mulVec_add, (primrecGtUnpair v v1).2, subIdentity, sub_mulVec, valueEqZero_130 hJImpl e (valueEqZero_82 (v2 b m).2),
    valueEqZero_82 (v2 u u1).2, sub_self, add_zero]
variable (d : matrixInProof_16 (ad L K a))
include d
theorem sEqZero_8 (m : s ∈ inrInl L I a) (e : ∀ t ∈ inrInl L I a, subalgebraInProof_15 L s t = 0) : s = 0 :=
  addIdentity_591 hJImpl (d.subringLinearMap m.2) fun t f => e t ⟨iccMembership_2 hJImpl i m.1 f, nMemAdjoin m.2 f⟩
variable [IsAlgClosed K] (le : minimalInProof_3 ≤ I) (measureInProof_2 : a ∈ minimalInProof_3)
  (valuationBound : ∀ b ∈ minimalInProof_3, (spectrum K (ad L K b)).ncard ≤ (spectrum K (ad L K a)).ncard)
include le measureInProof_2 valuationBound
theorem sMemEval (m : b ∈ minimalInProof_3) (e : ad L K a *ᵥ b = 0) : ∃ s ∈ inrInl L I a, IsNilpotent (ad L K (b - s)) := by
  obtain ⟨s, s1, s2, s3Impl⟩ := adjoinMembership_9 hJImpl b
  refine ⟨s, ⟨iccMembership_2 hJImpl i (le m) s1, ?_⟩, s3Impl⟩
  have mulBoundInProof := valueEqZero_130 hJImpl s1 (valueEqZero_82 e)
  have st : ∀ μ : K, ∀ v ∈ End.eigenspace (ad L K a).mulVecLin μ, ad L K s *ᵥ v ∈ End.eigenspace (ad L K a).mulVecLin μ :=
    fun μ v f => End.mem_eigenspace_iff.2 (show ad L K a *ᵥ _ = _ by
      rw [arithmeticEqMvPolynomial, valueEqZero_82 mulBoundInProof, valueEqZero, zero_mulVec, zero_add, show ad L K a *ᵥ v = _ from End.mem_eigenspace_iff.1 f, mulVec_smul])
  let P := {q : K × K | ∃ v, v ≠ 0 ∧ ad L K a *ᵥ v = q.1 • v ∧ ad L K s *ᵥ v = q.2 • v}
  have singleMembership : P.Finite := ((ad L K a).finite_spectrum.prod (ad L K s).finite_spectrum).subset fun q ⟨v, f, g⟩ =>
    ⟨specIffRange.2 ⟨v, f, g.1⟩, specIffRange.2 ⟨v, f, g.2⟩⟩
  obtain ⟨τ, t⟩ := (singleMembership.image2 (fun q r => (r.1 - q.1) / (q.2 - r.2)) singleMembership).infinite_compl.nonempty
  have smImpl := (submoduleMemSpanSingleton hJImpl (x := a + τ • s) (y := a + τ • b) (by
    simp only [addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, mulVec_add, mulVec_smul, valueEqZero_5, e, mulBoundInProof, valueEqZero_130 hJImpl s1 (valueEqZero_5 b), smul_zero,
      add_zero]) (by rw [add_sub_add_left_eq_sub, ← smul_sub, matrixMapSmulEq]; exact s3Impl.smul τ)).ad
  have inj : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq ((Set.ncard_image_le singleMembership).antisymm ((Set.ncard_le_ncard_of_injOn
    (fun q => q.1 + τ * q.2) (t := spectrum K (ad L K (a + τ • b))) (fun q f => by
      obtain ⟨v, f, g⟩ := f
      rw [mem_spectrum_iff_isRoot_charpoly, smImpl, ← mem_spectrum_iff_isRoot_charpoly]
      exact specIffRange.2 ⟨v, f, by rw [addIdentity_2, matrixMapSmulEq, add_mulVec, smul_mulVec, g.1, g.2, add_smul, mul_smul]⟩) (fun q f r g o => by
      have : q.2 = r.2 := by_contra fun z => t ⟨q, f, r, g, (div_eq_iff (sub_ne_zero.2 z)).2 (by linear_combination -o)⟩
      exact Prod.ext (by linear_combination o - τ * this) this) (finite_spectrum _)).trans ((valuationBound _ (add_mem measureInProof_2 (minimalInProof_3.smul_mem τ m))).trans
    (Set.ncard_le_ncard (fun μ f => by
      obtain ⟨w, finsuppStrictBound, f⟩ := specIffRange.1 f
      obtain ⟨v, g, v0, ν, g'⟩ := vDistinct (st μ) (End.mem_eigenspace_iff.2 f) finsuppStrictBound
      exact ⟨(μ, ν), ⟨v, v0, End.mem_eigenspace_iff.1 g, g'⟩, rfl⟩) (singleMembership.image _))))) singleMembership
  refine d.zModIff (ψ := fun μ => (Function.invFunOn Prod.fst P μ).2) fun μ v f => ?_
  show ad L K s *ᵥ v = (Function.invFunOn Prod.fst P μ).2 • v
  generalize hν : (Function.invFunOn Prod.fst P μ).2 = ν
  have T : ∀ v, (ad L K s - ν • 1) *ᵥ v = ad L K s *ᵥ v - ν • v := fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec]
  refine sub_eq_zero.1 ((T v).symm.trans (by_contra fun z => ?_))
  obtain ⟨_, ⟨u, u1, rfl⟩, u0, ν', g⟩ := vDistinct (A := ad L K s) (W := (End.eigenspace (ad L K a).mulVecLin μ).map
    (ad L K s - ν • 1).mulVecLin) (by
      rintro _ ⟨u, g, rfl⟩
      exact ⟨_, st μ u g, by rw [mulVecLin_apply, mulVecLin_apply, T, T, mulVec_sub, mulVec_smul]⟩) ⟨v, End.mem_eigenspace_iff.2 f, rfl⟩ z
  rw [mulVecLin_apply] at u0 g
  obtain rfl : ν = ν' := hν.symm.trans (congrArg Prod.snd (inj.leftInvOn_invFunOn (x := (μ, ν')) ⟨_, u0,
    by rw [T]; exact End.mem_eigenspace_iff.1 (sub_mem (st μ u u1) (Submodule.smul_mem _ _ u1)), g⟩))
  obtain ⟨M, -, k⟩ := s2.fderivIdentity ν
  exact u0 (by rw [← k, T, g, sub_self, mulVec_zero])
theorem isNilpotentEqZero (st : ∀ y ∈ minimalInProof_3, ad L K a *ᵥ y ∈ minimalInProof_3) : ∀ b ∈ minimalInProof_3 ⊔ inrInl L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ inrInl L I a,
    IsNilpotent (ad L K (b - s)) ∧ ∀ y ∈ minimalInProof_3 ⊔ inrInl L I a, subalgebraInProof_15 L y (b - s) = 0 := by
  have ta : ∀ s ∈ inrInl L I a, ad L K a *ᵥ s = 0 := fun s m => valueEqZero_82 (valueEqZero_130 hJImpl m.2 (valueEqZero_5 a))
  have c1 : ∀ b ∈ minimalInProof_3 ⊔ inrInl L I a, ad L K a *ᵥ b = 0 → ∃ s ∈ inrInl L I a, (b - s ∈ minimalInProof_3 ⊔ inrInl L I a ∧ ad L K a *ᵥ (b - s) = 0) ∧
      IsNilpotent (ad L K (b - s)) := fun b m e => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, s1, s2⟩ := sMemEval hJImpl i d le measureInProof_2 valuationBound f (by rwa [mulVec_add, ta t g, add_zero] at e)
    exact ⟨s + t, add_mem s1 g, ⟨sub_mem m (Submodule.mem_sup_right (add_mem s1 g)), by rw [mulVec_sub, e, ta _ (add_mem s1 g),
      sub_self]⟩, by rwa [add_sub_add_right_eq_sub]⟩
  have c2 : ∀ x, ad L K a *ᵥ x = 0 → IsNilpotent (ad L K x) → ∀ t ∈ inrInl L I a, subalgebraInProof_15 L t x = 0 := fun x e k t m =>
    valueEqZero_214 (valueEqZero_130 hJImpl m.2 e) k
  intro b m e
  obtain ⟨s, s1, ⟨s2, s3Impl⟩, s4Impl⟩ := c1 b m e
  refine ⟨s, s1, s4Impl, fun y f => ?_⟩
  generalize b - s = x at *
  obtain ⟨M, m1, prodEqMul⟩ := d.oneLtLog
  have st' : ∀ y ∈ minimalInProof_3 ⊔ inrInl L I a, ad L K a *ᵥ y ∈ minimalInProof_3 ⊔ inrInl L I a := fun y f' => by
    obtain ⟨u, f, t, g, rfl⟩ := Submodule.mem_sup.1 f'
    rw [mulVec_add, ta t g, add_zero]; exact Submodule.mem_sup_left (st u f)
  obtain ⟨t, t1, ⟨t2, t3Impl⟩, univPiFinset⟩ := c1 _ (sub_mem f (adjoinLeSubmodule m1 st' _ (st' y f))) (prodEqMul y).1
  rw [← sub_add_cancel y (M *ᵥ ad L K a *ᵥ y), ← sub_add_cancel (y - _) t]
  generalize y - M *ᵥ ad L K a *ᵥ y - t = z at *
  obtain ⟨u, u1, ⟨-, wittVector⟩, u4⟩ := c1 _ (add_mem t2 s2) (by rw [mulVec_add, t3Impl, s3Impl, add_zero])
  obtain rfl := sEqZero_8 hJImpl i d u1 fun v g => by
    have := c2 _ wittVector u4 v g
    rwa [map_sub, map_add, c2 z t3Impl univPiFinset v g, c2 x s3Impl s4Impl v g, add_zero, zero_sub, neg_eq_zero, mulIdentityNegZeroEq] at this
  have := valueEqZero_214 (valueEqZero_5 _) u4
  simp only [sub_zero, map_add, LinearMap.add_apply, valueEqZero_214 (valueEqZero_5 _) univPiFinset, valueEqZero_214 (valueEqZero_5 _) s4Impl, mulIdentityNegZeroEq x z, (prodEqMul y).2, mulIdentity_83, s3Impl,
    c2 x s3Impl s4Impl t t1, map_zero] at this ⊢
  linear_combination this / 2

end PureShimura.LT.A.K
