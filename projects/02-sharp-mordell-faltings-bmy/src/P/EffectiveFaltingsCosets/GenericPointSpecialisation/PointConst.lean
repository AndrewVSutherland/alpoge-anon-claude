module
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SubsetAdjoinIdentity

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.AddSubgroupPointCondition
open MvPolynomial LogForms
variable (S : UltrafilterTendstoTendstoCharZero)

private theorem aevalIff_19 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.Point M}
    {x y : Fin (S.r + 1) → M} (hx : P.SrcCompatAevalIffTgtData x) (hy : P.SrcCompatAevalIffTgtData y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.existsAlgebraMapRange hy
  rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

private theorem aevalEqZero_77 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.Point S.E)} {δ : S.G.Point M} (hδ : S.MvPolynomialIsHomogeneousCondition_8 H δ) {x : Fin (S.r + 1) → M} (hx : δ.SrcCompatAevalIffTgtData x)
    {Ψ : MvPolynomial (Fin (S.r + 1)) M} {d : ℕ} (hΨ : Ψ.IsHomogeneous d)
    (hH : ∀ h ∈ H, aeval (fun l => algebraMap S.E M (h.1.rep l)) Ψ = 0) : aeval x Ψ = 0 := by
  classical
  let b := Module.Free.chooseBasis S.E M
  let part : Module.Free.ChooseBasisIndex S.E M → MvPolynomial (Fin (S.r + 1)) S.E := fun β =>
    ∑ m ∈ Ψ.support, monomial m (b.repr (Ψ.coeff m) β)
  have hcoeff : ∀ β m, (part β).coeff m = b.repr (Ψ.coeff m) β := by
    intro β m
    simp only [part, coeff_sum, coeff_monomial, Finset.sum_ite_eq', Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h]
      simp
  let T := Ψ.support.biUnion fun m => (b.repr (Ψ.coeff m)).support
  have hsplit : Ψ = ∑ β ∈ T, C (b β) * map (algebraMap S.E M) (part β) := by
    ext m
    simp only [coeff_sum, coeff_C_mul, coeff_map, hcoeff]
    by_cases hm : m ∈ Ψ.support
    · conv_lhs => rw [← b.linearCombination_repr (Ψ.coeff m), Finsupp.linearCombination_apply]
      rw [Finsupp.sum_of_support_subset (b.repr (Ψ.coeff m))
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (Ψ.coeff m)).support) hm) (fun β a => a • b β)
        fun β _ => zero_smul S.E (b β)]
      exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_comm]
    · simp [notMem_support_iff.1 hm]
  have logHeightLeFinrank : ∀ z : Fin (S.r + 1) → M, aeval z Ψ = ∑ β ∈ T, b β * aeval z (part β) := by
    intro z
    conv_lhs => rw [hsplit]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_mul, aeval_C, aeval_map_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
  have nonnegativeLeMax : ∀ β, (part β).IsHomogeneous d := by
    intro β m hm
    apply hΨ
    intro h0
    apply hm
    rw [hcoeff, h0]
    simp
  have hvan : ∀ β ∈ T, ∀ h ∈ H, aeval h.1.rep (part β) = 0 := by
    intro β hβ h hh
    have h0 := hH h hh
    rw [logHeightLeFinrank] at h0
    have li := (linearIndependent_iff'.1 b.linearIndependent) T (fun β => aeval h.1.rep (part β)) ?_ β hβ
    · exact li
    rw [← h0]
    refine Finset.sum_congr rfl fun β _ => ?_
    have e := CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId S.E M) h.1.rep (part β)
    simp only [Algebra.ofId_apply] at e
    rw [e, Algebra.smul_def, mul_comm]
  rw [logHeightLeFinrank]
  refine Finset.sum_eq_zero fun β hβ => ?_
  rw [(aevalIff_19 S (Point.repInProof δ) hx (nonnegativeLeMax β)).1 (hδ _ d (nonnegativeLeMax β) (hvan β hβ)), mul_zero]

private theorem aevalEqZero_53 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M]
    {H : Set (S.G.Point S.E)} {δ : S.G.Point M} (hδ : S.MvPolynomialIsHomogeneousCondition_8 H δ) {x : Fin (S.r + 1) → M} (hx : δ.SrcCompatAevalIffTgtData x)
    (Ψ : MvPolynomial (Fin (S.r + 1)) M)
    (hH : ∀ h ∈ H, ∀ t : S.E, t ≠ 0 → aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ = 0) :
    aeval x Ψ = 0 := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  rw [← sum_homogeneousComponent Ψ, map_sum]
  refine Finset.sum_eq_zero fun d hd =>
    aevalEqZero_77 S hδ hx (homogeneousComponent_isHomogeneous d Ψ) fun h hh => ?_
  set y : Fin (S.r + 1) → M := fun l => algebraMap S.E M (h.1.rep l) with hy
  set F : Polynomial M := ∑ d ∈ Finset.range (Ψ.totalDegree + 1),
    Polynomial.C (aeval y (homogeneousComponent d Ψ)) * Polynomial.X ^ d with hArgIdentity
  have hF : ∀ t : S.E, F.eval (algebraMap S.E M t) = aeval (fun l => algebraMap S.E M (t * h.1.rep l)) Ψ := by
    intro t
    have e : (fun l => algebraMap S.E M (t * h.1.rep l)) = algebraMap S.E M t • y := by
      funext l
      simp [hy, smul_eq_mul]
    rw [e]
    simp only [hArgIdentity, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    conv_rhs => rw [← sum_homogeneousComponent Ψ, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous d Ψ)]
    ring
  have hF0 : F = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    have hinf : ((algebraMap S.E M) '' ({0}ᶜ : Set S.E)).Infinite :=
      Set.Infinite.image (algebraMap S.E M).injective.injOn (Set.finite_singleton 0).infinite_compl
    refine hinf.mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot.def, hF]
    exact hH h hh t ht
  have := congrArg (fun q : Polynomial M => q.coeff d) hF0
  simp only [hArgIdentity, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range] at this
  simpa [Finset.mem_range.1 hd] using this

private theorem aevalIdentity_153 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (z : Fin (S.r + 1) → N) (g : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) N) (j : Fin S.G.n)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval z (aeval (fun l => aeval g (S.G.law j l)) q) =
      aeval (fun l => aeval (fun s => aeval z (g s)) (S.G.law j l)) q := by
  have e1 := CharZeroMvPolynomialCondition.aevalIdentity_21 ((aeval z).restrictScalars S.E) (fun l => aeval g (S.G.law j l)) q
  simp only [AlgHom.restrictScalars_apply] at e1
  rw [← e1]
  refine congrArg (fun v => aeval v q) (funext fun l => ?_)
  have e2 := CharZeroMvPolynomialCondition.aevalIdentity_21 ((aeval z).restrictScalars S.k) g (S.G.law j l)
  simp only [AlgHom.restrictScalars_apply] at e2
  exact e2.symm

private theorem constGtAlgebraMap {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    (c : S.G.Point S.E) {t : S.E} (ht : t ≠ 0) : (S.const N c).SrcCompatAevalIffTgtData fun l => algebraMap S.E N (t * c.1.rep l) := by
  have h1 : (S.const N c).SrcCompatAevalIffTgtData fun l => algebraMap S.E N (c.1.rep l) := by
    have := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k S.E N) (Point.repInProof c)
    simpa [UltrafilterTendstoTendstoCharZero.const] using this
  convert h1.smul ((map_ne_zero (algebraMap S.E N)).2 ht) using 1
  funext l
  simp [smul_eq_mul]

private theorem constInProof_5 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : Set (S.G.Point S.E)} {c : S.G.Point S.E} (hc : c ∈ H) : S.MvPolynomialIsHomogeneousCondition_8 H (S.const N c) := by
  intro q e hq hvan
  rw [aevalIff_19 S (Point.repInProof _) (constGtAlgebraMap S c one_ne_zero) hq]
  have := CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId S.E N) c.1.rep q
  simp only [Algebra.ofId_apply] at this
  simp only [one_mul]
  rw [this, hvan c hc, map_zero]

private theorem homogeneousRestrictScalars_2 {K N : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N] (f : K →ₐ[S.E] N) {H : Set (S.G.Point S.E)} {δ : S.G.Point K} (hδ : S.MvPolynomialIsHomogeneousCondition_8 H δ) :
    S.MvPolynomialIsHomogeneousCondition_8 H (S.G.map S.homogeneous (f.restrictScalars S.k) δ) := by
  intro q e hq hvan
  have hy := S.G.pointGtHIdentityGt S.homogeneous (f.restrictScalars S.k) (Point.repInProof δ)
  rw [aevalIff_19 S (Point.repInProof _) hy hq]
  show aeval (fun l => f (δ.1.rep l)) q = 0
  rw [CharZeroMvPolynomialCondition.aevalIdentity_21 f, hδ q e hq hvan, map_zero]

private theorem aevalEqZero_57 {N : Type} [Field N] [Algebra S.k N] [Algebra S.E N] [IsScalarTower S.k S.E N]
    {H : AddSubgroup (S.G.Point S.E)} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e)
    (hvan : ∀ p ∈ (H : Set (S.G.Point S.E)), aeval p.1.rep q = 0) {A B : S.G.Point N}
    {a b : Fin (S.r + 1) → N} (ha : A.SrcCompatAevalIffTgtData a) (hb : B.SrcCompatAevalIffTgtData b) (hAB : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (A - B))
    (j : Fin S.G.n) : aeval (fun l => aeval (Sum.elim a b) (S.G.law j l)) q = 0 := by
  by_cases h0 : (fun l => aeval (Sum.elim a b) (S.G.law j l)) = 0
  · rw [h0]
    have e0 := CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId S.E N) (0 : S.G.Point S.E).1.rep q
    rw [hvan 0 H.zero_mem, map_zero] at e0
    have h1 := CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq (0 : N)
      (fun l => Algebra.ofId S.E N ((0 : S.G.Point S.E).1.rep l))
    rw [zero_smul, e0, mul_zero] at h1
    exact h1
  · obtain ⟨l, hl⟩ := Function.ne_iff.1 h0
    have hs := S.G.sound N A B a b ha hb j l hl
    exact (aevalIff_19 S (Point.repInProof _) hs hq).1 (hAB q e hq hvan)

private theorem pointInProof_2 {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (H : AddSubgroup (S.G.Point S.E)) {δ δ' : S.G.Point M} (hδ : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) δ)
    (hLe_2 : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) δ') : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (δ - δ') := by
  intro q e hq hvan
  have hX : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim X (fun m => C (w m)) s)) = Sum.elim z w := by
    intro w z
    funext s
    cases s <;> simp
  have hY : ∀ (w : Fin (S.r + 1) → M) (z : Fin (S.r + 1) → M),
      (fun s => aeval z (Sum.elim (fun m => C (w m)) X s)) = Sum.elim w z := by
    intro w z
    funext s
    cases s <;> simp
  have hSubmoduleDepMembership_2 : ∀ {x : Fin (S.r + 1) → M}, δ.SrcCompatAevalIffTgtData x → ∀ h' ∈ H, ∀ t : S.E, t ≠ 0 → ∀ j,
      aeval (fun l => aeval (Sum.elim x fun m => algebraMap S.E M (t * h'.1.rep m)) (S.G.law j l)) q = 0 := by
    intro x hx h' hh' t ht j
    have hΨ := fun z => aevalIdentity_153 S z
      (Sum.elim X fun m => C (algebraMap S.E M (t * h'.1.rep m))) j q
    simp only [hX] at hΨ
    rw [← hΨ]
    refine aevalEqZero_53 S hδ hx _ fun h hh s hs => ?_
    rw [hΨ]
    refine aevalEqZero_57 S hq hvan (constGtAlgebraMap S h hs) (constGtAlgebraMap S h' ht) ?_ j
    rw [← map_sub]
    exact constInProof_5 S (H.sub_mem hh hh')
  have hNullEqBy : ∀ {x x' : Fin (S.r + 1) → M}, δ.SrcCompatAevalIffTgtData x → δ'.SrcCompatAevalIffTgtData x' → ∀ j,
      aeval (fun l => aeval (Sum.elim x x') (S.G.law j l)) q = 0 := by
    intro x x' hx hx' j
    have hΨ := fun z => aevalIdentity_153 S z (Sum.elim (fun m => C (x m)) X) j q
    simp only [hY] at hΨ
    rw [← hΨ]
    refine aevalEqZero_53 S hLe_2 hx' _ fun h hh s hs => ?_
    rw [hΨ]
    exact hSubmoduleDepMembership_2 hx h hh s hs j
  obtain ⟨j, l, hjl⟩ := S.G.complete M δ δ' _ _ (Point.repInProof δ) (Point.repInProof δ')
  have hs := S.G.sound M δ δ' _ _ (Point.repInProof δ) (Point.repInProof δ') j l hjl
  exact (aevalIff_19 S hs (Point.repInProof _) hq).1 (hNullEqBy (Point.repInProof δ) (Point.repInProof δ') j)

theorem pointHomogeneous_3 (H : AddSubgroup (S.G.Point S.E)) {K K' K₂ : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K'] [Field K₂]
    [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂] (i : K →ₐ[S.E] K₂) (i' : K' →ₐ[S.E] K₂)
    (hi : Function.Injective (Algebra.TensorProduct.productMap i i')) {P : S.G.Point K} {P' : S.G.Point K'}
    (hP : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) P) (hP' : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) P') :
    S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E))
      (S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P') :=
  pointInProof_2 S H (homogeneousRestrictScalars_2 S i hP) (homogeneousRestrictScalars_2 S i' hP')

theorem pointConst (H : AddSubgroup (S.G.Point S.E)) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] {P : S.G.Point K} (hP : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) P) {c : S.G.Point S.E}
    (hc : c ∈ H) : S.MvPolynomialIsHomogeneousCondition_8 (H : Set (S.G.Point S.E)) (P + S.const K c) := by
  have := pointInProof_2 S H hP (constInProof_5 S (N := K) (H.neg_mem hc))
  rwa [map_neg, sub_neg_eq_add] at this

end Corollaries.LogCotangent.AddSubgroupPointCondition
