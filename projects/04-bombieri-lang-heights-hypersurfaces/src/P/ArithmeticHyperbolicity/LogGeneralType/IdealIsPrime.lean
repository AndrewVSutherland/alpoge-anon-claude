import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition

noncomputable section

open MvPolynomial Arithmetic.V.SchemeSetting

namespace Arithmetic.Hyperbolic.Decompose'EqInfiniteUnionTheory

variable {F : Type} [Field F] {M : ℕ}

theorem aevalEqAlgebraMap_2 {L : Type} [CommRing L] [Algebra F L]
    {φ : MvPolynomial (Fin (M + 1)) F} {d : ℕ} (hφ : φ.IsHomogeneous d) (c : L)
    (v : Fin (M + 1) → L) : aeval (c • v) φ = c ^ d * aeval v φ := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hdegImpl : ∑ i ∈ s.support, s i = d := by
    have := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdegImpl]
  ring

theorem aevalIff_61 [Infinite F] (p : MvPolynomial (Fin (M + 1)) F)
    (v : Fin (M + 1) → F) :
    (∀ c : F, aeval (c • v) p = 0) ↔ ∀ d, aeval v (homogeneousComponent d p) = 0 := by
  have hsum : ∀ c : F, aeval (c • v) p = ∑ d ∈ Finset.range (p.totalDegree + 1),
      c ^ d * aeval v (homogeneousComponent d p) := by
    intro c
    conv_lhs => rw [← sum_homogeneousComponent p]
    rw [map_sum]
    exact Finset.sum_congr rfl fun d _ =>
      aevalEqAlgebraMap_2 (homogeneousComponent_isHomogeneous d p) c v
  constructor
  · intro h d
    set q : Polynomial F := ∑ e ∈ Finset.range (p.totalDegree + 1),
      Polynomial.C (aeval v (homogeneousComponent e p)) * Polynomial.X ^ e with circleMapInProof_6
    have hq : q = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot
      have : {x | q.IsRoot x} = Set.univ := by
        ext c
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Polynomial.IsRoot, circleMapInProof_6,
          Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        rw [← h c, hsum c]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [this]
      exact Set.infinite_univ
    by_cases hd : d < p.totalDegree + 1
    · have := congrArg (fun q => Polynomial.coeff q d) hq
      simpa [circleMapInProof_6, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hd] using this
    · rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]
  · intro h c
    rw [hsum c]
    exact Finset.sum_eq_zero fun d _ => by rw [h d, mul_zero]

def idealMvPolynomial_20 (Q : Set (Projectivization F (Fin (M + 1) → F))) :
    Ideal (MvPolynomial (Fin (M + 1)) F) :=
  ⨅ x ∈ Q, ⨅ c : F, RingHom.ker (aeval (c • x.rep) : MvPolynomial (Fin (M + 1)) F →ₐ[F] F)

theorem aevalIff_66 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {p : MvPolynomial (Fin (M + 1)) F} :
    p ∈ idealMvPolynomial_20 Q ↔ ∀ x ∈ Q, ∀ c : F, aeval (c • x.rep) p = 0 := by
  simp [idealMvPolynomial_20, Submodule.mem_iInf, RingHom.mem_ker]

theorem aevalIff_77 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e) :
    g ∈ idealMvPolynomial_20 Q ↔ ∀ x ∈ Q, aeval x.rep g = 0 := by
  rw [aevalIff_66]
  refine ⟨fun h x hx => by simpa using h x hx 1, fun h x hx c => ?_⟩
  rw [aevalEqAlgebraMap_2 hg, h x hx, mul_zero]

theorem homogeneousComponentMembership_2 [Infinite F]
    {Q : Set (Projectivization F (Fin (M + 1) → F))} {p : MvPolynomial (Fin (M + 1)) F}
    (hp : p ∈ idealMvPolynomial_20 Q) (d : ℕ) : homogeneousComponent d p ∈ idealMvPolynomial_20 Q := by
  rw [aevalIff_77 (homogeneousComponent_isHomogeneous d p)]
  exact fun x hx => (aevalIff_61 p x.rep).1 (aevalIff_66.1 hp x hx) d

theorem aevalIffLe {Q Q' : Set (Projectivization F (Fin (M + 1) → F))} (h : Q' ⊆ Q) :
    idealMvPolynomial_20 Q ≤ idealMvPolynomial_20 Q' := fun _ hp =>
  aevalIff_66.2 fun x hx c => aevalIff_66.1 hp x (h hx) c

theorem infiniteInProof_4 {P : Set (Projectivization F (Fin (M + 1) → F))}
    (hP : P.Infinite) : Infinite F := by
  by_contra hF
  rw [not_infinite_iff_finite] at hF
  have : Finite (Projectivization F (Fin (M + 1) → F)) :=
    Finite.of_injective (fun x => x.rep) fun x y h => by
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero :=
          (Projectivization.mk_eq_mk_iff' F _ _ _ _).2 ⟨1, by rw [one_smul]; exact h.symm⟩
        _ = y := Projectivization.mk_rep y
  exact hP (Set.toFinite P)

theorem indepNotMem (P : Set (Projectivization F (Fin (M + 1) → F))) (hP : P.Infinite) :
    ∃ Q ⊆ P, Q.Infinite ∧ ∀ Q' ⊆ Q, Q'.Infinite → idealMvPolynomial_20 Q' = idealMvPolynomial_20 Q := by
  have hN : IsNoetherianRing (MvPolynomial (Fin (M + 1)) F) := inferInstance
  obtain ⟨J, ⟨Q, hQP, hQ, rfl⟩, hmax⟩ := set_has_maximal_iff_noetherian.2 hN
    {J | ∃ Q ⊆ P, Q.Infinite ∧ J = idealMvPolynomial_20 Q} ⟨_, P, subset_rfl, hP, rfl⟩
  refine ⟨Q, hQP, hQ, fun Q' hQ' hinf => ?_⟩
  by_contra hNeInProof
  exact hmax _ ⟨Q', hQ'.trans hQP, hinf, rfl⟩ (lt_of_le_of_ne (aevalIffLe hQ') (Ne.symm hNeInProof))

theorem aevalEqZero_164 {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hmax : ∀ Q' ⊆ Q, Q'.Infinite → idealMvPolynomial_20 Q' = idealMvPolynomial_20 Q)
    {g : MvPolynomial (Fin (M + 1)) F} {e : ℕ} (hg : g.IsHomogeneous e)
    (h : {x ∈ Q | aeval x.rep g = 0}.Infinite) : ∀ x ∈ Q, aeval x.rep g = 0 := by
  have hmem : g ∈ idealMvPolynomial_20 {x ∈ Q | aeval x.rep g = 0} :=
    (aevalIff_77 hg).2 fun _ hx => hx.2
  rw [hmax _ (Set.sep_subset _ _) h] at hmem
  exact (aevalIff_77 hg).1 hmem

attribute [local instance] MvPolynomial.gradedAlgebra in
theorem isPrimeInProof_18 [Infinite F] {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hQ : Q.Infinite) (hmax : ∀ Q' ⊆ Q, Q'.Infinite → idealMvPolynomial_20 Q' = idealMvPolynomial_20 Q) :
    (idealMvPolynomial_20 Q).IsPrime := by
  have hhom : (idealMvPolynomial_20 Q).IsHomogeneous (homogeneousSubmodule (Fin (M + 1)) F) := by
    intro i r hr
    rw [← DirectSum.Decomposition.decompose'_eq, decomposition.decompose'_apply]
    exact homogeneousComponentMembership_2 hr i
  refine hhom.isPrime_of_homogeneous_mem_or_mem ?_ ?_
  · intro htop
    obtain ⟨x, hx⟩ := hQ.nonempty
    have h1 : (1 : MvPolynomial (Fin (M + 1)) F) ∈ idealMvPolynomial_20 Q := htop ▸ Submodule.mem_top
    simpa using (aevalIff_77 (isHomogeneous_one _ _)).1 h1 x hx
  · rintro a b ⟨d₁, ha⟩ ⟨d₂, hb⟩ hab
    rw [mem_homogeneousSubmodule] at ha hb
    have hvImpl := (aevalIff_77 (ha.mul hb)).1 hab
    rw [aevalIff_77 ha, aevalIff_77 hb]
    by_cases hA : {x ∈ Q | aeval x.rep a = 0}.Infinite
    · exact Or.inl (aevalEqZero_164 hmax ha hA)
    · refine Or.inr (aevalEqZero_164 hmax hb ?_)
      have hcov : Q ⊆ {x ∈ Q | aeval x.rep a = 0} ∪ {x ∈ Q | aeval x.rep b = 0} := by
        intro x hx
        have h := hvImpl x hx
        rw [map_mul, mul_eq_zero] at h
        rcases h with h | h
        exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]
      exact (Set.infinite_union.1 (hQ.mono hcov)).resolve_left hA

def evalDistinct_2 (q : Polynomial F) (i b : Fin (M + 1)) : MvPolynomial (Fin (M + 1)) F :=
  ∑ k ∈ Finset.range (q.natDegree + 1), C (q.coeff k) * X i ^ k * X b ^ (q.natDegree - k)

theorem evalDistinctIsHomogeneous_2 (q : Polynomial F) (i b : Fin (M + 1)) :
    (evalDistinct_2 q i b).IsHomogeneous q.natDegree := by
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : k + (q.natDegree - k) = q.natDegree := by
    rw [Finset.mem_range] at hk
    omega
  have := ((isHomogeneous_C _ (q.coeff k)).mul ((isHomogeneous_X F i).pow k)).mul
    ((isHomogeneous_X F b).pow (q.natDegree - k))
  convert this using 1
  simp only [zero_add, one_mul]
  omega

theorem aevalEqAlgebraMap_5 {L : Type} [Field L] [Algebra F L] (q : Polynomial F) (i b : Fin (M + 1))
    (v : Fin (M + 1) → L) (hb : v b ≠ 0) :
    aeval v (evalDistinct_2 q i b) = v b ^ q.natDegree * Polynomial.aeval (v i / v b) q := by
  rw [evalDistinct_2, map_sum, Polynomial.aeval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k ≤ q.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨m, hm⟩ : ∃ m, q.natDegree = k + m := ⟨_, (Nat.add_sub_cancel' hk').symm⟩
  rw [hm, Nat.add_sub_cancel_left]
  simp only [map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def, div_pow]
  field_simp
  ring

theorem aevalEqAlgebraMap_7 (V : ProjVariety F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    aeval V.coordImpl p = algebraMap _ V.FracFieldInProof (Ideal.Quotient.mk V.ideal p) := by
  have : (aeval V.coordImpl : MvPolynomial (Fin (V.M + 1)) F →ₐ[F] V.FracFieldInProof) =
      (IsScalarTower.toAlgHom F (MvPolynomial (Fin (V.M + 1)) F ⧸ V.ideal) V.FracFieldInProof).comp
        (Ideal.Quotient.mkₐ F V.ideal) := by
    ext i
    simp [ProjVariety.coordImpl]
  rw [this]
  rfl

theorem idealIffAeval (V : ProjVariety F) (p : MvPolynomial (Fin (V.M + 1)) F) :
    p ∈ V.ideal ↔ aeval V.coordImpl p = 0 := by
  rw [aevalEqAlgebraMap_7, IsFractionRing.to_map_eq_zero_iff, Ideal.Quotient.eq_zero_iff_mem]

abbrev idealIsPrime_6 (Q : Set (Projectivization F (Fin (M + 1) → F))) (hp : (idealMvPolynomial_20 Q).IsPrime)
    (hh : ∀ p ∈ idealMvPolynomial_20 Q, ∀ d, homogeneousComponent d p ∈ idealMvPolynomial_20 Q) (b : Fin (M + 1))
    (hb : X b ∉ idealMvPolynomial_20 Q) : ProjVariety F where
  M := M
  ideal := idealMvPolynomial_20 Q
  isPrime := hp
  homogeneous := hh
  relevant := ⟨b, hb⟩

theorem functionFieldInProof_13 (V : ProjVariety F) : V.functionFieldInProof.FG := by
  have hfin : {y | ∃ i j, X j ∉ V.ideal ∧ y = V.coordImpl i / V.coordImpl j}.Finite :=
    (Set.finite_range fun ijImpl : Fin (V.M + 1) × Fin (V.M + 1) => V.coordImpl ijImpl.1 / V.coordImpl ijImpl.2).subset
      fun _ ⟨i, j, _, hy⟩ => ⟨(i, j), hy.symm⟩
  exact ⟨hfin.toFinset, by rw [Set.Finite.coe_toFinset]; rfl⟩

theorem existsHasTrdegIntermediateField (V : ProjVariety F) : ∃ n, HasTrdeg F V.functionFieldInProof n ∧
    (n = 0 → Algebra.IsAlgebraic F V.functionFieldInProof) := by
  have : Algebra.EssFiniteType F V.functionFieldInProof :=
    IntermediateField.essFiniteType_iff.2 (functionFieldInProof_13 V)
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis F V.functionFieldInProof
  refine ⟨s.card, ⟨_, hs.comp_equiv s.equivFin.symm⟩, fun h0 => ?_⟩
  have : IsEmpty s := Finset.isEmpty_coe_sort.2 (Finset.card_eq_zero.1 h0)
  exact hs.isEmpty_iff_isAlgebraic.1 this

theorem coordNot {Q : Set (Projectivization F (Fin (M + 1) → F))}
    (hp : (idealMvPolynomial_20 Q).IsPrime) (hh : ∀ p ∈ idealMvPolynomial_20 Q, ∀ d, homogeneousComponent d p ∈ idealMvPolynomial_20 Q)
    (b : Fin (M + 1)) (hb : X b ∉ idealMvPolynomial_20 Q) (hRepEqZero : {x ∈ Q | x.rep b = 0}.Finite)
    (halg : Algebra.IsAlgebraic F (idealIsPrime_6 Q hp hh b hb).functionFieldInProof) : Q.Finite := by
  classical
  have hcb : (idealIsPrime_6 Q hp hh b hb).coordImpl b ≠ 0 := by
    simpa using (idealIffAeval (idealIsPrime_6 Q hp hh b hb) (X b)).not.1 hb
  let r : Fin (M + 1) → (idealIsPrime_6 Q hp hh b hb).functionFieldInProof := fun i =>
    ⟨(idealIsPrime_6 Q hp hh b hb).coordImpl i / (idealIsPrime_6 Q hp hh b hb).coordImpl b,
      IntermediateField.subset_adjoin _ _ ⟨i, b, hb, rfl⟩⟩
  choose q hq0Impl hqr using fun i => halg.isAlgebraic (r i)
  have hG : ∀ i, evalDistinct_2 (q i) i b ∈ idealMvPolynomial_20 Q := by
    intro i
    have h := congrArg (IntermediateField.val (idealIsPrime_6 Q hp hh b hb).functionFieldInProof) (hqr i)
    rw [← Polynomial.aeval_algHom_apply, map_zero] at h
    refine (idealIffAeval (idealIsPrime_6 Q hp hh b hb) (evalDistinct_2 (q i) i b)).2 ?_
    rw [aevalEqAlgebraMap_5 _ _ _ _ hcb]
    exact mul_eq_zero_of_right _ h
  have oneLeExpExp : ∀ x ∈ Q, x.rep b ≠ 0 → ∀ i, x.rep i / x.rep b ∈ (q i).roots.toFinset := by
    intro x hx hxb i
    have h := (aevalIff_77 (evalDistinctIsHomogeneous_2 _ _ _)).1 (hG i) x hx
    rw [aevalEqAlgebraMap_5 _ _ _ _ hxb, mul_eq_zero] at h
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq0Impl i), Polynomial.IsRoot,
      ← Polynomial.coe_aeval_eq_eval]
    exact h.resolve_left (pow_ne_zero _ hxb)
  have hsub : {x ∈ Q | x.rep b ≠ 0}.Finite := by
    refine Set.Finite.of_finite_image (f := fun x i => x.rep i / x.rep b) ?_ ?_
    · refine (Set.Finite.pi (t := fun i => ((q i).roots.toFinset : Set F))
        fun i => Finset.finite_toSet _).subset ?_
      rintro _ ⟨x, ⟨hx, hxb⟩, rfl⟩ i _
      exact oneLeExpExp x hx hxb i
    · rintro x ⟨_, hxb⟩ y ⟨_, hyb⟩ hxy
      calc x = Projectivization.mk F x.rep x.rep_nonzero := (Projectivization.mk_rep x).symm
        _ = Projectivization.mk F y.rep y.rep_nonzero := by
          refine (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
            ⟨x.rep b / y.rep b, funext fun i => ?_⟩
          have h := congrFun hxy i
          simp only at h
          rw [div_eq_div_iff hxb hyb] at h
          rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hyb]
          linear_combination -h
        _ = y := Projectivization.mk_rep y
  refine (hRepEqZero.union hsub).subset fun x hx => ?_
  by_cases h : x.rep b = 0
  exacts [Or.inl ⟨hx, h⟩, Or.inr ⟨hx, h⟩]

end Arithmetic.Hyperbolic.Decompose'EqInfiniteUnionTheory

namespace Arithmetic.Hyperbolic

open Decompose'EqInfiniteUnionTheory

theorem infiniteRep : ProjectivizationInfiniteCondition := by
  intro F _ M P hP
  have := infiniteInProof_4 hP
  obtain ⟨Q, hQP, hQ, hmax⟩ := indepNotMem P hP
  obtain ⟨x₀, hx₀⟩ := hQ.nonempty
  obtain ⟨b, hb⟩ : ∃ b, x₀.rep b ≠ 0 := by
    simpa using Function.ne_iff.1 x₀.rep_nonzero
  have eqnsInProof_3 : X b ∉ idealMvPolynomial_20 Q := fun h => hb (by
    simpa using (aevalIff_77 (isHomogeneous_X F b)).1 h x₀ hx₀)
  have hp := isPrimeInProof_18 hQ hmax
  have hh : ∀ p ∈ idealMvPolynomial_20 Q, ∀ d, homogeneousComponent d p ∈ idealMvPolynomial_20 Q :=
    fun _ hp d => homogeneousComponentMembership_2 hp d
  have hRepEqZero : {x ∈ Q | x.rep b = 0}.Finite := by
    by_contra hinf
    refine eqnsInProof_3 ((aevalIff_77 (isHomogeneous_X F b)).2 ?_)
    exact aevalEqZero_164 hmax (isHomogeneous_X F b) (by simpa using hinf)
  obtain ⟨n, htrImpl, h0⟩ := existsHasTrdegIntermediateField (idealIsPrime_6 Q hp hh b eqnsInProof_3)
  refine ⟨idealIsPrime_6 Q hp hh b eqnsInProof_3, rfl, n, Q,
    Nat.pos_of_ne_zero fun hn => hQ (coordNot hp hh b eqnsInProof_3 hRepEqZero (h0 hn)), htrImpl, hQP,
    fun g e hg => ⟨?_, aevalEqZero_164 hmax hg, hQ⟩⟩
  change _ ↔ rename (fun i : Fin (M + 1) => i) g ∈ idealMvPolynomial_20 Q
  rw [show (fun i : Fin (M + 1) => i) = id from rfl, rename_id, AlgHom.id_apply]
  exact (aevalIff_77 hg).symm

end Arithmetic.Hyperbolic
