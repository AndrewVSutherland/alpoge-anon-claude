import P.CurvesOverFunctionFields.RepartitionDuality.ArithmeticPointsCondition

noncomputable section

namespace Arithmetic.FunctionFieldCurves.PointsImpl.CoeMrangeFiniteDimensionalToTheory

open Module IntermediateField Polynomial Arithmetic.FunctionFieldCurves

theorem isAlgebraicInProof_30 {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    (Ψ : K[X]) (h0 : Ψ ≠ 0) (hc : ∀ m, IsAlgebraic R (Ψ.coeff m)) {x : K} (hx : Ψ.eval x = 0) :
    IsAlgebraic R x := by
  let B := Algebra.adjoin R (Set.range Ψ.coeff)
  have : Algebra.IsAlgebraic R B := (Subalgebra.isAlgebraic_iff B).mp
    (Algebra.isAlgebraic_adjoin_iff.mpr (by rintro _ ⟨m, rfl⟩; exact hc m))
  obtain ⟨matrixMvPolynomial_41, algebraMapInProof_171⟩ := (mem_lifts (f := algebraMap B K) Ψ).mp ((lifts_iff_coeff_lifts Ψ).mpr
    fun m => ⟨⟨_, Algebra.subset_adjoin ⟨m, rfl⟩⟩, rfl⟩)
  have hB : IsAlgebraic B x := ⟨matrixMvPolynomial_41, fun h => h0 (by rw [← algebraMapInProof_171, h, Polynomial.map_zero]), by
    rw [aeval_def, ← eval_map, algebraMapInProof_171, hx]⟩
  exact hB.restrictScalars R

def intermediateFieldInProof_61 (k R K : Type) [Field k] [CommRing R] [IsDomain R] [Field K] [Algebra k K] [Algebra R K]
    (hk : ∀ c : k, IsAlgebraic R (algebraMap k K c)) : IntermediateField k K where
  carrier := {x | IsAlgebraic R x}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' := hk
  inv_mem' _ ha := ha.inv

theorem eval₂_mem {A K : Type} [CommRing A] [Field K] (S : Subfield K) (f : A →+* K)
    (hf : ∀ a, f a ∈ S) {x : K} (hx : x ∈ S) (P : A[X]) : P.eval₂ f x ∈ S := by
  rw [eval₂_eq_sum_range]
  exact S.sum_mem fun k _ => S.mul_mem (hf _) (S.pow_mem hx _)

variable {Ω F : Type} [Field Ω] [Field F] [Algebra ℂ Ω] [Algebra Ω F]

def logBound_229 (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F) :
    logBound_13 Ω F →+* existsMvPolynomialAeval_3 Ω F :=
  ((algebraMap Ω F).comp (algebraMap (logBound_13 Ω F) Ω)).codRestrict (existsMvPolynomialAeval_3 Ω F) hU

theorem mvPolynomialIdentity_91 (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F) {t₀ : F}
    (ht₀ : t₀ ∈ existsMvPolynomialAeval_3 Ω F) (P : Polynomial (logBound_13 Ω F)) :
    ((P.eval₂ (logBound_229 hU) ⟨t₀, ht₀⟩ : existsMvPolynomialAeval_3 Ω F) : F) = aeval t₀ (P.map (algebraMap (logBound_13 Ω F) Ω)) := by
  rw [aeval_def, eval₂_map]
  exact Polynomial.hom_eval₂ P (logBound_229 hU) (existsMvPolynomialAeval_3 Ω F).subtype _

theorem pEqZero_25 (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F) {t₀ : F}
    (ht₀ : t₀ ∈ existsMvPolynomialAeval_3 Ω F) (htrImpl : Transcendental Ω t₀) {K : Type} [Field K]
    (q : existsMvPolynomialAeval_3 Ω F →+* K) (iR : logBound_13 Ω F →+* K) (hq : q.comp (logBound_229 hU) = iR)
    (P : Polynomial (logBound_13 Ω F)) (h : P.eval₂ iR (q ⟨t₀, ht₀⟩) = 0) : P = 0 := by
  rw [← hq, ← Polynomial.hom_eval₂, map_eq_zero_iff q q.injective] at h
  have h' : aeval t₀ (P.map (algebraMap (logBound_13 Ω F) Ω)) = 0 := by
    rw [← mvPolynomialIdentity_91 hU ht₀, h]; rfl
  exact Polynomial.map_injective _ (algebraMap (logBound_13 Ω F) Ω).injective
    (by rw [transcendental_iff.mp htrImpl _ h', Polynomial.map_zero])

theorem linearIndependentGt_29 (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ existsMvPolynomialAeval_3 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ logBound_13 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ existsMvPolynomialAeval_3 Ω F) {ι : Type} [Fintype ι] (u : ι → existsMvPolynomialAeval_3 Ω F)
    (hH : ∀ P : ι → Polynomial (logBound_13 Ω F),
      ∑ j, (P j).eval₂ (logBound_229 hU) ⟨t₀, ht₀⟩ * u j = 0 → ∀ j, P j = 0) :
    LinearIndependent Ω⟮t₀⟯ fun j => (u j : F) := by
  classical
  have key : ∀ Q : ι → Polynomial Ω, ∑ j, aeval t₀ (Q j) * (u j : F) = 0 → ∀ j, Q j = 0 := by
    intro Q hQ
    set N := (Finset.univ.sup fun j => (Q j).natDegree) + 1
    have hdegImpl : ∀ j, (Q j).natDegree < N := fun j =>
      Nat.lt_succ_of_le (Finset.le_sup (f := fun j => (Q j).natDegree) (Finset.mem_univ j))
    let f : ι × Fin N → F := fun x => t₀ ^ (x.2 : ℕ) * (u x.1 : F)
    have hf : ∀ x, f x ∈ existsMvPolynomialAeval_3 Ω F := fun x => mul_mem (pow_mem ht₀ _) (u x.1).2
    have hli := hind (ι × Fin N) f hf (by
      intro c hc hsum
      let P : ι → Polynomial (logBound_13 Ω F) := fun j => ∑ a : Fin N, monomial (a : ℕ) ⟨c (j, a), hc _⟩
      have hP : ∀ j, (((P j).eval₂ (logBound_229 hU) ⟨t₀, ht₀⟩ : existsMvPolynomialAeval_3 Ω F) : F) =
          ∑ a : Fin N, c (j, a) • t₀ ^ (a : ℕ) := by
        intro j
        simp [P, eval₂_finsetSum, logBound_229, Algebra.smul_def]
        rfl
      have hs : ((∑ j, (P j).eval₂ (logBound_229 hU) ⟨t₀, ht₀⟩ * u j : existsMvPolynomialAeval_3 Ω F) : F) =
          ∑ l, c l • f l := by
        push_cast
        simp only [hP]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]
        simp [f]
      have h0 := hH P (Subtype.ext (by rw [hs, hsum]; rfl))
      funext x
      have := congrArg (fun q => q.coeff (x.2 : ℕ)) (h0 x.1)
      simp [P, finsetSum_coeff, coeff_monomial, Fin.val_inj] at this
      exact congrArg Subtype.val this)
    rw [Fintype.linearIndependent_iff] at hli
    have hsum : ∑ x, (Q x.1).coeff x.2 • f x = 0 := by
      rw [← hQ, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [aeval_eq_sum_range' (hdegImpl j), Finset.sum_range, Finset.sum_mul]
      simp [f]
    intro j
    ext m
    by_cases hm : m < N
    · simpa using hli _ hsum (j, ⟨m, hm⟩)
    · rw [coeff_eq_zero_of_natDegree_lt (by have := hdegImpl j; omega), coeff_zero]
  open scoped algebraAdjoinAdjoin in
  rw [← LinearIndependent.iff_fractionRing (Algebra.adjoin Ω {t₀}) Ω⟮t₀⟯,
    Fintype.linearIndependent_iff]
  intro g hg j
  have hmem : ∀ j, ∃ Q : Polynomial Ω, aeval t₀ Q = (g j : F) := fun j => by
    have h1 : (g j : F) ∈ (aeval t₀ : Polynomial Ω →ₐ[Ω] F).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (g j).2
    obtain ⟨Q, hQ⟩ := h1
    exact ⟨Q, hQ⟩
  choose Q hQ using hmem
  have h := key Q (by simpa [hQ, Subalgebra.smul_def] using hg)
  apply Subtype.ext
  rw [← hQ, h j, map_zero]
  rfl

theorem coeffNeBinaryPolynomial (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ existsMvPolynomialAeval_3 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ logBound_13 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ existsMvPolynomialAeval_3 Ω F) [FiniteDimensional Ω⟮t₀⟯ F] (u : existsMvPolynomialAeval_3 Ω F) :
    ∃ P : Fin (finrank Ω⟮t₀⟯ F + 1) → Polynomial (logBound_13 Ω F), (∃ j, P j ≠ 0) ∧
      ∑ j, (P j).eval₂ (logBound_229 hU) ⟨t₀, ht₀⟩ * u ^ (j : ℕ) = 0 := by
  by_contra h
  push Not at h
  have hli := linearIndependentGt_29 hU hind ht₀ (fun j : Fin (finrank Ω⟮t₀⟯ F + 1) => u ^ (j : ℕ))
    fun P hs => by
      by_contra hNeInProof
      push Not at hNeInProof
      exact h P hNeInProof hs
  have := hli.fintype_card_le_finrank
  simp at this

theorem isAlgebraicValuationIdentity (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ existsMvPolynomialAeval_3 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ logBound_13 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ existsMvPolynomialAeval_3 Ω F) (htrImpl : Transcendental Ω t₀) [FiniteDimensional Ω⟮t₀⟯ F]
    {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] (S : Subfield K)
    (hS : ∀ x ∈ S, IsAlgebraic R x) (q : existsMvPolynomialAeval_3 Ω F →+* K) (iR : logBound_13 Ω F →+* K)
    (hq : q.comp (logBound_229 hU) = iR) (hSMembership_4 : ∀ μ, iR μ ∈ S) (ht : q ⟨t₀, ht₀⟩ ∈ S) (u : existsMvPolynomialAeval_3 Ω F) :
    IsAlgebraic R (q u) := by
  obtain ⟨P, ⟨j₀, hMulLeAdd⟩, hP⟩ := coeffNeBinaryPolynomial hU hind ht₀ u
  refine isAlgebraicInProof_30 (∑ j, C ((P j).eval₂ iR (q ⟨t₀, ht₀⟩)) * X ^ (j : ℕ)) ?_ ?_ ?_
  · intro h
    apply hMulLeAdd
    apply pEqZero_25 hU ht₀ htrImpl q iR hq
    have := congrArg (fun Ψ => Ψ.coeff (j₀ : ℕ)) h
    simpa [finsetSum_coeff, coeff_C_mul_X_pow, Fin.val_inj] using this
  · intro m
    apply hS
    rw [finsetSum_coeff]
    refine S.sum_mem fun j _ => ?_
    rw [coeff_C_mul_X_pow]
    split_ifs
    · exact eval₂_mem S iR hSMembership_4 ht _
    · exact S.zero_mem
  · have := congrArg q hP
    rw [map_zero] at this
    refine Eq.trans ?_ this
    rw [eval_finsetSum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, Polynomial.hom_eval₂ (P j) (logBound_229 hU) q, hq]
    simp

theorem finrankBound_9 (hU : ∀ μ : logBound_13 Ω F, algebraMap Ω F μ ∈ existsMvPolynomialAeval_3 Ω F)
    (hind : ∀ (ι : Type) [Fintype ι] (f : ι → F), (∀ l, f l ∈ existsMvPolynomialAeval_3 Ω F) →
      (∀ c : ι → Ω, (∀ l, c l ∈ logBound_13 Ω F) → ∑ l, c l • f l = 0 → c = 0) → LinearIndependent Ω f)
    {t₀ : F} (ht₀ : t₀ ∈ existsMvPolynomialAeval_3 Ω F) (htrImpl : Transcendental Ω t₀) [FiniteDimensional Ω⟮t₀⟯ F]
    {K : Type} [Field K] [Algebra ℂ K] (L : IntermediateField ℂ K) (q : existsMvPolynomialAeval_3 Ω F →+* K)
    (iR : logBound_13 Ω F →+* K) (hq : q.comp (logBound_229 hU) = iR) (hiL : ∀ μ, iR μ ∈ L)
    (hgen : adjoin ℂ ((L : Set K) ∪ Set.range q) = ⊤) :
    FiniteDimensional L⟮q ⟨t₀, ht₀⟩⟯ K ∧ finrank L⟮q ⟨t₀, ht₀⟩⟯ K ≤ finrank Ω⟮t₀⟯ F := by
  classical
  set t := q ⟨t₀, ht₀⟩
  have hBlockTriangularEqBy : ∀ x ∈ L, x ∈ L⟮t⟯ := fun x hx => (L⟮t⟯).algebraMap_mem (⟨x, hx⟩ : L)
  have logHeightLeFinrank : ∀ P : Polynomial (logBound_13 Ω F), P.eval₂ iR t ∈ L⟮t⟯ := fun P =>
    eval₂_mem (L⟮t⟯).toSubfield iR (fun μ => hBlockTriangularEqBy _ (hiL μ)) (mem_adjoin_simple_self L t) P
  have hA : ∀ (s : Set K) [Fintype s], s ⊆ Set.range q → LinearIndependent L⟮t⟯ ((↑) : s → K) →
      Fintype.card s ≤ finrank Ω⟮t₀⟯ F := by
    intro s _ hs hli
    choose pre hpre using fun x : s => hs x.2
    refine (linearIndependentGt_29 hU hind ht₀ pre fun P hP => ?_).fintype_card_le_finrank
    rw [Fintype.linearIndependent_iff] at hli
    have h := hli (fun x => ⟨(P x).eval₂ iR t, logHeightLeFinrank _⟩) (by
      show ∑ x, (P x).eval₂ iR t * (x : K) = 0
      have := congrArg q hP
      rw [map_sum, map_zero] at this
      simpa [Polynomial.hom_eval₂, hq, hpre] using this)
    intro x
    exact pEqZero_25 hU ht₀ htrImpl q iR hq _ (congrArg Subtype.val (h x))
  obtain ⟨b, hbSImpl, hspanImpl, hElimIdentity_4⟩ := exists_linearIndependent L⟮t⟯ (Set.range q)
  have hbfin : b.Finite := by
    by_contra hinf
    obtain ⟨s, hsbImpl, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (finrank Ω⟮t₀⟯ F + 1)
    have := hA (s : Set K) (hsbImpl.trans hbSImpl) (hElimIdentity_4.comp (Set.inclusion hsbImpl) (Set.inclusion_injective hsbImpl))
    simp [hcard] at this
  let A := Algebra.adjoin L⟮t⟯ (Set.range q)
  have hstrictImpl : Subalgebra.toSubmodule A = Submodule.span L⟮t⟯ (Set.range q) := by
    rw [Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]
  have : FiniteDimensional L⟮t⟯ A := by
    rw [← Subalgebra.finiteDimensional_toSubmodule, hstrictImpl, ← hspanImpl]
    exact FiniteDimensional.span_of_finite _ hbfin
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := fun x hx => A.inv_mem_of_algebraic (x := ⟨x, hx⟩)
    ((Algebra.IsIntegral.isIntegral (⟨x, hx⟩ : A)).map A.val).isAlgebraic
  have hconst : ∀ c : ℂ, algebraMap ℂ K c ∈ A := fun c =>
    A.algebraMap_mem (⟨algebraMap ℂ K c, hBlockTriangularEqBy _ (L.algebraMap_mem c)⟩ : L⟮t⟯)
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField ℂ K, ∀ x, x ∈ E ↔ x ∈ A :=
    ⟨{ carrier := A
       mul_mem' := A.mul_mem
       one_mem' := A.one_mem
       add_mem' := A.add_mem
       zero_mem' := A.zero_mem
       algebraMap_mem' := hconst
       inv_mem' := hinv }, fun _ => Iff.rfl⟩
  have htop : ∀ x : K, x ∈ A := by
    have hEImpl : E = ⊤ := by
      rw [eq_top_iff, ← hgen, adjoin_le_iff]
      rintro x (hx | ⟨u, rfl⟩)
      · exact (hE x).mpr (A.algebraMap_mem (⟨x, hBlockTriangularEqBy x hx⟩ : L⟮t⟯))
      · exact (hE _).mpr (Algebra.subset_adjoin ⟨u, rfl⟩)
    intro x
    exact (hE x).mp (hEImpl ▸ IntermediateField.mem_top)
  have hspan' : ⊤ ≤ Submodule.span L⟮t⟯ (Set.range ((↑) : b → K)) := by
    rw [Subtype.range_coe, hspanImpl, ← hstrictImpl]
    intro x _
    exact (Subalgebra.mem_toSubmodule A).mpr (htop x)
  have : Fintype b := hbfin.fintype
  let B := Basis.mk hElimIdentity_4 hspan'
  refine ⟨Module.Finite.of_basis B, ?_⟩
  rw [Module.finrank_eq_card_basis B]
  exact hA b hbSImpl hElimIdentity_4

end Arithmetic.FunctionFieldCurves.PointsImpl.CoeMrangeFiniteDimensionalToTheory
