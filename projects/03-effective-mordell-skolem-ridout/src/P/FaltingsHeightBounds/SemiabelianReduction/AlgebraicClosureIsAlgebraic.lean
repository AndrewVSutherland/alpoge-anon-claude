import P.FaltingsHeightBounds.SemiabelianReduction.AbcAndLogarithmicRadicalBound

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open Function

theorem isIntegralInProof_130 {R Ω : Type*} [CommRing R] [Field Ω] [Algebra R Ω] {x : Ω}
    (q : Polynomial Ω) (hq : q.Monic) (hx : q.eval x = 0)
    (hc : ∀ n, IsIntegral R (q.coeff n)) : IsIntegral R x := by
  have hl : q ∈ Polynomial.lifts (algebraMap (integralClosure R Ω) Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨r, hr, -, hrm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have h : IsIntegral (integralClosure R Ω) x :=
    ⟨r, hrm, by rw [← Polynomial.eval_map, hr]; exact hx⟩
  exact isIntegral_trans x h

theorem isIntegralAdjoin_70 {k : Type} [Field k] {u x : ValuationSubringIdealCondition_2 k}
    (hx : x ∈ Algebra.adjoin k {u}) : IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (R := Algebra.adjoin k {u}) (x := ⟨x, hx⟩)

theorem powMemAdjoin_3 {k : Type} [Field k] {u : ValuationSubringIdealCondition_2 k} (hu : u ≠ 0) {b : ValuationSubringIdealCondition_2 k}
    (hb : b ∈ Algebra.adjoin k {u⁻¹}) : ∃ j : ℕ, u ^ j * b ∈ Algebra.adjoin k {u} := by
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  induction hb using Algebra.adjoin_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨1, by rw [pow_one, mul_inv_cancel₀ hu]; exact one_mem _⟩
  | algebraMap r => exact ⟨0, by rw [pow_zero, one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x + y) = u ^ j * (u ^ i * x) + u ^ i * (u ^ j * y) := by ring
    rw [e]
    exact add_mem (mul_mem (pow_mem hu' _) hi) (mul_mem (pow_mem hu' _) hj)
  | mul x y _ _ hx hy =>
    obtain ⟨i, hi⟩ := hx
    obtain ⟨j, hj⟩ := hy
    refine ⟨i + j, ?_⟩
    have e : u ^ (i + j) * (x * y) = (u ^ i * x) * (u ^ j * y) := by ring
    rw [e]
    exact mul_mem hi hj

theorem powMemAdjoin_2 {k : Type} [Field k] {u b : ValuationSubringIdealCondition_2 k} {i j : ℕ} (hij : i ≤ j)
    (h : u ^ i * b ∈ Algebra.adjoin k {u}) : u ^ j * b ∈ Algebra.adjoin k {u} := by
  have e : u ^ j * b = u ^ (j - i) * (u ^ i * b) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  rw [e]
  exact mul_mem (pow_mem (Algebra.self_mem_adjoin_singleton k u) _) h

theorem powMemAbcAndLogarithmicRadical {k : Type} [Field k] {u : ValuationSubringIdealCondition_2 k} (hu : u ≠ 0) {z : ValuationSubringIdealCondition_2 k}
    (hz : z ∈ abc_and_logarithmicRadicalBound u⁻¹) : ∃ j : ℕ, u ^ j * z ∈ abc_and_logarithmicRadicalBound u := by
  obtain ⟨P, hSubringGtMvPolynomial, hPz⟩ := hz
  set Q := P.map (algebraMap (Algebra.adjoin k {u⁻¹}) (ValuationSubringIdealCondition_2 k)) with hQ
  have isMaximalInProof_12 : Q.Monic := hSubringGtMvPolynomial.map _
  have hQz : Q.eval z = 0 := by rw [hQ, Polynomial.eval_map]; exact hPz
  have hc : ∀ n, ∃ j : ℕ, u ^ j * Q.coeff n ∈ Algebra.adjoin k {u} := by
    intro n
    rw [hQ, Polynomial.coeff_map]
    exact powMemAdjoin_3 hu (P.coeff n).2
  choose castGt castGt_2 using hc
  refine ⟨(Finset.range (Q.natDegree + 1)).sup castGt, ?_⟩
  set J := (Finset.range (Q.natDegree + 1)).sup castGt
  have hu' : u ∈ Algebra.adjoin k {u} := Algebra.self_mem_adjoin_singleton k u
  refine isIntegralInProof_130 (Q.scaleRoots (u ^ J)) ((Polynomial.monic_scaleRoots_iff _).2 isMaximalInProof_12)
    (by rw [Polynomial.scaleRoots_eval_mul, hQz, mul_zero]) ?_
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases hn : n < Q.natDegree
  · have hle : castGt n ≤ J := Finset.le_sup (Finset.mem_range.2 (by omega))
    have h1 := powMemAdjoin_2 hle (castGt_2 n)
    obtain ⟨m, hm⟩ : ∃ m, Q.natDegree - n = m + 1 := ⟨Q.natDegree - n - 1, by omega⟩
    have e : Q.coeff n * (u ^ J) ^ (Q.natDegree - n) = (u ^ J * Q.coeff n) * (u ^ J) ^ m := by
      rw [hm, pow_succ]; ring
    rw [e]
    exact (isIntegralAdjoin_70 h1).mul (isIntegralAdjoin_70 (pow_mem (pow_mem hu' _) _))
  · rw [Nat.sub_eq_zero_of_le (by omega), pow_zero, mul_one]
    rcases Nat.eq_or_lt_of_le (not_lt.1 hn) with h | h
    · rw [← h, isMaximalInProof_12.coeff_natDegree]; exact isIntegral_one
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt h]; exact isIntegral_zero

theorem powMemSeparableClosure {F Ω : Type*} [Field F] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic F Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (E : IntermediateField F Ω)
    (c : Ω) (hc : ∀ σ : Ω ≃ₐ[E] Ω, σ c = c) :
    ∃ i : ℕ, c ^ p ^ i ∈ E ⊓ separableClosure F Ω := by
  classical
  have hAlgebraMapEqBy_18 : Algebra.IsAlgebraic E Ω :=
    Algebra.IsAlgebraic.extendScalars (R := F) (algebraMap F E).injective
  have : IsAlgClosure E Ω := ⟨inferInstance, hAlgebraMapEqBy_18⟩
  have hMulLeJ : IsAlgebraic E c := Algebra.IsAlgebraic.isAlgebraic c
  have hsep : (minpoly E c).natSepDegree = 1 := by
    rw [Polynomial.natSepDegree_eq_of_isAlgClosed Ω, Finset.card_eq_one]
    refine ⟨c, ?_⟩
    ext x
    rw [Multiset.mem_toFinset, Finset.mem_singleton, Polynomial.mem_aroots]
    constructor
    · rintro ⟨-, hx⟩
      obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' hMulLeJ hx
      rw [← hσ]
      exact hc σ
    · intro hx
      rw [hx]
      exact ⟨minpoly.ne_zero hMulLeJ.isIntegral, minpoly.aeval E c⟩
  have hpc : c ∈ perfectClosure E Ω := mem_perfectClosure_iff_natSepDegree_eq_one.2 hsep
  have : CharP E p := (algebraMap E Ω).charP (algebraMap E Ω).injective p
  have : ExpChar E p := ExpChar.prime Fact.out
  obtain ⟨i, y, hy⟩ := (mem_perfectClosure_iff_pow_mem p).1 hpc
  have hi : c ^ p ^ i ∈ E := by rw [← hy]; exact y.2
  have : CharP (separableClosure F Ω) p := RingHom.charP _ (algebraMap _ Ω).injective p
  have : ExpChar (separableClosure F Ω) p := ExpChar.prime Fact.out
  obtain ⟨n, z, hz⟩ := IsPurelyInseparable.pow_mem (F := separableClosure F Ω) (E := Ω) (q := p)
    (x := c ^ p ^ i)
  refine ⟨i + n, ?_, ?_⟩
  · rw [pow_add, pow_mul]
    exact pow_mem hi _
  · rw [pow_add, pow_mul, ← hz]
    exact z.2

theorem polynomialEqAlgebraMap_12 {k' Ω : Type} [Field k'] [Field Ω] [Algebra (RatFunc k') Ω]
    [Algebra (Polynomial k') Ω] [IsScalarTower (Polynomial k') (RatFunc k') Ω]
    (K : IntermediateField (RatFunc k') Ω) [FiniteDimensional (RatFunc k') K]
    [Algebra.IsSeparable (RatFunc k') K] :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → Ω), (∀ x, g x ∈ K ∧ IsIntegral (Polynomial k') (g x)) ∧
      ∀ z ∈ K, IsIntegral (Polynomial k') z →
        ∃ f : ι → Polynomial k', z = ∑ x, algebraMap (Polynomial k') Ω (f x) * g x := by
  classical
  let C := integralClosure (Polynomial k') K
  have hfin : Module.Finite (Polynomial k') C :=
    IsIntegralClosure.finite (Polynomial k') (RatFunc k') K C
  obtain ⟨G, hG⟩ := hfin.fg_top
  have : IsScalarTower (Polynomial k') K Ω := IsScalarTower.of_algebraMap_eq (fun P => by
    rw [IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') K,
      ← IsScalarTower.algebraMap_apply (RatFunc k') K Ω,
      ← IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') Ω])
  have hiff : ∀ z : K, IsIntegral (Polynomial k') (z : Ω) ↔ IsIntegral (Polynomial k') z :=
    fun z => isIntegral_algHom_iff (IsScalarTower.toAlgHom (Polynomial k') K Ω)
      (algebraMap K Ω).injective
  refine ⟨{x // x ∈ G}, Finset.fintypeCoeSort G, fun x => ((x.1 : K) : Ω),
    fun x => ⟨(x.1 : K).2, (hiff _).2 x.1.2⟩, ?_⟩
  intro z hAdjoinMembership_2 hz
  let w : C := ⟨⟨z, hAdjoinMembership_2⟩, (hiff ⟨z, hAdjoinMembership_2⟩).1 hz⟩
  have hw : w ∈ Submodule.span (Polynomial k') (G : Set C) := by rw [hG]; trivial
  obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hw
  let ρ : C →+* Ω := (algebraMap K Ω).comp (algebraMap C K)
  have hρ : ∀ P, ρ (algebraMap (Polynomial k') C P) = algebraMap (Polynomial k') Ω P := fun P => by
    simp only [ρ, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply (Polynomial k') C K,
      ← IsScalarTower.algebraMap_apply (Polynomial k') K Ω]
  have hsum : ∑ g ∈ G, algebraMap (Polynomial k') Ω (f g) * ((g : K) : Ω) = z := by
    have := congrArg ρ hf
    rw [map_sum] at this
    simp only [Algebra.smul_def, map_mul, hρ] at this
    exact this
  refine ⟨fun x => f x.1, ?_⟩
  rw [← hsum, ← Finset.sum_coe_sort G]

theorem polynomialEqEval_19 (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (s : Set (ValuationSubringIdealCondition_2 k)) (hs : s.Finite) :
    ∃ (ι : Type) (_ : Fintype ι) (g : ι → ValuationSubringIdealCondition_2 k),
      (∀ x, g x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) ∧ ∀ σ ∈ subgroupInProof_28 s, σ (g x) = g x) ∧
      ∀ c : ValuationSubringIdealCondition_2 k, (∀ σ ∈ subgroupInProof_28 s, σ c = c) →
        (∃ j : ℕ, existsArithmeticAbelianHeights k ^ j * c ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) →
        ∃ i J : ℕ, ∃ f : ι → Polynomial (algebraicClosure k (ValuationSubringIdealCondition_2 k)),
          existsArithmeticAbelianHeights k ^ J * c ^ p ^ i = ∑ x, (f x).eval₂
            (algebraMap (algebraicClosure k (ValuationSubringIdealCondition_2 k)) (ValuationSubringIdealCondition_2 k)) (existsArithmeticAbelianHeights k) * g x := by
  classical
  let k' := algebraicClosure k (ValuationSubringIdealCondition_2 k)
  have hIsAlgebraicEqMemAlgebraicClosure_2 : ∀ c : k', IsAlgebraic k (c : ValuationSubringIdealCondition_2 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have hAbcAndLogarithmicRadicalBound_3 : ∀ (u : ValuationSubringIdealCondition_2 k) (c : k'), (c : ValuationSubringIdealCondition_2 k) ∈ abc_and_logarithmicRadicalBound u := fun u c =>
    ((hIsAlgebraicEqMemAlgebraicClosure_2 c).isIntegral).tower_top
  have mulIdentity_19 : Transcendental k (existsArithmeticAbelianHeights k) := by
    unfold existsArithmeticAbelianHeights
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k)).injective]
    exact RatFunc.transcendental_X
  have ht0Impl : existsArithmeticAbelianHeights k ≠ 0 := mulIdentity_19.ne_zero
  have hMulEqHt : Transcendental k' (existsArithmeticAbelianHeights k) := fun h => mulIdentity_19 (h.restrictScalars k)
  let toOverBaseChange : Polynomial k' →+* ValuationSubringIdealCondition_2 k :=
    Polynomial.eval₂RingHom (algebraMap k' (ValuationSubringIdealCondition_2 k)) (existsArithmeticAbelianHeights k)
  have hConstantCoeffEqZero : nonZeroDivisors (Polynomial k') ≤ (nonZeroDivisors (ValuationSubringIdealCondition_2 k)).comap toOverBaseChange := by
    intro P hP
    rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
    have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
    intro h0
    exact hMulEqHt ⟨P, hP', by rw [Polynomial.aeval_def]; exact h0⟩
  let φ : RatFunc k' →+* ValuationSubringIdealCondition_2 k := RatFunc.liftRingHom toOverBaseChange hConstantCoeffEqZero
  let fractionRingMvPolynomial_13 : Algebra (RatFunc k') (ValuationSubringIdealCondition_2 k) := φ.toAlgebra
  let iA : Algebra (Polynomial k') (ValuationSubringIdealCondition_2 k) :=
    (φ.comp (algebraMap (Polynomial k') (RatFunc k'))).toAlgebra
  have : IsScalarTower (Polynomial k') (RatFunc k') (ValuationSubringIdealCondition_2 k) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hA : ∀ P : Polynomial k', algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) P =
      Polynomial.eval₂ (algebraMap k' (ValuationSubringIdealCondition_2 k)) (existsArithmeticAbelianHeights k) P := fun P =>
    RatFunc.liftRingHom_algebraMap toOverBaseChange hConstantCoeffEqZero P
  have hAC : ∀ c : k', algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) (Polynomial.C c) = c := fun c => by
    rw [hA, Polynomial.eval₂_C]; rfl
  have modInProof : algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) Polynomial.X = existsArithmeticAbelianHeights k := by
    rw [hA, Polynomial.eval₂_X]
  let ψ : RatFunc k →+* RatFunc k' := RatFunc.liftRingHom
    ((algebraMap (Polynomial k') (RatFunc k')).comp (Polynomial.mapRingHom (algebraMap k k'))) (by
      intro P hP
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]
      have hP' : P ≠ 0 := nonZeroDivisors.ne_zero hP
      rw [RingHom.comp_apply, ne_eq, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_eq_zero_iff (algebraMap k k').injective]
      exact hP')
  have hcomp : (algebraMap (RatFunc k') (ValuationSubringIdealCondition_2 k)).comp ψ =
      (RingHom.id (ValuationSubringIdealCondition_2 k)).comp (algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k))
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_C, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, hAC]
      change _ = algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k)
        (algebraMap (Polynomial k) (RatFunc k) (algebraMap k (Polynomial k) a))
      rw [← IsScalarTower.algebraMap_apply k (Polynomial k) (RatFunc k),
        ← IsScalarTower.algebraMap_apply k (RatFunc k) (ValuationSubringIdealCondition_2 k)]
      rfl
    · simp only [RingHom.comp_apply, ψ, RatFunc.liftRingHom_algebraMap, Polynomial.coe_mapRingHom,
        Polynomial.map_X, RingHom.id_apply]
      rw [← IsScalarTower.algebraMap_apply, modInProof, RatFunc.algebraMap_X]
      rfl
  have halg : Algebra.IsAlgebraic (RatFunc k') (ValuationSubringIdealCondition_2 k) := ⟨fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := RatFunc k) x).ringHom_of_comp_eq ψ (RingHom.id _)
      ψ.injective hcomp⟩
  have hExpIdentity_4 : ∀ σ ∈ subgroupInProof_28 s, ∀ y ∈ insert (existsArithmeticAbelianHeights k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  let E : IntermediateField (RatFunc k') (ValuationSubringIdealCondition_2 k) := IntermediateField.adjoin (RatFunc k') s
  have hMatrixEqZeroLeOne : ∀ c : k', (c : ValuationSubringIdealCondition_2 k) ∈ E := fun c => by
    rw [← hAC c, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (ValuationSubringIdealCondition_2 k)]
    exact E.algebraMap_mem _
  have hEMembership_3 : existsArithmeticAbelianHeights k ∈ E := by
    rw [← modInProof, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (ValuationSubringIdealCondition_2 k)]
    exact E.algebraMap_mem _
  have insertInProof_7 : s ⊆ E := IntermediateField.subset_adjoin _ _
  have hIntermediateFieldIdentity_7 : ∀ σ ∈ subgroupInProof_28 s, ∀ x : RatFunc k',
      σ (algebraMap (RatFunc k') (ValuationSubringIdealCondition_2 k) x) = algebraMap (RatFunc k') (ValuationSubringIdealCondition_2 k) x := by
    intro σ hσ x
    have h : ((σ : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k) : ValuationSubringIdealCondition_2 k →+* ValuationSubringIdealCondition_2 k).comp φ = φ := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors (Polynomial k'))
      apply Polynomial.ringHom_ext
      · intro c
        change σ (algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) (Polynomial.C c)) =
          algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) (Polynomial.C c)
        rw [hAC]
        exact hExpIdentity_4 σ hσ _ (Or.inr (hIsAlgebraicEqMemAlgebraicClosure_2 c))
      · change σ (algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) Polynomial.X) =
          algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) Polynomial.X
        rw [modInProof]
        exact hExpIdentity_4 σ hσ _ (Or.inl (Set.mem_insert _ _))
    exact RingHom.congr_fun h x
  have hSubmoduleMatrixIdentity_10 : ∀ σ ∈ subgroupInProof_28 s, ∀ x ∈ E, σ x = x := by
    intro σ hσ x hx
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hExpIdentity_4 σ hσ x (Or.inl (Set.mem_insert_of_mem _ hx))
    | algebraMap x => exact hIntermediateFieldIdentity_7 σ hσ x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  let K : IntermediateField (RatFunc k') (ValuationSubringIdealCondition_2 k) :=
    E ⊓ separableClosure (RatFunc k') (ValuationSubringIdealCondition_2 k)
  have isAlgebraicInProof_149 : K ≤ E := inf_le_left
  have : CharP (ValuationSubringIdealCondition_2 k) p := charP_of_injective_algebraMap (algebraMap k (ValuationSubringIdealCondition_2 k)).injective p
  have hMem_20 : ∀ c : ValuationSubringIdealCondition_2 k, (∀ σ ∈ subgroupInProof_28 s, σ c = c) → ∃ i : ℕ, c ^ p ^ i ∈ K := by
    intro c hc
    refine powMemSeparableClosure p E c (fun σ => ?_)
    let τ : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun a => by
      have ha : algebraMap k (ValuationSubringIdealCondition_2 k) a ∈ E := hMatrixEqZeroLeOne (algebraMap k k' a)
      exact σ.commutes ⟨_, ha⟩)
    have hτ : τ ∈ subgroupInProof_28 s := (mem_fixingSubgroup_iff _).2 (fun y hy => by
      rw [AlgEquiv.smul_def]
      have isAlgebraicInProof_148 : y ∈ E := by
        rcases hy with hy | hy
        · rcases hy with rfl | hy
          · exact hEMembership_3
          · exact insertInProof_7 hy
        · exact hMatrixEqZeroLeOne ⟨y, mem_algebraicClosure_iff.2 hy⟩
      exact σ.commutes ⟨y, isAlgebraicInProof_148⟩)
    exact hc τ hτ
  have : Finite s := hs.to_subtype
  have : FiniteDimensional (RatFunc k') E := IntermediateField.finiteDimensional_adjoin
    (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have : FiniteDimensional (RatFunc k') K := FiniteDimensional.of_injective
    (IntermediateField.inclusion isAlgebraicInProof_149).toLinearMap (IntermediateField.inclusion isAlgebraicInProof_149).injective
  have : Algebra.IsSeparable (RatFunc k') K :=
    ⟨fun x => IsSeparable.of_algHom _ K.val (x.2.2 : IsSeparable _ _)⟩
  have indicatorInProof_20 : existsArithmeticAbelianHeights k ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) :=
    isIntegralAdjoin_70 (Algebra.self_mem_adjoin_singleton k (existsArithmeticAbelianHeights k))
  have htKImpl : existsArithmeticAbelianHeights k ∈ K := by
    rw [← modInProof, IsScalarTower.algebraMap_apply (Polynomial k') (RatFunc k') (ValuationSubringIdealCondition_2 k)]
    exact K.algebraMap_mem _
  have hdownImpl : ∀ y : ValuationSubringIdealCondition_2 k, IsIntegral (Polynomial k') y → y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := by
    rintro y ⟨P, hSubringGtMvPolynomial, hAlgebraicNumbersDivisibility⟩
    refine isIntegralInProof_130 (P.map (algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k))) (hSubringGtMvPolynomial.map _)
      (by rw [Polynomial.eval_map]; exact hAlgebraicNumbersDivisibility) ?_
    intro n
    show _ ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)
    rw [Polynomial.coeff_map, hA, Polynomial.eval₂_eq_sum_range]
    exact sum_mem (fun m _ => mul_mem (hAbcAndLogarithmicRadicalBound_3 _ _) (pow_mem indicatorInProof_20 _))
  have hupImpl : ∀ y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), IsIntegral (Polynomial k') y := by
    rintro y ⟨P, hSubringGtMvPolynomial, hAlgebraicNumbersDivisibility⟩
    refine isIntegralInProof_130 (P.map (algebraMap (Algebra.adjoin k {existsArithmeticAbelianHeights k}) (ValuationSubringIdealCondition_2 k)))
      (hSubringGtMvPolynomial.map _) (by rw [Polynomial.eval_map]; exact hAlgebraicNumbersDivisibility) ?_
    intro n
    rw [Polynomial.coeff_map]
    have h2 : ∀ z ∈ Algebra.adjoin k {existsArithmeticAbelianHeights k}, IsIntegral (Polynomial k') z := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        rw [hx, ← modInProof]
        exact isIntegral_algebraMap
      | algebraMap r =>
        have e : algebraMap k (ValuationSubringIdealCondition_2 k) r =
            algebraMap (Polynomial k') (ValuationSubringIdealCondition_2 k) (Polynomial.C (algebraMap k k' r)) := by
          rw [hAC]; rfl
        rw [e]
        exact isIntegral_algebraMap
      | add x y _ _ hx hy => exact hx.add hy
      | mul x y _ _ hx hy => exact hx.mul hy
    exact h2 _ (P.coeff n).2
  obtain ⟨ι, hι, g, hg, hspanImpl⟩ := polynomialEqAlgebraMap_12 K
  refine ⟨ι, hι, g, fun x => ⟨hdownImpl _ (hg x).2, fun σ hσ => hSubmoduleMatrixIdentity_10 σ hσ _ (isAlgebraicInProof_149 (hg x).1)⟩, ?_⟩
  rintro c hc ⟨j, hj⟩
  obtain ⟨i, hcKImpl⟩ := hMem_20 c hc
  have hint : existsArithmeticAbelianHeights k ^ (j * p ^ i) * c ^ p ^ i ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := by
    rw [pow_mul, ← mul_pow]
    exact pow_mem hj _
  obtain ⟨f, hf⟩ := hspanImpl _ (mul_mem (pow_mem htKImpl _) hcKImpl) (hupImpl _ hint)
  refine ⟨i, j * p ^ i, f, ?_⟩
  rw [hf]
  exact Finset.sum_congr rfl (fun x _ => by rw [hA])

theorem algebraicClosureIsAlgebraic : PrimeCharPCondition_114 := by
  intro k _ p _ _ s hs
  classical
  obtain ⟨ι, _, g, hg, hred⟩ := polynomialEqEval_19 k p s hs
  let k' := algebraicClosure k (ValuationSubringIdealCondition_2 k)
  have hIsAlgebraicEqMemAlgebraicClosure_2 : ∀ c : k', IsAlgebraic k (c : ValuationSubringIdealCondition_2 k) := fun c => mem_algebraicClosure_iff.1 c.2
  have hAbcAndLogarithmicRadicalBound_3 : ∀ (u : ValuationSubringIdealCondition_2 k) (c : k'), (c : ValuationSubringIdealCondition_2 k) ∈ abc_and_logarithmicRadicalBound u := fun u c =>
    ((hIsAlgebraicEqMemAlgebraicClosure_2 c).isIntegral).tower_top
  have ht0Impl : existsArithmeticAbelianHeights k ≠ 0 := by
    unfold existsArithmeticAbelianHeights
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k)).injective]
    exact RatFunc.X_ne_zero
  have hExpIdentity_4 : ∀ σ ∈ subgroupInProof_28 s, ∀ y ∈ insert (existsArithmeticAbelianHeights k) s ∪ {x | IsAlgebraic k x}, σ y = y :=
    fun σ hσ y hy => by
      have := (mem_fixingSubgroup_iff _).1 hσ y hy
      rwa [AlgEquiv.smul_def] at this
  have indicatorInProof_20 : existsArithmeticAbelianHeights k ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) :=
    isIntegralAdjoin_70 (Algebra.self_mem_adjoin_singleton k (existsArithmeticAbelianHeights k))
  have hAbcAndLogarithmicRadicalBound_2 : (existsArithmeticAbelianHeights k)⁻¹ ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹ :=
    isIntegralAdjoin_70 (Algebra.self_mem_adjoin_singleton k (existsArithmeticAbelianHeights k)⁻¹)
  have isIntegralAdjoin_72 : ∀ x, ∃ N : ℕ, (existsArithmeticAbelianHeights k)⁻¹ ^ N * g x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹ := fun x =>
    powMemAbcAndLogarithmicRadical (inv_ne_zero ht0Impl) (by rw [inv_inv]; exact (hg x).1)
  choose Nf hEvalEqNorm using isIntegralAdjoin_72
  let N := Finset.univ.sup Nf
  let v : Finset (ValuationSubringIdealCondition_2 k) :=
    (Finset.univ ×ˢ Finset.range N).image (fun xl => (existsArithmeticAbelianHeights k)⁻¹ ^ xl.2 * g xl.1)
  refine ⟨v, ?_⟩
  let ValuationCondition : Submodule k' (ValuationSubringIdealCondition_2 k) :=
    { carrier := {z | ∃ a ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), ∃ a' ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹,
        (∀ σ ∈ subgroupInProof_28 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (ValuationSubringIdealCondition_2 k))}
      add_mem' := by
        rintro z1Impl z2Impl ⟨a1, ha1Impl, hSumLeSumIdentity, hOneBound_43, hE1, h1⟩ ⟨a2, ha2Impl, a2', hIdealEqHa_2, hE2Impl, h2⟩
        refine ⟨a1 + a2, add_mem ha1Impl ha2Impl, hSumLeSumIdentity + a2', add_mem hOneBound_43 hIdealEqHa_2,
          fun σ hσ => by rw [map_add, hE1 σ hσ, hE2Impl σ hσ], ?_⟩
        have e : z1Impl + z2Impl - (a1 + a2) - (hSumLeSumIdentity + a2') = (z1Impl - a1 - hSumLeSumIdentity) + (z2Impl - a2 - a2') := by ring
        rw [e]
        exact add_mem h1 h2
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, by simp⟩
      smul_mem' := by
        rintro c z ⟨a, ha, a', ha', hE, h⟩
        refine ⟨c • a, ?_, c • a', ?_, fun σ hσ => ?_, ?_⟩
        · rw [Algebra.smul_def]; exact mul_mem (hAbcAndLogarithmicRadicalBound_3 _ c) ha
        · rw [Algebra.smul_def]; exact mul_mem (hAbcAndLogarithmicRadicalBound_3 _ c) ha'
        · have h1 : σ (algebraMap k' (ValuationSubringIdealCondition_2 k) c) = algebraMap k' (ValuationSubringIdealCondition_2 k) c :=
            hExpIdentity_4 σ hσ _ (Or.inr (hIsAlgebraicEqMemAlgebraicClosure_2 c))
          rw [Algebra.smul_def, map_mul, h1, hE σ hσ]
        · rw [← smul_sub, ← smul_sub]; exact Submodule.smul_mem _ c h }
  have filterInProof_55 : ∀ z, z ∈ ValuationCondition ↔ ∃ a ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), ∃ a' ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)⁻¹,
      (∀ σ ∈ subgroupInProof_28 s, σ a = a) ∧ z - a - a' ∈ Submodule.span k' (v : Set (ValuationSubringIdealCondition_2 k)) :=
    fun z => Iff.rfl
  have hmono : ∀ x, ∀ e : ℤ, (existsArithmeticAbelianHeights k) ^ e * g x ∈ ValuationCondition := by
    intro x e
    have hxNImpl : Nf x ≤ N := Finset.le_sup (Finset.mem_univ x)
    rcases le_or_gt 0 e with he | he
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [zpow_natCast]
      refine (filterInProof_55 _).2 ⟨existsArithmeticAbelianHeights k ^ m * g x, mul_mem (pow_mem indicatorInProof_20 _) (hg x).1, 0, zero_mem _,
        fun σ hσ => ?_, by simp⟩
      rw [map_mul, map_pow, hExpIdentity_4 σ hσ _ (Or.inl (Set.mem_insert _ _)), (hg x).2 σ hσ]
    · obtain ⟨l, hl⟩ := Int.exists_eq_neg_ofNat (le_of_lt he)
      have e1 : existsArithmeticAbelianHeights k ^ e * g x = (existsArithmeticAbelianHeights k)⁻¹ ^ l * g x := by
        rw [hl, zpow_neg, zpow_natCast, inv_pow]
      rw [e1]
      rcases lt_or_ge l N with hGLeLamIdentity | hGLeLamIdentity
      · refine (filterInProof_55 _).2 ⟨0, zero_mem _, 0, zero_mem _, fun σ _ => map_zero σ, ?_⟩
        rw [sub_zero, sub_zero]
        apply Submodule.subset_span
        exact Finset.mem_coe.2 (Finset.mem_image.2
          ⟨(x, l), Finset.mem_product.2 ⟨Finset.mem_univ x, Finset.mem_range.2 hGLeLamIdentity⟩, rfl⟩)
      · refine (filterInProof_55 _).2 ⟨0, zero_mem _, (existsArithmeticAbelianHeights k)⁻¹ ^ l * g x, ?_, fun σ _ => map_zero σ,
          by simp⟩
        have e2 : (existsArithmeticAbelianHeights k)⁻¹ ^ l * g x = (existsArithmeticAbelianHeights k)⁻¹ ^ (l - Nf x) * ((existsArithmeticAbelianHeights k)⁻¹ ^ Nf x * g x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (le_trans hxNImpl hGLeLamIdentity)]
        rw [e2]
        exact mul_mem (pow_mem hAbcAndLogarithmicRadicalBound_2 _) (hEvalEqNorm x)
  have htermImpl : ∀ x, ∀ J : ℕ, ∀ P : Polynomial k',
      ((existsArithmeticAbelianHeights k) ^ J)⁻¹ * P.eval₂ (algebraMap k' (ValuationSubringIdealCondition_2 k)) (existsArithmeticAbelianHeights k) * g x ∈ ValuationCondition := by
    intro x J P
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [Polynomial.eval₂_add, mul_add, add_mul]; exact add_mem hP hQ
    | monomial n c =>
      have e : ((existsArithmeticAbelianHeights k) ^ J)⁻¹ * (Polynomial.monomial n c).eval₂ (algebraMap k' (ValuationSubringIdealCondition_2 k))
          (existsArithmeticAbelianHeights k) * g x = c • ((existsArithmeticAbelianHeights k) ^ ((n : ℤ) - J) * g x) := by
        rw [Polynomial.eval₂_monomial, zpow_sub₀ ht0Impl, zpow_natCast, zpow_natCast,
          Algebra.smul_def, div_eq_mul_inv]
        ring
      rw [e]
      exact ValuationCondition.smul_mem c (hmono x _)
  intro y hy y' hy' hfix
  obtain ⟨j, hj⟩ := powMemAbcAndLogarithmicRadical ht0Impl hy'
  have hj' : existsArithmeticAbelianHeights k ^ j * (y - y') ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := by
    rw [mul_sub]
    exact sub_mem (mul_mem (pow_mem indicatorInProof_20 _) hy) hj
  obtain ⟨i, J, f, hsum⟩ := hred (y - y') hfix ⟨j, hj'⟩
  have hValuationConditionEqBy_7 : (y - y') ^ p ^ i ∈ ValuationCondition := by
    have e : (y - y') ^ p ^ i = ((existsArithmeticAbelianHeights k) ^ J)⁻¹ * (existsArithmeticAbelianHeights k ^ J * (y - y') ^ p ^ i) := by
      rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ht0Impl), one_mul]
    rw [e, hsum, Finset.mul_sum]
    exact sum_mem (fun x _ => by rw [← mul_assoc]; exact htermImpl x J (f x))
  obtain ⟨a, ha, a', ha', hfaImpl, hspanImpl⟩ := (filterInProof_55 _).1 hValuationConditionEqBy_7
  exact ⟨i, a, ha, a', ha', hfaImpl, hspanImpl⟩

end Arithmetic.AbelianHeights.Semiabelian
