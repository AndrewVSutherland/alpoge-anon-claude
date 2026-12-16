import P.FaltingsHeightBounds.SemiabelianReduction.AbcAndLogarithmicRadicalBound

noncomputable section

namespace Arithmetic.AbelianHeights.Semiabelian

open Function

section ratFunc_102

variable {k : Type} [Field k]

theorem abcAndLogarithmicRadicalBound_5 : existsArithmeticAbelianHeights k ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) :=
  (mem_integralClosure_iff _ _).2 (isIntegral_algebraMap (R := Algebra.adjoin k {existsArithmeticAbelianHeights k})
    (x := ⟨existsArithmeticAbelianHeights k, Algebra.self_mem_adjoin_singleton k _⟩))

theorem cMemAbcAndLogarithmicRadicalBound {c : ValuationSubringIdealCondition_2 k} (hc : IsAlgebraic k c) :
    c ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) :=
  (mem_integralClosure_iff _ _).2 (hc.isIntegral.tower_top (A := Algebra.adjoin k {existsArithmeticAbelianHeights k}))

theorem algebraMapEqPolynomial_2 :
    algebraMap (Polynomial k) (ValuationSubringIdealCondition_2 k) = (Polynomial.aeval (existsArithmeticAbelianHeights k)).toRingHom := by
  refine Polynomial.ringHom_ext (fun c => ?_) ?_
  · rw [IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (ValuationSubringIdealCondition_2 k), RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    simp
  · simp [existsArithmeticAbelianHeights, IsScalarTower.algebraMap_apply (Polynomial k) (RatFunc k) (ValuationSubringIdealCondition_2 k),
      RatFunc.algebraMap_X]

theorem polynomialIdentity_213 (x : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (f : Polynomial k) :
    ((Polynomial.aeval x f : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) : ValuationSubringIdealCondition_2 k) =
      Polynomial.aeval (x : ValuationSubringIdealCondition_2 k) f := by
  simpa using (Polynomial.aeval_algHom_apply
    (IsScalarTower.toAlgHom k (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (ValuationSubringIdealCondition_2 k)) x f).symm

theorem isIntegralPolynomial_2 {y : ValuationSubringIdealCondition_2 k} (hy : y ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) :
    IsIntegral (Polynomial k) y := by
  obtain ⟨p, hpmImpl, hp⟩ := (mem_integralClosure_iff _ _).1 hy
  let ψ : Polynomial k →ₐ[k] Algebra.adjoin k {existsArithmeticAbelianHeights k} :=
    Polynomial.aeval ⟨existsArithmeticAbelianHeights k, Algebra.self_mem_adjoin_singleton k _⟩
  have hψ : Surjective ψ := by
    rintro ⟨r, hr⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hr
    obtain ⟨h, rfl⟩ := hr
    exact ⟨h, Subtype.ext (by simp [ψ, Polynomial.aeval_subalgebra_coe])⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.mem_lifts p).2 (Polynomial.map_surjective ψ.toRingHom hψ p)) hpmImpl
  refine ⟨q, hqm, ?_⟩
  have hcomp : algebraMap (Polynomial k) (ValuationSubringIdealCondition_2 k) =
      (algebraMap (Algebra.adjoin k {existsArithmeticAbelianHeights k}) (ValuationSubringIdealCondition_2 k)).comp ψ.toRingHom := by
    rw [algebraMapEqPolynomial_2]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  rw [hcomp, ← Polynomial.eval₂_map, hq]
  exact hp

theorem abcAndLogarithmicRadicalBound_4 (τ : ValuationSubringIdealCondition_2 k →+* ValuationSubringIdealCondition_2 k)
    (hk : ∀ c : k, τ (algebraMap k _ c) = algebraMap k _ c) (ht : τ (existsArithmeticAbelianHeights k) = existsArithmeticAbelianHeights k) :
    ∀ x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), τ x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := by
  have hR : ∀ r ∈ Algebra.adjoin k {existsArithmeticAbelianHeights k}, τ r = r := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.1 hx]; exact ht
    | algebraMap c => exact hk c
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  intro x hx
  obtain ⟨p, hpmImpl, hp⟩ := (mem_integralClosure_iff _ _).1 hx
  refine (mem_integralClosure_iff _ _).2 ⟨p, hpmImpl, ?_⟩
  have hc : τ.comp (algebraMap (Algebra.adjoin k {existsArithmeticAbelianHeights k}) (ValuationSubringIdealCondition_2 k)) = algebraMap _ _ := by
    ext r; exact hR r.1 r.2
  rw [← hc, ← Polynomial.hom_eval₂, hp, map_zero]

theorem zEqZero_20 {P : Ideal (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))} (hP : P ≠ ⊤)
    {z : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)} (hz : IsAlgebraic k (z : ValuationSubringIdealCondition_2 k)) (hzPImpl : z ∈ P) : z = 0 := by
  by_contra h
  have hz0Impl : (z : ValuationSubringIdealCondition_2 k) ≠ 0 := fun h' => h (Subtype.ext h')
  have hinv := cMemAbcAndLogarithmicRadicalBound hz.inv
  exact hP (Ideal.eq_top_of_isUnit_mem P hzPImpl
    (IsUnit.of_mul_eq_one (a := z) ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ hz0Impl))))

theorem finiteFieldEqCard_2 [Fintype k] {R : Type} [CommRing R] [Algebra k R] (n : ℕ)
    (x : R) : ((FiniteField.frobeniusAlgHom k R).toRingHom ^ n) x = x ^ (Fintype.card k ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [RingHom.coe_pow] at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    simp [← pow_mul, pow_succ]

end ratFunc_102

section ratFunc_101

variable {k : Type} [Field k]

theorem polynomialEqMinpoly (k : Type) [Field k] (N : ℕ) :
    ∃ f : Fin N → Polynomial k, Injective f ∧
      ∀ i, ∃ b : ValuationSubringIdealCondition_2 k, IsIntegral k b ∧ f i = minpoly k b := by
  let A : Set (ValuationSubringIdealCondition_2 k) := {b | IsIntegral k b}
  let M : Set (Polynomial k) := (fun b => minpoly k b) '' A
  have hA : A.Infinite := by
    have : IsAlgClosed (algebraicClosure k (ValuationSubringIdealCondition_2 k)) :=
      (inferInstance : IsAlgClosure k (algebraicClosure k (ValuationSubringIdealCondition_2 k))).isAlgClosed
    have hsub : Set.range (fun x : algebraicClosure k (ValuationSubringIdealCondition_2 k) => (x : ValuationSubringIdealCondition_2 k)) ⊆ A := by
      rintro _ ⟨x, rfl⟩
      exact (mem_algebraicClosure_iff.1 x.2).isIntegral
    exact Set.Infinite.mono hsub (Set.infinite_range_of_injective Subtype.val_injective)
  have hM : M.Infinite := by
    intro hfin
    apply hA
    refine (hfin.biUnion fun f _ => f.rootSet_finite (ValuationSubringIdealCondition_2 k)).subset ?_
    intro b hb
    simp only [Set.mem_iUnion]
    refine ⟨minpoly k b, ⟨b, hb, rfl⟩, ?_⟩
    rw [Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero hb, minpoly.aeval k b⟩
  let e := hM.natEmbedding
  refine ⟨fun i => (e i.val).1, fun i j h => Fin.ext (e.injective (Subtype.ext h)), fun i => ?_⟩
  obtain ⟨b, hb, hbe⟩ := (e i.val).2
  exact ⟨b, hb, hbe.symm⟩

theorem isMaximalMemP {f : Polynomial k} (hf : 0 < f.natDegree) :
    ∃ P : Ideal (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)), P.IsMaximal ∧
      Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) f ∈ P := by
  let intermediateFieldFrame := Algebra.adjoin k {existsArithmeticAbelianHeights k}
  let t0 : intermediateFieldFrame := ⟨existsArithmeticAbelianHeights k, Algebra.self_mem_adjoin_singleton k _⟩
  have htrImpl : Transcendental k (existsArithmeticAbelianHeights k) := by
    unfold existsArithmeticAbelianHeights
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) (ValuationSubringIdealCondition_2 k)).injective]
    exact RatFunc.transcendental_X
  have hnuImpl : ¬ IsUnit (Polynomial.aeval t0 f) := by
    rintro ⟨u, hu⟩
    obtain ⟨h, hh⟩ : ∃ h : Polynomial k, Polynomial.aeval (existsArithmeticAbelianHeights k) h = ((u⁻¹ : intermediateFieldFrameˣ) : intermediateFieldFrame) := by
      have := ((u⁻¹ : intermediateFieldFrameˣ) : intermediateFieldFrame).2
      change _ ∈ Algebra.adjoin k {existsArithmeticAbelianHeights k} at this
      rw [Algebra.adjoin_singleton_eq_range_aeval] at this
      obtain ⟨h, hh⟩ := this
      exact ⟨h, hh⟩
    have h1 : Polynomial.aeval (existsArithmeticAbelianHeights k) (f * h - 1) = 0 := by
      have hmul : ((u : intermediateFieldFrame) * ((u⁻¹ : intermediateFieldFrameˣ) : intermediateFieldFrame)) = 1 := u.mul_inv
      rw [hu] at hmul
      have hc := congrArg Subtype.val hmul
      rw [map_sub, map_mul, map_one, hh, ← sub_eq_zero.2 hc]
      simp [t0, intermediateFieldFrame, Polynomial.aeval_subalgebra_coe]
    have h2 : f * h - 1 = 0 := by
      by_contra hNeInProof
      exact htrImpl ⟨_, hNeInProof, h1⟩
    have h3 : IsUnit f := IsUnit.of_mul_eq_one h (sub_eq_zero.1 h2)
    have := Polynomial.natDegree_eq_zero_of_isUnit h3
    omega
  obtain ⟨P0, hP0, hAlgHomIdentity⟩ := Ideal.exists_le_maximal (Ideal.span {Polynomial.aeval t0 f})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) P0 (by
      intro x hx
      have hx0 : x = 0 := Subtype.ext (by
        have := congrArg Subtype.val ((RingHom.mem_ker).1 hx)
        exact this)
      rw [hx0]; exact P0.zero_mem)
  refine ⟨Q, hQ, ?_⟩
  have hmem : Polynomial.aeval t0 f ∈ Q.under intermediateFieldFrame := hQP ▸ hAlgHomIdentity (Ideal.subset_span rfl)
  have heq : algebraMap intermediateFieldFrame (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (Polynomial.aeval t0 f) =
      Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) f := by
    apply Subtype.ext
    rw [polynomialIdentity_213]
    simp [t0, intermediateFieldFrame, Polynomial.aeval_subalgebra_coe]
  rw [← heq]
  exact hmem

theorem minpolyLeFinrank_4 (E : IntermediateField (RatFunc k) (ValuationSubringIdealCondition_2 k))
    [FiniteDimensional (RatFunc k) E] {y : ValuationSubringIdealCondition_2 k} (isAlgebraicInProof_148 : y ∈ E)
    (hyi : IsIntegral (Polynomial k) y) :
    (minpoly (Polynomial k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions' (RatFunc k) hyi
  have h2 : (minpoly (RatFunc k) y).natDegree ≤ Module.finrank (RatFunc k) E := by
    rw [← IntermediateField.minpoly_eq (⟨y, isAlgebraicInProof_148⟩ : E)]
    exact minpoly.natDegree_le _
  rwa [h1, Polynomial.natDegree_map_eq_of_injective
    (IsFractionRing.injective (Polynomial k) (RatFunc k))] at h2

end ratFunc_101

section ratFunc_98

variable {k : Type} [Field k]

theorem evalEqZero_197 (y : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (g : Polynomial (Polynomial k))
    (hg : Polynomial.aeval (y : ValuationSubringIdealCondition_2 k) g = 0) :
    g.eval₂ (Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))).toRingHom y
      = 0 := by
  apply Subtype.ext
  have hc : (algebraMap (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (ValuationSubringIdealCondition_2 k)).comp
      (Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))).toRingHom =
      algebraMap (Polynomial k) (ValuationSubringIdealCondition_2 k) := by
    rw [algebraMapEqPolynomial_2]
    refine Polynomial.ringHom_ext (fun c => ?_) ?_
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_C]
      rfl
    · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Polynomial.aeval_X]
      rfl
  have := Polynomial.hom_eval₂ g
    (Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))).toRingHom
    (algebraMap (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (ValuationSubringIdealCondition_2 k)) y
  rw [hc] at this
  exact this.trans hg

theorem cardEqZ [Fintype k] {F : Type} [Field F] [Algebra k F]
    (f : Polynomial k) (rEqZero : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A) (b z : F)
    (hb : Polynomial.aeval b f = 0) (g : Polynomial (Polynomial k)) (hgm : g.Monic)
    (hDiscrEqOne : g.natDegree ≤ D) (hz : g.eval₂ (Polynomial.aeval b).toRingHom z = 0) :
    z ^ (Fintype.card k ^ (A * D).factorial) = z := by
  classical
  have hbiImpl : IsIntegral k b := (show IsAlgebraic k b from ⟨f, rEqZero, hb⟩).isIntegral
  let hcoordEach := IntermediateField.adjoin k {b}
  have : FiniteDimensional k hcoordEach := IntermediateField.adjoin.finiteDimensional hbiImpl
  have : Finite hcoordEach := Module.finite_of_finite k
  let _ : Fintype hcoordEach := Fintype.ofFinite _
  have hd1Impl : Fintype.card hcoordEach = Fintype.card k ^ Module.finrank k hcoordEach := Module.card_eq_pow_finrank
  have hFinrankEqBy_40 : Module.finrank k hcoordEach ≤ A := by
    rw [IntermediateField.adjoin.finrank hbiImpl]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd k b hb) rEqZero).trans hfA
  have hFinrankEqFinrankPos_16 : 0 < Module.finrank k hcoordEach := Module.finrank_pos
  let b1Impl : hcoordEach := ⟨b, IntermediateField.mem_adjoin_simple_self k b⟩
  let G := g.map (Polynomial.aeval b1Impl).toRingHom
  have monicInProof_33 : G.Monic := hgm.map _
  have hRenameIdentity : G.natDegree ≤ D := by
    rw [hgm.natDegree_map]; exact hDiscrEqOne
  have hG : Polynomial.aeval z G = 0 := by
    have hc1 : (algebraMap (↥hcoordEach) F).comp (Polynomial.aeval b1Impl).toRingHom =
        (Polynomial.aeval (R := k) b).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C]
        rfl
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
        rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc1, hz]
  have hzi : IsIntegral hcoordEach z := ⟨G, monicInProof_33, hG⟩
  let NumberFieldLamCondition := IntermediateField.adjoin hcoordEach {z}
  have : FiniteDimensional hcoordEach NumberFieldLamCondition := IntermediateField.adjoin.finiteDimensional hzi
  have : Finite NumberFieldLamCondition := Module.finite_of_finite hcoordEach
  let _ : Fintype NumberFieldLamCondition := Fintype.ofFinite _
  have hd2Impl : Fintype.card NumberFieldLamCondition = Fintype.card hcoordEach ^ Module.finrank hcoordEach NumberFieldLamCondition :=
    Module.card_eq_pow_finrank
  have hFinrankEqBy_29 : Module.finrank hcoordEach NumberFieldLamCondition ≤ D := by
    rw [IntermediateField.adjoin.finrank hzi]
    exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd hcoordEach _ hG) monicInProof_33.ne_zero).trans hRenameIdentity
  have hFinrankEqFinrankPos_14 : 0 < Module.finrank hcoordEach NumberFieldLamCondition := Module.finrank_pos
  obtain ⟨j, hj⟩ : Module.finrank k hcoordEach * Module.finrank hcoordEach NumberFieldLamCondition ∣ (A * D).factorial :=
    Nat.dvd_factorial (Nat.mul_pos hFinrankEqFinrankPos_16 hFinrankEqFinrankPos_14) (Nat.mul_le_mul hFinrankEqBy_40 hFinrankEqBy_29)
  have key := FiniteField.pow_card_pow j
    (⟨z, IntermediateField.mem_adjoin_simple_self hcoordEach _⟩ : NumberFieldLamCondition)
  rw [hd2Impl, hd1Impl, ← pow_mul, ← pow_mul, ← mul_assoc, ← hj] at key
  exact congrArg Subtype.val key

theorem cardMemP [Fintype k] (P : Ideal (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))) [P.IsMaximal]
    (f : Polynomial k) (rEqZero : f ≠ 0) (A D : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) f ∈ P)
    (y : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) (hyi : IsIntegral (Polynomial k) (y : ValuationSubringIdealCondition_2 k))
    (hyDImpl : (minpoly (Polynomial k) (y : ValuationSubringIdealCondition_2 k)).natDegree ≤ D) :
    y ^ (Fintype.card k ^ (A * D).factorial) - y ∈ P := by
  let _ : Field (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) ⧸ P) := Ideal.Quotient.field P
  let mvPowerSeries_4 : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := ⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩
  let π := Ideal.Quotient.mkₐ k P
  have hb : Polynomial.aeval (π mvPowerSeries_4) f = 0 := by
    rw [Polynomial.aeval_algHom_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.2 hfP]
  have hgm : (minpoly (Polynomial k) (y : ValuationSubringIdealCondition_2 k)).Monic := minpoly.monic hyi
  have hz : (minpoly (Polynomial k) (y : ValuationSubringIdealCondition_2 k)).eval₂ (Polynomial.aeval (π mvPowerSeries_4)).toRingHom
      (π y) = 0 := by
    have hc1 : (Polynomial.aeval (R := k) (π mvPowerSeries_4)).toRingHom =
        π.toRingHom.comp (Polynomial.aeval (R := k) mvPowerSeries_4).toRingHom := by
      refine Polynomial.ringHom_ext (fun c => ?_) ?_
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_C, AlgHom.commutes]
      · simp only [RingHom.coe_comp, comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Polynomial.aeval_X]
    rw [hc1]
    refine (Polynomial.hom_eval₂ (minpoly (Polynomial k) (y : ValuationSubringIdealCondition_2 k))
      (Polynomial.aeval (R := k) mvPowerSeries_4).toRingHom π.toRingHom y).symm.trans ?_
    rw [evalEqZero_197 y _ (minpoly.aeval _ _), map_zero]
  have key := cardEqZ f rEqZero A D hfA (π mvPowerSeries_4) (π y) hb _ hgm hyDImpl hz
  rw [← Ideal.Quotient.eq]
  simpa [π, map_pow] using key

theorem abcAndLogarithmicRadicalBoundMemOf (P : Ideal (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))) [hP : P.IsPrime]
    (O : ValuationSubring (ValuationSubringIdealCondition_2 k))
    (hO : ∀ x, x ∈ O ↔ ∃ a b : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), b ∉ P ∧ x * b = a)
    (hN : ∀ x : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), x.1 ∈ O.nonunits ↔ x ∈ P)
    (φ : ValuationSubringIdealCondition_2 k →+* ValuationSubringIdealCondition_2 k) (Q : ℕ)
    (hAbcAndLogarithmicRadicalBound : ∀ x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), φ x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))
    (hφ : ∀ x : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), (⟨φ x, hAbcAndLogarithmicRadicalBound x x.2⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) - x ^ Q ∈ P) :
    ArithmeticActionToGrpCondition O φ (· ^ Q) := by
  intro x hx
  obtain ⟨a, b, hb, hab⟩ := (hO x).1 hx
  let isLocalizationAway_4 : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := ⟨φ a, hAbcAndLogarithmicRadicalBound a a.2⟩
  let abcAndLogarithmicRadicalBound_7 : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := ⟨φ b, hAbcAndLogarithmicRadicalBound b b.2⟩
  have hBMemRoots : b ^ Q ∉ P := fun h => hb (hP.mem_of_pow_mem Q h)
  have startInProof : abcAndLogarithmicRadicalBound_7 ∉ P := by
    intro h
    apply hBMemRoots
    have : b ^ Q = abcAndLogarithmicRadicalBound_7 - (abcAndLogarithmicRadicalBound_7 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem h (hφ b)
  have sumSubtypeAddSumSubtype_2 : φ x * φ b = φ a := by rw [← map_mul, hab]
  have hRatFunc_5 : φ x ∈ O := (hO _).2 ⟨isLocalizationAway_4, abcAndLogarithmicRadicalBound_7, startInProof, sumSubtypeAddSumSubtype_2⟩
  refine ⟨hRatFunc_5, O.pow_mem hx Q, ?_⟩
  let B : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := abcAndLogarithmicRadicalBound_7 * b ^ Q
  have hB : B ∉ P := by
    intro h
    rcases hP.mem_or_mem h with h | h
    · exact startInProof h
    · exact hBMemRoots h
  let n : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := isLocalizationAway_4 * b ^ Q - a ^ Q * abcAndLogarithmicRadicalBound_7
  have hn : n ∈ P := by
    have : n = (isLocalizationAway_4 - a ^ Q) * b ^ Q - a ^ Q * (abcAndLogarithmicRadicalBound_7 - b ^ Q) := by ring
    rw [this]
    exact P.sub_mem (P.mul_mem_right _ (hφ a)) (P.mul_mem_left _ (hφ b))
  have hab' : x ^ Q * (b : ValuationSubringIdealCondition_2 k) ^ Q = (a : ValuationSubringIdealCondition_2 k) ^ Q := by rw [← mul_pow, hab]
  have hprodImpl : (φ x - x ^ Q) * (B : ValuationSubringIdealCondition_2 k) = (n : ValuationSubringIdealCondition_2 k) := by
    simp only [B, n, isLocalizationAway_4, abcAndLogarithmicRadicalBound_7, Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_pow]
    linear_combination ((b : ValuationSubringIdealCondition_2 k) ^ Q) * sumSubtypeAddSumSubtype_2 - (φ b) * hab'
  have hBSubsetO : (B : ValuationSubringIdealCondition_2 k) ∈ O :=
    (hO _).2 ⟨B, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h),
    by simp⟩
  have hv1 : O.valuation (B : ValuationSubringIdealCondition_2 k) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 hBSubsetO
    have h2 : ¬ O.valuation (B : ValuationSubringIdealCondition_2 k) < 1 := fun h => hB ((hN B).1
      ((O.mem_nonunits_iff).2 h))
    exact le_antisymm h1 (not_lt.1 h2)
  have submoduleZMod_125 : O.valuation (n : ValuationSubringIdealCondition_2 k) < 1 := (O.mem_nonunits_iff).1 ((hN n).2 hn)
  rw [O.mem_nonunits_iff]
  rw [← hprodImpl, map_mul, hv1, mul_one] at submoduleZMod_125
  exact submoduleZMod_125

end ratFunc_98

section ratFunc_104

variable {k : Type} [Field k]

theorem insertMemAbcAndLogarithmicRadical [Fintype k] (hconj : PermEquivPermPhaseData) (s : Set (ValuationSubringIdealCondition_2 k))
    (E : IntermediateField (RatFunc k) (ValuationSubringIdealCondition_2 k)) [FiniteDimensional (RatFunc k) E]
    (insertInProof_7 : insert (existsArithmeticAbelianHeights k) s ⊆ E) (P : Ideal (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))) [P.IsMaximal]
    (f : Polynomial k) (rEqZero : f ≠ 0) (A : ℕ) (hfA : f.natDegree ≤ A)
    (hfP : Polynomial.aeval (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) f ∈ P) :
    ∃ φ : ValuationSubringIdealCondition_2 k ≃ₐ[k] ValuationSubringIdealCondition_2 k, (∀ x ∈ insert (existsArithmeticAbelianHeights k) s, φ x = x) ∧
      ∃ hS : ∀ x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), φ x ∈ abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k),
        ∀ x : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k), (⟨φ x, hS x x.2⟩ : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) -
          x ^ (Fintype.card k ^ (A * Module.finrank (RatFunc k) E).factorial) ∈ P := by
  classical
  obtain ⟨p, hchar⟩ := CharP.exists k
  have hp : p.Prime := CharP.char_is_prime k p
  have : ExpChar k p := ExpChar.prime hp
  let D := Module.finrank (RatFunc k) E
  let Q := Fintype.card k ^ (A * D).factorial
  let L := perfectClosure E (ValuationSubringIdealCondition_2 k)
  have : ExpChar E p := expChar_of_injective_ringHom (algebraMap k E).injective p
  have : Algebra.IsAlgebraic E (ValuationSubringIdealCondition_2 k) := Algebra.IsAlgebraic.tower_top (K := RatFunc k) E
  have : Algebra.IsAlgebraic L (ValuationSubringIdealCondition_2 k) := Algebra.IsAlgebraic.tower_top (K := E) L
  have : IsAlgClosure L (ValuationSubringIdealCondition_2 k) := ⟨inferInstance, inferInstance⟩
  have : IsGalois L (ValuationSubringIdealCondition_2 k) := ⟨⟩
  let S := abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)
  let _ : Field (S ⧸ P) := Ideal.Quotient.field P
  have : ExpChar (S ⧸ P) p := expChar_of_injective_ringHom (algebraMap k (S ⧸ P)).injective p
  have hfix : ∀ z ∈ E, ∀ σ : ValuationSubringIdealCondition_2 k ≃ₐ[L] ValuationSubringIdealCondition_2 k, σ z = z := by
    intro z hz σ
    have hIntermediateFieldMembership : z ∈ L := by
      simpa using IntermediateField.algebraMap_mem L (⟨z, hz⟩ : E)
    exact σ.commutes (⟨z, hIntermediateFieldMembership⟩ : L)
  have hAddLeLog : ∀ c : k, algebraMap k (ValuationSubringIdealCondition_2 k) c ∈ E := fun c => by
    rw [IsScalarTower.algebraMap_apply k (RatFunc k) (ValuationSubringIdealCondition_2 k)]
    exact E.algebraMap_mem _
  have hEMembership_3 : existsArithmeticAbelianHeights k ∈ E := insertInProof_7 (Set.mem_insert _ _)
  have hstab : ∀ σ : ValuationSubringIdealCondition_2 k ≃ₐ[L] ValuationSubringIdealCondition_2 k, ∀ x ∈ S.toSubring, σ x ∈ S.toSubring :=
    fun σ x hx => abcAndLogarithmicRadicalBound_4 (σ : ValuationSubringIdealCondition_2 k →+* ValuationSubringIdealCondition_2 k)
      (fun c => hfix _ (hAddLeLog c) σ) (hfix _ hEMembership_3 σ) x hx
  let j : S.toSubring →+* S := S.toSubring.subtype.codRestrict S (fun x => x.2)
  let fr : S →+* S := (FiniteField.frobeniusAlgHom k S).toRingHom ^ (A * D).factorial
  have hfr : ∀ x : S, fr x = x ^ Q := finiteFieldEqCard_2 _
  let e : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp j
  let e' : S.toSubring →+* S ⧸ P := (Ideal.Quotient.mk P).comp (fr.comp j)
  have hagreeImpl : ∀ (x : S.toSubring) (c : L), (x : ValuationSubringIdealCondition_2 k) = algebraMap L (ValuationSubringIdealCondition_2 k) c →
      e x = e' x := by
    intro x c hxc
    obtain ⟨n, w, hw⟩ := (mem_perfectClosure_iff_pow_mem p).1 c.2
    let y : S := (j x) ^ (p ^ n)
    have isAlgebraicInProof_148 : (y : ValuationSubringIdealCondition_2 k) ∈ E := by
      have hy : (y : ValuationSubringIdealCondition_2 k) = (c : ValuationSubringIdealCondition_2 k) ^ p ^ n := by
        rw [Subalgebra.coe_pow]
        exact congrArg (fun z => z ^ p ^ n) hxc
      rw [hy, ← hw]
      exact w.2
    have hyi := isIntegralPolynomial_2 y.2
    have hres := cardMemP P f rEqZero A D hfA hfP y hyi
      (minpolyLeFinrank_4 E isAlgebraicInProof_148 hyi)
    have h1 : (Ideal.Quotient.mk P (j x) ^ Q) ^ p ^ n = (Ideal.Quotient.mk P (j x)) ^ p ^ n := by
      rw [pow_right_comm, ← map_pow, ← map_pow]
      exact Ideal.Quotient.eq.2 hres
    have h2 : Ideal.Quotient.mk P (j x) ^ Q = Ideal.Quotient.mk P (j x) :=
      iterateFrobenius_inj (S ⧸ P) p n
        (by rw [iterateFrobenius_def, iterateFrobenius_def]; exact h1)
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr, map_pow]
    exact h2.symm
  obtain ⟨σ, hσ⟩ := hconj L (ValuationSubringIdealCondition_2 k) (S ⧸ P) S.toSubring hstab e e' hagreeImpl
  refine ⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun c => hfix _ (hAddLeLog c) σ), ?_,
    fun x hx => hstab σ x hx, ?_⟩
  · intro x hx
    exact hfix x (insertInProof_7 hx) σ
  · intro x
    have h := hσ ⟨x.1, x.2⟩
    simp only [e, e', RingHom.coe_comp, comp_apply, hfr] at h
    rw [← Ideal.Quotient.eq]
    exact h.symm

end ratFunc_104

theorem hconjIntermediateField : ArithmeticAbelianHeightsCondition_114 := by
  intro hconj hloc k _ _ s N hs
  classical
  let E := IntermediateField.adjoin (RatFunc k) (insert (existsArithmeticAbelianHeights k) s)
  have : Finite (insert (existsArithmeticAbelianHeights k) s : Set (ValuationSubringIdealCondition_2 k)) := (hs.insert _).to_subtype
  have : FiniteDimensional (RatFunc k) E :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  obtain ⟨f, hfinj, hfb⟩ := polynomialEqMinpoly k N
  choose b hbiImpl hTranscendentalDistinct using hfb
  let A := Finset.univ.sup (fun i => (f i).natDegree)
  have hfA : ∀ i, (f i).natDegree ≤ A := fun i =>
    Finset.le_sup (f := fun i => (f i).natDegree) (Finset.mem_univ i)
  have rEqZero : ∀ i, f i ≠ 0 := fun i => by rw [hTranscendentalDistinct i]; exact minpoly.ne_zero (hbiImpl i)
  have hfdegImpl : ∀ i, 0 < (f i).natDegree := fun i => by
    rw [hTranscendentalDistinct i]; exact minpoly.natDegree_pos (hbiImpl i)
  choose P hPmax hfP using fun i => isMaximalMemP (hfdegImpl i)
  have hL := fun i => hloc k (existsArithmeticAbelianHeights k) (P i) (Or.inl rfl) (hPmax i)
  choose c hc using fun i => (hL i).1 ⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩
  choose O hO hN using fun i => (hL i).2
  have insertInProof_7 : insert (existsArithmeticAbelianHeights k) s ⊆ E := IntermediateField.subset_adjoin _ _
  have hfr := fun i => @insertMemAbcAndLogarithmicRadical k _ _ hconj s E _ insertInProof_7 (P i) (hPmax i) (f i)
    (rEqZero i) A (hfA i) (hfP i)
  choose φ ratFunc_97 hAbcAndLogarithmicRadicalBound hφ using hfr
  have oneLeExpExp : ∀ i, Polynomial.aeval (c i : ValuationSubringIdealCondition_2 k) (f i) = 0 := by
    intro i
    let mvPowerSeries_4 : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k) := ⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩
    have hmemP : Polynomial.aeval (c i) (f i) ∈ P i := by
      obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (c i) mvPowerSeries_4
        ((f i).map (algebraMap k (abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k))))
      rw [Polynomial.eval_map_algebraMap, Polynomial.eval_map_algebraMap] at hr
      have hsplit : Polynomial.aeval (c i) (f i) =
          (Polynomial.aeval (c i) (f i) - Polynomial.aeval mvPowerSeries_4 (f i)) +
            Polynomial.aeval mvPowerSeries_4 (f i) := by
        ring
      rw [hsplit, hr]
      refine (P i).add_mem ((P i).mul_mem_right r ?_) (hfP i)
      have := (P i).neg_mem (hc i).2
      rwa [neg_sub] at this
    have halg : IsAlgebraic k ((Polynomial.aeval (c i) (f i) : abc_and_logarithmicRadicalBound (existsArithmeticAbelianHeights k)) : ValuationSubringIdealCondition_2 k) := by
      rw [polynomialIdentity_213]
      exact ((mem_integralClosure_iff _ _).1 (adjoin_le_integralClosure (hc i).1.isIntegral
        (Polynomial.aeval_mem_adjoin_singleton k _))).isAlgebraic
    have h0 := zEqZero_20 (hPmax i).ne_top halg hmemP
    have := congrArg Subtype.val h0
    rwa [polynomialIdentity_213] at this
  have hminImpl : ∀ i, f i = minpoly k (c i : ValuationSubringIdealCondition_2 k) := fun i =>
    minpoly.eq_of_irreducible_of_monic (by rw [hTranscendentalDistinct i]; exact minpoly.irreducible (hbiImpl i))
      (oneLeExpExp i) (by rw [hTranscendentalDistinct i]; exact minpoly.monic (hbiImpl i))
  refine ⟨(A * Module.finrank (RatFunc k) E).factorial, fun i => (c i : ValuationSubringIdealCondition_2 k), O, φ,
    Nat.factorial_pos _, ?_, fun i => ⟨(hc i).1, ?_, ?_, ratFunc_97 i, ?_⟩⟩
  · intro i j hij
    apply hfinj
    rw [hminImpl i, hminImpl j]
    simp only at hij
    rw [hij]
  · intro y hy
    exact (hO i y).2 ⟨⟨y, hy⟩, 1, fun h => (hPmax i).ne_top ((Ideal.eq_top_iff_one _).2 h),
      by simp⟩
  · exact (hN i (⟨existsArithmeticAbelianHeights k, abcAndLogarithmicRadicalBound_5⟩ - c i)).2 (hc i).2
  · exact abcAndLogarithmicRadicalBoundMemOf (P i) (O i) (hO i) (hN i) (φ i : ValuationSubringIdealCondition_2 k →+* ValuationSubringIdealCondition_2 k) _
      (hAbcAndLogarithmicRadicalBound i) (hφ i)

end Arithmetic.AbelianHeights.Semiabelian
