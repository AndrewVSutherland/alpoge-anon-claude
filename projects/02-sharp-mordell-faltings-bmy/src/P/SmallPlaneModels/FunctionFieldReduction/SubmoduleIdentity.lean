module
public import P.SmallPlaneModels.FunctionFieldReduction.Subring
public import P.SmallPlaneModels.FunctionFieldReduction.FinrankGtPow
public import P.SmallPlaneModels.ChartEquations.Isomorphic2

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open AlgebraicFunctionFields.V FunctionFieldDifferentials IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L cardFactorial FrameCondition : Type} [Field k] [Field L] [Algebra k L] [Field cardFactorial] [Field FrameCondition] [Algebra cardFactorial FrameCondition]

theorem aevalAevalEqZ {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem aevalAevalDistinct_2 {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := aevalAevalEqZ ha
  obtain ⟨q, rfl⟩ := aevalAevalEqZ hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem submoduleIdentity_115 (V : ValuationSubring k) (r : V →+* cardFactorial) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {submoduleInProof_41 yb : FrameCondition}
    (h : TranscendentalTranscendentalMonic x y (G.map (mapRingHom (algebraMap V k))))
    (hb : TranscendentalTranscendentalMonic submoduleInProof_41 yb (G.map (mapRingHom r))) :
    ∃ R : NumberFieldFinrankCondition k L cardFactorial FrameCondition, R.valuationSubringInProof_11 = V ∧ (∀ a : V, R.cardFactorial_5 a = r a) ∧ y ∈ R.W ∧
      R.existsPresheafStalk x = submoduleInProof_41 ∧ R.existsPresheafStalk y = yb ∧ R.MemTranscendentalTranscendentalData x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have monicInProof_33 : G.Monic := monic_of_injective hinj h.monic
  have hMapRingHomEqNatDegree : (G.map (mapRingHom f)).natDegree = G.natDegree := monicInProof_33.natDegree_map _
  have hMapRingHomEqNatDegree_2 : (G.map (mapRingHom r)).natDegree = G.natDegree := monicInProof_33.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let evalIdentity_80 : V[X][Y] →+* FrameCondition :=
    (aevalAeval submoduleInProof_41 yb : cardFactorial[X][Y] →ₐ[cardFactorial] FrameCondition).toRingHom.comp (mapRingHom (mapRingHom r))
  have logHeightLeFinrank : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have hEvalIdentityEqAevalAeval : ∀ u, evalIdentity_80 u = aevalAeval submoduleInProof_41 yb (u.map (mapRingHom r)) := fun _ => rfl
  have hkerImpl : ∀ u, ev u = 0 → evalIdentity_80 u = 0 := by
    intro u hu
    have hdivImpl := modByMonic_add_div u G
    have hmodImpl : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.uEqZero
      · rw [degree_map_eq_of_injective hinj, hMapRingHomEqNatDegree]
        exact (degree_modByMonic_lt _ monicInProof_33).trans_eq (degree_eq_natDegree monicInProof_33.ne_zero)
      · have h1 := congrArg ev hdivImpl
        rw [map_add, map_mul, hu, logHeightLeFinrank G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← logHeightLeFinrank]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at hmodImpl
    rw [← hdivImpl, hmodImpl, zero_add, map_mul, hEvalIdentityEqAevalAeval G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have hkerImpl_2 : RingHom.ker ev.rangeRestrict ≤ RingHom.ker evalIdentity_80 := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact hkerImpl u (congrArg Subtype.val hu)
  let ρ : A →+* FrameCondition := ev.rangeRestrict.liftOfSurjective hsurj ⟨evalIdentity_80, hkerImpl_2⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = evalIdentity_80 u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hPolynomialEqMvPolynomial : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [logHeightLeFinrank]; simp [hf]
  have hEvalIdentityEqAlgebraMap : ∀ a : V, evalIdentity_80 (C (C a)) = algebraMap cardFactorial FrameCondition (r a) := fun a => by
    rw [hEvalIdentityEqAevalAeval]; simp
  have hAlgebraMapMemA : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), hPolynomialEqMvPolynomial a⟩
  have algebraMapInProof_170 : ∀ a : V, ρ ⟨algebraMap k L a, hAlgebraMapMemA a⟩ = algebraMap cardFactorial FrameCondition (r a) := fun a => by
    rw [← hEvalIdentityEqAlgebraMap, ← hρ]
    congr 1
    exact Subtype.ext (hPolynomialEqMvPolynomial a).symm
  have hLbImpl : ∀ g : FrameCondition, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := aevalAevalDistinct_2 hb.intermediateFieldEqTop g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, hEvalIdentityEqAevalAeval]; exact hq
    · rw [hρ, hρ, hEvalIdentityEqAevalAeval, hEvalIdentityEqAevalAeval]
  have evalEqNatDegree : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), evalIdentity_80 u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set matrixInProof_61 := G.map (mapRingHom f) with hEBound_2
    set p' := p %ₘ matrixInProof_61 with algebraMapScaleRoots
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p matrixInProof_61)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have hHpDistinct : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have hInrIdentity_19 : p'.degree < G.natDegree := by
      rw [← hMapRingHomEqNatDegree]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hHpDistinct (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun mulIdentity_23 => V.valuation ((p'.coeff mulIdentity_23.1).coeff mulIdentity_23.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with hCEqAdd
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with rangePolynomial_2
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [rangePolynomial_2, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have hvImpl : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ hvImpl
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have hQ1Impl : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [hEvalIdentityEqAevalAeval] at h0
      have hz := hb.uEqZero ?_ h0
      · have h2 := congrArg (fun P : cardFactorial[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, hQ1Impl, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [hMapRingHomEqNatDegree_2]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [rangePolynomial_2, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := hInrIdentity_19
    · rw [logHeightLeFinrank, hQ, rangePolynomial_2, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := aevalAevalDistinct_2 h.intermediateFieldEqTop g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := evalEqNatDegree p hp
    obtain ⟨c₂, lamSubmodule, hu₂, e₂⟩ := evalEqNatDegree q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict lamSubmodule, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, hVarsSubsetV, houseCoeff, hRA⟩ := existsCardFactorial_2 V r hr hr₀ A ρ hAlgebraMapMemA algebraMapInProof_170 hL hLbImpl
  have hres : ∀ u, ev u ∈ R.W ∧ R.existsPresheafStalk (ev u) = evalIdentity_80 u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [logHeightLeFinrank]; simp
  have hy : ev Y = y := by rw [logHeightLeFinrank]; simp
  have hxb : evalIdentity_80 (C X) = submoduleInProof_41 := by rw [hEvalIdentityEqAevalAeval]; simp
  have hyb : evalIdentity_80 Y = yb := by rw [hEvalIdentityEqAevalAeval]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨hyWImpl, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at hyWImpl hyr
  rw [hyb] at hyr
  refine ⟨R, hVarsSubsetV, houseCoeff, hyWImpl, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, hMapRingHomEqNatDegree_2, hMapRingHomEqNatDegree]

end Arithmetic.CurveReduction
