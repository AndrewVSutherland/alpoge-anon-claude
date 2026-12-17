import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.SeparableDerivations.TopL
import P.TranscendenceValuations.ComputableDegreeBounds.IntermediateFieldRangeSubsetIff
set_option autoImplicit false

namespace UniformPoints.FiniteRangeIntermediateFieldTheory
section
open IntermediateField GT ValuationHeightToolkit UniformBoundedness.ReductionModP.J Set Filter UniformBounds

theorem frames {k K σ ι : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] [Finite ι] (D : σ → Derivation k K K)
    {m : ℕ} (hm : 0 < m) (g : ι → K) (i₀ : ι) (h0 : g i₀ ≠ 0) (h : ∀ i O, Over k O → BoundedByJacobianPower D O m (g i) 1) :
    ∃ U : Finset (σ → K), (∀ u ∈ U, evalInProof D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧ ∀ O : ValuationSubring K, Over k O →
      ∃ u ∈ U, (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / evalInProof D u ^ m ∈ O := by
  classical
  obtain ⟨U, hU⟩ := UniformBoundedness.Val.existsValuationSubringAlgebraMap (k := k) (fun (u : σ → K) (O : ValuationSubring K) => (evalInProof D u ≠ 0 ∧ ∀ j, u j ≠ 0) ∧
    (∀ j, u j ∈ O ∧ (u j)⁻¹ ∈ O) ∧ ∀ i, g i / evalInProof D u ^ m ∈ O) fun O hO => by
      have : Nonempty ι := ⟨i₀⟩
      obtain ⟨i₁, h1⟩ := Finite.exists_max fun i => O.valuation (g i)
      obtain ⟨u, hu, hg⟩ := h i₁ O hO
      rw [one_mul] at hg
      let u' : σ → K := fun j => if O.valuation (u j) = 1 then u j else 1 + u j
      have e : evalInProof D u' = evalInProof D u := congrArg Matrix.det (Matrix.ext fun a b => by
        simp only [Matrix.of_apply, u']
        split_ifs <;> simp)
      have v : ∀ j, O.valuation (u' j) = 1 := fun j => by
        simp only [u']
        split_ifs with hj
        · exact hj
        · exact O.valuation.map_one_add_of_lt (lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (hu j)) hj)
      have j0Impl : evalInProof D u ≠ 0 := fun z => h0 (by
        have := (h1 i₀).trans hg
        rwa [z, map_zero, zero_pow hm.ne', le_zero_iff, map_eq_zero] at this)
      refine ⟨u', range u' ∪ range (fun j => (u' j)⁻¹) ∪ range fun i => g i / evalInProof D u' ^ m,
        ((finite_range _).union (finite_range _)).union (finite_range _), ?_, fun O' hT => ⟨⟨e ▸ j0Impl, fun j z => ?_⟩,
          fun j => ⟨hT (.inl (.inl ⟨j, rfl⟩)), hT (.inl (.inr ⟨j, rfl⟩))⟩, fun i => hT (.inr ⟨i, rfl⟩)⟩⟩
      · rintro _ ((⟨j, rfl⟩ | ⟨j, rfl⟩) | ⟨i, rfl⟩) <;> refine (O.valuation_le_one_iff _).1 ?_
        · exact (v j).le
        · rw [map_inv₀, v j, inv_one]
        · rw [map_div₀, map_pow, e]
          exact div_le_one_of_le₀ ((h1 i).trans hg) zero_le
      · have := v j
        rw [z, map_zero] at this
        exact zero_ne_one this
  refine ⟨U.filter fun u => evalInProof D u ≠ 0 ∧ ∀ j, u j ≠ 0, fun u hu => (Finset.mem_filter.1 hu).2, fun O hO => ?_⟩
  obtain ⟨u, hu, h1, h2⟩ := hU O hO
  exact ⟨u, Finset.mem_filter.2 ⟨hu, h1⟩, h2⟩

theorem smoothHypersurfacesEqEval {k L : Type} [Field k] [Field L] [Algebra k L] {n : ℕ} (D : Fin n → Derivation k L L) (u : Fin n → L) :
    SmoothHypersurfaces.EffectiveFormImpl.arithmeticEqMvPolynomial u (fun a i => D a (u i)) = (∏ i, (u i)⁻¹) * evalInProof D u := by
  rw [evalInProof, ← Matrix.det_mul_row]
  exact congrArg Matrix.det (Matrix.ext fun a b => div_eq_inv_mul _ _)

theorem valuationLtOne {k L : Type} [Field k] [Field L] [Algebra k L] {n m : ℕ} {D : Fin n → Derivation k L L} {g : L} (h : Regular D m g) :
    TwoFamGenSymData D m (fun _ => 1) g := fun O d => by
  obtain ⟨a, u, rfl⟩ := h O d.1 d.2
  refine ⟨fun i => u i, fun i => (u i).2, ?_⟩
  rw [map_mul, map_pow]
  exact mul_le_mul' (O.valuation_le_one a) le_rfl
end

theorem prodIdentity_3 (coeffMembership : UniformBounds.OverRelativeInequalityAtCondition) (sz : SmoothHypersurfaces.EffectiveFormImpl.SizedImpl) (cc : SmoothHypersurfaces.EffectiveFormImpl.CharZeroValuationSubringCondition_20) : UniformPoints.submoduleInProof_33 := by
  rintro E W _ _ ⟨fg, p, z, D, m, g, tb, du, m0, g0Impl, tendstoGtAtTop, r1⟩ logLeNatAbs
  refine tb.isEmpty_iff_isAlgebraic.1 ⟨fun i₀ => ?_⟩
  have algebraMapInProof_173 : ∀ a b, D a (z b) = if a = b then 1 else 0 := fun a b => (Matrix.ext_iff.2 du a b).trans Matrix.one_apply
  have z0 : ∀ a, z a ≠ 0 := tb.1.ne_zero
  obtain ⟨U, hU, hO⟩ := frames D m0 (fun i : Option (Fin p) => g * i.elim 1 z) none (mul_ne_zero g0Impl one_ne_zero) fun i O o =>
    coeffMembership ℚ W fg (Fin p) z D ⟨fg, tb, algebraMapInProof_173⟩ m m0 _ (valuationLtOne (by cases i; exacts [(mul_one g).symm ▸ tendstoGtAtTop, r1 _])) O o
  obtain ⟨c, u, -, powIdentity_6⟩ := U.finite_toSet.fin_param
  have mu := fun j => hU (u j) (powIdentity_6.le ⟨j, rfl⟩)
  have e1 := Filter.eventually_all.2 fun j => Filter.eventually_all.2 fun i =>
    ((sz (Fin p) W z (u j i)).2 (tb.isAlgebraic_field.isAlgebraic _)).2 D algebraMapInProof_173
  have e2 := cc Unit _ W c (fun _ => 0) (fun j => SmoothHypersurfaces.EffectiveFormImpl.factorialBound (SmoothHypersurfaces.EffectiveFormImpl.arithmeticEqMvPolynomial (u j) (fun a i => D a (u j i)) ^ m / g) z (u j) 1) (fun _ _ => 0)
    fun O o _ => by
      obtain ⟨_, mv, a, b⟩ := hO O o
      obtain ⟨j, rfl⟩ := powIdentity_6.ge mv
      refine ⟨j, fun k _ => ?_⟩
      rw [smoothHypersurfacesEqEval]
      exact ProdInvDistribInvLeOneTheory.oneLeValuation (mu j).2 (mu j).1 g0Impl z0 a b k
  obtain ⟨b, ⟨h1, h2⟩, h3⟩ := ((e1.and e2).and (Filter.eventually_ge_atTop (p + c + m))).exists
  exact logLeNatAbs b m p c z u g ⟨i₀.pos, by omega, by omega, by omega, fun P _ => ProdInvDistribInvLeOneTheory.vEqAlgebraicIndependent tb.1 P, g0Impl, z0, fun j a i => D a (u j i),
    fun j => ⟨(smoothHypersurfacesEqEval D (u j)).trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((mu j).2 i)) (mu j).1), h1 j⟩, h2⟩

end UniformPoints.FiniteRangeIntermediateFieldTheory
