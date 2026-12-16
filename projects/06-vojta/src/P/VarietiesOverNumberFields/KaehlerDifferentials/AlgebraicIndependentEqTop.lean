module
public import P.VarietiesOverNumberFields.KaehlerDifferentials.ComputableCondition2
public import P.FaltingsHeightBounds.ThetaAffineCharts.IntermediateFieldAdjoin
public import P.FaltingsHeightBounds.ThetaAffineCharts.ExistsBasisLinearIndependent
public import P.FaltingsHeightBounds.ThetaAffineCharts.FormallyEtaleOfIsSeparable

@[expose] public section

noncomputable section

namespace Arithmetic.V.SchemeSetting

open AlgebraicGeometry NumberField Module MvPolynomial Arithmetic.V.EffectiveForm SchemeToBaseSpecToBaseData

private theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded g P) : Bounded g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem boundedDegreeEqAeval {σ : Type} (P : MvPolynomial σ ℤ) : ∃ g, Bounded g P :=
  ⟨P.totalDegree + ∑ a ∈ P.support, (P.coeff a).natAbs,
    ⟨Nat.le_add_right _ _, (Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_left _ _))⟩⟩

private def intermediateFieldInProof_70 {τ K : Type} [Field K] [CharZero K] (w : τ → K) :
    IntermediateField ℚ K where
  carrier := {x | ∃ a b : MvPolynomial τ ℤ, aeval w b ≠ 0 ∧ aeval w b * x = aeval w a}
  mul_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * a', b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  add_mem' := by
    rintro x y ⟨a, b, hb, hx⟩ ⟨a', b', hb', hy⟩
    refine ⟨a * b' + a' * b, b * b', by simpa using mul_ne_zero hb hb', ?_⟩
    simp only [map_mul, map_add]
    rw [← hx, ← hy]
    ring
  algebraMap_mem' := by
    intro q
    refine ⟨C q.num, C (q.den : ℤ), ?_, ?_⟩
    · simp
    · have : (q.den : K) ≠ 0 := by exact_mod_cast q.den_ne_zero
      simp only [map_natCast, eq_ratCast, Rat.cast_def, eq_intCast, map_intCast]
      field_simp
  inv_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    by_cases h0 : x = 0
    · subst h0
      exact ⟨0, 1, by simp, by simp⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← hx]
        exact mul_ne_zero hb h0
      · rw [← hx]
        field_simp

theorem existsQuotOfSize {τ K : Type} [Field K] [CharZero K] {w : τ → K}
    (hw : IntermediateField.adjoin ℚ (Set.range w) = ⊤) (x : K) : ∃ g, QuotOfSize g w x := by
  have hle : IntermediateField.adjoin ℚ (Set.range w) ≤ intermediateFieldInProof_70 w := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  obtain ⟨a, b, hb, hab⟩ : x ∈ intermediateFieldInProof_70 w := hle (hw ▸ IntermediateField.mem_top)
  obtain ⟨ga, hga⟩ := boundedDegreeEqAeval a
  obtain ⟨gb, hgb⟩ := boundedDegreeEqAeval b
  exact ⟨max ga gb, a, b, boundedDegree (le_max_left _ _) hga,
    boundedDegree (le_max_right _ _) hgb, hb, hab⟩

theorem coordIdentity_10 {k : Type} [Field k] [NumberField k] (V : SchemeToBaseSpecToBaseData k)
    (θ : 𝓞 k) (i : Fin (V.M + 1)) : V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 i) = V.coord i / V.coord 0 := by
  have h2 : (2 * (i : ℕ)) % 2 = 0 := Nat.mul_mod_right 2 _
  have h3 : (⟨2 * (i : ℕ) / 2, by omega⟩ : Fin (V.M + 1)) = i := Fin.ext (by simp)
  simp only [SchemeToBaseSpecToBaseData.isHomogeneousEqEval_2, isLtAlgebraMap, arithmeticSchemeSetting_2, h2, pow_zero, mul_one]
  rw [h3]


private theorem isTranscendenceBasisInProof_27 {ι ι' F E : Type} [Field F] [Field E]
    [Algebra F E] {x : ι → E} {y : ι' → E} (hx : IsTranscendenceBasis F x)
    (e : ι' → ι) (he : Function.Bijective e) (hy : y = x ∘ e) : IsTranscendenceBasis F y := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  have hr : Set.range y = Set.range x := by rw [hy, he.surjective.range_comp]
  refine ⟨hy ▸ hx.1.comp e he.injective, ?_⟩
  rw [hr]
  exact hx.isAlgebraic

theorem algebraicIndependentEqTop (hK : RankDimCondition_2) {k : Type} [Field k]
    [NumberField k] (V : SchemeToBaseSpecToBaseData k) (θ : 𝓞 k)
    (hθ : IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) = ⊤) :
    ∃ T : Fin V.dim → Fin (V.M + 1),
      AlgebraicIndependent ℚ (fun l => V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 (T l))) ∧
      (∀ b, ∃ g, AlgOfSize g (fun l => V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 (T l))) (V.isHomogeneousEqEval_2 θ b)) ∧
      Submodule.span V.K (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)) = ⊤ := by
  set S : Set V.K := Set.range fun i : Fin (V.M + 1) => V.coord i / V.coord 0
  have hgen : IntermediateField.adjoin k S = ⊤ := by
    have hle : IntermediateField.adjoin ℚ (Set.range (V.isHomogeneousEqEval_2 θ)) ≤
        (IntermediateField.adjoin k S).restrictScalars ℚ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      change V.isHomogeneousEqEval_2 θ j ∈ IntermediateField.adjoin k S
      exact mul_mem (IntermediateField.subset_adjoin k S ⟨_, rfl⟩)
        (pow_mem (IntermediateField.algebraMap_mem _ _) _)
    rw [eq_top_iff]
    intro x _
    exact hle (hθ ▸ IntermediateField.mem_top)
  have : Algebra.IsAlgebraic (Algebra.adjoin k S) V.K := by
    refine ⟨fun x => ?_⟩
    have hx : x ∈ IntermediateField.adjoin k S := hgen ▸ IntermediateField.mem_top
    exact IntermediateField.isAlgebraic_adjoin_iff.1
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k S))
  obtain ⟨t, htS, htbImpl⟩ := exists_isTranscendenceBasis_subset (R := k) S
  have htf : t.Finite := (Set.finite_range _).subset htS
  have := htf.fintype
  set g := Fintype.card t
  let e : t ≃ Fin g := Fintype.equivFin t
  let x : Fin g → V.K := fun j => (e.symm j : V.K)
  have hxb : IsTranscendenceBasis k x :=
    isTranscendenceBasisInProof_27 htbImpl e.symm e.symm.bijective rfl
  have hsep : Arithmetic.AbelianHeights.IsTranscendenceBasisIsSeparable k x := by
    refine ⟨hxb, ?_⟩
    have := hxb.isAlgebraic_field
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, hspImpl⟩ := Arithmetic.AbelianHeights.intermediateFieldAdjoin_3 Arithmetic.AbelianHeights.existsBasisLinearIndependent
    Arithmetic.AbelianHeights.formallyEtaleOfIsSeparable k V.K g x hsep
  have hg : g = V.dim := by
    have h1 := rank_eq_card_basis (Basis.mk hli hspImpl.ge)
    rw [hK k V, Fintype.card_fin] at h1
    exact_mod_cast h1.symm
  choose powerSeries hT0Impl using fun j => htS (e.symm j).2
  have hy : (fun l => V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 (powerSeries (Fin.cast hg.symm l)))) =
      x ∘ Fin.cast hg.symm := by
    funext l
    rw [coordIdentity_10]
    exact hT0Impl _
  have hyb : IsTranscendenceBasis k
      (fun l => V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 (powerSeries (Fin.cast hg.symm l)))) :=
    isTranscendenceBasisInProof_27 hxb _ (finCongr hg.symm).bijective hy
  have hyQ := (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hyb
  refine ⟨fun l => powerSeries (Fin.cast hg.symm l), hyQ.1, ?_, ?_⟩
  · intro b
    have hnot : ¬ AlgebraicIndependent ℤ (fun o : Option (Fin V.dim) => o.elim (V.isHomogeneousEqEval_2 θ b)
        (fun l => V.isHomogeneousEqEval_2 θ (arithmeticSchemeSetting_2 (powerSeries (Fin.cast hg.symm l))))) := by
      intro h
      have : Algebra.IsAlgebraic ℤ ℚ := IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
      exact (AlgebraicIndependent.option_iff.1 (h.extendScalars ℚ)).2
        (hyQ.isAlgebraic.isAlgebraic _)
    rw [AlgebraicIndependent, injective_iff_map_eq_zero] at hnot
    push Not at hnot
    obtain ⟨H, hH0, hAlgebraMapDistinct⟩ := hnot
    obtain ⟨g', hg'⟩ := boundedDegreeEqAeval H
    exact ⟨g', H, hAlgebraMapDistinct, hg', hH0⟩
  · have hr : (Set.range fun l =>
        KaehlerDifferential.D k V.K (V.coord (powerSeries (Fin.cast hg.symm l)) / V.coord 0)) =
        Set.range fun j => KaehlerDifferential.D k V.K (x j) := by
      rw [← ((finCongr hg.symm).bijective).surjective.range_comp
        (fun j => KaehlerDifferential.D k V.K (x j))]
      congr 1
      funext l
      exact congrArg _ (hT0Impl _)
    rw [hr]
    exact hspImpl

end Arithmetic.V.SchemeSetting
