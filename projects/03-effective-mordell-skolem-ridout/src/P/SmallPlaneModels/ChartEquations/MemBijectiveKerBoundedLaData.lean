module
public import P.SmallPlaneModels.ChartEquations.LaK
public import P.SmallPlaneModels.ChartEquations.OneMemZeroMemMem
public import P.SmallPlaneModels.ChartEquations.ElimAevalAeval

@[expose] public section

noncomputable section

namespace Arithmetic.CurveReduction

open NumberField AbcStatement Polynomial AlgebraicFunctionFields.V FunctionFieldDifferentials
open scoped Polynomial.Bivariate

variable {g d : ℕ} {Ω : Type} {X : Ω → BaseRedAlgebraMapOnFunData g d} {J : Ω → ℝ} {e : ∀ o, Fin (corollariesLogCotangent g d) → (X o).K} {c : ℕ}
  {la la' : Fin 3 → Fin (corollariesLogCotangent g d) → Fin (c + 1)}

variable (X J e la) in
structure MemBijectiveKerBoundedLaData (k : ℕ) (s : ∀ o, (X o).K) : Prop where
  mem : ∀ o, s o ∈ (X o).bijectiveKer k
  bounded : (fun o => s o / derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k) ∈
    subringInProof_64 (fun o => (X o).F) J (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la))
      fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)

variable (hg : 2 ≤ g) (he : ∀ o, (X o).SpanEqSubmoduleSpanReductionData (J o) (e o))
include hg he

theorem MemBijectiveKerBoundedLaData.mvPolynomialIdentity_29 (h : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G)
    {G' : (subringInProof_31 (fun o => (X o).F) J)[X][Y]}
    (h' : ∀ o, (X o).AlgebraMapMapRingHomCondition (e o) la' (G'.map (mapRingHom (subringInProof_31.valueImpl o)))) {k : ℕ} (hk : 0 < k)
    {s : ∀ o, (X o).K} (hs : MemBijectiveKerBoundedLaData X J e la k s) :
    ∃ N : (subringInProof_31 (fun o => (X o).F) J)[X][Y], N.degree < (8 * g - 8 : ℕ) ∧
      CoeffCondition_5 (k * (8 * g - 8) ^ 2) N ∧ ∀ o, (X o).DegreeLtDegreeCoeffConditionLaData (arithmeticInProof_6 (arithmeticInProof_11 (e o) la'))
        (arithmeticInProof_10 (arithmeticInProof_11 (e o) la')) (G'.map (mapRingHom (subringInProof_31.valueImpl o))) k (s o)
        (N.map (mapRingHom (subringInProof_31.valueImpl o))) := by
  obtain ⟨MatrixAevalIffCondition, -, -, hBaseMembership⟩ := existsSubringMonic hg he h
  have hG := fun o => (hBaseMembership o).fieldIdentity_2
  obtain ⟨hu', hv'⟩ := laGt hg he h la'
  have hD := subringInProof_64.oneMemZeroMemMem hG (fun o => derivationRatFunc (X o).F (X o).x) hu'
  have hY := subringInProof_64.subringMembership_22 hu' hv' (derivative G')
  have hw := subringInProof_64.presheafMemLocalRing (mul_mem hs.bounded (pow_mem hY (k * (8 * g - 8)))) (pow_mem hD k)
  have hN : ∀ o, ∃ q : (X o).F[X][Y], q.degree < (8 * g - 8 : ℕ) ∧ CoeffCondition_5 (k * (8 * g - 8) ^ 2) q ∧
      (s / (fun o => derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k) *
        (fun o => subringInProof_132 (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la')) (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la')) o
          (derivative G')) ^ (k * (8 * g - 8)) /
        (fun o => derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la')) /
          derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la))) ^ k) o =
        aevalAeval (arithmeticInProof_6 (arithmeticInProof_11 (e o) la')) (arithmeticInProof_10 (arithmeticInProof_11 (e o) la')) q := by
    intro o
    obtain ⟨N, hN⟩ := (h' o).existsCharZeroCharZeroOfInjective hg hk (hs.mem o)
    refine ⟨N, hN.degree_lt, hN.coeffCondition_5, ?_⟩
    obtain ⟨G, hMapRingHomIdentity⟩ := h o
    have h1 := hMapRingHomIdentity.lamNeZero.2.2
    have h2 := (h' o).lamNeZero.2.2
    have he := hN.eq
    simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, subringEqAevalAeval, ← derivative_map]
    rw [eq_comm, ← mul_left_inj' (pow_ne_zero k h2), he]
    simp only [div_pow]
    field_simp
  obtain ⟨q, hq, coeffCondition_101, hqe⟩ := subringInProof_64.degreeIdentity_9 hG hu' hv' hw hN
  refine ⟨q, hq, coeffCondition_101, fun o => ⟨(degree_map_le).trans_lt hq, coeffCondition_101.map _, ?_⟩⟩
  obtain ⟨G, hMapRingHomIdentity⟩ := h o
  have h1 := hMapRingHomIdentity.lamNeZero.2.2
  have h2 := (h' o).lamNeZero.2.2
  have hq := hqe o
  simp only [Pi.mul_apply, Pi.pow_apply, subringEqAevalAeval] at hq
  rw [derivative_map, ← hq]
  simp only [div_pow]
  field_simp

theorem linearIndependentEqBijectiveKer_2 (h : ∀ o, ∃ G G', (X o).AlgebraMapMapRingHomCondition (e o) la G ∧ (X o).AlgebraMapMapRingHomCondition (e o) la' G' ∧
      (X o).ElimCondition_2 (e o) la la' G G') {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : Fin ((2 * k - 1) * (g - 1)) → ∀ o, (X o).K, (∀ a, MemBijectiveKerBoundedLaData X J e la k (b a)) ∧ ∀ o,
      LinearIndependent (X o).F (fun a => b a o) ∧
        Submodule.span (X o).F (Set.range fun a => b a o) = (X o).bijectiveKer k := by
  have hla : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have hProdMemLa : ∀ o, ∃ G', (X o).AlgebraMapMapRingHomCondition (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨MatrixAevalIffCondition, -, -, hBaseMembership⟩ := existsSubringMonic hg he hla
  have hG := fun o => (hBaseMembership o).fieldIdentity_2
  obtain ⟨hHeValuationBound, -, -, hArtinLSeriesIdentity_7⟩ := existsSubringMonic hg he hProdMemLa
  have hcov : ∀ o, (X o).ElimCondition_2 (e o) la la' (MatrixAevalIffCondition.map (mapRingHom (subringInProof_31.valueImpl o)))
      (hHeValuationBound.map (mapRingHom (subringInProof_31.valueImpl o))) := fun o => by
    obtain ⟨G, G', h1, h2, h3⟩ := h o
    rwa [h1.fieldIdentity_2.isomorphicImpl (hBaseMembership o).fieldIdentity_2, h2.fieldIdentity_2.isomorphicImpl (hArtinLSeriesIdentity_7 o).fieldIdentity_2] at h3
  obtain ⟨hu', hv'⟩ := laGt hg he hla la'
  have hq := subringInProof_64.oneMemZeroMemMem hG (fun o => derivationRatFunc (X o).F (X o).x) hu'
  have hY := subringInProof_64.evalBoundInProof_2 (F := fun o => (X o).F) (H := J) (x := fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la))
    (y := fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) (derivative MatrixAevalIffCondition)
  have hY' := subringInProof_64.subringMembership_22 hu' hv' (derivative hHeValuationBound)
  have hmono : ∀ {u v : ∀ o, (X o).K} {D n : ℕ} (t : Fin (D + 1) × Fin n),
      u ∈ subringInProof_64 (fun o => (X o).F) J (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la))
        (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) →
      v ∈ subringInProof_64 (fun o => (X o).F) J (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la))
        (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) →
      (fun o => subringInProof_172 D n (u o) (v o) t) ∈ subringInProof_64 (fun o => (X o).F) J
        (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) := fun {u v D n} t hu hvImpl => by
    by_cases ht : (t.1 : ℕ) + t.2 ≤ D
    · simp only [subringInProof_172, ht, ↓reduceIte]
      exact mul_mem (pow_mem hu _) (pow_mem hvImpl _)
    · simp only [subringInProof_172, ht, ↓reduceIte]
      exact zero_mem _
  have hf : ∀ i, (fun o => BaseRedAlgebraMapOnFunData.elimAevalAeval (e o) la la' (MatrixAevalIffCondition.map (mapRingHom (subringInProof_31.valueImpl o)))
      (hHeValuationBound.map (mapRingHom (subringInProof_31.valueImpl o))) k i) ∈ subringInProof_64 (fun o => (X o).F) J
        (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) := by
    rintro (t | t)
    · have := subringInProof_64.presheafMemLocalRing (hmono t subringInProof_64.xMemSubring subringInProof_64.yMemSubring_3)
        (pow_mem hY (k * (8 * g - 8)))
      simpa [BaseRedAlgebraMapOnFunData.elimAevalAeval, subringEqAevalAeval, derivative_map] using this
    · have := subringInProof_64.presheafMemLocalRing (mul_mem (hmono t hu' hv') (pow_mem hq k)) (pow_mem hY' (k * (8 * g - 8)))
      convert neg_mem this using 1
      funext o
      simp [BaseRedAlgebraMapOnFunData.elimAevalAeval, subringEqAevalAeval, derivative_map]
  obtain ⟨z, hz⟩ := subringInProof_64.sumIffSubmodule hG (fun (_ : Unit) => _) fun _ => hf
  have polynomialPadicAlgCl_2 := fun o => BaseRedAlgebraMapOnFunData.submoduleEqBijectiveKer hg (hBaseMembership o) (hArtinLSeriesIdentity_7 o) (hcov o) (by omega) (fun a i => (z a i).1 o)
    fun c => by simpa using hz o c
  have hD : ∀ o, derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k ≠ 0 := fun o => pow_ne_zero _ (hBaseMembership o).lamNeZero.2.2
  have hinj : ∀ o, Function.Injective (LinearMap.mulRight (X o).F (derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k)) :=
    fun o x y hxy => mul_right_cancel₀ (hD o) (by simpa using hxy)
  have hw := fun a => subringInProof_64.sumMemSubring_2 (fun t => z a (Sum.inl t)) fun t => hf (Sum.inl t)
  obtain ⟨b, hb, hbo⟩ := subringInProof_64.submoduleEqLinearMap _ hw (r := (2 * k - 1) * (g - 1)) fun o => by
    rw [(Submodule.equivMapOfInjective _ (hinj o) _).finrank_eq, ← submoduleIdentity_106, polynomialPadicAlgCl_2 o,
      finrankEqGenus_2 (hx := (X o).transcendental) (hn := hk) (hg := by rw [(X o).genusIdentity]; exact hg), (X o).genusIdentity]
  have hmapImpl : ∀ o, Submodule.span (X o).F (Set.range fun a => b a o * derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k) = (X o).bijectiveKer k := fun o => by
    rw [submoduleIdentity_106, (hbo o).2, ← submoduleIdentity_106, polynomialPadicAlgCl_2 o]
  refine ⟨fun a o => b a o * derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k, fun a => ⟨fun o => ?_, ?_⟩, fun o => ⟨?_, hmapImpl o⟩⟩
  · rw [← hmapImpl o]
    exact Submodule.subset_span ⟨a, rfl⟩
  · convert hb a using 1
    funext o
    exact mul_div_cancel_right₀ _ (hD o)
  · exact (hbo o).1.map' _ (LinearMap.ker_eq_bot.2 (hinj o))

theorem existsLaHG (h : ∀ o, ∃ G G', (X o).AlgebraMapMapRingHomCondition (e o) la G ∧
      (X o).AlgebraMapMapRingHomCondition (e o) la' G' ∧ (X o).ElimCondition_2 (e o) la la' G G') :
    ∃ t : ∀ o, (X o).F, (∀ o, t o ≠ 0) ∧ ∀ a, MemBijectiveKerBoundedLaData X J e la 4 fun o => t o • e o a := by
  have hla : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G := fun o => by
    obtain ⟨G, -, hG, -⟩ := h o
    exact ⟨G, hG⟩
  have hProdMemLa : ∀ o, ∃ G', (X o).AlgebraMapMapRingHomCondition (e o) la' G' := fun o => by
    obtain ⟨-, G', -, hG', -⟩ := h o
    exact ⟨G', hG'⟩
  obtain ⟨MatrixAevalIffCondition, -, -, hBaseMembership⟩ := existsSubringMonic hg he hla
  have hG := fun o => (hBaseMembership o).fieldIdentity_2
  obtain ⟨b, hb, hbo⟩ := linearIndependentEqBijectiveKer_2 hg he h (k := 4) (by norm_num)
  have hρ := subringGt_11 hg he hla
  have hD : ∀ o, derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ 4 ≠ 0 := fun o => pow_ne_zero _ (hBaseMembership o).lamNeZero.2.2
  have hs0 : ∀ o, arithmeticInProof_11 (e o) la 0 ≠ 0 := fun o => (hBaseMembership o).lamNeZero.1
  let mvPolynomialEqDet : Fin (corollariesLogCotangent g d) → Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (corollariesLogCotangent g d) × Fin ((2 * 4 - 1) * (g - 1))) →
      ∀ o, (X o).K := fun a => Sum.elim (fun i o => b i o / derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ 4 * (e o a / arithmeticInProof_11 (e o) la 0))
    fun p o => if p.1 = a then -(b p.2 o / derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ 4) else 0
  have hu : ∀ a i, mvPolynomialEqDet a i ∈ subringInProof_64 (fun o => (X o).F) J (fun o => arithmeticInProof_6 (arithmeticInProof_11 (e o) la))
      (fun o => arithmeticInProof_10 (arithmeticInProof_11 (e o) la)) := by
    rintro a (i | ⟨a', i⟩)
    · exact mul_mem (hb i).bounded (hρ a)
    · by_cases ha : a' = a
      · simp only [mvPolynomialEqDet, ha, ↓reduceIte, Sum.elim_inr]
        exact neg_mem (hb i).bounded
      · simp only [mvPolynomialEqDet, ha, ↓reduceIte, Sum.elim_inr]
        exact zero_mem _
  obtain ⟨z, hz⟩ := subringInProof_64.sumIffSubmodule hG mvPolynomialEqDet hu
  have hsum : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (corollariesLogCotangent g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) a,
      ∑ i, c i • mvPolynomialEqDet a i o = ((∑ i, c (Sum.inl i) • b i o) * (e o a / arithmeticInProof_11 (e o) la 0) -
        ∑ i, c (Sum.inr (a, i)) • b i o) / derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ 4 := by
    intro o c a
    simp only [mvPolynomialEqDet, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, smul_ite, smul_zero,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_mul, smul_mul_assoc, smul_neg, Finset.sum_neg_distrib,
      sub_eq_add_neg, div_mul_eq_mul_div]
    simp only [add_div, neg_div, Finset.sum_div, smul_div_assoc]
  have hrel : ∀ o (c : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (corollariesLogCotangent g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F),
      c ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ↔ ∀ a,
        (∑ i, c (Sum.inl i) • b i o) * (e o a / arithmeticInProof_11 (e o) la 0) = ∑ i, c (Sum.inr (a, i)) • b i o := by
    intro o c
    rw [← hz o c]
    refine forall_congr' fun a => ?_
    rw [hsum, div_eq_zero_iff, or_iff_left (hD o), sub_eq_zero]
  have hex : ∀ o, ∃ a, ∑ i, (z a (Sum.inl i)).1 o • b i o ≠ 0 := by
    intro o
    by_contra hex
    have hallImpl : ∀ a, ∑ i, (z a (Sum.inl i)).1 o • b i o = 0 := fun a => by_contra fun hNeInProof => hex ⟨a, hNeInProof⟩
    have hmem : ∀ s ∈ (X o).bijectiveKer 4, s ∈ Submodule.span (X o).F (Set.range fun i => b i o) := by
      rw [(hbo o).2]
      exact fun s hs => hs
    have hBijectiveKerEqSpanEq : ∀ a, e o a ∈ (X o).bijectiveKer 4 := fun a => (he o).span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
    have hBijectiveKerEqBy : arithmeticInProof_11 (e o) la 0 ∈ (X o).bijectiveKer 4 := by
      rw [← (he o).span_eq]
      simp only [arithmeticInProof_11, arithmeticInProof_28]
      refine Submodule.sum_mem _ fun a _ => ?_
      rw [← nsmul_eq_mul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨c0, hc0⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ hBijectiveKerEqBy)
    choose γ hγ using fun a => (Submodule.mem_span_range_iff_exists_fun _).1 (hmem _ (hBijectiveKerEqSpanEq a))
    let ψ : (Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (corollariesLogCotangent g d) × Fin ((2 * 4 - 1) * (g - 1))) → (X o).F) →ₗ[(X o).F]
        (X o).K := ∑ i, (LinearMap.proj (R := (X o).F) (φ := fun _ => (X o).F)
          (Sum.inl i : Fin ((2 * 4 - 1) * (g - 1)) ⊕ (Fin (corollariesLogCotangent g d) × Fin ((2 * 4 - 1) * (g - 1))))).smulRight
            (b i o)
    have hψ : ∀ c, ψ c = ∑ i, c (Sum.inl i) • b i o := fun c => by simp [ψ]
    have hle : Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      exact (hψ _).trans (hallImpl a)
    have hc : Sum.elim c0 (fun p => γ p.1 p.2) ∈ Submodule.span (X o).F (Set.range fun a i => (z a i).1 o) := by
      rw [hrel]
      intro a
      simp only [Sum.elim_inl, Sum.elim_inr, hc0, hγ]
      exact mul_div_cancel₀ _ (hs0 o)
    have := (hψ _).symm.trans (hle hc)
    simp only [Sum.elim_inl, hc0] at this
    exact hs0 o this
  choose a0 ha0 using hex
  have hmul : ∀ o a, (∑ i, (z (a0 o) (Sum.inl i)).1 o • b i o) * (e o a / arithmeticInProof_11 (e o) la 0) =
      ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o =>
    (hrel o _).1 (Submodule.subset_span ⟨a0 o, rfl⟩)
  choose t ht using fun o => BaseRedAlgebraMapOnFunData.sIdentity_47 hg (he o).span_eq (hs0 o) fun a =>
    (hmul o a).symm ▸ Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  have key : ∀ o a, t o • e o a = ∑ i, (z (a0 o) (Sum.inr (a, i))).1 o • b i o := fun o a => by
    rw [← hmul, ht o, smul_mul_assoc, mul_div_cancel₀ _ (hs0 o)]
  refine ⟨t, fun o h0 => ha0 o (by rw [ht o, h0, zero_smul]), fun a => ⟨fun o => ?_, ?_⟩⟩
  · rw [key]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ((hb i).mem o)
  · convert subringInProof_64.algebraMapEqX _ (fun a' => subringInProof_64.sumMemSubring_2
      (fun i => z a' (Sum.inr (a, i))) fun i => (hb i).bounded) a0 using 1
    funext o
    simp only [key, Finset.sum_div, smul_div_assoc]

theorem MemBijectiveKerBoundedLaData.powEqSum (h : ∀ o, ∃ G, (X o).AlgebraMapMapRingHomCondition (e o) la G) {k : ℕ} {ι : Type} [Fintype ι]
    {b : ι → ∀ o, (X o).K} (hb : ∀ i, MemBijectiveKerBoundedLaData X J e la k (b i)) {s : ∀ o, (X o).K}
    (hs : MemBijectiveKerBoundedLaData X J e la k s)
    (hspanImpl : ∀ o, s o ∈ Submodule.span (X o).F (Set.range fun i => b i o)) :
    ∃ t : ι → subringInProof_31 (fun o => (X o).F) J, ∀ o, s o = ∑ i, (t i).1 o • b i o := by
  obtain ⟨MatrixAevalIffCondition, -, -, hBaseMembership⟩ := existsSubringMonic hg he h
  have hG := fun o => (hBaseMembership o).fieldIdentity_2
  have hNeInProof : ∀ o, derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k ≠ 0 := fun o =>
    pow_ne_zero _ (h o).choose_spec.lamNeZero.2.2
  obtain ⟨t, ht⟩ := subringInProof_64.powEqSum hG
    (fun i o => b i o / derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k) (fun i => (hb i).bounded) hs.bounded fun o => by
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hspanImpl o)
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨c, ?_⟩
    simp only [← hc, Finset.sum_div, smul_div_assoc]
  refine ⟨t, fun o => ?_⟩
  have := congrArg (· * derivationRatFunc (X o).F (X o).x (arithmeticInProof_6 (arithmeticInProof_11 (e o) la)) ^ k) (ht o)
  simpa only [div_mul_cancel₀ _ (hNeInProof o), Finset.sum_mul, smul_mul_assoc] using this

end Arithmetic.CurveReduction
