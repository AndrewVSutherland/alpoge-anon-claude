module
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.GroundIsIntegralAlgebraMapRingAut
public import P.EffectiveAbelianVarieties.DerivationValuationBounds.Filter

@[expose] public section

noncomputable section
open Arithmetic.AbelianHeights.RelativeForm Arithmetic.AbelianHeights.Dual Arithmetic.AbelianHeights.SmoothPlaces Arithmetic.AbelianHeights.Neron NumberField IntermediateField
  Polynomial
open scoped NNReal ENNReal
namespace Arithmetic.AbelianHeights.RelativeForm
open DualSubfieldTheory

def SmoothMultipliersCardCondition : Prop := FunctionFieldAlgebraMapCondition fun K _ _ L _ _ ι _ _ _ δ n g _ φ x s t => ∀ (m₀ r : ℕ) (θ θ' : Fin r → AlgebraicClosureCarrier),
  m₀ ≠ 0 → GroundIsIntegralAlgebraMapRingAut K L m₀ θ θ' → ∀ c ∈ smoothMultipliers K (𝓞 K) (natDegreeIdentity K φ x),
    s.v ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ g * c) * t ≤ 1

theorem derivationConditionTangent : DualDualConditionExpansionData → AlgebraicIndependentAlgebraMap → IntermediateFieldAlgebraicCondition → ValuationSubfieldCondition → DerivationCondition_9 →
    SubalgebraIsSmoothPlaceCondition → DerivationValuationCondition → GroundNumberFieldCondition_15 → GroundDerivationCondition → SubfieldCountableCondition_6 → TangentImpl → SmoothMultipliersCardCondition := by
  intro hK errInProof_16 ofSymmApply hqhomInProof_4 hbal hSI hVMemL hordBound hCardLeR overInProof_24 hExpIdentity_3 _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _
    ψ s hψ hx hφ m₀ _ _ _ hm₀ hd c hc
  obtain ⟨u₀, l, Φ, hEqImpl⟩ := 𝒞.equations
  have hn : n ≠ 0 := 𝒞.ne
  obtain ⟨L', _, J', _, θ, θ', hCardinalIdentity_2, hroots, hdiag⟩ := hd.aevalIdentity_13 hn fun i => (hEqImpl i).1
  obtain ⟨⟨w, T, hT⟩, hAsIdealEqIsPrime⟩ := errInProof_16 s (Fin G × J')
  obtain ⟨hAlgebraicIndependentEqBy_3, hwc, hint, hEvalEval_6⟩ := hAsIdealEqIsPrime w T hT
  have hn0Impl : (n : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.2 hn
  set u : Fin G → ℂ := fun i => (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, θ j • T (i, j) with hu
  have hAlgebraicIndependentGt_3 : AlgebraicIndependent AlgebraicClosureCarrier fun i : Fin G =>
      ∑ j, algebraMap AlgebraicClosureCarrier ℂ (θ j) * T (i, j) := by
    have h := hdiag.algebraicIndependentGtAlgebraMap (fun _ : Unit => 1) hAlgebraicIndependentEqBy_3 (fun _ _ _ => rfl) fun r r' _ => rfl
    exact h.comp (fun i : Fin G => ((), i)) (fun i i' hii => by simpa using hii)
  have hAlgebraicIndependentEqBy_4 : AlgebraicIndependent AlgebraicClosureCarrier u := by
    have h := algebraicIndependentGtAlgebraMap_2 hAlgebraicIndependentGt_3 (fun i => (u₀ i : AlgebraicClosureCarrier)) (pow_ne_zero 2 hn0Impl)
    convert h using 1
    funext i
    simp [u, Algebra.smul_def]
  obtain ⟨b, χ, hb0Impl, hbu, hχ⟩ := (overInProof_24 K A L W ι G δ n 𝒞).2 u hAlgebraicIndependentEqBy_4
  set y : ι → ℂ := fun i => MvPolynomial.aeval u (l i) * matrixIdentity_3 𝒞.p 𝒞.f b i with hy
  have oneLeExpExp : ∀ i, (Φ i).eval₂ (MvPolynomial.aeval u).toRingHom (y i) = 0 := by
    intro i
    have h := (hEqImpl i).2 b hb0Impl
    rw [hbu] at h
    exact h
  have hUnivEqCardUniv := fun i => hCardLeR L L' G δ n u₀ (l i) (Φ i) J' θ s w T u (y i) (hEqImpl i).1 hn hCardinalIdentity_2
    (hroots i)
    (fun j => (hdiag.fueterPolyaConjectureStatement j).2.1) hT (fun i => rfl) (oneLeExpExp i)
  have hValuationDistinct_33 : s.v (n : AlgebraicClosureCarrier) ≠ 0 := (Valuation.ne_zero_iff _).2 hn0Impl
  have hlu : ∀ i, MvPolynomial.aeval u (l i) ≠ 0 := by
    intro i h
    have h1 := (hUnivEqCardUniv i).1
    rw [h, map_zero] at h1
    exact hValuationDistinct_33 (le_antisymm h1 zero_le)
  have infinitePlaceInProof_41 : ∀ i, s.v n * w (matrixIdentity_3 𝒞.p 𝒞.f b i) ≤ 1 := by
    intro i
    calc s.v n * w (matrixIdentity_3 𝒞.p 𝒞.f b i)
          ≤ w (MvPolynomial.aeval u (l i)) * w (matrixIdentity_3 𝒞.p 𝒞.f b i) := by
          gcongr; exact (hUnivEqCardUniv i).1
      _ = w (y i) := (map_mul w _ _).symm
      _ ≤ 1 := (hUnivEqCardUniv i).2.1
  set m : ℕ := m₀ * n ^ (Fintype.card ι * δ) with hm
  have hm0 : (m : AlgebraicClosureCarrier) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero hm₀ (pow_ne_zero _ hn))
  have hValuationDistinct_32 : s.v (m : AlgebraicClosureCarrier) ≠ 0 := (Valuation.ne_zero_iff _).2 hm0
  set β : ℝ≥0 := (s.v (m : AlgebraicClosureCarrier) * s.v (n : AlgebraicClosureCarrier) ^ 2)⁻¹ with hβ
  choose E hE using fun k : Fin G => ratFuncEqOne ofSymmApply hAlgebraicIndependentEqBy_3
    (fun a : Fin G × J' => if a.1 = k then algebraMap AlgebraicClosureCarrier ℂ (θ' a.2 / (n : AlgebraicClosureCarrier) ^ 2) else 0)
  have squarefreeInProof_10 : ∀ k i, E k (u i) = if k = i then 1 else 0 := by
    intro k i
    have h1 : u i = algebraMap AlgebraicClosureCarrier ℂ (u₀ i : AlgebraicClosureCarrier) + ((n : AlgebraicClosureCarrier) ^ 2) • ∑ j, θ j • T (i, j) := by
      simp [u, Algebra.smul_def]
    rw [h1, map_add, Derivation.map_algebraMap, zero_add, Derivation.map_smul, map_sum]
    simp only [Derivation.map_smul, hE]
    by_cases hki : k = i
    · subst hki
      simp only [ite_true, Algebra.smul_def, ← map_mul, ← map_sum]
      rw [← map_one (algebraMap AlgebraicClosureCarrier ℂ)]
      congr 1
      rw [← hdiag.one, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      field_simp
    · simp [Ne.symm hki, hki]
  have hByIdentity_119 : ∀ k a, w (E k (T a)) ≤ β := by
    intro k a
    rw [hE]
    split_ifs
    · rw [hwc, map_div₀, map_pow, hβ, div_eq_mul_inv, mul_inv]
      gcongr
      have h1 : s.v ((m : AlgebraicClosureCarrier) * θ' a.2) ≤ 1 := hint _ (hdiag.fueterPolyaConjectureStatement a.2).2.2
      rw [map_mul] at h1
      exact (NNReal.le_inv_iff_mul_le hValuationDistinct_32).2 (by rwa [mul_comm])
    · simp
  set E₀ : Subfield ℂ := Subfield.closure (Set.range (algebraMapIdentity K) ∪ Set.range T) with distInProof_12
  have zeroRe : ∀ a, T a ∈ E₀ := fun a => Subfield.subset_closure (Or.inr ⟨a, rfl⟩)
  have isAlgebraicInProof_149 : ∀ c, algebraMapIdentity K c ∈ E₀ := fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have hCountableEqBy : Countable E₀ := by
    have := countableInProof_10 K
    exact countableSubfield_3 ((Set.countable_range _).union (Set.countable_range _))
  have logNumberField_3 : ∀ i, u i ∈ adjoin AlgebraicClosureCarrier (Set.range T) := fun i =>
    add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (sum_mem fun j _ =>
        IntermediateField.smul_mem _ (subset_adjoin _ _ (Set.mem_range_self (i, j)))))
  have hIsAlgebraicEqBy : ∀ i, MvPolynomialBoundedDegreeCondition_4 u (y i) := fun i => adjoinRange_7 (hEqImpl i).1.monic (oneLeExpExp i)
  obtain ⟨Z, hAevalIdentity_10, hZN⟩ := mvPolynomialMemIdealIdentity L'
  obtain ⟨N, M, I, primesInProof_23, hTraceIdentity, hIN, coreInProof_94, hMI, hUnivImage_6⟩ := hqhomInProof_4 w E₀ (Finset.univ.image y ∪ Z) hCountableEqBy (by
    intro z hz
    rcases Finset.mem_union.1 hz with hz | hz
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact isAlgebraicInProof_42 zeroRe (adjoinRange_10 logNumberField_3 (hIsAlgebraicEqBy i))
    · obtain ⟨q, rfl⟩ := hAevalIdentity_10 z hz
      exact isAlgebraicInProof_42 zeroRe (adjoinRange_4 (IntermediateField.algebraMap_mem _ q)))
  have hIM : ∀ σ ∈ I, ∀ z ∈ M, σ z = z := fun σ hσ z hz => (hMI z).1 hz σ hσ
  have hIT : ∀ σ ∈ I, ∀ a, σ (T a) = T a := fun σ hσ a => hIM σ hσ _ (coreInProof_94 (zeroRe a))
  have hIK : ∀ σ ∈ I, ∀ c, σ (algebraMapIdentity K c) = algebraMapIdentity K c := fun σ hσ c => hIM σ hσ _ (coreInProof_94 (isAlgebraicInProof_149 c))
  have hSupportMonomialIdentity : ∀ σ ∈ I, ∀ i,
      σ (u i) = (u₀ i : ℂ) + (n : ℂ) ^ 2 * ∑ j, σ (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * T (i, j) := by
    intro σ hσ i
    simp [u, map_add, map_mul, map_sum, Algebra.smul_def, hIT σ hσ]
  have hAlgebraMapIdentity_41 : ∀ ρ : ℂ ≃+* ℂ, ArithmeticAbelianHeightsCondition_2 ρ L' → ArithmeticAbelianHeightsCondition_2 ρ L := fun ρ h c => h ⟨c, hCardinalIdentity_2 c.2⟩
  have hWittVectorIdentity_13 : ∀ ρ ∈ I, ArithmeticAbelianHeightsCondition_2 ρ L' → ∀ i, ρ (u i) = u i := by
    intro ρ hρ isIntegralIntermediateField_3 i
    rw [hSupportMonomialIdentity ρ hρ i]
    simp only [u, Algebra.smul_def]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap AlgebraicClosureCarrier ℂ (θ j) = algebraMapIdentity L' ⟨θ j, (hdiag.fueterPolyaConjectureStatement j).1⟩ from rfl, isIntegralIntermediateField_3]
  have hPL := hK.freeRingFilterCondition K ℂ A (algebraMapIdentity K)
  have hAlgebraMapIdentity_82 : χ.comp (algebraMap K A.functionField) = algebraMapIdentity K := (hPL.2.1 _ _ hχ).1
  have hHdiag : ∀ ρ ∈ I, ArithmeticAbelianHeightsCondition_2 ρ L' → (ρ : ℂ →+* ℂ).comp χ = χ := by
    intro ρ hρ isIntegralIntermediateField_3
    have hryImpl : ∀ i, ρ (y i) = y i := fun i => (hUnivEqCardUniv i).2.2 N ρ
      (hTraceIdentity _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))))
      (hZN N fun z hz => hTraceIdentity _ (Finset.mem_union_right _ hz)) isIntegralIntermediateField_3 (hWittVectorIdentity_13 ρ hρ isIntegralIntermediateField_3) (hIN ρ hρ)
    have hrrImpl : ∀ i, ρ (matrixIdentity_3 𝒞.p 𝒞.f b i) = matrixIdentity_3 𝒞.p 𝒞.f b i := by
      intro i
      have h1 : matrixIdentity_3 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
        rw [eq_div_iff (hlu i)]
        simp only [y]
        ring
      rw [h1, map_div₀, hryImpl i, mvPolynomialIdentity_108 (hAlgebraMapIdentity_41 ρ isIntegralIntermediateField_3) (hWittVectorIdentity_13 ρ hρ isIntegralIntermediateField_3) (hEqImpl i).1.fueterPolyaConjectureStatement.1]
    have hsend : ArithmeticAbelianHeightsCondition_4 𝒞.p ρ b b := by
      refine ⟨ρ (𝒞.p b (𝒞.f none)) / 𝒞.p b (𝒞.f none), funext fun i => ?_⟩
      have h2 : 𝒞.p b i = matrixIdentity_3 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := by
        simp [matrixIdentity_3, div_mul_cancel₀ _ hb0Impl]
      rw [Pi.smul_apply, smul_eq_mul, h2, map_mul, hrrImpl i]
      field_simp
    obtain ⟨h, hh⟩ := 𝒞.pointsConditionDown ρ (hAlgebraMapIdentity_41 ρ isIntegralIntermediateField_3) b b hsend
    have h3 := (hPL.2.2.2 ℂ (ρ : ℂ →+* ℂ) (algebraMapIdentity K) h).2 _ _ hχ
    rw [hh] at h3
    exact (hPL.2.1 _ _ hχ).2 _ h3
  have hMatrixIdentityEqBy : ∀ i, MvPolynomialBoundedDegreeCondition_4 u (matrixIdentity_3 𝒞.p 𝒞.f b i) := by
    intro i
    have hl : MvPolynomialBoundedDegreeCondition_4 u (MvPolynomial.aeval u (l i)) := adjoinRange_4
      (IntermediateField.algebra_adjoin_le_adjoin AlgebraicClosureCarrier _ (by
        rw [← MvPolynomial.aeval_range]; exact ⟨l i, rfl⟩))
    have h1 : matrixIdentity_3 𝒞.p 𝒞.f b i = y i / MvPolynomial.aeval u (l i) := by
      rw [eq_div_iff (hlu i)]
      simp only [y]
      ring
    rw [h1]
    refine subfieldClosure_2 (S := {y i, MvPolynomial.aeval u (l i)}) ?_ _
      (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
    rintro z (rfl | rfl)
    exacts [hIsAlgebraicEqBy i, hl]
  have hAlgebraMapIdentity_59 : ∀ z, MvPolynomialBoundedDegreeCondition_4 u (χ z) := by
    have hBc : Countable (Subfield.closure (Set.range (algebraMapIdentity L) ∪
        Set.range fun a : ι × ι => 𝒞.p b a.1 / 𝒞.p b a.2)) := by
      have := countableInProof_10 L
      exact countableSubfield_3 ((Set.countable_range _).union (Set.countable_range _))
    have hSubfieldIdentity_11 := (overInProof_24 K A L W ι G δ n 𝒞).1 _ hBc (fun c => Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
      |>.1 b χ hχ (fun i j => Subfield.subset_closure (Or.inr ⟨(i, j), rfl⟩))
    intro z
    refine subfieldClosure_2 ?_ _ (hSubfieldIdentity_11 z)
    rintro z (⟨c, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact adjoinRange_4 (IntermediateField.algebraMap_mem _ _)
    · have h1 : 𝒞.p b i / 𝒞.p b j = matrixIdentity_3 𝒞.p 𝒞.f b i / matrixIdentity_3 𝒞.p 𝒞.f b j := by
        simp only [matrixIdentity_3]
        rw [div_div_div_cancel_right₀ hb0Impl]
      simp only
      rw [h1]
      refine subfieldClosure_2 (S := {matrixIdentity_3 𝒞.p 𝒞.f b i, matrixIdentity_3 𝒞.p 𝒞.f b j}) ?_ _
        (div_mem (Subfield.subset_closure (by simp)) (Subfield.subset_closure (by simp)))
      rintro z (rfl | rfl)
      exacts [hMatrixIdentityEqBy i, hMatrixIdentityEqBy j]
  obtain ⟨R, _, τ, hτ1, hSiegelEqBy, hInjectiveIdentity_6, hHdiag_7⟩ := effectiveFaltingsIffRoot I L'
  set t : Option R → Fin G → ℂ := fun r i => ∑ j, τ r (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * T (i, j) with ht
  have hAlgebraicIndependentIdentity_4 : AlgebraicIndependent AlgebraicClosureCarrier (Function.uncurry t) :=
    hdiag.algebraicIndependentGtAlgebraMap τ hAlgebraicIndependentEqBy_3 (fun r r' => hIK _ (mul_mem (inv_mem (hSiegelEqBy r')) (hSiegelEqBy r))) hInjectiveIdentity_6
  set subalgebraInc : Option R → A.functionField →+* ℂ := fun r => (τ r : ℂ →+* ℂ).comp χ with hAdjoinRootEqCoeff
  have hAlgebraMapIdentity_124 : ∀ r, (subalgebraInc r).comp (algebraMap K A.functionField) = algebraMapIdentity K := by
    intro r
    rw [hAdjoinRootEqCoeff, RingHom.comp_assoc, hAlgebraMapIdentity_82]
    ext c
    exact hIK _ (hSiegelEqBy r) c
  choose P hP using fun r => (hPL.1 (subalgebraInc r) (hAlgebraMapIdentity_124 r)).exists
  have hIsAlgebraicEqBy_3 : ∀ r z, MvPolynomialBoundedDegreeCondition_4 (t r) (subalgebraInc r z) := by
    intro r z
    refine adjoinRange_10 (fun i => ?_) (algebraMapInProof_27 (τ r) (hAlgebraMapIdentity_59 z))
    rw [hSupportMonomialIdentity _ (hSiegelEqBy r) i]
    exact add_mem (_root_.intCast_mem _ _) (mul_mem (pow_mem (_root_.natCast_mem _ _) _)
      (subset_adjoin _ _ (Set.mem_range_self i)))
  obtain ⟨ζ, hζ, hvalImpl⟩ := hordBound K A g φ x R (Fin G) t P subalgebraInc hx hφ hAlgebraicIndependentIdentity_4 (fun r => ⟨hP r, hIsAlgebraicEqBy_3 r⟩)
  have hSubmoduleMatrixEqFix_4 : ∀ σ ∈ I, ∀ z, σ (ζ z) = ζ z := by
    intro σ hσ z
    obtain ⟨π, hπ⟩ := hHdiag_7 σ hσ
    have hRingHomIdentity_4 : (σ : ℂ →+* ℂ).comp (algebraMapIdentity K) = algebraMapIdentity K := RingHom.ext (hIK σ hσ)
    have subringInProof_502 : ∀ r, A.pointsInProof (σ : ℂ →+* ℂ) hRingHomIdentity_4 (P r) = P (π r) := by
      intro r
      have hMulEqMulMem : (τ (π r))⁻¹ * (σ * τ r) ∈ I := mul_mem (inv_mem (hSiegelEqBy _)) (mul_mem hσ (hSiegelEqBy r))
      have hAlgebraMapEqValue := hHdiag _ hMulEqMulMem (hπ r)
      have h1 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (algebraMapIdentity K) hRingHomIdentity_4).2 _ _ (hP r)
      have h2 : (σ : ℂ →+* ℂ).comp (subalgebraInc r) = subalgebraInc (π r) := by
        ext y
        have h4 := congrArg (fun f => τ (π r) (f y)) hAlgebraMapEqValue
        change σ (τ r (χ y)) = τ (π r) (χ y)
        rw [← h4]
        change σ (τ r (χ y)) = τ (π r) ((τ (π r)).symm (σ (τ r (χ y))))
        rw [RingEquiv.apply_symm_apply]
      rw [h2] at h1
      exact (hPL.1 _ (hAlgebraMapIdentity_124 (π r))).unique h1 (hP (π r))
    have hsum : A.pointsInProof (σ : ℂ →+* ℂ) hRingHomIdentity_4 (∑ r, P r) = ∑ r, P r := by
      rw [map_sum]
      simp_rw [subringInProof_502]
      exact Equiv.sum_comp π P
    have h3 := (hPL.2.2.2 ℂ (σ : ℂ →+* ℂ) (algebraMapIdentity K) hRingHomIdentity_4).2 _ _ hζ
    rw [hsum] at h3
    exact congrArg (fun f => f z) ((hPL.2.1 _ _ hζ).2 _ h3)
  have hEt : ∀ k (r : R) i, E k (t (some r) i) = 0 := by
    intro k r i
    have hnfImpl : ¬ ArithmeticAbelianHeightsCondition_2 (τ (some r)) L' := by
      intro h
      have h' := hInjectiveIdentity_6 (some r) none (by rw [hτ1, inv_one, one_mul]; exact h)
      exact Option.some_ne_none r h'
    have htermImpl : ∀ j, E k (τ (some r) (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * T (i, j)) =
        τ (some r) (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * E k (T (i, j)) := by
      intro j
      obtain ⟨q, hq⟩ := algebraMapIdentity_64 (τ (some r)) (θ j)
      rw [hq, ← Algebra.smul_def, Derivation.map_smul, Algebra.smul_def]
    simp only [t, map_sum, htermImpl, hE]
    by_cases hik : i = k
    · subst hik
      simp only [ite_true]
      calc ∑ j, τ (some r) (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * algebraMap AlgebraicClosureCarrier ℂ (θ' j / (n : AlgebraicClosureCarrier) ^ 2)
          = (∑ j, τ (some r) (algebraMap AlgebraicClosureCarrier ℂ (θ j)) * algebraMap AlgebraicClosureCarrier ℂ (θ' j)) *
              algebraMap AlgebraicClosureCarrier ℂ ((n : AlgebraicClosureCarrier) ^ 2)⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [div_eq_mul_inv, map_mul, mul_assoc]
        _ = 0 := by rw [hdiag.zero _ (hIK _ (hSiegelEqBy _)) hnfImpl, zero_mul]
    · simp [hik]
  have hPowIdentity_17 : ∀ z, ζ z ∈ M := fun z => (hMI _).2 fun σ hσ => hSubmoduleMatrixEqFix_4 σ hσ z
  have hSubfieldIdentity : ζ.comp (algebraMap K A.functionField) = algebraMapIdentity K := (hPL.2.1 _ _ hζ).1
  obtain ⟨O, hO, aevalSubalgebraCoe_2⟩ :=
    hSI K (Fin G × J') s w T E₀ M hT rfl coreInProof_94 hUnivImage_6 A.functionField g x ζ hx hSubfieldIdentity hPowIdentity_17
  have hreg := hc O hO (fun r => O.algebraMap_mem r)
  have hDB' := fun k => hbal K (Fin G × J') s w T E₀ M hT rfl coreInProof_94 hUnivImage_6 (E k) β (hByIdentity_119 k)
  have hOneIdentity_22 : subalgebraInc none = χ := by
    rw [hAdjoinRootEqCoeff]
    simp only [hτ1]
    rfl
  have hbound : ∀ I' : Fin g → Fin G, s.v (c : AlgebraicClosureCarrier) * w (valueImpl φ x χ (E ∘ I')) ≤ β ^ g := by
    intro I'
    have hkill : ∀ k (c' : K), (E ∘ I') k (ζ (algebraMap K A.functionField c')) = 0 := by
      intro k c'
      rw [← RingHom.comp_apply, hSubfieldIdentity]
      exact Derivation.map_algebraMap _ _
    have h1 :=
      ((hVMemL K A.functionField g (algebraMap K A.functionField c * φ) x ζ (E ∘ I') w β).1 hkill).2
      (O : Set A.functionField) (fun z hz => ⟨aevalSubalgebraCoe_2 z hz, fun k => hDB' (I' k) _ (hPowIdentity_17 z) (aevalSubalgebraCoe_2 z hz)⟩)
      (by simpa only [natDegreeIdentity, mul_smul] using hreg)
    have h2 : valueImpl (algebraMap K A.functionField c * φ) x ζ (E ∘ I') =
        algebraMapIdentity K c * valueImpl φ x ζ (E ∘ I') := by
      simp only [valueImpl, map_mul, mul_assoc]
      rw [← RingHom.comp_apply ζ, hSubfieldIdentity]
    rw [h2, map_mul, show w (algebraMapIdentity K c) = s.v (c : AlgebraicClosureCarrier) from hwc _] at h1
    rcases hvalImpl (E ∘ I') (fun k r i => hEt _ r i) with h | h <;> rw [hOneIdentity_22] at h
    · rwa [h] at h1
    · rwa [h, Valuation.map_neg] at h1
  have hSubmoduleCompletionWitt := hExpIdentity_3 K A L W ι G δ n 𝒞 g φ x F ψ s hψ hx hφ w b χ E hb0Impl (by rw [hbu]; exact hAlgebraicIndependentEqBy_4) hχ
    hwc
    (fun z hz => hEvalEval_6 z (adjoinRange_10 logNumberField_3 (by rw [hbu] at hz; exact hz))) infinitePlaceInProof_41
    (fun i j => by rw [hbu]; exact squarefreeInProof_10 i j)
  set V : ℝ≥0 := Finset.univ.sup fun I' : Fin g → Fin G => w (valueImpl φ x χ (E ∘ I')) with hV
  have hcVImpl : s.v (c : AlgebraicClosureCarrier) * V ≤ β ^ g := by
    by_cases hc0 : s.v (c : AlgebraicClosureCarrier) = 0
    · simp [hc0]
    · rw [mul_comm, ← le_div_iff₀ (pos_iff_ne_zero.2 hc0)]
      exact Finset.sup_le fun I' _ =>
        (le_div_iff₀ (pos_iff_ne_zero.2 hc0)).2 (by rw [mul_comm]; exact hbound I')
  have key : s.v (m : AlgebraicClosureCarrier) ^ g * s.v (n : AlgebraicClosureCarrier) ^ (2 * g) * (s.v (c : AlgebraicClosureCarrier) * V) ≤ 1 := by
    calc _ ≤ s.v (m : AlgebraicClosureCarrier) ^ g * s.v (n : AlgebraicClosureCarrier) ^ (2 * g) * β ^ g := by gcongr
      _ = 1 := by
        rw [hβ, inv_pow, pow_mul, ← mul_pow,
          mul_inv_cancel₀ (pow_ne_zero _ (mul_ne_zero hValuationDistinct_32 (pow_ne_zero _    hValuationDistinct_33)))]
  have hsplit :
      s.v (((m₀ : AlgebraicClosureCarrier) * (n : AlgebraicClosureCarrier) ^ (Fintype.card ι * δ + 6)) ^ g * (c : AlgebraicClosureCarrier)) =
        (s.v (m : AlgebraicClosureCarrier) ^ g * s.v (n : AlgebraicClosureCarrier) ^ (2 * g) * s.v (c : AlgebraicClosureCarrier)) *
          s.v (n : AlgebraicClosureCarrier) ^ (4 * g) := by
    simp only [hm, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  rw [hsplit, ENNReal.coe_mul, mul_assoc, ENNReal.coe_pow]
  calc _ ≤ ((s.v (m : AlgebraicClosureCarrier) ^ g * s.v (n : AlgebraicClosureCarrier) ^ (2 * g) * s.v (c : AlgebraicClosureCarrier) : ℝ≥0) : ℝ≥0∞) * V := by
        gcongr
    _ ≤ 1 := by
        rw [← ENNReal.coe_mul, ENNReal.coe_le_one_iff]
        calc _ = s.v (m : AlgebraicClosureCarrier) ^ g * s.v (n : AlgebraicClosureCarrier) ^ (2 * g) * (s.v (c : AlgebraicClosureCarrier) * V) := by ring
          _ ≤ 1 := key

open Module in
theorem UniformlyEncardCondition.heightBelowDim (k : DualDualConditionExpansionData) [Algebra AlgebraicClosureCarrier ℂ] {K L : GroundImpl} [NumberField K] [NumberField L]
    {A : AbelianVariety K} {W ι : Type} [AddCommGroup W] [Fintype ι] {G δ n : ℕ} (𝒞 : UniformlyEncardCondition A L W ι G δ n)
    (h0 : A.dim ≠ 0) {m} (hm : m.Regular) {H : ℝ} (hH : EventuallyDegreeBelowCondition m H) :
    HeightBelowInProof K A m (H + A.dim * (finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L -
      Real.log |(discr K : ℝ)| / finrank ℚ K) + (Fintype.card ι * δ + 6 : ℕ) * Real.log n)) := by
  have S := filterInProof_2
  have extend : ValuationCondition_22 := S.valuationCondition_16 k
  have algebraicIndependentIdentity : AlgebraicIndependentAlgebraMap := S.valuationCondition_13 k extend
  have basis : AlgebraMapComapCondition := S.hMap_139 k algebraicIndependentIdentity
  have fields : SubfieldCountableCondition_6 := S.hMap_143 k S.uniformPoints_46
  have hD : SmoothMultipliersCardCondition := derivationConditionTangent k algebraicIndependentIdentity S.expansionInProof (S.subgroupInProof_40 S.uniformPoints_46 (S.inertia S.decomposition))
    (S.derivationCondition_7 k algebraicIndependentIdentity) (S.hMap_109 k algebraicIndependentIdentity basis (S.hMap_133 k algebraicIndependentIdentity basis)) S.dualInProof_4
    (S.hMap_155 k S.expansionInProof S.exchange) (S.hMap_146 algebraicIndependentIdentity) fields
    (S.tangent k S.expansionInProof S.exchange S.dualInProof_4 fields S.fieldsInProof (S.denInProof_2 k extend) S.fieldsInProof_2)
  have hx := ((k.dualInProof_8 K A.functionField A.dim).1 m).1
  have : IsLocalization (⊥ : Submonoid (𝓞 K)) (𝓞 K) := IsLocalization.self bot_le
  obtain ⟨m₀, r, θ, θ', hm₀, hd, e⟩ := logDistinct_4 𝒞.le
  obtain ⟨F, _, _, ψ, hclImpl, hcov, htrImpl⟩ := S.invariant k S.expansionInProof S.dualInProof_4 (S.elimInProof_77 k) K A m hm h0
  have h := S.logFinrank_5 k K A.functionField F (algebraMap K AlgebraicClosureCarrier) ψ hclImpl A.dim m
    ((m₀ * n ^ (Fintype.card ι * δ + 6)) ^ A.dim) H _ (pow_ne_zero _ (mul_ne_zero hm₀ (pow_ne_zero _ 𝒞.ne))) hcov
    (fun c hc s => by
      simpa [Function.comp_def] using hD K A L W ι G δ n 𝒞 A.dim (m.coeff : A.functionField) _ F ψ s hclImpl hx htrImpl m₀ r θ θ'
        hm₀ hd c hc) hH le_rfl
  rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.2 hm₀)
    (pow_ne_zero _ (Nat.cast_ne_zero.2 𝒞.ne)), Real.log_pow, e] at h
  exact ⟨h, fun 𝒩 hN => by rwa [k.ackGt K (𝓞 K) ⊥ A 𝒩 (Or.inl hN) A.dim (MapLinearDependentSpanRangeTheory.finrankEqG_2 k.dualInProof_6 hx)]⟩

end Arithmetic.AbelianHeights.RelativeForm
