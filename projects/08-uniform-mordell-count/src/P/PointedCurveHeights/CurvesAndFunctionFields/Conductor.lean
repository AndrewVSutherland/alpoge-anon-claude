import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace projectiveVarietiesSmooth_3

open Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem isIntegralInProof_17 {R A : Subalgebra k K} (h : R ≤ A) {y : K} (hy : IsIntegral R y) :
    IsIntegral A y := by
  obtain ⟨p, hp, hpy⟩ := hy
  refine ⟨p.map (Subalgebra.inclusion h).toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  exact hpy

theorem heightOneSpectrumEqAsIdeal {A B : Subalgebra k K} (hAB : A ≤ B) [Algebra.FiniteType k B]
    (hint : ∀ b ∈ B, IsIntegral A b) :
    ∃ N : Submodule A K, N.FG ∧ ∀ y, y ∈ N ↔ y ∈ B := by
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra k B).FG)
  set S : Set K := Subtype.val '' (s : Set B) with hS
  have hSB : ∀ y ∈ S, y ∈ B := by
    rintro _ ⟨b, -, rfl⟩
    exact b.2
  refine ⟨(Algebra.adjoin A S).toSubmodule,
    fg_adjoin_of_finite (s.finite_toSet.image _) (fun y hy => hint y (hSB y hy)), fun y => ?_⟩
  constructor
  · intro hy
    change y ∈ Algebra.adjoin A S at hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact hSB x hx
    | algebraMap a => exact hAB a.2
    | add x y _ _ hx hy => exact B.add_mem hx hy
    | mul x y _ _ hx hy => exact B.mul_mem hx hy
  · intro hy
    have h1 : B = Algebra.adjoin k S := by
      rw [hS, ← Subalgebra.coe_val, Algebra.adjoin_image, hs, Algebra.map_top, Subalgebra.range_val]
    have h2 : Algebra.adjoin k S ≤ (Algebra.adjoin A S).restrictScalars k :=
      Algebra.adjoin_le Algebra.subset_adjoin
    rw [h1] at hy
    exact h2 hy

theorem conductorImpl {A B : Subalgebra k K} (W : ValuationSubring K) (hAB : A ≤ B)
    (hBMemW : ∀ b ∈ B, b ∈ W) [Algebra.FiniteType k B] (hint : ∀ b ∈ B, IsIntegral A b)
    (p₁ p₂ : A) (h₁ : W.valuation (p₁ : K) < 1) (h₂ : W.valuation (p₂ : K) < 1)
    (hcov : ∀ b ∈ B, ∃ a ∈ A, ∃ β ∈ B, ∃ γ ∈ B, b = a + p₁ * β + p₂ * γ) :
    ∃ u ∈ A, W.valuation u = 1 ∧ ∀ b ∈ B, u * b ∈ A := by
  obtain ⟨N, hSubmoduleIdentity_24, hN⟩ := heightOneSpectrumEqAsIdeal hAB hint
  set P : Submodule A K := 1
  set I : Ideal A := Ideal.span {p₁, p₂}
  have hle : N.map P.mkQ ≤ I • N.map P.mkQ := by
    rw [← Submodule.map_smul'']
    rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha, β, hβ, γ, hγ, rfl⟩ := hcov b ((hN b).1 hb)
    refine ⟨p₁ • β + p₂ • γ, Submodule.add_mem _
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN β).2 hβ))
      (Submodule.smul_mem_smul (Ideal.subset_span (by simp)) ((hN γ).2 hγ)), ?_⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    refine Submodule.mem_one.2 ⟨⟨-a, A.neg_mem ha⟩, ?_⟩
    simp only [Algebra.smul_def]
    change -a = _
    simp
  obtain ⟨r, hr1, hr⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul I _ (hSubmoduleIdentity_24.map _) hle
  have hW1Impl : ∀ c : A, W.valuation (c : K) ≤ 1 := fun c =>
    (W.valuation_le_one_iff _).2 (hBMemW _ (hAB c.2))
  have hI : W.valuation ((r - 1 : A) : K) < 1 := by
    obtain ⟨c, d, hcd⟩ := Ideal.mem_span_pair.1 hr1
    rw [← hcd]
    push_cast
    refine W.valuation.map_add_lt ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hW1Impl c)) h₁
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hW1Impl d)) h₂
  refine ⟨r, r.2, ?_, fun b hb => ?_⟩
  · have : (r : K) = 1 + ((r - 1 : A) : K) := by push_cast; ring
    rw [this, W.valuation.map_add_eq_of_lt_left (by rwa [map_one]), map_one]
  · have := hr _ (Submodule.mem_map_of_mem ((hN b).2 hb))
    rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 this
    rw [Algebra.smul_def] at hy
    change _ = (r : K) * b at hy
    rw [← hy]
    exact y.2

theorem equivEqZero {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (hc : c ≠ 0)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem algebraMapEqC {P : ValuationSubring K} (hP : ∀ c : k, algebraMap k K c ∈ P) {c : k}
    (hc : c ≠ 0) : P.valuation (algebraMap k K c) = 1 := by
  have h1 := hP c
  have h2 := hP c⁻¹
  have hu : IsUnit (⟨algebraMap k K c, h1⟩ : P) :=
    IsUnit.of_mul_eq_one (⟨_, h2⟩ : P) (Subtype.ext (by
      change algebraMap k K c * algebraMap k K c⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]))
  exact (P.valuation_eq_one_iff _).1 hu

theorem valuationIff_36 {P : ValuationSubring K} {f : K} (hf : f ≠ 0) :
    f⁻¹ ∉ P ↔ P.valuation f < 1 := by
  rw [← P.valuation_le_one_iff, not_le, Valuation.one_lt_val_iff _ (inv_ne_zero hf), inv_inv]

theorem fNeZero_3 {P : ValuationSubring K} {f : K} (h : P.valuation f = 1) : f ≠ 0 := by
  rintro rfl
  simp at h

variable [PerfectField k]

theorem rangeEqIdeal (aevalSubalgebraCoe_3 : TranscendentalElimConditionCondition) (aevalSubalgebraCoe_2 : SubringIsDedekindDomainCondition) (hPa : ClsPrimesCondition) (hPl : primeAlgebraicNumbers)
    (valuationAlgebraMap_6 : TranscendentalFiniteDimensional k K) (t : K) (W : ValuationSubring K) (ht : CoeffSubfieldCondition k t)
    (hW : Over k W) (htWImpl : t ∈ W) (hWNeTop : W ≠ ⊤) :
    ∃ x ∈ existsCharZeroIsAlgClosed_2 k t, ∃ u ∈ Algebra.adjoin k {t, x}, W.valuation u = 1 ∧
      ∀ b ∈ existsCharZeroIsAlgClosed_2 k t, u * b ∈ Algebra.adjoin k {t, x} := by
  classical
  set B := existsCharZeroIsAlgClosed_2 k t with hBdefImpl
  obtain ⟨⟨haffine, -, -⟩, hclImpl, -⟩ := aevalSubalgebraCoe_3 k K valuationAlgebraMap_6 t ht.1
  have hBMemW : ∀ b ∈ B, b ∈ W := fun b hb => (hclImpl W hW).2 htWImpl hb
  have : Algebra.FiniteType k B := haffine.finiteType
  have : IsDedekindDomain B := haffine.isDedekindDomainInProof
  obtain ⟨hToSubringHaffine_3, hToSubringHaffine_5, hToSubringHaffine_2⟩ := aevalSubalgebraCoe_2 K B.toSubring haffine.isDedekindDomainInProof haffine.fraction
  have hBotIdentity : ∀ f : K, (∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → f ∈ P) → f ∈ B :=
    fun f h => hToSubringHaffine_3 B.toSubring le_rfl f h
  have hIicFilter : (B.toSubring : Set K) ⊆ W := fun b hb => hBMemW b hb
  have : IsDiscreteValuationRing W := (((hPl k K valuationAlgebraMap_6).2.2.2 W hW).1 hWNeTop).1
  obtain ⟨ϖ, hComapIdentity_5, hValueNeZero_16, hOneStrictBound_5, hϖ⟩ : ∃ ϖ ∈ B, ϖ ≠ 0 ∧ W.valuation ϖ < 1 ∧
      ∀ f : K, W.valuation f < 1 → ∃ w : K, W.valuation w ≤ 1 ∧ f = w * ϖ := by
    obtain ⟨hAlgebraMapNeZero_2, hValueNeZero⟩ := IsDiscreteValuationRing.exists_irreducible W
    have hmax := (IsDiscreteValuationRing.irreducible_iff_uniformizer hAlgebraMapNeZero_2).1 hValueNeZero
    obtain ⟨s, hs, hsvImpl, pullInProof_24⟩ := (hToSubringHaffine_2 W hIicFilter).1 (hAlgebraMapNeZero_2 : K) hAlgebraMapNeZero_2.2
    have hs0 : s ≠ 0 := fNeZero_3 hsvImpl
    have hNeZeroDistinct_12 : (hAlgebraMapNeZero_2 : K) ≠ 0 := fun h => hValueNeZero.ne_zero (Subtype.ext h)
    refine ⟨s * hAlgebraMapNeZero_2, pullInProof_24, mul_ne_zero hs0 hNeZeroDistinct_12, ?_, fun f hf => ?_⟩
    · rw [map_mul, hsvImpl, one_mul]
      exact (W.valuation_lt_one_iff hAlgebraMapNeZero_2).1 (by rw [hmax]; exact Ideal.mem_span_singleton_self _)
    · have hfW : f ∈ W := (W.valuation_le_one_iff f).1 hf.le
      have hm : (⟨f, hfW⟩ : W) ∈ IsLocalRing.maximalIdeal W := (W.valuation_lt_one_iff _).2 hf
      rw [hmax] at hm
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
      refine ⟨a * s⁻¹, ?_, ?_⟩
      · rw [map_mul, map_inv₀, hsvImpl, inv_one, mul_one]
        exact (W.valuation_le_one_iff _).2 a.2
      · have : f = a * hAlgebraMapNeZero_2 := (congrArg Subtype.val ha).symm
        rw [this]
        field_simp
  have hValuationEqBy_25 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation ϖ := by
    intro f hf
    obtain ⟨w, hw, rfl⟩ := hϖ f hf
    rw [map_mul]
    exact mul_le_of_le_one_left' hw
  set φ : B →+* W := (B.val.toRingHom).codRestrict W (fun b => hBMemW b b.2)
  set Q : Ideal B := (IsLocalRing.maximalIdeal W).comap φ
  have hValuationIff_9 : ∀ b : B, b ∈ Q ↔ W.valuation (b : K) < 1 := fun b => W.valuation_lt_one_iff (φ b)
  have hQmax : Q.IsMaximal := by
    refine Ring.DimensionLEOne.maximalOfPrime ?_ inferInstance
    intro h
    have : (⟨ϖ, hComapIdentity_5⟩ : B) ∈ Q := (hValuationIff_9 _).2 hOneStrictBound_5
    rw [h, Ideal.mem_bot] at this
    exact hValueNeZero_16 (congrArg Subtype.val this)
  letI : Field (B ⧸ Q) := Ideal.Quotient.field Q
  have : Algebra.FiniteType k (B ⧸ Q) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k Q) (Ideal.Quotient.mkₐ_surjective k Q)
  have : Module.Finite k (B ⧸ Q) := finite_of_finite_type_of_isJacobsonRing k (B ⧸ Q)
  have : Algebra.IsSeparable k (B ⧸ Q) := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hmkImpl : ∀ (b : B) (p : k[X]),
      Ideal.Quotient.mk Q (aeval b p) = aeval (Ideal.Quotient.mk Q b) p :=
    fun b p => (aeval_algHom_apply (Ideal.Quotient.mkₐ k Q) b p).symm
  obtain ⟨α0, hα0⟩ := Field.exists_primitive_element k (B ⧸ Q)
  obtain ⟨α, hIntermediateFieldEqTop_10, hSubringIdentityNeLtOfLeOfLt⟩ : ∃ α : B ⧸ Q, k⟮α⟯ = ⊤ ∧ α ≠ 0 := by
    by_cases h : α0 = 0
    · refine ⟨1, ?_, one_ne_zero⟩
      rw [IntermediateField.adjoin_one, ← hα0, h, IntermediateField.adjoin_zero]
    · exact ⟨α0, hα0, h⟩
  have hgen : ∀ z : B ⧸ Q, ∃ p : k[X], aeval α p = z := by
    intro z
    have : z ∈ (k⟮α⟯).toSubalgebra := by rw [hIntermediateFieldEqTop_10]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic α), Algebra.adjoin_singleton_eq_range_aeval] at this
    obtain ⟨p, hp⟩ := this
    exact ⟨p, hp⟩
  set g := minpoly k α with hgdef
  have hsep : g.Separable := Algebra.IsSeparable.isSeparable k α
  have hg0 : g.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero (Algebra.IsIntegral.isIntegral α) hSubringIdentityNeLtOfLeOfLt
  have hAevalEqMinpoly : aeval α g = 0 := minpoly.aeval k α
  have htBImpl : t ∈ B := by
    rw [hBdefImpl, existsCharZeroIsAlgClosed_2, Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    exact isIntegral_algebraMap (R := Algebra.adjoin k {t}) (A := K)
      (x := ⟨t, Algebra.subset_adjoin rfl⟩)
  set tB : B := ⟨t, htBImpl⟩
  set coneRoot := minpoly k (Ideal.Quotient.mk Q tB)
  set spaceInProof_36 : K := aeval t coneRoot with aevalInProof_105
  have hByIdentity_868 : spaceInProof_36 ∈ B := by
    rw [aevalInProof_105, show t = (tB : K) from rfl, ← aeval_subalgebra_coe]
    exact (aeval tB coneRoot).2
  have hValuationEqBy_66 : W.valuation spaceInProof_36 < 1 := by
    have : aeval tB coneRoot ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hmkImpl]
      exact minpoly.aeval k _
    rw [hValuationIff_9, aeval_subalgebra_coe] at this
    exact this
  have hAevalSubalgebraCoe_2 : spaceInProof_36 ≠ 0 := fun h0 =>
    ht.1 ⟨coneRoot, minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), h0⟩

  have hWsubImpl : ∀ b ∈ B, W.valuation b ≤ 1 := fun b hb => (W.valuation_le_one_iff b).2 (hBMemW b hb)
  have hcoe : ∀ (b : B) (p : k[X]), ((aeval b p : B) : K) = aeval (b : K) p :=
    fun b p => aeval_subalgebra_coe p B b
  obtain ⟨x0, hx0⟩ := Ideal.Quotient.mk_surjective α
  obtain ⟨x1, hIdealQuotient_2, hx1⟩ : ∃ x1 : B, Ideal.Quotient.mk Q x1 = α ∧
      ¬ W.valuation (aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    by_contra hcon
    push_neg at hcon
    set aevalSubalgebraCoe_4 : B := ⟨ϖ, hComapIdentity_5⟩
    have hAevalSubalgebraCoe : aevalSubalgebraCoe_4 ∈ Q := (hValuationIff_9 _).2 hOneStrictBound_5
    have e0 := hcon x0 hx0
    have e1 := hcon (x0 + aevalSubalgebraCoe_4) (by rw [map_add, hx0, Ideal.Quotient.eq_zero_iff_mem.2 hAevalSubalgebraCoe, add_zero])
    obtain ⟨c, hc⟩ := binomExpansion (g.map (algebraMap k B)) x0 aevalSubalgebraCoe_4
    rw [derivative_map, eval_map_algebraMap, eval_map_algebraMap, eval_map_algebraMap] at hc
    have hc' := congrArg Subtype.val hc
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_pow, hcoe] at hc' e1
    have key : aeval (x0 : K) (derivative g) * ϖ =
        aeval ((x0 : K) + ϖ) g - aeval (x0 : K) g - (c : K) * ϖ ^ 2 := by
      rw [hc']
      ring
    have hle : W.valuation (aeval (x0 : K) (derivative g)) * W.valuation ϖ ≤
        W.valuation ϖ * W.valuation ϖ := by
      rw [← map_mul, key, ← pow_two]
      refine W.valuation.map_sub_le (W.valuation.map_sub_le e1 e0) ?_
      rw [map_mul, map_pow]
      exact mul_le_of_le_one_left' (hWsubImpl _ c.2)
    have hderImpl : W.valuation (aeval (x0 : K) (derivative g)) < 1 :=
      lt_of_le_of_lt (equivEqZero (by simpa using hValueNeZero_16) hle) hOneStrictBound_5
    have : Ideal.Quotient.mk Q (aeval x0 (derivative g)) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 ((hValuationIff_9 _).2 (by rwa [hcoe]))
    rw [hmkImpl, hx0] at this
    exact hsep.aeval_derivative_ne_zero hAevalEqMinpoly this

  have hPMembership : ∀ P : ValuationSubring K, (B.toSubring : Set K) ⊆ P → spaceInProof_36 ∈ P := fun P hP => hP hByIdentity_868
  set S : Finset (ValuationSubring K) := (hToSubringHaffine_5 spaceInProof_36⁻¹).toFinset with hSdef
  have hToSubringIff : ∀ P, P ∈ S ↔ (B.toSubring : Set K) ⊆ P ∧ P.valuation spaceInProof_36 < 1 := by
    intro P
    rw [hSdef, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, valuationIff_36 hAevalSubalgebraCoe_2]
  have hBallMembership_2 : W ∈ S := (hToSubringIff W).2 ⟨hIicFilter, hValuationEqBy_66⟩
  have hPowNePowNeZero_19 : spaceInProof_36 ^ 2 ≠ 0 := pow_ne_zero 2 hAevalSubalgebraCoe_2
  obtain ⟨x, hxS, hxO⟩ := hPa K B.toSubring haffine.isDedekindDomainInProof haffine.fraction S
    (fun P => if P = W then (x1 : K) else 0) (spaceInProof_36 ^ 2)⁻¹ (fun P hP => ((hToSubringIff P).1 hP).1)
  have hsplit : ∀ P : ValuationSubring K, ∀ a : K,
      x - a = spaceInProof_36 ^ 2 * ((spaceInProof_36 ^ 2)⁻¹ * (x - a)) := fun P a => by field_simp
  have hxB : x ∈ B := hBotIdentity x fun P hP => by
    by_cases errInProof_14 : P ∈ S
    · have hAsIdealIffValuation : (if P = W then (x1 : K) else 0) ∈ P := by
        split_ifs
        · exact hP x1.2
        · exact P.zero_mem
      have := add_mem hAsIdealIffValuation (mul_mem (pow_mem (hPMembership P hP) 2) (hxS P errInProof_14))
      rwa [← hsplit P, add_sub_cancel] at this
    · exact hxO P errInProof_14 hP
  have hxW : W.valuation (x - x1) ≤ W.valuation ϖ ^ 2 := by
    have h1 := hxS W hBallMembership_2
    rw [if_pos rfl] at h1
    rw [hsplit W, map_mul, map_pow]
    exact le_trans (mul_le_of_le_one_right' ((W.valuation_le_one_iff _).2 h1))
      (pow_le_pow_left' (hValuationEqBy_25 _ hValuationEqBy_66) 2)
  have hxP : ∀ P ∈ S, P ≠ W → P.valuation x < 1 := by
    intro P errInProof_14 hPW
    have h1 := hxS P errInProof_14
    rw [if_neg hPW, sub_zero] at h1
    have : x = spaceInProof_36 ^ 2 * ((spaceInProof_36 ^ 2)⁻¹ * x) := by field_simp
    rw [this, map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ((P.valuation_le_one_iff _).2 h1))
      (pow_lt_one' ((hToSubringIff P).1 errInProof_14).2 two_ne_zero)
  set aevalSubalgebraCoe : B := ⟨x, hxB⟩
  have hValuationEqPowLtOne_2 : W.valuation ϖ ^ 2 < 1 := pow_lt_one' hOneStrictBound_5 two_ne_zero
  have hIdealIdentity_14 : Ideal.Quotient.mk Q aevalSubalgebraCoe = α := by
    rw [← hIdealQuotient_2, Ideal.Quotient.eq, hValuationIff_9]
    exact lt_of_le_of_lt hxW hValuationEqPowLtOne_2

  have hCBound_2 : ∀ p : k[X], aeval x p ∈ B := fun p => by
    rw [show x = (aevalSubalgebraCoe : K) from rfl, ← hcoe]
    exact (aeval aevalSubalgebraCoe p).2
  obtain ⟨hx, hxdef⟩ : ∃ y : K, y = aeval x g := ⟨_, rfl⟩
  have hHxdefIdentity : hx ∈ B := hxdef ▸ hCBound_2 g
  have hdiff : W.valuation (hx - aeval (x1 : K) g) ≤ W.valuation ϖ ^ 2 := by
    obtain ⟨d, hd⟩ := sub_dvd_eval_sub aevalSubalgebraCoe x1 (g.map (algebraMap k B))
    rw [eval_map_algebraMap, eval_map_algebraMap] at hd
    have hd' := congrArg Subtype.val hd
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, hcoe] at hd'
    rw [hxdef, show x = (aevalSubalgebraCoe : K) from rfl, hd', map_mul]
    exact le_trans (mul_le_of_le_one_right' (hWsubImpl _ d.2)) hxW
  have hValuationEqBy_47 : W.valuation hx < 1 := by
    have : aeval aevalSubalgebraCoe g ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, hmkImpl, hIdealIdentity_14, hAevalEqMinpoly]
    rw [hValuationIff_9, hcoe] at this
    rwa [hxdef]
  have hValuationIdentity_130 : ¬ W.valuation hx ≤ W.valuation ϖ ^ 2 := fun h => hx1 (by
    have e : aeval (x1 : K) g = hx - (hx - aeval (x1 : K) g) := by ring
    rw [e]
    exact W.valuation.map_sub_le h hdiff)
  have hHxNeMapZero : hx ≠ 0 := fun h0 => hValuationIdentity_130 (by rw [h0, map_zero]; exact zero_le')
  have hValuationEqBy_46 : ∀ f : K, W.valuation f < 1 → W.valuation f ≤ W.valuation hx := by
    obtain ⟨w, hw, hwe⟩ := hϖ hx hValuationEqBy_47
    have hw1 : W.valuation w = 1 := by
      refine le_antisymm hw (not_lt.1 fun hlt => hValuationIdentity_130 ?_)
      obtain ⟨w', hw', hSpanEqSumMem⟩ := hϖ w hlt
      rw [hwe, hSpanEqSumMem, map_mul, map_mul, pow_two, mul_assoc]
      exact mul_le_of_le_one_left' hw'
    intro f hf
    rw [hwe, map_mul, hw1, one_mul]
    exact hValuationEqBy_25 f hf
  have hxunit : ∀ P ∈ S, P ≠ W → P.valuation hx = 1 := by
    intro P errInProof_14 hPW
    have hP := ((hToSubringIff P).1 errInProof_14).1
    have coneInProof_46 : ∀ c : k, algebraMap k K c ∈ P := fun c => hP (B.algebraMap_mem c)
    have e := congrArg (aeval x) (divX_mul_X_add g)
    simp only [map_add, map_mul, aeval_X, aeval_C] at e
    rw [hxdef, ← e]
    refine (P.valuation.map_add_eq_of_lt_right ?_).trans (algebraMapEqC coneInProof_46 hg0)
    rw [algebraMapEqC coneInProof_46 hg0, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((P.valuation_le_one_iff _).2 (hP (hCBound_2 _))))
      (hxP P errInProof_14 hPW)

  have hAddIdentity_124 : ∀ q ∈ B, W.valuation q < 1 → ∃ β ∈ B, ∃ γ ∈ B, q = spaceInProof_36 * β + hx * γ := by
    intro q coeffInProof_55 hq1Impl
    have hqPImpl : ∀ P ∈ S, q / hx ∈ P := by
      intro P hP
      rw [← P.valuation_le_one_iff, map_div₀]
      by_cases hPW : P = W
      · subst hPW
        exact (div_le_one₀ (zero_lt_iff.2 (by simpa using hHxNeMapZero))).2 (hValuationEqBy_46 q hq1Impl)
      · rw [hxunit P hP hPW, div_one, P.valuation_le_one_iff]
        exact ((hToSubringIff P).1 hP).1 coeffInProof_55
    obtain ⟨γ, hToSubringHaffine, hToSubringHaffine_4⟩ := hPa K B.toSubring haffine.isDedekindDomainInProof haffine.fraction S
      (fun _ => q / hx) spaceInProof_36⁻¹ (fun P hP => ((hToSubringIff P).1 hP).1)
    have pushNeg_4 : γ ∈ B := hBotIdentity γ fun P hP => by
      by_cases errInProof_14 : P ∈ S
      · have e : γ = q / hx + spaceInProof_36 * (spaceInProof_36⁻¹ * (γ - q / hx)) := by field_simp; ring
        rw [e]
        exact add_mem (hqPImpl P errInProof_14) (mul_mem (hPMembership P hP) (hToSubringHaffine P errInProof_14))
      · exact hToSubringHaffine_4 P errInProof_14 hP
    refine ⟨(q - hx * γ) / spaceInProof_36, hBotIdentity _ fun P hP => ?_, γ, pushNeg_4, by field_simp; ring⟩
    by_cases errInProof_14 : P ∈ S
    · have e : (q - hx * γ) / spaceInProof_36 = -hx * (spaceInProof_36⁻¹ * (γ - q / hx)) := by field_simp; ring
      rw [e]
      exact mul_mem (neg_mem (hP hHxdefIdentity)) (hToSubringHaffine P errInProof_14)
    · have hinv : spaceInProof_36⁻¹ ∈ P := by
        by_contra hc
        exact errInProof_14 ((hToSubringIff P).2 ⟨hP, (valuationIff_36 hAevalSubalgebraCoe_2).1 hc⟩)
      rw [div_eq_mul_inv]
      exact mul_mem (sub_mem (hP coeffInProof_55) (mul_mem (hP hHxdefIdentity) (hP pushNeg_4))) hinv
  have hsx : ({x} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert_of_mem t rfl)
  have hst : ({t} : Set K) ⊆ {t, x} := Set.singleton_subset_iff.2 (Set.mem_insert t {x})
  have hAB : Algebra.adjoin k {t, x} ≤ B := Algebra.adjoin_le (by
    rintro y (rfl | rfl)
    exacts [htBImpl, hxB])
  have hint : ∀ b ∈ B, IsIntegral (Algebra.adjoin k {t, x}) b := by
    intro b hb
    rw [hBdefImpl, existsCharZeroIsAlgClosed_2, Subalgebra.mem_restrictScalars, mem_integralClosure_iff] at hb
    exact isIntegralInProof_17 (Algebra.adjoin_mono hst) hb
  have hA1 : spaceInProof_36 ∈ Algebra.adjoin k {t, x} :=
    Algebra.adjoin_mono hst (aeval_mem_adjoin_singleton k t)
  have hA2 : hx ∈ Algebra.adjoin k {t, x} :=
    hxdef ▸ Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x)
  obtain ⟨u, hMem_23, hu1, hubImpl⟩ := conductorImpl W hAB hBMemW hint ⟨spaceInProof_36, hA1⟩ ⟨hx, hA2⟩ hValuationEqBy_66 hValuationEqBy_47 (by
    intro b hb
    obtain ⟨p, hp⟩ := hgen (Ideal.Quotient.mk Q ⟨b, hb⟩)
    have hq : W.valuation (b - aeval x p) < 1 := by
      have : (⟨b, hb⟩ - aeval aevalSubalgebraCoe p : B) ∈ Q := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hmkImpl, hIdealIdentity_14, hp, sub_self]
      have := (hValuationIff_9 _).1 this
      rw [Subalgebra.coe_sub, hcoe] at this
      exact this
    obtain ⟨β, hβ, γ, hγ, hqe⟩ := hAddIdentity_124 _ (B.sub_mem hb (hCBound_2 p)) hq
    refine ⟨aeval x p, Algebra.adjoin_mono hsx (aeval_mem_adjoin_singleton k x), β, hβ, γ, hγ, ?_⟩
    change b = aeval x p + spaceInProof_36 * β + hx * γ
    linear_combination hqe)
  exact ⟨x, hxB, u, hMem_23, hu1, hubImpl⟩

end projectiveVarietiesSmooth_3

theorem projectiveVarietiesSmooth_3 : ArithmeticCondition_10 := by
  intro _ _ aevalSubalgebraCoe_3 aevalSubalgebraCoe_2 hPa hPl k K _ _ _ _ valuationAlgebraMap_6 t W ht hW htWImpl
  by_cases hWNeTop : W = ⊤
  · obtain ⟨W', hW', hinv⟩ : ∃ W' : ValuationSubring K, Over k W' ∧ t⁻¹ ∉ W' := by
      by_contra hcon
      push_neg at hcon
      exact ht.1 (IsAlgebraic.inv_iff.1 (((hPl k K valuationAlgebraMap_6).2.1 t⁻¹).1 hcon))
    have hMemOrInvMemIdentity_3 : t ∈ W' := (W'.mem_or_inv_mem t).resolve_right hinv
    have hTopDistinct_4 : W' ≠ ⊤ := fun h => hinv (h ▸ trivial)
    obtain ⟨x, hx, u, hu, hu1, hubImpl⟩ :=
      projectiveVarietiesSmooth_3.rangeEqIdeal aevalSubalgebraCoe_3 aevalSubalgebraCoe_2 hPa hPl valuationAlgebraMap_6 t W' ht hW' hMemOrInvMemIdentity_3 hTopDistinct_4
    refine ⟨x, hx, u, hu, ?_, hubImpl⟩
    subst hWNeTop
    have hu0 : u ≠ 0 := projectiveVarietiesSmooth_3.fNeZero_3 hu1
    exact (ValuationSubring.valuation_eq_one_iff ⊤ ⟨u, trivial⟩).1
      (IsUnit.of_mul_eq_one (⟨u⁻¹, trivial⟩ : (⊤ : ValuationSubring K))
        (Subtype.ext (mul_inv_cancel₀ hu0)))
  · exact projectiveVarietiesSmooth_3.rangeEqIdeal aevalSubalgebraCoe_3 aevalSubalgebraCoe_2 hPa hPl valuationAlgebraMap_6 t W ht hW htWImpl hWNeTop

end Arithmetic.SmoothCurve
