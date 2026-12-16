module
public import P.BombieriLangHeights.IdealSheafHeights.ExplicitInequalities
public import P.BombieriLangHeights.IdealSheafHeights.Adjoin
public import P.EffectiveVojtaInequality.FunctionFieldDerivations.Derivation2

@[expose] public section

noncomputable section
namespace Arithmetic.CharZeroIntermediateFieldCondition_4
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open Arithmetic.ExplicitHeights

namespace OverValuationIdentityCondition

variable {K : Type} [Field K] [CharZero K]

theorem xMemO_2 (O : ValuationSubring K) (R : Subalgebra ℚ K) (hAintInProof : ∀ r ∈ R, r ∈ O) {x : K}
    (hx : IsIntegral R x) : x ∈ O := by
  let φ : R →+* O := (algebraMap R K).codRestrict O fun r => hAintInProof r r.2
  have h : IsIntegral O x := by
    simpa using hx.map_of_comp_eq φ (RingHom.id K) (by ext; rfl)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  rw [← hy]
  exact y.2

theorem isIntegralInProof_12 {R S : Subalgebra ℚ K} (hRS : R ≤ S) {x : K} (hx : IsIntegral R x) : IsIntegral S x := by
  simpa using hx.map_of_comp_eq (Subalgebra.inclusion hRS) (RingHom.id K) (by ext; rfl)

theorem isIntegralInProof_3 {R : Subalgebra ℚ K} {x : K} (hx : x ∈ R) : IsIntegral R x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : R))

theorem powIdentity_808 (F : Derivation ℚ K K) {u s s' P : K} (hu : u ≠ 0) (hs : s ≠ 0) (hs' : s' ≠ 0)
    (hP : P ≠ 0) : P ^ 2 * (F u / u) = F (s * (P * u)) * (s' * (P * u⁻¹)) * s⁻¹ * s'⁻¹ -
      P ^ 2 * (F s * s⁻¹) - P * F P := by
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem arithmeticMem_2 (hTrueGt_2 : CharZeroSubalgebraCondition_2 fun _ _ _ _ => True) (O : ValuationSubring K) (R : Subalgebra ℚ K)
    (succAboveInProof_3 : R.FG) (hAintInProof : ∀ r ∈ R, r ∈ O) (F : Derivation ℚ K K) (hF : ∀ r ∈ R, IsIntegral R (F r)) {h u s s' : K}
    (N : ℕ) (hh : h ≠ 0) (hHMemR : h ∈ R) (isHomogeneousInProof_97 : IsIntegral R (F h / h)) (hs : O.valuation s = 1)
    (hs' : O.valuation s' = 1) (hSMemR : s ∈ R) (hRMembership_3 : s' ∈ R) (ha : s * (h ^ N * u) ∈ R)
    (ha' : s' * (h ^ N * u⁻¹) ∈ R) : F u / u ∈ O := by
  classical
  by_cases hu : u = 0
  · simp [hu]
  have hs0 : s ≠ 0 := fun h0 => by simp [h0] at hs
  have hFinitePlaceIdentity_2 : s' ≠ 0 := fun h0 => by simp [h0] at hs'
  have hP : h ^ N ≠ 0 := pow_ne_zero _ hh
  set R' : Subalgebra ℚ K := R ⊔ Algebra.adjoin ℚ {s⁻¹, s'⁻¹} with hR'
  have hUnivEqCardUniv : R ≤ R' := le_sup_left
  have hinv : s⁻¹ ∈ R' ∧ s'⁻¹ ∈ R' :=
    ⟨le_sup_right (a := R) (Algebra.subset_adjoin (by simp)),
      le_sup_right (a := R) (Algebra.subset_adjoin (by simp))⟩
  let subalgebraInProof_278 : Subalgebra ℚ K :=
    { O.toSubring with algebraMap_mem' := fun q => hAintInProof _ (R.algebraMap_mem q) }
  have hByIdentity_858 : ∀ r ∈ R', r ∈ O := by
    intro r hr
    have hle : R' ≤ subalgebraInProof_278 := by
      refine sup_le (fun x hx => hAintInProof x hx) (Algebra.adjoin_le ?_)
      intro x hx
      rcases hx with rfl | rfl
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs])
      · exact (O.valuation_le_one_iff _).1 (by simp [map_inv₀, hs'])
    exact hle hr
  have hByIdentity_486 : R'.FG := by
    refine succAboveInProof_3.sup ?_
    simpa using Subalgebra.fg_adjoin_finset (R := ℚ) ({s⁻¹, s'⁻¹} : Finset K)
  have hIsIntegralEqBy_17 : ∀ r ∈ R', IsIntegral R' (F r) := by
    have hS : ∀ x ∈ (R : Set K) ∪ {s⁻¹, s'⁻¹}, IsIntegral R' x ∧ IsIntegral R' (F x) := by
      intro x hx
      rcases hx with hx | hx
      · exact ⟨isIntegralInProof_3 (hUnivEqCardUniv hx), isIntegralInProof_12 hUnivEqCardUniv (hF x hx)⟩
      · have key : ∀ t ∈ R, t⁻¹ ∈ R' → t ≠ 0 → IsIntegral R' (F t⁻¹) := by
          intro t ht hti ht0Impl
          have e : F t⁻¹ = -(F t * (t⁻¹ * t⁻¹)) := by
            rw [Derivation.leibniz_inv, smul_eq_mul]
            ring
          rw [e]
          exact ((isIntegralInProof_12 hUnivEqCardUniv (hF t ht)).mul
            ((isIntegralInProof_3 hti).mul (isIntegralInProof_3 hti))).neg
        rcases hx with rfl | rfl
        · exact ⟨isIntegralInProof_3 hinv.1, key _ hSMemR hinv.1 hs0⟩
        · exact ⟨isIntegralInProof_3 hinv.2, key _ hRMembership_3 hinv.2 hFinitePlaceIdentity_2⟩
    intro r hr
    have hr' : r ∈ Algebra.adjoin ℚ ((R : Set K) ∪ {s⁻¹, s'⁻¹}) := by
      rwa [Algebra.adjoin_union, Algebra.adjoin_eq]
    exact (adjoinIsIntegral R' F _ hS r hr').2
  have halg : IsAlgebraic R' u := by
    have hc : s * h ^ N ∈ R' := hUnivEqCardUniv (R.mul_mem hSMemR (R.pow_mem hHMemR N))
    have hc0 : s * h ^ N ≠ 0 := mul_ne_zero hs0 hP
    refine ⟨Polynomial.C (⟨s * h ^ N, hc⟩ : R') * Polynomial.X - Polynomial.C ⟨s * (h ^ N * u), hUnivEqCardUniv ha⟩,
      ?_, ?_⟩
    · intro h0
      have := congrArg (fun p => Polynomial.coeff p 1) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, ite_true,
        Polynomial.coeff_zero] at this
      apply hc0
      simpa using congrArg Subtype.val this
    · simp [Polynomial.aeval_def, Polynomial.eval₂_sub, mul_assoc]
  have valuationWithZero_4 : IsIntegral R' (h ^ (2 * N) * (F u / u)) := by
    rw [pow_mul', powIdentity_808 F hu hs0 hFinitePlaceIdentity_2 hP]
    have hPR : h ^ N ∈ R := R.pow_mem hHMemR N
    refine IsIntegral.sub (IsIntegral.sub ?_ ?_) ?_
    · exact (((isIntegralInProof_12 hUnivEqCardUniv (hF _ ha)).mul (isIntegralInProof_3 (hUnivEqCardUniv ha'))).mul
        (isIntegralInProof_3 hinv.1)).mul (isIntegralInProof_3 hinv.2)
    · exact (isIntegralInProof_3 (hUnivEqCardUniv (R.pow_mem hPR 2))).mul
        ((isIntegralInProof_12 hUnivEqCardUniv (hF _ hSMemR)).mul (isIntegralInProof_3 hinv.1))
    · exact (isIntegralInProof_3 (hUnivEqCardUniv hPR)).mul (isIntegralInProof_12 hUnivEqCardUniv (hF _ hPR))
  have := hTrueGt_2 K R' F h u (2 * N) trivial hByIdentity_486 hIsIntegralEqBy_17 (hUnivEqCardUniv hHMemR) hh (isIntegralInProof_12 hUnivEqCardUniv isHomogeneousInProof_97) halg valuationWithZero_4
  exact xMemO_2 O R' hByIdentity_858 this

end OverValuationIdentityCondition

open Arithmetic.CharZeroIntermediateFieldCondition_4.OverValuationIdentityCondition in
theorem dualHcard : LiftPairConditionCondition_2 := by
  classical
  intro dual ext hTrueGt_2 G hclosedInProof_6 E _ O g A h u s s' N D algebraicClosureInProof_19 hy hcard hA hh hs hs' hadj hD
  obtain ⟨ι, hfin, ξ, R, hξ, hAlgOfSizeEqBy, succAboveInProof_3, hAintInProof, hNsmulMemIdentity, hOneLeValIff_2⟩ := hclosedInProof_6 E O g algebraicClosureInProof_19 hy hcard
  have := Fintype.ofFinite ι
  obtain ⟨Dd, -, hDd⟩ := dual E.K ⊥ ι ξ ((DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.isTranscendenceBasisIff ξ).2 hξ)
  have hValueNeZero_17 : ∀ j, ξ j ≠ 0 := fun j => hξ.1.ne_zero j
  let F : ι → Derivation ℚ E.K E.K := fun j => ξ j • Dd j
  have hDerivation_2 : ∀ j k, F j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    change ξ j * Dd j (ξ k) = _
    rw [hDd]
    split_ifs with hjk
    · rw [hjk, mul_one]
    · rw [mul_zero]
  have weierstrassPInProof_12 : ∀ j k, ∃ c : ℚ, F j (ξ k) = c • ξ k := fun j k =>
    ⟨if j = k then 1 else 0, by rw [hDerivation_2]; split_ifs <;> simp⟩
  have hsum : D = ∑ j, (D (ξ j) / ξ j) • F j := by
    have h0 := ext E.K ⊥ E.K ι ξ ((DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.isTranscendenceBasisIff ξ).2 hξ)
      (D - ∑ j, (D (ξ j) / ξ j) • F j) ?_ ?_
    · exact sub_eq_zero.1 h0
    · intro x hx
      obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
      exact Derivation.map_algebraMap _ q
    · intro k
      rw [Derivation.sub_apply, DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.sumIdentity_9, sub_eq_zero]
      simp_rw [hDerivation_2]
      rw [Finset.sum_eq_single k (fun j _ hjk => by rw [ite_eq_right_iff.2 (fun h => absurd h hjk), mul_zero])
        (fun hk => absurd (Finset.mem_univ k) hk), ite_eq_left_iff.2 (fun h => absurd rfl h), div_mul_cancel₀ _ (hValueNeZero_17 k)]
  have supportCoeff_37 : Algebra.adjoin ℚ A ≤ R :=
    Algebra.adjoin_le fun a ha => hNsmulMemIdentity a trivial (hA a (Set.mem_insert_of_mem _ ha)).1
      (hA a (Set.mem_insert_of_mem _ ha)).2
  have hmem : ∀ a ∈ ({s, s', s * (h ^ N * u), s' * (h ^ N * u⁻¹)} : Set E.K), a ∈ R := fun a ha => supportCoeff_37 (hadj a ha)
  have submoduleSubfield_5 := hA h (Set.mem_insert _ _)
  have htermImpl : ∀ j, F j u / u ∈ O := fun j =>
    arithmeticMem_2 hTrueGt_2 O R succAboveInProof_3 hAintInProof (F j) (hOneLeValIff_2 (F j) (weierstrassPInProof_12 j)).1 N hh (hNsmulMemIdentity h trivial submoduleSubfield_5.1 submoduleSubfield_5.2)
      ((hOneLeValIff_2 (F j) (weierstrassPInProof_12 j)).2 h trivial submoduleSubfield_5.1) hs hs' (hmem _ (by simp)) (hmem _ (by simp))
      (hmem _ (by simp)) (hmem _ (by simp))
  have hcoefImpl : ∀ j, D (ξ j) / ξ j ∈ O := fun j =>
    (O.valuation_le_one_iff _).1 (hD (ξ j) trivial (hAlgOfSizeEqBy j)).1
  have hValuationEqOne : D u = ∑ j, D (ξ j) / ξ j * F j u := by
    rw [← DerivationCharZeroTheory.ArithmeticAbelianHeightsCondition_15.sumIdentity_9, ← hsum]
  rw [hValuationEqOne, Finset.sum_div]
  exact sum_mem fun j _ => by rw [mul_div_assoc]; exact O.mul_mem _ _ (hcoefImpl j) (htermImpl j)

end Arithmetic.CharZeroIntermediateFieldCondition_4
