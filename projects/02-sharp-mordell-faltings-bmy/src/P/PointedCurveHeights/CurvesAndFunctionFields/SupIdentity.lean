import P.PointedCurveHeights.CurvesAndFunctionFields.DimensionSections

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace specIdentityIsDiscreteValuation

open IsLocalRing Polynomial IntermediateField

variable {M : ModelInProof} (Γ : ModelValuationSubringFieldAdjoinData M)

theorem valuationIff_57 (hC : ValuationSubringSurjectiveCondition) (f : Γ.V) : Γ.ρ f = 0 ↔ Γ.V.valuation f.1 < 1 :=
  (hC M.K Γ.L Γ.V Γ.ρ ⊤ Γ.gEqInl).1 f

theorem valuationIffMaximalIdeal_4 (hC : ValuationSubringSurjectiveCondition) (a : M.O) :
    Γ.V.valuation (algebraMap M.O M.K a) < 1 ↔ a ∈ maximalIdeal M.O := by
  rw [← valuationIff_57 Γ hC ⟨_, Γ.base a⟩, Γ.const, map_eq_zero_iff _ (algebraMap M.AlgebraicClosureMvPolynomialCarrier Γ.L).injective,
    residue_eq_zero_iff]

theorem algebraMapIff_49 (hC : ValuationSubringSurjectiveCondition) (a : M.F) :
    algebraMap M.F M.K a ∈ Γ.V ↔ a ∈ (algebraMap M.O M.F).range := by
  constructor
  · intro ha
    rcases ValuationRing.isInteger_or_isInteger M.O a with h | h
    · obtain ⟨b, hb⟩ := h
      exact ⟨b, hb⟩
    · obtain ⟨b, hb⟩ := h
      by_cases hu : IsUnit b
      · refine ⟨(hu.unit⁻¹ : M.Oˣ), ?_⟩
        have hb' : algebraMap M.O M.F b = a⁻¹ := hb
        rw [← inv_inv a, ← hb', map_units_inv]
        rfl
      · have hm : b ∈ maximalIdeal M.O := hu
        have hlt := (valuationIffMaximalIdeal_4 Γ hC b).2 hm
        have hb' : algebraMap M.O M.K b = (algebraMap M.F M.K a)⁻¹ := by
          rw [IsScalarTower.algebraMap_apply M.O M.F M.K, show algebraMap M.O M.F b = a⁻¹ from hb,
            map_inv₀]
        by_cases ha0 : a = 0
        · exact ⟨0, by simp [ha0]⟩
        exfalso
        have hNeInProof : algebraMap M.F M.K a ≠ 0 := by simpa using ha0
        have h1 : Γ.V.valuation (algebraMap M.F M.K a) *
            Γ.V.valuation (algebraMap M.O M.K b) = 1 := by
          rw [← map_mul, hb', mul_inv_cancel₀ hNeInProof, map_one]
        have hle := (Γ.V.valuation_le_one_iff _).2 ha
        have : Γ.V.valuation (algebraMap M.F M.K a) * Γ.V.valuation (algebraMap M.O M.K b) < 1 :=
          lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt
        exact absurd h1 (ne_of_lt this)
  · rintro ⟨b, rfl⟩
    rw [← IsScalarTower.algebraMap_apply]
    exact Γ.base b


section EtaleCoordinates

variable {C : Subalgebra M.O M.K} (hCV : (C : Set M.K) ⊆ Γ.V)

def mvPolynomialIdentity_12 : C →+* Γ.V where
  toFun c := ⟨c.1, hCV c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

def isPrimeIffEval : Ideal C := (maximalIdeal Γ.V).comap (mvPolynomialIdentity_12 Γ hCV)

instance : (isPrimeIffEval Γ hCV).IsPrime := Ideal.comap_isPrime _ _

theorem asIdealIffNorm (c : C) : c ∈ isPrimeIffEval Γ hCV ↔ Γ.V.valuation c.1 < 1 :=
  Γ.V.valuation_lt_one_iff (mvPolynomialIdentity_12 Γ hCV c)

theorem iffValuationIff (hC : ValuationSubringSurjectiveCondition) (c : C) :
    Γ.ρ (mvPolynomialIdentity_12 Γ hCV c) = 0 ↔ c ∈ isPrimeIffEval Γ hCV := by
  rw [valuationIff_57 Γ hC, asIdealIffNorm]
  rfl

theorem aevalIdentity_731 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (mvPolynomialIdentity_12 Γ hCV (aeval (⟨w, hw⟩ : C) g)) = aeval (Γ.ρ z) (g.map (residue M.O)) := by
  have h := Polynomial.ringHom_ext
    (f := (Γ.ρ.comp (mvPolynomialIdentity_12 Γ hCV)).comp (aeval (⟨w, hw⟩ : C)).toRingHom)
    (g := (aeval (Γ.ρ z)).toRingHom.comp (mapRingHom (residue M.O))) (fun a => ?_) ?_
  · exact DFunLike.congr_fun h g
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C,
      coe_mapRingHom, map_C]
    exact Γ.const a
  · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X,
      coe_mapRingHom, map_X]
    exact congrArg Γ.ρ (Subtype.ext hz.symm)

theorem isUnitInProof_113 (hC : ValuationSubringSurjectiveCondition) (s : (isPrimeIffEval Γ hCV).primeCompl) :
    IsUnit ((Γ.ρ.comp (mvPolynomialIdentity_12 Γ hCV)) s) :=
  isUnit_iff_ne_zero.2 fun h => s.2 ((iffValuationIff Γ hCV hC s).1 h)

def polynomialIdentity (hC : ValuationSubringSurjectiveCondition) : Localization.AtPrime (isPrimeIffEval Γ hCV) →+* Γ.L :=
  IsLocalization.lift (M := (isPrimeIffEval Γ hCV).primeCompl) (isUnitInProof_113 Γ hCV hC)

theorem polynomialIdentityIdentity_100 (hC : ValuationSubringSurjectiveCondition) (c : C) (s : (isPrimeIffEval Γ hCV).primeCompl) :
    Γ.ρ (mvPolynomialIdentity_12 Γ hCV c) =
      Γ.ρ (mvPolynomialIdentity_12 Γ hCV s) * polynomialIdentity Γ hCV hC (IsLocalization.mk' _ c s) := by
  unfold polynomialIdentity
  exact (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (isPrimeIffEval Γ hCV))
    (isUnitInProof_113 Γ hCV hC) c _ s).1 rfl

theorem isLocalHomPolynomialIdentity (hC : ValuationSubringSurjectiveCondition) : IsLocalHom (polynomialIdentity Γ hCV hC) := by
  refine ⟨fun x hx => ?_⟩
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (isPrimeIffEval Γ hCV).primeCompl x
  dsimp only at hx
  rw [IsLocalization.AtPrime.isUnit_mk'_iff]
  intro hc
  have h := polynomialIdentityIdentity_100 Γ hCV hC c s
  rw [(iffValuationIff Γ hCV hC c).2 hc] at h
  have hs : Γ.ρ (mvPolynomialIdentity_12 Γ hCV s) ≠ 0 := fun h0 => s.2 ((iffValuationIff Γ hCV hC s).1 h0)
  exact hx.ne_zero ((mul_eq_zero.1 h.symm).resolve_left hs)

def finrankBound (hC : ValuationSubringSurjectiveCondition) : (isPrimeIffEval Γ hCV).ResidueField →+* Γ.L :=
  haveI := isLocalHomPolynomialIdentity Γ hCV hC
  IsLocalRing.ResidueField.lift (polynomialIdentity Γ hCV hC)

theorem finrankBoundEqPolynomialIdentity_2 (hC : ValuationSubringSurjectiveCondition) (x : Localization.AtPrime (isPrimeIffEval Γ hCV)) :
    finrankBound Γ hCV hC (residue _ x) = polynomialIdentity Γ hCV hC x := by
  have := isLocalHomPolynomialIdentity Γ hCV hC
  exact IsLocalRing.ResidueField.lift_residue_apply _ _

theorem surjectiveFinrankBound (hC : ValuationSubringSurjectiveCondition)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) :
    Function.Surjective (finrankBound Γ hCV hC) := by
  intro y
  obtain ⟨f, rfl⟩ := Γ.gEqInl y
  obtain ⟨s, hs, hvImpl, hsfImpl⟩ := hloc f.1 f.2
  have hspImpl : (⟨s, hs⟩ : C) ∈ (isPrimeIffEval Γ hCV).primeCompl := by
    show ¬ _ ∈ isPrimeIffEval Γ hCV
    rw [asIdealIffNorm]
    simp [hvImpl]
  refine ⟨residue _ (IsLocalization.mk' _ (⟨s * f.1, hsfImpl⟩ : C) ⟨⟨s, hs⟩, hspImpl⟩), ?_⟩
  rw [finrankBoundEqPolynomialIdentity_2]
  have h := polynomialIdentityIdentity_100 Γ hCV hC ⟨s * f.1, hsfImpl⟩ ⟨⟨s, hs⟩, hspImpl⟩
  have h2 : mvPolynomialIdentity_12 Γ hCV ⟨s * f.1, hsfImpl⟩ = mvPolynomialIdentity_12 Γ hCV ⟨s, hs⟩ * f := rfl
  have hs0 : Γ.ρ (mvPolynomialIdentity_12 Γ hCV ⟨s, hs⟩) ≠ 0 := fun h0 => hspImpl ((iffValuationIff Γ hCV hC _).1 h0)
  rw [h2, map_mul] at h
  exact (mul_left_cancel₀ hs0 h).symm

end EtaleCoordinates


section Finite

variable {C : Subalgebra M.O M.K} (hCV : (C : Set M.K) ⊆ Γ.V)

theorem aevalMembership_40 {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w) (g : M.O[X]) :
    Γ.ρ (mvPolynomialIdentity_12 Γ hCV (aeval (⟨w, hw⟩ : C) g)) ∈ M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ z⟯ := by
  rw [aevalIdentity_731 Γ hCV hw z hz]
  exact IntermediateField.algebra_adjoin_le_adjoin M.AlgebraicClosureMvPolynomialCarrier _ (aeval_mem_adjoin_singleton M.AlgebraicClosureMvPolynomialCarrier _)

set_option maxHeartbeats 800000 in
include hCV in
theorem adjoinIntegralClosure (hC : ValuationSubringSurjectiveCondition) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale)
    (hloc : ∀ f ∈ Γ.V, ∃ s ∈ C, Γ.V.valuation s = 1 ∧ s * f ∈ C) (z : Γ.V) (hz : z.1 = w) :
    FiniteDimensional M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ z⟯ Γ.L := by
  classical
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := isPrimeIffEval Γ hCV
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hfin : Module.Finite p'.ResidueField q.ResidueField := inferInstance
  have fMembership : ∀ g : M.O[X], finrankBound Γ hCV hC (algebraMap M.O[X] q.ResidueField g) ∈ M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ z⟯ := by
    intro g
    change finrankBound Γ hCV hC (residue _ (algebraMap C (Localization.AtPrime q)
      (aeval (⟨w, hw⟩ : C) g))) ∈ _
    rw [finrankBoundEqPolynomialIdentity_2]
    unfold polynomialIdentity
    rw [IsLocalization.lift_eq]
    exact aevalMembership_40 Γ hCV hw z hz g
  have hg' : ∀ g : M.O[X], finrankBound Γ hCV hC (algebraMap p'.ResidueField q.ResidueField
      (residue _ (algebraMap M.O[X] (Localization.AtPrime p') g))) ∈ M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ z⟯ := by
    intro g
    have e : residue (Localization.AtPrime p') (algebraMap M.O[X] _ g) =
      algebraMap M.O[X] p'.ResidueField g := rfl
    rw [e, ← IsScalarTower.algebraMap_apply]
    exact fMembership g
  have hbase : ∀ a : p'.ResidueField,
      finrankBound Γ hCV hC (algebraMap p'.ResidueField q.ResidueField a) ∈ M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ z⟯ := by
    intro a
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective a
    obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p'.primeCompl x
    dsimp only
    have hspec := IsLocalization.mk'_spec (Localization.AtPrime p') g s
    have hs : residue (Localization.AtPrime p') (algebraMap M.O[X] _ (s : M.O[X])) ≠ 0 := by
      rw [Ne, residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      exact IsLocalization.map_units _ s
    have heq : residue _ (IsLocalization.mk' (Localization.AtPrime p') g s) =
        residue _ (algebraMap M.O[X] (Localization.AtPrime p') g) /
          residue _ (algebraMap M.O[X] (Localization.AtPrime p') (s : M.O[X])) := by
      rw [eq_div_iff hs, ← map_mul, hspec]
    rw [heq, map_div₀, map_div₀]
    exact div_mem (hg' g) (hg' s)
  obtain ⟨T, hT⟩ := hfin.fg_top
  refine Module.Finite.of_fg_top ⟨T.image (finrankBound Γ hCV hC), ?_⟩
  rw [eq_top_iff]
  rintro y -
  obtain ⟨r, rfl⟩ := surjectiveFinrankBound Γ hCV hC hloc y
  have hr : r ∈ Submodule.span p'.ResidueField (T : Set q.ResidueField) := hT ▸ Submodule.mem_top
  induction hr using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rw [Finset.coe_image]
    exact ⟨x, hx, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have e : finrankBound Γ hCV hC (a • x) =
        finrankBound Γ hCV hC (algebraMap p'.ResidueField q.ResidueField a) * finrankBound Γ hCV hC x := by
      rw [← map_mul, ← Algebra.smul_def a x]
    rw [e]
    exact Submodule.smul_mem _ (⟨_, hbase a⟩ : M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ z⟯) hx

end Finite

section Gen

variable {C : Subalgebra M.O M.K} (hCV : (C : Set M.K) ⊆ Γ.V)

include hCV in
theorem valuationIffMaximalIdeal (hC : ValuationSubringSurjectiveCondition) {w : M.K} (hw : w ∈ C) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) (g : M.O[X]) :
    Γ.V.valuation (aeval (⟨w, hw⟩ : C) g).1 < 1 ↔ g ∈ Ideal.span {Polynomial.C π} := by
  rw [← asIdealIffNorm Γ hCV, ← iffValuationIff Γ hCV hC, aevalIdentity_731 Γ hCV hw z hz,
    Ideal.mem_span_singleton, Polynomial.C_dvd_iff_dvd_coeff]
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 hπ
  constructor
  · intro h n
    have h0 : g.map (residue M.O) = 0 := (transcendental_iff.1 ht) _ h
    have := congrArg (fun p => Polynomial.coeff p n) h0
    simp only [coeff_map, coeff_zero, residue_eq_zero_iff, hm] at this
    exact Ideal.mem_span_singleton.1 this
  · intro h
    have h0 : g.map (residue M.O) = 0 := by
      ext n
      rw [coeff_map, coeff_zero, residue_eq_zero_iff, hm]
      exact Ideal.mem_span_singleton.2 (h n)
    rw [h0, map_zero]

include hCV in
theorem maximalIdealEqIdeal_6 (hC : ValuationSubringSurjectiveCondition) {w : M.K} (hw : w ∈ C)
    (het : (aeval (⟨w, hw⟩ : C) : M.O[X] →ₐ[M.O] C).toRingHom.Etale) (z : Γ.V) (hz : z.1 = w)
    (ht : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    maximalIdeal (Localization.AtPrime (isPrimeIffEval Γ hCV)) =
      Ideal.span {algebraMap C (Localization.AtPrime (isPrimeIffEval Γ hCV)) (algebraMap M.O C π)} := by
  let : Algebra M.O[X] C := (aeval (⟨w, hw⟩ : C)).toRingHom.toAlgebra
  have : Algebra.Etale M.O[X] C := het
  let q := isPrimeIffEval Γ hCV
  let p' := q.under M.O[X]
  let := Localization.AtPrime.algebraOfLiesOver p' q
  have hu : Algebra.IsUnramifiedAt M.O[X] q := inferInstance
  have h := ((Algebra.isUnramifiedAt_iff_map_eq M.O[X] p' q).1 hu).2
  have hp' : p' = Ideal.span {Polynomial.C π} := by
    ext g
    rw [← valuationIffMaximalIdeal Γ hCV hC hw z hz ht hπ g, ← asIdealIffNorm Γ hCV]
    rfl
  rw [← h, hp', Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply M.O[X] C]
  congr 3
  exact aeval_C _ _

end Gen


section Local

variable {C : Subalgebra M.O M.K} (hCV : (C : Set M.K) ⊆ Γ.V)

theorem valuationEqOne_207 (s : (isPrimeIffEval Γ hCV).primeCompl) : Γ.V.valuation (s : C).1 = 1 :=
  le_antisymm ((Γ.V.valuation_le_one_iff _).2 (hCV (s : C).2))
    (not_lt.1 fun h => s.2 ((asIdealIffNorm Γ hCV _).2 h))

theorem isUnitAlgebraMap_5 (s : (isPrimeIffEval Γ hCV).primeCompl) : IsUnit (algebraMap C M.K s) := by
  refine isUnit_iff_ne_zero.2 fun h => ?_
  have := valuationEqOne_207 Γ hCV s
  rw [show (s : C).1 = 0 from h, map_zero] at this
  exact zero_ne_one this

def supIdentity : Localization.AtPrime (isPrimeIffEval Γ hCV) →+* M.K :=
  IsLocalization.lift (M := (isPrimeIffEval Γ hCV).primeCompl) (isUnitAlgebraMap_5 Γ hCV)

theorem supIdentityIdentity_36 (c : C) (s : (isPrimeIffEval Γ hCV).primeCompl) :
    supIdentity Γ hCV (IsLocalization.mk' _ c s) * (s : C).1 = c.1 := by
  unfold supIdentity
  have := (IsLocalization.lift_mk'_spec (S := Localization.AtPrime (isPrimeIffEval Γ hCV))
    (isUnitAlgebraMap_5 Γ hCV) c _ s).1 rfl
  rw [mul_comm]
  exact this.symm

theorem supIdentityEqAlgebraMap_2 (c : C) : supIdentity Γ hCV (algebraMap C _ c) = algebraMap C M.K c :=
  IsLocalization.lift_eq _ _

theorem valuationLeOne_66 (x : Localization.AtPrime (isPrimeIffEval Γ hCV)) : Γ.V.valuation (supIdentity Γ hCV x) ≤ 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (isPrimeIffEval Γ hCV).primeCompl x
  dsimp only
  have h := congrArg Γ.V.valuation (supIdentityIdentity_36 Γ hCV c s)
  rw [map_mul, valuationEqOne_207, mul_one] at h
  rw [h]
  exact (Γ.V.valuation_le_one_iff _).2 (hCV c.2)

theorem valuationLtOne_156 (x : Localization.AtPrime (isPrimeIffEval Γ hCV)) (hx : ¬ IsUnit x) :
    Γ.V.valuation (supIdentity Γ hCV x) < 1 := by
  obtain ⟨⟨c, s⟩, rfl⟩ := IsLocalization.mk'_surjective (isPrimeIffEval Γ hCV).primeCompl x
  dsimp only at hx ⊢
  rw [IsLocalization.AtPrime.isUnit_mk'_iff] at hx
  have h := congrArg Γ.V.valuation (supIdentityIdentity_36 Γ hCV c s)
  rw [map_mul, valuationEqOne_207, mul_one] at h
  rw [h]
  exact (asIdealIffNorm Γ hCV c).1 (not_not.1 hx)

theorem supIdentityEqF [IsFractionRing C M.K] [ValuationRing (Localization.AtPrime (isPrimeIffEval Γ hCV))]
    (f : M.K) (hf : f ∈ Γ.V) : ∃ x, supIdentity Γ hCV x = f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := C) f
  have hb0Impl : algebraMap C M.K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (algebraMap C (Localization.AtPrime (isPrimeIffEval Γ hCV)) a)
    (algebraMap C _ b)
  · have h1 := congrArg (supIdentity Γ hCV) hc
    rw [map_mul, supIdentityEqAlgebraMap_2, supIdentityEqAlgebraMap_2] at h1
    have ha : algebraMap C M.K a ≠ 0 := by
      rintro h
      exact hb0Impl (by rw [← h1]; exact mul_eq_zero_of_left h _)
    have hc0 : supIdentity Γ hCV c ≠ 0 := by
      rintro h
      exact hb0Impl (by rw [← h1]; exact mul_eq_zero_of_right _ h)
    by_cases hu : IsUnit c
    · refine ⟨((hu.unit⁻¹ : (Localization.AtPrime (isPrimeIffEval Γ hCV))ˣ) : _), ?_⟩
      rw [map_units_inv, IsUnit.unit_spec, ← h1]
      field_simp
    · exfalso
      have hlt := valuationLtOne_156 Γ hCV c hu
      have hprodImpl : (algebraMap C M.K a / algebraMap C M.K b) * supIdentity Γ hCV c = 1 := by
        rw [← h1]
        field_simp
      have := congrArg Γ.V.valuation hprodImpl
      rw [map_mul, map_one] at this
      have hle := (Γ.V.valuation_le_one_iff _).2 hf
      exact absurd this (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_left' hle) hlt))
  · have h1 := congrArg (supIdentity Γ hCV) hc
    rw [map_mul, supIdentityEqAlgebraMap_2, supIdentityEqAlgebraMap_2] at h1
    exact ⟨c, by rw [← h1]; field_simp⟩

end Local


theorem algebraMapNeZero_29 {a : M.O} (ha : a ≠ 0) : algebraMap M.O M.K a ≠ 0 := by
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  exact (_root_.map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).2 ha)

theorem algebraMapMapRingHom (hC : ValuationSubringSurjectiveCondition) (hCNImpl : IsDomainIsIntegrallyClosedCondition_3) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.valuationConditionIff) (hcVImpl : (c.1 : Set M.K) ⊆ Γ.V) (z : Γ.V) (hz : z.1 = c.2)
    (ht : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ z)) {π : M.O} (hπ : Irreducible π) :
    (∀ f ∈ Γ.V, ∃ s ∈ c.1, Γ.V.valuation s = 1 ∧ s * f ∈ c.1) ∧ IsNoetherianRing Γ.V ∧
      ∀ f ∈ Γ.V, Γ.V.valuation f < 1 → ∃ g ∈ Γ.V, f = algebraMap M.O M.K π * g := by
  obtain ⟨hfr, hw, het⟩ := M.atlas.chartImpl c hc
  have hnoeth : IsNoetherianRing c.1 := (hCNImpl M.O M.K c.1 c.2 (M.atlas.chartImpl c hc)).1
  let D := Localization.AtPrime (isPrimeIffEval Γ hcVImpl)
  have : IsNoetherianRing D :=
    IsLocalization.isNoetherianRing (isPrimeIffEval Γ hcVImpl).primeCompl D hnoeth
  have hmax := maximalIdealEqIdeal_6 Γ hcVImpl hC hw het z hz ht hπ
  have ht0Impl : algebraMap c.1 D (algebraMap M.O c.1 π) ≠ 0 := by
    intro h
    have h' := IsLocalization.injective D (Ideal.primeCompl_le_nonZeroDivisors (isPrimeIffEval Γ hcVImpl))
      (h.trans (map_zero _).symm)
    exact algebraMapNeZero_29 hπ.ne_zero (congrArg Subtype.val h')
  have hnfImpl : ¬ IsField D := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hmax, Ideal.span_singleton_eq_bot]
    exact ht0Impl
  have : ValuationRing D := ((IsDiscreteValuationRing.TFAE D hnfImpl).out 5 2).1
    (⟨⟨_, hmax⟩⟩ : (maximalIdeal D).IsPrincipal)
  have hsurj := supIdentityEqF Γ hcVImpl (C := c.1)
  refine ⟨fun f hf => ?_, ?_, fun f hf hlt => ?_⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    obtain ⟨⟨c', s⟩, rfl⟩ := IsLocalization.mk'_surjective (isPrimeIffEval Γ hcVImpl).primeCompl x
    refine ⟨(s : c.1).1, (s : c.1).2, valuationEqOne_207 Γ hcVImpl s, ?_⟩
    dsimp only
    rw [mul_comm, supIdentityIdentity_36]
    exact c'.2
  · let ψ : D →+* Γ.V := (supIdentity Γ hcVImpl).codRestrict Γ.V
      fun x => (Γ.V.valuation_le_one_iff _).1 (valuationLeOne_66 Γ hcVImpl x)
    refine isNoetherianRing_of_surjective D Γ.V ψ fun f => ?_
    obtain ⟨x, hx⟩ := hsurj f.1 f.2
    exact ⟨x, Subtype.ext hx⟩
  · obtain ⟨x, rfl⟩ := hsurj f hf
    have hx : ¬ IsUnit x := by
      intro hu
      have h1 : supIdentity Γ hcVImpl x * supIdentity Γ hcVImpl ((hu.unit⁻¹ : Dˣ) : D) = 1 := by
        rw [← map_mul, IsUnit.mul_val_inv, map_one]
      have := congrArg Γ.V.valuation h1
      rw [map_mul, map_one] at this
      exact absurd this
        (ne_of_lt (lt_of_le_of_lt (mul_le_of_le_one_right' (valuationLeOne_66 Γ hcVImpl _)) hlt))
    have hxm : x ∈ maximalIdeal D := (IsLocalRing.mem_maximalIdeal x).2 hx
    rw [hmax, Ideal.mem_span_singleton'] at hxm
    obtain ⟨y, rfl⟩ := hxm
    refine ⟨supIdentity Γ hcVImpl y, (Γ.V.valuation_le_one_iff _).1 (valuationLeOne_66 Γ hcVImpl y), ?_⟩
    rw [map_mul, supIdentityEqAlgebraMap_2, mul_comm, ← IsScalarTower.algebraMap_apply]

theorem transcendentalField (z y : Γ.V) (ht : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ z))
    (h1 : FiniteDimensional M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ y⟯ Γ.L) : Transcendental M.AlgebraicClosureMvPolynomialCarrier (Γ.ρ y) := by
  intro halg
  have h2 : FiniteDimensional M.AlgebraicClosureMvPolynomialCarrier M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ y⟯ :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  have h3 : FiniteDimensional M.AlgebraicClosureMvPolynomialCarrier Γ.L := Module.Finite.trans M.AlgebraicClosureMvPolynomialCarrier⟮Γ.ρ y⟯ Γ.L
  exact ht (Algebra.IsAlgebraic.isAlgebraic (Γ.ρ z))

end specIdentityIsDiscreteValuation

theorem specIdentityIsDiscreteValuation : FilterConditionCondition_3 := by
  intro hCNImpl _ hC M Γ
  obtain ⟨c, hc, hcVImpl, z, hz, ht⟩ := Γ.specIdentity
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  obtain ⟨hloc, hnoeth, hmax⟩ := specIdentityIsDiscreteValuation.algebraMapMapRingHom Γ hC hCNImpl hc hcVImpl z hz ht hπ
  obtain ⟨-, hw, het⟩ := M.atlas.chartImpl c hc
  have hIsLocalRingIdentity_2 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
  have hϖ : Γ.V.valuation (algebraMap M.O M.K π) < 1 := (specIdentityIsDiscreteValuation.valuationIffMaximalIdeal_4 Γ hC π).2 hIsLocalRingIdentity_2
  let ϖ : Γ.V := ⟨_, Γ.base π⟩
  have hValueNeZero_16 : ϖ ≠ 0 := fun h => specIdentityIsDiscreteValuation.algebraMapNeZero_29 hπ.ne_zero (congrArg Subtype.val h)
  have hSupportSubsetV : IsLocalRing.maximalIdeal Γ.V = Ideal.span {ϖ} := by
    ext f
    rw [Ideal.mem_span_singleton', ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h
      obtain ⟨g, hg, he⟩ := hmax f.1 f.2 h
      exact ⟨⟨g, hg⟩, Subtype.ext (by rw [he, mul_comm]; rfl)⟩
    · rintro ⟨g, rfl⟩
      change Γ.V.valuation (g.1 * ϖ.1) < 1
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ((Γ.V.valuation_le_one_iff _).2 g.2)) hϖ
  have hIsFieldEqBy : ¬ IsField Γ.V := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hSupportSubsetV, Ideal.span_singleton_eq_bot]
    exact hValueNeZero_16
  have isDiscreteValuationRingComap_4 : IsDiscreteValuationRing Γ.V :=
    ((IsDiscreteValuationRing.TFAE Γ.V hIsFieldEqBy).out 2 1).1
      (inferInstance : ValuationRing Γ.V)
  have hirr : Irreducible ϖ := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).2 hSupportSubsetV
  have hpowImpl : ∀ y : Γ.V, y ≠ 0 →
      ∃ n : ℕ, Γ.V.valuation y.1 = Γ.V.valuation (algebraMap M.O M.K π) ^ n := by
    intro y hy
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hy hirr
    refine ⟨n, ?_⟩
    have hy' : y.1 = ((u : Γ.V) : M.K) * (algebraMap M.O M.K π) ^ n := by
      rw [hu]
      simp [ϖ]
    rw [hy', map_mul, map_pow, Γ.V.valuation_unit u, one_mul]
  refine ⟨isDiscreteValuationRingComap_4, ⟨Γ.ρ z, ht, specIdentityIsDiscreteValuation.adjoinIntegralClosure Γ hcVImpl hC hw het hloc z hz⟩, fun f => ?_,
    specIdentityIsDiscreteValuation.algebraMapIff_49 Γ hC, fun c' hc' hByIdentity_308 => ?_⟩
  · by_cases rEqZero : f = 0
    · exact ⟨0, by simp [rEqZero]⟩
    rcases Γ.V.mem_or_inv_mem f with h | h
    · obtain ⟨n, hn⟩ := hpowImpl ⟨f, h⟩ fun h0 => rEqZero (congrArg Subtype.val h0)
      refine ⟨algebraMap M.O M.F π ^ n, ?_⟩
      rw [map_pow, ← IsScalarTower.algebraMap_apply, map_pow]
      exact hn
    · obtain ⟨n, hn⟩ := hpowImpl ⟨f⁻¹, h⟩ fun h0 => rEqZero (inv_eq_zero.1 (congrArg Subtype.val h0))
      refine ⟨(algebraMap M.O M.F π ^ n)⁻¹, ?_⟩
      rw [map_inv₀, map_pow, ← IsScalarTower.algebraMap_apply, map_inv₀, map_pow, ← inv_inv f,
        map_inv₀ Γ.V.valuation f⁻¹]
      exact congrArg _ hn
  · obtain ⟨-, hw', hEmptyGtFinrank⟩ := M.atlas.chartImpl c' hc'
    have hsep := M.atlas.separated Γ.V c' hc' c hc hByIdentity_308 hcVImpl
    have hLogGt : ∀ f ∈ Γ.V, ∃ s ∈ c'.1, Γ.V.valuation s = 1 ∧ s * f ∈ c'.1 := by
      intro f hf
      obtain ⟨t, ht1Impl, hvt, htf⟩ := hloc f hf
      obtain ⟨s1, hs1, hv1, hAtPrime_5⟩ := hsep _ htf
      obtain ⟨s2, hs2Impl, hv2Impl, hAtPrime_2⟩ := hsep _ ht1Impl
      refine ⟨s1 * (s2 * t), c'.1.mul_mem hs1 hAtPrime_2, ?_, ?_⟩
      · rw [map_mul, map_mul, hv1, hv2Impl, hvt, one_mul, one_mul]
      · have e : s1 * (s2 * t) * f = s2 * (s1 * (t * f)) := by ring
        rw [e]
        exact c'.1.mul_mem hs2Impl hAtPrime_5
    refine ⟨hLogGt, fun y hy => ?_⟩
    exact specIdentityIsDiscreteValuation.transcendentalField Γ z y ht (specIdentityIsDiscreteValuation.adjoinIntegralClosure Γ hByIdentity_308 hC hw' hEmptyGtFinrank hLogGt y hy)

end Arithmetic.SmoothCurve
