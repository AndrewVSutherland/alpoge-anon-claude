import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace rootArithmetic_9

open Module IntermediateField NumberField Polynomial IsLocalRing
open Arithmetic.MilnorWood.Field (ValuationSubringAlgebraMapCondition PerfectFieldOrderCondition)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def SubgroupCondition (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem subgroupCondition_8 {p q : O[X]} (hp : SubgroupCondition O p) (hq : SubgroupCondition O q) : SubgroupCondition O (p * q) := by
  unfold SubgroupCondition at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem subgroupConditionMatrix_2 : SubgroupCondition O 1 := by unfold SubgroupCondition; simp

theorem qNeZero_4 {q : O[X]} (hq : SubgroupCondition O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem comapEqOne (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    SubgroupCondition O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section hftopInProof
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem polynomialIdentity_14 (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem mvPolynomialNeZero (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← polynomialIdentity_14]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def subgroupConditionAeval : Set K := {f | ∃ p q : O[X], SubgroupCondition O q ∧ aeval y q * f = aeval y p}

def subringInProof_385 : Subring K where
  carrier := subgroupConditionAeval O y
  zero_mem' := ⟨0, 1, subgroupConditionMatrix_2 O, by simp⟩
  one_mem' := ⟨1, 1, subgroupConditionMatrix_2 O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', subgroupCondition_8 O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', subgroupCondition_8 O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def algebraicIndependentIdentity (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := subringInProof_385 O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, subgroupConditionMatrix_2 O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, subgroupConditionMatrix_2 O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := comapEqOne O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := comapEqOne O s hs
    have hr0 : aeval y r' ≠ 0 := mvPolynomialNeZero O y hy (qNeZero_4 O hr')
    have hs0 : aeval y s' ≠ 0 := mvPolynomialNeZero O y hy (qNeZero_4 O hs')
    have hd0Impl : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, polynomialIdentity_14]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end hftopInProof

section hftopInProof_3
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem aevalMemAdjoin (p : O[X]) : aeval y p ∈ algebraicIndependentIdentity O hy htop := ⟨p, 1, subgroupConditionMatrix_2 O, by simp⟩

include hy htop in
theorem detDistinct {p : O[X]} (hp : SubgroupCondition O p) : (aeval y p)⁻¹ ∈ algebraicIndependentIdentity O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (mvPolynomialNeZero O y hy (qNeZero_4 O hp))]; simp⟩

theorem specMapIdentity_3 {q : O[X]} (hq : SubgroupCondition O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem pEqZero_13 {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem algebraMapMembership (a : F) : algebraMap F K a ∈ algebraicIndependentIdentity O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := specMapIdentity_3 hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply pEqZero_13 hy
      rw [map_mul, aeval_C, polynomialIdentity_14, polynomialIdentity_14, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have hvImpl : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [hvImpl, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, subgroupConditionMatrix_2 O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem rMemPolynomial {r : F[X]} (hr : aeval y r ∈ algebraicIndependentIdentity O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := comapEqOne O r h0
  have hc' : c ∈ O := by
    rw [← algebraMapMembership hy htop]
    have := (algebraicIndependentIdentity O hy htop).mul_mem _ _ hr (detDistinct hy htop hr')
    rwa [map_mul, aeval_C, polynomialIdentity_14, mul_assoc,
      mul_inv_cancel₀ (mvPolynomialNeZero O y hy (qNeZero_4 O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end hftopInProof_3

section hftopInProof_2
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def mvPolynomialIdentity_12 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isIntegralInProof_26 {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (mvPolynomialIdentity_12 h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem adjoinIdentity_10 (hclImpl : existsCharZeroIsAlgClosed_2 F y = Algebra.adjoin F {y}) :
    existsCharZeroIsAlgClosed_2 O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have hAdjoinEqBy_2 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← polynomialIdentity_14, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have valuationAlgebraMap_6 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (algebraicIndependentIdentity O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact aevalMemAdjoin hy htop q
    have hF : f ∈ existsCharZeroIsAlgClosed_2 F y := isIntegralInProof_26 hAdjoinEqBy_2 hi
    have hV : IsIntegral (algebraicIndependentIdentity O hy htop) f := isIntegralInProof_26 valuationAlgebraMap_6 hi
    obtain ⟨v, hvImpl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have hfVImpl : f ∈ algebraicIndependentIdentity O hy htop := by rw [← hvImpl]; exact v.2
    rw [hclImpl, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (rMemPolynomial hy htop hfVImpl)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [polynomialIdentity_14, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end hftopInProof_2

section DepSubalgebraEndDegreeDepData
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def withZeroMultiplicative : O →+* algebraicIndependentIdentity O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (algebraMapMembership hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem algebraMapIdentity_637 (a : O) : (withZeroMultiplicative O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem isLocalHomInProof_7 : IsLocalHom (withZeroMultiplicative O hy htop) := by
  constructor
  intro a ha
  have hNeInProof : (a : F) ≠ 0 := by
    intro h0
    have : withZeroMultiplicative O hy htop a = 0 := by
      ext; rw [algebraMapIdentity_637, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ algebraicIndependentIdentity O hy htop := by
    have h1 : ((u⁻¹ : (algebraicIndependentIdentity O hy htop)ˣ) : algebraicIndependentIdentity O hy htop).1 * (withZeroMultiplicative O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [algebraMapIdentity_637] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (algebraicIndependentIdentity O hy htop)ˣ) : algebraicIndependentIdentity O hy htop).2
  have ha' := (algebraMapMembership hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ hNeInProof))

def isLocalRingResidueField : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (algebraicIndependentIdentity O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (withZeroMultiplicative O hy htop) (isLocalHomInProof_7 O hy htop)

theorem isLocalRingIdentity_13 (a : O) : isLocalRingResidueField O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (withZeroMultiplicative O hy htop a) := by
  have := isLocalHomInProof_7 O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : algebraicIndependentIdentity O hy htop := ⟨y, by simpa using aevalMemAdjoin hy htop (Polynomial.X : O[X])⟩

def maxLeRange : O[X] →+* algebraicIndependentIdentity O hy htop := Polynomial.eval₂RingHom (withZeroMultiplicative O hy htop) (gen O hy htop)

theorem aevalIdentity_893 (p : O[X]) : (maxLeRange O hy htop p).1 = aeval y p := by
  have : (algebraicIndependentIdentity O hy htop).subtype.comp (maxLeRange O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, maxLeRange, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (withZeroMultiplicative O hy htop a).1 = _
      rw [algebraMapIdentity_637]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [maxLeRange, gen]
  exact congrArg (fun φ => φ p) this

theorem isLocalRingIdentity_7 (p : O[X]) : IsLocalRing.residue _ (maxLeRange O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (isLocalRingResidueField O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (isLocalRingResidueField O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (withZeroMultiplicative O hy htop) := RingHom.ext (isLocalRingIdentity_13 O hy htop)
  rw [Polynomial.eval₂_map, this, maxLeRange, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem isLocalRingNeZero {p : O[X]} (hp : SubgroupCondition O p) :
    IsLocalRing.residue _ (maxLeRange O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, detDistinct hy htop hp⟩ : algebraicIndependentIdentity O hy htop) (Subtype.ext ?_)
  change (maxLeRange O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [aevalIdentity_893]; exact mul_inv_cancel₀ (mvPolynomialNeZero O y hy (qNeZero_4 O hp))

end DepSubalgebraEndDegreeDepData

section PairingsCancelOnSteps
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem genInProof_6 (monicInProof_37 : PerfectFieldTranscendentalCondition) (perfectFieldIsLocalRing : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : EqvSetoidCondition 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (algebraicIndependentIdentity O hy htop)) :=
    (isLocalRingResidueField O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply isLocalRingNeZero O hy htop h0
    rw [isLocalRingIdentity_7]; rw [Polynomial.aeval_def] at hp; exact hp
  have htop' : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], SubgroupCondition O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : maxLeRange O hy htop q * f = maxLeRange O hy htop p := Subtype.ext (by
      change (maxLeRange O hy htop q).1 * f.1 = (maxLeRange O hy htop p).1
      rw [aevalIdentity_893, aevalIdentity_893, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have hNeInProof := isLocalRingNeZero O hy htop hq
    rw [map_mul, isLocalRingIdentity_7, isLocalRingIdentity_7] at h2
    rw [isLocalRingIdentity_7] at hNeInProof
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq hNeInProof (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (algebraicIndependentIdentity O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [algebraMapMembership hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have haO : a ∈ O := (algebraMapMembership hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, haO⟩, ?_⟩
      change isLocalRingResidueField O hy htop _ = _
      rw [isLocalRingIdentity_13]; congr 1; ext; rw [algebraMapIdentity_637]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨withZeroMultiplicative O hy htop a, ⟨a, (algebraMapIdentity_637 O hy htop a).symm⟩, ?_⟩
      change _ = isLocalRingResidueField O hy htop _; rw [isLocalRingIdentity_13]
  · have := perfectFieldIsLocalRing
    exact ((monicInProof_37 _ _).1 _ hx htop').1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr htop',
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end PairingsCancelOnSteps

section FiniteDimensionalSubalgebraCondition
variable {F : Type} [Field F]

theorem coeffNeZero_6 {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem algebraMapEqHahnSeries_2 (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem hahnSeriesNonneg (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact coeffNeZero_6 hz (h _ hlt)

theorem mvPowerSeriesIdentity_20 (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [algebraMapEqHahnSeries_2, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem orderIdentity_22 {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : GenusImpl.CoeffCondition_4 μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have hHahnSeriesIdentity_6 : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact hHahnSeriesIdentity_6 (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (coeffNeZero_6 hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := coeffNeZero_6 hHahnSeriesIdentity_6
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end FiniteDimensionalSubalgebraCondition

section Generate
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem intermediateFieldEqTop_4 (hPL : Field.NumberFieldPlaceCondition) (hPl : primeAlgebraicNumbers) {j : K →ₐ[F] F⸨X⸩} (hg : AlgebraMapRangeCondition F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (onePosFinrank : ValuationSubringAlgebraMapCondition j u) (hjuImpl : (j u).order = -1)
    (algebraMapAdjoinRoot : ValuationSubringAlgebraMapCondition j f) (castGt_2 : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have hHahnSeriesDistinct_2 : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at castGt_2; norm_num at castGt_2
  have hZeroMulDistinct_2 : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at hjuImpl; norm_num at hjuImpl
  have cf : (j f).coeff (-1) ≠ 0 := castGt_2 ▸ coeffNeZero_6 hHahnSeriesDistinct_2
  have isUnitComap : (j u).coeff (-1) ≠ 0 := hjuImpl ▸ coeffNeZero_6 hZeroMulDistinct_2
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf isUnitComap
  set g := f - algebraMap F K a * u with hgdef
  have hOrderEqBy : 0 ≤ (j g).order := by
    apply hahnSeriesNonneg
    intro m hm
    rw [hgdef, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, mvPowerSeriesIdentity_20]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (castGt_2 ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (hjuImpl ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have hallImpl : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (algebraMapAdjoinRoot W hW hp) (mul_mem (hW a) (onePosFinrank W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g hOrderEqBy
  have valuationAlgebraMap_6 : TranscendentalFiniteDimensional F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have hIsAlgebraicEqMemAlgebraicClosure : IsAlgebraic F g := ((hPl F K valuationAlgebraMap_6).2.1 g).mp hallImpl
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 hIsAlgebraicEqMemAlgebraicClosure
  have maxInProof_112 : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, hgdef]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, maxInProof_112]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end Generate

section Main
open NumberField

theorem yNotMemAlgebraMap {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, algebraMapEqHahnSeries_2, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem rangeEqIdeal : GeneratorsConditionArithmetic := by
  intro b monicInProof_37 hA hSubMemIdeal F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have hDV := (b.dimensionInProof_15 F K w O ∅ 0 hO).1
  have perfectFieldIsLocalRing : PerfectField (IsLocalRing.ResidueField O) := by
    have := hDV.2; exact PerfectField.ofFinite
  have subringLeCard : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ OrderCondition 0 w.1 j φ ∧ existsCharZeroIsAlgClosed_2 O y = Algebra.adjoin O {y} := by
    intro y htop hordImpl
    have hy : Transcendental F y := (hg.2 y (yNotMemAlgebraMap j hordImpl)).1
    have hclImpl := ((monicInProof_37 F K).1 y hy htop).2
    have hoff := (((monicInProof_37 F K).2 j hg ht).2 y htop hordImpl).1
    exact ⟨algebraicIndependentIdentity O hy htop, gen O hy htop, rfl,
      ⟨genInProof_6 O hy htop monicInProof_37 perfectFieldIsLocalRing w.1 hO, hoff, hordImpl⟩, adjoinIdentity_10 hy htop hclImpl⟩
  refine ⟨subringLeCard, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, hHsize_2, -, hFMemIntermediateField⟩ := hex 1 (by norm_num)
  have hFMemIntermediateField := hFMemIntermediateField one_pos
  have castGt_2 : (j f.1).order = -1 := orderIdentity_22 hΦ (by rw [hHsize_2]; rfl)
  obtain ⟨u, hu, hjuImpl⟩ := ((monicInProof_37 F K).2 j hg ht).1
  obtain ⟨onePosFinrank, stdAddCharInProof_14⟩ := ((monicInProof_37 F K).2 j hg ht).2 u hu hjuImpl
  have hftop : F⟮f.1⟯ = ⊤ := intermediateFieldEqTop_4 b.haveIPrime b.dimensionInProof_8 hg ht hu onePosFinrank stdAddCharInProof_14 hfo castGt_2
  have hOrderEqCastGt : (j f.1).order < 0 := by rw [castGt_2]; norm_num
  obtain ⟨-, -, -, -, hclImpl⟩ := subringLeCard f.1 hftop hOrderEqCastGt
  refine ⟨f.1, hftop, hOrderEqCastGt, ?_⟩
  have e1 := (hSubMemIdeal F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (hSubMemIdeal F K 0 w O j hO hg ht V f hFMemIntermediateField).1
  have : existsCharZeroIsAlgClosed_2 O φ.1 = existsCharZeroIsAlgClosed_2 O f.1 := by
    ext x; rw [e1, e2]
  rw [this, hclImpl]

end Main

end rootArithmetic_9

theorem rootArithmetic_9 : GeneratorsConditionArithmetic := by
  exact _root_.Arithmetic.SmoothCurve.rootArithmetic_9.rangeEqIdeal

end Arithmetic.SmoothCurve
