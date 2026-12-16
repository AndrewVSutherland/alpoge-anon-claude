import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.SystemValuation

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace algebraMapInProof_50

theorem comapIffValuation_17 {K L : Type} [Field K] [Field L] (φ : K →+* L) (O : ValuationSubring L)
    (x y : K) : (O.comap φ).valuation x ≤ (O.comap φ).valuation y ↔
      O.valuation (φ x) ≤ O.valuation (φ y) := by
  rw [ValuationSubring.valuation_le_iff, ValuationSubring.valuation_le_iff]
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨⟨φ a, ValuationSubring.mem_comap.1 a.2⟩, by simp [← ha]⟩
  · rintro ⟨b, hb⟩
    by_cases hy : y = 0
    · subst hy
      have h0 : φ x = 0 := by rw [← hb]; simp
      have hx : x = 0 := (map_eq_zero φ).1 h0
      exact ⟨0, by simp [hx]⟩
    · have hContDiffAtIdentity_3 : φ y ≠ 0 := (map_ne_zero φ).2 hy
      have hxy : φ (x / y) = b := by rw [map_div₀, ← hb, mul_div_cancel_right₀ _ hContDiffAtIdentity_3]
      refine ⟨⟨x / y, ValuationSubring.mem_comap.2 (hxy ▸ b.2)⟩, ?_⟩
      exact div_mul_cancel₀ x hy

theorem valuationEqOne {K : Type} [Field K] (O : ValuationSubring K) {x : K} (h1 : x ∈ O)
    (h2 : x⁻¹ ∈ O) (hx : x ≠ 0) : O.valuation x = 1 := by
  have hu : IsUnit (⟨x, h1⟩ : O) :=
    IsUnit.of_mul_eq_one (⟨x⁻¹, h2⟩ : O) (Subtype.ext (by simp [hx]))
  simpa using (ValuationSubring.valuation_eq_one_iff O ⟨x, h1⟩).1 hu

theorem aevalIdentity_27 {L L' : Type} [CommRing L] [CommRing L'] (φ : L →+* L') {N : ℕ}
    (y : Fin N → L) (p : MvPolynomial (Fin N) ℤ) : aeval (φ ∘ y) p = φ (aeval y p) := by
  have h := MvPolynomial.comp_aeval_apply y φ.toIntAlgHom p
  simpa [Function.comp_def] using h.symm

theorem aevalMemAdjoin {K : Type} [Field K] (O : ValuationSubring K) {N : ℕ}
    (p : MvPolynomial (Fin N) ℤ) {y : Fin N → K} (hy : ∀ i, y i ∈ O) : aeval y p ∈ O := by
  have h := aevalIdentity_27 O.toSubring.subtype (fun i => (⟨y i, hy i⟩ : O.toSubring)) p
  have h2 : (O.toSubring.subtype ∘ fun i => (⟨y i, hy i⟩ : O.toSubring)) = y := rfl
  rw [h2] at h
  rw [h]
  exact (aeval (fun i => (⟨y i, hy i⟩ : O.toSubring)) p).2

theorem evalIffIdentity (Q : System) {L : Type} [Field L] (μ ν : L) (y : Fin Q.N → L) :
    Q.evalIff μ (Q.evalIff ν y) = Q.evalIff (μ * ν) y := by
  funext p
  simp only [System.evalIff, mul_zpow]
  ring

theorem evalIffIdentity_16 (Q : System) {K L : Type} [Field K] [Field L] (φ : K →+* L) (μ : K)
    (y : Fin Q.N → K) : φ ∘ Q.evalIff μ y = Q.evalIff (φ μ) (φ ∘ y) := by
  funext p
  simp [System.evalIff, map_zpow₀]

theorem evalIffEqX (Q : System) {L : Type} [Field L] (y : Fin Q.N → L) :
    Q.evalIff (1 : L) y = y := by
  funext p
  simp [System.evalIff]

theorem valuationConditionCone (rpowNonneg_2 : ScaleAlgebraMapCondition) {Q : System} (logHeightInProof_12 : Q.ModelCondition) {n : ℕ} {X : submoduleInProof_4 n}
    (R : SubmoduleMatrixCondition_3 X) {x : Fin Q.N → X.K} (hptImpl : Q.IsPointInProof x) (splitsMinpoly : Q.LowOrbitRangeActionData x)
    (O : ValuationSubring R.Ω) (hQ : ∀ q : ℚ, (q : R.Ω) ∈ O) {a : X.K} (ha : a ≠ 0)
    (hw : O.valuation (R.u * algebraMap X.K R.Ω a) = 1) {z : Fin Q.r × (Fin Q.N → X.K)}
    (hz : z ∈ Q.formsImpl x) (hint : ∀ p, algebraMap X.K R.Ω (Q.evalIff a⁻¹ z.2 p) ∈ O) {l : Fin Q.q}
    (hδ : O.valuation (algebraMap X.K R.Ω (aeval (Q.evalIff a⁻¹ z.2) (Q.δ z.1 l))) = 1) :
    Q.ValuationCondition (Q.coneImpl R x) O := by
  set ρ := algebraMap X.K R.Ω with hρ
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  have hμ : ρ a⁻¹ ≠ 0 := by simp [ha]
  obtain ⟨hWiIdentity, -, h3⟩ := rpowNonneg_2 Q X.K R.Ω ρ x (ρ a⁻¹) logHeightInProof_12 hptImpl hμ
  obtain ⟨-, hSystem_18, -⟩ := h3 splitsMinpoly
  have heq1 : Q.evalIff (ρ a⁻¹) (ρ ∘ z.2) = ρ ∘ Q.evalIff a⁻¹ z.2 := (evalIffIdentity_16 Q ρ a⁻¹ z.2).symm
  have hz1Impl : (z.1, ρ ∘ Q.evalIff a⁻¹ z.2) ∈ Q.formsImpl (Q.evalIff (ρ a⁻¹) (ρ ∘ x)) := by
    rw [hSystem_18, ← heq1]
    exact ⟨z, hz, rfl⟩
  have hW1Impl : O.valuation (Q.W : R.Ω) = 1 := by
    have hPolynomialGtAlgebraMap : (Q.W : R.Ω) ≠ 0 := by exact_mod_cast logHeightInProof_12.weights.1.ne'
    apply valuationEqOne O _ _ hPolynomialGtAlgebraMap
    · exact_mod_cast hQ (Q.W : ℚ)
    · simpa using hQ ((Q.W : ℚ)⁻¹)
  obtain ⟨-, hunit⟩ := logHeightInProof_12.unit R.Ω _ O hWiIdentity hW1Impl _ hz1Impl (fun p => hint p)
    ⟨l, by simpa [aevalIdentity_27] using hδ⟩
  obtain ⟨l', hl'⟩ := hunit _ hw
  obtain ⟨-, -, h3Impl⟩ := rpowNonneg_2 Q X.K R.Ω ρ x R.u logHeightInProof_12 hptImpl hu0
  obtain ⟨-, hH3_2, -⟩ := h3Impl splitsMinpoly
  have hscImpl : Q.evalIff (R.u * ρ a) (ρ ∘ Q.evalIff a⁻¹ z.2) = Q.evalIff R.u (ρ ∘ z.2) := by
    rw [← heq1, evalIffIdentity, mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, mul_one]
  refine ⟨(z.1, Q.evalIff R.u (ρ ∘ z.2)), ?_, ?_, l', ?_⟩
  · show _ ∈ Q.formsImpl (Q.evalIff R.u (ρ ∘ x))
    rw [hH3_2]
    exact ⟨z, hz, rfl⟩
  · intro p
    show Q.evalIff R.u (ρ ∘ z.2) p ∈ O
    rw [← hscImpl, ← ValuationSubring.valuation_le_one_iff]
    simp only [System.evalIff]
    rw [map_mul, map_zpow₀, hw, one_zpow, one_mul, ValuationSubring.valuation_le_one_iff]
    exact hint p
  · show O.valuation (aeval (Q.evalIff R.u (ρ ∘ z.2)) (Q.δ z.1 l')) = 1
    rw [← hscImpl]
    exact hl'

theorem yMemSubfield {Q : System} {n : ℕ} {X : submoduleInProof_4 n} (R : SubmoduleMatrixCondition_3 X) (x : Fin Q.N → X.K) {a : X.K}
    (ha : a ≠ 0) (S : Set X.K) (hS : ∀ p, Q.evalIff a⁻¹ x p ∈ S) : ∀ y ∈ gen (Q.coneImpl R x),
      y ∈ Subfield.closure (insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S)) := by
  intro y hy
  rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hy
  refine (Subfield.closure_le.2 ?_) hy
  have ha' : algebraMap X.K R.Ω a ≠ 0 := by simpa using ha
  rintro _ (⟨q, rfl⟩ | ⟨p, rfl⟩)
  · rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem _ q
  · set T := insert (R.u * algebraMap X.K R.Ω a) (algebraMap X.K R.Ω '' S) with hT
    have hmem := Subfield.mul_mem (Subfield.closure T)
      (Subfield.zpow_mem (Subfield.closure T)
        (Subfield.subset_closure (Set.mem_insert _ _)) (Q.wt p))
      (Subfield.subset_closure (Set.mem_insert_of_mem _ (Set.mem_image_of_mem _ (hS p))))
    rw [SetLike.mem_coe]
    convert hmem using 1
    simp only [System.coneImpl, System.evalIff, Function.comp_apply, map_mul, map_zpow₀, map_inv₀,
      mul_zpow, inv_zpow]
    field_simp

end algebraMapInProof_50

theorem algebraMapInProof_50 : SubmoduleConditionConeCondition_5 := by
  intro hzInProof_2 hbaseInProof_4 kInProof_3 hClosedBallCons hFieldIdentity systemInProof_12 rpowNonneg_2 hclosedInProof_3 Q n c j X x logHeightInProof_12 hRootInProof_4 coeIInf
  obtain ⟨R⟩ := hbaseInProof_4 n X
  have toBlocksInProof_2 := coeIInf
  obtain ⟨hptImpl, splitsMinpoly, -, ⟨p₀, hSystem_9, hAlgebraMapNeMapNeZero_7⟩, -⟩ := toBlocksInProof_2
  set ρ := algebraMap X.K R.Ω with hρ
  set J := j * Q.existsLogCard c with hJImpl
  set M := j * Q.existsLogCard c + (n + 5) * Q.E + 1 with hM
  have hu0 : R.u ≠ 0 := R.free.ne_zero
  obtain ⟨hPolynomialGtAlgebraMap, hNatAbsEqBy_3, hdisc⟩ := logHeightInProof_12.weights
  obtain ⟨f, hFamElim, rEqZero, hFMemO⟩ := hclosedInProof_3 Q n c j (n + 5) X R x logHeightInProof_12 hRootInProof_4 coeIInf
  obtain ⟨hSystem_15, hPowEqPowLePowRight_14, lamInProof_81⟩ := rpowNonneg_2 Q X.K R.Ω ρ x R.u logHeightInProof_12 hptImpl hu0
  obtain ⟨-, -, hSystem_19⟩ := lamInProof_81 splitsMinpoly
  have hcone : Q.coneImpl R x = Q.evalIff R.u (ρ ∘ x) := rfl
  have hSystemIdentity : Q.pow x p₀ = 1 := by simp [System.pow, hSystem_9, hAlgebraMapNeMapNeZero_7]
  set g := R.u ^ (J + (n + 5) * Q.W) * f with hg
  have lamInProof_78 : ∀ O : ValuationSubring R.Ω, (∀ a, ρ a ∈ O) →
      (R.u ∈ O → g ∈ O) ∧ (R.u ∉ O → g / R.u ^ ((n + 3) * Q.W) ∈ O) := by
    intro O hO
    have hQ : ∀ q : ℚ, (q : R.Ω) ∈ O := fun q => by simpa using hO q
    obtain ⟨ξ, -, inrInProof_41, hξ⟩ := hFMemO O hQ
    obtain ⟨l, hl⟩ := hptImpl.2
    have hbase := (logHeightInProof_12.point X.K x hptImpl).1
    have hδ1 : O.valuation (ρ (aeval x (Q.δ Q.base l))) = 1 :=
      algebraMapInProof_50.valuationEqOne O (hO _) (by rw [← map_inv₀]; exact hO _) ((map_ne_zero ρ).2 hl)
    have hBoundaryEqCanonicalHeights : eNNReal_2 R.D ξ ∈ O := by
      refine hFieldIdentity n X R O ξ hO (fun hu1 => inrInProof_41 ?_)
      refine algebraMapInProof_50.valuationConditionCone rpowNonneg_2 logHeightInProof_12 R hptImpl splitsMinpoly O hQ one_ne_zero (by simp [hu1]) hbase
        (fun p => hO _) (l := l) ?_
      rw [inv_one, algebraMapInProof_50.evalIffEqX]
      exact hδ1
    have hordle : Q.BelowInProof x (O.comap ρ) 1 := by
      refine logHeightInProof_12.below X.K x _ hptImpl (fun q => ValuationSubring.mem_comap.2 (hO _))
        ⟨(Q.base, x), hbase, fun p => ValuationSubring.mem_comap.2 (hO _), l, ?_⟩
      exact algebraMapInProof_50.valuationEqOne _ (ValuationSubring.mem_comap.2 (hO _))
        (ValuationSubring.mem_comap.2 (hO _)) hl
    have hBuImpl : Q.BelowInProof (Q.coneImpl R x) O R.u := by
      have h := hSystem_19 O 1 hordle
      rw [map_one, mul_one] at h
      exact h
    have hΛ : O.valuation (eNNReal_2 R.D ξ) ≤ 1 := (O.valuation_le_one_iff _).2 hBoundaryEqCanonicalHeights
    have hpc : ∀ q, O.valuation (Q.pow (Q.coneImpl R x) q) ≤ O.valuation R.u ^ Q.W := by
      intro q
      rw [hcone, hPowEqPowLePowRight_14, map_mul, map_pow]
      exact mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (hO _))
    have hg1 : ∀ B, 1 ≤ B → (∀ q, O.valuation (Q.pow (Q.coneImpl R x) q) ≤ B) →
        O.valuation g ≤ B ^ (n + 3) := by
      intro B hB1 padicNormInProof
      have h := hξ R.u hBuImpl B hB1 padicNormInProof p₀
      have hidImpl : R.u ^ J * (Q.pow (Q.coneImpl R x) p₀ ^ (n + 5) * f) = g := by
        rw [hcone, hPowEqPowLePowRight_14, hSystemIdentity, map_one, mul_one, hg]
        ring
      rw [hidImpl] at h
      exact le_trans h (mul_le_of_le_one_right' (pow_le_one' hΛ _))
    constructor
    · intro hu
      have hu1 : O.valuation R.u ≤ 1 := (O.valuation_le_one_iff _).2 hu
      have h := hg1 1 le_rfl (fun q => le_trans (hpc q) (pow_le_one' hu1 _))
      rw [one_pow] at h
      exact (O.valuation_le_one_iff _).1 h
    · intro hu
      have hu1 : 1 ≤ O.valuation R.u :=
        le_of_lt (lt_of_not_ge (fun h => hu ((O.valuation_le_one_iff _).1 h)))
      have h := hg1 (O.valuation R.u ^ Q.W) (one_le_pow_of_one_le' hu1 _) hpc
      rw [← pow_mul, ← map_pow, mul_comm Q.W (n + 3)] at h
      obtain ⟨t, ht⟩ := (ValuationSubring.valuation_le_iff O _ _).1 h
      rw [← ht, mul_div_cancel_right₀ _ (pow_ne_zero _ hu0)]
      exact t.2
  obtain ⟨P, hPdeg, boundedDegree_141⟩ := (systemInProof_12 X.K R.Ω R.u R.free).2 R.top g ((n + 3) * Q.W) lamInProof_78
  have hg0 : g ≠ 0 := mul_ne_zero (pow_ne_zero _ hu0) rEqZero
  have hP0 : P ≠ 0 := by
    rintro rfl
    simp at boundedDegree_141
    exact hg0 boundedDegree_141.symm
  set i' := P.natDegree with hi'
  set cc := P.leadingCoeff with hcc
  have hcc0 : cc ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hP0
  have hAddEqHPdeg : i' ≤ (n + 3) * Q.W := hPdeg
  set i := (n + 3) * Q.W - i' with hi
  have hii : i + i' = (n + 3) * Q.W := Nat.sub_add_cancel hAddEqHPdeg
  have htrImpl : ∀ a : X.K, a ≠ 0 → Transcendental X.K (R.u * ρ a) := by
    intro a ha
    have h := R.free.aeval (Polynomial.C a * Polynomial.X)
      (by rw [Polynomial.natDegree_C_mul_X a ha]; norm_num)
      (by rw [Polynomial.leadingCoeff_C_mul_X]; exact mem_nonZeroDivisors_of_ne_zero ha)
    have he : Polynomial.aeval R.u (Polynomial.C a * Polynomial.X) = R.u * ρ a := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_comm]
    rwa [he] at h
  have hres : ∀ a : X.K, a ≠ 0 →
      Polynomial.aeval (R.u * ρ a) (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) = g := by
    intro a ha
    have ha' : ρ a ≠ 0 := (map_ne_zero ρ).2 ha
    rw [Polynomial.aeval_comp]
    have h : Polynomial.aeval (R.u * ρ a) (Polynomial.C a⁻¹ * Polynomial.X) = R.u := by
      rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      show ρ a⁻¹ * (R.u * ρ a) = R.u
      rw [map_inv₀]
      field_simp
    rw [h, boundedDegree_141]
  have core : ∀ (a : X.K) (O' : ValuationSubring R.Ω), a ≠ 0 → (∀ q : ℚ, (q : R.Ω) ∈ O') →
      ContinuousOnPtsCondition X.K O' (R.u * ρ a) → Q.BelowInProof (Q.coneImpl R x) O' (R.u * ρ a) → ∀ p p',
      ∃ ξ : Fin (n + 1) → R.Ω, (∀ i, ξ i ∈ gen (Q.coneImpl R x)) ∧
        (Q.ValuationCondition (Q.coneImpl R x) O' → ∀ i, O'.valuation (ξ i) = 1) ∧
        O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
          O'.valuation (eNNReal_2 R.D ξ) ^ (M * Q.W) := by
    intro a O' ha hQ' hG hB p p'
    obtain ⟨ξ, hTailEqBy, inrInProof_41, hξ⟩ := hFMemO O' hQ'
    refine ⟨ξ, hTailEqBy, inrInProof_41, ?_⟩
    have : Nonempty (Fin Q.N) := ⟨p₀⟩
    obtain ⟨psImpl, hps⟩ := Finite.exists_max (fun p => O'.valuation (ρ (Q.pow x p)))
    set Y := O'.valuation (ρ (Q.pow x psImpl)) with hY
    have hHahnSeriesIdentity : 1 ≤ Y := by
      have h := hps p₀
      rw [hSystemIdentity, map_one, map_one] at h
      exact h
    have hw1 : O'.valuation (R.u * ρ a) = 1 := hG.1
    set B := O'.valuation (Q.pow (Q.coneImpl R x) psImpl) with hBd
    have hBeq : O'.valuation (ρ (a ^ Q.W)) * B = Y := by
      rw [hBd, hcone, hPowEqPowLePowRight_14, ← map_mul]
      have he : ρ (a ^ Q.W) * (R.u ^ Q.W * ρ (Q.pow x psImpl)) =
          (R.u * ρ a) ^ Q.W * ρ (Q.pow x psImpl) := by
        rw [map_pow]
        ring
      rw [he, map_mul, map_pow, hw1, one_pow, one_mul]
    have padicNormInProof : ∀ q, O'.valuation (Q.pow (Q.coneImpl R x) q) ≤ B := by
      intro q
      rw [hBd, hcone, hPowEqPowLePowRight_14, hPowEqPowLePowRight_14, map_mul, map_mul]
      exact mul_le_mul_right (hps q) _
    have hB1 : 1 ≤ B := by
      obtain ⟨q, hNatDegreeStrictBound, hq⟩ := hB _ (logHeightInProof_12.point R.Ω _ hSystem_15).1
      rw [map_zpow₀, hw1, one_zpow] at hq
      refine le_trans ?_ (padicNormInProof q)
      have hq0Impl := hdisc q hNatDegreeStrictBound
      simp only [System.pow, hq0Impl, ↓reduceIte, map_pow]
      exact one_le_pow_of_one_le' hq _
    have h1 := hξ _ hB B hB1 padicNormInProof psImpl
    set Λ := O'.valuation (eNNReal_2 R.D ξ) with hΛ
    have hPolynomialEqZero_2 := hG.2 (P.comp (Polynomial.C a⁻¹ * Polynomial.X)) i'
    rw [hres a ha, Polynomial.comp_C_mul_X_coeff] at hPolynomialEqZero_2
    have hid1 : (R.u * ρ a) ^ J * (Q.pow (Q.coneImpl R x) psImpl ^ (n + 5) * f) =
        ρ (a ^ J * Q.pow x psImpl ^ (n + 5)) * g := by
      rw [hcone, hPowEqPowLePowRight_14, hg, map_mul, map_pow, map_pow]
      ring
    rw [hid1, map_mul] at h1
    have h2 : O'.valuation (ρ (a ^ J * Q.pow x psImpl ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i')) ≤ B ^ (n + 3) * Λ ^ M :=
      le_trans (mul_le_mul_right hPolynomialEqZero_2 _) h1
    have h3 := mul_le_mul_right h2 (O'.valuation (ρ (a ^ Q.W)) ^ (n + 3))
    set T := O'.valuation (ρ (a ^ (J + i) * cc)) with hT
    have hkeyImpl : (a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i' = a ^ i := by
      rw [← pow_mul, show Q.W * (n + 3) = i + i' by rw [hii]; ring, pow_add, mul_assoc, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero _ ha), mul_one]
    have hOneIdentity_13 : (a ^ Q.W) ^ (n + 3) * ((a ^ J * Q.pow x psImpl ^ (n + 5)) * (P.coeff i' * a⁻¹ ^ i')) =
        Q.pow x psImpl ^ (n + 3) * (Q.pow x psImpl ^ 2 * (a ^ (J + i) * cc)) := by
      calc _ = Q.pow x psImpl ^ (n + 5) * a ^ J * P.coeff i' * ((a ^ Q.W) ^ (n + 3) * a⁻¹ ^ i') := by
            ring
        _ = _ := by
            rw [hkeyImpl, hcc, Polynomial.leadingCoeff]
            ring
    have hL : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) *
        (O'.valuation (ρ (a ^ J * Q.pow x psImpl ^ (n + 5))) *
        O'.valuation (ρ (P.coeff i' * a⁻¹ ^ i'))) = Y ^ (n + 3) * (Y ^ 2 * T) := by
      have h := congrArg (fun t => O'.valuation (ρ t)) hOneIdentity_13
      simp only [map_mul, map_pow] at h
      simp only [hY, hT, map_mul, map_pow]
      exact h
    have hR : O'.valuation (ρ (a ^ Q.W)) ^ (n + 3) * (B ^ (n + 3) * Λ ^ M) =
        Y ^ (n + 3) * Λ ^ M := by
      rw [← mul_assoc, ← mul_pow, hBeq]
    rw [hL, hR] at h3
    have hPowEqPowPos : 0 < Y ^ (n + 3) := pow_pos (lt_of_lt_of_le zero_lt_one hHahnSeriesIdentity) _
    have h4 : Y ^ 2 * T ≤ Λ ^ M := (mul_le_mul_iff_of_pos_left hPowEqPowPos).1 h3
    have hcoordEach_2 : T ≤ Λ ^ M := le_trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' hHahnSeriesIdentity 2)) h4
    have hPowIdentity_787 : Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W =
        Q.pow x p * Q.pow x p' * (a ^ (J + i) * cc) * (a ^ (J + i) * cc) ^ (Q.W - 1) := by
      rw [mul_assoc _ (a ^ (J + i) * cc), mul_pow_sub_one hPolynomialGtAlgebraMap.ne', mul_pow, ← pow_mul, mul_assoc]
    rw [hPowIdentity_787, map_mul, map_mul, map_mul, map_pow, map_mul, map_mul, map_mul, map_pow, ← hT]
    calc _ ≤ (Y * Y * T) * (Λ ^ M) ^ (Q.W - 1) :=
          mul_le_mul' (mul_le_mul_left (mul_le_mul' (hps p) (hps p')) _) (pow_le_pow_left' hcoordEach_2 _)
      _ ≤ Λ ^ M * (Λ ^ M) ^ (Q.W - 1) := by
          refine mul_le_mul_left ?_ _
          exact (by rw [sq] : Y * Y * T = Y ^ 2 * T).trans_le h4
      _ = Λ ^ (M * Q.W) := by rw [mul_pow_sub_one hPolynomialGtAlgebraMap.ne', ← pow_mul]
  refine ⟨i, cc ^ Q.W, Nat.sub_le _ _, pow_ne_zero _ hcc0, ?_, ?_⟩
  · intro a ha
    set K0 := gen (Q.evalIff a⁻¹ x) with hK0
    have hmem : ∀ p, Q.evalIff a⁻¹ x p ∈ (K0.toSubfield : Set X.K) :=
      fun p => IntermediateField.subset_adjoin _ _ ⟨p, rfl⟩
    have hd : ((Q.wt p₀).toNat : ℤ) = Q.wt p₀ := Int.toNat_of_nonneg hSystem_9.le
    set d := (Q.wt p₀).toNat with hdd
    have distInProof_16 : d ∣ Q.W := by
      have h := hNatAbsEqBy_3 p₀ hSystem_9.ne'
      rw [← hd] at h
      exact Int.natCast_dvd_natCast.1 h
    have realInProof_94 : Q.W ∣ J := dvd_mul_of_dvd_right (by unfold System.existsLogCard; exact dvd_mul_right _ _) j
    have hclImpl := algebraMapInProof_50.yMemSubfield R x ha _ hmem
    have hud : R.u ^ d ∈ gen (Q.coneImpl R x) := by
      have h : Q.coneImpl R x p₀ = R.u ^ d := by
        rw [hcone]
        simp only [System.evalIff, Function.comp_apply, hAlgebraMapNeMapNeZero_7, map_one, mul_one]
        rw [← hd, zpow_natCast]
      rw [← h]
      exact IntermediateField.subset_adjoin _ _ ⟨p₀, rfl⟩
    have hGenEqBy : R.u ^ (J + (n + 5) * Q.W) ∈ gen (Q.coneImpl R x) := by
      obtain ⟨m, hm⟩ : d ∣ J + (n + 5) * Q.W :=
        dvd_add (distInProof_16.trans realInProof_94) (dvd_mul_of_dvd_right distInProof_16 _)
      rw [hm, pow_mul]
      exact pow_mem hud _
    have hg' : g ∈ Subfield.closure (insert (R.u * ρ a) (ρ '' (K0.toSubfield : Set X.K))) :=
      Subfield.mul_mem _ (hclImpl _ hGenEqBy) (hclImpl _ hFamElim)
    have hcoImpl := (systemInProof_12 X.K R.Ω _ (htrImpl a ha)).1 K0.toSubfield _
      (by rw [hres a ha]; exact hg') i'
    rw [Polynomial.comp_C_mul_X_coeff, IntermediateField.mem_toSubfield] at hcoImpl
    have sumBound : a ^ d ∈ K0 := by
      have h : (a ^ d)⁻¹ ∈ K0 := by
        have h := hmem p₀
        simp only [System.evalIff, hAlgebraMapNeMapNeZero_7, mul_one, ← hd, zpow_natCast, inv_pow] at h
        exact h
      have h2 := K0.inv_mem h
      rwa [inv_inv] at h2
    have haW : a ^ Q.W ∈ K0 := by
      obtain ⟨m, hm⟩ := distInProof_16
      rw [hm, pow_mul]
      exact pow_mem sumBound _
    have he : cc ^ Q.W = (P.coeff i' * a⁻¹ ^ i') ^ Q.W * (a ^ Q.W) ^ i' := by
      rw [hcc, Polynomial.leadingCoeff, mul_pow, mul_assoc, ← pow_mul, ← pow_mul, inv_pow,
        mul_comm i' Q.W, inv_mul_cancel₀ (pow_ne_zero _ ha), mul_one]
    rw [he]
    exact mul_mem (pow_mem hcoImpl _) (pow_mem haW _)
  intro p p'
  refine ⟨?_, ?_⟩
  · intro O a ha hHz hHTy
    obtain ⟨O', hc, hG⟩ := kInProof_3 X.K R.Ω (R.u * ρ a) O (htrImpl a ha)
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := by
      intro q
      have h : (q : X.K) ∈ O'.comap ρ := by
        rw [hc]
        simpa using hHz.1 q
      simpa using ValuationSubring.mem_comap.1 h
    have hB : Q.BelowInProof (Q.coneImpl R x) O' (R.u * ρ a) := hSystem_19 O' a (by rw [hc]; exact hHTy)
    obtain ⟨ξ, hTailEqBy, -, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u'', -, hF⟩ := hClosedBallCons n X X (RingHom.id _) R a O' (by simp) ha hG
      (by rw [RingHom.comp_id, hc]; exact hHz)
    have hBoundaryEqCanonicalHeights := (hF ξ (fun k => by
      have h := algebraMapInProof_50.yMemSubfield R x ha Set.univ (fun _ => trivial) _ (hTailEqBy k)
      simpa [Set.image_univ] using h)).1
    refine ⟨u, ?_⟩
    have h : O'.valuation (ρ (Q.pow x p * Q.pow x p' * a ^ ((J + i) * Q.W) * cc ^ Q.W)) ≤
        O'.valuation (ρ (eNNReal_2 X.D u)) ^ (M * Q.W) :=
      le_trans hξ (pow_le_pow_left' (by simpa using hBoundaryEqCanonicalHeights) _)
    show O.valuation _ ≤ O.valuation _ ^ _
    rw [← hc, ← map_pow, algebraMapInProof_50.comapIffValuation_17]
    simpa [map_pow] using h
  · intro Y ι a z l x' z' b conjInProof hb O hHz hHt'sIdentity
    obtain ⟨hInvZpow_6, ha, hz, hx', hz', hValueNonneg⟩ := conjInProof
    obtain ⟨IdealMvPolynomialCondition_5, hO1⟩ := ((hzInProof_2 n X).1 Y ι hInvZpow_6).2.2.2 O
    obtain ⟨O', hc, hG⟩ := kInProof_3 X.K R.Ω (R.u * ρ a) IdealMvPolynomialCondition_5 (htrImpl a ha)
    have hcomp : O'.comap (ρ.comp ι) = O := by rw [← ValuationSubring.comap_comap, hc, hO1]
    have hCircleMapDistinct : ∀ y : Y.K, y ∈ O → ρ (ι y) ∈ O' := by
      intro y hy
      rw [← hcomp] at hy
      exact ValuationSubring.mem_comap.1 hy
    have hQ' : ∀ q : ℚ, (q : R.Ω) ∈ O' := fun q => by simpa using hCircleMapDistinct _ (hHt'sIdentity.1 q)
    have hSuccIdentity_2 : ∀ p, z' p ∈ O := fun p => by simpa using hHt'sIdentity.2 p.succ
    have hLe_84 : (aeval z' (Q.δ z.1 l))⁻¹ ∈ O := by simpa using hHt'sIdentity.2 0
    have hAevalEqAlgebraMap_13 : aeval z' (Q.δ z.1 l) ∈ O := algebraMapInProof_50.aevalMemAdjoin O (Q.δ z.1 l) hSuccIdentity_2
    have hEvalIffEqHz : Q.evalIff a⁻¹ z.2 = ι ∘ z' := hz'.symm
    have hG1Impl : Q.ValuationCondition (Q.coneImpl R x) O' := by
      refine algebraMapInProof_50.valuationConditionCone rpowNonneg_2 logHeightInProof_12 R hptImpl splitsMinpoly O' hQ' ha hG.1 hz (l := l) ?_ ?_
      · intro q
        rw [hEvalIffEqHz]
        exact hCircleMapDistinct _ (hSuccIdentity_2 q)
      · rw [hEvalIffEqHz, algebraMapInProof_50.aevalIdentity_27]
        refine algebraMapInProof_50.valuationEqOne O' (hCircleMapDistinct _ hAevalEqAlgebraMap_13) ?_ ?_
        · rw [← map_inv₀, ← map_inv₀]
          exact hCircleMapDistinct _ hLe_84
        · exact (map_ne_zero _).2 ((map_ne_zero _).2 hValueNonneg)
    have hB1 := logHeightInProof_12.below R.Ω _ O' hSystem_15 hQ' hG1Impl
    have hB : Q.BelowInProof (Q.coneImpl R x) O' (R.u * ρ a) := by
      intro w hw
      obtain ⟨q, hq, h⟩ := hB1 w hw
      refine ⟨q, hq, ?_⟩
      rw [map_zpow₀, hG.1]
      rw [map_zpow₀, map_one] at h
      exact h
    obtain ⟨ξ, hTailEqBy, inrInProof_41, hξ⟩ := core a O' ha hQ' hG hB p p'
    obtain ⟨u, u', hu', hF⟩ := hClosedBallCons n X Y ι R a O' hInvZpow_6 ha hG (by rw [hcomp]; exact hHz)
    have hBoundaryEqCanonicalHeights := (hF ξ (fun k => by
      have h := algebraMapInProof_50.yMemSubfield R x ha (Set.range ι)
        (fun q => ⟨x' q, congrFun hx' q⟩) _ (hTailEqBy k)
      rwa [← Set.range_comp] at h)).2 (inrInProof_41 hG1Impl)
    refine ⟨u', fun k => ?_, ?_⟩
    · have h := hu' k
      rw [← hcomp]
      apply le_antisymm
      · rw [← (ValuationSubring.valuation _).map_one, algebraMapInProof_50.comapIffValuation_17]
        simpa using h.le
      · rw [← (ValuationSubring.valuation _).map_one, algebraMapInProof_50.comapIffValuation_17]
        simpa using h.ge
    · have h : O'.valuation (ρ (ι b)) ≤ O'.valuation (ρ (ι (eNNReal_2 Y.D u'))) ^ (M * Q.W) := by
        rw [hb]
        exact le_trans hξ (pow_le_pow_left' hBoundaryEqCanonicalHeights _)
      show O.valuation _ ≤ O.valuation _ ^ _
      rw [← hcomp, ← map_pow, algebraMapInProof_50.comapIffValuation_17]
      simpa [map_pow] using h

end Arithmetic.MilnorWood.Cone
