module
public import P.FaltingsHeightBounds.GoodReduction.FilterLogCondition
public import P.FaltingsHeightBounds.GoodReduction.HcompNeron
public import P.FaltingsHeightBounds.GoodReduction.AsIdealAlgebraMap
public import P.FaltingsHeightBounds.GoodReduction.ValuationSubring

@[expose] public section

noncomputable section

namespace Arithmetic.AbelianHeights.Dual

open NumberField IsDedekindDomain Neron
open scoped NNReal

namespace SubalgebraValuationCondition_2

section TagMatrixIccData

variable {F : Type} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ}

def KaehlerDifferentialCondition_2 (v : Valuation F ℝ≥0) (T : Fin g → F) (f : F) : Prop :=
  ∃ a : Fin g → F, (∀ i, v (a i) ≤ 1) ∧
    KaehlerDifferential.D AlgebraicClosureCarrier F f = ∑ i, a i • KaehlerDifferential.D AlgebraicClosureCarrier F (T i)

theorem algebraMapInProof_54 (v : Valuation F ℝ≥0) (T : Fin g → F) (c : AlgebraicClosureCarrier) :
    KaehlerDifferentialCondition_2 v T (algebraMap AlgebraicClosureCarrier F c) :=
  ⟨0, fun _ => by simp, by simp⟩

variable {v : Valuation F ℝ≥0} {T : Fin g → F} {x y : F}

theorem KaehlerDifferentialCondition_2.add (hx : KaehlerDifferentialCondition_2 v T x) (hy : KaehlerDifferentialCondition_2 v T y) : KaehlerDifferentialCondition_2 v T (x + y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨a + b, fun i => (Valuation.map_add _ _ _).trans (max_le (ha i) (hb i)), ?_⟩
  rw [map_add, hxa, hyb, ← Finset.sum_add_distrib]
  simp only [Pi.add_apply, add_smul]

theorem KaehlerDifferentialCondition_2.mul (hx : KaehlerDifferentialCondition_2 v T x) (hy : KaehlerDifferentialCondition_2 v T y) (hx1 : v x ≤ 1) (hy1 : v y ≤ 1) :
    KaehlerDifferentialCondition_2 v T (x * y) := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  refine ⟨fun i => x * b i + y * a i, fun i => (Valuation.map_add _ _ _).trans (max_le ?_ ?_), ?_⟩
  · rw [map_mul]; exact mul_le_one' hx1 (hb i)
  · rw [map_mul]; exact mul_le_one' hy1 (ha i)
  · rw [Derivation.leibniz, hxa, hyb, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    simp only [smul_smul, add_smul]

theorem KaehlerDifferentialCondition_2.fderivIdentity (hx : KaehlerDifferentialCondition_2 v T x) (h1 : v x = 1) : KaehlerDifferentialCondition_2 v T x⁻¹ := by
  obtain ⟨a, ha, hxa⟩ := hx
  refine ⟨fun i => -x⁻¹ ^ 2 * a i, fun i => ?_, ?_⟩
  · rw [map_mul, Valuation.map_neg, map_pow, map_inv₀, h1, inv_one, one_pow, one_mul]
    exact ha i
  · rw [Derivation.leibniz_inv, hxa, Finset.smul_sum]
    simp only [smul_smul]

theorem spanLetI {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K] {a : L →+* AlgebraicClosureCarrier}
    {ψ : K →+* F} (hclImpl : IsCompositumAlgebraMapCondition a ψ) {w : HeightOneSpectrum (𝓞 L)} {O : Subalgebra (𝓞 L) K}
    {T : Fin g → K} (hch : CommGroupTopologicalSpaceOpenData w O T) (hvImpl : ∀ z ∈ O, v (ψ z) ≤ 1) {z : K} (hz : z ∈ O) :
    KaehlerDifferentialCondition_2 v (ψ ∘ T) (ψ z) := by
  obtain ⟨c, hc, hD⟩ := hch.span z hz
  letI : Algebra L AlgebraicClosureCarrier := a.toAlgebra
  letI : Algebra K F := ψ.toAlgebra
  letI : Algebra L F := (ψ.comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L AlgebraicClosureCarrier F := IsScalarTower.of_algebraMap_eq fun y => RingHom.congr_fun hclImpl.1 y
  exact ⟨fun i => ψ (c i), fun i => hvImpl _ (hc i),
    ArithmeticAbelianHeightsCondition_12.kaehlerDifferentialEqAlgebraMap (L₄ := AlgebraicClosureCarrier) (mvPolynomialInProof_61 := F) T z c hD⟩

end TagMatrixIccData

section Constants

theorem algebraMapLeOne_10 (s : FieldPointAbsoluteValueStrictData) {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicClosureCarrier) (r : 𝓞 L) :
    s.v (a r) ≤ 1 := by
  have hint : IsIntegral ℤ (a r) := (RingOfIntegers.isIntegral_coe r).map a.toIntAlgHom
  exact (Valuation.integer.integers s.v).mem_of_integral (hint.tower_top (A := s.v.integer))

theorem iffMapInvInvLeOne {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] (u : Valuation K Γ)
    {x : K} (hx : x ≠ 0) : u x < 1 ↔ ¬ u x⁻¹ ≤ 1 := by
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff u).2 hx)), not_le]

theorem valuationIff_40 {s : FieldPointAbsoluteValueStrictData} {L : Type} [Field L] [NumberField L] {a : L →+* AlgebraicClosureCarrier}
    {w : HeightOneSpectrum (𝓞 L)} (hw : s.HermiteCondition a w) (c : L) : s.v (a c) < 1 ↔ w.valuation L c < 1 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  rw [iffMapInvInvLeOne _ ((map_ne_zero a).2 hc), iffMapInvInvLeOne _ hc, ← map_inv₀, hw]

theorem valuationLtOne_12 (s : FieldPointAbsoluteValueStrictData) {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicClosureCarrier) :
    ∃ w : HeightOneSpectrum (𝓞 L), s.HermiteCondition a w := by
  classical
  let f : 𝓞 L →+* AlgebraicClosureCarrier := a.comp (algebraMap (𝓞 L) L)
  have hle : ∀ r, s.v (f r) ≤ 1 := algebraMapLeOne_10 s a
  let P : Ideal (𝓞 L) :=
    { carrier := {r | s.v (f r) < 1}
      add_mem' := fun {x y} (hx : s.v (f x) < 1) (hy : s.v (f y) < 1) => show s.v (f (x + y)) < 1 by
        rw [map_add]; exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hx hy)
      zero_mem' := show s.v (f 0) < 1 by simp
      smul_mem' := fun c x (hx : s.v (f x) < 1) => show s.v (f (c * x)) < 1 by
        rw [map_mul, map_mul]; exact (mul_le_of_le_one_left' (hle c)).trans_lt hx }
  have hmem : ∀ r, r ∈ P ↔ s.v (f r) < 1 := fun _ => Iff.rfl
  have hP : P.IsPrime := by
    refine ⟨fun h => ?_, fun {x y} hxy => ?_⟩
    · have h1 := (hmem 1).1 (h ▸ Submodule.mem_top)
      simp at h1
    · by_contra hNeInProof
      simp only [not_or, hmem, not_lt] at hNeInProof
      have h2 := (hmem _).1 hxy
      rw [map_mul, map_mul, le_antisymm (hle x) hNeInProof.1, le_antisymm (hle y) hNeInProof.2, one_mul] at h2
      exact lt_irrefl _ h2
  have hp : (s.p : AlgebraicClosureCarrier) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
  have hNeInProof : P ≠ ⊥ := by
    intro h
    have hpP : (s.p : 𝓞 L) ∈ P := (hmem _).2 (by rw [map_natCast]; exact s.lt)
    rw [h, Ideal.mem_bot] at hpP
    have := congrArg f hpP
    rw [map_natCast, map_zero] at this
    exact hp this
  let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hNeInProof⟩
  refine ⟨w, fun c => ?_⟩
  have key := NumberFieldSubalgebraCondition_2.asIdealAlgebraMap L w (s.v.comap a).valuationSubring (fun r => hle r)
    (fun r hr x hx h1 => by
      have h2 : s.v (a ((r : L) * x)) < 1 := by
        rw [map_mul, map_mul]
        exact mul_lt_one_of_lt_of_le ((hmem r).1 hr) hx
      rw [h1, map_one, map_one] at h2
      exact lt_irrefl _ h2) c
  exact key

theorem isAbovePlace {s : FieldPointAbsoluteValueStrictData} {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] {a : L →+* AlgebraicClosureCarrier} {a' : L' →+* AlgebraicClosureCarrier} (hb : a'.comp (algebraMap L L') = a)
    {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 L')} (hw : s.HermiteCondition a w) (hw' : s.HermiteCondition a' w') :
    IsAbovePlace w w' := fun c => by
  rw [← valuationIff_40 hw', ← valuationIff_40 hw, ← RingHom.comp_apply, hb]

theorem letIInProof_7 {L : Type} [Field L] [NumberField L] (a : L →+* AlgebraicClosureCarrier) :
    (letI := a.toAlgebra; Algebra.IsAlgebraic L AlgebraicClosureCarrier) := by
  letI := a.toAlgebra
  haveI : IsScalarTower ℚ L AlgebraicClosureCarrier := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ AlgebraicClosureCarrier) (a.comp (algebraMap ℚ L))) q
  exact Algebra.IsAlgebraic.tower_top (K := ℚ) L

end Constants

end SubalgebraValuationCondition_2

open SubalgebraValuationCondition_2 in
theorem comapSmooth_2 (hA : NumberFieldHeightOneSpectrum_58) (hB : NumberFieldHeightOneSpectrum_19) : ArithmeticAbelianHeightsCondition_387 := by
  intro _ isCoprimeAlgebraMap_2 _ hclosedInProof_5 primeCharP L K F _ _ _ _ _ _ a ψ hclImpl g s w O T hMulMemAdjoin hch hbas
  classical
  obtain ⟨wK, hwK, hComapSmooth⟩ := hA L K w O (s.v.comap a) hch.smooth hch.above fun c => hMulMemAdjoin c
  obtain ⟨v, hvc, hAlgebraMap_4⟩ := isCoprimeAlgebraMap_2 L AlgebraicClosureCarrier K F a (algebraMap L K) (algebraMap AlgebraicClosureCarrier F) ψ s.v wK hclImpl
    (letIInProof_7 a) fun x => (hComapSmooth x).symm
  have elimInrSubfield : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => by rw [hAlgebraMap_4]; exact hwK x
  obtain ⟨hfin, hupImpl⟩ := primeCharP L K F a ψ hclImpl
  have hlevel : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : AlgebraicClosureCarrier), (S : Set F) ⊆ K₁ ∧
      algebraMap AlgebraicClosureCarrier F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → KaehlerDifferentialCondition_2 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* AlgebraicClosureCarrier := algebraMap L₁ AlgebraicClosureCarrier
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, hallImpl⟩ := hupImpl L₁ b a' hab
    obtain ⟨ψ', hcl', hHclHrange, hrange⟩ := hallImpl K' hK'
    obtain ⟨w', hw'⟩ := valuationLtOne_12 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have isAbovePlace_4 : IsAbovePlace w w' := isAbovePlace hab hMulMemAdjoin hw'
    have hValueEqZero_23 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, hHclHrange]
    have algebraMapInProof_161 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, hcl'.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, hAevalEqAlgebraMap_3, hValuationIdentity⟩ := hB L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' isAbovePlace_4
      (fun x => by rw [Valuation.comap_apply, hValueEqZero_23]; exact elimInrSubfield x)
      (fun c => by rw [Valuation.comap_apply, algebraMapInProof_161]; exact hw' c)
    rw [Valuation.comap_apply, algebraMapInProof_161] at hr1
    simp only [Valuation.comap_apply, algebraMapInProof_161] at hAevalEqAlgebraMap_3
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := hAevalEqAlgebraMap_3 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [algebraMapInProof_161, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | hn0Impl
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n hn0Impl] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ KaehlerDifferentialCondition_2 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, hHclHrange]
        exact ⟨(elimInrSubfield o).2 ho, spanLetI hclImpl hch (fun z hz => (elimInrSubfield z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, hcl'.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), algebraMapInProof_54 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have isAlgebraicInProof_152 : Set.range a' = (L₁ : Set AlgebraicClosureCarrier) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, isAlgebraicInProof_152]
      exact hS
    · rw [← RingHom.comp_apply, hcl'.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact hAevalEqAlgebraMap_3 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, hytImpl⟩ := hValuationIdentity y hx1
      simp only [Valuation.comap_apply] at hvt
      have ht0Impl : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have hdivImpl : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← hytImpl, map_mul, mul_inv_cancel_right₀ ht0Impl]
      rw [hdivImpl]
      exact (hA z hz).2.mul ((hA t ht).2.fderivIdentity hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨v, ⟨hvc, fun S => ?_⟩, ⟨((hclosedInProof_5 L K F a ψ hclImpl g 1 T).1).1 hbas, fun i => (elimInrSubfield _).2 (hch.mem i),
    fun f hf => ?_⟩, fun x => (elimInrSubfield x).symm⟩
  · obtain ⟨K₁, π, hS, hπ, hValueNeZero, primrecSuccPolynomial, hAevalEqAlgebraMap_3, -⟩ := hlevel S
    exact ⟨K₁, π, hS, hπ, hValueNeZero, primrecSuccPolynomial, hAevalEqAlgebraMap_3⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := hlevel {f}
    exact hfr f (hS (by simp)) hf

public theorem comapSmooth : ArithmeticAbelianHeightsCondition_387 := comapSmooth_2 SubalgebraValuationCondition_2.arithmeticAbelianHeights_175 SubalgebraValuationCondition_2.NumberFieldHeightOneSpectrum_19.hcompNeron

end Arithmetic.AbelianHeights.Dual
