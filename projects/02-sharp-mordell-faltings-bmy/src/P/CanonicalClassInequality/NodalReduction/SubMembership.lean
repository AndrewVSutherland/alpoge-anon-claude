import P.CanonicalClassInequality.NodalReduction.ScaleFrame
import P.CanonicalClassInequality.NodalReduction.UnderRingsCentreRedData

noncomputable section

namespace Arithmetic.Parshin.NodalReduction

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

namespace algebraMapPush

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

def subMembership (h : ElimInrCondition L t) (s : Finset Ω) : GenElimCondition L t :=
  ⟨IntermediateField.adjoin L⟮t⟯ (s : Set Ω), by
    have := h.alg
    exact IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic x).isIntegral⟩

theorem xMemSubMembership (h : ElimInrCondition L t) {s : Finset Ω} {x : Ω} (hx : x ∈ s) : x ∈ (subMembership h s).1 :=
  IntermediateField.subset_adjoin _ _ hx

theorem subMembershipLePow (h : ElimInrCondition L t) {s : Finset Ω} {N : GenElimCondition L t} (hs : ∀ x ∈ s, x ∈ N.1) :
    (subMembership h s).1 ≤ N.1 :=
  IntermediateField.adjoin_le_iff.mpr fun x hx => hs x hx

theorem coeffIff_2 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (N : GenElimCondition L t) (π : FieldPointAbsoluteValueStrictData L t → PlaceImpl L N.1)
    (hordImpl : ∀ b (a : N.1), logLeNatAbs (b.1 a) = (π b).valuationIdentity a * b.mvPolynomialIdentity N) [IrreducibleSubmoduleCondition L N.1] (b : FieldPointAbsoluteValueStrictData L t)
    (x : N.1) : x ∈ (π b).R ↔ b.1 x ≤ 1 := by
  rw [k.aevalEqAlgebraMap.placeCondition_2 L N.1 (π b) x]
  unfold PlaceImpl.oneLeFinrank
  by_cases hx : x = 0
  · subst hx
    simp
  have hx' : (x : Ω) ≠ 0 := fun h0 => hx (Subtype.ext h0)
  have hb : 0 < b.1 (x : Ω) := by
    rw [pos_iff_ne_zero]
    exact (Valuation.ne_zero_iff _).mpr hx'
  have hu := ((k.meanInProof h).valuationIdentity_2 N b).1
  have hl := hordImpl b x
  unfold logLeNatAbs at hl
  simp only [hx, false_or]
  have hb' : (0 : ℝ) < (b.1 (x : Ω) : ℝ) := by exact_mod_cast hb
  constructor
  · intro ho
    have h1 : (0 : ℝ) ≤ ((π b).valuationIdentity x : ℝ) * b.mvPolynomialIdentity N :=
      mul_nonneg (by exact_mod_cast ho) hu.le
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := by linarith
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := (Real.log_nonpos_iff hb'.le).mp h2
    exact_mod_cast h3
  · intro hle
    have h3 : (b.1 (x : Ω) : ℝ) ≤ 1 := by exact_mod_cast hle
    have h2 : Real.log (b.1 (x : Ω) : ℝ) ≤ 0 := (Real.log_nonpos_iff hb'.le).mpr h3
    have h1 : (0 : ℝ) ≤ ((π b).valuationIdentity x : ℝ) * b.mvPolynomialIdentity N := by linarith
    have h4 : (0 : ℝ) ≤ ((π b).valuationIdentity x : ℝ) := nonneg_of_mul_nonneg_left h1 hu
    exact_mod_cast h4

theorem pEqQ_2 {k F : Type} [Field k] [Field F] [Algebra k F] (P Q : PlaceImpl k F)
    (hPQ : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases hPQ
  rfl

theorem readCondition_11 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) (N : GenElimCondition L t) (b b' : FieldPointAbsoluteValueStrictData L t)
    (hbbImpl : ∀ x ∈ N.1, b.1 x ≤ 1 ↔ b'.1 x ≤ 1) : FieldPointAbsoluteValueStrictData.ReadCondition N b b' := by
  obtain ⟨hc, π, -, hiff, hordImpl, -⟩ := (k.meanInProof h).maximalIdealEqLog N
  have := hc
  rw [← hiff]
  apply pEqQ_2
  ext x
  rw [coeffIff_2 k h N π hordImpl, coeffIff_2 k h N π hordImpl]
  exact hbbImpl x x.2

theorem algebraMapIff_4 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (N : GenElimCondition L t) (a : Ω) (ha : a ∈ N.1)
    (haVImpl : algebraMap Ω K a ∉ V) : ∃ b : FieldPointAbsoluteValueStrictData L t, ∀ x ∈ N.1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  obtain ⟨hc, π, hsurj, -, hordImpl, -⟩ := (k.meanInProof h).maximalIdealEqLog N
  have := hc
  let R : ValuationSubring N.1 := V.comap ((algebraMap Ω K).comp (algebraMap N.1 Ω))
  have hR : ∀ x : N.1, x ∈ R ↔ algebraMap Ω K x ∈ V := fun x => Iff.rfl
  let P : PlaceImpl L N.1 :=
    { R := R
      hAlgebraMapMemR := fun c => by
        rw [hR]
        exact hV c
      ne_top := fun htop => haVImpl (by
        have : (⟨a, ha⟩ : N.1) ∈ R := by rw [htop]; exact ValuationSubring.mem_top _
        exact (hR _).mp this) }
  obtain ⟨b, hb⟩ := hsurj P
  refine ⟨b, fun x hx => ?_⟩
  have := coeffIff_2 k h N π hordImpl b ⟨x, hx⟩
  rw [hb] at this
  exact this.symm.trans (hR ⟨x, hx⟩)

end algebraMapPush

namespace algebraMapPush

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem algebraMapIff_54 (k : SchemeBranchSmoothCurveIntegralData) (h : ElimInrCondition L t) {K : Type} [Field K] [Algebra Ω K]
    (V : ValuationSubring K) (hV : Over L Ω V) (a : Ω) (haVImpl : algebraMap Ω K a ∉ V) :
    ∃ b : FieldPointAbsoluteValueStrictData L t, ∀ x, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := by
  have hD : ∀ s : Finset Ω, ∃ b : FieldPointAbsoluteValueStrictData L t,
      ∀ x ∈ (subMembership h (insert a s)).1, b.1 x ≤ 1 ↔ algebraMap Ω K x ∈ V := fun s =>
    algebraMapIff_4 k h V hV _ a (xMemSubMembership h (Finset.mem_insert_self a s)) haVImpl
  choose B hB using hD
  let f : Ω → ℝ≥0 := fun x => (B {x}).1 x
  have hf : ∀ s x, x ∈ (subMembership h (insert a s)).1 → f x = (B s).1 x := by
    intro s x hx
    have hle : (subMembership h (insert a {x})).1 ≤ (subMembership h (insert a s)).1 := by
      apply subMembershipLePow
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact xMemSubMembership h (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hy]
        exact hx
    have hs := readCondition_11 k h (subMembership h (insert a {x})) (B {x}) (B s) fun y hy =>
      (hB {x} y hy).trans (hB s y (hle hy)).symm
    exact hs x (xMemSubMembership h (by simp))
  have hinImpl : ∀ s x, x ∈ s → x ∈ (subMembership h (insert a s)).1 := fun s x hx =>
    xMemSubMembership h (Finset.mem_insert_of_mem hx)
  let v : Valuation Ω ℝ≥0 :=
    { toFun := f
      map_zero' := by
        show (B {0}).1 0 = 0
        exact map_zero _
      map_one' := by
        show (B {1}).1 1 = 1
        exact map_one _
      map_mul' := fun x y => by
        have hx := hinImpl {x, y} x (by simp)
        have hy := hinImpl {x, y} y (by simp)
        show f (x * y) = f x * f y
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x * y) (mul_mem hx hy), map_mul]
      map_add_le_max' := fun x y => by
        have hx := hinImpl {x, y} x (by simp)
        have hy := hinImpl {x, y} y (by simp)
        show f (x + y) ≤ max (f x) (f y)
        rw [hf {x, y} x hx, hf {x, y} y hy, hf {x, y} (x + y) (add_mem hx hy)]
        exact Valuation.map_add _ _ _ }
  have hvImpl : ∀ x, v x = f x := fun _ => rfl
  have hcst : ∀ (N : GenElimCondition L t) (c : L), algebraMap L Ω c ∈ N.1 := fun N c =>
    N.1.algebraMap_mem ⟨algebraMap L Ω c, L⟮t⟯.algebraMap_mem c⟩
  have ht : ∀ N : GenElimCondition L t, t ∈ N.1 := fun N =>
    N.1.algebraMap_mem ⟨t, IntermediateField.mem_adjoin_simple_self L t⟩
  have hspImpl : (∀ c : L, c ≠ 0 → v (algebraMap L Ω c) = 1) ∧
      (logLeNatAbs (v t) = -1 ∨ ∃ c : L, logLeNatAbs (v (t - algebraMap L Ω c)) = 1) := by
    refine ⟨fun c hc => ?_, ?_⟩
    · rw [hvImpl, hf ∅ _ (hcst _ c)]
      exact (B ∅).2.1 c hc
    · have h2 := (B ∅).2.2
      rw [hvImpl, hf ∅ t (ht _)]
      simp only [hvImpl]
      rcases h2 with h2 | ⟨c, hc⟩
      · exact Or.inl h2
      · refine Or.inr ⟨c, ?_⟩
        rw [hf ∅ _ (sub_mem (ht _) (hcst _ c))]
        exact hc
  refine ⟨⟨v, hspImpl⟩, fun x => ?_⟩
  show f x ≤ 1 ↔ _
  exact hB {x} x (hinImpl {x} x (by simp))

end algebraMapPush

theorem algebraMapPush : IdealConditionCondition_7 := by
  intro k L Ω _ _ _ t h K _ _ V
  refine ⟨⟨fun hV => ?_, fun ⟨b, hb⟩ c => ?_⟩, fun b hb => ?_⟩
  · by_cases hallImpl : ∀ a : Ω, algebraMap Ω K a ∈ V
    · obtain ⟨b⟩ := k.algebraMapIff_4 h
      exact ⟨b, fun a _ => hallImpl a⟩
    · push Not at hallImpl
      obtain ⟨a, haVImpl⟩ := hallImpl
      obtain ⟨b, hb⟩ := algebraMapPush.algebraMapIff_54 k h V hV a haVImpl
      exact ⟨b, fun x hx => (hb x).mp hx⟩
  · show algebraMap Ω K (algebraMap L Ω c) ∈ V
    apply hb
    by_cases hc : c = 0
    · simp [hc]
    · exact (b.2.1 c hc).le
  · by_cases hallImpl : ∀ a : Ω, algebraMap Ω K a ∈ V
    · exact Or.inl hallImpl
    refine Or.inr fun c => ⟨fun hc => ?_, hb c⟩
    by_contra hbc
    push Not at hbc
    apply hallImpl
    intro d
    have hc0 : c ≠ 0 := by
      rintro rfl
      simp at hbc
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (b.1 d) hbc
    have hpos : 0 < b.1 c ^ n := pow_pos (lt_trans zero_lt_one hbc) n
    have hq : b.1 (d / c ^ n) ≤ 1 := by
      rw [map_div₀, map_pow]
      exact (div_le_one₀ hpos).mpr hn.le
    have hd : d = c ^ n * (d / c ^ n) := by
      field_simp
    rw [hd, map_mul, map_pow]
    exact V.mul_mem _ _ (V.pow_mem hc n) (hb _ hq)

end Arithmetic.Parshin.NodalReduction
