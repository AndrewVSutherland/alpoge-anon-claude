import P.CanonicalClassInequality.NodeLengthInequality.ArithmeticFixedDegreeCondition
import P.CanonicalClassInequality.NodeLengthInequality.ToFunMatrixZMod

noncomputable section

namespace Arithmetic.Parshin.CanonicalClassInequality

namespace BasisBoundConditionCondition_2

open Module FunctionFieldCurves LatticeChernInequality
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem valuationLeA_2 (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ weierstrassPIdentity G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem jEqLast {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def adjugateEqPerm {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem reprIdentity_30 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    adjugateEqPerm e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [adjugateEqPerm]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → IsPrimeTrdegCondition K}

theorem valuationEqLast (hS : BoundCondition L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ logHeightLeFinrank_2 (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = logHeightLeFinrank_2 (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := appIdentity_2 (M (Fin.last _)) V
  have hu0 := uNeZero hu
  rw [← gEqZero.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (comapIffValuation_5 V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | hNeInProof
  · exfalso
    have : w = 0 := by simpa [weierstrassPIdentity] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) hNeInProof
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := valuationLeA_2 V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem reprEqValuation (hS : BoundCondition L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ weierstrassPIdentity G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ logHeightLeFinrank_2 (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ weierstrassPIdentity G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = logHeightLeFinrank_2 (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := appIdentity_2 (M (Fin.last r).castSucc) V
  rw [← gEqZero.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (comapIffValuation_5 V (uNeZero hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [jEqLast hj]
  exact h0

theorem valuationEqLast_2 (hS : BoundCondition L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (adjugateEqPerm e g h) ≤
      logHeightLeFinrank_2 (M (Fin.last _)) V * logHeightLeFinrank_2 (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (adjugateEqPerm e g h) =
      logHeightLeFinrank_2 (M (Fin.last _)) V * logHeightLeFinrank_2 (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := valuationEqLast hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := reprEqValuation hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with mvPowerSeriesSlice
  have ha : a ≠ 0 := fun h => valueNeZero_25 (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ logHeightLeFinrank_2 (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (comapIffValuation_5 V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ weierstrassPIdentity G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (submoduleMembership_6 hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← mvPowerSeriesSlice]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ logHeightLeFinrank_2 (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ logHeightLeFinrank_2 (M (Fin.last _)) V * logHeightLeFinrank_2 (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have hupImpl : ∀ g ∈ G, ∀ h ∈ G, V.valuation (adjugateEqPerm e g h) ≤
      logHeightLeFinrank_2 (M (Fin.last _)) V * logHeightLeFinrank_2 (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', hHiLeMul⟩ := red h hh
    have e1 : adjugateEqPerm e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [reprIdentity_30, hgl, hHiLeMul]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨hupImpl, g₁, hg₁, ?_⟩
  have hw : V.valuation (adjugateEqPerm e g₁ w₀) = logHeightLeFinrank_2 (M (Fin.last _)) V * logHeightLeFinrank_2 (M (Fin.last r).castSucc) V := by
    rw [reprIdentity_30, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← mvPowerSeriesSlice, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (adjugateEqPerm e g₁ h)
  refine ⟨h, hh, le_antisymm (hupImpl g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact valuationLeA_2 V G (adjugateEqPerm e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (adjugateEqPerm e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem valuationSubringMemTop_2 [IsAlgClosed K] {t : Ω} {x : K} {B : IsPrimeTrdegCondition K →ₗ[ℚ] IsPrimeTrdegCondition K →ₗ[ℚ] ℝ} (hB : FinEffectiveFormFinsuppBundleData L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : IsPrimeTrdegCondition K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ logHeightLeFinrank_2 D V) ∧ ∃ i, V.valuation (s i) = logHeightLeFinrank_2 D V) :
    EffectiveFormCondition L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact valueNeZero_25 D ⊤ (by rw [← hi]; simp)
  have hValuationIff : ReadCondition L Ω D (idealInclusion s) := fun V hV => by
    rw [idealInclusionEqUniv hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := univIdentity_7 hs
  intro E hE
  rw [hB.symm, hValuationIff.natDegreeNeEval.right hB E, hS, hB.symm]
  exact hB.finInProof_2 S E hE

end BasisBoundConditionCondition_2

theorem closedRepr : ArithmeticConditionCondition_60 := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨BasisBoundConditionCondition_2.valuationSubringMemTop_2 hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    BasisBoundConditionCondition_2.valuationSubringMemTop_2 hB (fun p : G × G => BasisBoundConditionCondition_2.adjugateEqPerm e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := BasisBoundConditionCondition_2.valuationEqLast hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := BasisBoundConditionCondition_2.valuationEqLast_2 hS hV
    rw [LatticeChernInequality.addBound_14]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end Arithmetic.Parshin.CanonicalClassInequality
