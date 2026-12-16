module
public import P.FaltingsHeightBounds.GaussValuationResidues.FactsHprod2

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.UpdateCondition
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem huHcardIdentity_10 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : x = y) :
    huHcard v x hx = huHcard v y hy := by
  subst h
  rfl

theorem huHcardIdentity_5 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x + y) ≤ 1) :
    huHcard v (x + y) h = huHcard v x hx + huHcard v y hy := by
  rw [huHcard, huHcard, huHcard, ← map_add]
  rfl

theorem huHcardIdentity_11 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x - y) ≤ 1) :
    huHcard v (x - y) h = huHcard v x hx - huHcard v y hy := by
  rw [huHcard, huHcard, huHcard, ← map_sub]
  rfl

theorem huHcardIdentity_4 (v : Valuation F ℝ≥0) {x y : F} (hx : v x ≤ 1) (hy : v y ≤ 1) (h : v (x * y) ≤ 1) :
    huHcard v (x * y) h = huHcard v x hx * huHcard v y hy := by
  rw [huHcard, huHcard, huHcard, ← map_mul]
  rfl

theorem huHcardEqOne_2 (v : Valuation F ℝ≥0) (h : v 1 ≤ 1) : huHcard v 1 h = 1 :=
  map_one (IsLocalRing.residue v.valuationSubring)

theorem huHcardEqZero (v : Valuation F ℝ≥0) (h : v 0 ≤ 1) : huHcard v 0 h = 0 :=
  map_zero (IsLocalRing.residue v.valuationSubring)

theorem huHcardEqY (v : Valuation F ℝ≥0) (y : DepSubalgebraEndDegreeDepData v) : ∃ x, ∃ hx : v x ≤ 1, huHcard v x hx = y := by
  obtain ⟨⟨x, hx⟩, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨x, hx, rfl⟩

theorem huHcardIdentity_3 (v : Valuation F ℝ≥0) {R : Type} [CommRing R] [Algebra R F] (δ : Derivation R F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) (hM : ∀ x, v x < 1 → v (δ x) < 1) :
    ∃ δ' : Derivation ℤ (DepSubalgebraEndDegreeDepData v) (DepSubalgebraEndDegreeDepData v),
      ∀ x (hx : v x ≤ 1), δ' (huHcard v x hx) = huHcard v (δ x) (hO x hx) := by
  classical
  let lift : DepSubalgebraEndDegreeDepData v → F := fun y => (huHcardEqY v y).choose
  have hlift : ∀ y, v (lift y) ≤ 1 := fun y => (huHcardEqY v y).choose_spec.choose
  have hres : ∀ y, huHcard v (lift y) (hlift y) = y := fun y => (huHcardEqY v y).choose_spec.choose_spec
  let f : DepSubalgebraEndDegreeDepData v → DepSubalgebraEndDegreeDepData v := fun y => huHcard v (δ (lift y)) (hO _ (hlift y))
  have key : ∀ x (hx : v x ≤ 1), f (huHcard v x hx) = huHcard v (δ x) (hO x hx) := by
    intro x hx
    have hd : v (lift (huHcard v x hx) - x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hlift _) hx)
    have h0 : v (lift (huHcard v x hx) - x) < 1 := by
      rw [← huHcardIff v _ hd, huHcardIdentity_11 v (hlift _) hx, hres, sub_self]
    have hδ : v (δ (lift (huHcard v x hx)) - δ x) ≤ 1 :=
      (Valuation.map_sub v _ _).trans (max_le (hO _ (hlift _)) (hO _ hx))
    have h1 : v (δ (lift (huHcard v x hx)) - δ x) < 1 := by
      rw [← map_sub]
      exact hM _ h0
    rw [← sub_eq_zero, ← huHcardIdentity_11 v _ _ hδ, huHcardIff]
    exact h1
  have haddImpl : ∀ a b, f (a + b) = f a + f b := by
    intro a b
    obtain ⟨x, hx, rfl⟩ := huHcardEqY v a
    obtain ⟨y, hy, rfl⟩ := huHcardEqY v b
    have hxy : v (x + y) ≤ 1 := (Valuation.map_add v _ _).trans (max_le hx hy)
    rw [← huHcardIdentity_5 v hx hy hxy, key, key, key, ← huHcardIdentity_5 v (hO x hx) (hO y hy)
      ((Valuation.map_add v _ _).trans (max_le (hO x hx) (hO y hy)))]
    exact huHcardIdentity_10 v _ _ (map_add δ x y)
  refine ⟨Derivation.mk' (AddMonoidHom.mk' f haddImpl).toIntLinearMap fun a b => ?_, fun x hx => key x hx⟩
  obtain ⟨x, hx, rfl⟩ := huHcardEqY v a
  obtain ⟨y, hy, rfl⟩ := huHcardEqY v b
  have hxy : v (x * y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx hy
  have h1 : v (x * δ y) ≤ 1 := by rw [map_mul]; exact mul_le_one' hx (hO y hy)
  have h2 : v (y * δ x) ≤ 1 := by rw [map_mul]; exact mul_le_one' hy (hO x hx)
  have h3 : v (x * δ y + y * δ x) ≤ 1 := (Valuation.map_add v _ _).trans (max_le h1 h2)
  change f (huHcard v x hx * huHcard v y hy) =
    huHcard v x hx * f (huHcard v y hy) + huHcard v y hy * f (huHcard v x hx)
  rw [← huHcardIdentity_4 v hx hy hxy, key, key, key, ← huHcardIdentity_4 v hx (hO y hy) h1,
    ← huHcardIdentity_4 v hy (hO x hx) h2, ← huHcardIdentity_5 v h1 h2 h3]
  refine huHcardIdentity_10 v _ _ ?_
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

variable [Algebra AlgebraicClosureCarrier F] {g : ℕ}

theorem valuationLtOne_63 {s : FieldPointAbsoluteValueStrictData} {v : Valuation F ℝ≥0} (hP : ArithmeticCondition_4 s v) (δ : Derivation AlgebraicClosureCarrier F F)
    (hO : ∀ x, v x ≤ 1 → v (δ x) ≤ 1) {x : F} (hx : v x < 1) : v (δ x) < 1 := by
  classical
  by_cases hx0 : x = 0
  · simp [hx0]
  obtain ⟨K, π, hS, -, hValueNeZero, primrecSuccPolynomial, hvalImpl⟩ := hP.level {x}
  obtain ⟨n, hn⟩ := hvalImpl x (hS (by simp)) hx0
  have hValuationEqZeroLtIff_5 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 hValueNeZero)
  have hn1 : 1 ≤ n := by
    by_contra h
    have h' : 1 ≤ s.v π ^ n := one_le_zpow_of_nonpos₀ hValuationEqZeroLtIff_5 primrecSuccPolynomial.le (by omega)
    rw [← hn] at h'
    exact absurd hx (not_lt.2 h')
  have hValuationEqZeroLtIff_4 : v (algebraMap AlgebraicClosureCarrier F π) = s.v π := hP.const π
  have hIdealIdentity_10 : algebraMap AlgebraicClosureCarrier F π ≠ 0 := (map_ne_zero _).2 hValueNeZero
  have hle : v (x / algebraMap AlgebraicClosureCarrier F π) ≤ 1 := by
    rw [map_div₀, hValuationEqZeroLtIff_4, hn, div_le_one₀ hValuationEqZeroLtIff_5]
    calc s.v π ^ n ≤ s.v π ^ (1 : ℤ) := zpow_le_zpow_right_of_le_one₀ hValuationEqZeroLtIff_5 primrecSuccPolynomial.le hn1
      _ = s.v π := zpow_one _
  have ex : algebraMap AlgebraicClosureCarrier F π * (x / algebraMap AlgebraicClosureCarrier F π) = x := by field_simp
  have e : δ x = algebraMap AlgebraicClosureCarrier F π * δ (x / algebraMap AlgebraicClosureCarrier F π) := by
    conv_lhs => rw [← ex]
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  rw [e, map_mul, hValuationEqZeroLtIff_4]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (hO _ hle)) primrecSuccPolynomial

public theorem basisLinearIndependent : DerivationHuHcardCondition := by
  intro distCone F _ _ s v g T hT hP
  classical
  have hCardEqBy_47 := distCone AlgebraicClosureCarrier F g T
  obtain ⟨D₀, hD⟩ := ((hCardEqBy_47.2.2 hT.basis).2.2)
  have hli : LinearIndependent F fun j => KaehlerDifferential.D AlgebraicClosureCarrier F (T j) := by
    by_contra h
    apply hCardEqBy_47.2.1.1 hT.basis.1
    simp only [natDegreeIdentity, one_smul]
    exact AlternatingMap.map_linearDependent _ _ h
  have huniq : ∀ (f : F) (a : Fin g → F),
      KaehlerDifferential.D AlgebraicClosureCarrier F f = ∑ j, a j • KaehlerDifferential.D AlgebraicClosureCarrier F (T j) → ∀ j, D₀ j f = a j := by
    intro f a h j
    have h0 := Fintype.linearIndependent_iff.1 hli (fun k => D₀ k f - a k)
      (by simp only [sub_smul, Finset.sum_sub_distrib, ← hD, ← h, sub_self])
    exact sub_eq_zero.1 (h0 j)
  have hO : ∀ j x, v x ≤ 1 → v (D₀ j x) ≤ 1 := by
    intro j x hx
    obtain ⟨b, hb, hdx⟩ := hT.span x hx
    rw [huniq x b hdx j]
    exact hb j
  have hdesc := fun j => huHcardIdentity_3 v (D₀ j) (hO j) fun x hx => valuationLtOne_63 hP (D₀ j) (hO j) hx
  refine ⟨fun j => (hdesc j).choose, fun i j => ?_, fun f hf a ha hdfImpl j => ?_⟩
  · rw [(hdesc i).choose_spec]
    have hT' : KaehlerDifferential.D AlgebraicClosureCarrier F (T j) =
        ∑ k, (if k = j then (1 : F) else 0) • KaehlerDifferential.D AlgebraicClosureCarrier F (T k) := by
      simp
    have e := huniq (T j) _ hT' i
    split_ifs with hij
    · subst hij
      rw [huHcardIdentity_10 v _ (by simp) (e.trans (if_pos rfl)), huHcardEqOne_2]
    · rw [huHcardIdentity_10 v _ (by simp) (e.trans (if_neg hij)), huHcardEqZero]
  · rw [(hdesc j).choose_spec]
    exact huHcardIdentity_10 v _ _ (huniq f a hdfImpl j)

end Arithmetic.AbelianHeights.Dual.UpdateCondition
