module
public import P.EffectiveVojtaInequality.UltrafilterFrames.StrictLimit

@[expose] public section

noncomputable section
namespace Arithmetic.V.SpaceAnalyticAtCondition
open Polynomial Arithmetic.V.DerivationCharZeroTheory

namespace MatrixTranslateIsSymmPhaseCases

variable {M : Type} [Field M]

section AlgebraicNumbersPlaceCondition
variable [CharZero M] (D : Derivation ℚ M M)

theorem mulEqAdd_117 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a * b) / (a * b) = D a / a + D b / b := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem subIdentity_159 {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) :
    D (a / b) / (a / b) = D a / a - D b / b := by
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem prodEqSum_37 (s : Multiset M) (hs : ∀ a ∈ s, a ≠ 0) :
    D s.prod / s.prod = (s.map fun a => D a / a).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs' : ∀ c ∈ s, c ≠ 0 := fun c hc => hs c (Multiset.mem_cons_of_mem hc)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
      mulEqAdd_117 D (hs a (Multiset.mem_cons_self a s)) (Multiset.prod_ne_zero fun h => hs' 0 h rfl), ih hs']

end AlgebraicNumbersPlaceCondition

section Valuation
variable {O : ValuationSubring M}

theorem valuationLtOne_151 {y z : M} (h : O.valuation y < O.valuation z) : O.valuation (y / z) < 1 := by
  rw [map_div₀, div_lt_one₀ (lt_of_le_of_lt zero_le h)]
  exact h

theorem valuationLeOne_48 {y z : M} (hz : z ≠ 0) (h : O.valuation y ≤ O.valuation z) :
    O.valuation (y / z) ≤ 1 := by
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hz))]
  exact h

theorem valuationLeOne_67 (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) ≤ 1) :
    O.valuation (s.map f).sum ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_le _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

theorem valuationLtOne_174 (s : Multiset M) (f : M → M) (h : ∀ a ∈ s, O.valuation (f a) < 1) :
    O.valuation (s.map f).sum < 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons]
    exact Valuation.map_add_lt _ (h a (Multiset.mem_cons_self a s))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc))

end Valuation

section Comparison
variable (O : ValuationSubring M) (x a₀ b : M)

def valuationInProof_42 (a : M) : M :=
  if O.valuation (x - a₀) < O.valuation (a₀ - a) then a₀ - a else b

variable {O x a₀ b}

theorem valuationEqSub_2 {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    valuationInProof_42 O x a₀ b a = a₀ - a := by
  simp [valuationInProof_42, h]

theorem valuationEqB {a : M} (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    valuationInProof_42 O x a₀ b a = b := by
  simp [valuationInProof_42, h]

theorem valuationNeZero_3 (hb : b ≠ 0) (a : M) : valuationInProof_42 O x a₀ b a ≠ 0 := by
  unfold valuationInProof_42
  split_ifs with h
  · intro h0
    rw [h0, map_zero] at h
    exact not_lt_zero h
  · exact hb

theorem valuationIdentity_92 {a : M} (h : O.valuation (x - a₀) < O.valuation (a₀ - a)) :
    O.valuation (x - a) = O.valuation (a₀ - a) := by
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this, Valuation.map_add_eq_of_lt_right _ h]

theorem valuationIdentity_83 {a : M} (valuationAlgebraMap_5 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (h : ¬ O.valuation (x - a₀) < O.valuation (a₀ - a)) : O.valuation (x - a) = O.valuation (x - a₀) := by
  refine le_antisymm ?_ valuationAlgebraMap_5
  have : x - a = (x - a₀) + (a₀ - a) := by ring
  rw [this]
  exact Valuation.map_add_le _ le_rfl (not_lt.1 h)

theorem valuationIdentity_86 (hvb : O.valuation b = O.valuation (x - a₀)) (s : Multiset M)
    (valuationAlgebraMap_5 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    O.valuation (s.map (x - ·)).prod = O.valuation (s.map (valuationInProof_42 O x a₀ b)).prod := by
  rw [map_multiset_prod, map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  simp only [Function.comp_apply]
  by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
  · rw [valuationEqSub_2 h, valuationIdentity_92 h]
  · rw [valuationEqB h, valuationIdentity_83 (valuationAlgebraMap_5 a ha) h, hvb]

theorem valuationIdentity_248 (hb1 : O.valuation b = 1) (s : Multiset M)
    (valuationAlgebraMap_5 : ∀ a ∈ s, O.valuation (x - a₀) ≤ O.valuation (x - a)) :
    ∃ n : ℕ, O.valuation (s.map (x - ·)).prod =
      O.valuation (s.map (valuationInProof_42 O x a₀ b)).prod * O.valuation (x - a₀) ^ n := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons a s ih =>
    obtain ⟨n, hn⟩ := ih fun c hc => valuationAlgebraMap_5 c (Multiset.mem_cons_of_mem hc)
    simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, hn]
    by_cases h : O.valuation (x - a₀) < O.valuation (a₀ - a)
    · refine ⟨n, ?_⟩
      rw [valuationEqSub_2 h, valuationIdentity_92 h]
      ac_rfl
    · refine ⟨n + 1, ?_⟩
      rw [valuationEqB h, valuationIdentity_83 (valuationAlgebraMap_5 a (Multiset.mem_cons_self a s)) h, hb1, one_mul,
        pow_succ]
      ac_rfl

section IntermediateFieldAlgebraicCondition
variable [CharZero M]

theorem subEqAdd_13 (D : Derivation ℚ M M) (hb : b ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b)) (a : M) :
    D (x - a) = (x - a) * (D b / b) + (a₀ - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
  by_cases hu : a₀ - a = 0
  · obtain rfl : a = a₀ := (sub_eq_zero.1 hu).symm
    rw [map_sub, hx]
    ring
  · have h1 : D ((a₀ - a) / b) = (b * D (a₀ - a) - (a₀ - a) * D b) / b ^ 2 := by
      rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [map_sub D x a, hx, h1, map_sub D a₀ a]
    field_simp
    ring

theorem valuationStrictBound_41 (strict : Prop) (D : Derivation ℚ M M) (hb : b ≠ 0)
    (hx : D x = D a₀ + (x - a₀) * (D b / b)) {a : M} (hxa : x - a ≠ 0)
    (valuationAlgebraMap_5 : O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : ValuationStrictCondition O strict D ((a₀ - a) / b))
    (hValuationIff : O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1) :
    O.valuation (D (x - a) / (x - a) - D (valuationInProof_42 O x a₀ b a) / valuationInProof_42 O x a₀ b a) ≤ 1 ∧
      (strict → O.valuation
        (D (x - a) / (x - a) - D (valuationInProof_42 O x a₀ b a) / valuationInProof_42 O x a₀ b a) < 1) := by
  have key : D (x - a) / (x - a) =
      D b / b + (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
    rw [subEqAdd_13 D hb hx a, add_div, mul_div_cancel_left₀ _ hxa]
    ring
  have hr := hbound.1
  unfold valuationInProof_42
  split_ifs with hfarImpl
  · have hu : a₀ - a ≠ 0 := by
      intro h
      rw [h, map_zero] at hfarImpl
      exact not_lt_zero hfarImpl
    have hw : D (a₀ - a) / (a₀ - a) = D b / b + D ((a₀ - a) / b) / ((a₀ - a) / b) := by
      rw [subIdentity_159 D hu hb]
      ring
    have h1 : (a₀ - a) / (x - a) - 1 = -((x - a₀) / (x - a)) := by
      field_simp
      ring
    have he : D (x - a) / (x - a) - D (a₀ - a) / (a₀ - a) =
        -((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key, hw]
      linear_combination (D ((a₀ - a) / b) / ((a₀ - a) / b)) * h1
    have finsuppSingle_53 : O.valuation ((x - a₀) / (x - a)) < 1 :=
      valuationLtOne_151 (by rw [valuationIdentity_92 hfarImpl]; exact hfarImpl)
    have hlt : O.valuation (-((x - a₀) / (x - a)) * (D ((a₀ - a) / b) / ((a₀ - a) / b))) < 1 := by
      rw [map_mul, Valuation.map_neg]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) finsuppSingle_53
    rw [he]
    exact ⟨hlt.le, fun _ => hlt⟩
  · have he : D (x - a) / (x - a) - D b / b =
        (a₀ - a) / (x - a) * (D ((a₀ - a) / b) / ((a₀ - a) / b)) := by
      rw [key]
      ring
    have hle : O.valuation (a₀ - a) ≤ O.valuation (x - a₀) := not_lt.1 hfarImpl
    have hint : O.valuation ((a₀ - a) / (x - a)) ≤ 1 := valuationLeOne_48 hxa (hle.trans valuationAlgebraMap_5)
    rw [he, map_mul]
    refine ⟨mul_le_one' hint hr, fun hs => ?_⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact lt_of_le_of_lt (mul_le_of_le_one_right' hr) (valuationLtOne_151 (hlt.trans_le valuationAlgebraMap_5))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left' hint) (hbound.2 hs (hValuationIff heq))

theorem strictProd (strict : Prop) (D : Derivation ℚ M M) {c : M} {P Q : Multiset M}
    (hb : b ≠ 0) (hc : c ≠ 0) (hx : D x = D a₀ + (x - a₀) * (D b / b))
    (hxa : ∀ a ∈ P + Q, x - a ≠ 0) (valuationAlgebraMap_5 : ∀ a ∈ P + Q, O.valuation (x - a₀) ≤ O.valuation (x - a))
    (hbound : ∀ a ∈ P + Q, ValuationStrictCondition O strict D ((a₀ - a) / b))
    (hValuationIff : ∀ a ∈ P + Q, O.valuation (a₀ - a) = O.valuation (x - a₀) → O.valuation ((a₀ - a) / b) = 1)
    (hvalImpl : O.valuation (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) = 1 →
      O.valuation (c * (P.map (valuationInProof_42 O x a₀ b)).prod / (Q.map (valuationInProof_42 O x a₀ b)).prod) = 1)
    (hcomp : ValuationStrictCondition O strict D
      (c * (P.map (valuationInProof_42 O x a₀ b)).prod / (Q.map (valuationInProof_42 O x a₀ b)).prod)) :
    ValuationStrictCondition O strict D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) := by
  have hP : ∀ a ∈ P, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inl ha)
  have hQ : ∀ a ∈ Q, a ∈ P + Q := fun a ha => Multiset.mem_add.2 (Or.inr ha)
  have hw0 : ∀ a ∈ P + Q, valuationInProof_42 O x a₀ b a ≠ 0 := fun a _ => valuationNeZero_3 hb a
  have hprodImpl : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → (s.map f).prod ≠ 0 := by
    intro f s hs h
    obtain ⟨a, ha, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
    exact hs a ha h0
  have hmem : ∀ (f : M → M) (s : Multiset M), (∀ a ∈ s, f a ≠ 0) → ∀ y ∈ s.map f, y ≠ 0 := by
    intro f s hs y hy
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hs a ha
  have hsplit : ∀ f : M → M, (∀ a ∈ P + Q, f a ≠ 0) →
      D (c * (P.map f).prod / (Q.map f).prod) / (c * (P.map f).prod / (Q.map f).prod) =
        D c / c + (P.map fun a => D (f a) / f a).sum - (Q.map fun a => D (f a) / f a).sum := by
    intro f hf
    have hfP : ∀ a ∈ P, f a ≠ 0 := fun a ha => hf a (hP a ha)
    have hfQImpl : ∀ a ∈ Q, f a ≠ 0 := fun a ha => hf a (hQ a ha)
    rw [subIdentity_159 D (mul_ne_zero hc (hprodImpl f P hfP)) (hprodImpl f Q hfQImpl), mulEqAdd_117 D hc (hprodImpl f P hfP),
      prodEqSum_37 D _ (hmem f P hfP), prodEqSum_37 D _ (hmem f Q hfQImpl), Multiset.map_map, Multiset.map_map]
    rfl
  have hdiff : D (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) / (c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod) =
      D (c * (P.map (valuationInProof_42 O x a₀ b)).prod / (Q.map (valuationInProof_42 O x a₀ b)).prod) /
          (c * (P.map (valuationInProof_42 O x a₀ b)).prod / (Q.map (valuationInProof_42 O x a₀ b)).prod) +
        ((P.map fun a => D (x - a) / (x - a) - D (valuationInProof_42 O x a₀ b a) / valuationInProof_42 O x a₀ b a).sum -
          (Q.map fun a => D (x - a) / (x - a) - D (valuationInProof_42 O x a₀ b a) / valuationInProof_42 O x a₀ b a).sum) := by
    rw [hsplit (fun a => x - a) hxa, hsplit (valuationInProof_42 O x a₀ b) hw0, Multiset.sum_map_sub, Multiset.sum_map_sub]
    ring
  have hErrBound := fun a (ha : a ∈ P + Q) =>
    valuationStrictBound_41 strict D hb hx (hxa a ha) (valuationAlgebraMap_5 a ha) (hbound a ha) (hValuationIff a ha)
  refine ⟨?_, fun hs hvImpl => ?_⟩
  · rw [hdiff]
    exact Valuation.map_add_le _ hcomp.1 (Valuation.map_sub_le _
      (valuationLeOne_67 P _ fun a ha => (hErrBound a (hP a ha)).1)
      (valuationLeOne_67 Q _ fun a ha => (hErrBound a (hQ a ha)).1))
  · rw [hdiff]
    exact Valuation.map_add_lt _ (hcomp.2 hs (hvalImpl hvImpl)) (Valuation.map_sub_lt _
      (valuationLtOne_174 P _ fun a ha => (hErrBound a (hP a ha)).2 hs)
      (valuationLtOne_174 Q _ fun a ha => (hErrBound a (hQ a ha)).2 hs))

end IntermediateFieldAlgebraicCondition

end Comparison

variable [CharZero M]

theorem yEqOne {Γ : Type*} [CommGroupWithZero Γ] {y δ : Γ} {n m : ℕ} (hδ : δ ≠ 0)
    (h : y * δ ^ n = δ ^ m) (hNeInProof : ∀ k : ℕ, 0 < k → δ ^ k ≠ y ∧ δ ^ k ≠ y⁻¹) : y = 1 := by
  rcases le_or_gt n m with hnm | hnm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [pow_add, mul_comm (δ ^ n)] at h
    have hy : y = δ ^ k := mul_right_cancel₀ (pow_ne_zero n hδ) h
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hy, hk, pow_zero]
    · exact absurd hy.symm (hNeInProof k hk).1
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hnm
    have h' : y * δ ^ (k + 1) * δ ^ m = 1 * δ ^ m := by
      rw [one_mul, mul_assoc, ← pow_add]
      convert h using 3
      omega
    have h1 : y * δ ^ (k + 1) = 1 := mul_right_cancel₀ (pow_ne_zero m hδ) h'
    exact absurd (eq_inv_of_mul_eq_one_right h1) (hNeInProof (k + 1) k.succ_pos).2

theorem valuationIdentity_229 (O : ValuationSubring M) (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {h : M}
    (hh : h ∈ K₀) {γ : O.ValueGroup} {k : ℕ} (hk : 0 < k) (hvImpl : O.valuation h = γ ^ k) :
    ∃ w ∈ K₀, O.valuation w = γ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨h, hh⟩ : K₀) hk
  refine ⟨z, z.2, ?_⟩
  have hz' : (z : M) ^ k = h := by simpa using congrArg (fun t : K₀ => (t : M)) hz
  have : O.valuation (z : M) ^ k = γ ^ k := by rw [← map_pow, hz', hvImpl]
  exact (pow_left_inj₀ zero_le zero_le hk.ne').1 this

theorem addEqProd_2 (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] (x : M) {g : M}
    (hg : g ∈ K₀ ⊔ IntermediateField.adjoin ℚ {x}) :
    ∃ (c : M) (P Q : Multiset M), c ∈ K₀ ∧ (∀ a ∈ P + Q, a ∈ K₀) ∧
      g = c * (P.map (x - ·)).prod / (Q.map (x - ·)).prod := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_simple_iff] at hg
  obtain ⟨r, s, rfl⟩ := hg
  have key : ∀ p : K₀[X],
      aeval x p = (p.leadingCoeff : M) * ((p.roots.map fun a : K₀ => (a : M)).map (x - ·)).prod := by
    intro p
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp [map_multiset_prod, Multiset.map_map]
  refine ⟨(r.leadingCoeff : M) / s.leadingCoeff, r.roots.map fun a : K₀ => (a : M),
    s.roots.map fun a : K₀ => (a : M), div_mem r.leadingCoeff.2 s.leadingCoeff.2, ?_, ?_⟩
  · intro a ha
    rcases Multiset.mem_add.1 ha with ha | ha <;>
    · obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 ha
      exact y.2
  · rw [key r, key s]
    ring

theorem fMemW (K₀ : IntermediateField ℚ M) [IsAlgClosed K₀] {x : M} (h : IsAlgebraic K₀ x) :
    x ∈ K₀ := by
  have h1 := IsAlgClosed.degree_eq_one_of_irreducible K₀ (minpoly.irreducible h.isIntegral)
  obtain ⟨y, hy⟩ := minpoly.natDegree_eq_one_iff.1 (natDegree_eq_of_degree_eq_some h1)
  rw [← hy]
  exact y.2

theorem oneIdentity_46 (dual : CharZeroIntermediateFieldCondition_5) (K₀ : IntermediateField ℚ M) {x : M}
    (hx : Transcendental K₀ x) : ∃ E : Derivation ℚ M M, (∀ y ∈ K₀, E y = 0) ∧ E x = 1 := by
  have hind : AlgebraicIndepOn K₀ id ({x} : Set M) :=
    (algebraicIndependent_singleton_iff (⟨x, rfl⟩ : ({x} : Set M))).2 hx
  obtain ⟨t, hxt, ht⟩ := exists_isTranscendenceBasis_superset hind
  classical
  obtain ⟨E, hE0, hE1⟩ := dual M K₀ t ((↑) : t → M) ht
  refine ⟨E ⟨x, hxt rfl⟩, hE0 _, ?_⟩
  simpa using hE1 ⟨x, hxt rfl⟩ ⟨x, hxt rfl⟩

end MatrixTranslateIsSymmPhaseCases

open MatrixTranslateIsSymmPhaseCases

theorem dualIntermediateField : ArithmeticCondition_382 := by
  intro dual M _ _ O K₀ hK₀ x
  by_cases hxK : x ∈ K₀
  · have hsup : K₀ ⊔ IntermediateField.adjoin ℚ {x} = K₀ :=
      sup_eq_left.2 (IntermediateField.adjoin_simple_le_iff.2 hxK)
    intro Ξ powerSeriesCoeff_13
    exact ⟨Ξ, fun g hg => hsup ▸ powerSeriesCoeff_13 g hg, fun strict D hD => ⟨D, fun _ _ => rfl, hD⟩⟩
  classical
  have htrImpl : Transcendental K₀ x := fun h => hxK (fMemW K₀ h)
  obtain ⟨E, hE0, hE1⟩ := oneIdentity_46 dual K₀ htrImpl
  have hxa : ∀ a ∈ K₀, x - a ≠ 0 := fun a ha h => hxK (sub_eq_zero.1 h ▸ ha)
  intro Ξ powerSeriesCoeff_13
  choose c P Q hcKImpl hPQ hfac using fun g : Ξ => addEqProd_2 K₀ x (powerSeriesCoeff_13 g g.2)
  let A : Finset M := insert 0 (Ξ.attach.biUnion fun g => (P g + Q g).toFinset)
  have hA : ∀ a ∈ A, a ∈ K₀ := by
    intro a ha
    rcases Finset.mem_insert.1 ha with rfl | ha
    · exact zero_mem _
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 ha
      exact hPQ g a (Multiset.mem_toFinset.1 hg)
  have hAddIdentity_206 : ∀ (g : Ξ), ∀ a ∈ P g + Q g, a ∈ A := fun g a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, Finset.mem_attach _ _, Multiset.mem_toFinset.2 ha⟩)
  obtain ⟨a₀, hExistsMinImageValuation, ha₀⟩ := A.exists_min_image (fun a => O.valuation (x - a)) ⟨0, Finset.mem_insert_self _ _⟩
  have hδ : x - a₀ ≠ 0 := hxa a₀ (hA a₀ hExistsMinImageValuation)
  have hOneLeMul_7 : O.valuation (x - a₀) ≠ 0 := (Valuation.ne_zero_iff _).2 hδ
  obtain ⟨b, hValueEqZero_18, hb0Impl, hnoneInProof_2⟩ : ∃ b ∈ K₀, b ≠ 0 ∧ (O.valuation b = O.valuation (x - a₀) ∨
      (b = 1 ∧ ∀ h ∈ K₀, O.valuation h ≠ O.valuation (x - a₀))) := by
    by_cases hex : ∃ h ∈ K₀, O.valuation h = O.valuation (x - a₀)
    · obtain ⟨h, hK, hvImpl⟩ := hex
      refine ⟨h, hK, fun h0 => ?_, Or.inl hvImpl⟩
      rw [h0, map_zero] at hvImpl
      exact hOneLeMul_7 hvImpl.symm
    · simp only [not_exists, not_and] at hex
      exact ⟨1, one_mem _, one_ne_zero, Or.inr ⟨rfl, hex⟩⟩
  have hwK : ∀ a ∈ K₀, valuationInProof_42 O x a₀ b a ∈ K₀ := by
    intro a ha
    unfold valuationInProof_42
    split_ifs
    · exact sub_mem (hA a₀ hExistsMinImageValuation) ha
    · exact hValueEqZero_18
  have hValuationEqBy_29 : ∀ s : Multiset M, (∀ a ∈ s, a ∈ K₀) → (s.map (valuationInProof_42 O x a₀ b)).prod ∈ K₀ := by
    intro s hs
    refine multiset_prod_mem _ fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
    exact hwK a (hs a ha)
  have hProd : ∀ g : Ξ, c g * ((P g).map (valuationInProof_42 O x a₀ b)).prod /
      ((Q g).map (valuationInProof_42 O x a₀ b)).prod ∈ K₀ := fun g =>
    div_mem (mul_mem (hcKImpl g) (hValuationEqBy_29 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inl ha))))
      (hValuationEqBy_29 _ fun a ha => hPQ g a (Multiset.mem_add.2 (Or.inr ha)))
  let finiteSet_2 : Finset M := A.image (fun a => (a₀ - a) / b) ∪ Ξ.attach.image fun g =>
    c g * ((P g).map (valuationInProof_42 O x a₀ b)).prod / ((Q g).map (valuationInProof_42 O x a₀ b)).prod
  have hInlConditionDistinct : ∀ y ∈ finiteSet_2, y ∈ K₀ := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      exact div_mem (sub_mem (hA a₀ hExistsMinImageValuation) (hA a ha)) hValueEqZero_18
    · obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hy
      exact hProd g
  refine ⟨finiteSet_2, hInlConditionDistinct, fun strict D hD => ?_⟩
  obtain ⟨D', hOrder_2, hPowEqPowBound_5⟩ : ∃ D' : Derivation ℚ M M, (∀ y ∈ K₀, D' y = D y) ∧
      D' x = D a₀ + (x - a₀) * (D b / b) :=
    ⟨D + (D a₀ + (x - a₀) * (D b / b) - D x) • E, fun y hy => by simp [hE0 y hy], by simp [hE1]⟩
  rw [← hOrder_2 a₀ (hA a₀ hExistsMinImageValuation), ← hOrder_2 b hValueEqZero_18] at hPowEqPowBound_5
  have hbound : ∀ y ∈ finiteSet_2, ValuationStrictCondition O strict D' y := by
    intro y hy
    unfold ValuationStrictCondition
    rw [hOrder_2 y (hInlConditionDistinct y hy)]
    exact hD y hy
  refine ⟨D', hOrder_2, fun g hg => ?_⟩
  by_cases hg0 : g = 0
  · subst hg0
    simp [ValuationStrictCondition]
  have hfg : g = c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod :=
    hfac ⟨g, hg⟩
  have hc0 : c ⟨g, hg⟩ ≠ 0 := by
    intro h
    rw [h, zero_mul, zero_div] at hfg
    exact hg0 hfg
  have valuationAlgebraMap_5 : ∀ a ∈ P ⟨g, hg⟩ + Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => ha₀ a (hAddIdentity_206 _ a ha)
  have hnPImpl : ∀ a ∈ P ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => valuationAlgebraMap_5 a (Multiset.mem_add.2 (Or.inl ha))
  have hNLeQ : ∀ a ∈ Q ⟨g, hg⟩, O.valuation (x - a₀) ≤ O.valuation (x - a) :=
    fun a ha => valuationAlgebraMap_5 a (Multiset.mem_add.2 (Or.inr ha))
  rw [hfg]
  refine strictProd strict D' hb0Impl hc0 hPowEqPowBound_5 (fun a ha => hxa a (hA a (hAddIdentity_206 _ a ha))) valuationAlgebraMap_5
    (fun a ha => hbound _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hAddIdentity_206 _ a ha)))) ?_ ?_
    (hbound _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ _))))
  · intro a ha heq
    rcases hnoneInProof_2 with hvb | ⟨-, hnone⟩
    · rw [map_div₀, heq, hvb, div_self hOneLeMul_7]
    · exact absurd heq (hnone _ (sub_mem (hA a₀ hExistsMinImageValuation) (hA a (hAddIdentity_206 _ a ha))))
  · rcases hnoneInProof_2 with hvb | ⟨rfl, hnone⟩
    · have hvImpl : O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (x - ·)).prod / ((Q ⟨g, hg⟩).map (x - ·)).prod) =
          O.valuation (c ⟨g, hg⟩ * ((P ⟨g, hg⟩).map (valuationInProof_42 O x a₀ b)).prod /
            ((Q ⟨g, hg⟩).map (valuationInProof_42 O x a₀ b)).prod) := by
        rw [map_div₀, map_mul, map_div₀, map_mul, valuationIdentity_86 hvb _ hnPImpl, valuationIdentity_86 hvb _ hNLeQ]
      exact fun h1 => hvImpl ▸ h1
    · intro h1
      obtain ⟨n, hn⟩ := valuationIdentity_248 (b := 1) (map_one _) (P ⟨g, hg⟩) hnPImpl
      obtain ⟨m, hm⟩ := valuationIdentity_248 (b := 1) (map_one _) (Q ⟨g, hg⟩) hNLeQ
      have hWLePow : O.valuation ((Q ⟨g, hg⟩).map (valuationInProof_42 O x a₀ 1)).prod ≠ 0 := by
        refine (Valuation.ne_zero_iff _).2 fun h => ?_
        obtain ⟨a, -, h0⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 h)
        exact valuationNeZero_3 one_ne_zero a h0
      refine yEqOne (n := n) (m := m) hOneLeMul_7 ?_ fun k hk => ⟨fun heq => ?_, fun heq => ?_⟩
      · rw [map_div₀, map_mul, hn, hm, div_eq_one_iff_eq (mul_ne_zero hWLePow (pow_ne_zero _ hOneLeMul_7))] at h1
        rw [map_div₀, map_mul, div_mul_eq_mul_div, div_eq_iff hWLePow, mul_assoc, h1, mul_comm]
      · obtain ⟨w, hwK, hw⟩ := valuationIdentity_229 O K₀ (hProd ⟨g, hg⟩) hk heq.symm
        exact hnone w hwK hw
      · obtain ⟨w, hwK, hw⟩ := valuationIdentity_229 O K₀ (inv_mem (hProd ⟨g, hg⟩)) hk
          (by rw [map_inv₀]; exact heq.symm)
        exact hnone w hwK hw

end Arithmetic.V.SpaceAnalyticAtCondition
