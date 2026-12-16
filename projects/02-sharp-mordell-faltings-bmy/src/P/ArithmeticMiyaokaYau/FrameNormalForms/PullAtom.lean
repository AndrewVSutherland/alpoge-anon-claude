import P.ArithmeticMiyaokaYau.FrameNormalForms.HeightTransfer

noncomputable section

open Filter
open scoped Classical Pointwise

namespace Arithmetic.Parshin.SpecialisationHeights.Inf'SingletonInf'UnivEqCiInfTheory

variable (hS : MaxGenCondition) {K : Type} [Field K] (A : Subfield K)
include hS

theorem valueNonneg_251 (τ : IsCompactContDiffCondition K) (S : Finset K) : 0 ≤ τ.submoduleEqTop S := ((hS K S S).1 τ).1

theorem unionEqMax (τ : IsCompactContDiffCondition K) (S T : Finset K) : τ.submoduleEqTop (S ∪ T) = max (τ.submoduleEqTop S) (τ.submoduleEqTop T) :=
  ((hS K S T).1 τ).2.1

theorem leAntisymmDegBoundEq (τ : IsCompactContDiffCondition K) (a : K) : τ.submoduleEqTop {a} = τ.v (τ.φ a) :=
  ((hS K {a} {a}).1 τ).2.2.2.1 a

theorem mulIdentity_1492 (S T : Finset K) : ∀ᶠ τ in gen K, τ.submoduleEqTop (S * T) = τ.submoduleEqTop S * τ.submoduleEqTop T :=
  (hS K S T).2.mono fun _ h => h.1

theorem valuePos_215 {T : Finset K} (hT : ∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, 0 < τ.submoduleEqTop T :=
  (hS K T T).2.mono fun _ h => h.2.2 hT

theorem valueEqZero_1481 {T : Finset K} (hT : ¬∃ t ∈ T, t ≠ 0) : ∀ᶠ τ in gen K, τ.submoduleEqTop T = 0 :=
  (hS K T T).2.mono fun τ h => le_antisymm (not_lt.1 fun h' => hT (h.2.1 h')) (valueNonneg_251 hS τ T)

omit hS in
theorem mulSubsetA {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S * T : Finset K) : Set K) ⊆ A := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (Finset.mem_coe.1 hx)
  exact A.mul_mem (hS' ha) (hT hb)

omit hS in
theorem unionSubsetA {S T : Finset K} (hS' : (S : Set K) ⊆ A) (hT : (T : Set K) ⊆ A) :
    ((S ∪ T : Finset K) : Set K) ⊆ A := by
  rw [Finset.coe_union]
  exact Set.union_subset hS' hT

omit hS in
theorem tNeZero_7 {T T' : Finset K} (hT : ∃ t ∈ T, t ≠ 0) (hT' : ∃ t ∈ T', t ≠ 0) :
    ∃ t ∈ T * T', t ≠ 0 := by
  obtain ⟨t, ht, h0⟩ := hT
  obtain ⟨t', ht', h0Impl⟩ := hT'
  exact ⟨t * t', Finset.mul_mem_mul ht ht', mul_ne_zero h0 h0Impl⟩

omit hS in
theorem mulDivMulRight {f g : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) (h : ∀ᶠ τ in gen K, f τ = g τ) : ProjectiveVarietiesCondition A g := by
  obtain ⟨S, T, hS', hT, ht, hf⟩ := hf
  exact ⟨S, T, hS', hT, ht, (hf.and h).mono fun τ h => h.2 ▸ h.1⟩

theorem valueNonneg_363 {f : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) : ∀ᶠ τ in gen K, 0 ≤ f τ := by
  obtain ⟨S, T, -, -, -, hf⟩ := hf
  exact hf.mono fun τ h => h ▸ div_nonneg (valueNonneg_251 hS τ S) (valueNonneg_251 hS τ T)

theorem vMemLinearMap : ∀ᶠ τ in gen K, τ.submoduleEqTop {1} = 1 :=
  genGt.one.mono fun τ h => by rw [leAntisymmDegBoundEq hS, h, map_one]

theorem memSingletonSelfOneNeZeroGt (f : ∀ τ : IsCompactContDiffCondition K, τ.k) (hf : AlgImpl A f) : ProjectiveVarietiesCondition A fun τ => τ.v (f τ) := by
  obtain ⟨a, ha, hf⟩ := hf
  refine ⟨{a}, {1}, by simp [ha], by simp, ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [hf, vMemLinearMap hS] with τ h1 h2
  rw [h2, div_one, leAntisymmDegBoundEq hS, h1]

theorem oneIdentity_49 : ProjectiveVarietiesCondition A fun _ => (0 : ℝ) := by
  refine ⟨{0}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [valueEqZero_1481 hS (T := {0}) (by simp)] with τ h
  rw [h, zero_div]

theorem cardBound_68 : ProjectiveVarietiesCondition A fun _ => (1 : ℝ) := by
  refine ⟨{1}, {1}, by simp, by simp,
    ⟨1, Finset.mem_singleton_self _, one_ne_zero⟩, ?_⟩
  filter_upwards [vMemLinearMap hS] with τ h
  rw [h, div_one]

theorem mulGt_27 {f g : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) (hg : ProjectiveVarietiesCondition A g) : ProjectiveVarietiesCondition A fun τ => f τ * g τ := by
  obtain ⟨S, T, hSA, sumCondition_5, ht, hf⟩ := hf
  obtain ⟨S', T', hAdjoinLeIdentity, hPowEqBy_138, ht', hg⟩ := hg
  refine ⟨S * S', T * T', mulSubsetA A hSA hAdjoinLeIdentity, mulSubsetA A sumCondition_5 hPowEqBy_138, tNeZero_7 ht ht', ?_⟩
  filter_upwards [hf, hg, mulIdentity_1492 hS S S', mulIdentity_1492 hS T T'] with τ h1 h2 h3 h4
  rw [h1, h2, h3, h4, div_mul_div_comm]

theorem maxGt_6 {f : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) : ProjectiveVarietiesCondition A fun τ => (f τ)⁻¹ := by
  obtain ⟨S, T, hSA, sumCondition_5, ht, hf'⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · exact ⟨T, S, sumCondition_5, hSA, hs, hf'.mono fun τ h => by show (f τ)⁻¹ = _; rw [h, inv_div]⟩
  · refine mulDivMulRight A (oneIdentity_49 hS A) ?_
    filter_upwards [hf', valueEqZero_1481 hS hs] with τ h1 h2
    rw [h1, h2, zero_div, inv_zero]

theorem maxGt_5 {f g : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) (hg : ProjectiveVarietiesCondition A g) :
    ProjectiveVarietiesCondition A fun τ => max (f τ) (g τ) := by
  obtain ⟨S, T, hSA, sumCondition_5, ht, hf⟩ := hf
  obtain ⟨S', T', hAdjoinLeIdentity, hPowEqBy_138, ht', hg⟩ := hg
  refine ⟨S * T' ∪ S' * T, T * T', unionSubsetA A (mulSubsetA A hSA hPowEqBy_138) (mulSubsetA A hAdjoinLeIdentity sumCondition_5),
    mulSubsetA A sumCondition_5 hPowEqBy_138, tNeZero_7 ht ht', ?_⟩
  filter_upwards [hf, hg, mulIdentity_1492 hS S T', mulIdentity_1492 hS S' T, mulIdentity_1492 hS T T',
    valuePos_215 hS ht, valuePos_215 hS ht'] with τ h1 h2 h3 h4 h5 hb hd
  rw [h1, h2, unionEqMax hS, h3, h4, h5, ← max_div_div_right (mul_pos hb hd).le,
    mul_div_mul_right _ _ hd.ne', mul_comm (τ.submoduleEqTop T) (τ.submoduleEqTop T'), mul_div_mul_right _ _ hb.ne']

omit hS in
theorem minEqMax_2 {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : min a b = (max a⁻¹ b⁻¹)⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_left (inv_anti₀ ha h), inv_inv]
  · rw [min_eq_right h, max_eq_right (inv_anti₀ hb h), inv_inv]

theorem minGt_5 {f g : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) (hg : ProjectiveVarietiesCondition A g) :
    ProjectiveVarietiesCondition A fun τ => min (f τ) (g τ) := by
  obtain ⟨S, T, hSA, sumCondition_5, ht, hf'⟩ := id hf
  obtain ⟨S', T', hAdjoinLeIdentity, hPowEqBy_138, ht', hg'⟩ := id hg
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · by_cases hs' : ∃ s ∈ S', s ≠ 0
    · refine mulDivMulRight A (maxGt_6 hS A (maxGt_5 hS A (maxGt_6 hS A hf) (maxGt_6 hS A hg))) ?_
      filter_upwards [hf', hg', valuePos_215 hS hs, valuePos_215 hS hs', valuePos_215 hS ht,
        valuePos_215 hS ht'] with τ h1 h2 p1 p2 p3Impl primrecGtPair
      rw [minEqMax_2 (h1 ▸ div_pos p1 p3Impl) (h2 ▸ div_pos p2 primrecGtPair)]
    · refine mulDivMulRight A (oneIdentity_49 hS A) ?_
      filter_upwards [hg', valueEqZero_1481 hS hs', valueNonneg_363 hS A hf] with τ h1 h2 h3
      rw [h1, h2, zero_div, min_eq_right h3]
  · refine mulDivMulRight A (oneIdentity_49 hS A) ?_
    filter_upwards [hf', valueEqZero_1481 hS hs, valueNonneg_363 hS A hg] with τ h1 h2 h3
    rw [h1, h2, zero_div, min_eq_left h3]

theorem powGt_97 {f : IsCompactContDiffCondition K → ℝ} (hf : ProjectiveVarietiesCondition A f) (n : ℕ) : ProjectiveVarietiesCondition A fun τ => f τ ^ n := by
  induction n with
  | zero => exact mulDivMulRight A (cardBound_68 hS A) (Eventually.of_forall fun τ => (pow_zero _).symm)
  | succ n ih => exact mulDivMulRight A (mulGt_27 hS A ih hf) (Eventually.of_forall fun τ => (pow_succ _ _).symm)

theorem sumProd_2 (ι : Type) (s : Finset ι) (f : ι → IsCompactContDiffCondition K → ℝ) (hf : ∀ i ∈ s, ProjectiveVarietiesCondition A (f i)) :
    ProjectiveVarietiesCondition A fun τ => ∏ i ∈ s, f i τ := by
  induction s using Finset.induction_on with
  | empty => exact mulDivMulRight A (cardBound_68 hS A) (Eventually.of_forall fun τ => Finset.prod_empty.symm)
  | insert a s ha ih =>
    refine mulDivMulRight A (mulGt_27 hS A (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))) ?_
    exact Eventually.of_forall fun τ => by rw [Finset.prod_insert ha]

theorem ofFiniteGt (ι : Type) [Finite ι] (f : ι → IsCompactContDiffCondition K → ℝ) (hf : ∀ i, ProjectiveVarietiesCondition A (f i)) :
    ProjectiveVarietiesCondition A fun τ => ⨆ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact mulDivMulRight A (oneIdentity_49 hS A) (Eventually.of_forall fun τ => (Real.iSup_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), ProjectiveVarietiesCondition A fun τ => s.sup' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact mulDivMulRight A (hf a) (Eventually.of_forall fun τ => (Finset.sup'_singleton _).symm)
      | cons a s ha hs ih =>
        refine mulDivMulRight A (maxGt_5 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.sup'_cons hs]
    exact mulDivMulRight A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.sup'_univ_eq_ciSup _)

theorem ofFiniteSumProdGt (ι : Type) [Finite ι] (f : ι → IsCompactContDiffCondition K → ℝ) (hf : ∀ i, ProjectiveVarietiesCondition A (f i)) :
    ProjectiveVarietiesCondition A fun τ => ⨅ i, f i τ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact mulDivMulRight A (oneIdentity_49 hS A) (Eventually.of_forall fun τ => (Real.iInf_of_isEmpty _).symm)
  · have : Fintype ι := Fintype.ofFinite ι
    have key : ∀ (s : Finset ι) (hs : s.Nonempty), ProjectiveVarietiesCondition A fun τ => s.inf' hs fun i => f i τ := by
      intro s hs
      induction hs using Finset.Nonempty.cons_induction with
      | singleton a => exact mulDivMulRight A (hf a) (Eventually.of_forall fun τ => (Finset.inf'_singleton _).symm)
      | cons a s ha hs ih =>
        refine mulDivMulRight A (minGt_5 hS A (hf a) ih) (Eventually.of_forall fun τ => ?_)
        rw [Finset.inf'_cons hs]
    exact mulDivMulRight A (key Finset.univ Finset.univ_nonempty)
      (Eventually.of_forall fun τ => Finset.inf'_univ_eq_ciInf _)

end Arithmetic.Parshin.SpecialisationHeights.Inf'SingletonInf'UnivEqCiInfTheory

namespace Arithmetic.Parshin.SpecialisationHeights

open Inf'SingletonInf'UnivEqCiInfTheory in
theorem pullAtom : ArithmeticEffectiveFormCondition_6 := fun hS _ _ A =>
  { congr := fun _ _ hf h => mulDivMulRight A hf h
    atom := memSingletonSelfOneNeZeroGt hS A
    zero := oneIdentity_49 hS A
    one := cardBound_68 hS A
    mul := fun _ _ => mulGt_27 hS A
    inv := fun _ => maxGt_6 hS A
    pow := fun _ n hf => powGt_97 hS A hf n
    max := fun _ _ => maxGt_5 hS A
    min := fun _ _ => minGt_5 hS A
    prod := sumProd_2 hS A
    sup := ofFiniteGt hS A
    inf := ofFiniteSumProdGt hS A }

end Arithmetic.Parshin.SpecialisationHeights
