module
public import P.DiophantineApplications.RationalDistanceSets.FiniteDimensional

@[expose] public section

noncomputable section
namespace Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
open Polynomial IntermediateField Module Finset

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem isIntegralAdjoin_19 {u x : K} (hx : x ∈ Algebra.adjoin k {u}) :
    IsIntegral (Algebra.adjoin k {u}) x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin k {u}))

theorem isIntegralGtAlgebraMap (u : K) (p : k[X]) : IsIntegral (Algebra.adjoin k {u}) (aeval u p) :=
  isIntegralAdjoin_19 (aeval_mem_adjoin_singleton k u)

theorem aevalMembership_15 (t : K) (p : k[X]) : aeval t p ∈ k⟮t⟯ :=
  algebra_adjoin_le_adjoin k {t} (aeval_mem_adjoin_singleton k t)

open Classical in
def isIntegralAdjoin_3 (k : Type) [Field k] [Algebra k K] (t f : K) : ℕ :=
  if h : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) then Nat.find h else 0

theorem isIntegralAdjoin_26 {t f : K} {D E : ℕ}
    (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) (hDE : D ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ E) := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hDE
  rw [pow_add, ← mul_assoc]
  exact h.mul (isIntegralAdjoin_19
    (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton k _) e))

open Classical in
theorem dBound_5 {t f : K} {D : ℕ} (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D)) :
    isIntegralAdjoin_3 k t f ≤ D := by
  classical
  have hex : ∃ D : ℕ, IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) := ⟨D, h⟩
  unfold isIntegralAdjoin_3
  simp only [hex, ↓reduceDIte]
  exact Nat.find_min' hex h

open Classical in
theorem isIntegralAdjoin_22 {t f : K} (ht : t ≠ 0) (hf : IsIntegral (Algebra.adjoin k {t}) f) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ isIntegralAdjoin_3 k t f) := by
  classical
  have hex := existsIsIntegralAdjoin ht hf
  unfold isIntegralAdjoin_3
  simp only [hex, ↓reduceDIte]
  exact Nat.find_spec hex

theorem isIntegralIff_10 {t f : K} (ht : t ≠ 0)
    (hf : IsIntegral (Algebra.adjoin k {t}) f) {D : ℕ} :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t⁻¹ ^ D) ↔ isIntegralAdjoin_3 k t f ≤ D :=
  ⟨dBound_5, isIntegralAdjoin_26 (isIntegralAdjoin_22 ht hf)⟩

theorem fEqZero_15 (hK : ∀ x : K, IsAlgebraic k x → ∃ c : k, algebraMap k K c = x)
    {t f : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K]
    (hf : IsIntegral (Algebra.adjoin k {t}) f) (h : IsIntegral (Algebra.adjoin k {t⁻¹}) (f * t)) :
    f = 0 := by
  have ht0Impl := valueNeZero_28 ht
  have hB : IsIntegral (Algebra.adjoin k {t⁻¹}) f := by
    have hft : f = f * t * t⁻¹ := by field_simp
    rw [hft]
    exact h.mul (isIntegralAdjoin_19 (Algebra.self_mem_adjoin_singleton k _))
  obtain ⟨c, rfl⟩ := hK f (isAlgebraicInProof_35 ht hf hB)
  by_contra hc
  have hc' : c ≠ 0 := fun h0 => hc (by simp [h0])
  apply ht
  have htBImpl : IsIntegral (Algebra.adjoin k {t⁻¹}) t := by
    have hprodImpl := (isIntegralAdjoin_19
      (Subalgebra.algebraMap_mem (Algebra.adjoin k {t⁻¹}) c⁻¹)).mul h
    rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc', map_one, one_mul] at hprodImpl
  exact isAlgebraicInProof_35 ht
    (isIntegralAdjoin_19 (Algebra.self_mem_adjoin_singleton k t)) htBImpl

variable {ι : Type} [Fintype ι]

structure SubringFormLatticeActionData (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop where
  integral : ∀ l, IsIntegral (Algebra.adjoin k {t}) (ω l)
  genInProof : ∀ f : K, IsIntegral (Algebra.adjoin k {t}) f →
    ∃ c : ι → k[X], f = ∑ l, aeval t (c l) * ω l

theorem mulIdentity_751 (t : K) (a : k⟮t⟯) (v : K) : a • v = (a : K) * v := rfl

theorem SubringFormLatticeActionData.linearIndependentGtPow {t : K} [FiniteDimensional k⟮t⟯ K] {ω : ι → K}
    (hω : SubringFormLatticeActionData k t ω) (hcard : Fintype.card ι = finrank k⟮t⟯ K) :
    LinearIndependent k⟮t⟯ ω := by
  refine linearIndependent_of_top_le_span_of_card_eq_finrank (fun x _ => ?_) hcard
  have hx : IsAlgebraic (Algebra.adjoin k {t}) x := by
    have : Algebra.IsAlgebraic k⟮t⟯ K := Algebra.IsAlgebraic.of_finite _ _
    open scoped IntermediateField.algebraAdjoinAdjoin in
    have := Algebra.IsAlgebraic.trans (Algebra.adjoin k {t}) k⟮t⟯ K
    exact Algebra.IsAlgebraic.isAlgebraic x
  obtain ⟨y, hy0, hy⟩ := hx.exists_integral_multiple
  obtain ⟨c, hc⟩ := hω.genInProof _ hy
  have hIsIntegralIdentity : (y : K) ≠ 0 := fun h => hy0 (Subtype.ext h)
  have nonnegativeGt : (y : K) ∈ k⟮t⟯ := algebra_adjoin_le_adjoin k {t} y.2
  have hxe : x = ∑ l, (⟨(y : K)⁻¹ * aeval t (c l),
      mul_mem (inv_mem nonnegativeGt) (aevalMembership_15 t _)⟩ : k⟮t⟯) • ω l := by
    simp only [mulIdentity_751, mul_assoc, ← Finset.mul_sum, ← hc]
    rw [Algebra.smul_def]
    field_simp
    rfl
  rw [hxe]
  exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem cIdentity_62 {t : K} (ht : Transcendental k t) {ω : ι → K}
    (hli : LinearIndependent k⟮t⟯ ω) {c c' : ι → k[X]}
    (h : ∑ l, aeval t (c l) * ω l = ∑ l, aeval t (c' l) * ω l) : c = c' := by
  have h0 := Fintype.linearIndependent_iff.1 hli
    (fun l => (⟨aeval t (c l - c' l), aevalMembership_15 t _⟩ : k⟮t⟯)) (by
      simp only [mulIdentity_751, map_sub, sub_mul, Finset.sum_sub_distrib, h, sub_self])
  funext l
  have hl := congrArg Subtype.val (h0 l)
  simp only [ZeroMemClass.coe_zero] at hl
  rw [← sub_eq_zero]
  exact (transcendental_iff_injective.1 ht) (by rw [hl, map_zero])

theorem SubringFormLatticeActionData.algebraicNumbers_2 {t : K} {ω : ι → K} (hω : SubringFormLatticeActionData k t ω) (e : ι ≃ ι) :
    SubringFormLatticeActionData k t (ω ∘ e) where
  integral l := hω.integral (e l)
  genInProof f hf := by
    obtain ⟨c, hc⟩ := hω.genInProof f hf
    refine ⟨c ∘ e, ?_⟩
    rw [hc]
    exact (e.sum_comp fun l => aeval t (c l) * ω l).symm

theorem SubringFormLatticeActionData.updateMemUniv [DecidableEq ι] {t : K} {ω : ι → K} (hω : SubringFormLatticeActionData k t ω)
    (analyticAtInProof : ι) {a : k} (ha : a ≠ 0) (q : ι → k[X]) :
    SubringFormLatticeActionData k t (Function.update ω analyticAtInProof
      (algebraMap k K a * ω analyticAtInProof + ∑ l ∈ univ.erase analyticAtInProof, aeval t (q l) * ω l)) where
  integral l := by
    rcases eq_or_ne l analyticAtInProof with rfl | hl
    · rw [Function.update_self]
      refine ((isIntegralAdjoin_19 (Subalgebra.algebraMap_mem _ a)).mul
        (hω.integral _)).add (IsIntegral.sum _ fun l _ => ?_)
      exact (isIntegralGtAlgebraMap t _).mul (hω.integral l)
    · rw [Function.update_of_ne hl]
      exact hω.integral l
  genInProof f hf := by
    obtain ⟨c, hc⟩ := hω.genInProof f hf
    let c0 : k[X] := C a⁻¹ * c analyticAtInProof
    refine ⟨Function.update (fun l => c l - c0 * q l) analyticAtInProof c0, ?_⟩
    rw [hc, ← Finset.add_sum_erase _ _ (mem_univ analyticAtInProof), ← Finset.add_sum_erase _ _ (mem_univ analyticAtInProof)]
    simp only [Function.update_self]
    have hsum : ∑ x ∈ univ.erase analyticAtInProof, aeval t (Function.update (fun l => c l - c0 * q l) analyticAtInProof c0 x) *
        Function.update ω analyticAtInProof (algebraMap k K a * ω analyticAtInProof + ∑ l ∈ univ.erase analyticAtInProof, aeval t (q l) * ω l) x
        = ∑ x ∈ univ.erase analyticAtInProof, (aeval t (c x) * ω x - aeval t c0 * (aeval t (q x) * ω x)) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx0 := Finset.ne_of_mem_erase hx
      rw [Function.update_of_ne hx0, Function.update_of_ne hx0, map_sub, map_mul]
      ring
    rw [hsum, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hc0 : aeval t c0 * algebraMap k K a = aeval t (c analyticAtInProof) := by
      change aeval t (C a⁻¹ * c analyticAtInProof) * _ = _
      rw [map_mul, aeval_C, mul_comm (algebraMap k K a⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ ha,
        map_one, mul_one]
    linear_combination -(ω analyticAtInProof) * hc0

theorem SubringFormLatticeActionData.mvPolynomialDvdAeval {t : K} {ω : ι → K} (hω : SubringFormLatticeActionData k t ω) (j : ι)
    (r : ι → k[X]) (hr : r j = 0) :
    SubringFormLatticeActionData k t (fun l => ω l + aeval t (r l) * ω j) where
  integral l := (hω.integral l).add ((isIntegralGtAlgebraMap t _).mul (hω.integral j))
  genInProof f hf := by
    classical
    obtain ⟨c, hc⟩ := hω.genInProof f hf
    refine ⟨Function.update c j (c j - ∑ l, c l * r l), ?_⟩
    have h1 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * aeval t (r l) =
        aeval t (c l) * aeval t (r l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [hr]
      · rw [Function.update_of_ne hl]
    have h2 : ∀ l, aeval t (Function.update c j (c j - ∑ l, c l * r l) l) * ω l =
        aeval t (c l) * ω l - (if l = j then aeval t (∑ l, c l * r l) * ω j else 0) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simp [map_sub, sub_mul]
      · simp [hl]
    simp only [mul_add, Finset.sum_add_distrib, h2, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      mem_univ, ite_true, ← mul_assoc, h1, ← Finset.sum_mul, map_sum, map_mul, hc]
    ring

theorem isIntegralAdjoin_14 {t w : K} (ht : t ≠ 0)
    (hw : IsIntegral (Algebra.adjoin k {t}) w) {p : k[X]} {E : ℕ}
    (h : p.natDegree + isIntegralAdjoin_3 k t w ≤ E) :
    IsIntegral (Algebra.adjoin k {t⁻¹}) (aeval t p * w * t⁻¹ ^ E) := by
  obtain ⟨E', rfl⟩ : ∃ E', E = E' + isIntegralAdjoin_3 k t w := ⟨E - isIntegralAdjoin_3 k t w, by omega⟩
  have hEImpl : p.natDegree ≤ E' := by omega
  have hsplit : aeval t p * w * t⁻¹ ^ (E' + isIntegralAdjoin_3 k t w) =
      aeval t p * t⁻¹ ^ E' * (w * t⁻¹ ^ isIntegralAdjoin_3 k t w) := by
    rw [pow_add]
    ring
  rw [hsplit, aevalIdentity_101 ht hEImpl]
  exact (isIntegralGtAlgebraMap _ _).mul (isIntegralAdjoin_22 ht hw)

theorem valueEqZero_384 (t : K) : isIntegralAdjoin_3 k t (1 : K) = 0 :=
  Nat.le_zero.1 (dBound_5 (D := 0) (by simpa using isIntegral_one))

def CorollariesCurvesCondition_5 (k : Type) [Field k] [Algebra k K] (t : K) (ω : ι → K) : Prop :=
  SubringFormLatticeActionData k t ω ∧ ∀ ω' : ι → K, SubringFormLatticeActionData k t ω' →
    ∑ l, isIntegralAdjoin_3 k t (ω l) ≤ ∑ l, isIntegralAdjoin_3 k t (ω' l)

theorem existsFindSpecFindMin {t : K} (h : ∃ ω : ι → K, SubringFormLatticeActionData k t ω) :
    ∃ ω : ι → K, CorollariesCurvesCondition_5 k t ω := by
  classical
  have hex : ∃ N, ∃ ω : ι → K, SubringFormLatticeActionData k t ω ∧ ∑ l, isIntegralAdjoin_3 k t (ω l) = N :=
    let ⟨ω, hω⟩ := h
    ⟨_, ω, hω, rfl⟩
  obtain ⟨ω, hω, hN⟩ := Nat.find_spec hex
  refine ⟨ω, hω, fun ω' hScIdentity_4 => ?_⟩
  rw [hN]
  exact Nat.find_min' hex ⟨ω', hScIdentity_4, rfl⟩

theorem CorollariesCurvesCondition_5.lamInProof_2 {t : K} {ω ω' : ι → K} (hminImpl : CorollariesCurvesCondition_5 k t ω)
    (hScIdentity_4 : SubringFormLatticeActionData k t ω') (hle : ∀ l, isIntegralAdjoin_3 k t (ω' l) ≤ isIntegralAdjoin_3 k t (ω l)) :
    CorollariesCurvesCondition_5 k t ω' :=
  ⟨hScIdentity_4, fun hSumLeSum h'' => (Finset.sum_le_sum fun l _ => hle l).trans (hminImpl.2 hSumLeSum h'')⟩

end Corollaries.Curves.TranscendentalAlgebraAdjoinAdjoinTheory
