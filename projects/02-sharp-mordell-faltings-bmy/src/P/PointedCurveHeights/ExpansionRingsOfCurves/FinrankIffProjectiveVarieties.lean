import P.PointedCurveHeights.ExpansionRingsOfCurves.DimensionBounded

noncomputable section

namespace Arithmetic.SmoothCurve

open MilnorWood

namespace haveIPrimeOrder
open Arithmetic.MilnorWood.Field Module IntermediateField
open scoped LaurentSeries

theorem fMemP {k K : Type} [Field k] [Field K] [Algebra k K] (φ f : K) :
    IsIntegral (Algebra.adjoin k {φ}) f ↔
      ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → φ ∈ P → f ∈ P := by
  have key : ∀ P : ValuationSubring K, (Algebra.adjoin k {φ} : Set K) ⊆ P.toSubring ↔
      (∀ a, algebraMap k K a ∈ P) ∧ φ ∈ P := fun P =>
    ⟨fun h => ⟨fun a => h (Subalgebra.algebraMap_mem _ a), h (Algebra.subset_adjoin rfl)⟩,
      fun h x hx => by
        induction hx using Algebra.adjoin_induction with
        | mem x hx => exact hx ▸ h.2
        | algebraMap a => exact h.1 a
        | add x y _ _ hx hy => exact P.add_mem _ _ hx hy
        | mul x y _ _ hx hy => exact P.mul_mem _ _ hx hy⟩
  have h := SetLike.ext_iff.1
    (iInf_valuationSubring_superset (s := (Algebra.adjoin k {φ} : Set K))) f
  have e : Subring.closure (Algebra.adjoin k {φ} : Set K) = (Algebra.adjoin k {φ}).toSubring :=
    Subring.closure_eq (Algebra.adjoin k {φ}).toSubring
  rw [e, Subring.mem_iInf] at h
  refine Iff.trans h.symm ⟨fun H P h1 h2 => H ⟨P, (key P).2 ⟨h1, h2⟩⟩, fun H P => ?_⟩
  exact H P.1 ((key _).1 P.2).1 ((key _).1 P.2).2

theorem algebraMapEqZero_4 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩)
    (a : k) : (j (algebraMap k K a)).order = 0 := by
  rw [j.commutes, MilnorWood.GenusImpl.algebraMapEqHahnSeries]
  exact HahnSeries.order_C

theorem orderIdentity_18 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f h : K}
    (hf : f ≠ 0) (hh : h ≠ 0) : (j (f * h)).order = (j f).order + (j h).order := by
  rw [map_mul, HahnSeries.order_mul ((map_ne_zero j).2 hf) ((map_ne_zero j).2 hh)]

theorem orderIdentity_9 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) :
    (j f⁻¹).order = -(j f).order := by
  obtain rfl | hf := eq_or_ne f 0
  · simp
  · have := orderIdentity_18 j hf (inv_ne_zero hf)
    rw [mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at this
    omega

theorem orderIdentity_19 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {f y : K}
    (hf : f ≠ 0) (hy : y ≠ 0) (m : ℕ) :
    (j (f / y ^ m)).order = (j f).order - m * (j y).order := by
  have := orderIdentity_18 j (div_ne_zero hf (pow_ne_zero m hy)) (pow_ne_zero m hy)
  rw [div_mul_cancel₀ _ (pow_ne_zero m hy), map_pow, HahnSeries.order_pow, nsmul_eq_mul] at this
  linarith

theorem hahnSeriesCoeffSmulEq {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (a : k)
    (f : K) : j (a • f) = a • j f := by
  rw [Algebra.smul_def, map_mul, j.commutes, MilnorWood.GenusImpl.algebraMapIdentity_7]

def finrankIffProjectiveVarieties {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ) :
    Submodule k K where
  carrier := {f | ValuationSubringAlgebraMapCondition j f ∧ ∀ i < -(N : ℤ), (j f).coeff i = 0}
  add_mem' := fun ha hb => ⟨fun P hP hz => add_mem (ha.1 P hP hz) (hb.1 P hP hz), fun n hn => by
    rw [map_add, HahnSeries.coeff_add, ha.2 n hn, hb.2 n hn, add_zero]⟩
  zero_mem' := ⟨fun P _ _ => zero_mem P, fun n _ => by rw [map_zero, HahnSeries.coeff_zero]⟩
  smul_mem' := fun a f hf =>
    ⟨fun P hP hz => Algebra.smul_def a f ▸ mul_mem (hP a) (hf.1 P hP hz), fun n hn => by
      rw [hahnSeriesCoeffSmulEq, HahnSeries.coeff_smul, hf.2 n hn, smul_zero]⟩

theorem hahnSeriesLe {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) {N N' : ℕ}
    (h : N ≤ N') : finrankIffProjectiveVarieties j N ≤ finrankIffProjectiveVarieties j N' :=
  fun _ hf => ⟨hf.1, fun i hi => hf.2 i (by omega)⟩

theorem algebraicIndependentIffIsAlgebraic {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩}
    {y : K} (hy : ValuationSubringAlgebraMapCondition j y) (h : (j y).order < 0) (f : K) : f ∈ existsCharZeroIsAlgClosed_2 k y ↔ ValuationSubringAlgebraMapCondition j f := by
  change IsIntegral (Algebra.adjoin k {y}) f ↔ _
  rw [fMemP]
  exact ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP hyP => hf P hP ⟨y, hyP, h⟩⟩

theorem submoduleEqMul_8 {k K : Type} [Field k] [Field K] [Algebra k K] {j : K →ₐ[k] k⸨X⸩} {y : K}
    {n : ℕ} {P₀ : ValuationSubring K} (h₀ : ∀ f, 0 ≤ (j f).order ↔ f ∈ P₀)
    (hp : ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∀ z ∈ P, 0 ≤ (j z).order) → ∀ z, 0 ≤ (j z).order → z ∈ P)
    (hy : ValuationSubringAlgebraMapCondition j y) (hn : (j y).order = -(n : ℤ)) (h0 : 0 < n) (m : ℕ) :
    submoduleInProof_58 k y m = finrankIffProjectiveVarieties j (n * m) := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [map_zero, HahnSeries.order_zero] at hn
    omega
  have e : {f | IsIntegral (Algebra.adjoin k {y}) f ∧
      IsIntegral (Algebra.adjoin k {y⁻¹}) (f / y ^ m)} = (finrankIffProjectiveVarieties j (n * m) : Set K) := by
    ext f
    change _ ↔ ValuationSubringAlgebraMapCondition j f ∧ ∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0
    simp only [Set.mem_ofPred_eq]
    rw [fMemP, fMemP]
    have hoff : (∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → y ∈ P → f ∈ P) ↔
        ValuationSubringAlgebraMapCondition j f :=
      ⟨fun hf P hP hz => hf P hP (hy P hP hz), fun hf P hP hyP => hf P hP ⟨y, hyP, by omega⟩⟩
    rw [hoff]
    refine and_congr_right fun hf => ?_
    rcases eq_or_ne f 0 with rfl | rEqZero
    · simp
    have key : (∀ i < -((n * m : ℕ) : ℤ), (j f).coeff i = 0) ↔ 0 ≤ (j (f / y ^ m)).order := by
      rw [← HahnSeries.le_order_iff_forall ((map_ne_zero j).2 rEqZero), orderIdentity_19 j rEqZero hy0, hn]
      push_cast
      constructor <;> intro H <;> linarith
    rw [key]
    constructor
    · intro H
      refine (h₀ _).2 (H P₀ (fun a => (h₀ _).1 (algebraMapEqZero_4 j a).ge) ((h₀ _).1 ?_))
      rw [orderIdentity_9]
      omega
    · intro H P hP hyP
      by_cases hz : ∃ z ∈ P, (j z).order < 0
      · rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (hf P hP hz) (pow_mem hyP m)
      · exact hp P hP (fun z hzPImpl => not_lt.1 fun h => hz ⟨z, hzPImpl, h⟩) _ H
  change Submodule.span k _ = _
  rw [e, Submodule.span_eq]

theorem finrankIdentity_97 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (N : ℕ)
    [FiniteDimensional k (finrankIffProjectiveVarieties j (N + 1))]
    (hex : ∃ f ∈ finrankIffProjectiveVarieties j (N + 1), (j f).coeff (-((N + 1 : ℕ) : ℤ)) ≠ 0) :
    finrank k (finrankIffProjectiveVarieties j (N + 1)) = finrank k (finrankIffProjectiveVarieties j N) + 1 := by
  let L : finrankIffProjectiveVarieties j (N + 1) →ₗ[k] k :=
    { toFun := fun f => (j f.1).coeff (-((N + 1 : ℕ) : ℤ))
      map_add' := fun f g => by
        simp only [Submodule.coe_add, map_add, HahnSeries.coeff_add]
      map_smul' := fun a f => by
        simp only [Submodule.coe_smul, hahnSeriesCoeffSmulEq, HahnSeries.coeff_smul, smul_eq_mul,
          RingHom.id_apply] }
  have hL : Function.Surjective L := by
    obtain ⟨f, hf, h⟩ := hex
    intro c
    refine ⟨(c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • ⟨f, hf⟩, ?_⟩
    change (j ((c / (j f).coeff (-((N + 1 : ℕ) : ℤ))) • f)).coeff _ = c
    rw [hahnSeriesCoeffSmulEq, HahnSeries.coeff_smul, smul_eq_mul, div_mul_cancel₀ _ h]
  have hkerImpl : LinearMap.ker L = (finrankIffProjectiveVarieties j N).comap (finrankIffProjectiveVarieties j (N + 1)).subtype := by
    ext ⟨f, hf⟩
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.subtype_apply]
    constructor
    · intro h0
      refine ⟨hf.1, fun i hi => ?_⟩
      rcases lt_or_eq_of_le (show i ≤ -((N + 1 : ℕ) : ℤ) by omega) with h' | h'
      · exact hf.2 i h'
      · subst h'
        exact h0
    · intro h
      exact h.2 _ (by omega)
  have := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.2 hL, finrank_top, finrank_self, hkerImpl,
    (Submodule.comapSubtypeEquivOfLe (hahnSeriesLe j (Nat.le_succ N))).finrank_eq] at this
  omega

end haveIPrimeOrder

theorem haveIPrimeOrder : ArithmeticSmoothCurveCondition_25 := by
  intro b k K _ _ _ _ g j hg ⟨t, ht⟩ y n hy hn h0
  have hl := b.haveIPrime k K g j hg ⟨t, ht⟩
  have hMatrixBound := (b.cardLeDistBound k K g j hg ⟨t, ht⟩).1
  have hneg : (j y).order < 0 := by omega
  obtain ⟨htrImpl, hfd, logHeightLeFinrank⟩ :=
    hg.2 y fun ⟨a, e⟩ => hneg.ne (e ▸ haveIPrimeOrder.algebraMapEqZero_4 j a)
  obtain ⟨P₀, -, h₀⟩ := (b.dimensionInProof_16 k K).2 j
  refine ⟨htrImpl, ?_, fun f => haveIPrimeOrder.algebraicIndependentIffIsAlgebraic hy hneg f⟩
  have valuationWithZero_4 := haveIPrimeOrder.submoduleEqMul_8 h₀ hl.2 hy hn h0
  have hfin : ∀ N, FiniteDimensional k (haveIPrimeOrder.finrankIffProjectiveVarieties j N) := by
    intro N
    have := (b.dimensionInProof_100 k K ⟨y, htrImpl, hfd⟩ y N htrImpl).1
    rw [valuationWithZero_4] at this
    exact Submodule.finiteDimensional_of_le
      (haveIPrimeOrder.hahnSeriesLe j (Nat.le_mul_of_pos_left N h0))
  obtain ⟨B, hB⟩ := (Set.finite_of_encard_eq_coe hMatrixBound.2).bddAbove
  have hstepImpl : ∀ N, B ≤ N → Module.finrank k (haveIPrimeOrder.finrankIffProjectiveVarieties j (N + 1)) =
      Module.finrank k (haveIPrimeOrder.finrankIffProjectiveVarieties j N) + 1 := by
    intro N hN
    have := hfin (N + 1)
    apply haveIPrimeOrder.finrankIdentity_97
    have hnot : N + 1 ∉ {i : ℕ | ∀ f ∈ regularOff j, f.order ≠ -(i : ℤ)} := fun h => by
      have := hB h
      omega
    simp only [Set.mem_ofPred_eq, not_forall, not_not] at hnot
    obtain ⟨F, hF, isLocalRingResidue_5⟩ := hnot
    obtain ⟨f, hf, rfl⟩ := (hl.1 F).1 hF
    have hF0 : j f ≠ 0 := fun h => by
      rw [h, HahnSeries.order_zero] at isLocalRingResidue_5
      omega
    refine ⟨f, ⟨hf, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order (by omega)⟩, ?_⟩
    exact isLocalRingResidue_5 ▸ mt HahnSeries.coeff_order_eq_zero.1 hF0
  have haddImpl : ∀ N a, B ≤ N → Module.finrank k (haveIPrimeOrder.finrankIffProjectiveVarieties j (N + a)) =
      Module.finrank k (haveIPrimeOrder.finrankIffProjectiveVarieties j N) + a := by
    intro N a hN
    induction a with
    | zero => rfl
    | succ a ih => rw [← add_assoc, hstepImpl _ (by omega), ih, add_assoc]
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 logHeightLeFinrank
  have h1 := hM (M + B + 1) (by omega)
  have h2 := hM (M + B + 1 + 1) (by omega)
  rw [valuationWithZero_4] at h1 h2
  have h3 := haddImpl (n * (M + B + 1)) n (le_trans (by omega) (Nat.le_mul_of_pos_left _ h0))
  rw [show n * (M + B + 1 + 1) = n * (M + B + 1) + n by ring, h3, add_mul, one_mul] at h2
  omega

end Arithmetic.SmoothCurve
