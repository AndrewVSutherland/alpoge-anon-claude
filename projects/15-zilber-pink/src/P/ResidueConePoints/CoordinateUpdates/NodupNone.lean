module
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.NoneSome
public import P.GaloisPrimeEstimates.AlgebraicIntegerResidues.CardNeZero
public import P.ResidueConePoints.CoordinateUpdates.FoldrCone
public import P.ResidueConePoints.CoordinateUpdates.RealUpdateOfNe
public import P.ResidueConePoints.CoordinateUpdates.PowLeDist

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace ZeroFreeHalfPlane.Field.QuantitativeImpl.NodupFlatMapNodupSingletonTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction BinaryForms ZeroFreeHalfPlane.Field ZeroFreeHalfPlane.Field.QuantitativeImpl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
def zMod_9 {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁) (c : (L ≃ₐ[ℚ] L) → ZMod m)
    (leCiSupBddAboveRangeLe : List (L ≃ₐ[ℚ] L)) (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m) :
    Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m :=
  leCiSupBddAboveRangeLe.foldr (fun t F => submoduleZMod_3 F (none, t) (some (.inr j), t) (c t)) E

omit [IsGalois ℚ L] in
open Classical in
theorem zModEqInr {σ₀ σ₁ : Type} [DecidableEq σ₀] [DecidableEq σ₁] {m : ℕ} (j : σ₁)
    (c : (L ≃ₐ[ℚ] L) → ZMod m) (leCiSupBddAboveRangeLe : List (L ≃ₐ[ℚ] L)) (hls : leCiSupBddAboveRangeLe.Nodup)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod m) (α : Option (σ₀ ⊕ σ₁)) (t : L ≃ₐ[ℚ] L) (o : MixedSampleSpace) :
    zMod_9 j c leCiSupBddAboveRangeLe E (α, t) o =
      if α = none ∧ t ∈ leCiSupBddAboveRangeLe then E (none, t) o + c t * E (some (.inr j), t) o else E (α, t) o := by
  induction leCiSupBddAboveRangeLe generalizing α t with
  | nil => simp [zMod_9]
  | cons s leCiSupBddAboveRangeLe ih =>
    rw [List.nodup_cons] at hls
    obtain ⟨hs, hls⟩ := hls
    show submoduleZMod_3 (zMod_9 j c leCiSupBddAboveRangeLe E) (none, s) (some (.inr j), s) (c s) (α, t) o = _
    simp only [submoduleZMod_3]
    by_cases hx : (α, t) = (none, s)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx
      rw [hx, Function.update_self, ih hls, ih hls]
      simp [hs]
    · rw [Function.update_of_ne hx, ih hls]
      by_cases hα : α = none
      · subst hα
        have htsImpl : t ≠ s := fun h => hx (by rw [h])
        simp [htsImpl]
      · simp [hα]

open Classical in
theorem zModEqDerivation (w : PairMemDomUpperData L) (P : Nat.Primes) (hP : P ∈ w.submoduleAddSubmonoid) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (lab : L ≃ₐ[ℚ] L)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, MeasurableCondition n (b i))
    (heq : ∀ τ', τ' ≠ lab → b (none, τ') = b (some (.inr j), τ'))
    (V : Option (σ₀ ⊕ σ₁) → MixedSampleSpace → 𝓞 L) {τ τ₀ τ' : ℝ}
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) (hE : w.ScCondition P n τ E V)
    (u : 𝓞 L) {V₀ : MixedSampleSpace → 𝓞 L} (hInrDistinct : eventProbability (fun o => V₀ o ≠ V none o + u * V (some (.inr j)) o) ≤ τ₀)
    (hτ' : 2 * τ + τ₀ ≤ τ') (hτ : 0 ≤ τ) :
    ∃ E' : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → MixedSampleSpace → ZMod ((P : ℕ) ^ n),
      w.ScCondition P n τ' E' (fun α => Option.elim α V₀ fun γ => V (some γ)) ∧
      w.derivationInProof.lNeCard P n b E' =
        w.derivationInProof.lNeCard P n b (submoduleZMod_3 E (none, lab) (some (.inr j), lab) (w.fractionRingAlgebraMap P n (lab • u))) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨hU, hpr⟩ := hE
  have isSymmInProof_32 : 0 ≤ τ₀ := le_trans (ExportDependsOnTheory.valueNonneg_6 _) hInrDistinct
  let c : (L ≃ₐ[ℚ] L) → ZMod ((P : ℕ) ^ n) := fun t => w.fractionRingAlgebraMap P n (t • u)
  let sumMemSubmodule_2 : List (L ≃ₐ[ℚ] L) := (Finset.univ.filter (· ≠ lab)).toList
  have hrestImpl : sumMemSubmodule_2.Nodup := Finset.nodup_toList _
  have hmem : ∀ t, t ∈ sumMemSubmodule_2 ↔ t ≠ lab := by intro t; simp [sumMemSubmodule_2]
  let E₁ := submoduleZMod_3 E (none, lab) (some (.inr j), lab) (c lab)
  have hsplit : zMod_9 j c (sumMemSubmodule_2 ++ [lab]) E = zMod_9 j c sumMemSubmodule_2 E₁ := by
    simp only [zMod_9, List.foldr_append]
    rfl
  have hallImpl : (sumMemSubmodule_2 ++ [lab]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hrestImpl, List.nodup_singleton _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst hy
    exact (hmem x).1 hx
  have hEImpl : ∀ α t o, zMod_9 j c sumMemSubmodule_2 E₁ (α, t) o =
      if α = none then E (none, t) o + w.fractionRingAlgebraMap P n (t • u) * E (some (.inr j), t) o else E (α, t) o := by
    intro α t o
    rw [← hsplit, zModEqInr j c _ hallImpl]
    by_cases hα : α = none
    · have ht : t ∈ sumMemSubmodule_2 ++ [lab] := by
        by_cases h : t = lab
        · simp [h]
        · exact List.mem_append_left _ ((hmem t).2 h)
      simp [hα, ht, c]
    · simp [hα]
  let qs : List ((Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) × (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ×
      ZMod ((P : ℕ) ^ n)) := sumMemSubmodule_2.map fun t => ((none, t), (some (.inr j), t), c t)
  have hq : qs.foldr (fun q F => submoduleZMod_3 F q.1 q.2.1 q.2.2) E₁ = zMod_9 j c sumMemSubmodule_2 E₁ := by
    simp only [qs, List.foldr_map]
    rfl
  have hoff : ∀ q ∈ qs, q.1 ≠ (none, lab) ∧ q.1 ≠ (some (.inr j), lab) ∧ q.2.1 ≠ (none, lab) ∧
      q.2.1 ≠ (some (.inr j), lab) := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    have h := (hmem t).1 ht
    simp [h]
  have hbbImpl : ∀ q ∈ qs, b q.1 = b q.2.1 := by
    intro q hq
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hq
    exact heq t ((hmem t).1 ht)
  have hdisj : (qs.flatMap fun q => [q.1, q.2.1]).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun q hq => ?_, ?_⟩
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq
      simp
    · rw [List.pairwise_map]
      refine hrestImpl.imp fun {t t'} htt' => ?_
      simp only [Function.onFun]
      rw [List.disjoint_left]
      intro x hx hx'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h <;> simp_all
  have hU' : IsUniformLocal fun o (i : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) => E i o := by convert hU
  have hU₁ : IsUniformLocal fun o i => E₁ i o := ZeroFreeHalfPlane.zModToFunGt (by simp) hU' (c lab)
  have hR := foldrCone (w.derivationInProof.sys P h7) b hb (i := (none, lab)) (j := (some (.inr j), lab)) (by simp) qs
    hoff hbbImpl hdisj E₁ hU₁
  dsimp only at hR
  rw [hq] at hR
  obtain ⟨hSubmoduleIndepIdentity, isLtInProof_6, -⟩ := hR
  refine ⟨zMod_9 j c sumMemSubmodule_2 E₁, ⟨?_, fun α t => ?_⟩, ?_⟩
  · convert hSubmoduleIndepIdentity
  · cases α with
    | none =>
      have hsub : {o | zMod_9 j c sumMemSubmodule_2 E₁ (none, t) o ≠ w.fractionRingAlgebraMap P n (t • V₀ o)} ⊆
          ({o | E (none, t) o ≠ w.fractionRingAlgebraMap P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.fractionRingAlgebraMap P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
        intro o ho
        simp only [Set.mem_ofPred_eq, Set.mem_union] at ho ⊢
        by_contra hc
        push Not at hc
        obtain ⟨⟨h1, h2⟩, h3⟩ := hc
        apply ho
        rw [hEImpl none t o, if_pos rfl, h1, h2, h3, smul_add, smul_mul', map_add, w.mulIdentity_25 hP]
      calc eventProbability (fun o => zMod_9 j c sumMemSubmodule_2 E₁ (none, t) o ≠ w.fractionRingAlgebraMap P n (t • (Option.elim none V₀ fun γ => V (some γ)) o))
          = eventProbability (fun o => zMod_9 j c sumMemSubmodule_2 E₁ (none, t) o ≠ w.fractionRingAlgebraMap P n (t • V₀ o)) := rfl
        _ ≤ productUniformMeasure.real (({o | E (none, t) o ≠ w.fractionRingAlgebraMap P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.fractionRingAlgebraMap P n (t • V (some (.inr j)) o)}) ∪
            {o | V₀ o ≠ V none o + u * V (some (.inr j)) o}) := MeasureTheory.measureReal_mono hsub
        _ ≤ productUniformMeasure.real ({o | E (none, t) o ≠ w.fractionRingAlgebraMap P n (t • V none o)} ∪
            {o | E (some (.inr j), t) o ≠ w.fractionRingAlgebraMap P n (t • V (some (.inr j)) o)}) +
            productUniformMeasure.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := MeasureTheory.measureReal_union_le _ _
        _ ≤ (productUniformMeasure.real {o | E (none, t) o ≠ w.fractionRingAlgebraMap P n (t • V none o)} +
            productUniformMeasure.real {o | E (some (.inr j), t) o ≠ w.fractionRingAlgebraMap P n (t • V (some (.inr j)) o)}) +
            productUniformMeasure.real {o | V₀ o ≠ V none o + u * V (some (.inr j)) o} := by
          gcongr; exact MeasureTheory.measureReal_union_le _ _
        _ ≤ (τ + τ) + τ₀ := by
          gcongr
          · exact hpr none t
          · exact hpr (some (.inr j)) t
          · exact hInrDistinct
        _ ≤ τ' := by linarith
    | some γ =>
      have h1 : zMod_9 j c sumMemSubmodule_2 E₁ (some γ, t) = E (some γ, t) := by
        funext o
        rw [hEImpl (some γ) t o]
        simp
      show eventProbability (fun o => zMod_9 j c sumMemSubmodule_2 E₁ (some γ, t) o ≠ w.fractionRingAlgebraMap P n (t • V (some γ) o)) ≤ τ'
      rw [h1]
      exact (hpr (some γ) t).trans (by linarith)
  · rw [ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity_2 w.derivationInProof P h7 n b, ZeroFreeHalfPlane.PairMemDomUpperData.coreIdentity_2 w.derivationInProof P h7 n b, isLtInProof_6]

end ZeroFreeHalfPlane.Field.QuantitativeImpl.NodupFlatMapNodupSingletonTheory
