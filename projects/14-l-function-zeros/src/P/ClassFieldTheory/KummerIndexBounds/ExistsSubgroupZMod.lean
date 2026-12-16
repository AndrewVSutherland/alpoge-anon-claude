import Mathlib
import P.ClassFieldTheory.ArtinReciprocity.OrderReductionHypotheses
import P.ClassFieldTheory.KummerIndexBounds.NumberFieldCondition
import P.ClassFieldTheory.ArtinReciprocity.NumberFieldIsGaloisCondition
import P.ClassFieldTheory.KummerIndexBounds.LocalIndex
import P.ClassFieldTheory.KummerIndexBounds.AlgebraMapGalCondition

namespace DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
private lemma mulMembership_64 (q : Ideal (𝓞 K)) (hq : q.IsPrime) (I J J' : Ideal (𝓞 K))
    (a b a' b' : 𝓞 K) (u u' : Kˣ) (hI : I ≠ ⊥) (ha : a ≠ 0) (ha' : a' ≠ 0) (hJq : ¬ J ≤ q)
    (hQBound_6 : ¬ J' ≤ q) (h1 : Ideal.span {a} * I = Ideal.span {b} * J)
    (h2 : Ideal.span {a'} * I = Ideal.span {b'} * J') (hu : (u : K) * (a : K) = (b : K))
    (hu' : (u' : K) * (a' : K) = (b' : K)) :
    u⁻¹ * u' ∈ ArtinReciprocity.NormIndex.subgroupInProof_20 K q 0 := by
  obtain ⟨j, hjJImpl, hjqImpl⟩ := SetLike.not_le_iff_exists.mp hJq
  obtain ⟨j', hjJ', hHjJNotLeIffExists⟩ := SetLike.not_le_iff_exists.mp hQBound_6
  have hb : b ≠ 0 := by
    rintro rfl
    have : Ideal.span {a} * I = ⊥ := by rw [h1, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have hb' : b' ≠ 0 := by
    rintro rfl
    have : Ideal.span {a'} * I = ⊥ := by rw [h2, Ideal.span_singleton_eq_bot.mpr rfl, Ideal.bot_mul]
    rcases Ideal.mul_eq_bot.mp this with h | h
    · exact ha' (Ideal.span_singleton_eq_bot.mp h)
    · exact hI h
  have m1 : b * j ∈ Ideal.span {a} * I := by
    rw [h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b) hjJImpl
  obtain ⟨i, hRangeEqMemInsertOfMem, hi⟩ := Ideal.mem_span_singleton_mul.mp m1
  have prodEqMul : a' * i ∈ Ideal.span {b'} * J' := by
    rw [← h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a') hRangeEqMemInsertOfMem
  obtain ⟨c, -, hc⟩ := Ideal.mem_span_singleton_mul.mp prodEqMul
  have maxLeMaxRightMap : b' * j' ∈ Ideal.span {a'} * I := by
    rw [h2]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self b') hjJ'
  obtain ⟨i', hRangeEqHi, hi'⟩ := Ideal.mem_span_singleton_mul.mp maxLeMaxRightMap
  have modelInProof : a * i' ∈ Ideal.span {b} * J := by
    rw [← h1]; exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self a) hRangeEqHi
  obtain ⟨d, -, hd⟩ := Ideal.mem_span_singleton_mul.mp modelInProof
  have e1 : b * a' * j = a * b' * c := by
    calc b * a' * j = a' * (b * j) := by ring
      _ = a' * (a * i) := by rw [hi]
      _ = a * (a' * i) := by ring
      _ = a * b' * c := by rw [← hc]; ring
  have e2 : a * b' * j' = b * a' * d := by
    calc a * b' * j' = a * (b' * j') := by ring
      _ = a * (a' * i') := by rw [hi']
      _ = a' * (a * i') := by ring
      _ = b * a' * d := by rw [← hd]; ring
  have hNeInProof : a * b * a' * b' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) ha') hb'
  have e3Impl : j * j' = c * d := by
    apply mul_left_cancel₀ hNeInProof
    calc a * b * a' * b' * (j * j') = (b * a' * j) * (a * b' * j') := by ring
      _ = (a * b' * c) * (b * a' * d) := by rw [e1, e2]
      _ = a * b * a' * b' * (c * d) := by ring
  have hDLtQ : d ∉ q := by
    intro hDLtQ
    have : j * j' ∈ q := by rw [e3Impl]; exact Ideal.mul_mem_left q c hDLtQ
    rcases hq.mem_or_mem this with h | h
    · exact hjqImpl h
    · exact hHjJNotLeIffExists h
  have hK : ((a : K) * b' * j') = (b : K) * a' * d := by
    have := congrArg (algebraMap (𝓞 K) K) e2
    simpa only [map_mul] using this
  have ha0 : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have hIdealEqHa : (a' : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha'
  have key : (u' : K) * j' = (u : K) * d := by
    apply mul_left_cancel₀ (mul_ne_zero ha0 hIdealEqHa)
    calc (a : K) * a' * ((u' : K) * j') = a * ((u' : K) * a') * j' := by ring
      _ = a * b' * j' := by rw [hu']
      _ = b * a' * d := hK
      _ = a * a' * ((u : K) * d) := by rw [← hu]; ring
  apply Subgroup.subset_closure
  refine ⟨d, j', hDLtQ, hHjJNotLeIffExists, ?_, by simp⟩
  rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, key, ← mul_assoc,
    inv_mul_cancel₀ u.ne_zero, one_mul]

theorem existsSubgroupZMod_2 (n : ℕ) (S : Finset (Ideal (𝓞 K))) (k : ℕ) (hS : ∀ p ∈ S, p.IsMaximal)
    (hclImpl : ArtinReciprocity.NormIndex.IdealSpanCondition_4 K (· ∈ S)) :
    ∃ ρ : Ideal (𝓞 K) → Kˣ ⧸ subgroupInProof_54 K n S k, IdealCoeffConditionCondition K n S k ρ ∧
      ∀ I J : Ideal (𝓞 K), I ≠ ⊥ → J ≠ ⊥ → ρ (I * J) = ρ I * ρ J := by
  classical
  have subfieldMatrix : ∀ (a b : 𝓞 K), a ≠ 0 → b ≠ 0 → ∃ u : Kˣ, (u : K) * (a : K) = (b : K) := by
    intro a b ha hb
    refine ⟨Units.mk0 ((b : K) / a) (div_ne_zero (RingOfIntegers.coe_ne_zero_iff.mpr hb)
      (RingOfIntegers.coe_ne_zero_iff.mpr ha)), ?_⟩
    rw [Units.val_mk0, div_mul_cancel₀ _ (RingOfIntegers.coe_ne_zero_iff.mpr ha)]
  have rep : ∀ I : Ideal (𝓞 K), I ≠ ⊥ → ∃ (J : Ideal (𝓞 K)) (a b : 𝓞 K) (u : Kˣ), J ≠ ⊥ ∧
      a ≠ 0 ∧ CoeffCondition_14 K S J ∧ Ideal.span {a} * I = Ideal.span {b} * J ∧
      (u : K) * (a : K) = (b : K) := by
    intro I hI
    obtain ⟨J, a, b, ha, hb, hJImpl, hspanImpl, hsupp⟩ := hclImpl I hI
    obtain ⟨u, hu⟩ := subfieldMatrix a b ha hb
    exact ⟨J, a, b, u, hJImpl, ha, hsupp, hspanImpl, hu⟩
  let ρ : Ideal (𝓞 K) → Kˣ ⧸ subgroupInProof_54 K n S k := fun I =>
    if h : I ≠ ⊥ then QuotientGroup.mk (s := subgroupInProof_54 K n S k) (Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (rep I h))))) else 1
  have hInrIdentity_3 : IdealCoeffConditionCondition K n S k ρ := by
    intro I J a b u hI hJImpl ha hsupp hspanImpl hu
    simp only [ρ, ne_eq, hI, not_false_eq_true, dite_true]
    obtain ⟨-, ha₀, hCoeNeZeroIff, hSubmoduleEqTop, minimalPeriodInProof⟩ := Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (rep I hI))))
    rw [QuotientGroup.eq]
    apply le_sup_right (a := subgroupInProof_34 K n ⊔ subgroupInProof_43 K S k)
    rw [ArtinReciprocity.NormIndex.subgroupInProof_31, Subgroup.mem_iInf]
    intro q
    rw [Subgroup.mem_iInf]
    rintro ⟨hIsMaximalIdentity, hqS⟩
    exact mulMembership_64 q hIsMaximalIdentity.isPrime I _ J _ _ a b _ u hI ha₀ ha
      (fun h => hqS (hCoeNeZeroIff q hIsMaximalIdentity h)) (fun h => hqS (hsupp q hIsMaximalIdentity h)) hSubmoduleEqTop hspanImpl minimalPeriodInProof hu
  refine ⟨ρ, hInrIdentity_3, ?_⟩
  intro I J hI hJImpl
  obtain ⟨J₁, a, b, u, hJ₁, ha, hs₁, hHl'l, hu⟩ := rep I hI
  obtain ⟨J₂, a', b', u', hEqInProof_41, ha', hs₂, hSubmoduleIdentity_33, hu'⟩ := rep J hJImpl
  have hIJ : I * J ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hI h
    · exact hJImpl h
  have hJJ : J₁ * J₂ ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.mp h with h | h
    · exact hJ₁ h
    · exact hEqInProof_41 h
  have hsupp : CoeffCondition_14 K S (J₁ * J₂) := by
    intro Q hQ hle
    rcases hQ.isPrime.mul_le.mp hle with h | h
    · exact hs₁ Q hQ h
    · exact hs₂ Q hQ h
  have hspanImpl : Ideal.span {a * a'} * (I * J) = Ideal.span {b * b'} * (J₁ * J₂) := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← Ideal.span_singleton_mul_span_singleton]
    calc Ideal.span {a} * Ideal.span {a'} * (I * J)
        = (Ideal.span {a} * I) * (Ideal.span {a'} * J) := by ring
      _ = (Ideal.span {b} * J₁) * (Ideal.span {b'} * J₂) := by rw [hHl'l, hSubmoduleIdentity_33]
      _ = Ideal.span {b} * Ideal.span {b'} * (J₁ * J₂) := by ring
  have hIdealGtElim : ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((b * b' : 𝓞 K) : K) := by
    calc ((u * u' : Kˣ) : K) * ((a * a' : 𝓞 K) : K) = ((u : K) * a) * ((u' : K) * a') := by
          push_cast; ring
      _ = ((b * b' : 𝓞 K) : K) := by rw [hu, hu']; push_cast; ring
  rw [hInrIdentity_3 (I * J) (J₁ * J₂) (a * a') (b * b') (u * u') hIJ hJJ (mul_ne_zero ha ha') hsupp hspanImpl
    hIdealGtElim, hInrIdentity_3 I J₁ a b u hI hJ₁ ha hs₁ hHl'l hu, hInrIdentity_3 J J₂ a' b' u' hJImpl hEqInProof_41 ha' hs₂ hSubmoduleIdentity_33 hu',
    QuotientGroup.mk_mul]

end

end DeductionImpl.InfinitePlaceIsMaximalTheory.TopologicalSpaceSpaceCondition
