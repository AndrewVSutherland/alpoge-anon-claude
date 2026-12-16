import P.EffectiveFaltingsCosets.GroupSchemeLogForms.AevalEqZero2
import P.EffectiveFaltingsCosets.GroupSchemeLogForms.PowEqZeroIffMemSpanSingleton
import P.EffectiveFaltingsCosets.FiniteRankCosets.CardinalTrdeg

namespace AbelianSetting

namespace SubgroupOfCondition_3

open MvPolynomial Corollaries.LogCotangent SubgroupOfCondition

section EtaleCoordinates

variable {k : Type} [Field k] {r n : ℕ} {ρ : Fin n → MvPolynomial (Fin (r + 1)) k} {E : Type} [Field E]
  [Algebra k E]

private theorem smulMulZero (hρ : Homogeneous ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {y : Fin (r + 1) → E} (hy : AevalConditionAevalCondition_2 ρ S y) {u : E} (hu : u ≠ 0) :
    AevalConditionAevalCondition_2 ρ S (u • y) := by
  refine ⟨hy.1.smul hρ hu, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := hS p hp
  rw [aevalEqAlgebraMap_2 hm, hy.2 p hp, mul_zero]

private def idealMvPolynomial_12 (ρ : Fin n → MvPolynomial (Fin (r + 1)) k) (S : Set (MvPolynomial (Fin (r + 1)) k))
    (E : Type) [Field E] [Algebra k E] (b : Fin (r + 1)) : Ideal (MvPolynomial (Fin (r + 1)) k) where
  carrier := {a | ∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → y b = 1 → aeval y a = 0}
  add_mem' {a c} ha hc y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha hc
    rw [map_add, ha y hy hyb, hc y hy hyb, add_zero]
  zero_mem' y _ _ := map_zero _
  smul_mem' c a ha y hy hyb := by
    simp only [Set.mem_setOf_eq] at ha
    rw [smul_eq_mul, map_mul, ha y hy hyb, mul_zero]

private theorem evalEqZero_53 {S : Set (MvPolynomial (Fin (r + 1)) k)} {b : Fin (r + 1)}
    {a : MvPolynomial (Fin (r + 1)) k} :
    a ∈ idealMvPolynomial_12 ρ S E b ↔ ∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → y b = 1 → aeval y a = 0 :=
  Iff.rfl

private theorem aevalEqZero_148 (hρ : Homogeneous ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) {b : Fin (r + 1)} {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (hqS : q ∈ idealMvPolynomial_12 ρ S E b) {y : Fin (r + 1) → E} (hy : AevalConditionAevalCondition_2 ρ S y) :
    aeval y (X b * q) = 0 := by
  rw [map_mul, aeval_X]
  by_cases hyb : y b = 0
  · rw [hyb, zero_mul]
  · have h := evalEqZero_53.1 hqS _ (smulMulZero hρ hS hy (inv_ne_zero hyb)) (by simp [hyb])
    rw [aevalEqAlgebraMap_2 hq] at h
    rw [(mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero hyb)), mul_zero]

private theorem isPrimeInProof_23 (hρ : Homogeneous ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : MvPolynomialIsHomogeneousCondition_28 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y ∧ y b = 1) : (idealMvPolynomial_12 ρ S E b).IsPrime := by
  have eqnsInProof_3 : ¬ ∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → aeval y (X b : MvPolynomial (Fin (r + 1)) k) = 0 := by
    obtain ⟨y, hy, hyb⟩ := hb
    exact fun h => by simpa [hyb] using h y hy
  refine ⟨fun h => ?_, fun {a c} hac => ?_⟩
  · obtain ⟨y, hy, hyb⟩ := hb
    have := evalEqZero_53.1 ((Ideal.eq_top_iff_one _).1 h) y hy hyb
    simp at this
  · obtain ⟨A, hA, hAa⟩ := aevalIdentity_35 a b a.totalDegree le_rfl
    obtain ⟨C, hC, hCc⟩ := aevalIdentity_35 c b c.totalDegree le_rfl
    have hAC : A * C ∈ idealMvPolynomial_12 ρ S E b := evalEqZero_53.2 fun y hy hyb => by
      rw [map_mul, hAa E y hyb, hCc E y hyb, ← map_mul]
      exact evalEqZero_53.1 hac y hy hyb
    have h1 := hirr.2 (X b) (A * C) 1 _ (isHomogeneous_X k b) (hA.mul hC)
      fun y hy => aevalEqZero_148 hρ hS (hA.mul hC) hAC hy
    refine (hirr.2 A C _ _ hA hC (h1.resolve_left eqnsInProof_3)).imp (fun h => ?_) (fun h => ?_)
    · exact evalEqZero_53.2 fun y hy hyb => by rw [← hAa E y hyb]; exact h y hy
    · exact evalEqZero_53.2 fun y hy hyb => by rw [← hCc E y hyb]; exact h y hy

private theorem qNotMem_3 (hρ : Homogeneous ρ) {S : Set (MvPolynomial (Fin (r + 1)) k)}
    (hS : ∀ p ∈ S, ∃ m, p.IsHomogeneous m) (hirr : MvPolynomialIsHomogeneousCondition_28 ρ S E) {b : Fin (r + 1)}
    (hb : ∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y ∧ y b = 1) {q : MvPolynomial (Fin (r + 1)) k} {m : ℕ}
    (hq : q.IsHomogeneous m) (hqS : ¬ ∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → aeval y q = 0) :
    q ∉ idealMvPolynomial_12 ρ S E b := fun h => by
  rcases hirr.2 (X b) q 1 m (isHomogeneous_X k b) hq fun y hy => aevalEqZero_148 hρ hS hq h hy with h' | h'
  · obtain ⟨y, hy, hyb⟩ := hb
    simpa [hyb] using h' y hy
  · exact hqS h'

private theorem aevalEqZero_97 [IsAlgClosed E] {S : Set (MvPolynomial (Fin (r + 1)) k)}
    {L : Type} [Field L] [Algebra k L] {b : Fin (r + 1)} {x : Fin (r + 1) → L} (hxb : x b = 1)
    (aevalInProof_91 : ∀ i, aeval x (ρ i) = 0) (hxS : ∀ p ∈ S, aeval x p = 0) {a : MvPolynomial (Fin (r + 1)) k}
    (ha : a ∈ idealMvPolynomial_12 ρ S E b) : aeval x a = 0 := by
  refine aevalEqZero_17 (E := E) (S ∪ Set.range ρ ∪ {X b - 1}) x ?_ a fun y hy => ?_
  · rintro s ((hs | ⟨i, rfl⟩) | hs)
    · exact hxS s hs
    · exact aevalInProof_91 i
    · rw [Set.mem_singleton_iff.1 hs]
      simp [hxb]
  · have hyb : y b = 1 := by
      have h := hy (X b - 1) (by simp)
      rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
    refine evalEqZero_53.1 ha y ⟨⟨fun h => ?_, fun i => hy _ (by simp)⟩, fun p hp => hy p (by simp [hp])⟩ hyb
    have := congrFun h b
    simp [hyb] at this

private theorem trdegStrictBound_2 {N : ℕ} {P₀ P : Ideal (MvPolynomial (Fin N) k)} [P₀.IsPrime] [P.IsPrime]
    (h : P₀ < P) :
    Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P) < Algebra.trdeg k (MvPolynomial (Fin N) k ⧸ P₀) := by
  by_contra hle
  push_neg at hle
  haveI : Algebra.FiniteType k (MvPolynomial (Fin N) k ⧸ P₀) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k P₀) (Ideal.Quotient.mkₐ_surjective k P₀)
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0_of_finiteType (R := k) (S := MvPolynomial (Fin N) k ⧸ P₀))
  exact h.ne (CorollariesLogCotangentCondition_4.ModelSubmoduleCondition_2.pIdentity_42 h.le (by rw [← hd]; exact hle) hd.le)

open IntermediateField.algebraAdjoinAdjoin in
private theorem trdegIdentity_14 {L : Type} [Field L] [Algebra k L] (s : Set L) :
    Algebra.trdeg k (IntermediateField.adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  haveI : FaithfulSMul k (Algebra.adjoin k s) :=
    (faithfulSMul_iff_algebraMap_injective k _).2 (algebraMap k _).injective
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := IntermediateField.adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s) (A := IntermediateField.adjoin k s), add_zero]

private theorem addLeB_2 {a b : Cardinal} (h : a < b) : a + 1 ≤ b :=
  (Cardinal.add_one_le_succ a).trans (Order.succ_le_of_lt h)

end EtaleCoordinates

variable {k E : Type} [Field k] [Field E] [IsAlgClosed E] [Algebra k E] {r n n' : ℕ}
  {ρ : Fin n → MvPolynomial (Fin (r + 1)) k}

theorem trdegBound (hρ : Homogeneous ρ) (hirr : MvPolynomialIsHomogeneousCondition_28 ρ ∅ E) {K : Type} [Field K] [Algebra k K]
    {ξ : Fin (r + 1) → K}
    (aevalInProof_92 : ∀ i, aeval ξ (ρ i) = 0)
    (hξ : ∀ b, ξ b ≠ 0 → ∀ a : MvPolynomial (Fin (r + 1)) k,
      (aeval (fun l => ξ l / ξ b) a = 0 ↔ ∀ y : Fin (r + 1) → E, AevalCondition_5 ρ y → y b = 1 → aeval y a = 0))
    (mvPolynomialInProof_1029 : ∀ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → E, AevalCondition_5 ρ y → aeval y q = 0))
    (σ : Fin n' → MvPolynomial (Fin (r + 1)) k) (hσ : Homogeneous σ)
    (hW : ∀ S : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S, ∃ m, p.IsHomogeneous m) → MvPolynomialIsHomogeneousCondition_28 ρ S E →
      (∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → ∀ i, aeval y (σ i) = 0) →
      ∃ S' : Set (MvPolynomial (Fin (r + 1)) k), (∀ p ∈ S', ∃ m, p.IsHomogeneous m) ∧ MvPolynomialIsHomogeneousCondition_28 ρ S' E ∧
        (∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S y → AevalConditionAevalCondition_2 ρ S' y) ∧
        (∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S' y ∧ ¬ AevalConditionAevalCondition_2 ρ S y) ∧
        ∃ y : Fin (r + 1) → E, AevalCondition_5 ρ y ∧ ¬ AevalConditionAevalCondition_2 ρ S' y)
    (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L) (hxb : x b = 1)
    (aevalInProof_91 : ∀ i, aeval x (ρ i) = 0) (aevalInProof_84 : ∀ i, aeval x (σ i) = 0) :
    Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K := by
  classical
  set toRingHomInProof : Set (MvPolynomial (Fin (r + 1)) k) := {p | (∃ m, p.IsHomogeneous m) ∧ aeval x p = 0}
  have hIsHomogeneousIdentity_11 : ∀ p ∈ toRingHomInProof, ∃ m, p.IsHomogeneous m := fun p hp => hp.1
  have hAevalIdentity_149 : ∀ p ∈ toRingHomInProof, aeval x p = 0 := fun p hp => hp.2
  have hvan : ∀ q : MvPolynomial (Fin (r + 1)) k, (∀ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ toRingHomInProof y → aeval y q = 0) →
      aeval x q = 0 := fun q hq =>
    aevalEqZero_97 (E := E) (b := b) hxb aevalInProof_91 hAevalIdentity_149 (evalEqZero_53.2 fun y hy _ => hq y hy)
  have hy0 : ∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ toRingHomInProof y ∧ y b = 1 := by
    by_contra h
    push_neg at h
    have := aevalEqZero_97 (E := E) (ρ := ρ) (S := toRingHomInProof) (a := 1) hxb aevalInProof_91 hAevalIdentity_149
      (evalEqZero_53.2 fun y hy hyb => absurd hyb (h y hy))
    simp at this
  have hByIdentity_712 : MvPolynomialIsHomogeneousCondition_28 ρ toRingHomInProof E := by
    obtain ⟨y, hy, -⟩ := hy0
    refine ⟨⟨y, hy⟩, fun p q a c hp hq hpq => ?_⟩
    have hx := hvan _ hpq
    rw [map_mul] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact Or.inl fun y hy => hy.2 p ⟨⟨a, hp⟩, h⟩
    · exact Or.inr fun y hy => hy.2 q ⟨⟨c, hq⟩, h⟩
  obtain ⟨S', hHy2, hHy2_2, hsub, ⟨y1Impl, hy1, hHy2_3⟩, ⟨y2, hy2, hy2Impl⟩⟩ :=
    hW toRingHomInProof hIsHomogeneousIdentity_11 hByIdentity_712 fun y hy i => hy.2 _ ⟨hσ i, aevalInProof_84 i⟩
  obtain ⟨y0Impl, hNotLeIdentity_2, hTrdeg⟩ := hy0
  have hb' : ∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ S' y ∧ y b = 1 := ⟨y0Impl, hsub y0Impl hNotLeIdentity_2, hTrdeg⟩
  have hb0Impl : ∃ y : Fin (r + 1) → E, AevalConditionAevalCondition_2 ρ ∅ y ∧ y b = 1 := ⟨y0Impl, ⟨hNotLeIdentity_2.1, by simp⟩, hTrdeg⟩
  have hAevalIdentity_35 : ∀ p ∈ S', aeval x p = 0 := fun p hp => hvan p fun y hy => (hsub y hy).2 p hp
  haveI := isPrimeInProof_23 hρ (S := ∅) (by simp) hirr hb0Impl
  haveI := isPrimeInProof_23 hρ hHy2 hHy2_2 hb'
  let f : MvPolynomial (Fin (r + 1)) k →ₐ[k] Algebra.adjoin k (Set.range x) :=
    (aeval x).codRestrict _ fun p => by rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hs
    obtain ⟨p, rfl⟩ := hs
    exact ⟨p, rfl⟩
  have hRingHomIffAeval : ∀ a, a ∈ RingHom.ker f ↔ aeval x a = 0 := fun a => by
    rw [RingHom.mem_ker, ← Subalgebra.coe_eq_zero]
    rfl
  haveI : (RingHom.ker f).IsPrime := RingHom.ker_isPrime _
  have h0 : idealMvPolynomial_12 ρ ∅ E b < idealMvPolynomial_12 ρ S' E b := by
    refine lt_of_le_of_ne (fun a ha => evalEqZero_53.2 fun y hy hyb => evalEqZero_53.1 ha y ⟨hy.1, by simp⟩ hyb)
      fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ S', aeval y2 p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hy2Impl ⟨hy2, hc⟩
    obtain ⟨m, hm⟩ := hHy2 p hp
    refine qNotMem_3 hρ (S := ∅) (by simp) hirr hb0Impl hm (fun hvImpl => hpy (hvImpl y2 ⟨hy2, by simp⟩)) ?_
    rw [h]
    exact evalEqZero_53.2 fun y hy _ => hy.2 p hp
  have h1 : idealMvPolynomial_12 ρ S' E b < RingHom.ker f := by
    refine lt_of_le_of_ne (fun a ha => (hRingHomIffAeval a).2 (aevalEqZero_97 hxb aevalInProof_91 hAevalIdentity_35 ha)) fun h => ?_
    obtain ⟨p, hp, hpy⟩ : ∃ p ∈ toRingHomInProof, aeval y1Impl p ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hHy2_3 ⟨hy1.1, hc⟩
    obtain ⟨m, hm⟩ := hp.1
    refine qNotMem_3 hρ hHy2 hHy2_2 hb' hm (fun hvImpl => hpy (hvImpl y1Impl hy1)) ?_
    rw [h, hRingHomIffAeval]
    exact hp.2
  have hValueNeZero_22 : ξ b ≠ 0 := by
    intro h
    have := (mvPolynomialInProof_1029 (X b) 1 (isHomogeneous_X k b)).1 (by simp [h]) y0Impl hNotLeIdentity_2.1
    simp [hTrdeg] at this
  have hkerImpl : ∀ a, a ∈ idealMvPolynomial_12 ρ ∅ E b ↔ aeval (fun l => ξ l / ξ b) a = 0 := fun a => by
    rw [evalEqZero_53, hξ b hValueNeZero_22]
    exact ⟨fun h y hy hyb => h y ⟨hy, by simp⟩ hyb, fun h y hy hyb => h y hy.1 hyb⟩
  have hK : Algebra.trdeg k (MvPolynomial (Fin (r + 1)) k ⧸ idealMvPolynomial_12 ρ ∅ E b) ≤ Algebra.trdeg k K := by
    refine trdeg_le_of_injective (Ideal.Quotient.liftₐ _ (aeval fun l => ξ l / ξ b)
      fun a ha => (hkerImpl a).1 ha) ?_
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq_zero_iff_mem, hkerImpl]
    exact hq
  rw [trdegIdentity_14, ← (Ideal.quotientKerAlgEquivOfSurjective hf).trdeg_eq, ← one_add_one_eq_two, ← add_assoc]
  exact (add_le_add (addLeB_2 (trdegStrictBound_2 h1)) le_rfl).trans
    ((addLeB_2 (trdegStrictBound_2 h0)).trans hK)

end SubgroupOfCondition_3

end AbelianSetting
