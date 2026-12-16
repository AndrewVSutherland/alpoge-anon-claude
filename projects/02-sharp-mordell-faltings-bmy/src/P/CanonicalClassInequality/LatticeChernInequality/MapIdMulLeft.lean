import P.CanonicalClassInequality.LatticeChernInequality.Closed2
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section

variable {L Ω K Y : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup Y] [Module Ω Y]
  {t : Ω} {Λ : ValuationSubring K → Set Y}

theorem ClosedImpl.mprInProof (h : ClosedImpl Ω Λ) {V : ValuationSubring K} {b : Valuation Ω ℝ≥0} (hV : AlgebraMapCondition_2 b V) {S : Finset Y}
    {c : Y → Ω} (hc : ∀ s ∈ S, b (c s) ≤ 1) (hS : ∀ s ∈ S, s ∈ Λ V) : ∑ s ∈ S, c s • s ∈ Λ V :=
  Finset.sum_induction _ (· ∈ Λ V) (fun a b ha hb => (h V).2.1 a ha b hb) (h V).1 fun s hs =>
    (h V).2.2 _ (hV _ (hc s hs)) _ (hS s hs)

theorem expLenGt (hG : ProjectiveVarietiesCondition_2) (ht : ElimInrCondition L t) (h : ClosedImpl Ω Λ) (S : Finset Y)
    (hS : ∀ V, Over L Ω V → ∀ s ∈ S, s ∈ Λ V) :
    ValuationBoundUltrafilterCarrier Λ (fun b : FieldPointAbsoluteValueStrictData L t => expLen b.1 (S : Set Y)) (.span Ω (S : Set Y)) ∧
      ValuationConditionConjCondition (fun b : FieldPointAbsoluteValueStrictData L t => expLen b.1 (S : Set Y)) (.span Ω (S : Set Y)) S := by
  obtain ⟨g1, g2⟩ := hG L Ω t ht Y S
  refine ⟨⟨g1, fun b V hV φ hφ hn => ?_⟩, fun s hs => ⟨Submodule.subset_span hs, fun b => ?_⟩⟩
  · obtain ⟨c, hc, rfl⟩ := (g2 b φ hφ 1).mp hn
    exact h.mprInProof hV hc (hS V hV.over)
  · refine (g2 b s (Submodule.subset_span hs) 1).mpr ⟨fun z => if z = s then 1 else 0, fun z _ => ?_, ?_⟩
    · by_cases h : z = s <;> simp [h]
    · simp [ite_smul, Finset.mem_coe.mp hs]

theorem expLenBound (hG : ProjectiveVarietiesCondition_2) (ht : ElimInrCondition L t) (S : Finset Y) (f : Y →ₗ[Ω] Y) {ν : FieldPointAbsoluteValueStrictData L t → Y → ℝ≥0}
    {U : Submodule Ω Y} (hU : SubmoduleSpanCondition_2 ν U) (hS : ∀ s ∈ S, f s ∈ U ∧ ∀ b, ν b (f s) ≤ 1) :
    ∀ φ ∈ Submodule.span Ω (S : Set Y), f φ ∈ U ∧ ∀ b, ν b (f φ) ≤ expLen b.1 (S : Set Y) φ := fun φ hφ => by
  refine ⟨(Submodule.span_le (p := U.comap f)).mpr (fun s hs => (hS s hs).1) hφ, fun b => ?_⟩
  obtain ⟨c, hc, e⟩ := ((hG L Ω t ht Y S).2 b φ hφ _).mp le_rfl
  generalize expLen b.1 (S : Set Y) φ = r at hc
  rw [e, map_sum]
  refine sumLeR (hU.1 b) _ fun s hs => ?_
  rw [map_smul, symEq (hU.1 b) _ (hS s hs).1]
  exact ⟨U.smul_mem _ (hS s hs).1, (mul_le_of_le_one_right' ((hS s hs).2 b)).trans (hc s hs)⟩

theorem logBound_5 (b : FieldPointAbsoluteValueStrictData L t) (c : L) : b.1 (algebraMap L Ω c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (b.2.1 c hc).le

end

theorem closedInProof_25 : BaseLocalCondition_4 := by
  intro ⟨hC, hA⟩ hG ihInProof_3 iSupConstZero_2 germInProof_18 hNatural L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy J _ ⟨j₀⟩ S₀ S hW
  have := hx.closed
  obtain ⟨E, l, hL⟩ := iSupConstZero_2 L Ω K t x ht hx B hB F y hy
  have hD := germInProof_18 L Ω K t x ht hx B hB F y hy E l hL
  have boxSubmoduleZMod : ∀ j, rootsInProof (S j) := fun j => (hW j).2.1
  have n0 := (hW j₀).1
  obtain ⟨C, hClosureMembership⟩ := hNatural L Ω K t x ht hx B hB F y hy J S₀ S hW
  refine ⟨max C (inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K S₀) / 2 -
    integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => expLen b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F))), fun α => ?_⟩
  induction α using finsuppAddSingle with
  | h0 =>
    intro ν U hI hH
    have hP := subMembership_16 ihInProof_3 hL hW j₀ 0
    have e0 : subMembership K S₀ S 0 = isAlgClosedIsLocalRing K S₀ := by simp [subMembership, mono]
    have e1 : prodsImpl S₀ S 0 = S₀ := by simp [prodsImpl]
    rw [e0] at hP hI ⊢
    rw [e1] at hH
    obtain ⟨d1, d2⟩ := hD _ hP
    rw [(hL.cl _ n0).1, ← (hW j₀).2.2.1] at d1 d2
    have k := expLenBound hG ht S₀ LinearMap.id hI.1 hH
    have toFunFinsupp : U = Submodule.span Ω (S₀ : Set F) := le_antisymm (d2 ν U hI).1 fun φ h => (k φ h).1
    have k2Impl := submoduleEqBotIffLe hA ht (ν' := ν) LinearMap.id (hG L Ω t ht F S₀).1 (by rw [Submodule.map_id, ← toFunFinsupp]; exact hI.1)
      (fun b v hvImpl => (k v hvImpl).2 b) fun _ _ h => h
    rw [Submodule.map_id] at k2Impl
    refine ⟨toFunFinsupp ▸ d1, ?_⟩
    simp only [Finsupp.zero_apply, Nat.cast_zero, Finset.sum_const_zero, zero_add, mul_one]
    rw [toFunFinsupp]
    linarith [le_max_right C (inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K S₀) / 2 -
      integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => expLen b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]
  | h α j ih =>
    intro ν U hI hH
    obtain ⟨c, a, ha, h⟩ := hClosureMembership j
    obtain ⟨g1, g2⟩ := expLenGt hG ht (closedInProof_12 (subMembership K S₀ S α)) (prodsImpl S₀ S α) fun V hV s hs =>
      sMemSubMembership n0 boxSubmoduleZMod α hV hs
    obtain ⟨i1Impl, i2Impl⟩ := ih _ _ g1 g2
    obtain ⟨k1Impl, k2Impl⟩ := h α _ rfl _ ν _ U g1 i1Impl hI (expLenBound hG ht _ (LinearMap.mulLeft Ω a) hI.1 fun s hs => by
      have q : ∀ r : S j, algebraMap L Ω (c r) • (s * r) ∈ U ∧ ∀ b, ν b (algebraMap L Ω (c r) • (s * r)) ≤ 1 := fun r => by
        obtain ⟨q1Impl, q2Impl⟩ := hH (s * r) (by rw [prodsIdentity]; exact Finset.mul_mem_mul hs r.2)
        exact ⟨U.smul_mem _ q1Impl, fun b => by
          rw [symEq (hI.1.1 b) _ q1Impl]; exact mul_le_one' (logBound_5 b _) (q2Impl b)⟩
      have e : LinearMap.mulLeft Ω a s = ∑ r : S j, algebraMap L Ω (c r) • (s * r) := by
        rw [LinearMap.mulLeft_apply, ha, Finset.sum_mul]
        exact Finset.sum_congr rfl fun r _ => by rw [Algebra.smul_def]; ring
      rw [e]
      exact ⟨sum_mem fun r _ => (q r).1, fun b => sumLeR (hI.1.1 b) _ fun r _ => ⟨(q r).1, (q r).2 b⟩⟩) hH
    refine ⟨k1Impl, ?_⟩
    have e : ∑ i, ((α + Finsupp.single j 1 : J →₀ ℕ) i : ℝ) = ∑ i, (α i : ℝ) + 1 := by
      simp [Finset.sum_add_distrib, Finsupp.single_apply]
    rw [e]
    linarith [le_max_left C (inlIdentity_2 Ω y B (isAlgClosedIsLocalRing K S₀) (isAlgClosedIsLocalRing K S₀) / 2 -
      integralIdentity_2 (fun b : FieldPointAbsoluteValueStrictData L t => expLen b.1 (S₀ : Set F)) (.span Ω (S₀ : Set F)))]

end Arithmetic.Parshin.LatticeChernInequality
