import P.CanonicalClassInequality.LatticeChernInequality.FixedDegree
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem degGenus : GroundAvoidsCentersCondition := by
  intro ⟨hC, hA⟩ hclInProof L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N hP
  have hd := hL.deg N hP.1
  have hg : 2 * (genusImpl Ω F : ℤ) ≤ (E N).asIdealEqP := by have := hP.2; rw [hd] at this; exact_mod_cast this
  refine ⟨by rw [rangeInclusion, hd]; exact_mod_cast hC.ratFunc_10 Ω F _ (by omega), fun ν U hI => ?_⟩
  have key : ∀ (b : FieldPointAbsoluteValueStrictData L t), ∀ a ∈ U, a ∈ pImpl Ω (E N) ∧
      ∀ P : PlaceImpl Ω F, b.1 (P.val (a * P.aevalIff_4 ^ E N P)) ≤ l N P b * ν b a := fun b a ha => by
    by_cases h0 : a = 0
    · refine ⟨h0 ▸ zero_mem _, fun P => ?_⟩
      rw [h0, zero_mul, ← map_zero (algebraMap Ω F), P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2]
      simp
    obtain ⟨c, c0, hc⟩ := cDistinct_5 (hI.1.1 b) ha h0
    obtain ⟨h1, h2⟩ := hL.val N hP.1 b (c⁻¹ • a) fun V hV => hI.2 b V hV _ (U.smul_mem _ ha) (by
      rw [symEq (hI.1.1 b) _ ha, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    refine ⟨by simpa [c0] using (pImpl Ω (E N)).smul_mem c h1, fun P => ?_⟩
    have e : a * P.aevalIff_4 ^ E N P = algebraMap Ω F c * (c⁻¹ • a * P.aevalIff_4 ^ E N P) := by
      rw [← mul_assoc, ← Algebra.smul_def, smul_inv_smul₀ c0]
    rw [e, P.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 (P.algebraMapInProof_4 hC.ratFunc c) (aevalIff_24 hC h1 P),
      P.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2, map_mul, hc, mul_comm]
    exact mul_le_mul' (h2 P) le_rfl
  obtain ⟨b₀, -⟩ := hclInProof L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  exact ⟨fun a ha => (key b₀ a ha).1, fun b a ha => (key b a ha).2⟩

theorem valuationSubringMemTop : BaseLocalCondition_5 := by
  intro ⟨hC, hA⟩ hclInProof hTopInProof_11 iSupConstZero_2 germInProof_18 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy Y ι _ _ _ _ Λ p N ν U hG hI
  obtain ⟨E, l, hL⟩ := iSupConstZero_2 L Ω K t x ht hx B hB F y hy
  have hD := germInProof_18 L Ω K t x ht hx B hB F y hy E l hL
  obtain ⟨b₀, -⟩ := hclInProof L Ω t ht ⊤ fun _ => ValuationSubring.mem_top _
  obtain ⟨ν', U', e1, e2, h⟩ := hTopInProof_11 L Ω t ht Y F ι ν U p hI.1 fun φ hφ h0 => by
    by_contra hn
    obtain ⟨c, c0, hc⟩ := cDistinct_5 (hI.1.1 b₀) hφ hn
    have := hI.2 b₀ ⊤ (fun _ _ => ValuationSubring.mem_top _) _ (U.smul_mem c⁻¹ hφ) (by
      rw [symEq (hI.1.1 b₀) _ hφ, ← hc, map_inv₀, inv_mul_cancel₀ (by simpa using c0)])
    have := (hG ⊤ overValuationSubring_2 _ this).1 fun i => by rw [map_smul, h0, smul_zero]
    exact hn (by simpa [c0] using this)
  have hinImpl : ∀ i, ValuationBoundUltrafilterCarrier (aevalNeIdeal F (N i)) (ν' i) (U' i) := fun i => ⟨(h i).1, fun b V hV a ha hn => by
    obtain ⟨φ, m1, prodEqMul, rfl, maxLeMaxRightMap⟩ := (h i).2.2 b a ha
    exact (hG V hV.over φ (hI.2 b V hV φ m1 (maxLeMaxRightMap ▸ hn))).2 i prodEqMul⟩
  refine ⟨ν', U', e1, e2, fun i => ⟨hinImpl i, (h i).2.1⟩, fun hP => ?_⟩
  have le : ∀ i, (finrank Ω (U' i) : ℝ) ≤ rangeInclusion t y B (N i) := fun i => by
    have := hC.ratFunc_5 Ω F (E (N i))
    rw [← (hD _ (hP i)).1]
    exact_mod_cast Submodule.finrank_mono ((hD _ (hP i)).2 _ _ (hinImpl i)).1
  rw [e1]
  push_cast
  exact ⟨Finset.sum_le_sum fun i _ => le i, fun e i =>
    (Finset.sum_eq_sum_iff_of_le fun i _ => le i).mp e i (Finset.mem_univ i)⟩

end Arithmetic.Parshin.LatticeChernInequality
