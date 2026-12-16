import P.CanonicalClassInequality.IntersectionPairing.LeadInter

noncomputable section

namespace Arithmetic.Parshin.Inter

open Module FunctionFieldCurves IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

theorem derivationIdentityHM : FamCondition_4 := by
  intro k l hF hG hN L Ω F _ _ _ _ _ _ t ht ι _ s hs0 b
  have hC := k.aevalEqAlgebraMap
  obtain ⟨X⟩ := k.derivationIdentity (Ω := Ω) (F := F)
  obtain ⟨Φ, hs⟩ := laLeOne hs0
  obtain ⟨S, M, hM', hΦ, -⟩ := l.redInProof_9 L Ω F t ht X b Φ
  have hM := hM'.pre
  obtain ⟨f1, -, f3Impl, -⟩ := hF L Ω F t ht ι s hs0
  obtain ⟨g1, -, -, subgroupInProof_2, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
  have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
  refine ⟨fun c => ?_, fun n => ⟨?_, fun φ hφ => ⟨(n1 n φ hφ).2, fun x => ?_, fun Φ σ hs hσ => ?_⟩⟩⟩
  · rw [(n1 1 _ (by simpa using f3Impl c)).1]
    refine Finset.sup_le fun i _ => div_le_one_of_le₀ ?_ zero_le'
    simp only [Nat.cast_one, zpow_one, (subgroupInProof_2 i).2]
    refine (M.v i).map_sum_le fun e _ => ?_
    rw [map_mul, hM.ext]
    exact (mul_le_of_le_one_left' (b.algebraMapLeOne_2 _)).trans
      (Finset.le_sup (f := fun e => M.v i (s e)) (Finset.mem_univ e))
  · exact ((l.one L Ω F t ht X b S M hM _ (((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).1).2.2.2.2.2 _
      (hC.ratFunc_5 Ω F _)).congr fun φ hφ => (n1 n φ hφ).1.symm
  · rcases eq_or_ne φ 0 with rfl | h0
    · have := x.algebraMapEqC hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 0
      rw [map_zero] at this
      simp [this]
    obtain ⟨c, -, c2, c3Impl⟩ := (n1 n φ hφ).2 h0
    obtain ⟨r1, r2, -⟩ := (l.rings L Ω F t ht X b S M hM).1 x
    obtain ⟨i, a, ha, e⟩ := c3Impl _ r2
    obtain ⟨a1, a2⟩ := (r1 a).1 ha
    have hp := x.aevalIffNeZero hC.ratFunc_3
    have a3 : x.oneLeFinrank 0 (s i / x.aevalIff_4 ^ low s x) := by
      have := x.algebraMapInProof_3 hC.unfoldVAdd ((f1 x).2.1 i) (b := x.aevalIff_4 ^ (-low s x)) (m := -low s x) (Or.inr (by
        rw [x.valuationIdentityIdentity hC.unfoldVAdd hp, x.evalIdentity_6 hC.ratFunc_3, mul_one]))
      rwa [add_neg_cancel, zpow_neg, ← div_eq_mul_inv] at this
    have a4Impl := x.powMem hC a3 n
    rw [← c2, show φ / x.aevalIff_4 ^ (n * low s x) = c • (a * (s i / x.aevalIff_4 ^ low s x) ^ n) by
      rw [e, mul_comm (n : ℤ), zpow_mul, zpow_natCast, div_pow, smul_div_assoc, mul_div_assoc],
      x.algebraMapIdentity_12 hC c (by simpa using x.algebraMapInProof_3 hC.unfoldVAdd a1 a4Impl),
      x.algebraMapInProof_2 hC.unfoldVAdd hC.addValuationWithTop hC.ratFunc hC.ratFunc_2 a1 a4Impl, x.valuationEqUnder hC a3, map_mul, map_mul, map_pow]
    exact mul_le_mul_right ((mul_le_of_le_one_left' a2).trans (pow_le_pow_left₀ zero_le'
      (Finset.le_sup (f := fun e => b.1 (x.val (s e / x.aevalIff_4 ^ low s x))) (Finset.mem_univ i)) n)) _
  · obtain ⟨S, M, r, hM, hΦ, hr⟩ := hσ.2.2 b
    obtain ⟨g1, -, -, subgroupInProof_2, -⟩ := hG L Ω F t ht X b S M hM ι s Φ hs hΦ
    have n1 := hN L Ω F t ht X b S M hM ι s Φ hs hΦ
    have p := fun n i => ((((l.mul L Ω F t ht X b S M hM).2 _ g1).1 n).2.2 i).2.2
    have oneBound := (l.one L Ω F t ht X b S M hM _ g1).2.2.1
    have hr' : ∀ i, M.v i σ / arithmeticInProof_21 M (epsilonRange M s) i = r := fun i => by
      rw [hr i, ← (subgroupInProof_2 i).2, mul_div_cancel_right₀ _ (oneBound i)]
    have := S.pos
    have hm : σ * φ ∈ pImpl Ω ((n + 1) • aMemB Ω s) := (hC.placeCondition Ω F _ _).2 fun x => by
      have := x.algebraMapInProof_3 hC.unfoldVAdd ((hC.placeCondition Ω F _ _).1 hσ.2.1 x) ((hC.placeCondition Ω F _ _).1 hφ x)
      rwa [succ_nsmul', Finsupp.add_apply, neg_add]
    rw [(n1 _ _ hm).1, (n1 1 σ (by simpa using hσ.2.1)).1, (n1 n φ hφ).1]
    simp only [univSup_3, p]
    simp only [zpow_natCast, pow_one, hr', Finset.sup_const Finset.univ_nonempty, NNReal.mul_finset_sup,
      map_mul, pow_succ' _ n, mul_div_mul_comm]

end Arithmetic.Parshin.Inter
