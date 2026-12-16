import P.ShafarevichVarieties.AlternantForms.DeriveConstantRatioFlowData
import P.ShafarevichVarieties.AlternantForms.SubmatrixNeZero

noncomputable section

open MvPolynomial IsLocalRing SmoothHypersurfaces

namespace ProjectiveVarieties

theorem stabInProof_24 : InrGtFlowData → ValuationSubringSubgroupCondition → ValuationSubringPerfectField → IsAlgClosedMatrixCondition_2 → IsAlgClosedValuationPrimesCondition → IsAlgClosedMatrixCondition → Stab := by
  intro evalEqPow fl sf hu ht hj s N d
  obtain ⟨q₁, p₁, hu⟩ := hu s N d
  obtain ⟨q₂, p₂, ht⟩ := ht s N d
  refine ⟨q₁ * q₂, Nat.mul_pos p₁ p₂, ?_⟩
  intro n a b k _ F hq ha hd hF h0 hM
  let E := AlgebraicClosure k
  have hCoeffEqPolynomial : ((q₁ * q₂ : ℕ) : E) ≠ 0 := by
    rw [← map_natCast (algebraMap k E)]
    exact (map_ne_zero _).2 hq
  rw [Nat.cast_mul] at hCoeffEqPolynomial
  have mm := (evalEqPow.aevalInProof s N k F).2.2.2.2.2.1 E (algebraMap k E)
  have hF' : SupportElimInrCondition d (map (algebraMap k E) F) := mm.2.2.2.2 d hF
  have f1 : SubgroupConditionComapCondition n d a b ⊤ F := ((fl s N n d a b k ⊤ F hF).1 h0).2 hM
  have f2 : SubgroupConditionComapCondition n d a b ⊤ (map (algebraMap k E) F) :=
    ((fl s N n d a b k ⊤ F hF).2.2 f1).2.2 E ⊤ (by
      ext x
      simp [ValuationSubring.mem_comap])
  have hY : ∀ Y : Matrix (Fin N) (Fin N) E, instMulActionInProof Y (map (algebraMap k E) F) = 0 → Y = 0 := by
    intro Y hY
    obtain ⟨g, y, Z, hZImpl, rfl, h1, h2⟩ := hj s N d E _ Y hF' hY
    have hG : SupportElimInrCondition d (aevalInProof g.val (map (algebraMap k E) F)) := ((evalEqPow.aevalInProof s N E _).2.2.2.1 d hF').1 g.val
    have f3Impl := ((fl s N n d a b E ⊤ _ hF').2.2 f2).2.1 1 g (map_one _) fun i j =>
      ⟨ValuationSubring.mem_top _, ValuationSubring.mem_top _⟩
    rw [C_1, one_mul] at f3Impl
    have hT : valuationPrimes (aevalInProof g.val (map (algebraMap k E) F)) := by
      intro K _ _ O _ h hO hh i j
      have hK := ((evalEqPow.aevalInProof s N E _).2.2.2.2.2.1 K (algebraMap E K)).2.2.2.2 d hG
      have f4 := ((fl s N n d a b E ⊤ _ hG).2.2 f3Impl).2.2 K O (by
        ext x
        exact ⟨fun _ => ValuationSubring.mem_top _, fun _ => hO x⟩)
      have f5 := ((fl s N n d a b K O _ hK).2.2 f4).1
      refine ((sf s N n d a b K O _ 1 h ha hd hK f4 ?_).2 rfl i j).1
      rw [Units.val_one, C_1, one_mul, hh]
      exact f5
    rw [hu E _ Z (left_ne_zero_of_mul hCoeffEqPolynomial) hG hT hZImpl h2, ht E _ y (right_ne_zero_of_mul hCoeffEqPolynomial) hG hT h1]
    simp
  refine OfInjOnFinsuppAntidiagTheory.submatrixNeZero_2 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) F).coeff α) fun y hy => ?_
  funext q
  have h1 : instMulActionInProof (Matrix.of fun i j => y (i, j)) F = 0 := eq_zero_iff.2 fun α =>
    ((evalEqPow.aevalInProof s N k F).2.2.2.2.2.2.1 (Matrix.of fun i j => y (i, j)) (fun _ => α) q).trans (hy α)
  have h2 := hY _ (by rw [← mm.2.1, h1, map_zero])
  exact (map_eq_zero (algebraMap k E)).1 (congrFun (congrFun h2 q.1) q.2)

end ProjectiveVarieties
