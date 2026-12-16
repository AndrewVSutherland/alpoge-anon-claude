import P.BombieriLangHeights.HeightTransferSites.FinsumNonnegBasis
import P.BombieriLangHeights.HeightTransferSites.Chart2

namespace Arithmetic.HeightTransfer

open MvPolynomial NumberField Height Module AbcStatement V.EffectiveForm

theorem bGtSec : LiftConeCondition_2 := by
  intro G₀ G G' le hL bGt impArithmeticGt g M r N m k B e p X q hd hX hm ne hq hs sec F _ _ y hy
  have hG := hL.1
  have up : ∀ i, g ≤ G^[i] g := fun i => hG.bLePow i g
  have two : g + 2 ≤ G^[1] g := hG.addBound_4 g
  have hM := hd.1
  have hn := X.dimBound
  let P := ValuationNatAbsCondition.evalEqZero X.one X.top X.D (fun j => (hd.2.1 j).1) ne
  have comp : ∀ (R : Type) [One R] (w : Fin (M + 1) → R), ValuationNatAbsCondition.inlMemCone X.x w ∘ X.T = w ∘ X.T := fun R _ w =>
    funext fun i => ValuationNatAbsCondition.ifNegEq w (X.valueNeZero_181 i)
  have size : ∀ b, AlgOfSize g (X.x ∘ X.T) (ValuationNatAbsCondition.inlMemCone X.x X.x b) := fun b => by
    obtain ⟨c, -, hc⟩ := ValuationNatAbsCondition.existsOne X.one b
    rw [hc _ _ X.one]
    exact hX c
  have cardFactorial : ∀ {s}, Bounded g s → Bounded (G^[5] g) (ValuationNatAbsCondition.aevalElim X.x s) := fun h =>
    boundedDegree (hG.up (hG.add_memInProof (up 0) (by simp)) (by norm_num)) (ValuationNatAbsCondition.addSubgroupInProof_10 h)
  have quot : ∀ i, QuotOfSize (G^[5] g) (ValuationNatAbsCondition.inlMemCone X.x X.x) (aeval X.x (p i) * q / X.addLeCard (X.x ∘ X.T) ^ m) := by
    intro i
    have h₄ : AlgOfSize (G (G^[3] g)) X.indepInProof_4.y (aeval X.x (p i) * q / X.addLeCard (X.x ∘ X.T) ^ m) := by
      refine (bGt.2.1 X.indepInProof_4 _ (Option (Fin (M + 1)))).1 (fun o => o.elim q X.x) _ ?_
        ⟨rename some (p i) * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.T c))) ^ m, 1, ?_, boundedDegreeMvPolynomial_2,
          by simp, ?_⟩
      · rintro (_ | b)
        exacts [algOfSize (up 3) hs, algOfSize (up 3) (hX b)]
      · refine boundedDegree ?_ (boundedDegree_3 (boundedDegree_3 (boundedDegreeRename (hd.2.2 i) _) (boundedDegreeMvPolynomial _)) (boundedDegree_4
          ((boundedDegree_2 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => boundedDegreeMvPolynomial _).2 m))
        refine hG.add_memInProof (hG.up (le_trans (by omega) two) (by norm_num)) (hG.mulLeMax (le_trans (by omega) two) ?_)
        simpa using le_trans (show X.n ≤ g + 2 by omega) two
      · rw [X.prodIdentity_39]
        simp [aeval_rename, Function.comp_def]
    have h₅ : G (G (G^[3] g)) = G^[5] g := by simp only [Function.iterate_succ_apply']
    have factorialBound : g + 2 ≤ G (G^[3] g) := (hG.up two (by norm_num)).trans (hG.valuationStrictBound_2 _).le
    rw [← h₅]
    exact bGt.2.2.2.2.1 X.indepInProof_4 _ _ _ _ ⟨(Fintype.card_fin _).trans_le (le_trans (by omega) factorialBound),
      (Fintype.card_fin _).trans_le (le_trans (by omega) factorialBound), fun b => algOfSize (le_trans (by omega) factorialBound) (size b)⟩
      h₄ (P.hIntermediateFieldEqTop.ge trivial)
  have h₀ := ValuationNatAbsCondition.mvPolynomialEqZero_3 hy
  have h₁ := ValuationNatAbsCondition.valuationEqOne_15 hy X.one
  have key := impArithmeticGt (G^[5] g) P X.T m k N (fun i => aeval X.x (p i) * q) (fun i => ValuationNatAbsCondition.aevalElim X.x (p i)) q⁻¹
    ⟨⟨le_trans (show M + r ≤ g by omega) (up 5), by rw [show P.x ∘ X.T = _ from comp _ _]; exact X.basis.1,
      fun b => by rw [show P.x ∘ X.T = _ from comp _ _]; exact algOfSize (up 5) (size b),
      fun j => cardFactorial (hd.2.1 j).2⟩, hG.up (hG.add_memInProof (i := 0) hm (show N ≤ g by omega)) (by norm_num),
      fun i => by rw [show P.x ∘ X.T = _ from comp _ _]; exact quot i⟩
    (fun i O b hO hb => by
      obtain ⟨c, hc, e₁, e₂, e₃⟩ := ValuationNatAbsCondition.chartImpl X.one O b hb
      obtain ⟨u, u₁, lamSubmodule, u₃⟩ := sec i O c hO hc e₂
      exact ⟨u, u₁, by rwa [← e₁] at lamSubmodule, fun ⟨j, hj⟩ => u₃ ⟨j, by rwa [← e₃]⟩⟩)
    (fun i => cardFactorial (hd.2.2 i)) (fun i => by
      rw [show aeval P.x (ValuationNatAbsCondition.aevalElim X.x (p i)) = _ from ValuationNatAbsCondition.aevalIdentity_168 (fun _ h => h) _]
      field_simp)
    F (ValuationNatAbsCondition.inlMemCone X.x y) (ValuationNatAbsCondition.specialisesGtElim hy)
  set d := finrank ℚ F
  have hb : G₀ (G^[5] g + d) ≤ G^[7] (g + d) := (le _).trans (hG.powBoundInProof_4 (hG.add_memInProof
    (hG.powLeSize le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.bLePow 5 _))))
  refine key.imp (fun h => exceptionalInProof (hL.le hb (by norm_num)) (by rwa [comp] at h)) fun h => ?_
  have hc : P.heightOneSpectrumValuation (ValuationNatAbsCondition.inlMemCone X.x y) = count B e y / d := by
    simp only [Pair.heightOneSpectrumValuation, count, P, ValuationNatAbsCondition.aevalIdentity_168 h₀, ValuationNatAbsCondition.powIff_12 _ X.one h₀ h₁]
    rfl
  simp only [ValuationNatAbsCondition.aevalIdentity_168 h₀] at h
  rw [hc, ValuationNatAbsCondition.logHeightIdentity_15 h₀ h₁] at h
  have hd₀ : (0 : ℝ) < d := Nat.cast_pos.2 finrank_pos
  have hb' : (d * G₀ (G^[5] g + d) : ℝ) ≤ G' (g + d) := by
    exact_mod_cast hL.le (hG.mulLeMax ((Nat.le_add_left _ _).trans (hG.bLePow 7 _)) hb) (by norm_num)
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
  have := mul_le_mul_of_nonneg_right hε (logHeight_nonneg y)
  rw [div_le_iff₀ hd₀] at h
  refine h.trans (le_trans (le_of_eq ?_) (show m * (count B e y + Real.log |(discr F : ℝ)|) +
    (k + 1 / ((G^[5] g : ℕ) + 1)) * logHeight y + d * G₀ (G^[5] g + d) ≤ _ by linarith))
  field_simp
  ring

end Arithmetic.HeightTransfer
