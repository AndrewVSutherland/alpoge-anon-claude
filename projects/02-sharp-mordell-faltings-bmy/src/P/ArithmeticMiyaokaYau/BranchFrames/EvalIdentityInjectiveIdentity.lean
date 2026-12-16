import P.ArithmeticMiyaokaYau.BranchFrames.Tangent2
import P.ArithmeticMiyaokaYau.BranchFrames.AuxNatCast
import P.ArithmeticMiyaokaYau.BranchFrames.SubmoduleSpan

noncomputable section

namespace Arithmetic.Parshin.DataImpl

open Module FunctionFieldCurves IntermediateField SpecialisationHeights UnivFilterCondition Filter DynamicalSetting Val
open scoped Classical NNReal

theorem evalIdentityInjectiveIdentity : PointsFrameConditionCondition := by
  intro hp toPArithmeticAction evalIdentity_4 en injectiveIdentity aevalMemSubmodule inrLeValuation le g L
  obtain ⟨A, hA, aevalMemSubmodule⟩ := aevalMemSubmodule L
  refine ⟨g * A, by positivity, fun K _ _ _ X s b V hb hL ⟨f, Z, h1, h2, h3⟩ => ?_⟩
  have hf : BijectiveOfRealCondition X 1 f := ⟨h1, h2⟩
  obtain ⟨M, Q, hQ⟩ := en AlgebraicClosureCarrier K X s b hb L
  obtain ⟨Z', V', -, hV⟩ := (le K X s g L b hb hL).2 f hf
  obtain ⟨p1, -, p2⟩ := evalIdentity_4 AlgebraicClosureCarrier K X s b hb L 1 M Q g f one_pos hL hQ (BijectiveOfRealCondition.zModIff hf)
  obtain ⟨r1, r2⟩ := toPArithmeticAction AlgebraicClosureCarrier (Fin M) g (valuationBound_9 Q f)
  obtain ⟨σ, hσ⟩ := r1.mp (p1 h1)
  obtain ⟨E, _, _, _, T, hE, hZImpl⟩ := algebraMapEqZero_2 hp
    (insert ((valuationBound_9 Q f).submatrix id σ).det (Finset.univ.image b ∪ (Z ∪ Z')))
  obtain ⟨-, s1, s2, s3Impl, s4Impl⟩ := injectiveIdentity E T
  have hr (j : Fin g) : submonoidAbsoluteValue T (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ∧
      T.disjointUnionImpl (fun v => -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l))) ≤ finrank ℚ E * (A * (ht b + 1)) := by
    obtain ⟨-, h4, i, i', l, h5, h6Impl⟩ : Q (σ j) ∈ normLePow X b L := hQ ▸ ⟨_, rfl⟩
    exact aevalMemSubmodule E T s b i i' l _ (by unfold AtTopMeasureCondition at hL; omega) h5 (fun i => hZImpl _ (by simp)) h6Impl h4
  obtain ⟨a1, a2⟩ := s4Impl _ (hZImpl _ (Finset.mem_insert_self _ _))
  obtain ⟨b1Impl, b2Impl⟩ := s2 _ (-1) a1
  obtain ⟨c1, c2⟩ := s3Impl (Fin g) _ fun j => (hr j).1
  obtain ⟨d1, d2, -⟩ := s1 _ _ b1Impl c1
  have key (v : AbsoluteValue AlgebraicClosureCarrier ℝ) : -Real.log (placeInProof_2 v X b L 1 f) ≤ -1 * Real.log (v ((valuationBound_9 Q f).submatrix id σ).det) +
      ∑ j, -Real.log (⨅ l, v ((Q (σ j)).val X.x - b l)) := by
    have pos (j) : 0 < wt v b (fun j => (Q j).val X.x) 1 j := by
      obtain ⟨c, h, h'⟩ := (p2 v).1 j
      exact h' ▸ v.pos h
    have := Real.log_le_log (mul_pos (v.pos hσ) (Finset.prod_pos fun j _ => pos (σ j)))
      ((r2 v _ fun j => (pos j).le).2.1 σ)
    rw [Real.log_mul (v.pos hσ).ne' (Finset.prod_pos fun j _ => pos (σ j)).ne',
      Real.log_prod fun j _ => (pos (σ j)).ne', ← inrLeValuation AlgebraicClosureCarrier K X s b hb L 1 M Q g f one_pos hL hQ (BijectiveOfRealCondition.zModIff hf) v] at this
    simp only [wt, pow_one] at this
    rw [Finset.sum_neg_distrib]
    linarith
  have := (h3 E T fun a ha => hZImpl a (by simp [ha])).trans ((s1 _ _ (hV E T fun a ha => hZImpl a (by simp [ha])).1 d1).2.2 0
    (fun v => by simpa using key _) fun v => key _)
  rw [d2, b2Impl, a2, c2] at this
  have h7 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => (hr j).2
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h7
  exact le_of_mul_le_mul_left (by linarith) hE

end Arithmetic.Parshin.DataImpl
