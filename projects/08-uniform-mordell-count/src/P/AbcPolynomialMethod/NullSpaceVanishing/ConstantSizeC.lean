import P.AbcPolynomialMethod.NullSpaceVanishing.ArithmeticConstantTupleCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.CardConstantSizeCCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial

theorem ltOfLtOfLeMulPos (hf : CardCondition_14) (hvImpl : CardMvPolynomialCondition_18) (hs : MvPolynomialCardCondition_23) (h11Impl : ConstantSizeCIntermediateField) : CardMvPolynomialCondition_20 := by
  intro ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg Q J z ρ u g τ γ hJImpl hH
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos Q) (oneLeConstantSizeC k)) hJImpl
  obtain ⟨hz, hρ, hu⟩ := hH
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨by
    by_contra h
    push_neg at h
    have h0 : 0 ≤ intLogHeight (z l) := Real.log_nonneg (le_max_left _ _)
    have : τ l * J < 0 := mul_neg_of_neg_of_pos h hIdealEqBy
    linarith [(hz l).1], (hz l).2⟩
  obtain ⟨x, hA, hG, hMvPolynomialEqK⟩ := hf ι φ s k c1 c3Impl (by omega) dvdRflAlg g τ γ (fun j f => intLogHeight (eval z (u j f)) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hu j hj).1 f).2.1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hu j hj).1 f).2.2.2]⟩, (hu j hj).2.2.1, (hu j hj).2.2.2⟩)
  exact ⟨x, hvImpl hs h11Impl ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg Q J z ρ u g τ γ x hJImpl ⟨hz, hρ, hu⟩ hA
    (fun i f hi => ((hMvPolynomialEqK i f).1 hi).2), hA, hG⟩

theorem memMapLeRfl (h1 : MvPolynomialAlgebraicNumbers) (lamInProof_79 : PrimeDepCondition_11) (h1f : PrimeDepCondition_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCondition) (cardCondition_65 : CardCondition_14) (mulNegOfNegOfPos_10 : CardMvPolynomialCondition_18) (mulNegOfNegOfPos : MvPolynomialCardCondition_23) (h9Impl : CardMvPolynomialCondition) (h10Impl : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCondition)
    (h11Impl : ConstantSizeCIntermediateField) : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), CardConstantSizeCCondition_2 ι κ φ n s k := by
  intro ι κ φ _ _ _ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg
  obtain ⟨hk, hwf⟩ := mulNegOfNegOfPos_8 ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg
  refine ⟨univToList_3 ι κ φ n s k, ?_, ?_⟩
  · intro T hT
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hT
    exact ⟨hwf x, hk, le_rfl⟩
  · intro Q J z ρ u g τ γ hJImpl hH
    obtain ⟨x, hV, hF⟩ := ltOfLtOfLeMulPos cardCondition_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos h11Impl ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg Q J z ρ u g τ γ hJImpl hH
    refine ⟨subgroupElim_2 ι κ φ n s k x, List.mem_map.2 ⟨x, by simp, rfl⟩, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u, hV, ?_⟩
    intro p _ N hp hN hPowBound_4 hR
    exact mulNegOfNegOfPos_7 h1 lamInProof_79 h1f h2 h9Impl h10Impl h11Impl ι κ φ n s k c1 c2 c3Impl ofNatCond ofNatCond_2 dvdRflAlg z ρ u g τ γ x p N _ _
      (fun i f => intLogHeight (eval z (u i f)) / J) (fun c => ⟨(hH.2.1 c).1.1, by rw [(hH.2.1 c).2]; exact dvd_zero _⟩)
      (fun j hj f => ((hH.2.2 j hj).1 f).1.1) hp hN hPowBound_4 (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hF.2 hR hF.1

theorem constantSizeCInProof_6 (h1 : MvPolynomialAlgebraicNumbers) (lamInProof_79 : PrimeDepCondition_11) (h1f : PrimeDepCondition_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCondition) (cardCondition_65 : CardCondition_14) (mulNegOfNegOfPos_10 : CardMvPolynomialCondition_18) (mulNegOfNegOfPos : MvPolynomialCardCondition_23) (h9Impl : CardMvPolynomialCondition) (h10Impl : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCondition)
    (h11Impl : ConstantSizeCIntermediateField) : CardConstantSizeCCondition constantSizeC :=
  constantSizeCInProof_5 (memMapLeRfl h1 lamInProof_79 h1f h2 mulNegOfNegOfPos_8 cardCondition_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos h9Impl h10Impl mulNegOfNegOfPos_7 h11Impl)

theorem constantSizeCInProof_4 (h1 : MvPolynomialAlgebraicNumbers) (lamInProof_79 : PrimeDepCondition_11) (h1f : PrimeDepCondition_5) (h2 : C2Impl) (mulNegOfNegOfPos_8 : CardSubgroupElimCondition) (cardCondition_65 : CardCondition_14) (mulNegOfNegOfPos_10 : CardMvPolynomialCondition_18) (mulNegOfNegOfPos : MvPolynomialCardCondition_23)
    (mulNegOfNegOfPos_9 : ArithmeticConstantTupleCondition) (mulNegOfNegOfPos_3 : CardPrimeCondition_2) (mulNegOfNegOfPos_2 : MvPolynomialPrimeCondition_2) (mulNegOfNegOfPos_4 : CardMvPolynomialCondition_6) (mulNegOfNegOfPos_5 : CardMvPolynomialCondition_7) (mulNegOfNegOfPos_6 : CardMvPolynomialCondition_8) (h10Impl : evalDistinct_5) (mulNegOfNegOfPos_7 : EvalDistinctCardCondition) (h11Impl : ConstantSizeCIntermediateField) :
    CardConstantSizeCCondition constantSizeC :=
  constantSizeCInProof_6 h1 lamInProof_79 h1f h2 mulNegOfNegOfPos_8 cardCondition_65 mulNegOfNegOfPos_10 mulNegOfNegOfPos (mulNegOfNegOfPos_9 h1f h11Impl mulNegOfNegOfPos_3 mulNegOfNegOfPos_2 mulNegOfNegOfPos_4 mulNegOfNegOfPos_5 mulNegOfNegOfPos_6) h10Impl mulNegOfNegOfPos_7 h11Impl

end Arithmetic.ConstantTuple
