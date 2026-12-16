import P.AbcPolynomialMethod.NullSpaceVanishing.CardPrimeCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialPrimeCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField ConstantTuple
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)
open modularFormCard

private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem algebraMapLeTotalDegree {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem leTransCard (hT : NumberFieldLogCondition) (h1 : PrimeDepCondition_7) (lamInProof_79 : PrimeDepCondition_12) (h1f : PrimeDepCondition_4) (h2 : ArithmeticAllDegreesFormCondition)
    (mulNegOfNegOfPos_8 : CardSubgroupElimCondition) (cardCondition_65 : CardCondition_14) (h9Impl : CardPrimeCondition) (h10Impl : CardPrimeCondition_4) (mulNegOfNegOfPos_7 : CardPrimeCondition_5) (h11Impl : ConstantSizeCIntermediateField)
    (hτ1 : E.ConstantHAbcStatementCondition.SubgroupElimCondition) (hopImpl : RulesConditionSubgroupElimCondition) (hslImpl : NumberFieldMvPolynomialCondition_24) (hV : NumberFieldCardCondition_5) (hR : NumberFieldPrimeCondition_12) :
    ConstantCConstantHCondition_2 := by
  intro B hM F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJImpl pl w g τ γ M hτ hplImpl hM0Impl hMJ
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1Impl
  obtain ⟨hk, hwf⟩ := mulNegOfNegOfPos_8 ι κ Unit n s k hι hκ hU hn hnk hs
  have hLeTransIdentity_20 : 1 ≤ constantSizeC k := le_trans hk1Impl hk.le
  have hcqImpl : ((E.constantC B k : ℕ) : ℝ) ≤ J := le_trans ((hT F).2.2.1 _) hJImpl
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < E.constantC B k from Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20)) hcqImpl
  obtain ⟨x, hA, hG, -⟩ := cardCondition_65 ι Unit s k hι hU hk1Impl hs (fun j _ => g j) τ γ (fun j _ => normFinrank (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hplImpl j hj).1, div_nonneg (logNonneg_3 _) hIdealEqBy.le, by rw [div_le_iff₀ hIdealEqBy]; linarith [(hplImpl j hj).2.2.1]⟩,
      (hplImpl j hj).2.2.2.1, by simpa using (hplImpl j hj).2.2.2.2⟩)
  have hBle : B (constantSizeC k) ≤ E.constantC B k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransIdentity_20)
  have hJ0Impl : sizeMvPolynomial (B (subgroupElim_2 ι κ Unit n s k x).k) F ≤ J := le_trans ((hT F).2.1 _ _ hBle) hJImpl
  have hM' : normFinrank M ≤ ((subgroupElim_2 ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, realInProof_60, hallImpl⟩ := hM F _ J (hwf x) (hopImpl ι κ n s k x) (hτ1 ι κ Unit n s k x hk1Impl) hJ0Impl M hM0Impl hM'
  refine ⟨q, hq, realInProof_60, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, σ, N, hpq, hCardIdentity_15, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (hV hslImpl h11Impl F ι κ n s k hι hκ hn hnk hs (B (constantSizeC k)) J pl w g τ γ M q y e ρ x hcqImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1, (hplImpl j hj).2.2.1⟩) hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, σ, hpq, hCardIdentity_15, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, oneLeExpExp⟩ := hR F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact mulNegOfNegOfPos_7 h1 lamInProof_79 h1f h2 h9Impl h10Impl h11Impl ι κ n s k hι hκ hn hnk hs p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => normFinrank (elimTraceEnd (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => normFinrank (w i) / J)
    (fun c => ⟨(algebraMapLeTotalDegree σ (ρ c)).trans (hρ c).1.1, oneLeExpExp c⟩) hkp hkN hPowBound_4
    (fun i => by show normFinrank (y (pl i)) / J = normFinrank (w i) / J; rw [hQQ_2 i i.2]) hG (hThree _ hrep) hA

end Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
