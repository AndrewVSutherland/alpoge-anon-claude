import P.AbcPolynomialMethod.NullSpaceVanishing.DepXDepSubfield
import P.AbcPolynomialMethod.NullSpaceVanishing.FoundationsLemmas
import P.AbcPolynomialMethod.TowerConstants.CardCondition2
import P.AbcPolynomialMethod.NullSpaceVanishing.LeTransLtOfLtOfLe
import P.AbcPolynomialMethod.TowerConstants.FactorialBoundPowLePowRight

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2 Arithmetic.AllDegreesForm.KeepKeepData modularFormCard

private theorem logNonneg_3 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : 0 ≤ normFinrank x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (Nat.cast_nonneg _)

private theorem algebraMapLeTotalDegree {ι R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

theorem letITransLeGt {e₀ n a : ℕ} {B : ℕ → ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a) (hM : CardCondition_10 e₀ n (5 * a ^ 2) (B (5 * a ^ 2))) :
    NumberFieldCardCondition_4 (fun F _ _ ι κ _ _ => NormFinrankPrimeCondition_2 F ι κ) e₀ n a (towerConstantsMax n B a) := by
  intro F _ _ ι κ _ _ s k J hAlgebraMapEqPowerSeries hLtInProof_12 hsa hak hJImpl pl w g τ γ M hτ hplImpl hM0Impl hMJ
  letI := RationalAbc.factorialBoundPowLePowRight a a n
  have a1 : 1 ≤ a := hn.trans_le hna
  have hL : toAffinePoint_2 ι κ Unit n s k := RationalAbc.powBoundLeRfl hAlgebraMapEqPowerSeries hLtInProof_12 (by simpa using a1) a1 hak hn (hna.trans hak)
    (hsa.trans hak) (E := (4 * a + 14) * ((2 * a + 3) * a * n) + 10 * (a + 2)) rfl (by gcongr)
    (min_le_left (WittCoordinateVanishing.arithmeticExplicitInequalities (Fintype.card ι) n (intermediateFieldInProof_7 k s)) (arithmeticConstantTuple_2 (Fintype.card ι) n (intermediateFieldInProof_7 k s)))
  have card : Fintype.card (subgroupInProof ι κ Unit s) ≤ 5 * a ^ 2 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
    nlinarith [Nat.mul_le_mul hsa hAlgebraMapEqPowerSeries]
  have hι := hAlgebraMapEqPowerSeries.trans hak
  have hκ := hLtInProof_12.trans hak
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  have hU : Fintype.card Unit ≤ k := by simpa using hk1Impl
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ Unit n s k hι hκ hU hn hnk hL
  have hLeTransIdentity_20 : 1 ≤ CardNatAbsCondition.sz k := le_trans hk1Impl hk.le
  have hcqImpl : ((towerConstantsMax n B a k : ℕ) : ℝ) ≤ J := le_trans ((logBound_18 e₀ F).2.2.1 _) hJImpl
  have hIdealEqBy : (0 : ℝ) < J := lt_of_lt_of_le (by
    exact_mod_cast (show 0 < towerConstantsMax n B a k from Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20)) hcqImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι Unit s k hι hU hk1Impl hs (fun j _ => g j) τ γ (fun j _ => normFinrank (w j) / J) hτ
    (fun j hj => ⟨fun _ => ⟨(hplImpl j hj).1, div_nonneg (logNonneg_3 _) hIdealEqBy.le, by rw [div_le_iff₀ hIdealEqBy]; linarith [(hplImpl j hj).2.2.1]⟩,
      (hplImpl j hj).2.2.2.1, by simpa using (hplImpl j hj).2.2.2.2⟩)
  have hBle : B (5 * a ^ 2) (CardNatAbsCondition.sz k) ≤ towerConstantsMax n B a k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransIdentity_20)
  have hJ0Impl : existsLogCard e₀ (B (5 * a ^ 2) (subgroupElim_2 ι κ Unit n s k x).k) F ≤ J := le_trans ((logBound_18 e₀ F).2.1 _ _ hBle) hJImpl
  have hM' : normFinrank M ≤ ((subgroupElim_2 ι κ Unit n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  obtain ⟨q, hq, realInProof_60, hallImpl⟩ := hM F _ J (hwf x) (memMapLengthMap ι κ n s k x) (constantSizeCUnfold ι κ Unit n s k x hk1Impl) rfl card hJ0Impl M hM0Impl hM'
  refine ⟨q, hq, realInProof_60, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, σ, N, hpq, hCardIdentity_15, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (cardConstantSizeC leTransMulNonneg_2 F ι κ n s k hι hκ hn hnk hL (B (5 * a ^ 2) (CardNatAbsCondition.sz k)) J pl w g τ γ M q y e ρ x hcqImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1, (hplImpl j hj).2.2.1⟩) hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, σ, hpq, hCardIdentity_15, lt_trans hk hkp, ?_⟩
  intro z hz
  obtain ⟨hrep, oneLeExpExp⟩ := castNeZeroNeZero F ι κ n s k p σ q pl y e ρ z hq hpq (fun i => (hρ i).2) hz
  exact leIffValLeVal depX depSubfield_2 depInProof_46 minGt_2
    (cardHk depInProof_46 ltOfLtOfLeUnfold mvPolynomialSubfield_4 transLeSubgroup oneLeCastInl supIdentitySubfield) hspanValuePos ι κ n s k hι hκ hn hnk hL p z (fun c => MvPolynomial.map σ (ρ c)) pl g τ γ x N
    (fun v l => normFinrank (elimTraceEnd (s := s) (k := k) n y ρ pl v l) / J) (fun i _ => normFinrank (w i) / J)
    (fun c => ⟨(algebraMapLeTotalDegree σ (ρ c)).trans (hρ c).1.1, oneLeExpExp c⟩) hkp hkN hPowBound_4
    (fun i => by show normFinrank (y (pl i)) / J = normFinrank (w i) / J; rw [hQQ_2 i i.2]) hG (hThree _ hrep) hA

end Arithmetic.ConstantTuple.RuleSystem.Over
