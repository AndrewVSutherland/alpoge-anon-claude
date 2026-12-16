import P.AbcPolynomialMethod.NullSpaceVanishing.HcongSupIdentity2
import P.AbcPolynomialMethod.NullSpaceVanishing.LtOfLtOfLeUnfold3
import P.AbcPolynomialMethod.NullSpaceVanishing.OneLePow3
import P.AbcPolynomialMethod.NullSpaceVanishing.XDep3
import P.AbcPolynomialMethod.WittCoordinatePolynomials.Hcong3
import P.AbcPolynomialMethod.NullSpaceVanishing.TwoFamGenSymData3
import P.AbcPolynomialMethod.NullSpaceVanishing.HkOneLeCast3
import P.AbcPolynomialMethod.NullSpaceVanishing.HQQHJ3
import P.AbcPolynomialMethod.NullSpaceVanishing.ConstantSizeCUnfold3
import P.AbcPolynomialMethod.NullSpaceVanishing.DivLeOne
import P.AbcPolynomialMethod.NullSpaceVanishing.DepSubmoduleDep
import P.AbcPolynomialMethod.NullSpaceVanishing.DepZMOD
import P.AbcPolynomialMethod.NullSpaceVanishing.CoeffIdentity
import P.AbcPolynomialMethod.NullSpaceVanishing.LeTransMulNonneg
import P.AbcPolynomialMethod.NullSpaceVanishing.MvPolynomialCastRingHom
import P.AbcPolynomialMethod.NullSpaceVanishing.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.SizedImpl
open ArithmeticProofFramework MvPolynomial Arithmetic.E Arithmetic.E.ConstantHAbcStatementCondition

theorem leTransLtOfLtOfLe_2 [CardNatAbsCondition] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : toAffinePoint_2 ι κ φ n s k)
    (hF : ∀ x : CardZModCondition ι φ s k, (subgroupElim_2 ι κ φ n s k x).ArithmeticBoundConditionCondition → (∀ l, (subgroupElim_2 ι κ φ n s k x).τ l ≤ 1) →
      PrimeZMODConditionCondition (subgroupElim_2 ι κ φ n s k x) Q Q) :
    PairwiseIsCoprimeCondition ι κ φ n s k ((Q + 1) * CardNatAbsCondition.sz k) ((Q + 1) * CardNatAbsCondition.sz k) := by
  intro J pl w g τ γ M hJImpl hτ hplImpl hM hMJ
  have hs := hL.le
  have hk1Impl : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := factorialBoundMulLeMul ι κ φ n s k hι hκ hφ hn hnk hL
  have hLeTransIdentity_20 : 1 ≤ CardNatAbsCondition.sz k := le_trans hk1Impl hk.le
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) hLeTransIdentity_20) hJImpl
  obtain ⟨x, hA, hG, -⟩ := oneLePow_2 ι φ s k hι hφ hk1Impl hs g τ γ (fun j f => intLogHeight (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((hplImpl j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) hIdealEqBy.le, by
      rw [div_le_iff₀ hIdealEqBy]; linarith [((hplImpl j hj).1 f).2.2.2]⟩, (hplImpl j hj).2.2.1, (hplImpl j hj).2.2.2⟩)
  have hM' : intLogHeight M ≤ ((subgroupElim_2 ι κ φ n s k x).k : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) hIdealEqBy.le)
  have hJ0Impl : (Q : ℝ) ≤ J := by
    refine le_trans ?_ hJImpl
    exact_mod_cast (show Q ≤ (Q + 1) * CardNatAbsCondition.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hLeTransIdentity_20))
  obtain ⟨q, hq, hMStrictBound, hq2Impl, hallImpl⟩ := hF x (hwf x) (constantSizeCUnfold ι κ φ n s k x hk1Impl) J hJ0Impl M hM hM'
  refine ⟨q, hq, hMStrictBound, hq2Impl, ?_⟩
  intro y e ρ hyeImpl hρ hQQ_2
  obtain ⟨p, hp, N, hHkillMvPolynomial, hkp, hkN, hPowBound_4, hThree⟩ := hallImpl _ _
    (hJInProof leTransMulNonneg ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x hJImpl hτ
      (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.1⟩) hMStrictBound hyeImpl (fun i => (hρ i).1) hQQ_2 hA)
  refine ⟨p, hp, hHkillMvPolynomial, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => hHkillMvPolynomial (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, hdivImpl⟩ := arithmeticInProof_68 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) hQQ_2 hz
  exact hcongInProof coeffEqConstantCoeff depSubmoduleDep depInProof_27 coeffIdentity_3 (hkOneLeCast depInProof_27 ltOfLtOfLeUnfold mvPolynomialCastRingHom sizedSupLeSupRight sizedSupLeSupRight_2 hcongSupIdentity) valuePosOneNeZero ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => intLogHeight (elimTraceEnd_4 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => intLogHeight (w i f) / J)
    (fun c => ⟨(hρ c).1.1, hdivImpl c⟩) (fun j _ f => by rw [totalDegree_X]; exact hk1Impl) hkp hkN hPowBound_4
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (hThree _ hrep) hA

end Arithmetic.ConstantTuple.SizedImpl
