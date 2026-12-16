import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldMvPolynomialCondition2
import P.AbcPolynomialMethod.AllDegreesAbc.PrimeCoprimeCondition
import P.AbcPolynomialMethod.AllDegreesAbc.NumberFieldLogFinrankCondition
import P.AbcPolynomialMethod.AllDegreesAbc.CardCondition

open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.WeightedHomogenization
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField
open Arithmetic.modularFormCard (varLocalHeight)
open Arithmetic.E.ConstantHAbcStatementCondition (ArithmeticCarrier ArithmeticCarrier_3 aevalIff_5 inrInProof mvPolynomialSupport zilberPinkHeightsIdentity traceEqMul mvPolynomialSupport_2 subgroupInProof_14 inlSubgroup inrAevalIff_2 inrAevalIff logMvPolynomial)

theorem arithmeticAllDegreesForm_29 (h : NumberFieldInfinitePlaceCondition) : NumberFieldInfinitePlaceCondition_31 :=
  fun F _ _ a u hu => h F a u hu

theorem hmonoHn (hT : NumberFieldLogCondition) (hR : NumberFieldInfinitePlaceCondition) (hP : CardMvPolynomialCondition_3) (hV : NumberFieldCardCondition_16) (lastInProof_6 : NumberFieldCardCondition_6)
    (hzInProof_2 : NumberFieldMvPolynomialCondition_33) (hK : CardMvPolynomialCondition_4) (hU : PrimeCoprimeCondition_3) : ConstantHArithmeticCondition := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs hJImpl z ρ u g τ γ M hz hρ hu hM0Impl hMJ
  classical
  obtain ⟨-, hmono, hgeImpl, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', hkkImpl, hk1Impl⟩ :=
    Arithmetic.E.ConstantHAbcStatementCondition.cardCondition ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have hBle : B (traceEqMul k) + 1 ≤ E.constantH B k := by
    unfold E.constantH traceEqMul
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hIdealEqBy : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le hBle) ((hgeImpl _).trans hJImpl)
  have hscImpl : (1 : ℝ) ≤ mvPolynomialSupport_2 k := by exact_mod_cast (show 1 ≤ mvPolynomialSupport_2 k by unfold mvPolynomialSupport_2; omega)
  have hJ' : sizeMvPolynomial (B (traceEqMul k)) F ≤ mvPolynomialSupport_2 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le hBle)).trans hJImpl).trans (le_mul_of_one_le_left hIdealEqBy.le hscImpl)
  obtain ⟨inlInProof_57, hτ', hplImpl, hValueNonneg_63, hLogNonneg_7⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M hIdealEqBy hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM0Impl hMJ
  obtain ⟨q, hq, hq2Impl, hallImpl⟩ := hA F (ArithmeticCarrier ι Unit s) (ArithmeticCarrier_3 κ Unit s) n s (traceEqMul k) (mvPolynomialSupport_2 k * J) hι' hκ' hn hn' hs' hJ'
    (arithmeticAllDegreesForm_6 s) (fun j => z (u j)) g (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) (arithmeticAllDegreesForm_3 s z u M) hτ'
    (fun j hj => ⟨(hplImpl j hj).1, (hplImpl j hj).2.2.1, (hplImpl j hj).2.2.2.1, (hplImpl j hj).2.2.2.2.1, (hplImpl j hj).2.2.2.2.2.1⟩)
    hValueNonneg_63 hLogNonneg_7
  have hDiv := arithmeticAllDegreesForm_29 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (logMvPolynomial n k q J + eeInProof q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ finrankExp_2 F * w (z (u j) : F) := by
    intro j hj w
    have h := (hplImpl j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have hFieldTermLeMul : sizeMvPolynomial ((10 ^ 4 * k ^ 8 * (B (traceEqMul k) + 1)) ^ 2) F ≤ J := hJImpl
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (traceEqMul k)) J z u τ q c hFieldTermLeMul hz
    (fun j hj => ⟨(hplImpl j hj).2.1, (hu j hj).2.1⟩) hq hq2Impl hc
  have hInjectiveEqRingHom : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨inlInProof_57 l, (hz l).2⟩
  obtain ⟨hrel, hConstantHHJ⟩ := lastInProof_6 F ι κ n s k hι hκ hn hnk hs (E.constantH B k) (B (traceEqMul k)) J z ρ u τ q c hIdealEqBy hBle hInjectiveEqRingHom hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, hkill⟩ := hallImpl (inlInr_19 n k q J z u c) (inlInr_20 n k q J τ z u)
    (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) ρ u) hadm hrel hConstantHHJ
  obtain ⟨aLePow, hLogBound_46⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : ArithmeticCarrier ι Unit s → WittVectorSubfieldCarrier p := fun l => (↑aLePow⁻¹ : WittVectorSubfieldCarrier p) ^ inlInr_20 n k q J τ z u l * σ (inlInr_19 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : WittVectorSubfieldCarrier p) ^ inlInr_20 n k q J τ z u l * z' l = σ (inlInr_19 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← hLogBound_46, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hmapImpl := hzInProof_2 F ι κ n s k τ ρ u (WittVectorSubfieldCarrier p) σ hInjectiveEqRingHom (fun i => (hρ i).1.1)
  have hK2 : SubmoduleSubfieldSubfieldCondition p n s (traceEqMul k) z' (relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (arithmeticAllDegreesForm_6 s) g (mvPolynomialInProof_70 n k τ u) (inrAevalIff_2 k γ) := by
    have e : (fun i => MvPolynomial.map σ (relativeLogHeightImpl (s := s) n k τ (supportSup_2 n k τ ρ) ρ u i)) =
        relativeLogHeightImpl n k τ (supportSup_2 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext hmapImpl.1
    rw [← e]
    exact hkill z' hz'
  have hmt : ((q : ℕ) : WittVectorSubfieldCarrier p) ^ logMvPolynomial n k q J * z' aevalIff_5 = 1 := (hz' aevalIff_5).trans (map_one σ)
  have subgroupInProof_124 := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (supportSup_2 n k τ ρ) hInjectiveEqRingHom
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hplImpl j hj).2.2.2.2.2.2⟩) hmapImpl.2 _ z' hmt hK2
  have hptImpl : (fun l => (((q : ℕ) : WittVectorSubfieldCarrier p) ^ logMvPolynomial n k q J) ^ zilberPinkHeightsIdentity n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [hptImpl] at subgroupInProof_124
  refine ⟨p, hp, σ, ?_, hkkImpl.trans hkp, subgroupInProof_124⟩
  have e : σ (arithmeticAllDegreesForm_3 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [arithmeticAllDegreesForm_3, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end Arithmetic.AllDegreesForm.WeightedHomogenization
