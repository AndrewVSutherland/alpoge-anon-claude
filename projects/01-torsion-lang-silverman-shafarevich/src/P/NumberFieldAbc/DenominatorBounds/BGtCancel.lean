import P.EffectiveVojtaInequality.DegreeOneCharPStep.MvPolynomial3
import P.EffectiveVojtaInequality.DegreeOneTransfer.LenLePow
import P.EffectiveVojtaInequality.DegreeOneTransfer.OneLeDerivation
import P.EffectiveVojtaInequality.DegreeOneTransfer.PowBound

noncomputable section
namespace Arithmetic.FixedDegree
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize)
open Arithmetic.V.EffectiveForm (Bounded)
open Arithmetic.Variants.DegreeOneTransferLemmas.BirationalData (mvPolynomialInductionOn)
open Arithmetic.AllDegreesForm.WeightedHomogenization.SizeCondition.IdealBirationalCondition (mulEqAdd_7 finrankFinrankPosLe)
open Arithmetic.AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.NormAlgebraMapMulSuccTheory (mvPolynomialInductionOnEq coeffNeZero_2)
open Fintype (card)


private theorem leRflLe_3 (arithmeticInProof_17 : MonotoneConditionCondition) {b b' : ℕ} (h : b ≤ b') : existsLogCard 0 1 b ≤ existsLogCard 0 1 b' :=
  ((arithmeticInProof_17 0).2.2 _ (arithmeticInProof_17 0).1).1 _ _ _ _ le_rfl h

private theorem xLePow_8 (arithmeticInProof_17 : MonotoneConditionCondition) (b : ℕ) : b ≤ existsLogCard 0 1 b :=
  ((arithmeticInProof_17 0).2.2 _ (arithmeticInProof_17 0).1).1 0 (9 ^ 1) b b (Nat.zero_le _) le_rfl

private theorem powBoundInProof_266 (arithmeticInProof_17 : MonotoneConditionCondition) (b : ℕ) : existsLogCard 0 1 b ≤ (b + 2) ^ 11 ^ 18 := by
  have h := (arithmeticInProof_17 0).2.1 (9 ^ 1) b
  have he : (0 + 11) ^ (2 * 9 ^ 1) = 11 ^ 18 := by norm_num
  rw [he, zero_add] at h
  exact h



theorem bGtCancel_2 : EffectiveFormRelativeFormCondition := by
  intro bGt arithmeticInProof_17 cancel bound wide algebra γ α β κ _ _ _ _ den num ρ u n len y g hn hy hyg hden hnum hρ F _ _ J
    γ' c z τ M hP hNormIdentity_2 hγ' hallImpl
  have hy1 : 1 ≤ y := by omega
  have hg1 : 1 ≤ g := le_trans hy1 hyg
  set T := existsLogCard 0 1 (2 * g + 4) with hTdef
  have hT : T ≤ (2 * g + 6) ^ 11 ^ 18 := powBoundInProof_266 arithmeticInProof_17 _
  have hExpIdentity_3 : existsLogCard 0 1 g ≤ T := leRflLe_3 arithmeticInProof_17 (by omega)
  have coefficientNormInProof : 2 * g + 4 ≤ T := xLePow_8 arithmeticInProof_17 _
  set t := arithmeticFixedDegree_7 T g with htdef
  set H := arithmeticFixedDegree_6 T g n with hPInProof_3
  set cc := lenInProof_4 T g n len with antidiagonalTupleInProof_7
  set k' := lenInProof_3 T g n len with lenInProof_15
  have hPowIdentity_243 : k' = cc ^ 3 + t + 2 * g + 4 := rfl
  have htT : t = T * (g + 1) + g + 4 := rfl
  have hHt : H = g * (g + t * (n * g + g + 1) + 1) := rfl
  have hCcEqLen : cc = ((g + n + g + t + 2) * (H + 2) ^ len) ^ 10 := rfl
  have hPowEqLen : ∀ a < len, H * (H + 2) ^ a ≤ k' := fun a ha => powLeLen T g n len ha
  have hLeTransIdentity_55 : cc + 1 ≤ k' := lenBound_2 T g n len
  have hLenIdentity := lenLePow hT (n := n) (len := len) (by omega) (by omega) hyg hy1
  rw [← lenInProof_15] at hLenIdentity
  clear_value k' cc H t
  have hGT : existsLogCard 0 1 g * (g + 1) ≤ T * (g + 1) := Nat.mul_le_mul_right _ hExpIdentity_3
  have hLeAddRightIdentity : 2 * g + 4 ≤ k' := by omega
  have hMulEqHt : t ≤ k' := by omega
  have hAddIdentity_105 : existsLogCard 0 1 g * (g + 1) + g ≤ k' := by omega
  have hPowIdentity_194 : k' ≥ cc ^ 3 := by omega
  have hValueNonneg_89 : 0 < k' := by omega
  have evalInProof_32 := powBoundInProof_288 hy1
  have hB1 : 1 ≤ (y + 2) ^ (2 * 10 ^ 19) := Nat.one_le_pow _ _ (by omega)
  beta_reduce at hP
  generalize (y + 2) ^ (2 * 10 ^ 19) = B at hP hLenIdentity evalInProof_32 hB1
  have hCardEqBy_4 : card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len ≤ 3 * y + 3 := by
    simp only [Fintype.card_sum, Fintype.card_option, Fintype.card_bool]
    omega
  have hWY := Nat.pow_le_pow_left
    (show card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2 ≤ 3 * y + 3 + 2 by omega) (6 * 10 ^ 18)
  obtain ⟨ρW, hHcalcWide, hcalc⟩ := wide ((α ⊕ β) ⊕ Bool) (Option (β ⊕ κ)) n (3 * len) k' hn hValueNonneg_89
  beta_reduce at hHcalcWide hcalc
  generalize (card ((α ⊕ β) ⊕ Bool) + card (Option (β ⊕ κ)) + n + 3 * len + 2) ^ (6 * 10 ^ 18) = hInrIdentity_12
    at hHcalcWide hcalc hWY
  generalize (3 * y + 3 + 2) ^ (6 * 10 ^ 18) = diagonalFMembershipDiagonal at hLenIdentity evalInProof_32 hWY
  set ρ₀ : ℝ := 1 / ((g : ℝ) + 2) ^ B with lenInProof_14
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hg2 : (1 : ℝ) ≤ (g : ℝ) + 2 := by linarith
  have hQPos : (0 : ℝ) < ((g : ℝ) + 2) ^ B := pow_pos (by linarith) _
  have kInProof : 0 < ρ₀ := one_div_pos.2 hQPos
  have hByIdentity_191 : ρ₀ ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have h2 : (g : ℝ) + 2 ≤ ((g : ℝ) + 2) ^ B := le_self_pow₀ hg2 (by omega)
    linarith
  obtain ⟨hJ1, hMulIdentity_23, hDle, a0, ha0, hNormFinrankEqBy, hUle⟩ :=
    oneLeDerivation bGt cancel bound den num hden hB1 hP kInProof hByIdentity_191
  have hJ0Impl : 0 < J := by linarith
  have hCastNonnegIdentity_28 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
  have hPowBound_99 : (1 : ℝ) ≤ (k' : ℝ) + 2 := by linarith
  have hPosOfMulPosRightIdentity : (0 : ℝ) < ((k' : ℝ) + 2) ^ hInrIdentity_12 := pow_pos (by linarith) _
  have hPosOfMulPosRightIdentity_2 : 0 < ρW := pos_of_mul_pos_right (by linarith) hPosOfMulPosRightIdentity.le
  have hPowIdentity_274 : (T : ℝ) * ((k' : ℝ) + 2) ^ diagonalFMembershipDiagonal ≤ ((g : ℝ) + 2) ^ B := by exact_mod_cast hLenIdentity
  have logHeightInProof_11 : ((k' : ℝ) + 2) ^ hInrIdentity_12 ≤ ((k' : ℝ) + 2) ^ diagonalFMembershipDiagonal := pow_le_pow_right₀ hPowBound_99 hWY
  have hT0Impl : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hMulEqBy_102 : (T : ℝ) * ρ₀ ≤ ρW := by
    rw [lenInProof_14, mul_one_div, div_le_iff₀ hQPos]
    have h1 : (T : ℝ) ≤ T * (((k' : ℝ) + 2) ^ hInrIdentity_12 * ρW) := le_mul_of_one_le_right hT0Impl hHcalcWide
    have h2 : (T : ℝ) * (((k' : ℝ) + 2) ^ hInrIdentity_12 * ρW) ≤ T * ((k' : ℝ) + 2) ^ diagonalFMembershipDiagonal * ρW := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left logHeightInProof_11 hT0Impl) hPosOfMulPosRightIdentity_2.le
    have h3 := mul_le_mul_of_nonneg_right hPowIdentity_274 hPosOfMulPosRightIdentity_2.le
    linarith
  have hLen_5 : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hLeTransIdentity_89 : ρ₀ ≤ ρW := le_trans (le_mul_of_one_le_left kInProof.le hLen_5) hMulEqBy_102
  set D := derivationInProof_2 c (z ∘ Sum.inl) den with denInProof_12
  set U := 1 + a0 * D with hUdef
  set algebraMapIdentity_13 : (α ⊕ β) ⊕ Bool → 𝓞 F := Sum.elim z fun b => if b then U else a0 with elimInProof_178
  set τ' : (α ⊕ β) ⊕ Bool → ℝ := Sum.elim τ fun b => varLocalHeight (algebraMapIdentity_13 (.inr b)) / J with matrixInProof_983
  have inlInProof_57 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right hJ0Impl).1 ((valueNonneg_7 _).trans (hP.size l).1)
  have hgt : (g : ℝ) ≤ t := by exact_mod_cast (show g ≤ t by omega)
  have hLen_4 : (t : ℝ) ≤ k' := by exact_mod_cast hMulEqHt
  have hAddEqBy_63 : (existsLogCard 0 1 g : ℝ) * (g + 1) + 4 ≤ t := by
    have h : existsLogCard 0 1 g * (g + 1) + 4 ≤ t := by omega
    exact_mod_cast h
  have hByIdentity_285 : ∀ l, 0 ≤ τ' l ∧ τ' l ≤ t := by
    rintro (l | _ | _)
    · exact ⟨inlInProof_57 l, (hP.size l).2.trans hgt⟩
    · refine ⟨div_nonneg (valueNonneg_7 _) hJ0Impl.le, ?_⟩
      change varLocalHeight a0 / J ≤ t
      rw [div_le_iff₀ hJ0Impl]
      have h3 : (3 : ℝ) ≤ t := by exact_mod_cast (show 3 ≤ t by omega)
      have h4 := mul_le_mul_of_nonneg_right h3 hJ0Impl.le
      linarith
    · refine ⟨div_nonneg (valueNonneg_7 _) hJ0Impl.le, ?_⟩
      change varLocalHeight U / J ≤ t
      rw [div_le_iff₀ hJ0Impl]
      exact hUle.trans (mul_le_mul_of_nonneg_right hAddEqBy_63 hJ0Impl.le)
  have hHsizeIdentity : ∀ l, varLocalHeight (algebraMapIdentity_13 l) ≤ τ' l * J ∧ τ' l ≤ k' := by
    rintro (l | b)
    · exact ⟨(hP.size l).1, (hByIdentity_285 _).2.trans hLen_4⟩
    · exact ⟨(div_mul_cancel₀ _ hJ0Impl.ne').symm.le, (hByIdentity_285 _).2.trans hLen_4⟩
  have logHeightLeFinrank : ∀ f, eval (z ∘ Sum.inl) (specialize c f) = derivationInProof_2 c (z ∘ Sum.inl) f := fun f =>
    mvPolynomialInductionOn γ α _ _ (RingHom.id _) c (z ∘ Sum.inl) f
  have hDenBound : ∀ i, (specialize c (mvPolynomialInProof_351 den num ρ i)).totalDegree ≤ k' ∧
      (∀ a, varLocalHeight ((specialize c (mvPolynomialInProof_351 den num ρ i)).coeff a) ≤ ρW * J) ∧
      eval algebraMapIdentity_13 (specialize c (mvPolynomialInProof_351 den num ρ i)) = 0 := by
    intro i
    have hbq := bound γ ((α ⊕ β) ⊕ Bool) (mvPolynomialInProof_351 den num ρ i) (2 * g + 4)
      (boundedDegreeMvPolynomial_28 den num ρ hden hnum hρ i)
    refine ⟨(hbq.1 _ c).trans hLeAddRightIdentity, fun a => ((hbq.2 F c (ρ₀ * J) hMulIdentity_23 hP.small).1 a).trans ?_, ?_⟩
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hMulEqBy_102 hJ0Impl.le
    · rw [mvPolynomialIdentity_110]
      apply evalEqZero_41
      · intro l
        change eval (z ∘ Sum.inl) (specialize c den) * z (.inr l) = eval (z ∘ Sum.inl) (specialize c (num l))
        rw [logHeightLeFinrank, logHeightLeFinrank]
        exact hP.rel l
      · intro i
        change eval (z ∘ Sum.inl) (specialize c (ρ i)) = 0
        rw [logHeightLeFinrank]
        exact hNormIdentity_2 i
      · change U = 1 + a0 * eval (z ∘ Sum.inl) (specialize c den)
        rw [logHeightLeFinrank]
  have hRels_4 := powBoundInProof_447 (H := H) (c := cc) (t₀ := t * (n * g + g + 1)) hJ0Impl hg1 hHt
    (by omega) hPowEqLen hLeTransIdentity_55 γ' (fun j => normFinrank (algebraMapIdentity_13 (if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)))
    (fun a ha => by
      have h1 : (3 * a + 1) % 3 = 1 := by omega
      have h2 : (3 * a + 1) / 3 = a := by omega
      simp only [h1, h2, ↓reduceIte]
      refine ⟨(hγ' a ha).1, (hγ' a ha).2, ?_⟩
      change normFinrank (z (.inl (u a))) ≤ g * J
      exact (finrankFinrankPosLe _).trans ((hP.size _).1.trans (mul_le_mul_of_nonneg_right (hP.size _).2 hJ0Impl.le)))
    (fun j _ hj => by
      simp only [hj, ↓reduceIte]
      exact hNormFinrankEqBy)
  have hM0Impl : M * D ≠ 0 := mul_ne_zero hP.modulus.1 hP.denNeZero
  have hMle : normFinrank (M * D) ≤ k' * J := by
    rw [mulEqAdd_7 hP.modulus.1 hP.denNeZero]
    have h1 := hP.modulus.2
    have h2 := (finrankFinrankPosLe D).trans hDle
    have h3 : ((existsLogCard 0 1 g * (g + 1) + g : ℕ) : ℝ) ≤ k' := by exact_mod_cast hAddIdentity_105
    push_cast at h3
    have h4 := mul_le_mul_of_nonneg_right h3 hJ0Impl.le
    have h5 : (existsLogCard 0 1 g : ℝ) * ((g + 1) * J) + g * J = ((existsLogCard 0 1 g : ℝ) * (g + 1) + g) * J := by ring
    linarith
  have hPowLeJ_5 : logFinrank hInrIdentity_12 F ≤ ρW * J :=
    (((bGt F).2 hInrIdentity_12).2.2 B (hWY.trans evalInProof_32)).trans (hP.logInProof.trans (mul_le_mul_of_nonneg_right hLeTransIdentity_89 hJ0Impl.le))
  obtain ⟨p, hp, σ, hunit, hkp, hDerivationLam⟩ := hcalc F J algebraMapIdentity_13 (fun i => specialize c (mvPolynomialInProof_351 den num ρ i))
    (fun j => if j % 3 = 1 then .inl (.inl (u (j / 3))) else .inr true)
    (fun j => if j % 3 = 1 then H * (H + 2) ^ (j / 3) else cc + 1) τ'
    (fun j => if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + (t * (n * g + g + 1) : ℕ) else cc)
    (M * D) hPowLeJ_5 hHsizeIdentity hDenBound hRels_4 hM0Impl hMle
  have := hp
  have hValuationEqOne : IsUnit (σ D) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_left D M)) hunit
  have boundedDegree_139 : IsUnit (σ M) := isUnit_of_dvd_unit (map_dvd σ (dvd_mul_right M D)) hunit
  have hL := hallImpl p σ (lt_of_le_of_lt (by omega) hkp) boundedDegree_139
  have hEvalIdentity_6 : ∀ f, eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) f) = σ (derivationInProof_2 c (z ∘ Sum.inl) f) := fun f =>
    mvPolynomialInductionOn γ α _ _ σ c (z ∘ Sum.inl) f
  have hMvPolynomialIdentity_34 : (fun i => MvPolynomial.map σ (specialize c (mvPolynomialInProof_351 den num ρ i))) =
      mvPolynomialInProof_88 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) :=
    funext fun i => by rw [mvPolynomialInductionOnEq, mvPolynomialIdentity_110]
  rw [hMvPolynomialIdentity_34] at hDerivationLam
  have hvan : ∀ i, eval (fun l => σ (algebraMapIdentity_13 l))
      (mvPolynomialInProof_88 (specialize (σ ∘ c) den) (fun l => specialize (σ ∘ c) (num l))
        (fun i => specialize (σ ∘ c) (ρ i)) i) = 0 := by
    apply evalEqZero_41
    · intro l
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den) * σ (z (.inr l)) =
        eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (num l))
      rw [hEvalIdentity_6, hEvalIdentity_6, ← map_mul, hP.rel l]
    · intro i
      change eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) (ρ i)) = 0
      rw [hEvalIdentity_6, hNormIdentity_2 i, map_zero]
    · change σ U = 1 + σ a0 * eval (σ ∘ (z ∘ Sum.inl)) (specialize (σ ∘ c) den)
      rw [hEvalIdentity_6, hUdef, map_add, map_one, map_mul]
  have hzeroImpl := algebra g n g H len t cc hn hCcEqLen k' hPowIdentity_194 p α β κ (specialize (σ ∘ c) den)
    (fun l => specialize (σ ∘ c) (num l)) (fun i => specialize (σ ∘ c) (ρ i)) u τ' γ'
    ((bound γ α den g hden).1 _ _) (fun l => (bound γ α (num l) g (hnum l)).1 _ _)
    (fun i => (bound γ α (ρ i) g (hρ i)).1 _ _) hByIdentity_285 hL (fun l => σ (algebraMapIdentity_13 l)) hvan hDerivationLam
  have hD : eval (fun l => σ (algebraMapIdentity_13 (.inl (.inl l)))) (specialize (σ ∘ c) den) = σ D := hEvalIdentity_6 den
  rw [hD] at hzeroImpl
  exact coeffNeZero_2 hValuationEqOne hzeroImpl

end Arithmetic.FixedDegree
