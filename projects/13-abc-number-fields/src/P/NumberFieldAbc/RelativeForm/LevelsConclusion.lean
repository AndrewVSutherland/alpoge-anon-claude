import P.AbcRelativeForms.TowerExponentBounds.MaxFieldWideLeafData
import P.NumberFieldAbc.RelativeForm.FinrankFinrankPosLe
import P.NumberFieldAbc.RelativeForm.ArithmeticRelativeFormCondition

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Fintype (card)

private theorem addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b + 2 ≤ G b := by
  have h : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 :=
    Nat.le_self_pow (pow_pos (by omega : 0 < a + 10) 2).ne' _
  exact (by omega : b + 2 ≤ a + b + 2).trans (h.trans (hG.2 b))

private theorem cardLeAnalyticAt {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (m : ℕ) : (m + 2) ^ 3 ≤ G m := by
  have h3 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h4 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega)
      ((by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2))
  exact h3.trans (h4.trans (hG.2 m))

private theorem logBound_6 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') (y : ℕ) :
    (2 * y + 3) * G y + 1 ≤ G' y := by
  have hm := addBound_4 hS.1 y
  have hidImpl : id ≤ G := fun x => (by omega : x ≤ x + 2).trans (addBound_4 hS.1 x)
  have e : (G y + 2) ^ 3 = G y ^ 3 + 6 * (G y * G y) + 12 * G y + 8 := by ring
  have h1 : (2 * y + 3) * G y + 1 ≤ (G y + 2) ^ 3 := by rw [e]; nlinarith [Nat.zero_le (G y ^ 3)]
  calc (2 * y + 3) * G y + 1 ≤ G (G y) := h1.trans (cardLeAnalyticAt hS.1 _)
    _ = G^[2] y := rfl
    _ ≤ G^[7] (G^[2] y) := Function.id_le_iterate_of_id_le hidImpl 7 _
    _ = G^[9] y := (Function.iterate_add_apply G 7 2 y).symm
    _ ≤ G' y := hS.2 y

private theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') (y : ℕ) : G y ≤ G' y := by
  have h := logBound_6 hS y
  nlinarith

private theorem cardLePow {k y : ℕ} (hk : 0 < k) : 4 * k * (y + k) + 2 ≤ (k + 2) ^ (2 * y + 3) := by
  have hA : y + 1 ≤ (k + 2) ^ y :=
    (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left (by omega) y)
  have e : (k + 2) ^ (2 * y + 3) = (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hyk : y + k ≤ (y + 1) * (k + 1) := by nlinarith
  have hsq : 1 ≤ (y + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
  have hk3 : 4 * k * (k + 1) + 2 ≤ (k + 2) ^ 3 := by
    have e3Impl : (k + 2) ^ 3 = k ^ 3 + 6 * (k * k) + 12 * k + 8 := by ring
    rw [e3Impl]
    nlinarith [Nat.zero_le (k ^ 3)]
  calc 4 * k * (y + k) + 2 ≤ 4 * k * ((y + 1) * (k + 1)) + 2 := by gcongr
    _ ≤ (4 * k * (k + 1) + 2) * (y + 1) ^ 2 := by
        have hy2 : y + 1 ≤ (y + 1) ^ 2 := by nlinarith
        have h4 := Nat.mul_le_mul_left (4 * k * (k + 1)) hy2
        have e4 : 4 * k * ((y + 1) * (k + 1)) = 4 * k * (k + 1) * (y + 1) := by ring
        rw [e4, add_mul]
        omega
    _ ≤ (k + 2) ^ 3 * ((k + 2) ^ y) ^ 2 := by gcongr
    _ = (k + 2) ^ (2 * y + 3) := e.symm

private theorem finrankBound_8 {a : ℕ} {G G' : ℕ → ℕ} (hS : MatrixTranslateIsSymmPhaseCases a G G') {k y : ℕ} (hk : 0 < k) :
    (4 * k * (y + k) + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := by
  have h1 : (4 * k * (y + k) + 2) ^ G y ≤ (k + 2) ^ ((2 * y + 3) * G y) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (cardLePow hk) _
  have h2 : (k + 2) ^ ((2 * y + 3) * G y) + 1 ≤ (k + 2) ^ ((2 * y + 3) * G y + 1) := by
    rw [pow_succ]
    have := Nat.one_le_pow ((2 * y + 3) * G y) (k + 2) (by omega)
    nlinarith
  exact (Nat.add_le_add_right h1 1).trans
    (h2.trans (Nat.pow_le_pow_right (by omega) (logBound_6 hS y)))

private theorem normFinrankEqZero (F : Type) [Field F] [NumberField F] : normFinrank (0 : 𝓞 F) = 0 := by
  simp [normFinrank, Arithmetic.intLogHeight]

theorem hcalcCard_2 : ExplicitInequalitiesEffectiveForm_2 := by
  intro hframesInProof a G G' hS hcalc ι κ _ _ n s k hn hk
  set y := card ι + card κ + n + s with cardInProof_146
  set b := y + k with hcposInProof_3
  set c := 4 * k with submoduleInProof_696
  have hc : 0 < c := by omega
  have hkbImpl : k ≤ b := by omega
  have hKBound : k ≤ c * b := hkbImpl.trans (Nat.le_mul_of_pos_left b hc)
  have hIsIntegralIdentity : y ≤ c * b := (by omega : y ≤ b).trans (Nat.le_mul_of_pos_left b hc)
  have hT : (c * b + 2) ^ G y + 1 ≤ (k + 2) ^ G' y := finrankBound_8 hS hk
  set Q : ℕ := (c * b + 2) ^ G y with hcposInProof_4
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hQ : (0 : ℝ) < Q + 1 := by positivity
  refine ⟨1 / ((Q : ℝ) + 1), ?_, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hQ, one_mul]
    exact_mod_cast hT
  intro F _ _ J z r u g τ γ M hslImpl hz hr hg hM hMJ
  have scale : ∀ x : ℝ, x ≤ 1 / ((Q : ℝ) + 1) * J → ((Q : ℝ) + 1) * x ≤ J := fun x hx => by
    rwa [one_div_mul_eq_div, le_div_iff₀' hQ] at hx
  obtain ⟨-, hPowEqMatrix⟩ := hframesInProof F
  have hL1Impl : 1 ≤ logFinrank (G y) F := (hPowEqMatrix (G y)).1
  have hmono : logFinrank (G y) F ≤ logFinrank (G' y) F := (hPowEqMatrix (G y)).2.2 _ (hmonoLeTransLe hS y)
  have hMulEqLeMulOfOneLeRight_2 := scale _ hslImpl
  have hJ1 : (Q : ℝ) + 1 ≤ J := by nlinarith
  have hJ0Impl : 0 < J := by linarith
  have hk1Impl : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hcR : (c : ℝ) = 4 * k := by rw [submoduleInProof_696]; push_cast; ring
  have hc1 : (1 : ℝ) ≤ c := Nat.one_le_cast.2 hc
  have hcpos : (0 : ℝ) < c := by linarith
  have hJJ : J ≤ c * J := by nlinarith
  have hbkImpl : (k : ℝ) ≤ b := by exact_mod_cast hkbImpl
  have hMulDistinct_2 : ((c * b : ℕ) : ℝ) = c * b := by push_cast; ring
  have hFieldTermLeMul : ((c * b + 2 : ℕ) : ℝ) ^ G y * logFinrank (G y) F ≤ c * J := by
    have e : ((c * b + 2 : ℕ) : ℝ) ^ G y = Q := by rw [hcposInProof_4]; push_cast; ring
    rw [e]
    nlinarith
  have hC := hcalc F ι κ n s y (c * b) (c * J) le_rfl hIsIntegralIdentity hn (by exact_mod_cast hFieldTermLeMul)
  obtain ⟨p, hp, σ, hPDvdM, hkp, mvPolynomialInProof_1019⟩ :=
    hC z r u g (fun l => τ l / c) (fun j => γ j / c) M
    (fun l => by
      refine ⟨?_, ?_⟩
      · have e : τ l / c * (c * J) = τ l * J := by field_simp
        rw [e]
        exact (hz l).1
      · rw [div_le_iff₀ hcpos, hcR]
        nlinarith [(hz l).2])
    (fun i => by
      refine ⟨⟨((hr i).1).trans hKBound, fun a => ?_⟩, (hr i).2.2⟩
      have h1 := scale _ ((hr i).2.1 a)
      have h0 : 0 ≤ varLocalHeight ((r i).coeff a) := Arithmetic.modularFormCard.valueNonneg_7 _
      have h2 : (Q : ℝ) * varLocalHeight ((r i).coeff a) ≤ J := by nlinarith
      exact_mod_cast h2.trans hJJ)
    (fun j hj => by
      obtain ⟨hg1, hValueNonneg_24, hγ⟩ := hg j hj
      refine ⟨hg1.trans hKBound, fun h0 => ?_, div_nonneg hValueNonneg_24 hcpos.le, ?_⟩
      · rw [h0, normFinrankEqZero, zero_div, mul_zero] at hγ
        have : (0 : ℝ) < 1 / k := by positivity
        linarith
      · have e₁ : (γ j + 1 / k) / c = γ j / c + 1 / (c * k) := by field_simp
        have e₂ : (g j : ℝ) * (normFinrank (z (u j)) / (c * J)) =
            (g j * (normFinrank (z (u j)) / J)) / c := by
          field_simp
        have h3 : 1 / ((c * b : ℕ) : ℝ) ≤ 1 / (c * k) := by
          rw [hMulDistinct_2]
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hbkImpl hcpos.le)
        rw [e₂]
        calc γ j / c + 1 / ((c * b : ℕ) : ℝ) ≤ (γ j + 1 / k) / c := by rw [e₁]; linarith
          _ ≤ _ := div_le_div_of_nonneg_right hγ hcpos.le)
    hM
    (by
      rw [hMulDistinct_2]
      have : (k : ℝ) * J ≤ (c * b) * (c * J) := mul_le_mul (by nlinarith) hJJ hJ0Impl.le (by positivity)
      linarith)
  exact ⟨p, hp, σ, hPDvdM, lt_of_le_of_lt hKBound hkp, fun P hP =>
    mvPolynomialInProof_1019 P (Arithmetic.WittVectorMethod.Core.nullBound_2 p _ n hKBound hcpos _ _ γ _ s hP)⟩

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps
  Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open Arithmetic.V.DegreeOneTransfer (specialize SubmoduleDenCondition MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5)
open Arithmetic.V.EffectiveForm (Bounded)
open Fintype (card)

namespace EffectiveFormExplicitInequalities

theorem powBoundInProof_231 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : (x + 2) ^ 4 ≤ G x := by
  have h1 : (x + 2) ^ 4 ≤ (a + x + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have h2 : (a + x + 2) ^ 4 ≤ (a + x + 2) ^ (a + 10) ^ 2 :=
    Nat.pow_le_pow_right (by omega) (le_trans (by norm_num)
        (Nat.pow_le_pow_left (Nat.le_add_left 10 a) 2))
  exact h1.trans (h2.trans (hG.2 x))

theorem mulBoundInProof_164 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : 4 * x ≤ G x := by
  have h := powBoundInProof_231 hG x
  have h2 : (x + 2) ^ 2 ≤ (x + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : 4 * x ≤ (x + 2) ^ 2 := by nlinarith [Nat.zero_le x]
  omega

theorem addLePow_34 {k t y : ℕ} (hk : k ≤ y) (ht : t ≤ y) : k * (k * t + 1) ≤
    (y + 2) ^ 4 := by
  have h1 : k * t ≤ y * y := Nat.mul_le_mul hk ht
  have h2 : k * (k * t + 1) ≤ y * (y * y + 1) := Nat.mul_le_mul hk (by omega)
  refine h2.trans ?_
  nlinarith [Nat.zero_le y, Nat.zero_le (y * y), Nat.zero_le (y * y * y)]

end EffectiveFormExplicitInequalities

open EffectiveFormExplicitInequalities Arithmetic.V.EffectiveForm.ModelProximityRelations.LiftCondition_15 in
theorem hstepNumBound_2 : EffectiveFormExplicitInequalities := by
  intro hL a G G' hstepImpl numBoundInProof bound filterInProof_2 γ α β σ _ _ _ _ den num e u n k κ g Q r hσ hn hk hg
      hden hnum hr
  classical
  have hG := hstepImpl.1
  have hmono := hG.1
  have hdegImpl : ∀ (R : Type) [CommRing R] (c : γ → R), (specialize c den).totalDegree ≤ g :=
    (bound γ α den g hden).1
  have coeffInProof_54 : ∀ l (R : Type) [CommRing R] (c : γ → R), (specialize c (num l)).totalDegree ≤ g :=
    fun l => (bound γ α (num l) g (hnum l)).1
  obtain ⟨t, ht, hkill⟩ := numBoundInProof n g hn
  set A : ℕ := k * (k * t + 1) with hA
  obtain ⟨E, k', naturalInProof_42, hk'⟩ := hkill k κ A
  set valuationLtIsAlgebraic : ℕ := g + (E + k') + 2 * A with hgs
  have hmax : max k k' ≤ k + k' := max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  have hsize : n + max k k' + A + A + κ + E + card γ + card α + card β + card σ ≤ valuationLtIsAlgebraic := by omega
  obtain ⟨ρ, hρ, hmainImpl⟩ := filterInProof_2 γ α β σ den num e u n (max k k') A A κ E valuationLtIsAlgebraic Q r hσ hn hsize
    (boundedDegree hden (by omega)) (fun l => boundedDegree (hnum l) (by omega)) hr
  have h1 := mulBoundInProof_164 hG g
  have h2 := mulBoundInProof_164 hG (G g)
  have h3 := mulBoundInProof_164 hG (G (G g))
  have h4 := mulBoundInProof_164 hG (G (G (G g)))
  have h5 := mulBoundInProof_164 hG (G (G (G (G g))))
  have h6Impl := mulBoundInProof_164 hG (G (G (G (G (G g)))))
  have h7 := mulBoundInProof_164 hG (G (G (G (G (G (G g))))))
  have h8Impl := mulBoundInProof_164 hG (G (G (G (G (G (G (G g)))))))
  have h9Impl := mulBoundInProof_164 hG (G (G (G (G (G (G (G (G g))))))))
  have ht2Impl : t ≤ G (G g) := ht.trans (hmono (by omega))
  have hA3 : A ≤ G (G (G g)) := (addLePow_34 (by omega) ht2Impl).trans (powBoundInProof_231 hG _)
  have hsum : n + g + k + κ + A ≤ G (G (G (G g))) := by omega
  have hAddEqHmono : E + k' ≤ G (G (G (G (G g)))) := naturalInProof_42.trans (hmono hsum)
  have hPosOfMulPosRight : valuationLtIsAlgebraic ≤ G (G (G (G (G (G g))))) := by omega
  have coefficientNormInProof_5 : G valuationLtIsAlgebraic ≤ G' g := by
    refine (hmono hPosOfMulPosRight).trans (le_trans ?_ (hstepImpl.2 g))
    have intermediateFieldIndepConditionMap : G^[9] g = G (G (G (G (G (G (G (G (G g)))))))) := by
      simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
    rw [intermediateFieldIndepConditionMap]
    omega
  have hQ : (0 : ℝ) < ((Q : ℝ) + 2) ^ G valuationLtIsAlgebraic := by positivity
  have kInProof : 0 < ρ := pos_of_mul_pos_right (lt_of_lt_of_le one_pos hρ) hQ.le
  refine ⟨ρ, hρ.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]) coefficientNormInProof_5) kInProof.le), ?_⟩
  intro F _ _ J γ' c z τ M hP hγ hnorm hfam
  have hJImpl : 0 < J :=
    pos_of_mul_pos_right (lt_of_lt_of_le one_pos ((((hL F).2 (G' g)).1).trans hP.logInProof)) kInProof.le
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ (k : ℝ) := fun l => by
    refine ⟨?_, (hP.size l).2⟩
    have h0 : 0 ≤ τ l * J := (modularFormCard.valueNonneg_7 (z l)).trans (hP.size l).1
    by_contra hneg
    nlinarith [not_le.1 hneg]
  have hk0Impl : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  refine hmainImpl F J ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ)) c z τ M
    (AllDegreesForm.UniformVojtaSteps.ExplicitInequalitiesImpl.EffectiveFormLiftCondition_3.denNum_9 hL hP (le_max_left _ _) coefficientNormInProof_5 hJImpl.le)
    (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) ?_ ?_
  · have key : ((A : ℝ) * γ' + (k : ℝ) * (t : ℝ) + 1) * J = (A : ℝ) * ((γ' + 1 / (k : ℝ)) * J) := by
      rw [hA]
      push_cast
      field_simp
      ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg _)
  · intro p _ s hp hPDvdM hProdEqDerivation
    exact denNum_2 (hk' p (ResidueGeometry.PrimeFieldClosure p) α β σ (specialize (s ∘ c) den)
      (fun l => specialize (s ∘ c) (num l)) e u τ γ' (k : ℝ) (hdegImpl _ _)
          (fun l => coeffInProof_54 l _ _) hProdEqDerivation hτ
      (hfam p s (lt_of_le_of_lt (le_max_left _ _) hp) hPDvdM)) (le_max_right _ _)

end Arithmetic.RelativeForm

end

noncomputable section
namespace Arithmetic.RelativeForm
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps
open Arithmetic.WittVectorMethod.RationalPointInProof modularFormCard
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht)
open Arithmetic.V.DegreeOneTransfer (specialize MvPolynomialDenCondition MvPolynomialIsHomogeneousCondition_5 LeadInlCarrier InrInlCarrier XIdentityGetCondition)
open Arithmetic.V.EffectiveForm (Bounded NumberFieldQuotOfSizeCondition)
open Arithmetic.V.EffectiveForm.ModelProximityRelations.EffectiveFormLiftCondition (hcoverInProof boundedDegree boundedDegree_12 evalDerivationLeMul)
open Fintype (card)

private theorem addLePow_119 {s : ℕ} (hs : 1 ≤ s) :
    s * s + 2 * s + 2 ≤ (s + 1) ^ 4 := by
  have h4 : 4 ≤ (s + 1) ^ 2 := by nlinarith
  have h : (s + 1) ^ 4 = (s + 1) ^ 2 * (s + 1) ^ 2 := by ring
  nlinarith [Nat.mul_le_mul_right ((s + 1) ^ 2) h4]

private theorem addLePow_99 (s : ℕ) : 2 * (s * s) + 10 * s + 6 ≤ 8 * (s + 1) ^ 2 := by
  nlinarith

private theorem powBoundInProof_409 {P : ℝ} (hP : 2 ≤ P) (X : ℕ) : (X : ℝ) ≤ P ^ X :=
  calc (X : ℝ) ≤ 2 ^ X := by exact_mod_cast X.lt_two_pow_self.le
    _ ≤ P ^ X := pow_le_pow_left₀ (by norm_num) hP X

private theorem oneLeMin {P ρ' δ : ℝ} {E T c N g : ℕ} (hP : 2 ≤ P)
    (hLamBound_4 : 1 ≤ P ^ E * ρ') (hOneBound_51 : 1 ≤ (g : ℝ) * δ) (hT : E + (c + 3 + (4 * N + 1) * g + 1) ≤ T) :
    1 ≤ P ^ T * min 1 (min (ρ' / (c + 3)) (δ / (4 * N + 1))) := by
  obtain ⟨X, hX⟩ : ∃ X : ℕ, X = c + 3 + (4 * N + 1) * g + 1 := ⟨_, rfl⟩
  rw [← hX] at hT
  have hP1 : 1 ≤ P := by linarith
  have hpreimageSub : 1 ≤ P ^ E := one_le_pow₀ hP1
  have hXR : (X : ℝ) = c + 3 + (4 * N + 1) * g + 1 := by rw [hX]; push_cast; ring
  have hPdimT : P ^ E * X ≤ P ^ T :=
    calc P ^ E * X ≤ P ^ E * P ^ X :=
          mul_le_mul_of_nonneg_left (powBoundInProof_409 hP X) (by positivity)
      _ = P ^ (E + X) := (pow_add _ _ _).symm
      _ ≤ P ^ T := pow_le_pow_right₀ hP1 hT
  have hδ : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : P ^ E * ρ' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hT0Impl : 0 ≤ P ^ T := by positivity
  rw [mul_min_of_nonneg _ _ hT0Impl, mul_min_of_nonneg _ _ hT0Impl, mul_one]
  refine le_min (one_le_pow₀ hP1) (le_min ?_ ?_)
  · have hc : (0 : ℝ) < c + 3 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hc, one_mul]
    have h1 : P ^ E * X * ρ' ≤ P ^ T * ρ' := mul_le_mul_of_nonneg_right hPdimT hValuePos_38.le
    have h2 : (X : ℝ) * 1 ≤ X * (P ^ E * ρ') :=
      mul_le_mul_of_nonneg_left hLamBound_4 (Nat.cast_nonneg X)
    have h3 : (0 : ℝ) ≤ (4 * N + 1) * g := by positivity
    linear_combination h1 + h2 + h3 - hXR
  · have hN : (0 : ℝ) < 4 * N + 1 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hN, one_mul]
    have h1 : P ^ E * X * δ ≤ P ^ T * δ := mul_le_mul_of_nonneg_right hPdimT hδ.le
    have h2 : 1 * ((X : ℝ) * δ) ≤ P ^ E * (X * δ) :=
      mul_le_mul_of_nonneg_right hpreimageSub (by positivity)
    have h3 : (0 : ℝ) ≤ (c + 3 + 1) * δ := by positivity
    have h4 : ((4 : ℝ) * N + 1) * 1 ≤ (4 * N + 1) * (g * δ) :=
      mul_le_mul_of_nonneg_left hOneBound_51 hN.le
    have h5 : (X : ℝ) * δ = (c + 3 + 1) * δ + (4 * N + 1) * (g * δ) := by rw [hXR]; ring
    linear_combination h1 + h2 + h3 + h4 - h5

theorem levelsConclusion : ArithmeticRelativeFormCondition_15 := by
  intro levels conclusion scale denominator a G G' hS trueGt merge matrixCard input levelsConclusion_2 quot
    γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g Q δ C r hW hn hCardIdentity_20 hpostInProof idealSpan_48 hsize hcover hδ hC hr
  classical
  have hW : 𝒜.W.natDegree = 1 := hW
  have hg1 : 1 ≤ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hδ; linarith
    · exact h
  have hValueNonneg : 0 < δ := by
    by_contra h
    have : (g : ℝ) * δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg g) (not_lt.mp h)
    linarith
  have hcard : card γ + card (σ ⊕ ν) ≤ g + a := by rw [Fintype.card_sum]; omega
  have hsq := addLePow_119 (s := g + a) (by omega)
  obtain ⟨den, cof, num, hDenCof, hInrIdentity_14, hBoundedDegreeIdentity_6, hpres⟩ :=
    matrixCard γ (σ ⊕ ν) ζ φ 𝒜 (n * k) e (g + n * k) hW (by omega) (boundedDegree_12 hcover (by omega))
  obtain ⟨infinitePlaceInProof_43, hgIImpl⟩ : ∃ infinitePlaceInProof_43 : ℕ, infinitePlaceInProof_43 = G (g + n * k) + (g + a) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = hcoverInProof G (g + a) := ⟨_, rfl⟩
  obtain ⟨N, hMulBound_25, hN⟩ := merge ζ φ (n * k) (H + (g + a) + n * k) (H : ℝ) (by omega)
    (by exact_mod_cast (show H ≤ H + (g + a) + n * k by omega))
  obtain ⟨k', hk'⟩ : ∃ k' : ℕ, k' = G infinitePlaceInProof_43 + N + (g + a + 1) ^ 4 := ⟨_, rfl⟩
  obtain ⟨intermediateFieldInProof_7, hGLeM⟩ : ∃ intermediateFieldInProof_7 : ℕ, intermediateFieldInProof_7 = k' + G (g + n * k) + 8 * (g + a + 1) ^ 2 := ⟨_, rfl⟩
  have hlev := levels a G G' hS g n k (card γ) N (by omega) (by omega) (by omega) (hH ▸ hMulBound_25)
  rw [← hgIImpl, ← hk', ← hGLeM] at hlev
  have hCardEqMulLeMul : card φ * card ζ ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
  have h8Impl := addLePow_99 (g + a)
  obtain ⟨ρ', hWideIdentity, hTrueGtDen⟩ := trueGt (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) (InrInlCarrier ζ φ) (Option σ)
    den num LeadInlCarrier.isOfFinOrderEqValuationIdentity (.inr (.inr 0)) n k' e intermediateFieldInProof_7 Q r (by rw [Fintype.card_option]; omega) hn
    (by omega)
    (by
      simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool]
      have h2 : card φ * (2 * card ζ) = 2 * (card φ * card ζ) := by ring
      rw [h2]
      omega)
    (boundedDegree hDenCof (by omega)) (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega)) hr
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min 1 (min (ρ' / (card γ + 3)) (δ / (4 * N + 1))) :=
    ⟨_, rfl⟩
  have hGBound_2 : 1 ≤ ((Q : ℝ) + 2) ^ G' g * ρ := by
    rw [hρ]
    exact oneLeMin (by linarith [Nat.cast_nonneg (α := ℝ) Q]) hWideIdentity hδ hlev
  have hValuePos_38 : 0 < ρ' := by
    by_contra h
    have : ((Q : ℝ) + 2) ^ G intermediateFieldInProof_7 * ρ' ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_lt.mp h)
    linarith
  have hToRealEqENNReal : (0 : ℝ) < card γ + 3 := by positivity
  have hToRealEqENNReal_2 : (0 : ℝ) < 4 * N + 1 := by positivity
  have kInProof : 0 < ρ := by rw [hρ]; positivity
  have algebraMapInProof_148 : ρ ≤ 1 := by rw [hρ]; exact min_le_left _ _
  have hElimIdentity_14 : ((card γ : ℝ) + 2) * ρ ≤ ρ' := by
    have h1 : ρ ≤ ρ' / (card γ + 3) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_left _ _)
    have := (le_div_iff₀ hToRealEqENNReal).mp h1
    linarith
  have hMulEqLeMulOfOneLeLeft : 4 * (N : ℝ) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / (4 * N + 1) := by
      rw [hρ]; exact (min_le_right _ _).trans (min_le_right _ _)
    have := (le_div_iff₀ hToRealEqENNReal_2).mp h1
    linarith
  have hFinrankEqBy_2 : (card (σ ⊕ ν) : ℝ) * C + 2 ≤ k' := by
    have h1 : (card (σ ⊕ ν) : ℝ) * C ≤ card (σ ⊕ ν) * g :=
      mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg _)
    have h2 : card (σ ⊕ ν) * g ≤ (g + a) * (g + a) := Nat.mul_le_mul (by omega) (by omega)
    have h3 : ((card (σ ⊕ ν) * g + 2 : ℕ) : ℝ) ≤ k' := by
      exact_mod_cast (show card (σ ⊕ ν) * g + 2 ≤ k' by omega)
    push_cast at h3
    linarith
  have hcomapInProof_2 : 2 ≤ (k' : ℝ) * δ := by
    have h1 : ((2 * g : ℕ) : ℝ) ≤ k' := by exact_mod_cast (show 2 * g ≤ k' by omega)
    push_cast at h1
    nlinarith [mul_le_mul_of_nonneg_right h1 hValueNonneg.le]
  refine ⟨ρ, hGBound_2, conclusion scale denominator γ σ ν ζ φ 𝒜 I n k e k' (G infinitePlaceInProof_43) (G intermediateFieldInProof_7) (G' g) N den
    cof num δ C H r ρ ρ' hpres idealSpan_48 ?_ hN hTrueGtDen ?_ (by omega) (by omega) (by omega) (by omega)
    (by omega) hFinrankEqBy_2 (by omega) hcomapInProof_2 kInProof algebraMapInProof_148 hElimIdentity_14 hMulEqLeMulOfOneLeLeft⟩
  ·
    intro hφ p _ c' c hc himp τ s s' hs hτ k'' hk''
    exact input γ σ ν ζ φ 𝒜 n k e infinitePlaceInProof_43 den cof num hn hW hpres (by omega)
      (boundedDegree_12 hcover (by omega)) (boundedDegree hDenCof (by omega))
      (boundedDegree hInrIdentity_14 (by omega)) (fun l => boundedDegree (hBoundedDegreeIdentity_6 l) (by omega)) p c' c
      hc himp τ s s' hs hτ k'' hk''
  ·
    intro F _ _ J c t ϑ hJImpl hc ht' hValuePos_4
    have hcov := boundedDegree_12 hcover (show g ≤ g + a by omega)
    have hJ0Impl : (0 : ℝ) ≤ J := by linarith
    have hs0 : (0 : ℝ) ≤ ((g + a : ℕ) : ℝ) := Nat.cast_nonneg _
    have hle : J ≤ (((g + a : ℕ) : ℝ) + 1) * J := le_mul_of_one_le_left hJ0Impl (by linarith)
    have hMulEqMulLeMulOfNonnegRight : C * J ≤ (((g + a : ℕ) : ℝ) + 1) * J := by
      have : C ≤ ((g + a : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) a]
      exact mul_le_mul_of_nonneg_right this hJ0Impl
    rw [hH]
    exact ⟨fun f i => evalDerivationLeMul quot (hcov.2.2.1 f i) hcov.1 hcard hJImpl c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight),
      fun f => evalDerivationLeMul quot (hcov.2.2.2 f) hcov.1 hcard hJImpl c t ϑ
        (fun i => (hc i).trans hle) (fun l => (ht' l).trans hMulEqMulLeMulOfNonnegRight) (hValuePos_4.trans hMulEqMulLeMulOfNonnegRight)⟩

end Arithmetic.RelativeForm

end
