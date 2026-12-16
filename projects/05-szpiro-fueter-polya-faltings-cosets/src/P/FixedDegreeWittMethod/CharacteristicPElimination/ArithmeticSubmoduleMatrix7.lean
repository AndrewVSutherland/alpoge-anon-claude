module
public import P.FixedDegreeWittMethod.BlowupSubstitution.Bounded
public import P.FixedDegreeWittMethod.CharacteristicPElimination.HUAbsApply
public import P.FixedDegreeWittMethod.CharacteristicPElimination.DenNum
public import P.FixedDegreeWittMethod.CharacteristicPElimination.Rename

@[expose] public section

namespace Arithmetic.WittVectorMethod.ArithmeticCondition_3
open Arithmetic.WittVectorMethod.Core Arithmetic.WittVectorMethod.RationalPointInProof Arithmetic.WittVectorMethod.CharPElimination Arithmetic.WittVectorMethod.IntegerPointTransfer Arithmetic.WittVectorMethod.IntegerPointTransfer.MvPolynomialIsHomogeneousCondition_22

def vIdentity_26 (g : ℕ) : ℕ := 2 * g * g + 1
def vIdentity_22 (g : ℕ) : ℕ := g * (g * ((2 * g + g * g + 1) * vIdentity_26 g) + 1)
def vIdentity_12 (vIdentity_4 : ℕ → ℕ → ℕ) (g : ℕ) : ℕ := vIdentity_4 (g * g) ((vIdentity_22 g + vIdentity_26 g) * g)
def succMaxLe (g : ℕ) : ℕ := arithmeticSubmoduleMatrix_14 g g (vIdentity_26 g) (vIdentity_22 g) + arithmeticSubmoduleMatrix_17 g g (vIdentity_26 g) (vIdentity_22 g)
def totalDegreeNatDegree (κ g : ℕ) : ℕ := arithmeticSubmoduleMatrix_6 g g (vIdentity_26 g) (vIdentity_22 g) + arithmeticSubmoduleMatrix_16 g g (vIdentity_26 g) (vIdentity_22 g) +
  arithmeticSubmoduleMatrix_13 g g (vIdentity_26 g) (vIdentity_22 g) + g * succMaxLe g + κ
def factorialVIdentity (κ g m : ℕ) : ℕ :=
  arithmeticSubmoduleMatrix_24 g κ (succMaxLe g) (totalDegreeNatDegree κ g) (m + 1) (factorialInProof_79 ((κ + 1) ^ g)) (vIdentity_22 g) +
    sizeMvPolynomial ((κ + 1) ^ g) (m + 1) + 3 * ((κ + 1) ^ g * (κ + 1) ^ g) + g * g + g + 3
def factorialVIdentityVIdentity (vIdentity_4 : ℕ → ℕ → ℕ) (g m : ℕ) : ℕ := 4 * factorialVIdentity (vIdentity_12 vIdentity_4 g) g m ^ 2

theorem arithmeticInProof_80 {ι : Type} {k Q Q' : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hQ : Q ≤ Q') (h : CharZeroCondition k Q' J F) : CharZeroCondition k Q J F :=
  ⟨h.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (TotalDegreeMonomialLeInlInjectiveTheory.valueNonneg_15 _)).trans (h.2 a)⟩

theorem vIdentity_40 (hRE : DerivationCoordCondition) (numInProof_5 : PrimeCharPCondition_87) (hSLImpl : PrimeCharPCondition_91) (hSC : PrimeCharPCondition_107)
    (numInProof_6 : PrimeCharPCondition_100) (arithmeticSubmoduleMatrix_87 : PrimeCharPCondition_35) (hT : BallEtaleSizedIteratesData) (hSM : NumberFieldLogCondition_5) (h3 : PrimeSubmoduleCondition_5) (inverseInProof_4 : PrimeCharPCondition_76)
    (containsSpecialLinearLog : MvPolynomialTotalDegreeCondition_27) (hVal : MvPolynomialTotalDegreeCondition_23) {vIdentity_4 : ℕ → ℕ → ℕ}
    (hE : ∀ S N S' N', S ≤ S' → N ≤ N' → PrimeCharPCondition_46 S N (vIdentity_4 S' N')) : EffectiveFormLiftCondition_3 (vIdentity_12 vIdentity_4) (factorialVIdentityVIdentity vIdentity_4) := by
  classical
  intro B hB α β σ φ _ _ _ _ _ n k g m hn hk hg
  have valuationSubringInProof_2 : n ≤ g := by omega
  have neBotIffMemIff : k ≤ g := by omega
  have sg : Fintype.card σ ≤ g := by omega
  have hCardEqBy_115 : arithmeticSubmoduleMatrix_29 (Fintype.card σ) n ≤ vIdentity_26 g := by
    have : n - 1 ≤ g := by omega
    unfold arithmeticSubmoduleMatrix_29 vIdentity_26
    gcongr
  generalize hθ : arithmeticSubmoduleMatrix_29 (Fintype.card σ) n = θ at hCardEqBy_115
  have elimMono : k * (k * ((2 * k + n * k + 1) * θ) + 1) ≤ vIdentity_22 g := by
    unfold vIdentity_22
    gcongr
  have hA := denNum_14 hRE numInProof_5 hSLImpl hSC numInProof_6 arithmeticSubmoduleMatrix_87 hT (Fintype.card σ) n k (k * (k * ((2 * k + n * k + 1) * θ) + 1))
    (vIdentity_12 vIdentity_4 g) hn (hE _ _ _ _ (Nat.mul_le_mul sg (by omega)) (by rw [hθ]; gcongr))
  rw [hθ] at hA
  simp only [factorialVIdentityVIdentity]
  generalize vIdentity_12 vIdentity_4 g = κ at hA ⊢
  have := ofInjectiveInjective σ κ
  let : Fintype (DegreeMvPolynomialCarrier σ κ) := Fintype.ofFinite _
  have countableMvPolynomial : Fintype.card (DegreeMvPolynomialCarrier σ κ) ≤ (κ + 1) ^ g := (cardBound_163 σ κ).trans (Nat.pow_le_pow_right κ.succ_pos sg)
  have hMulLeMulIdentity_11 := Nat.mul_le_mul countableMvPolynomial countableMvPolynomial
  have cM' := countableMvPolynomial.trans (Nat.le_mul_self _)
  have hMulLeMulIdentity := Nat.mul_le_mul neBotIffMemIff (by omega : Fintype.card α ≤ g)
  obtain ⟨mulIdentity_70, hDetNeZero⟩ : ∃ mulIdentity_70, mulIdentity_70 = factorialVIdentity κ g m := ⟨_, rfl⟩
  rw [← hDetNeZero]
  rw [factorialVIdentity] at hDetNeZero
  have sq : 2 * mulIdentity_70 ≤ 4 * mulIdentity_70 ^ 2 := by nlinarith
  have hC := hB (SubalgebraCarrier α β σ κ) (subalgebraInProof_9 β σ κ) (Option φ) n 3 (4 * mulIdentity_70 ^ 2)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega)
    (by rw [Fintype.card_option]; omega) hn (by omega) (by omega)
  have hM := mulIdentityDen hT h3 inverseInProof_4 containsSpecialLinearLog hVal α β σ φ n k _ κ _ _ (m + 1) _ _ mulIdentity_70 _ _ hn hk m.succ_pos hA
    (cardInProof_90 hSM σ κ (m + 1) k _ m.succ_pos countableMvPolynomial) (oneLeCastCastNonneg_2 (by omega) hC) (by
      generalize k * (k * ((2 * k + n * k + 1) * θ) + 1) = a at elimMono
      have eg : arithmeticSubmoduleMatrix_14 n k θ a + arithmeticSubmoduleMatrix_17 n k θ a ≤ succMaxLe g := by
        unfold succMaxLe arithmeticSubmoduleMatrix_14 arithmeticSubmoduleMatrix_17
        gcongr
      generalize arithmeticSubmoduleMatrix_14 n k θ a + arithmeticSubmoduleMatrix_17 n k θ a = E at eg
      have dg : arithmeticSubmoduleMatrix_6 n k θ a + arithmeticSubmoduleMatrix_16 n k θ a + arithmeticSubmoduleMatrix_13 n k θ a + k * E + κ ≤ totalDegreeNatDegree κ g := by
        unfold totalDegreeNatDegree arithmeticSubmoduleMatrix_6 arithmeticSubmoduleMatrix_16 arithmeticSubmoduleMatrix_13
        gcongr
      refine le_trans ?_ (show arithmeticSubmoduleMatrix_24 g κ (succMaxLe g) (totalDegreeNatDegree κ g) (m + 1) (factorialInProof_79 ((κ + 1) ^ g)) (vIdentity_22 g) ≤ mulIdentity_70
        by omega)
      unfold arithmeticSubmoduleMatrix_24
      gcongr)
  generalize B (4 * mulIdentity_70 ^ 2) = T at hM ⊢
  have factorialBound : T * 5 ≤ T * (4 * mulIdentity_70 ^ 2) := Nat.mul_le_mul_left T (by omega)
  have hQ : 2 * T + 1 ≤ (T + 1) * (4 * mulIdentity_70 ^ 2) := by rw [add_mul]; omega
  intro J z den num e u τ γ M h1 h2 h4 h5 h6Impl h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131
  obtain ⟨H, H0, ValuationMatrixCondition, HsImpl, expSym_6⟩ := hM J z den num e u τ γ M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 h4
    (arithmeticInProof_80 hQ h5) (fun l => arithmeticInProof_80 hQ (h6Impl l)) h7 h8Impl h9Impl h10Impl h11Impl h12 h13 depCondition_6 depInProof_131
  exact ⟨H, H0, ValuationMatrixCondition, arithmeticInProof_80 m.le_succ HsImpl, expSym_6⟩

def towerConstantsLamIdentity (g : ℕ) : ℕ := arithmeticSubmoduleMatrix_22 g g (HomSuccSubOneTheory.bound g g g) g g g g
def arithmeticSubmoduleMatrix_25 (g : ℕ) : ℕ := towerConstantsLamIdentity g * (g + 3) + 2 * g * g ^ 2 + (g + 1) * g + 8 * g + 4

theorem finrankBoundValuationSubring (hT : BallEtaleSizedIteratesData) (dualCondition_6 : ArithmeticSubmoduleMatrixCondition_18) (hconstInProof : MvPolynomialTotalDegreeCondition_30) (iffInProof_2 : MvPolynomialInjectiveCondition) (hCD : HeightLogHeightCondition_2) (skelInProof_6 : ClsPrimesCondition)
    (hPR : ClsPrimesCondition_3) (hVBImpl : MvPolynomialTotalDegreeCondition_23) : FinrankBoundSizeCondition arithmeticSubmoduleMatrix_25 := by
  classical
  intro zilberPinkHeightsIdentity finrankBound_3 hM σ ν ζ φ _ _ _ _ n k g m hn hk hg
  have valuationSubringInProof_2 : n ≤ g := by omega
  have neBotIffMemIff : k ≤ g := by omega
  have c1 : Fintype.card σ ≤ g := by omega
  have c2 : Fintype.card ν ≤ g := by omega
  have c3Impl : Fintype.card ζ ≤ g := by omega
  have ofNatCond : Fintype.card φ ≤ g := by omega
  have pos : 0 < towerConstantsLamIdentity g := Nat.succ_pos _
  have p1 : (Fintype.card φ + 1) * Fintype.card ζ ≤ (g + 1) * g := by gcongr
  have p2 : 2 * n * k ^ 2 ≤ 2 * g * g ^ 2 := by gcongr
  have p3Impl : towerConstantsLamIdentity g * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + towerConstantsLamIdentity g ≤
      towerConstantsLamIdentity g * (g + 3) := by
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ (by omega)
  have hP := dualCondition_6 hconstInProof iffInProof_2 hCD skelInProof_6 hPR hVBImpl σ ν ζ φ n k _ (towerConstantsLamIdentity g) _ m _ _ hn hk
    (fun _ _ D b bi Q₀ R => HomSuccSubOneTheory.inrMemSubmoduleDep hT hconstInProof hn hk D b bi Q₀ R)
    (hM (LeadInlCarrier σ ν φ) (MvPolynomialInlCarrier ζ φ) (Option σ) φ n (towerConstantsLamIdentity g) (arithmeticSubmoduleMatrix_25 g) m hn pos (by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, arithmeticSubmoduleMatrix_25]
      omega))
    (by
      unfold towerConstantsLamIdentity arithmeticSubmoduleMatrix_22 HomSuccSubOneTheory.bound
      gcongr)
  simp only [finrankBoundSize, Function.comp]
  generalize finrankBound_3 (arithmeticSubmoduleMatrix_25 g) m = T at hP ⊢
  obtain ⟨S, hS⟩ : ∃ S, S = arithmeticSubmoduleMatrix_25 g := ⟨_, rfl⟩
  rw [← hS] at hP ⊢
  rw [arithmeticSubmoduleMatrix_25] at hS
  have factorialBound : T * 4 ≤ T * S := Nat.mul_le_mul_left T (by omega)
  have hQ : 3 * T + 2 * n * k ^ 2 + 1 ≤ (T + 1) * S := by rw [add_mul]; omega
  intro J t D b bi cls M h1 h2 h3 h4 h5 h6Impl h7 h8Impl
  exact hP J t D b bi cls M (le_trans (Nat.cast_le.2 (by rw [add_mul]; omega)) h1) h2 (arithmeticInProof_80 hQ h3)
    (fun f w => arithmeticInProof_80 hQ (h4 f w)) h5 h6Impl h7 fun w =>
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))).trans (h8Impl w)

end Arithmetic.WittVectorMethod.ArithmeticCondition_3
