module
public import P.ArithmeticVariants.GrowthSteps.Regular
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff
public import P.ArithmeticVariants.GrowthSteps.QuotOfSizeCard
public import P.ArithmeticVariants.GrowthSteps.ValuationIdentityGt

@[expose] public section

noncomputable section
namespace Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Arithmetic.V.UltrafilterLogDerivatives (elimPadicNorm)
open Fintype (card)
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.UniformlyEncardCondition_2 Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.DetMulRowPadicNormTheory

variable {γ σ : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] {s r : ℕ}

theorem powBoundInProof_295 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : (a + b + 2) ^ 100 ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold arithmeticInProof
  refine Nat.pow_le_pow_right (by omega) ?_
  calc 100 = 10 ^ 2 := by norm_num
    _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2

theorem addBound_4 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 := powBoundInProof_295 hG b
  have h2 : a + b + 2 ≤ (a + b + 2) ^ 100 := Nat.le_self_pow (by norm_num) _
  omega

theorem powBoundInProof_7 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : 1000 ≤ G b := by
  have h1 := powBoundInProof_295 hG b
  have h2 : 2 ^ 100 ≤ (a + b + 2) ^ 100 := Nat.pow_le_pow_left (by omega) 100
  have h3 : 1000 ≤ 2 ^ 100 := by norm_num
  omega

theorem bLePow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) : ∀ (k b : ℕ), b ≤ G^[k] b
  | 0, _ => le_rfl
  | k + 1, b => by
    rw [Function.iterate_succ_apply]
    exact (show b ≤ G b by have := addBound_4 hG b; omega).trans (bLePow hG k (G b))

theorem powBoundInProof_1902 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') {i : ℕ} (hi : i ≤ 9) (b : ℕ) :
    G^[i] b ≤ G' b := by
  have e : G^[9] b = G^[i] (G^[9 - i] b) := by
    rw [← Function.iterate_add_apply]
    congr 1
    omega
  calc G^[i] b ≤ G^[i] (G^[9 - i] b) := (h.1.1.iterate i) (bLePow h.1 _ _)
    _ = G^[9] b := e.symm
    _ ≤ G' b := h.2 b

theorem hmonoLeTransLe {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (b : ℕ) : G b ≤ G' b :=
  powBoundInProof_1902 h (i := 1) (by norm_num) b

theorem powBoundInProof_127 (b k : ℕ) : b ^ k ≤ 2 ^ (b * k) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le k

theorem addLePow_218 (v : ℕ) : v + 4 ≤ (v + 2) ^ 2 := by nlinarith

theorem addLeMul_40 {x y : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) : x + y ≤ x * y := by nlinarith

theorem powBoundInProof_585 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    (a + G (G (G g)) + 4) ^ 8 ≤ G' g := by
  have h3 : a + G (G (G g)) + 4 ≤ (a + G (G (G g)) + 2) ^ 2 := addLePow_218 _
  have h1 := powBoundInProof_295 h.1 (G (G (G g)))
  have h2 : G (G (G (G g))) ≤ G' g := powBoundInProof_1902 h (i := 4) (by norm_num) g
  calc (a + G (G (G g)) + 4) ^ 8 ≤ ((a + G (G (G g)) + 2) ^ 2) ^ 8 := Nat.pow_le_pow_left h3 8
    _ = (a + G (G (G g)) + 2) ^ 16 := by ring
    _ ≤ (a + G (G (G g)) + 2) ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
    _ ≤ G' g := h1.trans h2

theorem powBoundInProof_1739 (M Q : ℕ) (hQ : M + 4 ≤ Q) :
    PolynomialElimination.arithmeticInProof_13 M M ≤ 2 ^ (8 * Q ^ 4) := by
  unfold PolynomialElimination.arithmeticInProof_13
  refine (powBoundInProof_127 _ _).trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have := Nat.pow_le_pow_left (show M + 2 ≤ Q by omega) 3
  calc (M + M + 3) * (4 * (M + 2) ^ 3) ≤ (2 * Q) * (4 * Q ^ 3) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * Q ^ 4 := by ring

theorem powBoundInProof_506 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g : ℕ) :
    PolynomialElimination.arithmeticInProof_182 (G (G (G g))) (G (G (G g))) ≤ 2 ^ G' g := by
  set M := G (G (G g)) with hMdefImpl
  set Q := a + M + 4 with hQEqAdd
  have hM : 1000 ≤ M := powBoundInProof_7 h.1 _
  have hPowEqPowBound_6 : Q ^ 8 ≤ G' g := powBoundInProof_585 h g
  refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) hPowEqPowBound_6)
  have triMapIntCastEq := powBoundInProof_1739 M Q (by omega)
  have hByIdentity_635 : 2 ≤ PolynomialElimination.arithmeticInProof_13 M M := by
    unfold PolynomialElimination.arithmeticInProof_13
    exact le_trans (by omega) (Nat.le_self_pow (by positivity) _)
  have hq4 : Q ≤ Q ^ 4 := Nat.le_self_pow (by norm_num) Q
  have realInProof_66 : 36 * Q ^ 7 ≤ Q ^ 8 := by
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)
  have e3Impl : (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ Q ^ 8 :=
    calc (8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3) ≤ (9 * Q ^ 4) * (4 * Q ^ 3) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 36 * Q ^ 7 := by ring
      _ ≤ Q ^ 8 := realInProof_66
  have hbase : PolynomialElimination.arithmeticInProof_13 M M + (M + 1) + 3 ≤ 2 ^ (8 * Q ^ 4 + (M + 4)) :=
    calc PolynomialElimination.arithmeticInProof_13 M M + (M + 1) + 3 ≤ PolynomialElimination.arithmeticInProof_13 M M * (M + 4) := by
          have := addLeMul_40 hByIdentity_635 (show 2 ≤ M + 4 by omega)
          omega
      _ ≤ 2 ^ (8 * Q ^ 4) * 2 ^ (M + 4) := Nat.mul_le_mul triMapIntCastEq Nat.lt_two_pow_self.le
      _ = 2 ^ (8 * Q ^ 4 + (M + 4)) := (pow_add _ _ _).symm
  have e2 : 4 * (M + 1 + 2) ^ 3 ≤ 4 * Q ^ 3 := by
    have := Nat.pow_le_pow_left (show M + 1 + 2 ≤ Q by omega) 3
    omega
  unfold PolynomialElimination.arithmeticInProof_182
  conv_lhs => unfold PolynomialElimination.arithmeticInProof_13
  calc (PolynomialElimination.arithmeticInProof_13 M M + (M + 1) + 3) ^ (4 * (M + 1 + 2) ^ 3)
        ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * (M + 1 + 2) ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (8 * Q ^ 4 + (M + 4))) ^ (4 * Q ^ 3) := Nat.pow_le_pow_right (by positivity) e2
    _ = 2 ^ ((8 * Q ^ 4 + (M + 4)) * (4 * Q ^ 3)) := by rw [← pow_mul]
    _ ≤ 2 ^ (Q ^ 8) := Nat.pow_le_pow_right (by norm_num) e3Impl

theorem powBoundInProof_342 {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g m r s : ℕ) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    G g * (1 + ((PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g)))) ^ G (G (G g)) + G (G (G g)) +
      (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 *
      PolynomialElimination.arithmeticInProof_13 (G (G (G g))) (G (G (G g))) ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g := by
  have hFInProof : G g ≤ G (G (G g)) := bLePow h.1 2 (G g)
  have hHvalid : G (G g) ≤ G (G (G g)) := bLePow h.1 1 (G (G g))
  have hPowEqPowBound_6 := powBoundInProof_585 h g
  set M := G (G (G g)) with hMdefImpl
  set Q := a + M + 4 with hQEqAdd
  have hM : 1000 ≤ M := powBoundInProof_7 h.1 _
  set eSImpl := PolynomialElimination.arithmeticInProof_13 M M with arithmeticInProof_381
  have triMapIntCastEq : eSImpl ≤ 2 ^ (8 * Q ^ 4) := powBoundInProof_1739 M Q (by omega)
  have hexpImpl : (m + r) ^ s + 1 ≤ Q := by
    have h1 : (m + r) ^ s ≤ (m + r + 1) ^ s := Nat.pow_le_pow_left (by omega) s
    have h2 : (m + r + 1) ^ s ≤ (m + r + 1) ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hq1Impl : 1 ≤ Q := by omega
  have hq2Impl : Q ^ 2 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1Impl (by norm_num)
  have hq4 : Q ^ 4 ≤ Q ^ 5 := Nat.pow_le_pow_right hq1Impl (by norm_num)
  have hPowEqLeSelfPow_4 : Q ≤ Q ^ 5 := Nat.le_self_pow (by norm_num) Q
  have hMulIdentity_105 : 13 ≤ Q ^ 5 := by omega
  have realInProof_66 : 87 * Q ^ 5 ≤ Q ^ 8 := by
    have hc : 87 ≤ Q ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) Q)
    calc 87 * Q ^ 5 ≤ Q ^ 3 * Q ^ 5 := Nat.mul_le_mul_right _ hc
      _ = Q ^ 8 := by ring
  have hA : eSImpl ^ M ≤ 2 ^ (8 * Q ^ 5) := by
    calc eSImpl ^ M ≤ (2 ^ (8 * Q ^ 4)) ^ M := Nat.pow_le_pow_left triMapIntCastEq M
      _ = 2 ^ (8 * Q ^ 4 * M) := by rw [← pow_mul]
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by
          calc 8 * Q ^ 4 * M ≤ 8 * Q ^ 4 * Q := Nat.mul_le_mul_left _ (by omega)
            _ = 8 * Q ^ 5 := by ring)
  have hB : (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ 2 ^ (8 * Q ^ 5) := by
    calc (G (G g) + 1) ^ ((m + r) ^ s + 1) ≤ Q ^ ((m + r) ^ s + 1) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Q ^ Q := Nat.pow_le_pow_right hq1Impl hexpImpl
      _ ≤ 2 ^ (Q * Q) := powBoundInProof_127 Q Q
      _ ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by rw [← sq]; omega)
  have hC : M + 2 ≤ 2 ^ (8 * Q ^ 5) := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    have : 2 ^ Q ≤ 2 ^ (8 * Q ^ 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN : eSImpl ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2 ≤ 2 ^ (8 * Q ^ 5 + 2) := by
    have e4 : 2 ^ (8 * Q ^ 5 + 2) = 4 * 2 ^ (8 * Q ^ 5) := by
      rw [pow_add, mul_comm, show (2 : ℕ) ^ 2 = 4 by norm_num]
    omega
  have h6Impl : (eSImpl ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) :=
    (Nat.pow_le_pow_left hN 6).trans_eq (by rw [← pow_mul])
  have h3 : eSImpl ^ 3 ≤ 2 ^ (8 * Q ^ 4 * 3) := (Nat.pow_le_pow_left triMapIntCastEq 3).trans_eq (by rw [← pow_mul])
  have hsq : 1 + G g ^ 2 ≤ 2 ^ (Q ^ 2) := by
    have : G g ^ 2 ≤ Q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have : Q ^ 2 < 2 ^ (Q ^ 2) := Nat.lt_two_pow_self
    omega
  set E := (8 * Q ^ 5 + 2) * 6 + 8 * Q ^ 4 * 3 + Q ^ 2 with hBallIdentity_2
  have hP : (eSImpl ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2) ≤ 2 ^ E := by
    calc _ ≤ 2 ^ ((8 * Q ^ 5 + 2) * 6) * 2 ^ (8 * Q ^ 4 * 3) * 2 ^ (Q ^ 2) :=
          Nat.mul_le_mul (Nat.mul_le_mul h6Impl h3) hsq
      _ = 2 ^ E := by rw [hBallIdentity_2, pow_add, pow_add]
  have h1P : 1 + (eSImpl ^ M + M + (G (G g) + 1) ^ ((m + r) ^ s + 1) + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2) ≤
      2 ^ (E + 1) := by
    have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
    have e2 : 2 ^ (E + 1) = 2 * 2 ^ E := by rw [pow_succ, mul_comm]
    omega
  have hGLeLam : G g ≤ 2 ^ Q := by
    have : Q < 2 ^ Q := Nat.lt_two_pow_self
    omega
  have hInjectiveEqBy : Q + (E + 1) ≤ G' g := by
    have : Q + (E + 1) ≤ 87 * Q ^ 5 := by rw [hBallIdentity_2]; omega
    omega
  calc _ ≤ 2 ^ Q * 2 ^ (E + 1) := Nat.mul_le_mul hGLeLam h1P
    _ = 2 ^ (Q + (E + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ G' g := Nat.pow_le_pow_right (by norm_num) hInjectiveEqBy

theorem cardLePow {a : ℕ} {G G' : ℕ → ℕ} (h : MatrixTranslateIsSymmPhaseCases a G G') (g k m r s : ℕ) (hk : k ≤ G g) (hs : s ≤ m)
    (ha : (m + r + 1) ^ (m + 1) ≤ a) :
    100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ G' g ∧ k + m * k ≤ G' g := by
  have h1 := powBoundInProof_295 h.1 (G g)
  have h2 : G (G g) ≤ G' g := powBoundInProof_1902 h (i := 2) (by norm_num) g
  have hG := powBoundInProof_7 h.1 g
  have charZeroSubEqZero : m + r + 1 ≤ a := le_trans (Nat.le_self_pow (by omega) _) ha
  set u := a + G g + 2 with hudef
  have hOneDivIdentity_2 : u ^ 5 ≤ u ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
  constructor
  · calc 100 * (k + s + 1) * (2 * G g + 2) ^ 3 ≤ 100 * u * (2 * u) ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (Nat.pow_le_pow_left (by omega) 3)
      _ = 800 * u ^ 4 := by ring
      _ ≤ u ^ 5 := by
          rw [pow_succ, mul_comm]
          exact Nat.mul_le_mul_left _ (by omega)
      _ ≤ G' g := hOneDivIdentity_2.trans (h1.trans h2)
  · calc k + m * k = (m + 1) * k := by ring
      _ ≤ u * u := Nat.mul_le_mul (by omega) (by omega)
      _ = u ^ 2 := (sq u).symm
      _ ≤ u ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G' g := hOneDivIdentity_2.trans (h1.trans h2)

theorem arithmeticOne {ι : Type} {e e' : ℕ} {R R' : ℝ} {t : ι → ℚ} (he : e ≤ e') (hR : R ≤ R')
    (h : MvPolynomialAevalCondition_2 e R t) : MvPolynomialAevalCondition_2 e' R' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hR, hz⟩

theorem exceptionalInProof {ι F : Type} [CommRing F] {e e' : ℕ} {t : ι → F} (he : e ≤ e')
    (h : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, MvPolynomialBoundedDegreeCondition.boundedDegree he hb, hz⟩

omit [Fintype σ] [DecidableEq σ] in
theorem polynomialMvPolynomial_44 (𝒮 : FieldCharZeroCharZeroData γ s (σ ⊕ Fin r)) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {g g' : ℕ}
    (hg : g ≤ g') (h : 𝒮.CardNatAbsCondition ρ g) : 𝒮.CardNatAbsCondition ρ g' := by
  obtain ⟨hγ, hW, hB, hA, hρ⟩ := h
  have hP : ∀ q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), NatDegreeBoundedDegreeCondition g q → NatDegreeBoundedDegreeCondition g' q :=
    fun q hq => ⟨hq.1.trans hg, fun k => MvPolynomialBoundedDegreeCondition.boundedDegree hg (hq.2 k)⟩
  exact ⟨hγ.trans hg, hP _ hW, hP _ hB, fun l => hP _ (hA l), fun i => MvPolynomialBoundedDegreeCondition.boundedDegree hg (hρ i)⟩

theorem quotOfSizeCard {τ τ' : Type} {g : ℕ} {w : τ → ℚ} (f : τ' → τ) {v : ℚ}
    (h : QuotOfSize g (w ∘ f) v) : QuotOfSize g w v := by
  obtain ⟨p, q, hp, hq, hNeInProof, heq⟩ := h
  refine ⟨rename f p, rename f q, MvPolynomialBoundedDegreeCondition.boundedDegreeRename hp f, MvPolynomialBoundedDegreeCondition.boundedDegreeRename hq f, ?_, ?_⟩
  · rwa [aeval_rename]
  · rwa [aeval_rename, aeval_rename]

theorem valueNonneg_2 (q : ℚ) : 0 ≤ ht q :=
  div_nonneg (Height.zero_le_logHeight₁ q) (Nat.cast_nonneg _)

end Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3

namespace Arithmetic.V.GrowthSteps
open MvPolynomial NumberField AbcStatement Arithmetic.V Arithmetic.V.EffectiveForm
open Fintype (card)
open Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3 Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.UniformlyEncardCondition_2
  Arithmetic.Variants.Toolkit.ParameterDependence.NumberFieldCardCondition_3.DetMulRowPadicNormTheory

theorem hstepHcoordHcoordHspan : HeightTransferCondition_4 := by
  intro hT hS schemeInProof_21 a G G' hstepImpl dvdTrans_5 hAevalNeZero_5 hBallMembership_2 hadmissible σ _ _ r 𝓛 g x V A ha hρ hsize isIntegralInProof_181
  choose ρ hρ using hρ
  have hG : ∀ b, b + 2 ≤ G b := addBound_4 hstepImpl.1
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have carrierInProof_15 : 1 ≤ 𝓛.heightImpl := by
    unfold IsAlgClosedCharZeroCondition_2.heightImpl
    linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => valueNonneg_2 (𝓛.c k)]
  have hgg : G g ≤ G' g := hmonoLeTransLe hstepImpl g
  have hpowImpl : (G' g : ℝ) ≤ 2 ^ G' g := by exact_mod_cast (Nat.lt_two_pow_self).le
  rcases dvdTrans_5 σ r 𝓛 g x V A ρ ha' hρ hsize isIntegralInProof_181 with hrel | ⟨γ, _, 𝒮, c, ϑ, hLogLeZ, hc, hvalImpl, hreg, hcoord, hq,
    hstepHcoord_2, hlast⟩
  · exact Or.inr (Or.inl (arithmeticOne hgg
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hgg.trans Nat.lt_two_pow_self.le)) (by linarith)) hrel))
  set t : Fin 𝓛.s → ℚ := fun i => x (.inl (𝓛.e i)) with adicAbvAddLeMax_2
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  set m := G (G (G g)) with hm
  have monicInProof_33 : Monotone G := hstepImpl.1.1
  have h1 : G g ≤ G (G g) := (Nat.le_add_right _ 2).trans (hG _)
  have h2 : G (G g) ≤ m := (Nat.le_add_right _ 2).trans (hG _)
  have hEvalDistinct_2 : 𝒮.CardNatAbsCondition ρ (G (G g)) := polynomialMvPolynomial_44 𝒮 ρ h1 hLogLeZ
  obtain ⟨κ, _, V', hHVHadmissible, hV'⟩ := hadmissible γ σ 𝓛.s r (G g) 𝒮 ρ 𝓛.e ha' hLogLeZ
  obtain ⟨ι, κ₂, _, _, Y, hι, hYbEqLam, hY⟩ := hBallMembership_2 γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl hEvalDistinct_2
  let Y' : κ₂ → MvPolynomial ((γ ⊕ Bool) ⊕ ι) ℤ := fun i => rename (Sum.map Sum.inl id) (Y i)
  have measurableInProof_42 : card (γ ⊕ Bool) ≤ m := by
    have := hLogLeZ.1
    simp only [Fintype.card_sum, Fintype.card_bool]
    have := hG (G g)
    omega
  have hT' := hT σ (γ ⊕ Bool) ι κ₂ κ m m V' Y' measurableInProof_42 hι (fun i => MvPolynomialBoundedDegreeCondition.boundedDegree h2 (hHVHadmissible i))
    (fun i => MvPolynomialBoundedDegreeCondition.boundedDegreeRename (hYbEqLam i) _) (by
      intro Ω _ _ _ t' c' hind hV
      have hc' : (Sum.elim (c' ∘ Sum.inl) fun b => cond b (c' (.inr true)) (c' (.inr false))) = c' := by
        funext k
        rcases k with k | b
        · rfl
        · cases b <;> rfl
      obtain ⟨hvalid, hIdealEqBy_3, hcoImpl⟩ := (hV' Ω t' (c' ∘ Sum.inl) (c' (.inr true))).1
        ⟨c' (.inr false), by rw [hc']; exact hV⟩
      obtain ⟨z, q, t₀, germInProof_16, hw⟩ := hAevalNeZero_5 γ σ Ω 𝓛.s r (G g) 𝒮 ρ 𝓛.e (c' ∘ Sum.inl) (t' ∘ 𝓛.e) (c' (.inr true))
        ha' hLogLeZ hvalid hIdealEqBy_3 (by rw [hcoImpl]; exact hind)
      obtain ⟨y, hy⟩ := (hY Ω (c' ∘ Sum.inl)).1 z q t₀ germInProof_16 hw
      refine ⟨y, fun i => ?_⟩
      simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id]
      exact hy i)
  obtain ⟨y₀, hy₀⟩ := (hV' ℚ (x ∘ Sum.inl) c ϑ).2 ⟨hvalImpl, hreg, by
    show 𝒮.coordImpl c t ϑ ∘ Sum.inl = x ∘ Sum.inl
    rw [hcoord]⟩
  set Ω := AlgebraicClosure ℚ
  rcases hT' Ω (algebraMap ℚ Ω ∘ (x ∘ Sum.inl)) (algebraMap ℚ Ω ∘ Sum.elim c fun b => cond b ϑ y₀) (by
      intro i
      rw [← Sum.comp_elim, aeval_algebraMap_apply, hy₀ i, map_zero]) with hexc | ⟨compElimAevalAlgebraMapApply, hIntermediateFieldEqBy⟩
  · left
    refine exceptionalInProof (powBoundInProof_506 hstepImpl g) ?_
    obtain ⟨H, hH, hb, hz⟩ := hexc
    refine ⟨H, hH, hb, (algebraMap ℚ Ω).injective ?_⟩
    rw [map_zero, ← aeval_algebraMap_apply]
    exact hz
  have aevalElim_16 : PolynomialElimination.AevalElimCondition Y (algebraMap ℚ (AlgebraicClosure ℚ) ∘ c) := by
    refine ⟨compElimAevalAlgebraMapApply, fun i => ?_⟩
    have := hIntermediateFieldEqBy i
    simp only [Y', aeval_rename, Sum.elim_comp_map, Function.comp_id] at this
    exact this
  obtain ⟨E, _, _, hNormBound_12, normBoundInProof, hdegImpl, hNormBound_7, isAlgebraicInProof_148⟩ := hS γ ι κ₂ ℚ m m Y c hι (fun i => hYbEqLam i) aevalElim_16
  obtain rfl : hNormBound_12 = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  obtain ⟨z, q, t₀, germInProof_16, hw, hzy, hqyImpl⟩ := (hY E (algebraMap ℚ E ∘ c)).2 normBoundInProof isAlgebraicInProof_148
  classical
  set eSImpl := PolynomialElimination.arithmeticInProof_13 m m
  set N := eSImpl ^ m + m + (G (G g) + 1) ^ ((card σ + r) ^ 𝓛.s + 1)
  set h := (eSImpl : ℝ) ^ 3 * (1 + ∑ j, ht (c j))
  have hsum : ∑ j, ht (c j) ≤ G g * (G g * 𝓛.heightImpl) := by
    calc ∑ j, ht (c j) ≤ ∑ _j : γ, (G g * 𝓛.heightImpl) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * 𝓛.heightImpl) := by simp
      _ ≤ G g * (G g * 𝓛.heightImpl) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hLogLeZ.1) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have triMapIntCastEq : 1 ≤ eSImpl := Nat.one_le_pow _ _ (by omega)
  have hh : 1 ≤ h := by
    have : (1 : ℝ) ≤ (eSImpl : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast triMapIntCastEq)
    have : 0 ≤ ∑ j, ht (c j) := Finset.sum_nonneg fun j _ => valueNonneg_2 (c j)
    nlinarith
  obtain ⟨z', m₀, m₁, h0, h1Impl, differentiableOnEqExp, hH1, hIdealEqBot, hzHspan_2⟩ := schemeInProof_21 γ σ E 𝓛.s r (G (G g)) N 𝒮 ρ c h
    (Finset.univ.image normBoundInProof) z q t₀ germInProof_16 hw (hdegImpl.trans (by simp only [N]; omega)) ((Finset.card_image_le).trans (by
      simp only [Finset.card_univ, N]; omega)) (by simp only [N]; omega) hh
    (by simpa using fun l => hNormBound_7 l) (fun b k => by simpa using hzy b k)
    (fun b I l k α => by simpa using hqyImpl b I l k α)
  have hK : G g * (1 + (N + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2)) ≤ 2 ^ G' g :=
    powBoundInProof_342 hstepImpl g (card σ) r 𝓛.s hs ha
  set K : ℕ := (N + 2) ^ 6 * eSImpl ^ 3 * (1 + G g ^ 2) with derivInProof_4
  have hHEqSum : h = (eSImpl : ℝ) ^ 3 * (1 + ∑ j, ht (c j)) := rfl
  clear_value K h N eSImpl
  have hLeAddLeftIdentity_3 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.le_add_left 1 1).trans ((Nat.le_add_left _ _).trans (hG g))
  have hKr : (G g : ℝ) * (1 + K) ≤ ((2 ^ G' g : ℕ) : ℝ) := by exact_mod_cast hK
  have hh' : ((N : ℝ) + 2) ^ 6 * h ≤ K * 𝓛.heightImpl := by
    have hsum' : 1 + ∑ j, ht (c j) ≤ (1 + (G g : ℝ) ^ 2) * 𝓛.heightImpl := by nlinarith
    calc ((N : ℝ) + 2) ^ 6 * h = ((N : ℝ) + 2) ^ 6 * eSImpl ^ 3 * (1 + ∑ j, ht (c j)) := by rw [hHEqSum]; ring
      _ ≤ ((N : ℝ) + 2) ^ 6 * eSImpl ^ 3 * ((1 + (G g : ℝ) ^ 2) * 𝓛.heightImpl) := by gcongr
      _ = K * 𝓛.heightImpl := by rw [derivInProof_4]; push_cast; ring
  have listHeightLog : 0 ≤ ((N : ℝ) + 2) ^ 6 * h := mul_nonneg (by positivity) (by linarith)
  have hΛ : ((N : ℝ) + 2) ^ 6 * h ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.heightImpl := by
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have h3 : (K : ℝ) * 𝓛.heightImpl ≤ G g * (1 + K) * 𝓛.heightImpl :=
      mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have h4 : (G g : ℝ) * (1 + K) * 𝓛.heightImpl ≤ ((2 ^ G' g : ℕ) : ℝ) * 𝓛.heightImpl :=
      mul_le_mul_of_nonneg_right hKr (by linarith)
    linarith
  rcases hlast E z' t₀ germInProof_16 _ hH1 hw.2.1 hIdealEqBot with hrel | hspanImpl
  · refine Or.inr (Or.inl (arithmeticOne hgg ?_ hrel))
    rw [abs_of_nonneg listHeightLog]
    calc (G g : ℝ) * (𝓛.heightImpl + ((N : ℝ) + 2) ^ 6 * h) ≤ G g * (𝓛.heightImpl + K * 𝓛.heightImpl) := by gcongr
      _ = G g * (1 + K) * 𝓛.heightImpl := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hKr (by linarith)
  refine Or.inr (Or.inr ⟨γ ⊕ (Fin (card σ) × γ), inferInstance, Sum.elim c fun p => (z' p.1 p.2 : ℚ), card σ,
    fun b l => x l * 𝒮.valuationIdentity_9 c t ϑ (Sum.elim (fun k => (z' b k : ℚ)) 0) l, ?_, ?_, le_rfl, ?_, ?_⟩)
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact (cardLePow hstepImpl g (card γ) (card σ) r 𝓛.s hLogLeZ.1 hs ha).2
  · rintro (k | ⟨b, k⟩)
    · refine (hc k).trans ?_
      push_cast
      gcongr
      exact (Nat.cast_le.mpr hgg).trans hpowImpl
    · exact (hH1 b k).trans hΛ
  · intro b l
    refine quotOfSize (cardLePow hstepImpl g (card γ) (card σ) r 𝓛.s hLogLeZ.1 hs ha).1 ?_
    refine quotOfSizeCard_10 𝒮 c t ϑ _ l _ (G g) (Sum.elim (fun k => .inl (.inl k)) fun j => .inr (.inl (𝓛.e j)))
      ?_ (fun k => .inl (.inr (b, k))) rfl (.inr l) hLogLeZ.2.1 hLogLeZ.2.2.1 (hLogLeZ.2.2.2.1 l)
      (quotOfSizeCard (Sum.map Sum.inl id) ?_) hreg
    · funext k
      rcases k with k | j <;> rfl
    · convert hq using 2
      funext k
      rcases k with k | j <;> rfl
  · exact valuationIdentityGt_4 𝓛 x V A isIntegralInProof_181 ρ hρ 𝒮 c ϑ hcoord hstepHcoord_2 z' m₀ m₁ h0 h1Impl _ (differentiableOnEqExp.trans hΛ) hspanImpl
      (hzHspan_2 t ϑ hreg)

end Arithmetic.V.GrowthSteps
