module
public import P.BombieriLangHeights.ExplicitTowerBounds.DerivIdealSheafIteratePowLe
public import P.BombieriLangHeights.ExplicitTowerBounds.ArithmeticCondition
public import P.BombieriLangHeights.DivisorialModels.ModMonomialCoeffModMonomialOfLe

@[expose] public section

noncomputable section
namespace Arithmetic.TowerFactorials
open AbcStatement MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.SchemeSetting Arithmetic.CompleteVarieties Arithmetic.DivisorialModels Arithmetic.ExplicitHeights.LiftLangCondition

namespace LiftCondition_39

variable {a : ℕ} {G : ℕ → ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem addBound_4 (hG : lamInProof a G) (i b : ℕ) : a + G^[i] b + 2 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.add_memInProof _

theorem algOfSizeAeval_3 (hG : lamInProof a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {b : ℕ}
    (hb : 2 ≤ b) {c : MvPolynomial (Fin n) ℤ} (hc : Bounded b c) : AlgOfSize (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := boundedDegree_2 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  refine (hG.field K n z hz hn).quot b (Fin n) z (aeval z c) ?_
    (fun l => algOfSize hb (DivisorialModels.LiftCondition_39.algOfSize_16 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩
  rw [Fintype.card_fin]
  exact hn.trans ((Nat.le_add_right a 2).trans (Nat.le_self_pow (by norm_num) _))

theorem algOfSize_32 (hG : lamInProof a G) {z : Fin n → K} (hz : IsTranscendenceBasis ℚ z) (hn : n ≤ a) {B : ℕ}
    (hB : 2 ≤ B) {y x : K} (hy : AlgOfSize B z y) (hx : QuotOfSize B (fun o : Option (Fin n) => o.elim y z) x) :
    AlgOfSize (G B) z x := by
  refine (hG.field K n z hz hn).quot B (Option (Fin n)) _ x ?_ (fun l => ?_) hx
  · rw [Fintype.card_option, Fintype.card_fin]
    exact (Nat.add_le_add_right hn 1).trans ((by omega : a + 1 ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _))
  · cases l with
    | none => exact hy
    | some j => exact algOfSize hB (DivisorialModels.LiftCondition_39.algOfSize_16 z j)

theorem algOfSize_37 (hG : lamInProof a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, hysImpl, -⟩ := hG.algOfSizeNatAbs (DivisorialModels.LiftCondition_39.indepInProof_4 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hG.algOfSizeNatAbs (DivisorialModels.LiftCondition_39.indepInProof_4 z hz) (G b) (z i) (z i) (hysImpl i) (hysImpl i)
  have hb : b ≤ G (G b) := hG.bLePow 2 b
  obtain ⟨-, hmul, -⟩ := hG.algOfSizeNatAbs (DivisorialModels.LiftCondition_39.indepInProof_4 z hz) (G (G b)) x (z i)⁻¹
    (algOfSize hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem algOfSize_33 (hG : lamInProof a G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n) {b : ℕ} {x : K}
    (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, hysImpl, -⟩ := hG.algOfSizeNatAbs (DivisorialModels.LiftCondition_39.indepInProof_4 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hG.algOfSizeNatAbs (DivisorialModels.LiftCondition_39.indepInProof_4 z hz) (G b) (z i) x⁻¹ (hysImpl i) hinv
  rw [div_eq_mul_inv]
  exact algOfSize (hG.mono (hG.bLePow 1 (G b))) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem oMembership_16 (hG : lamInProof a G) (hz : AlgebraicIndependent ℚ z) (hD : ArithmeticCondition_11 D z) {b : ℕ}
    (hstar : ∀ x ∈ O, AlgOfSize (G^[3] b) z x → ∀ j, D j x ∈ O) {x : K} (hxv : O.valuation x < 1)
    (hx : AlgOfSize b z x) : x / z i ∈ O := by
  by_contra hq
  have hx0 : x ≠ 0 := by rintro rfl; simp at hq
  have hu : z i / x ∈ O := by
    rcases O.mem_or_inv_mem (x / z i) with h | h
    · exact absurd h hq
    · rwa [inv_div] at h
  have hu1 : O.valuation (z i / x) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 hu) fun h1 => hq ?_
    rw [← O.valuation_le_one_iff, ← inv_div, map_inv₀, h1, inv_one]
  have hxO : x ∈ O := (O.valuation_le_one_iff x).1 hxv.le
  have h1 : D i (x * (z i / x)) = x * D i (z i / x) + z i / x * D i x := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hxz : x * (z i / x) = z i := by field_simp
  rw [hxz, hD i i, if_pos rfl] at h1
  have hlt : O.valuation (x * D i (z i / x) + z i / x * D i x) < 1 :=
    Valuation.map_add_lt _
      (DivisorialModels.LiftCondition_39.valuationLtOne_34 hxv (hstar _ hu (algOfSize_33 hG hz i hx) i))
      (DivisorialModels.LiftCondition_39.valuationLtOne_34 hu1 (hstar x hxO (algOfSize (hG.bLePow 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem algebraicIndependentHsplit (hG : lamInProof a G) (modMonomialInProof : CharZeroValuationSubringCondition_8) (hT : IsTranscendenceBasis ℚ z) (hn : n ≤ a)
    (hD : ArithmeticCondition_11 D z) (hc : ArithmeticCondition_2 O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (hstar : ∀ x ∈ O, AlgOfSize (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : ValuationMvPolynomialCondition_3 h O z i := by
  have hz : AlgebraicIndependent ℚ z := hT.1
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra hNeInProof
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2
      (DivisorialModels.LiftCondition_39.aevalMemAdjoin hc (modMonomial c (Finsupp.single i 1)))) hNeInProof
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, hpvImpl, hpd⟩ :=
      modMonomialInProof K O n h z _ hc hr0 (DivisorialModels.LiftCondition_39.boundedDegreeModMonomial i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact DivisorialModels.LiftCondition_39.iNotMemModMonomial c j hj
    have hx : AlgOfSize (G (h * h + h + 2)) z (aeval z p) :=
      algOfSizeAeval_3 hG hT hn (by omega) (boundedDegree (by omega) hp)
    have hq := oMembership_16 (i := i) hG hz hD hstar hpvImpl hx
    have hd := hstar _ hq (algOfSize_37 hG hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp [hz.ne_zero i]
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← DivisorialModels.LiftCondition_39.aevalIdentity_42 hD j p, heq] at hpd
    exact (DivisorialModels.LiftCondition_39.valuationLtOne_34 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by
    rw [hr1]; exact DivisorialModels.LiftCondition_39.valuationLtOne_34 hi (DivisorialModels.LiftCondition_39.aevalMemAdjoin hc _)), hr1]

end LiftCondition_39

open Arithmetic.TowerFactorials.LiftCondition_39 in
theorem hspanHstar : LiftCondition_39 := by
  intro modMonomialInProof hLinearIndependentGt hOrdNonneg wittVector_117 hAD isTranscendenceBasisInProof_37 hTotalDegreeEqBy a G G' stepsInProof leMaxRight g K _ _ O n z D i hspanImpl hD hc hi hstar
  have hG : lamInProof a G := stepsInProof.1
  have hT : IsTranscendenceBasis ℚ z := hspanImpl.1
  have hn : n ≤ a := hspanImpl.2.1
  have hz : AlgebraicIndependent ℚ z := hT.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have computableGtPow_5 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.powBoundInProof_6 hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, AlgOfSize (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => hstar x hx (algOfSize ((computableGtPow_5 hm).trans (stepsInProof.2 g)) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := leMaxRight g K n z hspanImpl
  have hModMonomial := fun k => hTotalDegreeEqBy K n (G g) k z D i y W hD hgen hW
  have hG2Impl : 2 ≤ G g := (hG.add_memInProof g).trans' (by omega)
  have hg1 : G g ≤ a + G^[1] g := Nat.le_add_left _ _
  have h4 : 4 * G g ≤ G^[2] g := by
    have h : 4 * (G g * 0 + G g + 0 + 1) ≤ G^[2] g := hG.addLeMax_3 hg1 (Nat.zero_le _)
    omega
  have hN : G (4 * G g) ≤ G^[3] g := hG.powBoundInProof_4 h4
  have hde : AlgOfSize (G (4 * G g)) z (subalgebraMetric z y W.derivative) :=
    algOfSize_32 hG hT hn (by omega) (algOfSize (by omega) hy) (hModMonomial 0).2
  have hderImpl : ∀ k ≤ G (4 * G g) + 1, AlgOfSize (G^[7] g) z ((D i)^[k] y) := by
    intro k hk
    have ltTransPolynomialIdentityLt : a + G^[3] g + 2 ≤ G^[4] g := addBound_4 hG 3 g
    have hPowIdentity_935 : G g ≤ G^[4] g := computableGtPow_5 (m := 1) (m' := 4) (by norm_num)
    have hPowBound_78 : G g ≤ a + G^[4] g := hPowIdentity_935.trans (Nat.le_add_left _ _)
    have hPowLeT_2 : k + 1 ≤ a + G^[4] g := by omega
    have h5 : 4 * (G g * (k + 1) + G g + (k + 1) + 1) ≤ G^[5] g := hG.addLeMax_3 hPowBound_78 hPowLeT_2
    have h6Impl : (2 * (G g + k + 1)) ^ 4 ≤ G^[6] g := hG.derivIdealSheafIterate_pow_le (by omega)
    have hPowBound_74 : 30 * (G g + k + 1) ^ 3 ≤ (2 * (G g + k + 1)) ^ 4 := by
      have ht : 2 ≤ G g + k + 1 := by omega
      generalize G g + k + 1 = t at ht ⊢
      calc 30 * t ^ 3 ≤ 16 * t * t ^ 3 := Nat.mul_le_mul_right _ (by omega)
        _ = (2 * t) ^ 4 := by ring
    have h7 : G (30 * (G g + k + 1) ^ 3) ≤ G^[7] g := hG.powBoundInProof_4 (hPowBound_74.trans h6Impl)
    have hX : G g + k + 1 ≤ 30 * (G g + k + 1) ^ 3 :=
      (Nat.le_self_pow (by norm_num) _).trans (Nat.le_mul_of_pos_left _ (by norm_num))
    exact algOfSize h7 (algOfSize_32 hG hT hn (by omega) (algOfSize (by omega) hy) (hModMonomial k).1)
  have hlev : G^[3] (G (G^[7] g * G^[7] g + G^[7] g + 2)) ≤ G^[12] g := by
    have h1 : 4 * (G^[7] g * G^[7] g + G^[7] g + G^[7] g + 1) ≤ G^[8] g :=
      hG.addLeMax_3 (Nat.le_add_left _ _) (Nat.le_add_left _ _)
    have h2 : G (G^[7] g * G^[7] g + G^[7] g + 2) ≤ G^[9] g := hG.powBoundInProof_4 (by omega)
    have e : G^[3] (G^[9] g) = G^[12] g := (Function.iterate_add_apply G 3 9 g).symm
    exact (hG.mono.iterate 3 h2).trans e.le
  have hPowIdentity_354 : ValuationMvPolynomialCondition_3 (G^[7] g) O z i :=
    algebraicIndependentHsplit hG modMonomialInProof hT hn hD hc hi fun x hx hs => star 12 (by norm_num) x hx (algOfSize hlev hs)
  obtain ⟨O', hHunit_2, hunit⟩ := wittVector_117 K O n z i hz hc hi
  have hc' : ArithmeticCondition_2 O' z := (hHunit_2 0).1
  have step : ∀ a ∈ O, AlgOfSize (G^[7] g) z a → a ∈ O' := fun a ha hs =>
    DivisorialModels.LiftCondition_39.aMembership_32 hLinearIndependentGt hz hPowIdentity_354 hc' hunit ha hs
  have hyO : y ∈ O := DivisorialModels.LiftCondition_39.aMemW (aeval z).toRingHom
    (fun r => DivisorialModels.LiftCondition_39.aevalMemAdjoin hc r) hgen.1 (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have hPowEqBy_158 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact hyO
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 7 (by norm_num) _ (ih (by omega)) (hderImpl k (by omega)) i
  have hPowIdentity_575 : G g ≤ G^[7] g := computableGtPow_5 (m := 1) (by norm_num)
  have hStepIdentity_8 : y ∈ O' := step y hyO (algOfSize hPowIdentity_575 hy)
  have hDerivativeIdentity_20 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    DivisorialModels.LiftCondition_39.eval₂_mem (aeval z).toRingHom
      (fun r => DivisorialModels.LiftCondition_39.aevalMemAdjoin hc' r) W.derivative hStepIdentity_8
  have hquot := (hOrdNonneg K O' n (G (4 * G g)) z i _ hz (hHunit_2 _) hde hgen.2.2.1).1 hDerivativeIdentity_20
  refine ⟨O', hAD K O' n z i hzi hHunit_2,
    isTranscendenceBasisInProof_37 K O' n (G (4 * G g)) z D i y W hT hD hHunit_2 hgen hquot (fun k hk => step _ (hPowEqBy_158 k hk) (hderImpl k hk)),
    fun x hx => ⟨fun hxO => step x hxO (algOfSize (hG.bLePow 7 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := oMembership_16 hG hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (algOfSize (computableGtPow_5 (by norm_num)) (algOfSize_37 hG hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact DivisorialModels.LiftCondition_39.valuationLtOne_34 (hHunit_2 0).2.1 hq'

end Arithmetic.TowerFactorials
