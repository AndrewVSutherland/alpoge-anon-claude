module
public import P.BombieriLangHeights.DivisorialModels.ValuationValuationSubring
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
public import P.BombieriLangHeights.DivisorialModels.LogNonneg

@[expose] public section

noncomputable section
namespace Arithmetic.DivisorialModels
open MvPolynomial Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.CompleteVarieties Arithmetic.ExplicitHeights.LiftLangCondition

namespace LiftCondition_39

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem aevalMemAdjoin {ι : Type} {O : ValuationSubring K} {z : ι → K} (hz : ArithmeticCondition_2 O z) (c : MvPolynomial ι ℤ) :
    aeval z c ∈ O := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hz.2 j)

theorem genMembershipMem {O : ValuationSubring K} {z : Fin n → K} (hz : ArithmeticCondition_2 O z) {s : K} (hs : s ∈ ring z) :
    s ∈ O := by
  induction hs using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hz.2 j
  | algebraMap q => rw [eq_ratCast]; exact hz.1 q
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aMemW {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    {p : Polynomial R} (hp : p.Monic) {b : K} (he : p.eval₂ φ b = 0) : b ∈ O := by
  let f : R →+* O := φ.codRestrict O hφ
  have hf : (algebraMap O K).comp f = φ := RingHom.ext fun _ => rfl
  have hint : IsIntegral O b := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact he⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact y.2

theorem xMemO_2 {O : ValuationSubring K} {z : Fin n → K} (hz : ArithmeticCondition_2 O z) {b : K}
    (hb : IsIntegral (ring z) b) : b ∈ O := by
  obtain ⟨p, hp, he⟩ := hb
  exact aMemW (algebraMap (ring z) K) (fun r => genMembershipMem hz r.2) hp he

theorem eval₂_mem {R : Type} [CommRing R] {O : ValuationSubring K} (φ : R →+* K) (hφ : ∀ r, φ r ∈ O)
    (p : Polynomial R) {b : K} (hb : b ∈ O) : p.eval₂ φ b ∈ O := by
  rw [Polynomial.eval₂_eq_sum_range]
  exact sum_mem fun k _ => mul_mem (hφ _) (pow_mem hb _)

theorem valuationLtOne_34 {O : ValuationSubring K} {a b : K} (ha : O.valuation a < 1) (hb : b ∈ O) :
    O.valuation (a * b) < 1 := by
  rw [map_mul]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff b).2 hb)).trans_lt ha

theorem aevalIdentity_42 {D : Fin n → Derivation ℚ K K} {z : Fin n → K} (hD : ArithmeticCondition_11 D z) (j : Fin n)
    (p : MvPolynomial (Fin n) ℤ) : D j (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    have h1 : pderiv j (p * X k) = p * pderiv j (X k) + X k * pderiv j p := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h1, map_mul, aeval_X, Derivation.leibniz, hp, hD j k, smul_eq_mul, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk; simp [pderiv_X_self]
    · simp [pderiv_X_of_ne (Ne.symm hjk), hjk]

theorem boundedDegreeModMonomial {h : ℕ} {c : MvPolynomial (Fin n) ℤ} (i : Fin n) (hc : Bounded h c) :
    Bounded h (modMonomial c (Finsupp.single i 1)) := by
  have hcoeff : ∀ m ∈ (modMonomial c (Finsupp.single i 1)).support,
      (modMonomial c (Finsupp.single i 1)).coeff m = c.coeff m := by
    intro m hm
    rw [mem_support_iff] at hm
    by_cases hle : Finsupp.single i 1 ≤ m
    · exact absurd (coeff_modMonomial_of_le _ hle) hm
    · exact coeff_modMonomial_of_not_le _ hle
  have hsub : (modMonomial c (Finsupp.single i 1)).support ⊆ c.support := by
    intro m hm
    have := hcoeff m hm
    rw [mem_support_iff] at hm ⊢
    rwa [← this]
  refine ⟨(Finset.sup_mono hsub).trans hc.1, le_trans ?_ hc.2⟩
  rw [Finset.sum_congr rfl fun m hm => congrArg Int.natAbs (hcoeff m hm)]
  exact Finset.sum_le_sum_of_subset hsub

theorem iNotMemModMonomial (c : MvPolynomial (Fin n) ℤ) (i : Fin n) :
    i ∉ (modMonomial c (Finsupp.single i 1)).vars := by
  rw [mem_vars]
  rintro ⟨d, hd, hi⟩
  rw [mem_support_iff] at hd
  apply hd
  apply coeff_modMonomial_of_le
  rw [Finsupp.single_le_iff]
  exact Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

def indepInProof_4 (z : Fin n → K) (hz : AlgebraicIndependent ℚ z) : FieldCharZeroCharZeroQuotData :=
  { K := K, τ := Fin n, y := z, indep := hz }

theorem algOfSize_16 (z : Fin n → K) (l : Fin n) : AlgOfSize 2 z (z l) := by
  obtain ⟨-, -, hX, -, hneg, -⟩ :=
    boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (X (some l)) (0 : MvPolynomial (Option (Fin n)) ℤ)
  obtain ⟨-, -, -, -, -, haddImpl, -⟩ :=
    boundedDegree_2 (Option (Fin n)) (Option (Fin n)) 1 1 (-X (some l)) (X none)
  refine ⟨-X (some l) + X none, ?_, haddImpl (hneg (hX _)) (hX _), by simp⟩
  rw [Ne, neg_add_eq_zero]
  exact fun h => Option.some_ne_none l (X_injective h)

variable {G : ℕ → ℕ}

theorem algOfSizeAeval_3 (hL : SizeCalculus.ModelCondition G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {b : ℕ} (hb : 2 ≤ b)
    {c : MvPolynomial (Fin n) ℤ} (hc : Bounded b c) : AlgOfSize (G b) z (aeval z c) := by
  obtain ⟨-, -, -, hC, -⟩ := boundedDegree_2 (Fin n) (Fin n) b b 0 0
  have h1 : Bounded b (1 : MvPolynomial (Fin n) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  exact (hL.2.1 (indepInProof_4 z hz) b (Fin n)).1 z (aeval z c) (fun l => algOfSize hb (algOfSize_16 z l))
    ⟨c, 1, hc, h1, by simp, by rw [map_one]; exact one_mul _⟩

theorem algOfSize_32 (hL : SizeCalculus.ModelCondition G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) {B : ℕ} (hB : 2 ≤ B) {y x : K}
    (hy : AlgOfSize B z y) (hx : QuotOfSize B (fun o : Option (Fin n) => o.elim y z) x) : AlgOfSize (G B) z x := by
  refine (hL.2.1 (indepInProof_4 z hz) B (Option (Fin n))).1 _ x (fun l => ?_) hx
  cases l with
  | none => exact hy
  | some j => exact algOfSize hB (algOfSize_16 z j)

theorem algOfSize_37 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z) (i : Fin n)
    {b : ℕ} {x : K} (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (x / z i) := by
  obtain ⟨-, -, -, -, hysImpl, -⟩ := hL.1 (indepInProof_4 z hz) b x x hx hx
  obtain ⟨-, -, -, hinv, -⟩ := hL.1 (indepInProof_4 z hz) (G b) (z i) (z i) (hysImpl i) (hysImpl i)
  have hb : b ≤ G (G b) := (hG.valuationStrictBound_2 b).le.trans (hG.1 (hG.valuationStrictBound_2 b).le)
  obtain ⟨-, hmul, -⟩ := hL.1 (indepInProof_4 z hz) (G (G b)) x (z i)⁻¹ (algOfSize hb hx) hinv
  rw [div_eq_mul_inv]
  exact hmul

theorem algOfSize_33 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) {z : Fin n → K} (hz : AlgebraicIndependent ℚ z)
    (i : Fin n) {b : ℕ} {x : K} (hx : AlgOfSize b z x) : AlgOfSize (G^[3] b) z (z i / x) := by
  obtain ⟨-, -, -, hinv, hysImpl, -⟩ := hL.1 (indepInProof_4 z hz) b x x hx hx
  obtain ⟨-, hmul, -⟩ := hL.1 (indepInProof_4 z hz) (G b) (z i) x⁻¹ (hysImpl i) hinv
  rw [div_eq_mul_inv]
  exact algOfSize (hG.1 (hG.valuationStrictBound_2 (G b)).le) hmul

variable {O : ValuationSubring K} {z : Fin n → K} {D : Fin n → Derivation ℚ K K} {i : Fin n}

theorem oMembership_16 (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (hz : AlgebraicIndependent ℚ z) (hD : ArithmeticCondition_11 D z) {b : ℕ}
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
    Valuation.map_add_lt _ (valuationLtOne_34 hxv (hstar _ hu (algOfSize_33 hG hL hz i hx) i))
      (valuationLtOne_34 hu1 (hstar x hxO (algOfSize (hG.bLePow 3 b) hx) i))
  rw [← h1, map_one] at hlt
  exact lt_irrefl _ hlt

theorem algebraicIndependentHsplit (hG : ValuationCondition G) (hL : SizeCalculus.ModelCondition G) (modMonomialInProof : CharZeroValuationSubringCondition_8) (hz : AlgebraicIndependent ℚ z)
    (hD : ArithmeticCondition_11 D z) (hc : ArithmeticCondition_2 O z) (hi : O.valuation (z i) < 1) {h : ℕ}
    (hstar : ∀ x ∈ O, AlgOfSize (G^[3] (G (h * h + h + 2))) z x → ∀ j, D j x ∈ O) : ValuationMvPolynomialCondition_3 h O z i := by
  refine ⟨hc, hi, fun c hbc hdvd => ?_⟩
  have hzi : z i ≠ 0 := hz.ne_zero i
  have hsplit : aeval z c = z i * aeval z (divMonomial c (Finsupp.single i 1)) +
      aeval z (modMonomial c (Finsupp.single i 1)) := by
    conv_lhs => rw [← divMonomial_add_modMonomial_single c i]
    rw [map_add, map_mul, aeval_X]
  have hr1 : O.valuation (aeval z (modMonomial c (Finsupp.single i 1))) = 1 := by
    by_contra hNeInProof
    have hlt := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (aevalMemAdjoin hc (modMonomial c (Finsupp.single i 1)))) hNeInProof
    have hr0 : modMonomial c (Finsupp.single i 1) ≠ 0 := fun h0 => hdvd (X_dvd_iff_modMonomial_eq_zero.2 h0)
    obtain ⟨p, j, hp, hj, hpvImpl, hpd⟩ := modMonomialInProof K O n h z _ hc hr0 (boundedDegreeModMonomial i hbc) hlt
    have hji : j ≠ i := by rintro rfl; exact iNotMemModMonomial c j hj
    have hx : AlgOfSize (G (h * h + h + 2)) z (aeval z p) :=
      algOfSizeAeval_3 hL hz (by omega) (boundedDegree (by omega) hp)
    have hq := oMembership_16 (i := i) hG hL hz hD hstar hpvImpl hx
    have hd := hstar _ hq (algOfSize_37 hG hL hz i hx) j
    have heq : D j (aeval z p) = z i * D j (aeval z p / z i) := by
      have hp' : aeval z p = z i * (aeval z p / z i) := by field_simp
      conv_lhs => rw [hp']
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hD j i, if_neg hji, mul_zero, add_zero]
    rw [← aevalIdentity_42 hD j p, heq] at hpd
    exact (valuationLtOne_34 hi hd).ne hpd
  rw [hsplit, (O.valuation).map_add_eq_of_lt_right (by rw [hr1]; exact valuationLtOne_34 hi (aevalMemAdjoin hc _)), hr1]

theorem aMembership_32 (hLinearIndependentGt : CharZeroValuationSubringCondition_13) {O' : ValuationSubring K} (hz : AlgebraicIndependent ℚ z) {h : ℕ}
    (ltIffLeAndNe : ValuationMvPolynomialCondition_3 h O z i) (hc' : ArithmeticCondition_2 O' z)
    (hO' : ∀ b, IsIntegral (ring z) b → O.valuation b = 1 → O'.valuation b = 1) {a : K} (ha : a ∈ O)
    (hsize : AlgOfSize h z a) : a ∈ O' := by
  obtain ⟨b, hb, hba, hb1⟩ := hLinearIndependentGt K O n h z i a hz ltIffLeAndNe hsize ha
  have hIfPosIdentity := hO' b hb hb1
  have hb0Impl : b ≠ 0 := by rintro rfl; simp at hb1
  have hAevalEqMapInv : b⁻¹ ∈ O' := by rw [← O'.valuation_le_one_iff, map_inv₀, hIfPosIdentity, inv_one]
  have hab : a = b * a * b⁻¹ := by field_simp
  rw [hab]
  exact mul_mem (xMemO_2 hc' hba) hAevalEqMapInv

end LiftCondition_39

open LiftCondition_39 in
theorem hspanHstar : LiftCondition_39 := by
  intro realInProof_89 modMonomialInProof hLinearIndependentGt hOrdNonneg wittVector_117 hAD isTranscendenceBasisInProof_37 hTotalDegreeEqBy G G' liftInProof_39 hL leMaxRight g K _ _ O n z D i hspanImpl hD hc hi hstar
  have hG : ValuationCondition G := liftInProof_39.1
  have hz : AlgebraicIndependent ℚ z := hspanImpl.1
  have hzi : z i ≠ 0 := hz.ne_zero i
  have coeffEqSupport : ∀ {c m : ℕ}, c ≤ 1000 → 2 ≤ m → c ≤ G^[m] g := fun hc hm =>
    hG.up (hc.trans (hG.powBoundInProof_7 g)) hm
  have computableGtPow_5 : ∀ {m m' : ℕ}, m ≤ m' → G^[m] g ≤ G^[m'] g := fun hm => hG.powLeSize hm le_rfl
  have star : ∀ m ≤ 99, ∀ x ∈ O, AlgOfSize (G^[m] g) z x → ∀ j, D j x ∈ O :=
    fun m hm x hx hs => hstar x hx (algOfSize (liftInProof_39.le le_rfl hm) hs)
  obtain ⟨y, W, hgen, hW, hy⟩ := leMaxRight g K n z hspanImpl
  have hModMonomial := fun k => hTotalDegreeEqBy K n (G g) k z D i y W hD hgen hW
  have hG2Impl : 2 ≤ G g := (hG.addBound_4 g).trans' (by omega)
  have h4 : 4 * G g ≤ G^[5] g := hG.mulLeMax (coeffEqSupport (by norm_num) (by norm_num)) (computableGtPow_5 (m := 1) (m' := 4) (by norm_num))
  have hN : G (4 * G g) ≤ G^[6] g := hG.powBoundInProof_4 h4
  have hde : AlgOfSize (G (4 * G g)) z (subalgebraMetric z y W.derivative) :=
    algOfSize_32 hL hz (by omega) (algOfSize (by omega) hy) (hModMonomial 0).2
  have hderImpl : ∀ k ≤ G (4 * G g) + 1, AlgOfSize (G^[11] g) z ((D i)^[k] y) := by
    intro k hk
    have h2 : G (4 * G g) + 2 ≤ G^[7] g := hG.add_memInProof hN (coeffEqSupport (by norm_num) (by norm_num))
    have ha : G g + (k + 1) ≤ G^[8] g := hG.add_memInProof (computableGtPow_5 (m := 1) (m' := 7) (by norm_num)) (by omega)
    have ha3Impl : (G g + k + 1) ^ 3 ≤ G^[9] g := hG.derivIdealSheafIterate_pow_le (by omega) (coeffEqSupport (by norm_num) (by norm_num))
    have hB : 30 * (G g + k + 1) ^ 3 ≤ G^[10] g := hG.mulLeMax (coeffEqSupport (by norm_num) (by norm_num)) ha3Impl
    have hle : G g + k + 1 ≤ (G g + k + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    exact algOfSize (hG.powBoundInProof_4 hB)
      (algOfSize_32 hL hz (by omega) (algOfSize (by omega) hy) (hModMonomial k).1)
  have hlev : G^[3] (G (G^[11] g * G^[11] g + G^[11] g + 2)) ≤ G^[17] g := by
    have h1 : G^[11] g * G^[11] g ≤ G^[12] g := hG.mulLeMax le_rfl le_rfl
    have h2 : G^[11] g + 2 ≤ G^[12] g := hG.add_memInProof le_rfl (coeffEqSupport (by norm_num) (by norm_num))
    have h3 : G^[11] g * G^[11] g + (G^[11] g + 2) ≤ G^[13] g := hG.add_memInProof h1 h2
    have h5 : G^[11] g * G^[11] g + G^[11] g + 2 ≤ G^[13] g := by omega
    exact hG.powBoundInProof_32 3 (hG.powBoundInProof_4 h5)
  have hPowIdentity_354 : ValuationMvPolynomialCondition_3 (G^[11] g) O z i :=
    algebraicIndependentHsplit hG hL modMonomialInProof hz hD hc hi fun x hx hs => star 17 (by norm_num) x hx (algOfSize hlev hs)
  obtain ⟨O', hHunit_2, hunit⟩ := wittVector_117 K O n z i hz hc hi
  have hc' : ArithmeticCondition_2 O' z := (hHunit_2 0).1
  have step : ∀ a ∈ O, AlgOfSize (G^[11] g) z a → a ∈ O' := fun a ha hs =>
    aMembership_32 hLinearIndependentGt hz hPowIdentity_354 hc' hunit ha hs
  have hyO : y ∈ O := aMemW (aeval z).toRingHom (fun r => aevalMemAdjoin hc r) hgen.1
    (show W.eval₂ (aeval z).toRingHom y = 0 from hgen.2.1)
  have hPowEqBy_158 : ∀ k ≤ G (4 * G g) + 1, (D i)^[k] y ∈ O := by
    intro k hk
    induction k with
    | zero => exact hyO
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact star 11 (by norm_num) _ (ih (by omega)) (hderImpl k (by omega)) i
  have hStepIdentity_8 : y ∈ O' := step y hyO (algOfSize (computableGtPow_5 (m := 1) (by norm_num)) hy)
  have hDerivativeIdentity_20 : W.derivative.eval₂ (aeval z).toRingHom y ∈ O' :=
    LiftCondition_39.eval₂_mem (aeval z).toRingHom (fun r => aevalMemAdjoin hc' r) W.derivative hStepIdentity_8
  have hquot := (hOrdNonneg K O' n (G (4 * G g)) z i _ hz (hHunit_2 _) hde hgen.2.2.1).1 hDerivativeIdentity_20
  refine ⟨O', hAD K O' n z i hzi hHunit_2,
    isTranscendenceBasisInProof_37 K O' n (G (4 * G g)) z D i y W ((realInProof_89 K n z).1 g hspanImpl) hD hHunit_2 hgen hquot
      (fun k hk => step _ (hPowEqBy_158 k hk) (hderImpl k hk)),
    fun x hx => ⟨fun hxO => step x hxO (algOfSize (hG.bLePow 11 g) hx), fun hxv => ?_⟩⟩
  have hq : x / z i ∈ O := oMembership_16 hG hL hz hD (fun x hx hs => star 3 (by norm_num) x hx hs) hxv hx
  have hq' : x / z i ∈ O' := step _ hq (algOfSize (computableGtPow_5 (by norm_num)) (algOfSize_37 hG hL hz i hx))
  have hxz : x = z i * (x / z i) := by field_simp
  rw [hxz]
  exact valuationLtOne_34 (hHunit_2 0).2.1 hq'

end Arithmetic.DivisorialModels
