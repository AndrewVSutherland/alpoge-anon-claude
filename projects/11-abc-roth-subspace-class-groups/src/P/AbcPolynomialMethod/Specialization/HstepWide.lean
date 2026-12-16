import P.AbcPolynomialMethod.Specialization.WittVectorDivisibility
import P.AbcPolynomialMethod.Specialization.LogPosDivNonneg

noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Module
open Arithmetic.modularFormCard (varLocalHeight logDiscr)
open Fintype (card)

private theorem addLeMax_18 {y i j x z : ℕ} (hy : 2 ≤ y) (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x + z ≤ y ^ (max i j + 1) := by
  have h1 : y ^ i ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_left i j)
  have h2 : y ^ j ≤ y ^ max i j := Nat.pow_le_pow_right (by omega) (le_max_right i j)
  calc x + z ≤ y ^ max i j * 2 := by omega
    _ ≤ y ^ max i j * y := Nat.mul_le_mul_left _ hy
    _ = y ^ (max i j + 1) := (pow_succ y _).symm

private theorem xLePow_28 {y x K : ℕ} (hy : 2 ≤ y) (N : ℕ) (hK : N + 3 ≤ K)
    (hx : x ≤ 8 * y ^ N) : x ≤ y ^ K := by
  have h : 2 ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left hy 3
  calc x ≤ y ^ N * 2 ^ 3 := by omega
    _ ≤ y ^ N * y ^ 3 := Nat.mul_le_mul_left _ h
    _ = y ^ (N + 3) := (pow_add y N 3).symm
    _ ≤ y ^ K := Nat.pow_le_pow_right (by omega) hK

private theorem mulLePow_30 {y i j x z : ℕ} (hx : x ≤ y ^ i) (hz : z ≤ y ^ j) :
    x * z ≤ y ^ (i + j) := by
  rw [pow_add]
  exact Nat.mul_le_mul hx hz

private theorem powBoundInProof_154 {y i x : ℕ} (hx : x ≤ y ^ i) (c : ℕ) : x ^ c ≤ y ^ (i * c) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left hx c

private theorem addLePow_48 {y : ℕ} (hy : 2 ≤ y) (x : ℕ) : x ≤ y ^ x :=
  (Nat.lt_pow_self (by omega)).le

private theorem xLePow_15 {y i j x : ℕ} (hy : 1 ≤ y) (hx : x ≤ y ^ i) (h : i ≤ j) :
    x ≤ y ^ j :=
  hx.trans (Nat.pow_le_pow_right hy h)

private theorem factorialLePow_18 {y : ℕ} (hy : 2 ≤ y) (m : ℕ) : m.factorial ≤ y ^ (m * m) :=
  (Nat.factorial_le_pow m).trans ((Nat.pow_le_pow_left (addLePow_48 hy m) m).trans_eq
    (pow_mul y m m).symm)

private theorem powBoundInProof_50 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) {Z x c : ℕ}
    (hx : x ≤ (Z + 2) ^ c) (hc : c ≤ (a + 10) ^ 2) : x ≤ G Z :=
  hx.trans ((Nat.pow_le_pow_left (by omega) c).trans
    ((Nat.pow_le_pow_right (by omega) hc).trans (hG.2 Z)))

private theorem nLeAdd {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (x : ℕ) : x < G x :=
  powBoundInProof_50 hG (x := x + 1) (c := 1) (by rw [pow_one]; omega) (Nat.one_le_pow _ _ (by omega))

set_option maxHeartbeats 400000 in
private theorem logBound_6 {a z d k b a' κ E m addSubgroupLam c₀ N₂ Gg TopSubringTopEquivLeftInvEqRightData hNonsingInvMulIdentity W₀ PullBindCondition T A S₀ M : ℕ}
    (hz : 100 ≤ z) (hd : d ≤ z) (hk : k ≤ z) (hb : b ≤ z) (ha' : a' ≤ z) (hκ : κ ≤ z) (hE : E ≤ z)
    (hm : m ≤ z) (shortInProof_3 : addSubgroupLam ≤ z) (hc₀ : c₀ ≤ z) (hN₂ : N₂ ≤ z) (hFInProof : Gg ≤ z) (polynomialEval_19 : TopSubringTopEquivLeftInvEqRightData ≤ z)
    (hGX : hNonsingInvMulIdentity ≤ z) (monicInProof_36 : W₀ = κ * k + addSubgroupLam + 2) (hSumMemRange : PullBindCondition = Gg * (k + 1) + 2 * d)
    (hT : T = k + b * k + (d + 1 + E) * PullBindCondition + 2 * W₀) (hA : A = c₀ * T + 1 + a' * W₀ + d * a' * W₀)
    (hCardIdentity_4 : S₀ = 4 * d * A * (4 * W₀ * d + 1) ^ a)
    (hM : M = (S₀ + d + 2) * TopSubringTopEquivLeftInvEqRightData + (k + 2 + T) + (S₀ + d + 2) + N₂ +
      (k + d * (2 * PullBindCondition + W₀ + m * W₀ + 1) + m * m)) :
    4 + 1 + (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * hNonsingInvMulIdentity) + 3 ≤
      (z + 2) ^ (32 + 10 * a) := by
  have hy : 2 ≤ z + 2 := by omega
  have hy1 : 1 ≤ z + 2 := by omega
  have aevalIdentity_50 : ∀ x, x ≤ z + 2 → x ≤ (z + 2) ^ 1 := fun x h => by rw [pow_one]; exact h
  have up : ∀ {x i : ℕ}, x ≤ (z + 2) ^ i → ∀ j, i ≤ j → x ≤ (z + 2) ^ j :=
    fun h j hij => xLePow_15 hy1 h hij
  have hDistStrictBound := aevalIdentity_50 d (by omega)
  have hLogLeZ_2 := aevalIdentity_50 k (by omega)
  have hAevalIdentityIdentity_9 := aevalIdentity_50 (k + 1) (by omega)
  have hbz := aevalIdentity_50 b (by omega)
  have hDerivationIdentity_3 := aevalIdentity_50 a' (by omega)
  have hAevalIdentityIdentity_13 := aevalIdentity_50 κ (by omega)
  have hEqInProof_43 := aevalIdentity_50 E (by omega)
  have mulRightInProof := aevalIdentity_50 m (by omega)
  have hCz := aevalIdentity_50 addSubgroupLam (by omega)
  have hAevalIdentityIdentity_12 := aevalIdentity_50 c₀ (by omega)
  have reflInProof_9 := aevalIdentity_50 N₂ (by omega)
  have hAevalIdentityIdentity_16 := aevalIdentity_50 Gg (by omega)
  have hAevalIdentityIdentity_14 := aevalIdentity_50 TopSubringTopEquivLeftInvEqRightData (by omega)
  have hAevalIdentityIdentity_10 := aevalIdentity_50 hNonsingInvMulIdentity (by omega)
  have hMulMemLattice_2 := aevalIdentity_50 2 (by omega)
  have hPowBound_124 := aevalIdentity_50 4 (by omega)
  have hAevalIdentityIdentity_11 := aevalIdentity_50 8 (by omega)
  have hSubDistinct := aevalIdentity_50 1 (by omega)
  have hW : W₀ ≤ (z + 2) ^ 5 := by
    have h1 := up (mulLePow_30 hAevalIdentityIdentity_13 hLogLeZ_2) 2 (by norm_num)
    have h2 := up hCz 2 (by norm_num)
    have h3 := up hMulMemLattice_2 2 (by norm_num)
    exact xLePow_28 hy 2 (by omega) (by rw [monicInProof_36]; linarith)
  have hP : PullBindCondition ≤ (z + 2) ^ 5 := by
    have h1 := up (mulLePow_30 hAevalIdentityIdentity_16 hAevalIdentityIdentity_9) 2 (by norm_num)
    have h2 := up (mulLePow_30 hMulMemLattice_2 hDistStrictBound) 2 (by norm_num)
    exact xLePow_28 hy 2 (by omega) (by rw [hSumMemRange]; linarith)
  have hD1 : d + 1 + E ≤ (z + 2) ^ 4 := xLePow_28 hy 1 (by omega) (by linarith)
  have hTT : T ≤ (z + 2) ^ 12 := by
    have h1 := up hLogLeZ_2 9 (by norm_num)
    have h2 := up (mulLePow_30 hbz hLogLeZ_2) 9 (by norm_num)
    have h3 := up (mulLePow_30 hD1 hP) 9 (by norm_num)
    have h4 := up (mulLePow_30 hMulMemLattice_2 hW) 9 (by norm_num)
    exact xLePow_28 hy 9 (by omega) (by rw [hT]; linarith)
  have hIntegrableGtMul_2 : A ≤ (z + 2) ^ 16 := by
    have h1 := up (mulLePow_30 hAevalIdentityIdentity_12 hTT) 13 (by norm_num)
    have h2 := up hSubDistinct 13 (by norm_num)
    have h3 := up (mulLePow_30 hDerivationIdentity_3 hW) 13 (by norm_num)
    have h4 := up (mulLePow_30 (mulLePow_30 hDistStrictBound hDerivationIdentity_3) hW) 13 (by norm_num)
    exact xLePow_28 hy 13 (by omega) (by rw [hA]; linarith)
  have hV : 4 * W₀ * d + 1 ≤ (z + 2) ^ 10 := by
    have h1 := up (mulLePow_30 (mulLePow_30 hPowBound_124 hW) hDistStrictBound) 7 (by norm_num)
    have h2 := up hSubDistinct 7 (by norm_num)
    exact xLePow_28 hy 7 (by omega) (by linarith)
  have hPowEqBy_181 : S₀ ≤ (z + 2) ^ (18 + 10 * a) := by
    rw [hCardIdentity_4]
    exact up (mulLePow_30 (mulLePow_30 (mulLePow_30 hPowBound_124 hDistStrictBound) hIntegrableGtMul_2) (powBoundInProof_154 hV a))
      _ (by omega)
  have hPowEqBy_296 : S₀ + d + 2 ≤ (z + 2) ^ (21 + 10 * a) := by
    have h2 := up hDistStrictBound (18 + 10 * a) (by omega)
    have h3 := up hMulMemLattice_2 (18 + 10 * a) (by omega)
    exact xLePow_28 hy (18 + 10 * a) (by omega) (by linarith)
  have hPowEqBy_303 : k + 2 + T ≤ (z + 2) ^ 15 := by
    have h1 := up hLogLeZ_2 12 (by norm_num)
    have h2 := up hMulMemLattice_2 12 (by norm_num)
    exact xLePow_28 hy 12 (by omega) (by linarith)
  have hPowEqBy_249 : k + d * (2 * PullBindCondition + W₀ + m * W₀ + 1) + m * m ≤ (z + 2) ^ 16 := by
    have hinImpl : 2 * PullBindCondition + W₀ + m * W₀ + 1 ≤ (z + 2) ^ 9 := by
      have h1 := up (mulLePow_30 hMulMemLattice_2 hP) 6 (by norm_num)
      have h2 := up hW 6 (by norm_num)
      have h3 := up (mulLePow_30 mulRightInProof hW) 6 (by norm_num)
      have h4 := up hSubDistinct 6 (by norm_num)
      exact xLePow_28 hy 6 (by omega) (by linarith)
    have h1 := up (mulLePow_30 hDistStrictBound hinImpl) 13 (by norm_num)
    have h2 := up hLogLeZ_2 13 (by norm_num)
    have h3 := up (mulLePow_30 mulRightInProof mulRightInProof) 13 (by norm_num)
    exact xLePow_28 hy 13 (by omega) (by linarith)
  have cardInProof_128 : M ≤ (z + 2) ^ (25 + 10 * a) := by
    have h1 := up (mulLePow_30 hPowEqBy_296 hAevalIdentityIdentity_14) (22 + 10 * a) (by omega)
    have h2 := up hPowEqBy_303 (22 + 10 * a) (by omega)
    have h3 := up hPowEqBy_296 (22 + 10 * a) (by omega)
    have h4 := up reflInProof_9 (22 + 10 * a) (by omega)
    have h5 := up hPowEqBy_249 (22 + 10 * a) (by omega)
    exact xLePow_28 hy (22 + 10 * a) (by omega) (by rw [hM]; linarith)
  have hM3 : M + 3 ≤ (z + 2) ^ (28 + 10 * a) := by
    have h1 := up (aevalIdentity_50 3 (by omega)) (25 + 10 * a) (by omega)
    exact xLePow_28 hy (25 + 10 * a) (by omega) (by linarith)
  have h1 := up (mulLePow_30 hM3 hAevalIdentityIdentity_10) (29 + 10 * a) (by omega)
  have h2 := up hPowBound_124 (29 + 10 * a) (by omega)
  have h3 := up hSubDistinct (29 + 10 * a) (by omega)
  have h4 := up (aevalIdentity_50 (addSubgroupLam + 1) (by omega)) (29 + 10 * a) (by omega)
  have h5 := up (mulLePow_30 (mulLePow_30 hAevalIdentityIdentity_11 hEqInProof_43) (powBoundInProof_154 hDistStrictBound 2))
    (29 + 10 * a) (by omega)
  have h6Impl := up (aevalIdentity_50 (N₂ + 1) (by omega)) (29 + 10 * a) (by omega)
  have h7 := up (aevalIdentity_50 3 (by omega)) (29 + 10 * a) (by omega)
  exact xLePow_28 hy (29 + 10 * a) (by omega) (by linarith)

set_option maxHeartbeats 1000000 in
theorem hstepWide : ExplicitInequalitiesEffectiveForm_3 := by
  intro a G G' hstepImpl hValueNonneg_35 wide algebra short bound γ α β σ _ _ _ _ den num e u n k d b a' κ E g Q
    r₁ hSqrtIdentity hn hsize hden hnum hr₁
  classical
  have hF : MonotoneCondition a G := hstepImpl.1
  have hlt : ∀ x, x < G x := nLeAdd hF
  have hmono : Monotone G := hF.1
  have hg1 : 1 ≤ g := by omega
  set r : ℝ := min r₁ 1 with aevalCoeff_6
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hr : 1 ≤ ((Q + 1 : ℕ) : ℝ) * r := by
    push_cast
    rcases min_cases r₁ 1 with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [aevalCoeff_6, h] <;> linarith
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr0 : 0 < r := lt_of_not_ge fun h => by
    have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (Q + 1) : (0 : ℝ) ≤ ((Q + 1 : ℕ) : ℝ))
    linarith
  let _ : Fintype (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) :=
    @Fintype.ofFinite _ (Finsupp.finite_of_degree_eq κ).to_subtype
  set m : ℕ := Fintype.card (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) with hm
  have hmle : m ≤ (κ + 1) ^ Fintype.card σ := EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.cardBound_64 σ κ
  set c₀ := (algebra d g n k b a' κ E hn).choose with hc₀
  have hMinLeRightIdentity_2 : c₀ ≤ G (d + g + n + k + b + a' + κ + E) :=
    (algebra d g n k b a' κ E hn).choose_spec.1
  set addSubgroupLam : ℕ := G (d + m) with shortInProof_3
  have hCLeSetoidSmul : (short d (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)).choose ≤ addSubgroupLam :=
    (short d (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)).choose_spec.1
  set N₂ : ℕ := G (g + 1) with hN₂
  set W₀ : ℕ := κ * k + addSubgroupLam + 2 with monicInProof_36
  set PullBindCondition : ℕ := G g * (k + 1) + 2 * d with hSumMemRange
  set T : ℕ := k + b * k + (d + 1 + E) * PullBindCondition + 2 * W₀ with hT
  set A : ℕ := c₀ * T + 1 + a' * W₀ + d * a' * W₀ with hA
  set Γ : ℕ → ℕ := fun j => 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j with hΓ
  have hPullEqSubmoduleSystem : ∀ j, (A : ℝ) + W₀ * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j :=
    EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.rangeLeMul_2 A W₀ d (Q + 1) hr
  set rangeInProof_120 : ℕ := ∑ j ∈ Finset.range d, Γ j with hRangeEqBy_7
  set K₁ : ℕ := k + d * (2 * PullBindCondition + W₀ + m * W₀ + m.factorial) with hK₁
  set k₀ : ℕ := G (d + g + n + k + b + a' + κ + E + rangeInProof_120) with hk₀
  set k' : ℕ := k₀ + k + 2 + T + rangeInProof_120 + N₂ + K₁ with hk'
  have hValuePos_46 : 0 < k' := by omega
  set ρ' := (wide d (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ))
    (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
        (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose with hLamBound_4
  have hWideIdentity := (wide d (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ
      κ))
    (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
        (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) n (d + 1) k' hn hValuePos_46).choose_spec.1
  set X : ℕ := d + Fintype.card (AbcToolkit.AlgOfSizeQuotOfSizeCondition.ExplicitBoundsCarrier_6 α β
      (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) +
    Fintype.card (β ⊕ Bool ⊕ (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ) ×
        (EffectiveFormSteps.RelationsTotalDegreeMonomialTheory.DegreeCarrier_2 σ κ)) + n +
    (d + 1) with hX
  set R : ℕ := 4 * (Q + 1) * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1) * (k' + 2) ^ G X with hR
  have isOfFinAddOrderInProof_5 : R ≤ (Q + 2) ^ G' g := by
    have hsq : 20 * a + 100 ≤ (a + 10) ^ 2 := by nlinarith only [Nat.zero_le (a * a)]
    have hSqrtEqBy_2 : ∀ c, c ≤ 20 * a + 100 → c ≤ (a + 10) ^ 2 := fun c hc => hc.trans hsq
    have hda : d ≤ a := by omega
    have hAdjoinRootIdentity : Fintype.card σ ≤ a := by omega
    have h01Impl : g ≤ G g := (hlt g).le
    have h12 : G g ≤ G (G g) := (hlt _).le
    have h23 : G (G g) ≤ G (G (G g)) := (hlt _).le
    have hmgImpl : m ≤ (g + 2) ^ a := hmle.trans ((Nat.pow_le_pow_left (by omega) _).trans
      (Nat.pow_le_pow_right (by omega) hAdjoinRootIdentity))
    have hm1 : m ≤ G g := powBoundInProof_50 hF hmgImpl (hSqrtEqBy_2 _ (by omega))
    have hdm : d + m ≤ G g :=
      powBoundInProof_50 hF (addLeMax_18 (by omega) (hda.trans (addLePow_48 (by omega) a)) hmgImpl)
        (hSqrtEqBy_2 _ (by omega))
    have hy0 : d + g + n + k + b + a' + κ + E ≤ G g :=
      powBoundInProof_50 hF (c := 2) (by nlinarith only [hsize, Nat.zero_le (g * g)]) (hSqrtEqBy_2 _ (by omega))
    have hHmonoIdentity_8 : addSubgroupLam ≤ G (G g) := hmono hdm
    have hHmonoIdentity_5 : c₀ ≤ G (G g) := hMinLeRightIdentity_2.trans (hmono hy0)
    have polynomialEval_19 : G (d + g + n + k + b + a' + κ + E) ≤ G (G g) := hmono hy0
    have hWide_2 : N₂ ≤ G (G g) :=
      hmono (powBoundInProof_50 hF (c := 1) (by rw [pow_one]; omega) (hSqrtEqBy_2 _ (by omega)))
    have hX2 : X ≤ G (G g) := by
      refine powBoundInProof_50 hF (Z := G g) (c := 3) ?_ (hSqrtEqBy_2 _ (by omega))
      rw [hX]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, ← hm]
      have hmm := Nat.mul_le_mul hm1 hm1
      have hca : Fintype.card α ≤ G g := by omega
      have hcb : Fintype.card β ≤ G g := by omega
      have torsionPoints : d ≤ G g := by omega
      have hng : n ≤ G g := by omega
      nlinarith only [hmm, hm1, hca, hcb, torsionPoints, hng]
    have hGX : G X ≤ G (G (G g)) := hmono hX2
    set z := G (G (G g)) with hz
    have hPowBoundIdentity_2 : 100 ≤ z := powBoundInProof_50 hF (Z := G (G g)) (c := 7)
      (le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 2 ≤ G (G g) + 2) 7))
      (hSqrtEqBy_2 _ (by omega))
    obtain ⟨S₀, hCardIdentity_4⟩ : ∃ S, S = 4 * d * A * (4 * W₀ * d + 1) ^ a := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M, M = (S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E) + (k + 2 + T) +
        (S₀ + d + 2) + N₂ + (k + d * (2 * PullBindCondition + W₀ + m * W₀ + 1) + m * m) := ⟨_, rfl⟩
    obtain ⟨e₃, hOneBound_34⟩ : ∃ e, e = 4 + 1 + (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) + (N₂ + 1 + (M + 3) * G X) :=
      ⟨_, rfl⟩
    have hPowEqBy_207 : e₃ + 3 ≤ (z + 2) ^ (32 + 10 * a) := by
      rw [hOneBound_34]
      exact logBound_6 hPowBoundIdentity_2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGX monicInProof_36 hSumMemRange hT hA hCardIdentity_4 hM
    have hitImpl : G z ≤ G' g :=
      (Function.monotone_iterate_of_id_le (fun x => (hlt x).le) (by norm_num : 4 ≤ 9) g).trans
        (hstepImpl.2 g)
    have hfin : e₃ + 3 ≤ G' g := (powBoundInProof_50 hF hPowEqBy_207 (hSqrtEqBy_2 _ (by omega))).trans hitImpl
    have hB : 2 ≤ Q + 2 := by omega
    have hB1 : 1 ≤ Q + 2 := by omega
    have hQLeB : Q + 1 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
    have hRangeEqBy_7 : rangeInProof_120 ≤ S₀ * (Q + 1) ^ (d + 1) := by
      have hPowEqBy_211 : ∀ j < d, Γ j ≤ 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by
        intro j hj
        have hx : 4 * W₀ * d * (Q + 1) + 1 ≤ (4 * W₀ * d + 1) * (Q + 1) := by
          rw [add_mul, one_mul]
          exact Nat.add_le_add_left (by omega) _
        have h1 : (4 * W₀ * d * (Q + 1) + 1) ^ j ≤ ((4 * W₀ * d + 1) * (Q + 1)) ^ d :=
          (Nat.pow_le_pow_left hx j).trans (Nat.pow_le_pow_right (by positivity) hj.le)
        have h2 : ((4 * W₀ * d + 1) * (Q + 1)) ^ d ≤ (4 * W₀ * d + 1) ^ a * (Q + 1) ^ d := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hda)
        calc Γ j = 4 * A * (Q + 1) * (4 * W₀ * d * (Q + 1) + 1) ^ j := rfl
          _ ≤ 4 * A * (Q + 1) * ((4 * W₀ * d + 1) ^ a * (Q + 1) ^ d) :=
            Nat.mul_le_mul_left _ (h1.trans h2)
          _ = 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) := by ring
      calc rangeInProof_120 ≤ ∑ j ∈ Finset.range d, 4 * A * (4 * W₀ * d + 1) ^ a * (Q + 1) ^ (d + 1) :=
            Finset.sum_le_sum fun j hj => hPowEqBy_211 j (Finset.mem_range.mp hj)
        _ = S₀ * (Q + 1) ^ (d + 1) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hCardIdentity_4]
            ring
    have he₁ : rangeInProof_120 + 2 ≤ (Q + 2) ^ (S₀ + d + 2) := by
      have h1 := hRangeEqBy_7.trans (mulLePow_30 (addLePow_48 hB S₀) (powBoundInProof_154 hQLeB (d + 1)))
      have h2 : 2 ≤ (Q + 2) ^ 1 := by rw [pow_one]; omega
      exact xLePow_15 hB1 (addLeMax_18 hB h1 h2) (by omega)
    have hk₀ : k₀ ≤ (Q + 2) ^ ((S₀ + d + 2) * G (d + g + n + k + b + a' + κ + E)) := by
      rw [pow_mul]
      exact (hValueNonneg_35 (d + g + n + k + b + a' + κ + E) rangeInProof_120).trans (Nat.pow_le_pow_left he₁ _)
    have hK : K₁ ≤ (Q + 2) ^ (k + d * (2 * PullBindCondition + W₀ + m * W₀ + 1) + m * m) := by
      have hf : 1 ≤ m.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero m)
      have h1 : K₁ ≤ (k + d * (2 * PullBindCondition + W₀ + m * W₀ + 1)) * m.factorial := by
        have h2 := Nat.mul_le_mul_left k hf
        have h3 := Nat.mul_le_mul_left (d * (2 * PullBindCondition + W₀ + m * W₀)) hf
        rw [hK₁]
        nlinarith only [h2, h3]
      exact h1.trans (mulLePow_30 (addLePow_48 hB _) (factorialLePow_18 hB m))
    have hPowEqBy_204 : k' + 2 ≤ (Q + 2) ^ (M + 3) := by
      have hM2 : S₀ + d + 2 ≤ M := by rw [hM]; omega
      have h1 := xLePow_15 (j := M) hB1 hk₀ (by rw [hM]; omega)
      have h2 := xLePow_15 (j := M) hB1 (addLePow_48 hB (k + 2 + T)) (by rw [hM]; omega)
      have h3 := xLePow_15 hB1 he₁ hM2
      have h4 := xLePow_15 (j := M) hB1 (addLePow_48 hB N₂) (by rw [hM]; omega)
      have h5 := xLePow_15 (j := M) hB1 hK (by rw [hM]; omega)
      have h6Impl := xLePow_15 (j := M) hB1 (show 2 ≤ (Q + 2) ^ 1 by rw [pow_one]; omega) (by omega)
      exact xLePow_28 hB M le_rfl (by rw [hk']; linarith only [h1, h2, h3, h4, h5, h6Impl])
    have hAlgebraMapMemO : R ≤ (Q + 2) ^ (e₃ + 3) := by
      have h1 := xLePow_15 (j := e₃) hB1 (mulLePow_30 (mulLePow_30 (addLePow_48 hB 4) hQLeB)
        (addLePow_48 hB (addSubgroupLam + 1))) (by rw [hOneBound_34]; omega)
      have h2 := xLePow_15 (j := e₃) hB1 (addLePow_48 hB (8 * E * d ^ 2 + 1))
        (by rw [hOneBound_34]; omega)
      have h3 := xLePow_15 (j := e₃) hB1 (mulLePow_30 (addLePow_48 hB (N₂ + 1))
        (powBoundInProof_154 hPowEqBy_204 (G X))) (by rw [hOneBound_34]; omega)
      exact xLePow_28 hB e₃ le_rfl ((Nat.add_le_add (Nat.add_le_add h1 h2) h3).trans
        (by linarith only [Nat.zero_le ((Q + 2) ^ e₃)]))
    exact hAlgebraMapMemO.trans (Nat.pow_le_pow_right hB1 hfin)
  have hWide : 0 < R := by rw [hR]; positivity
  have hIdealEqPosOfNeZero : (0 : ℝ) < R := Nat.cast_pos.mpr hWide
  have hCardLeR : (R : ℝ) = 4 * (Q + 1) * (addSubgroupLam + 1) + (8 * E * d ^ 2 + 1) +
      (N₂ + 1) * ((k' : ℝ) + 2) ^ G X := by
    rw [hR]
    push_cast
    ring
  have hPowBound_99 : (0 : ℝ) ≤ (k' : ℝ) + 2 := by have := Nat.cast_nonneg (α := ℝ) k'; linarith
  have hValuePos_38 : 0 < ρ' := pos_of_mul_pos_right (one_pos.trans_le hWideIdentity) (pow_nonneg hPowBound_99 _)
  set ρ : ℝ := 1 / R with hρ
  have kInProof : 0 < ρ := by rw [hρ]; exact one_div_pos.mpr hIdealEqPosOfNeZero
  have hR₁ : (0 : ℝ) ≤ 4 * (Q + 1) * (addSubgroupLam + 1) := by positivity
  have hR₂ : (0 : ℝ) ≤ 8 * E * d ^ 2 := by positivity
  have hMonoIdentity_6 : (0 : ℝ) ≤ (N₂ + 1) * ((k' : ℝ) + 2) ^ G X :=
    mul_nonneg (by have := Nat.cast_nonneg (α := ℝ) N₂; linarith) (pow_nonneg hPowBound_99 _)
  have algebraMapInProof_148 : ρ ≤ 1 := by
    rw [hρ, div_le_one hIdealEqPosOfNeZero, hCardLeR]
    linarith
  have algebraMapInProof_170 : ρ ≤ r / (4 * (addSubgroupLam + 1)) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have matroidInProof_2 : (4 * (Q + 1) * (addSubgroupLam + 1) : ℝ) ≤ R := by rw [hCardLeR]; linarith
    have h1 : r * (4 * (Q + 1) * (addSubgroupLam + 1)) ≤ r * R := mul_le_mul_of_nonneg_left matroidInProof_2 hr0.le
    have h2 : (1 : ℝ) ≤ (Q + 1) * r := by exact_mod_cast hr
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (addSubgroupLam + 1))
    linarith
  have hEqInProof_46 : ρ ≤ 1 / (8 * E * d ^ 2 + 1) := by
    rw [hρ]
    refine one_div_le_one_div_of_le (by positivity) ?_
    rw [hCardLeR]
    linarith
  have hWideBound : ρ ≤ ρ' / (N₂ + 1) := by
    rw [hρ, div_le_div_iff₀ hIdealEqPosOfNeZero (by positivity), one_mul]
    have h1 : ((N₂ + 1) * ((k' : ℝ) + 2) ^ G X : ℝ) ≤ R := by rw [hCardLeR]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hValuePos_38.le
    have h3 := mul_le_mul_of_nonneg_left hWideIdentity (by positivity : (0 : ℝ) ≤ N₂ + 1)
    linarith
  refine ⟨ρ, ?_, wittVectorDivisibility AbcToolkit.AlgOfSizeQuotOfSizeCondition.finrankOneLeCast hlt wide algebra
    short bound den num e u hn hg1 (by omega) (by omega) hden hnum hr0 hr1 (min_le_left _ _) hCLeSetoidSmul
    monicInProof_36 hSumMemRange hT hA hPullEqSubmoduleSystem hK₁ le_rfl hValuePos_46 kInProof algebraMapInProof_148 algebraMapInProof_170 hEqInProof_46 hWideBound⟩
  rw [hρ, mul_one_div, le_div_iff₀ hIdealEqPosOfNeZero, one_mul]
  exact_mod_cast isOfFinAddOrderInProof_5

end ExplicitBounds.NumberFieldAbc.GrowthSteps
