import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace submoduleInProof_378

theorem xEqHahnSeries {γ : Γ} (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, -primrecSucc γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [logLeNatAbs, primrecSucc]

theorem finitePlaceMaximalIdealInjEq {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') (ho : primrecSucc γ = primrecSucc γ') :
    γ = γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', hl, ho]

theorem valuationIffComap {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    γ ≤ γ' ↔ primrecSucc γ' ≤ primrecSucc γ := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨-, h2⟩)
    · exact absurd hl (ne_of_lt h1)
    · omega
  · intro h2
    exact Or.inr ⟨hl, by omega⟩

theorem primrecSuccEqZero_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) (h : ∀ d, 0 ≤ primrecSucc (S.w d g)) (d : S.Dir) :
    primrecSucc (S.w d g) = 0 := by
  by_contra hNeInProof
  have hp := finsum_pos h ⟨d, lt_of_le_of_ne (h d) (Ne.symm hNeInProof)⟩ (S.fin g)
  rw [S.sum g] at hp
  exact lt_irrefl _ hp

theorem algebraMapIdentity_27 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (d : S.Dir) (c : K) :
    S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have h0 : algebraMap K F c ≠ 0 := (map_ne_zero _).mpr hc
  exact finitePlaceMaximalIdealInjEq (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d c, S.hPrimrecSuccEqZero])

theorem oneStrictBound_51 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 < 1 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, algebraMapIdentity_27 S d, ← e]
  exact_mod_cast S.small

theorem maxNonnegative_6 (pderivInProof_11 : Choice) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (ζ : F)
    (hz : ζ ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (d : S.Dir) (q : Fin 3 × Bool) :
    SubMatrixRelEqCases D (subMemSubmodule a ζ q) ∧ (ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q) →
      xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ q) ∧
      padicIntIffValuation D (S.w d) (S.δ d) a ζ = maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a ζ q) ∧
      ∀ q', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ q') → q'.1 = q.1) :=
  pderivInProof_11 K F D (S.w d) (S.δ d) a ζ (oneStrictBound_51 S d) (S.ap d) hz hs q

theorem powDistinct_36 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ} (hZImpl : MaxNonnegativeFullCondition D w δ b X)
    (hF : ¬ FullImpl D w δ b X) : eighthPowerGapRatio w b ≠ smallerPairValuationRatio w b ^ 8 ∧ w (equivPermLam_2 D δ b) ≠ X :=
  ⟨fun h => hF ⟨hZImpl, Or.inl h⟩, fun h => hF ⟨hZImpl, Or.inr h⟩⟩

def lamInProof_63 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (coordinateWronskian D c 1 0 / (c 0 * c 1)) * (c 0 / c 1) ^ 8 * (c 1 / c 3) ^ 4

def lamInProof_67 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (c : Fin 4 → F) : F :=
  lam D c * (coordinateWronskian D c 3 2 / (c 2 * c 3)) * (c 2 / c 3) ^ 8 / (c 1 / c 3) ^ 4

theorem powIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (h2 : maxNonnegative_3 D w δ c = X ^ 2)
    (hA : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2) (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8)
    (hE : w (equivPermLam_2 D δ c) ^ 2 < X ^ 2) : weightedWronskianRatio D w c = X ^ 2 := by
  unfold maxNonnegative_3 at h2
  rw [ite_cond_eq_true _ _ (eq_true hnb)] at h2
  have hle : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← h2]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  rcases lt_or_ge (weightedWronskianRatio D w c) (X ^ 2) with hlt | hgeImpl
  · have h := max_lt (max_lt hA hlt) hE
    rw [h2] at h
    exact absurd h (lt_irrefl _)
  · exact le_antisymm hle hgeImpl

theorem powStrictBound_125 {t t2 X : Γ} (h2 : t2 < 1) (hX : X ≠ 0) (ht : t ≤ t2 * X) :
    t ^ 2 < X ^ 2 := by
  have h1 : t2 * X < X := by
    have := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
    simpa using this
  exact pow_lt_pow_left₀ (lt_of_le_of_lt ht h1) zero_le two_ne_zero

theorem nonnegativeIdentity_13 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (hd : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    maxNonnegativeNonnegative D w δ c = pairedWronskianRatio D w c * maxWronskianRatio D w c := by
  simp only [maxNonnegativeNonnegative, hd, ↓reduceIte]

namespace nonnegativeLtPow_3

theorem subLtOne_20 {F : Type} [Field F] (w : Valuation F Γ) (B : F)
    (h2 : w 2 < 1) (hw : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 := by
  have hB : w B ≤ 1 := by
    by_contra h
    push_neg at h
    have h8Impl : w 1 < w (B ^ 8) := by
      rw [Valuation.map_one, Valuation.map_pow]; exact one_lt_pow₀ h (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, Valuation.map_pow] at hw
    exact absurd hw (not_lt.mpr (one_lt_pow₀ h (by norm_num)).le)
  have hBi : B ∈ w.integer := (Valuation.mem_integer_iff w B).mpr hB
  have t : ∀ (n : ℤ) (k : ℕ), (n : F) * B ^ k ∈ w.integer := fun n k =>
    mul_mem (intCast_mem _ n) (pow_mem hBi k)
  have hP : ((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 + ((14 : ℤ) : F) * B ^ 2 +
      ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 + ((-28 : ℤ) : F) * B ^ 5 +
      ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7 ∈ w.integer :=
    add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (t _ _) (t _ _)) (t _ _))
      (t _ _)) (t _ _)) (t _ _)) (t _ _)) (t _ _)
  rw [Valuation.mem_integer_iff] at hP
  have key : (B - 1) ^ 8 = (B ^ 8 - 1) + 2 * (((1 : ℤ) : F) * B ^ 0 + ((-4 : ℤ) : F) * B ^ 1 +
      ((14 : ℤ) : F) * B ^ 2 + ((-28 : ℤ) : F) * B ^ 3 + ((35 : ℤ) : F) * B ^ 4 +
      ((-28 : ℤ) : F) * B ^ 5 + ((14 : ℤ) : F) * B ^ 6 + ((-4 : ℤ) : F) * B ^ 7) := by
    push_cast; ring
  have h8Impl : w ((B - 1) ^ 8) < 1 := by
    rw [key]
    refine Valuation.map_add_lt w hw ?_
    rw [Valuation.map_mul]
    calc w 2 * _ ≤ w 2 * 1 := mul_le_mul_right hP _
      _ < 1 := by rw [mul_one]; exact h2
  rw [Valuation.map_pow] at h8Impl
  exact (pow_lt_one_iff_of_nonneg zero_le (by norm_num)).mp h8Impl

theorem symbolEqPow_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1) :
    (B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b) =
      (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) * (D b / b) := by
  have hβ : B ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
    rw [e]; exact (map_ne_zero _).mpr two_ne_zero
  have hD : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
      smul_eq_mul]
    push_cast; ring
  unfold symbol
  rw [hD]
  field_simp
  ring

theorem symbolLeMax_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (B b : F) (hB : B ≠ 0) (hb : b ≠ 0) (h1 : B ^ 8 ≠ 1)
    (hw : w (B ^ 8 - 1) < 1) :
    w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
      (B ^ 4 - 1) * (D b / b)) ≤
      w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))) := by
  rw [symbolEqPow_3 D δ B b hB hb h1, Valuation.map_mul]
  exact (mul_comm _ _).trans_le (mul_le_mul_right
    ((arithmeticAllDegreesForm K F w δ h2 hap).2 B (subLtOne_20 w B h2 hw)) _)

theorem subIdentity_208 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem subBound_65 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ x / x - δ y / y - δ (x / y) / (x / y)) ≤ w 2 := by
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy, ← map_mul, div_mul_cancel₀ x hy] at h
  have e : δ x / x - δ y / y - δ (x / y) / (x / y) =
      (δ x - x / y * δ y - y * δ (x / y)) / x := by
    field_simp
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr hwx)]
  simpa using h

theorem addLeMax_28 {F : Type} [Field F] (w : Valuation F Γ) (s x y e f : F)
    (he : w e ≤ w 2) (hf : w f ≤ w 2) :
    w (4 * s + 4 * (x * e - f * y)) ≤ max (w (4 * s)) (w 8 * max (w x) (w y)) := by
  refine le_trans (Valuation.map_add w _ _) (max_le_max le_rfl ?_)
  have h8Impl : (8 : F) = 4 * 2 := by norm_num
  rw [map_mul, h8Impl, map_mul, mul_assoc]
  refine mul_le_mul_right ?_ _
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · rw [map_mul, mul_comm]
    exact le_trans (mul_le_mul_left he _) (mul_le_mul_right (le_max_left _ _) _)
  · rw [map_mul]
    exact le_trans (mul_le_mul_left hf _) (mul_le_mul_right (le_max_right _ _) _)

theorem maxBound_175 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    w (scaledDifferentialMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDifferentialMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
  have h0 := hc 0
  have h1 := hc 1
  have h2 := hc 2
  have h3 := hc 3
  have dBImpl := subIdentity_208 D (c 2) (c 3) h2 h3
  have dbImpl := subIdentity_208 D (c 1) (c 3) h1 h3
  have dA := subIdentity_208 D (c 0) (c 1) h0 h1
  have eB := subBound_65 w δ hap (c 2) (c 3) h2 h3
  have evalIdentity := subBound_65 w δ hap (c 1) (c 3) h1 h3
  have eA := subBound_65 w δ hap (c 0) (c 1) h0 h1
  have hB : c 2 / c 3 ≠ 0 := div_ne_zero h2 h3
  have hb : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero h0 h1
  have basisDerivation_2 : D (c 2 / c 3) = c 2 / c 3 * (D (c 2) / c 2 - D (c 3) / c 3) := by
    rw [← dBImpl]; field_simp
  have IsIntegralIsIntegralAlgebraMap : D (c 1 / c 3) = c 1 / c 3 * (D (c 1) / c 1 - D (c 3) / c 3) := by
    rw [← dbImpl]; field_simp
  have DA : D (c 0 / c 1) = c 0 / c 1 * (D (c 0) / c 0 - D (c 1) / c 1) := by
    rw [← dA]; field_simp
  constructor
  · have e : scaledDifferentialMinor D δ c 0 = c 1 * c 2 * c 3 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 2) / c 2 - δ (c 3) / c 3 -
          δ (c 2 / c 3) / (c 2 / c 3)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 2 / c 3) / (c 2 / c 3)))) := by
      unfold scaledDifferentialMinor deletedCoordinateMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [basisDerivation_2, IsIntegralIsIntegralAlgebraMap]
      generalize δ (c 2 / c 3) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, map_mul]
    exact mul_le_mul_right (addLeMax_28 w _ _ _ _ _ eB evalIdentity) _
  · have e : scaledDifferentialMinor D δ c 2 = -(c 0 * c 1 * c 3 * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3) +
        4 * (D (c 1 / c 3) / (c 1 / c 3) * (δ (c 0) / c 0 - δ (c 1) / c 1 -
          δ (c 0 / c 1) / (c 0 / c 1)) - (δ (c 1) / c 1 - δ (c 3) / c 3 -
          δ (c 1 / c 3) / (c 1 / c 3)) * (D (c 0 / c 1) / (c 0 / c 1))))) := by
      unfold scaledDifferentialMinor deletedCoordinateMinor symbol
      simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.succAbove, Function.comp]
      simp
      rw [DA, IsIntegralIsIntegralAlgebraMap]
      generalize δ (c 0 / c 1) = β
      generalize δ (c 1 / c 3) = γ
      field_simp
      ring
    rw [e, Valuation.map_neg, map_mul]
    exact mul_le_mul_right (addLeMax_28 w _ _ _ _ _ eA evalIdentity) _

theorem powLeR_7 {E x a b c d R : Γ} (h : x ≤ max a (max b (max c d)))
    (ha : (E * a) ^ 2 ≤ R) (hb : (E * b) ^ 2 ≤ R) (hc : (E * c) ^ 2 ≤ R)
    (hd : (E * d) ^ 2 ≤ R) : (E * x) ^ 2 ≤ R := by
  have key : ∀ t, x ≤ t → (E * t) ^ 2 ≤ R → (E * x) ^ 2 ≤ R := fun t hx ht =>
    le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left hx zero_le) 2) ht
  rcases le_max_iff.mp h with h' | h'
  · exact key _ h' ha
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hb
  rcases le_max_iff.mp h' with h' | h'
  · exact key _ h' hc
  · exact key _ h' hd

theorem mulIdentity_1346 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ k, c k ≠ 0) (i j : Fin 4) :
    D (c i / c j) / (c i / c j) = coordinateWronskian D c j i / (c i * c j) := by
  rw [Derivation.leibniz_div, coordinateWronskian]
  simp only [smul_eq_mul]
  field_simp [hNeInProof i, hNeInProof j]

theorem powLeMax_69 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hminImpl : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaledDifferentialMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDifferentialMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc : ∀ k, w (c k) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1)
    (hla : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :
    (maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 0) ^ 2 ≤
      max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) := by
  have hNeInProof := hs.ne
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hNLeP : ∀ n : ℕ, 0 < maxCoordinateValuation w c ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero n inlInr)
  have hem : firstPairValuationRatio w c = 1 := by rw [firstPairValuationRatio, hc 0, hc 1, max_self, div_self inlInr]
  have hsup : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    rw [maxWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hPowIdentity_899 : ∀ i j, w (D (c i / c j) / (c i / c j)) = w (coordinateWronskian D c j i) / maxCoordinateValuation w c ^ 2 := by
    intro i j
    rw [mulIdentity_1346 D c hNeInProof, map_div₀, map_mul, hc i, hc j, ← sq]
  have h31 : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by simp only [coordinateWronskian]; ring
  have hdb : w (D (c 1 / c 3) / (c 1 / c 3)) = maxWronskianRatio D w c := by
    rw [hPowIdentity_899, h31, Valuation.map_neg, hla, mul_div_cancel_right₀ _ (pow_ne_zero 2 inlInr)]
  have hdB : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ maxWronskianRatio D w c := by
    rw [hPowIdentity_899, div_le_iff₀ (hNLeP 2)]; exact hsup 3 2
  have hB1 : w (c 2 / c 3) = 1 := by rw [map_div₀, hc 2, hc 3, div_self inlInr]
  have hb1 : w (c 1 / c 3) = 1 := by rw [map_div₀, hc 1, hc 3, div_self inlInr]
  have hB0 : c 2 / c 3 ≠ 0 := div_ne_zero (hNeInProof 2) (hNeInProof 3)
  have hb0Impl : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hDerivativeIdentity_6 : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
    have e := hs.eq
    rw [div_pow, div_sub_one (pow_ne_zero 8 (hNeInProof 3))]
    unfold eighthPowerDifference
    congr 1
    linear_combination e
  have hAddLeArithmetic : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hEquivPermIdentity_2 : w ((c 2 / c 3) ^ 8 - 1) = eighthPowerGapRatio w c := by
    rw [← hDerivativeIdentity_6, map_div₀, map_pow, hc 3]; rfl
  have hAddBound_15 : (c 2 / c 3) ^ 8 ≠ 1 := by
    intro h
    apply hAddLeArithmetic
    have h0 : eighthPowerDifference c / c 3 ^ 8 = 0 := by rw [hDerivativeIdentity_6, h, sub_self]
    exact (div_eq_zero_iff.mp h0).resolve_right (pow_ne_zero 8 (hNeInProof 3))
  have hy := hsym _ _ hB0 hb0Impl hAddBound_15 (hEquivPermIdentity_2 ▸ hnb)
  rw [hdb, hEquivPermIdentity_2] at hy
  obtain ⟨x, hx⟩ : ∃ x, x = ((c 2 / c 3) ^ 8 - 1) / 2 *
      symbol D δ ((c 2 / c 3) ^ 8 - 1) (c 1 / c 3) := ⟨_, rfl⟩
  obtain ⟨y, hy'⟩ : ∃ y, y = 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (c 2 / c 3) ^ 4 - 1 := ⟨_, rfl⟩
  rw [← hx, ← hy', ← hq] at hy
  have hwy : w y = w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) := by
    rw [hy', show 4 * (c 2 / c 3) ^ 8 * symbol D δ (c 2 / c 3) (c 1 / c 3) =
      (c 2 / c 3) ^ 8 * (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) by ring, map_mul, map_pow, hB1,
      one_pow, one_mul]
  have hwz : w (q * (D (c 1 / c 3) / (c 1 / c 3))) = w q * maxWronskianRatio D w c := by rw [map_mul, hdb]
  have hMaxBound_3 : w y ≤ max (w x) (max (w (q * (D (c 1 / c 3) / (c 1 / c 3))))
      (w (x - y - q * (D (c 1 / c 3) / (c 1 / c 3))))) := by
    set z := q * (D (c 1 / c 3) / (c 1 / c 3))
    have e : y = x - (x - y - z) - z := by ring
    have h1 := w.map_sub (x - (x - y - z)) z
    have h2 := w.map_sub x (x - y - z)
    rw [← e] at h1
    exact le_trans h1 (max_le (le_trans h2 (max_le (le_max_left _ _)
      (le_max_of_le_right (le_max_right _ _)))) (le_max_of_le_right (le_max_left _ _)))
  have symbolInProof_6 : w (equivPermLam_2 D δ c) = maxWronskianRatio D w c * w x := by
    have e : equivPermLam_2 D δ c = lam D c * x * (c 3 ^ 4 / c 1 ^ 4) := by
      rw [equivPermLam_2, hDerivativeIdentity_6, hx, ← hDerivativeIdentity_6]
      by_cases memComplSingletonIff : (2 : F) = 0
      · simp [memComplSingletonIff]
      · field_simp [hNeInProof 1, hNeInProof 3]
    have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
      rw [lam, mulIdentity_1346 D c hNeInProof]
    rw [e, map_mul, map_mul, hl, hdb, map_div₀, map_pow, map_pow, hc 1, hc 3,
      div_self (pow_ne_zero 4 inlInr), mul_one]
  have hOneBound_37 : w 4 = w 2 ^ 2 := by
    rw [sq, ← map_mul]; norm_num
  have hByIdentity_520 : w 4 ≤ w 2 := by
    rw [hOneBound_37, sq]; exact (mul_le_mul_of_nonneg_left h2.le zero_le).trans (mul_one _).le
  have hSymbol_28 : w 4 ≤ 1 := hByIdentity_520.trans h2.le
  have hPowEqU : w 8 ≤ w 2 := by
    have e : w 8 = w 2 * w 4 := by rw [← map_mul]; norm_num
    rw [e]; exact (mul_le_mul_of_nonneg_left hSymbol_28 zero_le).trans (mul_one _).le
  have hle1 : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 :=
    (w.map_sub _ _).trans (max_le (by rw [map_pow, hB1, one_pow]) w.map_one.le)
  have memComplSingletonIff_2 : w (2 * ((c 2 / c 3) ^ 2 - 1)) ≤ w 2 := by
    rw [map_mul]; exact (mul_le_mul_of_nonneg_left hle1 zero_le).trans (mul_one _).le
  have hS : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) ≤
      max (w x) (max (w q * maxWronskianRatio D w c) (max (w 2 * maxWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c))) := by
    rw [← hwy]
    refine le_trans hMaxBound_3 (max_le (le_max_left _ _) (max_le ?_ ?_))
    · rw [hwz]; exact le_max_of_le_right (le_max_left _ _)
    · refine le_trans hy ?_
      have hm : max (w (2 * ((c 2 / c 3) ^ 2 - 1))) (max (w 4) (eighthPowerGapRatio w c)) ≤ max (w 2) (eighthPowerGapRatio w c) :=
        max_le (le_max_of_le_left memComplSingletonIff_2) (max_le (le_max_of_le_left hByIdentity_520) (le_max_right _ _))
      rcases le_max_iff.mp hm with h' | h'
      · calc _ ≤ maxWronskianRatio D w c * w 2 := mul_le_mul_of_nonneg_left h' zero_le
          _ = w 2 * maxWronskianRatio D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
      · calc _ ≤ maxWronskianRatio D w c * eighthPowerGapRatio w c := mul_le_mul_of_nonneg_left h' zero_le
          _ = eighthPowerGapRatio w c * maxWronskianRatio D w c := mul_comm _ _
          _ ≤ _ := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  have hmn : scaledMinorValuationRatio D w δ c 0 ≤ max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3))) (w 8 * maxWronskianRatio D w c) := by
    have hm := (hminImpl c hNeInProof).1
    rw [scaledMinorValuationRatio, div_le_iff₀ (hNLeP 3)]
    calc w (scaledDifferentialMinor D δ c 0) ≤ _ := hm
      _ = max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
          (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) *
          maxCoordinateValuation w c ^ 3 := by
        rw [map_mul, map_mul, hc 1, hc 2, hc 3, mul_comm]; congr 1; rw [pow_three, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (max_le_max le_rfl
          (mul_le_mul_of_nonneg_left (max_le hdb.le hdB) zero_le)) zero_le
  have hmn' : scaledMinorValuationRatio D w δ c 0 ≤
      max (w x) (max (w q * maxWronskianRatio D w c) (max (w 2 * maxWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c))) :=
    hmn.trans (max_le hS (le_max_of_le_right (le_max_of_le_right (le_max_of_le_left
      (mul_le_mul_of_nonneg_right hPowEqU zero_le)))))
  have hpos : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / max (eighthPowerGapRatio w c) (w 4) := by
    rw [weightedWronskianRatio, hem]; simp only [one_pow, one_mul, mul_one]
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 :=
    div_ne_zero ((Valuation.ne_zero_iff w).mpr hAddLeArithmetic) (pow_ne_zero 8 inlInr)
  have hMaxEqLtOfLtOfLe : 0 < max (eighthPowerGapRatio w c) (w 4) := lt_of_lt_of_le (zero_lt_iff.mpr hNbNonneg) (le_max_left _ _)
  have hMaxEqMaxLe_7 : max (eighthPowerGapRatio w c) (w 4) ≤ 1 := max_le hnb.le hSymbol_28
  refine powLeR_7 hmn' ?_ ?_ ?_ ?_
  · rw [← symbolInProof_6]; exact le_max_of_le_left (le_max_left _ _)
  · rcases le_or_gt (w q) (w 2) with hq2Impl | hq2Impl
    · refine le_trans (pow_le_pow_left₀ zero_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hq2Impl zero_le) zero_le) 2) ?_
      refine le_max_of_le_right (le_of_eq ?_)
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
    · have hqqImpl : w (q + 2) = w q := w.map_add_eq_of_lt_left hq2Impl
      have hqb : eighthPowerGapRatio w c = w q ^ 2 := by
        rw [← hEquivPermIdentity_2, show (c 2 / c 3) ^ 8 - 1 = q * (q + 2) by rw [hq]; ring, map_mul, hqqImpl, sq]
      have h4 : w 4 < eighthPowerGapRatio w c := by rw [hOneBound_37, hqb]; exact pow_lt_pow_left₀ hq2Impl zero_le two_ne_zero
      refine le_max_of_le_left (le_max_of_le_right (le_of_eq ?_))
      rw [hpos, max_eq_left h4.le, hqb, eq_div_iff (pow_ne_zero 2 (zero_le.trans_lt hq2Impl).ne')]
      simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_right (le_of_eq ?_)
    simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  · refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, le_div_iff₀ hMaxEqLtOfLtOfLe]
    calc _ ≤ (maxWronskianRatio D w c * (eighthPowerGapRatio w c * maxWronskianRatio D w c)) ^ 2 * 1 := mul_le_mul_of_nonneg_left hMaxEqMaxLe_7 zero_le
      _ = _ := by simp only [mul_one, pow_succ, pow_zero, one_mul]; ac_rfl

theorem powBoundInProof_1619 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h d : F) (hh : w (δ h - d) ≤ w 2 * w h) :
    w (δ (h ^ 2) - 2 * h * d) ≤ w 2 * w h ^ 2 := by
  have e : δ (h ^ 2) - 2 * h * d = (δ (h * h) - h * δ h - h * δ h) + 2 * h * (δ h - d) := by
    rw [pow_two]; ring
  rw [e]
  apply Valuation.map_add_le
  · have hm := hap.mul h h
    push_cast at hm
    rw [pow_two]; exact hm
  · rw [Valuation.map_mul, Valuation.map_mul, pow_two]
    calc w 2 * w h * w (δ h - d) ≤ w 2 * w h * (w 2 * w h) := mul_le_mul_right hh _
      _ = w 2 * (w h * w h) * w 2 := by simp only [mul_comm, mul_left_comm]
      _ ≤ w 2 * (w h * w h) := mul_le_of_le_one_right' h2.le

theorem powBoundInProof_1690 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (b : F) :
    w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 := by
  have s1 := powBoundInProof_1619 w δ h2 hap b (δ b) (by simp)
  have s2 := powBoundInProof_1619 w δ h2 hap (b ^ 2) (2 * b * δ b) (by
    rw [Valuation.map_pow]; exact s1)
  have s3Impl := powBoundInProof_1619 w δ h2 hap (b ^ 4) (2 * b ^ 2 * (2 * b * δ b)) (by
    have e1 : b ^ 4 = (b ^ 2) ^ 2 := by ring
    rw [e1, Valuation.map_pow w (b ^ 2) 2]; exact s2)
  have e2 : (8 : F) * b ^ 7 * δ b = 2 * b ^ 4 * (2 * b ^ 2 * (2 * b * δ b)) := by ring
  have e3Impl : b ^ 8 = (b ^ 4) ^ 2 := by ring
  have e4 : w b ^ 8 = w (b ^ 4) ^ 2 := by rw [Valuation.map_pow, ← pow_mul]
  rw [e4, e2, e3Impl]
  exact s3Impl

theorem symbolLeMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (al b : F) (halImpl : al ≠ 0) (hb : b ≠ 0) :
    w (symbol D δ (b ^ 8 * al) b - symbol D δ al b) ≤ w 2 * w (D b / b) := by
  have key : symbol D δ (b ^ 8 * al) b - symbol D δ al b =
      (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) / b ^ 8 / al * (D b / b) := by
    simp only [symbol, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    generalize δ (b ^ 8 * al) = d1
    generalize δ al = d2
    generalize δ b = d3
    generalize D b = mulLePow
    generalize D al = valuationIdentity_8
    field_simp
    ring
  have hE : w (δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b)) ≤
      w 2 * (w b ^ 8 * w al) := by
    have e : δ (b ^ 8 * al) - b ^ 8 * δ al - al * (8 * b ^ 7 * δ b) =
        (δ (b ^ 8 * al) - b ^ 8 * δ al - al * δ (b ^ 8)) + al * (δ (b ^ 8) - 8 * b ^ 7 * δ b) := by
      ring
    rw [e]
    apply Valuation.map_add_le
    · have hm := hap.mul (b ^ 8) al
      push_cast at hm
      rwa [Valuation.map_pow] at hm
    · rw [Valuation.map_mul]
      calc w al * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w al * (w 2 * w b ^ 8) :=
            mul_le_mul_right (powBoundInProof_1690 w δ h2 hap b) _
        _ = w 2 * (w b ^ 8 * w al) := by simp only [mul_comm, mul_left_comm]
  have hPowIdentity_15 : w b ^ 8 * w al ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ((Valuation.ne_zero_iff w).mpr hb))
      ((Valuation.ne_zero_iff w).mpr halImpl)
  rw [key, Valuation.map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_pow]
  apply mul_le_mul_left
  rw [div_div, div_le_iff₀ (zero_lt_iff.mpr hPowIdentity_15)]
  exact hE

theorem powLeMax_32 {M L S scaledMinorValuationRatio Y p2 t2 univPiFinset t8 a x CardDetCondition sAImpl : Γ}
    (hmn : scaledMinorValuationRatio ≤ M ^ 2 * max sAImpl (t8 * max L CardDetCondition)) (locInProof_63 : CardDetCondition ≤ L)
    (hsA : sAImpl ≤ max S (L * max t2 (max a x))) (h8Impl : t8 ≤ t2) (hY : Y = M ^ 4 * L * S)
    (hp : univPiFinset < a → p2 = (M * (M * L)) ^ 4 * a) (hx : x ≤ t2 ∨ a = x ^ 2) (ha : a ≤ 1)
    (h4 : univPiFinset = t2 ^ 2) :
    (M * (M * L) * scaledMinorValuationRatio) ^ 2 ≤ max (max (Y ^ 2) p2) ((t2 * (M * (M * L)) ^ 2) ^ 2) := by
  have hX : max sAImpl (t8 * max L CardDetCondition) ≤ max S (L * max t2 (max a x)) := by
    refine max_le hsA (le_trans ?_ (le_max_right _ _))
    rw [max_eq_left locInProof_63, mul_comm]
    exact mul_le_mul_right (le_trans h8Impl (le_max_left _ _)) _
  have h1 : M * (M * L) * scaledMinorValuationRatio ≤ max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
    calc M * (M * L) * scaledMinorValuationRatio ≤ M * (M * L) * (M ^ 2 * max S (L * max t2 (max a x))) :=
          mul_le_mul_right (le_trans hmn (mul_le_mul_right hX _)) _
      _ = max Y ((M * (M * L)) ^ 2 * max t2 (max a x)) := by
        rw [mul_max, mul_max, hY]
        congr 1
        all_goals
          (simp only [pow_succ, pow_zero, one_mul]
           try simp only [mul_comm, mul_left_comm, mul_assoc])
  have h2' : (M * (M * L) * scaledMinorValuationRatio) ^ 2 ≤
      max (Y ^ 2) (((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2) := by
    rcases le_total Y ((M * (M * L)) ^ 2 * max t2 (max a x)) with h | h
    · rw [max_eq_right h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_right _ _)
    · rw [max_eq_left h] at h1
      exact le_trans (pow_le_pow_left₀ zero_le h1 2) (le_max_left _ _)
  have haaImpl : a ^ 2 ≤ a := by rw [pow_two]; exact mul_le_of_le_one_right' ha
  have hc : max t2 (max a x) ^ 2 ≤ t2 ^ 2 ∨ (univPiFinset < a ∧ max t2 (max a x) ^ 2 ≤ a) := by
    rcases le_or_gt a univPiFinset with hat | hat
    · left
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact le_trans haaImpl (h4 ▸ hat)
      · rcases hx with hx | hx
        · exact pow_le_pow_left₀ zero_le hx 2
        · rw [← hx]; exact h4 ▸ hat
    · right
      refine ⟨hat, ?_⟩
      rcases max_choice t2 (max a x) with e | e <;> rw [e]
      · exact (h4 ▸ hat).le
      rcases max_choice a x with e' | e' <;> rw [e']
      · exact haaImpl
      · rcases hx with hx | hx
        · exact le_trans (pow_le_pow_left₀ zero_le hx 2) (h4 ▸ hat).le
        · exact hx.symm.le
  have e2 : ((M * (M * L)) ^ 2 * max t2 (max a x)) ^ 2 =
      (M * (M * L)) ^ 4 * max t2 (max a x) ^ 2 := by
    rw [mul_pow, ← pow_mul]
  refine le_trans h2' (max_le (le_trans (le_max_left _ _) (le_max_left _ _)) ?_)
  rw [e2]
  rcases hc with h | ⟨hlt, h⟩
  · refine le_trans ?_ (le_max_right _ _)
    have e3Impl : (t2 * (M * (M * L)) ^ 2) ^ 2 = (M * (M * L)) ^ 4 * t2 ^ 2 := by
      rw [mul_pow, mul_comm, ← pow_mul]
    rw [e3Impl]
    exact mul_le_mul_right h _
  · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
    rw [hp hlt]
    exact mul_le_mul_right h _

theorem maxEqPow_3 {M L a univPiFinset : Γ} (hM : M ≠ 0) (ha : a ≠ 0) (h : univPiFinset ≤ a) :
    (M * L) ^ 4 * (M ^ 8 * a) ^ 2 / (M ^ 4 * max (M ^ 8 * a) (univPiFinset * M ^ 8)) =
      (M * (M * L)) ^ 4 * a := by
  have hmxImpl : max (M ^ 8 * a) (univPiFinset * M ^ 8) = M ^ 8 * a :=
    max_eq_left (by rw [mul_comm]; exact mul_le_mul_right h _)
  have hn : M ^ 8 * a ≠ 0 := mul_ne_zero (pow_ne_zero 8 hM) ha
  rw [hmxImpl, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hM) hn)]
  have e8 : M ^ 8 = M ^ 4 * M ^ 4 := by rw [← pow_add]
  rw [pow_two, e8, mul_pow M (M * L)]
  generalize M ^ 4 = P
  generalize (M * L) ^ 4 = X
  simp only [mul_comm, mul_left_comm]

theorem powLeMax_24 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hsym : (∀ B b : F, B ≠ 0 → b ≠ 0 → B ^ 8 ≠ 1 → w (B ^ 8 - 1) < 1 →
      w ((B ^ 8 - 1) / 2 * symbol D δ (B ^ 8 - 1) b - 4 * B ^ 8 * symbol D δ B b -
        (B ^ 4 - 1) * (D b / b)) ≤
        w (D b / b) * max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1)))))
    (hminImpl : ∀ c : Fin 4 → F, (∀ k, c k ≠ 0) →
      w (scaledDifferentialMinor D δ c 0) ≤ w (c 1 * c 2 * c 3) * max (w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 2 / c 3) / (c 2 / c 3)))) ∧
      w (scaledDifferentialMinor D δ c 2) ≤ w (c 0 * c 1 * c 3) * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
        (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))))
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (symbolInProof_7 : w (c 0) = w (c 1)) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) (hpn : firstWronskianRatio D w c ≤ firstPairValuationRatio w c * maxWronskianRatio D w c)
    (hla : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :
    (firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2) ^ 2 ≤
      max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) := by
  have hNeInProof := hs.ne
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hNeInProof k)
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hMN : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio; rw [symbolInProof_7, max_self, div_mul_cancel₀ _ inlInr]
  have hM0Impl : firstPairValuationRatio w c ≠ 0 := by intro h; apply hw 1; rw [hMN, h, zero_mul]
  have hMap_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr hMap_2
  have hA0Impl : c 0 / c 1 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have hb0Impl : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have tailInProof_5 : (c 0 / c 1) ^ 8 ≠ 1 := by
    rw [div_pow, ne_eq, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 1))]; exact hs.off.1
  have hα0 : (c 0 / c 1) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr tailInProof_5
  have hbe : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNeInProof 1
    unfold eighthPowerDifference; field_simp; try ring
  have hβ : eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have := hNeInProof 1; have := hNeInProof 3
    unfold eighthPowerDifference; field_simp; try ring
  have hlam : D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
    have := hNeInProof 1; have := hNeInProof 3
    unfold lam coordinateWronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have hLamLeA : D (c 0 / c 1) / (c 0 / c 1) = coordinateWronskian D c 1 0 / (c 0 * c 1) := by
    have := hNeInProof 0; have := hNeInProof 1
    unfold coordinateWronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp; try ring
  have symbolInProof_6 : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * (D (c 1 / c 3) / (c 1 / c 3)) *
      (((c 0 / c 1) ^ 8 - 1) / 2 *
        symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)) := by
    unfold equivPermLam_2
    rw [hβ, hlam]
    generalize symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3) = s
    generalize lam D c = l
    have := hNeInProof 0; have := hNeInProof 1; have := hNeInProof 3
    unfold eighthPowerDifference; field_simp; try ring
  have hSymbol_8 : w (coordinateWronskian D c 3 1) = w (coordinateWronskian D c 1 3) := by
    rw [show coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hEvalDistinct_3 : w (coordinateWronskian D c 1 0) = w (coordinateWronskian D c 0 1) := by
    rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hwb : w (c 1 / c 3) = firstPairValuationRatio w c := by
    rw [Valuation.map_div, hMN, hc3, mul_div_cancel_right₀ _ inlInr]
  have hPowIdentity_969 : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    unfold eighthPowerGapRatio
    rw [hbe, Valuation.map_mul, Valuation.map_pow, hMN, mul_pow, div_eq_iff (pow_ne_zero 8 inlInr)]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have ha1Impl : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    rw [hPowIdentity_969] at hnb
    by_contra hc
    exact absurd hnb (not_lt.mpr (le_mul_of_one_le_right' (not_lt.mp hc)))
  have hAddOrderOfEqN : maxWronskianRatio D w c = firstPairValuationRatio w c * w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hlam]; unfold lam
    rw [Valuation.map_div, Valuation.map_mul, hSymbol_8, hla, hMN, hc3, ← mul_div_assoc, eq_comm,
      div_eq_iff (mul_ne_zero (mul_ne_zero hM0Impl inlInr) inlInr), pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have locInProof_63 : w (D (c 0 / c 1) / (c 0 / c 1)) ≤ w (D (c 1 / c 3) / (c 1 / c 3)) := by
    rw [hLamLeA, Valuation.map_div, Valuation.map_mul, hEvalDistinct_3,
      div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero (hw 0) (hw 1)))]
    unfold firstWronskianRatio at hpn
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 inlInr)), hAddOrderOfEqN] at hpn
    refine le_trans hpn (le_of_eq ?_)
    rw [symbolInProof_7, hMN, pow_two]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hmn : scaledMinorValuationRatio D w δ c 2 ≤ firstPairValuationRatio w c ^ 2 * max (w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)))
      (w 8 * max (w (D (c 1 / c 3) / (c 1 / c 3))) (w (D (c 0 / c 1) / (c 0 / c 1)))) := by
    unfold scaledMinorValuationRatio
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 3 inlInr))]
    refine le_trans (hminImpl c hNeInProof).2 (le_of_eq ?_)
    rw [Valuation.map_mul, Valuation.map_mul, symbolInProof_7, hMN, hc3]
    simp only [pow_succ, pow_zero, one_mul]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  have hMem_22 : w (c 0 / c 1) = 1 := by rw [Valuation.map_div, symbolInProof_7, div_self (hw 1)]
  have hPowEqValuation : w ((c 0 / c 1) ^ 8) = 1 := by rw [Valuation.map_pow, hMem_22, one_pow]
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, Valuation.map_mul, pow_two]
  have h42 : w 4 ≤ w 2 := by rw [h4, pow_two]; exact mul_le_of_le_one_left' h2.le
  have h8Impl : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, Valuation.map_mul]
    exact mul_le_of_le_one_right' (le_trans h42 h2.le)
  have hExpIdentity_9 : w (2 * ((c 0 / c 1) ^ 2 - 1)) ≤ w 2 := by
    rw [Valuation.map_mul]
    refine mul_le_of_le_one_right' (Valuation.map_sub_le w ?_ ?_)
    · rw [Valuation.map_pow, hMem_22, one_pow]
    · rw [Valuation.map_one]
  have hx : w ((c 0 / c 1) ^ 4 - 1) ≤ w 2 ∨
      w ((c 0 / c 1) ^ 8 - 1) = w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    rcases le_or_gt (w ((c 0 / c 1) ^ 4 - 1)) (w 2) with h | h
    · exact Or.inl h
    · right
      have e : (c 0 / c 1) ^ 8 - 1 = ((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2) := by ring
      rw [e, Valuation.map_mul, Valuation.map_add_eq_of_lt_left w h, pow_two]
  have hsA := hsym (c 0 / c 1) (c 1 / c 3) hA0Impl hb0Impl tailInProof_5 ha1Impl
  have hsbImpl := symbolLeMul_4 D w δ h2 hap ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3) hα0 hb0Impl
  have hkeyImpl : 4 * symbol D δ (c 0 / c 1) (c 1 / c 3) * (c 0 / c 1) ^ 8 =
      ((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
      - ((c 0 / c 1) ^ 8 - 1) / 2 *
        (symbol D δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) (c 1 / c 3)
          - symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3))
      - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))
      - (((c 0 / c 1) ^ 8 - 1) / 2 * symbol D δ ((c 0 / c 1) ^ 8 - 1) (c 1 / c 3)
        - 4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)
        - ((c 0 / c 1) ^ 4 - 1) * (D (c 1 / c 3) / (c 1 / c 3))) := by ring
  set A := c 0 / c 1 with hA
  set b := c 1 / c 3 with hb
  set L := w (D b / b) with hL
  set a := w (A ^ 8 - 1) with ha
  set x := w (A ^ 4 - 1) with hxd
  have hG : w (4 * symbol D δ A b) ≤
      max (w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b)) (L * max (w 2) (max a x)) := by
    have e : w (4 * symbol D δ A b) = w (4 * symbol D δ A b * A ^ 8) := by
      rw [Valuation.map_mul w _ (A ^ 8), hPowEqValuation, mul_one]
    rw [e, hkeyImpl]
    refine Valuation.map_sub_le w (Valuation.map_sub_le w
      (Valuation.map_sub_le w (le_max_left _ _) ?_) ?_) ?_
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, Valuation.map_div]
      calc w (A ^ 8 - 1) / w 2 * w (symbol D δ (b ^ 8 * (A ^ 8 - 1)) b
            - symbol D δ (A ^ 8 - 1) b) ≤ w (A ^ 8 - 1) / w 2 * (w 2 * L) :=
            mul_le_mul_right hsbImpl _
        _ = L * a := by rw [← mul_assoc, div_mul_cancel₀ _ hw2Impl, mul_comm]
        _ ≤ L * max (w 2) (max a x) :=
            mul_le_mul_right (le_trans (le_max_left _ _) (le_max_right _ _)) _
    · refine le_trans ?_ (le_max_right _ _)
      rw [Valuation.map_mul, mul_comm]
      exact mul_le_mul_right (le_trans (le_max_right _ _) (le_max_right _ _)) _
    · refine le_trans hsA (le_trans ?_ (le_max_right _ _))
      exact mul_le_mul_right (max_le (le_trans hExpIdentity_9 (le_max_left _ _))
        (max_le (le_trans h42 (le_max_left _ _)) (le_trans (le_max_left a x) (le_max_right _ _)))) _
  have hY : w (equivPermLam_2 D δ c) = firstPairValuationRatio w c ^ 4 * L *
      w ((A ^ 8 - 1) / 2 * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b) := by
    rw [symbolInProof_6, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, hwb]
  have hp : w 4 < a → weightedWronskianRatio D w c = (firstPairValuationRatio w c * (firstPairValuationRatio w c * L)) ^ 4 * a := by
    intro hlt
    have ha0 : a ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
    unfold weightedWronskianRatio
    rw [hAddOrderOfEqN, hPowIdentity_969]
    exact maxEqPow_3 hM0Impl ha0 hlt.le
  rw [hAddOrderOfEqN]
  exact powLeMax_32 hmn locInProof_63 hG h8Impl hY hp hx ha1Impl.le h4

theorem valuationMapNegEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (i j : Fin 4) :
    w (coordinateWronskian D c j i) = w (coordinateWronskian D c i j) := by
  have e : coordinateWronskian D c j i = -coordinateWronskian D c i j := by simp only [coordinateWronskian]; ring
  rw [e, Valuation.map_neg]

theorem valuationMapSubEqOfLtLeftEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x - y) < w x) : w y = w x := by
  have e : y = x - (x - y) := by ring
  rw [e, Valuation.map_sub_eq_of_lt_left w h]

theorem bIdentity_51 {a a' b b' : Γ} (ha : a ≠ 0) (hab : a ≤ a') (hb : b ≤ b')
    (h : a * b = a' * b') : b = b' := by
  by_contra hNeInProof
  have h1 : a * b < a * b' := mul_lt_mul_of_pos_left (lt_of_le_of_ne hb hNeInProof) (zero_lt_iff.mpr ha)
  have h2 : a * b' ≤ a' * b' := mul_le_mul_left hab b'
  exact absurd h (ne_of_lt (lt_of_lt_of_le h1 h2))

theorem powIdentity_930 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c) (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (h23 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :
    (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have cardInProof_126 : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hE : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 =
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) := by
    unfold maxWronskianRatio; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hP : firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c 0 1) := by
    unfold firstWronskianRatio; exact div_mul_cancel₀ _ (pow_ne_zero 2 hN)
  have hM : firstPairValuationRatio w c * maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) := by
    unfold firstPairValuationRatio; exact div_mul_cancel₀ _ hN
  have hPowEqDivMulCancel_3 : w (coordinateWronskian D c 0 1) * maxCoordinateValuation w c <
      max (w (c 0)) (w (c 1)) * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
    have h := mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 3 hN))
    rw [← hP, ← hM]
    calc firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c = firstWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
          rw [mul_assoc, show maxCoordinateValuation w c ^ 3 = maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c from pow_succ _ 2]
      _ < firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := h
      _ = firstPairValuationRatio w c * maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := by
          rw [show maxCoordinateValuation w c ^ 3 = maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c from pow_succ _ 2]; ac_rfl
  set S := maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 with hS
  have hpS : ∀ i j, w (coordinateWronskian D c i j) ≤ S := fun i j => by
    rw [hE]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hS0 : S ≠ 0 := fun h0 =>
    ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))
      (le_antisymm ((hpS 0 1).trans h0.le) zero_le)
  have hdiag : ∀ i, w (coordinateWronskian D c i i) = 0 := fun i => by simp [coordinateWronskian]
  have h01Impl : w (coordinateWronskian D c 0 1) < S := by
    by_contra hgeImpl
    replace hgeImpl := not_lt.mp hgeImpl
    have h1 : maxCoordinateValuation w c * S ≤ w (coordinateWronskian D c 0 1) * maxCoordinateValuation w c := by
      rw [mul_comm (w (coordinateWronskian D c 0 1))]; exact mul_le_mul_right hgeImpl _
    have h2 : max (w (c 0)) (w (c 1)) * S ≤ maxCoordinateValuation w c * S :=
      mul_le_mul_left (max_le (cardInProof_126 0) (cardInProof_126 1)) _
    exact absurd (lt_of_lt_of_le hPowEqDivMulCancel_3 (h2.trans h1)) (lt_irrefl _)
  have lamInProof_78 : ∀ i, w (coordinateWronskian D c i 2) = S ↔ w (coordinateWronskian D c i 3) = S := by
    intro i
    have hidImpl : c 3 * coordinateWronskian D c i 2 - c 2 * coordinateWronskian D c i 3 = c i * coordinateWronskian D c 3 2 := by simp only [coordinateWronskian]; ring
    have hsmImpl : w (c 3 * coordinateWronskian D c i 2 - c 2 * coordinateWronskian D c i 3) < maxCoordinateValuation w c * S := by
      rw [hidImpl, map_mul, valuationMapNegEq_5 D w c 2 3]
      exact lt_of_le_of_lt (mul_le_mul_left (cardInProof_126 i) _)
        (mul_lt_mul_of_pos_left h23 (zero_lt_iff.mpr hN))
    constructor
    · intro h
      have hx : w (c 3 * coordinateWronskian D c i 2) = maxCoordinateValuation w c * S := by rw [map_mul, hc3, h]
      have h3 := valuationMapSubEqOfLtLeftEq w (by rw [hx]; exact hsmImpl)
      rw [hx, map_mul, hc2Impl] at h3
      exact mul_left_cancel₀ hN h3
    · intro h
      have hy : w (c 2 * coordinateWronskian D c i 3) = maxCoordinateValuation w c * S := by rw [map_mul, hc2Impl, h]
      rw [Valuation.map_sub_swap] at hsmImpl
      have h3 := valuationMapSubEqOfLtLeftEq w (by rw [hy]; exact hsmImpl)
      rw [hy, map_mul, hc3] at h3
      exact mul_left_cancel₀ hN h3
  have finsuppSingle_53 : ∀ j, w (c 1 * coordinateWronskian D c 0 j - c 0 * coordinateWronskian D c 1 j) <
      max (w (c 0)) (w (c 1)) * S := by
    intro j
    have hidImpl : c 1 * coordinateWronskian D c 0 j - c 0 * coordinateWronskian D c 1 j = c j * coordinateWronskian D c 0 1 := by simp only [coordinateWronskian]; ring
    rw [hidImpl, map_mul, mul_comm (w (c j))]
    exact lt_of_le_of_lt (mul_le_mul_right (cardInProof_126 j) _) hPowEqDivMulCancel_3
  have hB1 : ∀ j, w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 0 j) = S → w (coordinateWronskian D c 1 j) = S := by
    intro j hle h
    have hx : w (c 1 * coordinateWronskian D c 0 j) = w (c 1) * S := by rw [map_mul, h]
    have hlt := finsuppSingle_53 j
    rw [max_eq_right hle, ← hx] at hlt
    have h3 := valuationMapSubEqOfLtLeftEq w hlt
    rw [hx, map_mul] at h3
    exact bIdentity_51 ((Valuation.ne_zero_iff w).mpr (hs.ne 0)) hle (hpS 1 j) h3
  have hB2 : ∀ j, w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 1 j) = S → w (coordinateWronskian D c 0 j) = S := by
    intro j hle h
    have hy : w (c 0 * coordinateWronskian D c 1 j) = w (c 0) * S := by rw [map_mul, h]
    have hlt := finsuppSingle_53 j
    rw [max_eq_left hle, ← hy, Valuation.map_sub_swap] at hlt
    have h3 := valuationMapSubEqOfLtLeftEq w hlt
    rw [hy, map_mul] at h3
    exact bIdentity_51 ((Valuation.ne_zero_iff w).mpr (hs.ne 1)) hle (hpS 0 j) h3
  have H : w (coordinateWronskian D c 0 2) = S ∨ w (coordinateWronskian D c 1 2) = S := by
    obtain ⟨⟨i, j⟩, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    have ht : w (coordinateWronskian D c i j) = S := by rw [hE]; exact hq.symm
    fin_cases i <;> fin_cases j
    all_goals first
      | exact Or.inl ht
      | exact Or.inr ht
      | exact Or.inl ((valuationMapNegEq_5 D w c 0 2).symm.trans ht)
      | exact Or.inr ((valuationMapNegEq_5 D w c 1 2).symm.trans ht)
      | exact Or.inl ((lamInProof_78 0).mpr ht)
      | exact Or.inl ((lamInProof_78 0).mpr ((valuationMapNegEq_5 D w c 0 3).symm.trans ht))
      | exact Or.inr ((lamInProof_78 1).mpr ht)
      | exact Or.inr ((lamInProof_78 1).mpr ((valuationMapNegEq_5 D w c 1 3).symm.trans ht))
      | exact absurd ht (ne_of_lt h01Impl)
      | exact absurd ((valuationMapNegEq_5 D w c 0 1).symm.trans ht) (ne_of_lt h01Impl)
      | exact absurd ht (ne_of_lt h23)
      | exact absurd ((valuationMapNegEq_5 D w c 2 3).symm.trans ht) (ne_of_lt h23)
      | exact absurd ((hdiag _).symm.trans ht).symm hS0
  refine ⟨fun hle => ?_, fun hle => ?_⟩
  · rcases H with h | h
    · exact (lamInProof_78 1).mp (hB1 2 hle h)
    · exact (lamInProof_78 1).mp h
  · rcases H with h | h
    · exact h
    · exact hB2 2 hle h

theorem powEqEquivPerm_2 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    c 1 * c 2 ^ 7 * coordinateWronskian D c 2 3 = c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 1 3 ∧
      c 0 * c 3 ^ 7 * coordinateWronskian D c 2 3 = c 1 ^ 7 * c 2 * coordinateWronskian D c 0 1 + eighthPowerDifference c * coordinateWronskian D c 0 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hE := hs.eq
  have hD := congrArg D hE
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat,
    show (8 : ℕ) - 1 = 7 from rfl] at hD
  have h8Impl : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination hD
    rcases mul_eq_zero.mp h with h | h
    · norm_num at h
    · exact h
  simp only [coordinateWronskian, eighthPowerDifference]
  constructor
  · linear_combination (c 1 * c 3) * h8Impl - (c 1 * D (c 3)) * hE
  · linear_combination (c 0 * c 2) * h8Impl - (c 0 * D (c 2)) * hE

theorem lLeMax {M N em a p b e L P : Γ} (hem : em * N = M) (hN : N ≠ 0)
    (hM : M ≠ 0) (ha : a ≤ M) (hP : P ≤ e * N ^ 2)
    (h : M * N ^ 7 * L ≤ max (a ^ 7 * N * (p * N ^ 2)) (b * N ^ 8 * P)) :
    L ≤ max (em ^ 6 * p) (b * e / em) * N ^ 2 := by
  have hEmNeZero : em ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hem
    exact hM hem.symm
  have hpos : 0 < M * N ^ 7 := mul_pos (zero_lt_iff.mpr hM) (pow_pos (zero_lt_iff.mpr hN) 7)
  refine le_of_mul_le_mul_left (h.trans (max_le ?_ ?_)) hpos
  · calc a ^ 7 * N * (p * N ^ 2) ≤ M ^ 7 * N * (p * N ^ 2) := by
          gcongr
      _ = M * N ^ 7 * (em ^ 6 * p * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_left _ _
  · have hy : b * e / em * em = b * e := div_mul_cancel₀ _ hEmNeZero
    calc b * N ^ 8 * P ≤ b * N ^ 8 * (e * N ^ 2) := by
          gcongr
      _ = b * e / em * em * N ^ 10 := by
          rw [hy]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = M * N ^ 7 * (b * e / em * N ^ 2) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ M * N ^ 7 * (max (em ^ 6 * p) (b * e / em) * N ^ 2) := by
          gcongr
          exact le_max_right _ _

theorem powLeMax_64 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c) :
    w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤ max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c) := by
  obtain ⟨e1, e2⟩ := powEqEquivPerm_2 D c hs
  have hNeInProof : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have inlInr : maxCoordinateValuation w c ≠ 0 := by
    rw [← hc2Impl]
    exact hNeInProof 2
  have hM0Impl : max (w (c 0)) (w (c 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hNeInProof 0)) (le_max_left _ _))
  have hem : firstPairValuationRatio w c * maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) := div_mul_cancel₀ _ inlInr
  have hpn : firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c 0 1) := div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)
  have hnb : eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 = w (eighthPowerDifference c) := div_mul_cancel₀ _ (pow_ne_zero 8 inlInr)
  have hep : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    intro i j
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact this
  rw [div_le_iff₀ (pow_pos (zero_lt_iff.mpr inlInr) 2)]
  rcases le_total (w (c 0)) (w (c 1)) with h | h
  · have hM : max (w (c 0)) (w (c 1)) = w (c 1) := max_eq_right h
    refine lLeMax hem inlInr hM0Impl (le_max_left _ _) (hep 1 3) ?_
    have hvImpl := w.map_add (c 0 ^ 7 * c 3 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 1 3)
    rw [← e1] at hvImpl
    simpa only [map_mul, map_pow, hc2Impl, hc3, hM, ← hpn, ← hnb] using hvImpl
  · have hM : max (w (c 0)) (w (c 1)) = w (c 0) := max_eq_left h
    refine lLeMax hem inlInr hM0Impl (le_max_right _ _) (hep 0 2) ?_
    have hvImpl := w.map_add (c 1 ^ 7 * c 2 * coordinateWronskian D c 0 1) (eighthPowerDifference c * coordinateWronskian D c 0 2)
    rw [← e2] at hvImpl
    simpa only [map_mul, map_pow, hc2Impl, hc3, hM, ← hpn, ← hnb] using hvImpl

theorem powEqEquivPerm_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (h2 : c 2 ≠ 0) :
    coordinateWronskian D c 0 1 / c 2 ^ 2 * (coordinateWronskian D c 1 3 / c 2 ^ 2) * (c 3 / c 2) =
      c 2 * equivPerm_8 D δ c - (c 0 / c 2) ^ 7 * (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2 -
        eighthPowerDifference c / c 2 ^ 8 * (c 0 / c 2) * (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2 := by
  unfold equivPerm_8
  field_simp
  ring

theorem subLeMax_30 {F : Type} [Field F] (w : Valuation F Γ) (u y z : F) (P : Γ)
    (hu : w u ≤ P) : w (u - y - z) ≤ max P (max (w y) (w z)) := by
  refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_)
  · exact le_trans (Valuation.map_sub w _ _)
      (max_le (le_max_of_le_left hu) (le_max_of_le_right (le_max_left _ _)))
  · exact le_max_of_le_right (le_max_right _ _)

theorem mulLeMax_23 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc0 : w (c 0) < maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hla : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) (X : Γ) (hnuImpl : derivativeInProof_2 D w δ c ≤ w 2 * X) :
    firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 2 ^ 2)
      (eighthPowerGapRatio w c * (w (c 0) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)) := by
  have hRootNeValuation : c 2 ≠ 0 := hs.ne 2
  have hw2Impl : w (c 2) ≠ 0 := (Valuation.ne_zero_iff w).mpr hRootNeValuation
  have hn : maxCoordinateValuation w c = w (c 2) := hc2Impl.symm
  have hpn : firstWronskianRatio D w c = w (coordinateWronskian D c 0 1 / c 2 ^ 2) := by
    rw [firstWronskianRatio, hn, map_div₀, map_pow]
  have hep : maxWronskianRatio D w c = w (coordinateWronskian D c 1 3 / c 2 ^ 2) := by
    rw [map_div₀, map_pow, hla, hn, mul_div_assoc, div_self (pow_ne_zero 2 hw2Impl), mul_one]
  have ha : w (c 0) / maxCoordinateValuation w c = w (c 0 / c 2) := by rw [hn, map_div₀]
  have hmn : scaledMinorValuationRatio D w δ c 2 = w (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) := by rw [scaledMinorValuationRatio, hn, map_div₀, map_pow]
  have hnb : eighthPowerGapRatio w c = w (eighthPowerDifference c / c 2 ^ 8) := by rw [eighthPowerGapRatio, hn, map_div₀, map_pow]
  have hLa : derivativeInProof_2 D w δ c = w (c 2 * equivPerm_8 D δ c) := by
    rw [derivativeInProof_2, if_neg (ne_of_lt hc0), if_pos hc2Impl, hn, map_mul]
  have h3 : w (c 3 / c 2) = 1 := by rw [map_div₀, hc3, hn, div_self hw2Impl]
  have key : firstWronskianRatio D w c * maxWronskianRatio D w c = w (c 2 * equivPerm_8 D δ c - (c 0 / c 2) ^ 7 *
      (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2 - eighthPowerDifference c / c 2 ^ 8 * (c 0 / c 2) * (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2) := by
    rw [← powEqEquivPerm_8 D δ c hRootNeValuation, map_mul, map_mul, h3, mul_one, hpn, hep]
  have hu : w (c 2 * equivPerm_8 D δ c) ≤ w 2 * X := hLa ▸ hnuImpl
  have hy : w ((c 0 / c 2) ^ 7 * (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2) =
      w (c 0 / c 2) ^ 7 * w (scaledDifferentialMinor D δ c 2 / c 2 ^ 3) ^ 2 := by
    rw [map_mul, map_pow, map_pow]
  have hz : w (eighthPowerDifference c / c 2 ^ 8 * (c 0 / c 2) * (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2) =
      w (eighthPowerDifference c / c 2 ^ 8) * w (c 0 / c 2) * w (coordinateWronskian D c 1 3 / c 2 ^ 2) ^ 2 := by
    rw [map_mul, map_mul, map_pow]
  rw [key, ha, hmn, hnb, hep, ← hy, ← hz]
  exact subLeMax_30 w _ _ _ _ hu

theorem matrixDetFinThreeEq_14 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (equivPermLam 1 c) 2 = -scaledDifferentialMinor D δ c 3 := by
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, equivPermLam, Matrix.det_fin_three]
  simp [Fin.succAbove, Fin.lt_def]
  ring

theorem unfoldLeAntisymmEq_48 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (equivPermLam 1 c) = maxCoordinateValuation w c := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, c j = equivPermLam 1 c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  · refine Finset.sup_le fun i _ => ?_
    obtain ⟨j, hj⟩ : ∃ j, equivPermLam 1 c j = c i := by
      fin_cases i
      exacts [⟨1, rfl⟩, ⟨0, rfl⟩, ⟨3, rfl⟩, ⟨2, rfl⟩]
    rw [← hj]
    exact Finset.le_sup (f := fun i => w (equivPermLam 1 c i)) (Finset.mem_univ j)

theorem equivPermIdentity_41 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    equivPerm_8 D δ (equivPermLam 1 c) = (c 1 ^ 7 * scaledDifferentialMinor D δ c 3 ^ 2 + coordinateWronskian D c 0 2 *
      (c 3 ^ 8 * c 2 * coordinateWronskian D c 1 0 + -eighthPowerDifference c * c 1 * coordinateWronskian D c 0 2)) / c 3 ^ 14 := by
  rw [equivPerm_8, matrixDetFinThreeEq_14]
  simp only [equivPermLam, eighthPowerDifference, coordinateWronskian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.cons_val, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  ring

theorem mulLeMax_14 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc1 : w (c 1) < maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hla : w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) (X : Γ)
    (hnuImpl : derivativeInProof_2 D w δ (equivPermLam 1 c) ≤ w 2 * X) :
    firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 1) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 3 ^ 2)
      (eighthPowerGapRatio w c * (w (c 1) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)) := by
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).2 (hs.ne 2)
  have hNLeP : 0 < maxCoordinateValuation w c ^ 13 := zero_lt_iff.2 (pow_ne_zero _ inlInr)
  set m := scaledDifferentialMinor D δ c 3 with hm
  set P := coordinateWronskian D c 0 2 with hP
  set Q := coordinateWronskian D c 1 0 with hNatDegreeLeN_2
  set T1 := c 1 ^ 7 * m ^ 2 with coefficientNormInProof
  set SpanBoundArithmeticActionCondition := P * (-eighthPowerDifference c * c 1 * P) with coefficientNormMvPolynomial
  set M := P * (c 3 ^ 8 * c 2 * Q) with hM
  set S := c 1 ^ 7 * m ^ 2 + P * (c 3 ^ 8 * c 2 * Q + -eighthPowerDifference c * c 1 * P) with hS
  have submoduleFrame_2 : M = S - T1 - SpanBoundArithmeticActionCondition := by rw [hM, hS, coefficientNormInProof, coefficientNormMvPolynomial]; ring
  have hWMemM : w M ≤ max (w S) (max (w T1) (w SpanBoundArithmeticActionCondition)) := by
    rw [submoduleFrame_2]
    refine (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans ?_) ?_)
    · exact max_le_max le_rfl (le_max_left _ _)
    · exact (le_max_right _ _).trans (le_max_right _ _)
  have hIsUnitEqMapNonunit : derivativeInProof_2 D w δ (equivPermLam 1 c) = maxCoordinateValuation w c * (w S / maxCoordinateValuation w c ^ 14) := by
    have e0 : ¬ w (equivPermLam 1 c 0) = maxCoordinateValuation w c := ne_of_lt hc1
    have e2 : w (equivPermLam 1 c 2) = maxCoordinateValuation w c := hc3
    unfold derivativeInProof_2
    rw [unfoldLeAntisymmEq_48, if_neg e0, if_pos e2, equivPermIdentity_41, map_div₀, map_pow,
      hc3]
  have hQ : w Q = w (coordinateWronskian D c 0 1) := by
    rw [show Q = -coordinateWronskian D c 0 1 by rw [hNatDegreeLeN_2]; simp only [coordinateWronskian]; ring, w.map_neg]
  have mulBoundInProof_3 : firstWronskianRatio D w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 13 = w M := by
    simp only [hM, map_mul, map_pow, hc3, hc2Impl, hQ, hla, firstWronskianRatio]
    field_simp
  have eSImpl : derivativeInProof_2 D w δ (equivPermLam 1 c) * maxCoordinateValuation w c ^ 13 = w S := by rw [hIsUnitEqMapNonunit]; field_simp
  have hEquivPermIdentity_3 : (w (c 1) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 3 ^ 2 * maxCoordinateValuation w c ^ 13 = w T1 := by
    simp only [coefficientNormInProof, map_mul, map_pow, scaledMinorValuationRatio, hm]
    field_simp
  have hPowEqMulLeMulOfNonnegLeft_7 : eighthPowerGapRatio w c * (w (c 1) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2 * maxCoordinateValuation w c ^ 13 = w SpanBoundArithmeticActionCondition := by
    simp only [coefficientNormMvPolynomial, map_mul, Valuation.map_neg, hla, eighthPowerGapRatio]
    field_simp
  have key : ∀ A : Γ, w M ≤ A * maxCoordinateValuation w c ^ 13 → firstWronskianRatio D w c * maxWronskianRatio D w c ≤ A := fun A h =>
    le_of_mul_le_mul_right (mulBoundInProof_3.symm ▸ h) hNLeP
  rcases le_max_iff.1 hWMemM with h | h
  · exact (key _ (h.trans eSImpl.ge)).trans (hnuImpl.trans (le_max_left _ _))
  rcases le_max_iff.1 h with h | h
  · exact (key _ (h.trans hEquivPermIdentity_3.ge)).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (key _ (h.trans hPowEqMulLeMulOfNonnegLeft_7.ge)).trans ((le_max_right _ _).trans (le_max_right _ _))

theorem powIdentity_1025 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    c 2 ^ 7 * scaledDifferentialMinor D δ c 3 = c 3 ^ 7 * scaledDifferentialMinor D δ c 2 -
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 0 1 := by
  have h8Impl : (8 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 8]
    exact (map_ne_zero _).mpr (by norm_num)
  have hD : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have e8 : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
        c 2 ^ 7 * D (c 2)) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp e8).resolve_left h8Impl
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  have t0 : (3 : Fin 4).succAbove 0 = 0 := by decide
  have t1 : (3 : Fin 4).succAbove 1 = 1 := by decide
  have t2 : (3 : Fin 4).succAbove 2 = 2 := by decide
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, s0, s1,
    s2, t0, t1, t2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  linear_combination (4 : F) * (-(D (c 0) * δ (c 1) - D (c 1) * δ (c 0)) * hs.eq +
    (c 0 * δ (c 1) - c 1 * δ (c 0)) * hD)

theorem maxBound_64 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c) :
    scaledMinorValuationRatio D w δ c 3 ≤ max (scaledMinorValuationRatio D w δ c 2) (firstWronskianRatio D w c) := by
  have hF : ∀ k, w (c k) ≤ maxCoordinateValuation w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr (hs.ne 2)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr (by norm_num)
  have hx : ∀ k, w (c k ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun k => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (hF k) 4
  have hSymbol_45 := (arithmeticAllDegreesForm K F w δ h2 hap).1 c hs.eq
  have mvPolynomialInProof_57 : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 1))
  have isLocalizationMk : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := (w.map_sub _ _).trans (max_le (hx 0) (hx 2))
  have mvPolynomialAddBound : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 :=
    (w.map_sub _ _).trans (max_le ((w.map_sub _ _).trans
      (max_le ((w.map_add _ _).trans (max_le (hx 0) (hx 3))) (hx 1))) (hx 2))
  have hid2 : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 = 2 * ((c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hidImpl : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) *
      (c 0 ^ 4 - c 2 ^ 4) + (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4 := by
    rw [hid2, mul_div_cancel_left₀ _ ofMulPow_2]
  have h4 : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ≤ maxCoordinateValuation w c ^ 8 := by
    rw [← add_sub_cancel_right (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2)]
    refine (w.map_sub _ _).trans (max_le (hSymbol_45.trans (mul_le_of_le_one_left zero_le h2.le)) ?_)
    rw [hidImpl]
    refine (w.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul, show maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' mvPolynomialInProof_57 isLocalizationMk
    · rw [map_mul, show maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 by rw [← pow_add]]
      exact mul_le_mul' mvPolynomialAddBound (hx 3)
  have key := powIdentity_1025 D δ c hs
  have hle : maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 3) ≤
      maxCoordinateValuation w c ^ 7 * max (w (scaledDifferentialMinor D δ c 2)) (maxCoordinateValuation w c * w (coordinateWronskian D c 0 1)) := by
    have e1 : maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 3) = w (c 2 ^ 7 * scaledDifferentialMinor D δ c 3) := by
      rw [map_mul, map_pow, hc2Impl]
    rw [e1, key, mul_max]
    refine (w.map_sub _ _).trans (max_le_max (le_of_eq (by rw [map_mul, map_pow, hc3])) ?_)
    rw [map_mul, ← mul_assoc, ← pow_succ]
    exact mul_le_mul_left h4 _
  have h7 := le_of_mul_le_mul_left hle (pow_pos (zero_lt_iff.mpr hN) 7)
  have e2 : w (coordinateWronskian D c 0 1) / maxCoordinateValuation w c ^ 2 = maxCoordinateValuation w c * w (coordinateWronskian D c 0 1) / maxCoordinateValuation w c ^ 3 := by
    rw [pow_succ' (maxCoordinateValuation w c) 2, mul_div_mul_left _ _ hN]
  unfold scaledMinorValuationRatio firstWronskianRatio
  rw [e2]
  rcases le_max_iff.mp h7 with h | h
  · exact le_max_of_le_left (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)
  · exact le_max_of_le_right (by
      rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _)

theorem keyHbEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hx : w x ≤ N) (hy : w y ≤ N) (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) :
    w x = N ∧ w y = N := by
  have key : ∀ u v : F, w u = N → w v ≤ N → w (u ^ 8 - v ^ 8) < N ^ 8 → w v = N := by
    intro u v hu hvImpl hb'
    have h1 : w (u ^ 8) ≤ max (w (v ^ 8)) (w (u ^ 8 - v ^ 8)) := by
      have e : u ^ 8 = v ^ 8 + (u ^ 8 - v ^ 8) := by ring
      conv_lhs => rw [e]
      exact w.map_add _ _
    rw [map_pow, map_pow, hu] at h1
    have h8Impl : N ^ 8 ≤ w v ^ 8 := by
      rcases le_max_iff.mp h1 with h | h
      · exact h
      · exact absurd h (not_le.mpr hb')
    exact le_antisymm hvImpl ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp h8Impl)
  rcases le_total (w x) (w y) with h | h
  · have minpolyInProof_4 : w y = N := by rw [← hm, max_eq_right h]
    refine ⟨key y x minpolyInProof_4 hx ?_, minpolyInProof_4⟩
    rwa [Valuation.map_sub_swap]
  · have hxNImpl : w x = N := by rw [← hm, max_eq_left h]
    exact ⟨hxNImpl, key x y hxNImpl hy hb⟩

theorem leAntisymmSupLeEq_11 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  · apply Finset.sup_le
    intro i _
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 1)

theorem leSupMemUnivEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hem : ¬ firstPairValuationRatio w c < 1) (symbolInProof_4 : firstPairValuationRatio w (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio w c < 1) :
    ∀ k, w (c k) = maxCoordinateValuation w c := by
  have hle : ∀ k, w (c k) ≤ maxCoordinateValuation w c := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hN : maxCoordinateValuation w c ≠ 0 := ne_of_gt (lt_of_lt_of_le
    (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) (hle 0))
  have inlInr : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hN
  have hbe : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    rwa [div_lt_iff₀ (pow_pos inlInr 8), one_mul] at h
  have h01Impl : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := by
    refine le_antisymm (max_le (hle 0) (hle 1)) ?_
    have h := not_lt.mp hem
    unfold firstPairValuationRatio at h
    rwa [le_div_iff₀ inlInr, one_mul] at h
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have h := symbolInProof_4
    unfold firstPairValuationRatio at h
    rw [leAntisymmSupLeEq_11, div_eq_one_iff_eq hN] at h
    exact h
  have hSubEqMvPolynomial : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
      unfold eighthPowerDifference
      linear_combination (-1 : F) * hs.eq
    rw [e]
    exact hbe
  obtain ⟨h0, h1⟩ := keyHbEq w (c 0) (c 1) _ (hle 0) (hle 1) h01Impl hbe
  obtain ⟨h2, h3⟩ := keyHbEq w (c 2) (c 3) _ (hle 2) (hle 3) h23 hSubEqMvPolynomial
  intro k
  fin_cases k
  exacts [h0, h1, h2, h3]

theorem unfoldMatrixEq_11 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove, Fin.lt_def]
  ring

theorem powIdentity_1095 {F : Type} [Field F] (w : Valuation F Γ) (u v : F)
    (N e m X : Γ) (hN : N ≠ 0) (hX : X ≠ 0) (hu : w u = m * N ^ 3) (hvImpl : w v = X * N ^ 6)
    (hme : m < e) (hem : e * m ≤ X) : w (u ^ 2 + v) = X * N ^ 6 := by
  have hm2Impl : m ^ 2 < X := by
    rcases eq_or_ne m 0 with h0 | h0
    · rw [h0, pow_two, mul_zero]
      exact zero_lt_iff.mpr hX
    · calc m ^ 2 = m * m := pow_two m
        _ < e * m := mul_lt_mul_of_pos_right hme (zero_lt_iff.mpr h0)
        _ ≤ X := hem
  have hlt : w (u ^ 2) < w v := by
    rw [map_pow, hu, hvImpl, mul_pow, ← pow_mul]
    exact mul_lt_mul_of_pos_right hm2Impl (pow_pos (zero_lt_iff.mpr hN) _)
  rw [Valuation.map_add_eq_of_lt_right w hlt, hvImpl]

theorem powEqX_5 (N X : Γ) (hN : N ≠ 0) : N * (X * N ^ 6 / N ^ 7) = X := by
  rw [mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN), show N ^ 7 = N ^ 6 * N from pow_succ N 6]
  ac_rfl

theorem powIdentity_479 (N : Γ) : N ^ 6 = N * N * N ^ 2 * N ^ 2 := by
  rw [show (6 : ℕ) = 1 + 1 + 2 + 2 from rfl, pow_add, pow_add, pow_add, pow_one]

theorem nonnegativeLtPow_4 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAC : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → (∀ k, w (c k) = maxCoordinateValuation w c) → eighthPowerGapRatio w c < 1 →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 0) ^ 2 ≤
        max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2))
    (hAD : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) = w (c 1) → w (c 2) = maxCoordinateValuation w c →
      w (c 3) = maxCoordinateValuation w c → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 → firstWronskianRatio D w c ≤ firstPairValuationRatio w c * maxWronskianRatio D w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2) ^ 2 ≤
        max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2))
    (hMulLeExp_5 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c → w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hem : ¬ firstPairValuationRatio w c < 1)
    (hR : firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ eighthPowerGapRatio w c < 1 ∧ pairedWronskianRatio D w c < maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c < maxWronskianRatio D w c)
    (hz : maxNonnegative_3 D w δ c = X ^ 2)
    (hd : ¬ maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ c ≤ w 2 * X) :
    (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := by
  have hallImpl := leSupMemUnivEq_5 D w c hs hem hR.1 hR.2.1
  have hN : maxCoordinateValuation w c ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hN2 : 0 < maxCoordinateValuation w c ^ 2 := pow_pos (zero_lt_iff.mpr hN) 2
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := by
    unfold firstPairValuationRatio
    rw [hallImpl 0, hallImpl 1, max_self, div_self hN]
  have hPowIdentity_173 : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 := by
    rw [hUnfoldIdentity_7, one_pow]
    exact hR.2.1
  have hz' := hz
  unfold maxNonnegative_3 at hz'
  rw [if_pos hPowIdentity_173] at hz'
  have hA2 : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hP2 : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← hz']
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hE2Impl : w (equivPermLam_2 D δ c) ^ 2 ≤ X ^ 2 := by
    rw [← hz']
    exact le_max_right _ _
  have algebraMapInProof_156 : (w 2 * maxWronskianRatio D w c ^ 2) ^ 2 < X ^ 2 := by
    have h := not_le.mp hd
    rwa [hz, hUnfoldIdentity_7, one_mul] at h
  have bound : ∀ t : Γ,
      t ≤ max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * maxWronskianRatio D w c ^ 2) ^ 2) → t ≤ X ^ 2 :=
    fun t ht => ht.trans (max_le (max_le hE2Impl hP2) algebraMapInProof_156.le)
  have mulBoundInProof_93 : ∀ a b : Γ, a ^ 2 ≤ b ^ 2 → a ≤ b := fun a b h =>
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp h
  by_contra hlt
  have hX' : pairedWronskianRatio D w c * maxWronskianRatio D w c = X := le_antisymm (mulBoundInProof_93 _ _ hA2) (mulBoundInProof_93 _ _ (not_lt.mp hlt))
  have hMaxEqBy_51 : max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have h := hR.2.2.1
    unfold pairedWronskianRatio at h
    exact (div_lt_iff₀ hN2).mp h
  have hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c := by
    rw [hUnfoldIdentity_7, one_mul]
    unfold firstWronskianRatio
    exact (div_lt_iff₀ hN2).mpr (lt_of_le_of_lt (le_max_left _ _) hMaxEqBy_51)
  have h23 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := lt_of_le_of_lt (le_max_right _ _) hMaxEqBy_51
  have h13 := (hMulLeExp_5 c hs (hallImpl 2) (hallImpl 3) hpn h23).1 (le_of_eq ((hallImpl 0).trans (hallImpl 1).symm))
  have finsuppSingle_53 : w 2 * X < X := by
    simpa using mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hX)
  have hmn : ∀ k, scaledMinorValuationRatio D w δ c k < maxWronskianRatio D w c := fun k =>
    lt_of_le_of_lt (Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ k)) hR.2.2.2
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) = scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 := fun k => by
    unfold scaledMinorValuationRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hN)]
  rcases le_total (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with hle | hle
  ·
    have hQ : w (coordinateWronskian D c 2 3) = pairedWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold pairedWronskianRatio
      rw [max_eq_right hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hm0 : maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 0 ≤ X := mulBoundInProof_93 _ _ (bound _ (hAC c hs hallImpl hR.2.1 h13))
    have hvImpl : w (c 1 * c 2 * coordinateWronskian D c 1 3 * coordinateWronskian D c 2 3) = X * maxCoordinateValuation w c ^ 6 := by
      simp only [map_mul]
      rw [hallImpl 1, hallImpl 2, h13, hQ, ← hX', powIdentity_479]
      ac_rfl
    have hsum := powIdentity_1095 w _ _ _ _ _ _ hN hX (hmi 0) hvImpl (hmn 0) hm0
    have hnuImpl : derivativeInProof_2 D w δ c = X := by
      unfold derivativeInProof_2
      rw [if_pos (hallImpl 0)]
      unfold equivPerm_6
      rw [map_div₀, map_pow, hsum, hallImpl 0]
      exact powEqX_5 _ _ hN
    have hle' : derivativeInProof_2 D w δ (equivPermLam 0 c) ≤ univSup_4 D w δ c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ 0)
    have hk : equivPermLam 0 c = c := rfl
    rw [hk, hnuImpl] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans algebraMapInProof_177) finsuppSingle_53)
  ·
    have hP : w (coordinateWronskian D c 0 1) = pairedWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold pairedWronskianRatio
      rw [max_eq_left hle, div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    have hD := hAD c hs ((hallImpl 0).trans (hallImpl 1).symm) (hallImpl 2) (hallImpl 3) hPowIdentity_173 hpn.le h13
    rw [hUnfoldIdentity_7, one_mul] at hD
    have hm2Impl : maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 ≤ X := mulBoundInProof_93 _ _ (bound _ hD)
    have hA0Impl : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := leAntisymmSupLeEq_11 w c
    have h31 : coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 := by
      unfold coordinateWronskian
      ring
    have hvImpl : w (existsFrameFlat c 1 * existsFrameFlat c 2 * coordinateWronskian D (existsFrameFlat c) 1 3 * coordinateWronskian D (existsFrameFlat c) 2 3) =
        X * maxCoordinateValuation w c ^ 6 := by
      show w (c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1) = X * maxCoordinateValuation w c ^ 6
      simp only [map_mul]
      rw [h31, Valuation.map_neg, hallImpl 3, hallImpl 0, h13, hP, ← hX', powIdentity_479]
      ac_rfl
    have hsum := powIdentity_1095 w _ _ _ _ _ _ hN hX (hmi 2) hvImpl (hmn 2) hm2Impl
    have hnuImpl : derivativeInProof_2 D w δ (existsFrameFlat c) = X := by
      unfold derivativeInProof_2
      rw [if_pos (show w (existsFrameFlat c 0) = maxCoordinateValuation w (existsFrameFlat c) from by rw [hA0Impl]; exact hallImpl 2)]
      unfold equivPerm_6
      rw [unfoldMatrixEq_11, hA0Impl, map_div₀, map_pow, hsum,
        show existsFrameFlat c 0 = c 2 from rfl, hallImpl 2]
      exact powEqX_5 _ _ hN
    have hle' : derivativeInProof_2 D w δ (equivPermLam 2 c) ≤ univSup_4 D w δ c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ 2)
    have hk : equivPermLam 2 c = existsFrameFlat c := rfl
    rw [hk, hnuImpl] at hle'
    exact lt_irrefl _ (lt_of_le_of_lt (hle'.trans algebraMapInProof_177) finsuppSingle_53)

theorem leSupMemUnivEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hlt0 : w (c 0) < maxCoordinateValuation w c) (hlt1 : w (c 1) < maxCoordinateValuation w c) :
    w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : maxCoordinateValuation w c = w (c i) := hi
  have hbe : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt ?_ ?_) <;> rw [map_pow]
    · exact pow_lt_pow_left₀ hlt0 zero_le (by norm_num)
    · exact pow_lt_pow_left₀ hlt1 zero_le (by norm_num)
  have h23 : w (c 2) = maxCoordinateValuation w c ∨ w (c 3) = maxCoordinateValuation w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hlt0)
    · exact absurd hi' (ne_of_gt hlt1)
    · exact Or.inl hi'.symm
    · exact Or.inr hi'.symm
  rcases h23 with h | h
  · refine ⟨h, ?_⟩
    by_contra hNeInProof
    have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 3) hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h⟩
    by_contra hNeInProof
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, h]
      exact pow_lt_pow_left₀ (lt_of_le_of_ne (hle 2) hNeInProof) zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w hl, map_pow, h] at hbe
    exact lt_irrefl _ hbe

theorem nonnegativeLtPow {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hAD : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) = w (c 1) → w (c 2) = maxCoordinateValuation w c →
      w (c 3) = maxCoordinateValuation w c → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 → firstWronskianRatio D w c ≤ firstPairValuationRatio w c * maxWronskianRatio D w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2) ^ 2 ≤
        max (max (w (equivPermLam_2 D δ c) ^ 2) (weightedWronskianRatio D w c)) ((w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2))
    (hMulLeExp_5 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c → w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤ max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c))
    (pointInProof_17 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) < maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 → ∀ X : Γ, derivativeInProof_2 D w δ c ≤ w 2 * X →
      firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 2 ^ 2)
        (eighthPowerGapRatio w c * (w (c 0) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio w c < 1)
    (hR : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c ∧ scaledMinorValuationRatio D w δ c 2 < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (h01Impl : w (c 0) = w (c 1))
    (hz : maxNonnegative_3 D w δ c = X ^ 2)
    (hd : ¬ maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ c ≤ w 2 * X) :
    (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := by
  have hc0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have inlInr : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (zero_lt_iff.mpr hc0) (hle 0)
  have hm : w (c 0) / maxCoordinateValuation w c = firstPairValuationRatio w c := by
    show w (c 0) / maxCoordinateValuation w c = max (w (c 0)) (w (c 1)) / maxCoordinateValuation w c
    rw [← h01Impl, max_self]
  have hw0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c := by rw [← hm, div_mul_cancel₀ _ inlInr.ne']
  have hm0 : 0 < firstPairValuationRatio w c := by rw [← hm]; exact div_pos (zero_lt_iff.mpr hc0) inlInr
  have hlt0 : w (c 0) < maxCoordinateValuation w c := by rw [hw0]; exact mul_lt_of_lt_one_left inlInr hem
  have hlt1 : w (c 1) < maxCoordinateValuation w c := h01Impl ▸ hlt0
  obtain ⟨hc2Impl, hc3⟩ := leSupMemUnivEq_4 w c hs hlt0 hlt1
  have hnb : eighthPowerGapRatio w c ≤ firstPairValuationRatio w c ^ 8 := by
    show w (c 0 ^ 8 - c 1 ^ 8) / maxCoordinateValuation w c ^ 8 ≤ _
    rw [div_le_iff₀ (pow_pos inlInr 8), ← mul_pow, ← hw0]
    refine le_trans (Valuation.map_sub w _ _) (max_le ?_ ?_) <;> rw [map_pow]
    rw [h01Impl]
  have he0 : 0 < maxWronskianRatio D w c := zero_lt_iff.mpr fun h => by
    have := hR.1
    rw [h, mul_zero] at this
    exact not_lt_zero this
  have h4 : w 4 ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    exact mul_le_one' h2.le h2.le
  have realInProof_44 : firstPairValuationRatio w c ^ 6 ≤ 1 := pow_le_one₀ zero_le hem.le
  have hF := hAF c hs hc2Impl hc3
  have hmax : max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c) < maxWronskianRatio D w c := by
    refine max_lt ?_ ?_
    · calc firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c ≤ firstWronskianRatio D w c := mul_le_of_le_one_left zero_le realInProof_44
        _ < firstPairValuationRatio w c * maxWronskianRatio D w c := hR.1
        _ < maxWronskianRatio D w c := mul_lt_of_lt_one_left he0 hem
    · rw [div_lt_iff₀ hm0]
      calc eighthPowerGapRatio w c * maxWronskianRatio D w c ≤ firstPairValuationRatio w c ^ 8 * maxWronskianRatio D w c := mul_le_mul_of_nonneg_right hnb zero_le
        _ = firstPairValuationRatio w c ^ 7 * (maxWronskianRatio D w c * firstPairValuationRatio w c) := by rw [pow_succ]; ac_rfl
        _ < maxWronskianRatio D w c * firstPairValuationRatio w c :=
          mul_lt_of_lt_one_left (mul_pos he0 hm0) (pow_lt_one₀ zero_le hem (by norm_num))
  have h23 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [← div_lt_iff₀ (pow_pos inlInr 2)]
    exact lt_of_le_of_lt hF hmax
  have hla := (hMulLeExp_5 c hs hc2Impl hc3 hR.1 h23).1 h01Impl.le
  have hClosedBallMembership : 0 < X := zero_lt_iff.mpr hX
  have hpos : weightedWronskianRatio D w c ≤ X ^ 2 := by
    rw [← hz]; unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
  have algebraMapInProof_156 : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.mp hd
  have eqnsInProof_3 : eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2 ≤ X * firstPairValuationRatio w c ^ 6 := by
    rcases eq_or_ne (eighthPowerGapRatio w c) 0 with hb | hb
    · rw [hb, zero_mul]; exact zero_le
    have hMaxIdentity_18 : 0 < firstPairValuationRatio w c ^ 4 * max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) :=
      mul_pos (pow_pos hm0 4) (lt_of_lt_of_le (zero_lt_iff.mpr hb) (le_max_left _ _))
    have hAevalEqZero : firstPairValuationRatio w c ^ 4 * max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) ≤ firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8 :=
      mul_le_mul_of_nonneg_left (max_le hnb (mul_le_of_le_one_left zero_le h4)) zero_le
    have h1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤ X ^ 2 * (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) := by
      have h := hpos
      unfold weightedWronskianRatio at h
      rw [div_le_iff₀ hMaxIdentity_18] at h
      exact h.trans (mul_le_mul_of_nonneg_left hAevalEqZero zero_le)
    have h3 : (eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2) ^ 2 ≤ (X * firstPairValuationRatio w c ^ 6) ^ 2 := by
      calc (eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2) ^ 2 = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 := by
            simp only [mul_pow, ← pow_mul]; ac_rfl
        _ ≤ X ^ 2 * (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) := h1
        _ = (X * firstPairValuationRatio w c ^ 6) ^ 2 := by simp only [mul_pow, ← pow_mul, ← pow_add]
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h3
  have extInProof_17 : firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 ≤ X := by
    rcases lt_or_eq_of_le hnb with hb | hb
    · have h := hAD c hs h01Impl hc2Impl hc3 hb hR.1.le hla
      have hE : w (equivPermLam_2 D δ c) ^ 2 ≤ X ^ 2 := by
        rw [← hz]; unfold maxNonnegative_3; rw [if_pos hb]; exact le_max_right _ _
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le
        (h.trans (max_le (max_le hE hpos) algebraMapInProof_156.le))
    · have h1 : (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 * firstPairValuationRatio w c ^ 6 ≤ X * firstPairValuationRatio w c ^ 6 := by
        calc (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 * firstPairValuationRatio w c ^ 6 = eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2 := by
              rw [hb, mul_pow, mul_right_comm, ← pow_add]
          _ ≤ X * firstPairValuationRatio w c ^ 6 := eqnsInProof_3
      have h2' := le_of_mul_le_mul_right h1 (pow_pos hm0 6)
      calc firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 ≤ firstPairValuationRatio w c * maxWronskianRatio D w c * (firstPairValuationRatio w c * maxWronskianRatio D w c) :=
            mul_le_mul_of_nonneg_left hR.2.le zero_le
        _ = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 := (sq _).symm
        _ ≤ X := h2'
  have hM2 : scaledMinorValuationRatio D w δ c 2 ^ 2 < X := by
    rcases eq_or_ne (scaledMinorValuationRatio D w δ c 2) 0 with h0 | h0
    · rw [h0, sq, mul_zero]; exact hClosedBallMembership
    · calc scaledMinorValuationRatio D w δ c 2 ^ 2 = scaledMinorValuationRatio D w δ c 2 * scaledMinorValuationRatio D w δ c 2 := sq _
        _ < firstPairValuationRatio w c * maxWronskianRatio D w c * scaledMinorValuationRatio D w δ c 2 :=
          mul_lt_mul_of_pos_right hR.2 (zero_lt_iff.mpr h0)
        _ ≤ X := extInProof_17
  have hnuImpl : derivativeInProof_2 D w δ c ≤ w 2 * X := by
    refine le_trans ?_ algebraMapInProof_177
    have h := Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ 0)
    have hk : equivPermLam 0 c = c := by simp [equivPermLam]
    simp only [hk] at h
    exact h
  have hG := pointInProof_17 c hs hlt0 hc2Impl hc3 hla X hnuImpl
  rw [hm] at hG
  have hdimLe_2 : firstWronskianRatio D w c * maxWronskianRatio D w c < X := by
    refine lt_of_le_of_lt hG (max_lt (mul_lt_of_lt_one_left hClosedBallMembership h2) (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le)) hM2
    · have h1 : eighthPowerGapRatio w c * firstPairValuationRatio w c * maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 6 ≤ firstPairValuationRatio w c ^ 7 * X * firstPairValuationRatio w c ^ 6 := by
        calc eighthPowerGapRatio w c * firstPairValuationRatio w c * maxWronskianRatio D w c ^ 2 * firstPairValuationRatio w c ^ 6
            = firstPairValuationRatio w c ^ 7 * (eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2) := by rw [pow_succ' (firstPairValuationRatio w c) 6]; ac_rfl
          _ ≤ firstPairValuationRatio w c ^ 7 * (X * firstPairValuationRatio w c ^ 6) := mul_le_mul_of_nonneg_left eqnsInProof_3 zero_le
          _ = firstPairValuationRatio w c ^ 7 * X * firstPairValuationRatio w c ^ 6 := (mul_assoc _ _ _).symm
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 (pow_pos hm0 6))
        (mul_lt_of_lt_one_left hClosedBallMembership (pow_lt_one₀ zero_le hem (by norm_num)))
  have hPowEqBy_613 : w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 * maxWronskianRatio D w c < X := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hF zero_le) ?_
    rcases max_choice (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c) with h | h <;>
      rw [h]
    · rw [mul_assoc]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le realInProof_44) hdimLe_2
    · have h1 : eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c * maxWronskianRatio D w c * firstPairValuationRatio w c ≤
          X * firstPairValuationRatio w c ^ 5 * firstPairValuationRatio w c := by
        calc eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c * maxWronskianRatio D w c * firstPairValuationRatio w c = eighthPowerGapRatio w c * maxWronskianRatio D w c ^ 2 := by
              rw [mul_right_comm, div_mul_cancel₀ _ hm0.ne', sq, mul_assoc]
          _ ≤ X * firstPairValuationRatio w c ^ 6 := eqnsInProof_3
          _ = X * firstPairValuationRatio w c ^ 5 * firstPairValuationRatio w c := by rw [mul_assoc, ← pow_succ]
      exact lt_of_le_of_lt (le_of_mul_le_mul_right h1 hm0)
        (mul_lt_of_lt_one_right hClosedBallMembership (pow_lt_one₀ zero_le hem (by norm_num)))
  have hnn : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
    show max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) / maxCoordinateValuation w c ^ 2 * maxWronskianRatio D w c < X
    rcases max_choice (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with h | h <;> rw [h]
    · exact hdimLe_2
    · exact hPowEqBy_613
  exact pow_lt_pow_left₀ hnn zero_le two_ne_zero

theorem mulLtX_2 {a b X : Γ} (ha : a < 1) (hb : b ≤ X) (hX : X ≠ 0) :
    a * b < X := by
  rcases eq_or_ne b 0 with rfl | hb0Impl
  · rw [mul_zero]; exact zero_lt_iff.mpr hX
  · exact lt_of_lt_of_le (mul_lt_of_lt_one_left (zero_lt_iff.mpr hb0Impl) ha) hb

theorem powEqMax_4 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [w.map_sub_eq_of_lt_right (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [w.map_sub_eq_of_lt_left (by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

theorem powLtX {m r e X : Γ} (hm : m < 1) (hr : r ≤ m) (hX : (m * e) ^ 2 ≤ X)
    (hClosedBallMembership : X ≠ 0) : m ^ 8 * r * e ^ 2 < X := by
  have h : m ^ 8 * r * e ^ 2 ≤ m ^ 7 * (m * e) ^ 2 := by
    calc m ^ 8 * r * e ^ 2 ≤ m ^ 8 * m * e ^ 2 := mul_le_mul_left (mul_le_mul_right hr _) _
      _ = m ^ 7 * (m * e) ^ 2 := by
        rw [mul_pow, sq m, (pow_succ m 7 : m ^ 8 = m ^ 7 * m)]
        simp only [mul_comm, mul_assoc, mul_left_comm]
  exact lt_of_le_of_lt h (mulLtX_2 (pow_lt_one₀ zero_le hm (by norm_num)) hX hClosedBallMembership)

theorem nonnegativeLtPow_2 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F)
    (hMulLeExp_5 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c → w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 →
      (w (c 0) ≤ w (c 1) → w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) ∧
      (w (c 1) ≤ w (c 0) → w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2))
    (hAF : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤ max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (eighthPowerGapRatio w c * maxWronskianRatio D w c / firstPairValuationRatio w c))
    (pointInProof_17 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 0) < maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 → ∀ X : Γ, derivativeInProof_2 D w δ c ≤ w 2 * X →
      firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 0) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 2 ^ 2)
        (eighthPowerGapRatio w c * (w (c 0) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)))
    (hComputableGt_2 : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 1) < maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      w (coordinateWronskian D c 0 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 → ∀ X : Γ, derivativeInProof_2 D w δ (equivPermLam 1 c) ≤ w 2 * X →
      firstWronskianRatio D w c * maxWronskianRatio D w c ≤ max (w 2 * X) (max ((w (c 1) / maxCoordinateValuation w c) ^ 7 * scaledMinorValuationRatio D w δ c 3 ^ 2)
        (eighthPowerGapRatio w c * (w (c 1) / maxCoordinateValuation w c) * maxWronskianRatio D w c ^ 2)))
    (hAI : ∀ c : Fin 4 → F, SubMatrixRelEqCases D c → w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c →
      scaledMinorValuationRatio D w δ c 3 ≤ max (scaledMinorValuationRatio D w δ c 2) (firstWronskianRatio D w c))
    (h2 : w 2 < 1) (X : Γ) (hX : X ≠ 0) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hem : firstPairValuationRatio w c < 1)
    (hR : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c ∧ scaledMinorValuationRatio D w δ c 2 < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (h01Impl : w (c 0) ≠ w (c 1))
    (hz : maxNonnegative_3 D w δ c = X ^ 2)
    (hd : ¬ maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ c ≤ w 2 * X) :
    (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2 := by
  obtain ⟨hpn, hPowEqRpowLeRpow⟩ := hR
  have hNeInProof : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have hN : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (zero_lt_iff.mpr (hNeInProof 0)) (hle 0)
  have symbolInProof_4 : max (w (c 0)) (w (c 1)) / maxCoordinateValuation w c < 1 := hem
  have hM : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := (div_lt_one₀ hN).mp symbolInProof_4
  have hLtOfLeOfLtIdentity_2 : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_left _ _) hM
  have hLogEqBy_13 : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_right _ _) hM
  have hsub : c 3 ^ 8 - c 2 ^ 8 = c 1 ^ 8 - c 0 ^ 8 := by linear_combination hs.eq
  have finsuppSingle_53 : w (c 1 ^ 8 - c 0 ^ 8) < maxCoordinateValuation w c ^ 8 :=
    w.map_sub_lt (by rw [map_pow]; exact pow_lt_pow_left₀ hLogEqBy_13 zero_le (by norm_num))
      (by rw [map_pow]; exact pow_lt_pow_left₀ hLtOfLeOfLtIdentity_2 zero_le (by norm_num))
  have hA : w (c 2) = maxCoordinateValuation w c → w (c 3) = maxCoordinateValuation w c := by
    intro he
    by_contra h3
    have h3Impl : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 3) h3
    have hvImpl : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_right (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ h3Impl zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hvImpl
    exact absurd hvImpl (ne_of_lt finsuppSingle_53)
  have hB : w (c 3) = maxCoordinateValuation w c → w (c 2) = maxCoordinateValuation w c := by
    intro he
    by_contra h2'
    have hPowEqH2 : w (c 2) < maxCoordinateValuation w c := lt_of_le_of_ne (hle 2) h2'
    have hvImpl : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [w.map_sub_eq_of_lt_left (by
        rw [map_pow, map_pow, he]; exact pow_lt_pow_left₀ hPowEqH2 zero_le (by norm_num)),
        map_pow, he]
    rw [hsub] at hvImpl
    exact absurd hvImpl (ne_of_lt finsuppSingle_53)
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun i => w (c i))
  have hi' : maxCoordinateValuation w c = w (c i) := hi
  obtain ⟨h2InProof_5, proofInProof⟩ : w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
    fin_cases i
    · exact absurd hi' (ne_of_gt hLtOfLeOfLtIdentity_2)
    · exact absurd hi' (ne_of_gt hLogEqBy_13)
    · exact ⟨hi'.symm, hA hi'.symm⟩
    · exact ⟨hB hi'.symm, hi'.symm⟩
  have hbe : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := powEqMax_4 w _ _ h01Impl
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio; rw [hbe, div_pow]
  have hE : firstPairValuationRatio w c * maxWronskianRatio D w c ≠ 0 := (lt_of_le_of_lt zero_le hpn).ne'
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := left_ne_zero_of_mul hE
  have hValueNeZero_27 : maxWronskianRatio D w c ≠ 0 := right_ne_zero_of_mul hE
  have hUnfoldIdentity_7 : firstPairValuationRatio w c ≤ 1 := hem.le
  have hOneBound_37 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mulLtX_2 h2 h2.le one_ne_zero
  have hpos : weightedWronskianRatio D w c = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 := by
    have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = firstPairValuationRatio w c ^ 8 := by
      rw [hnb]; exact max_eq_left (mul_le_of_le_one_left zero_le hOneBound_37.le)
    unfold weightedWronskianRatio
    rw [hmax, hnb, div_eq_iff (mul_ne_zero (pow_ne_zero _ hEmNeZero) (pow_ne_zero _ hEmNeZero)),
      mul_pow, ← pow_mul, ← pow_add, mul_comm (firstPairValuationRatio w c ^ 4) (maxWronskianRatio D w c ^ 4), mul_assoc,
      ← pow_add]
  have hXE : (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 ≤ X := by
    refine le_of_not_gt fun hlt => ?_
    have h1 : X ^ 2 < ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 := pow_lt_pow_left₀ hlt zero_le two_ne_zero
    have h2' : weightedWronskianRatio D w c ≤ X ^ 2 := by
      rw [← hz]; unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
    rw [hpos, (pow_mul _ 2 2 : (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 = _)] at h2'
    exact absurd h2' (not_le.mpr h1)
  have hSymbol_7 : w (coordinateWronskian D c 2 3) / maxCoordinateValuation w c ^ 2 ≤
      max (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) := by
    have h := hAF c hs h2InProof_5 proofInProof
    rwa [hnb, (pow_succ (firstPairValuationRatio w c) 7 : firstPairValuationRatio w c ^ 8 = firstPairValuationRatio w c ^ 7 * firstPairValuationRatio w c), mul_right_comm,
      mul_div_cancel_right₀ _ hEmNeZero] at h
  have hPowEqBy_460 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have hN2 : 0 < maxCoordinateValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN.ne')
    refine (div_lt_iff₀ hN2).mp (lt_of_le_of_lt hSymbol_7 (max_lt ?_ ?_))
    · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hUnfoldIdentity_7))
        (lt_of_lt_of_le hpn (mul_le_of_le_one_left zero_le hUnfoldIdentity_7))
    · exact mulLtX_2 (pow_lt_one₀ zero_le hem (by norm_num)) le_rfl hValueNeZero_27
  have hr0 : w (c 0) / maxCoordinateValuation w c ≤ firstPairValuationRatio w c := by
    unfold firstPairValuationRatio
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_left (w (c 0)) (w (c 1))) (maxCoordinateValuation w c)⁻¹
  have hr1 : w (c 1) / maxCoordinateValuation w c ≤ firstPairValuationRatio w c := by
    unfold firstPairValuationRatio
    simpa only [div_eq_mul_inv] using
      mul_le_mul_left (le_max_right (w (c 0)) (w (c 1))) (maxCoordinateValuation w c)⁻¹
  have hDerivativeIdentity_23 : ∀ k, derivativeInProof_2 D w δ (equivPermLam k c) ≤ w 2 * X := fun k =>
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k c)) (Finset.mem_univ k)) algebraMapInProof_177
  have coefficientNormInProof : w 2 * X < X := mulLtX_2 h2 le_rfl hX
  have hMulEqBy_97 : firstWronskianRatio D w c * maxWronskianRatio D w c < X := by
    rcases lt_or_gt_of_ne h01Impl with h | h
    · have hla := (hMulLeExp_5 c hs h2InProof_5 proofInProof hpn hPowEqBy_460).1 h.le
      refine lt_of_le_of_lt (pointInProof_17 c hs hLtOfLeOfLtIdentity_2 h2InProof_5 proofInProof hla X (hDerivativeIdentity_23 0)) (max_lt coefficientNormInProof (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr0 hUnfoldIdentity_7)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hPowEqRpowLeRpow zero_le two_ne_zero) hXE)
      · rw [hnb]; exact powLtX hem hr0 hXE hX
    · have hla := (hMulLeExp_5 c hs h2InProof_5 proofInProof hpn hPowEqBy_460).2 h.le
      have hMBound : scaledMinorValuationRatio D w δ c 3 < firstPairValuationRatio w c * maxWronskianRatio D w c :=
        lt_of_le_of_lt (hAI c hs h2InProof_5 proofInProof) (max_lt hPowEqRpowLeRpow hpn)
      refine lt_of_le_of_lt (hComputableGt_2 c hs hLogEqBy_13 h2InProof_5 proofInProof hla X (hDerivativeIdentity_23 1)) (max_lt coefficientNormInProof (max_lt ?_ ?_))
      · exact lt_of_le_of_lt
          (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (le_trans hr1 hUnfoldIdentity_7)))
          (lt_of_lt_of_le (pow_lt_pow_left₀ hMBound zero_le two_ne_zero) hXE)
      · rw [hnb]; exact powLtX hem hr1 hXE hX
  have hNonnegativeEqBy_2 : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
    unfold pairedWronskianRatio
    rcases max_choice (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with h | h <;> rw [h]
    · exact hMulEqBy_97
    · refine lt_of_le_of_lt (mul_le_mul_left hSymbol_7 _) ?_
      rcases max_choice (firstPairValuationRatio w c ^ 6 * firstWronskianRatio D w c) (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) with h' | h' <;>
        rw [h']
      · rw [mul_assoc]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hUnfoldIdentity_7)) hMulEqBy_97
      · have he : firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxWronskianRatio D w c =
            firstPairValuationRatio w c ^ 5 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 := by
          rw [mul_pow, sq (maxWronskianRatio D w c), (pow_add (firstPairValuationRatio w c) 5 2 : firstPairValuationRatio w c ^ 7 = _)]
          simp only [mul_comm, mul_assoc, mul_left_comm]
        rw [he]
        exact mulLtX_2 (pow_lt_one₀ zero_le hem (by norm_num)) hXE hX
  exact pow_lt_pow_left₀ hNonnegativeEqBy_2 zero_le two_ne_zero

end nonnegativeLtPow_3

theorem nonnegativeLtPow_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X) :
    (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hX : X ≠ 0 := ht.1.1
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  by_cases hd : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤
      (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · rw [nonnegativeIdentity_13 D S.finsuppStrictBound S.δ0 _ hd] at hN
    exact powStrictBound_125 hSmallIdentity_2 hX hN
  ·
    have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have aevalElim_16 : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) :=
      (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hSmallIdentity_2 S.subgroupEquivIdentity hζ hs (i, s)).1
    have algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X := by
      unfold maxNonnegativeNonnegative at hN
      rwa [if_neg hd] at hN
    have hIntegrableGtMul_2 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.symbolLeMax_4 D S.finsuppStrictBound S.δ0 arithmeticAllDegreesForm hSmallIdentity_2 S.subgroupEquivIdentity
    have hAB := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.maxBound_175 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity
    have hAC := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powLeMax_69 D S.finsuppStrictBound S.δ0 hIntegrableGtMul_2 hAB hSmallIdentity_2 S.subgroupEquivIdentity
    have hAD := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powLeMax_24 D S.finsuppStrictBound S.δ0 hIntegrableGtMul_2 hAB hSmallIdentity_2 S.subgroupEquivIdentity
    have hMulLeExp_5 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powIdentity_930 D S.finsuppStrictBound
    have hAF := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.powLeMax_64 D S.finsuppStrictBound
    have pointInProof_17 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.mulLeMax_23 D S.finsuppStrictBound S.δ0
    have hComputableGt_2 := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.mulLeMax_14 D S.finsuppStrictBound S.δ0
    have hAI := Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.maxBound_64 D S.finsuppStrictBound S.δ0 arithmeticAllDegreesForm hSmallIdentity_2 S.subgroupEquivIdentity
    by_cases hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1
    · have hR' := hR
      rw [ToMultisetCondition, if_pos hem] at hR'
      by_cases h01Impl : S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s) 0) = S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s) 1)
      · exact Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.nonnegativeLtPow D S.finsuppStrictBound S.δ0 hAD hMulLeExp_5 hAF pointInProof_17 hSmallIdentity_2 X hX _ aevalElim_16 hem hR' h01Impl
          h2 hd algebraMapInProof_177
      · exact Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.nonnegativeLtPow_2 D S.finsuppStrictBound S.δ0 hMulLeExp_5 hAF pointInProof_17 hComputableGt_2 hAI hSmallIdentity_2 X hX _ aevalElim_16 hem hR'
          h01Impl h2 hd algebraMapInProof_177
    · have hR' := hR
      rw [ToMultisetCondition, if_neg hem] at hR'
      exact Arithmetic.FourTermEighthPowers.submoduleInProof_378.nonnegativeLtPow_3.nonnegativeLtPow_4 D S.finsuppStrictBound S.δ0 hAC hAD hMulLeExp_5 hSmallIdentity_2 X hX _ aevalElim_16 hem hR' h2 hd algebraMapInProof_177

theorem maxIdentity_154 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  simp [maxCoordinateValuation, Fin.univ_succ, max_assoc]

theorem maxIdentityMaxCommEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_154, maxIdentity_154]
  exact max_comm _ _

theorem ltTrichotomyMapPowEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  rcases lt_trichotomy (w x) (w y) with hl | he | hl
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow,
      max_eq_right hl.le] at h
    exact absurd h (lt_irrefl _)
  · exact he
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, max_eq_left hl.le] at h
    exact absurd h (lt_irrefl _)

theorem powStrictBound_131 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : SubMatrixRelEqCases D b)
    (hn : eighthPowerGapRatio w b ≠ smallerPairValuationRatio w b ^ 8) (s : Bool) : eighthPowerGapRatio w (resultantIffRoots s b) < firstPairValuationRatio w (resultantIffRoots s b) ^ 8 := by
  have hPowEqLtOfLeOfNe : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
  have hn0Impl : maxCoordinateValuation w b ≠ 0 := by
    have : w (b 0) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 0)
    intro h; apply this; apply le_antisymm _ zero_le
    rw [← h, maxIdentity_154]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hpos : 0 < maxCoordinateValuation w b ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn0Impl)
  have hle : eighthPowerGapRatio w b ≤ smallerPairValuationRatio w b ^ 8 := by
    unfold eighthPowerGapRatio smallerPairValuationRatio; rw [div_pow, div_le_div_iff_of_pos_right hpos]
    have h01Impl : w (eighthPowerDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    have h23 : w (eighthPowerDifference b) ≤ max (w (b 2)) (w (b 3)) ^ 8 := by
      rw [hPowEqLtOfLeOfNe]; refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
    rcases min_cases (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) with ⟨h, -⟩ | ⟨h, -⟩ <;>
      rw [h] <;> assumption
  have hlt : eighthPowerGapRatio w b < smallerPairValuationRatio w b ^ 8 := lt_of_le_of_ne hle hn
  have hp : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hn0Impl
  have hValueIdentity : smallerPairValuationRatio w b ≤ firstPairValuationRatio w b := by
    unfold smallerPairValuationRatio firstPairValuationRatio; exact (div_le_div_iff_of_pos_right hp).mpr (min_le_left _ _)
  have hPowEqMulLeOne : smallerPairValuationRatio w b ≤ firstPairValuationRatio w (existsFrameFlat b) := by
    unfold smallerPairValuationRatio firstPairValuationRatio; rw [maxIdentityMaxCommEq]
    exact (div_le_div_iff_of_pos_right hp).mpr (min_le_right _ _)
  have hDepEqMulLeMul : eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
    unfold eighthPowerGapRatio; rw [maxIdentityMaxCommEq]
    rw [show eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b from hPowEqLtOfLeOfNe.symm]
  cases s
  · show eighthPowerGapRatio w b < firstPairValuationRatio w b ^ 8
    exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hValueIdentity 8)
  · show eighthPowerGapRatio w (existsFrameFlat b) < firstPairValuationRatio w (existsFrameFlat b) ^ 8
    rw [hDepEqMulLeMul]; exact lt_of_lt_of_le hlt (pow_le_pow_left₀ zero_le hPowEqMulLeOne 8)

theorem mulBoundInProof_486 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    w (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ w 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp; ring
  have hm : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    exact_mod_cast hA.mul g h
  have h0 : w (g * h) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hg hh)
  rw [e, map_div₀, div_le_iff₀ (zero_lt_iff.mpr h0), map_mul]
  exact hm

theorem valuationMapNegLe_2 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have hm : w (δ (1 * 1) - 1 * δ 1 - 1 * δ 1) ≤ w 2 * (w 1 * w 1) := by
    exact_mod_cast hA.mul 1 1
  have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by simp
  rw [e, Valuation.map_neg, map_one, mul_one, mul_one] at hm
  exact hm

theorem powBoundInProof_1033 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) {h : F} (hh : h ≠ 0) (n : ℕ) :
    w (δ (h ^ n) / h ^ n - n * (δ h / h)) ≤ w 2 := by
  induction n with
  | zero => simpa using valuationMapNegLe_2 hA
  | succ n ih =>
    have e : δ (h ^ (n + 1)) / h ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ h / h) =
        (δ (h ^ n * h) / (h ^ n * h) - δ (h ^ n) / h ^ n - δ h / h) +
          (δ (h ^ n) / h ^ n - n * (δ h / h)) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _)
      (max_le (mulBoundInProof_486 hA (pow_ne_zero _ hh) hh) ih)

theorem subEqEquivPerm_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {c : Fin 4 → F} (hs : SubMatrixRelEqCases D c) (two : (2 : F) ≠ 0) :
    equivPermLam_2 D δ c - equivPermLam_2 D δ (existsFrameFlat c) =
      essFiniteTypeEqTrdeg D c * (δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8)) -
      (4 * lamInProof_63 D c + 8 * essFiniteTypeEqTrdeg D c) *
        (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hba : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hla : lam D (existsFrameFlat c) = -lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp; ring
  have ha1Impl : existsFrameFlat c 1 = c 3 := rfl
  have ha3Impl : existsFrameFlat c 3 = c 1 := rfl
  unfold equivPermLam_2
  rw [hba, hla, ha1Impl, ha3Impl]
  unfold symbol
  generalize δ (eighthPowerDifference c / c 3 ^ 8) = x1
  generalize δ (eighthPowerDifference c / c 1 ^ 8) = x2Impl
  generalize δ (c 1 / c 3) = y1Impl
  generalize δ (c 3 / c 1) = y2
  simp only [essFiniteTypeEqTrdeg, lamInProof_63, lam, coordinateWronskian, eighthPowerDifference, Derivation.leibniz_div, Derivation.leibniz_pow, map_sub,
    smul_eq_mul, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem addLtX {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (s t e1 e2 : F)
    (hw2Impl : w 2 < 1) (he1 : w e1 ≤ w 2) (he2Impl : w e2 ≤ w 2) (hE : w (2 * s) < X)
    (hT : w t < X) : w (s * e1 - (4 * t + 8 * s) * e2) < X := by
  have hw2Impl_2 : w 2 ≤ 1 := hw2Impl.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact le_trans (mul_le_mul' le_rfl hw2Impl_2) (by rw [mul_one]; exact hw2Impl_2)
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
  · rw [map_mul]
    calc w s * w e1 ≤ w s * w 2 := mul_le_mul' le_rfl he1
      _ = w (2 * s) := by rw [map_mul, mul_comm]
      _ < X := hE
  · rw [show 4 * t + 8 * s = 4 * (t + 2 * s) by ring, map_mul, map_mul]
    calc w 4 * w (t + 2 * s) * w e2 ≤ 1 * w (t + 2 * s) * 1 :=
          mul_le_mul' (mul_le_mul' hOneBound_37 le_rfl) (le_trans he2Impl hw2Impl_2)
      _ = w (t + 2 * s) := by rw [one_mul, mul_one]
      _ < X := lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hT hE)

theorem subLtX_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hw2Impl : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (two : (2 : F) ≠ 0) (hs : SubMatrixRelEqCases D c)
    (hE : w (2 * essFiniteTypeEqTrdeg D c) < X) (hT : w (lamInProof_63 D c) < X) :
    w (equivPermLam_2 D δ c - equivPermLam_2 D δ (existsFrameFlat c)) < X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hg1 : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ h3)
  have hh2Impl : c 3 / c 1 ≠ 0 := div_ne_zero h3 h1
  have hh1Impl : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have key : eighthPowerDifference c / c 1 ^ 8 = eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8 := by field_simp
  have he1 : w (δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
      δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8)) ≤ w 2 := by
    rw [key]
    have hm := mulBoundInProof_486 hA hg1 (pow_ne_zero 8 hh2Impl)
    have hp := powBoundInProof_1033 hA hh2Impl 8
    push_cast at hp
    have e : δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) + 8 * (δ (c 3 / c 1) / (c 3 / c 1)) -
        δ (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) =
        -((δ (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) / (eighthPowerDifference c / c 3 ^ 8 * (c 3 / c 1) ^ 8) -
          δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) - δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8) +
          (δ ((c 3 / c 1) ^ 8) / (c 3 / c 1) ^ 8 - 8 * (δ (c 3 / c 1) / (c 3 / c 1)))) := by
      ring
    rw [e, Valuation.map_neg]
    exact le_trans (Valuation.map_add _ _ _) (max_le hm hp)
  have he2Impl : w (δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1)) ≤ w 2 := by
    have hm := mulBoundInProof_486 hA hh1Impl hh2Impl
    have h11Impl : c 1 / c 3 * (c 3 / c 1) = 1 := by field_simp
    rw [h11Impl, div_one] at hm
    have e : δ (c 1 / c 3) / (c 1 / c 3) + δ (c 3 / c 1) / (c 3 / c 1) =
        δ 1 - (δ 1 - δ (c 1 / c 3) / (c 1 / c 3) - δ (c 3 / c 1) / (c 3 / c 1)) := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (valuationMapNegLe_2 hA) hm)
  rw [subEqEquivPerm_3 D δ hs two]
  exact addLtX w X _ _ _ _ hw2Impl he1 he2Impl hE hT

theorem mulLtLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hw2Impl : w 2 < 1) (two : (2 : F) ≠ 0) (hs : SubMatrixRelEqCases D c) (hR : ToMultisetCondition D w δ c)
    (h2 : maxNonnegative_3 D w δ c = X ^ 2) (hX : X ≠ 0) (hA : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) : w (2 * essFiniteTypeEqTrdeg D c) < X ∧ w (lamInProof_63 D c) < X := by
  have hc : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hs.ne k)
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hn := maxIdentity_154 w c
  have hn0Impl : maxCoordinateValuation w c ≠ 0 := by
    intro h; apply hc 0; apply le_antisymm _ zero_le
    rw [← h, hn]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  have hnpos : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn0Impl
  have hSubEqMvPolynomial : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio at hnb
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn0Impl))] at hnb
  have h01Impl : w (c 0) = w (c 1) := ltTrichotomyMapPowEq w hSubEqMvPolynomial
  have maxInProof_113 : max (w (c 0)) (w (c 1)) = w (c 1) := by rw [h01Impl, max_self]
  have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · have hlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
        unfold firstPairValuationRatio at hem; rwa [div_lt_iff₀ hnpos, one_mul] at hem
      rw [hn] at hlt ⊢
      rcases max_cases (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h] at hlt; exact absurd hlt (lt_irrefl _)
      · exact h.symm
    · have he := hR.1
      unfold firstPairValuationRatio at he
      rw [maxIdentityMaxCommEq, div_eq_iff hn0Impl, one_mul] at he
      exact he
  have hPowEqLtOfLeOfNe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
  have hMulEqZeroIdentity_2 : w (c 2 ^ 8 - c 3 ^ 8) < max (w (c 2)) (w (c 3)) ^ 8 := by
    rw [← hPowEqLtOfLeOfNe, h23]
    exact hSubEqMvPolynomial.trans_le (pow_le_pow_left₀ zero_le (hn ▸ le_max_left _ _) 8)
  have hc3 : w (c 3) = maxCoordinateValuation w c := by rw [← h23, ltTrichotomyMapPowEq w hMulEqZeroIdentity_2, max_self]
  have hem : firstPairValuationRatio w c = w (c 1 / c 3) := by unfold firstPairValuationRatio; rw [maxInProof_113, map_div₀, hc3]
  have hEquivPermIdentity_2 : eighthPowerGapRatio w c = w (eighthPowerDifference c / c 3 ^ 8) := by unfold eighthPowerGapRatio; rw [map_div₀, map_pow, hc3]
  have hByIdentity_846 : firstPairValuationRatio w c ≤ 1 := by
    unfold firstPairValuationRatio; rw [div_le_iff₀ hnpos, one_mul, hn]; exact le_max_left _ _
  have hn2 : 0 < maxCoordinateValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hn0Impl)
  have hep : w (coordinateWronskian D c 3 1 / c 3 ^ 2) ≤ maxWronskianRatio D w c := by
    unfold maxWronskianRatio; rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right hn2).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have nonnegativeInProof_10 : w (coordinateWronskian D c 1 0 / c 3 ^ 2) ≤ pairedWronskianRatio D w c := by
    unfold pairedWronskianRatio; rw [map_div₀, map_pow, hc3]
    have : w (coordinateWronskian D c 1 0) = w (coordinateWronskian D c 0 1) := by
      rw [show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
    rw [this]; exact (div_le_div_iff_of_pos_right hn2).mpr (le_max_left _ _)
  have hNonnegativeEqSqLe : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := lt_of_pow_lt_pow_left' 2 hA
  constructor
  swap
  · have hidImpl : lamInProof_63 D c = (coordinateWronskian D c 3 1 / c 3 ^ 2) * (coordinateWronskian D c 1 0 / c 3 ^ 2) * (c 1 / c 3) *
        (c 0 / c 1) ^ 7 := by
      unfold lamInProof_63 lam; field_simp
    have hMapDivIdentity : w (c 0 / c 1) = 1 := by rw [map_div₀, h01Impl, div_self (hc 1)]
    rw [hidImpl, map_mul, map_mul, map_mul, map_pow, hMapDivIdentity, one_pow, mul_one, ← hem]
    calc _ ≤ maxWronskianRatio D w c * pairedWronskianRatio D w c * 1 := mul_le_mul' (mul_le_mul' hep nonnegativeInProof_10) hByIdentity_846
      _ = pairedWronskianRatio D w c * maxWronskianRatio D w c := by rw [mul_one, mul_comm]
      _ < X := hNonnegativeEqSqLe
  · obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
    have hPle : w (coordinateWronskian D c 3 1) ≤ w (coordinateWronskian D c q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ (3, 1))
    have hValuationDistinct_53 : w (coordinateWronskian D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 3 1 (by decide))
    have hPosOfMulPosRightIdentity : 0 < w (coordinateWronskian D c q.1 q.2) := lt_of_lt_of_le (zero_lt_iff.mpr hValuationDistinct_53) hPle
    have hSubringGtMvPolynomial : coordinateWronskian D c q.1 q.2 ≠ 0 := (Valuation.ne_zero_iff w).mp hPosOfMulPosRightIdentity.ne'
    have hEquivIdentity_6 : maxWronskianRatio D w c = w (coordinateWronskian D c q.1 q.2 / c 3 ^ 2) := by
      unfold maxWronskianRatio; rw [hq, map_div₀, map_pow, hc3]
    have hU : w (c 1 / c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (div_ne_zero h1 h3)
    have hOneBound_37 : w 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_mul' le_rfl hw2Impl.le) (by rw [mul_one]; exact hw2Impl)
    have hMf : ∃ Mf : F, Mf ≠ 0 ∧ max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = w Mf := by
      rcases le_total (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) with h | h
      · refine ⟨4 * (c 1 / c 3) ^ 8, ?_, ?_⟩
        · have h4 : (4 : F) ≠ 0 := by
            rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero two two
          exact mul_ne_zero h4 (pow_ne_zero _ (div_ne_zero h1 h3))
        · rw [max_eq_right h, hem, map_mul, map_pow]
      · exact ⟨eighthPowerDifference c / c 3 ^ 8, div_ne_zero hbe (pow_ne_zero _ h3), by rw [max_eq_left h, hEquivPermIdentity_2]⟩
    obtain ⟨Mf, hCastRingHomEqZeroLeOne, hZInProof⟩ := hMf
    have hMLtN : w Mf < w (c 1 / c 3) ^ 8 := by
      rw [← hZInProof, ← hem]
      refine max_lt hnb (mul_lt_of_lt_one_left ?_ hOneBound_37)
      rw [hem]; exact zero_lt_iff.mpr (pow_ne_zero _ hU)
    have hpos : weightedWronskianRatio D w c = w ((coordinateWronskian D c q.1 q.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * Mf)) := by
      unfold weightedWronskianRatio; rw [hZInProof, hEquivIdentity_6, hEquivPermIdentity_2, hem]; simp only [map_div₀, map_mul, map_pow]
    have hToAffinePoint : weightedWronskianRatio D w c ≤ X ^ 2 := by
      rw [← h2]; unfold maxNonnegative_3; exact le_trans (le_max_right _ _) (le_max_left _ _)
    have factorialInProof_189 : w (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ≤ 1 := by
      rw [map_div₀, div_le_iff₀ hPosOfMulPosRightIdentity, one_mul]; exact hPle
    have hid2 : (2 * essFiniteTypeEqTrdeg D c) ^ 2 * (c 1 / c 3) ^ 8 =
        (coordinateWronskian D c q.1 q.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 / ((c 1 / c 3) ^ 4 * Mf) * Mf *
          (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ^ 4 := by
      unfold essFiniteTypeEqTrdeg lam; field_simp
    have e : w (2 * essFiniteTypeEqTrdeg D c) ^ 2 * w (c 1 / c 3) ^ 8 =
        weightedWronskianRatio D w c * w Mf * w (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ^ 4 := by
      rw [hpos]; simp only [← map_pow, ← map_mul]; exact congrArg w hid2
    have hX2 : 0 < X ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hX)
    have key : w (2 * essFiniteTypeEqTrdeg D c) ^ 2 * w (c 1 / c 3) ^ 8 < X ^ 2 * w (c 1 / c 3) ^ 8 := by
      rw [e]
      calc weightedWronskianRatio D w c * w Mf * w (coordinateWronskian D c 3 1 / coordinateWronskian D c q.1 q.2) ^ 4 ≤ X ^ 2 * w Mf * 1 :=
            mul_le_mul' (mul_le_mul' hToAffinePoint le_rfl) (pow_le_one₀ zero_le factorialInProof_189)
        _ = X ^ 2 * w Mf := mul_one _
        _ < X ^ 2 * w (c 1 / c 3) ^ 8 := mul_lt_mul_of_pos_left hMLtN hX2
    exact lt_of_pow_lt_pow_left' 2 (lt_of_mul_lt_mul_right' key)

theorem algebraMapStrictBound_17 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X) :
    eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2 := by
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have iooCarrier_4 : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have two : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hCc := pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity iooCarrier_4 hs (i, s)
  have hSb : SubMatrixRelEqCases D (evalEqZero_3 (algebraMap K F z) i a) :=
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity iooCarrier_4 hs (i, false)).1
  have hSc := hCc.1
  obtain ⟨hAddBound_16, heF⟩ := powDistinct_36 hZImpl hF
  have hX : X ≠ 0 := ht.1.1
  have hnb : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) <
      firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 := powStrictBound_131 hSb hAddBound_16 s
  refine ⟨hnb, ?_⟩
  have hle : S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 ≤ X ^ 2 := by
    rw [← h2]; unfold maxNonnegative_3; rw [if_pos hnb]; exact le_max_right _ _
  have hle' : S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp hle
  have hNeInProof : S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ≠ X := by
    cases s
    · exact heF
    · have hA := nonnegativeLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF true hR h2 hN
      obtain ⟨hE, hT⟩ := mulLtLam D S.finsuppStrictBound S.δ0 _ X hw2Impl two hSc hR h2 hX hA hnb
      have hd := subLtX_4 D S.finsuppStrictBound S.δ0 _ X hw2Impl S.subgroupEquivIdentity two hSc hE hT
      have valuationCondition_95 : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, true)) = evalEqZero_3 (algebraMap K F z) i a := by
        funext k; fin_cases k <;> rfl
      rw [valuationCondition_95] at hd
      intro heq
      apply heF
      have e : equivPermLam_2 D S.δ0 (evalEqZero_3 (algebraMap K F z) i a) =
          equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, true)) -
            (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, true)) -
              equivPermLam_2 D S.δ0 (evalEqZero_3 (algebraMap K F z) i a)) := by ring
      rw [e, Valuation.map_sub_eq_of_lt_left _ (by rw [heq]; exact hd)]
      exact heq
  exact pow_lt_pow_left₀ (lt_of_le_of_ne hle' hNeInProof) zero_le two_ne_zero

theorem powBoundInProof_1582 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hX : X ≠ 0)
    (hpos : weightedWronskianRatio D w c = X ^ 2) (hem : firstPairValuationRatio w c ≠ 0)
    (hd : X ^ 2 ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 := by
  by_contra hlt
  rw [not_le] at hlt
  have hnb : 0 < eighthPowerGapRatio w c := lt_of_le_of_lt zero_le hlt
  have h4 : w 4 = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, sq]
  have hX2 : X ^ 2 ≠ 0 := pow_ne_zero 2 hX
  have hep : maxWronskianRatio D w c ≠ 0 := by
    intro h0
    apply hX2
    rw [← hpos]
    simp [weightedWronskianRatio, h0]
  have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = eighthPowerGapRatio w c := max_eq_left hlt.le
  have hden : 0 < firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c := mul_pos (pow_pos (zero_lt_iff.mpr hem) 4) hnb
  have heq : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 = X ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := by
    have h := hpos
    unfold weightedWronskianRatio at h
    rw [hmax, div_eq_iff hden.ne'] at h
    exact h
  have hle : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 ≤
      (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) := by
    rw [heq]
    gcongr
  have hq : 0 < maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := mul_pos (pow_pos (zero_lt_iff.mpr hep) 4) hnb
  have e1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 = (maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c) * eighthPowerGapRatio w c := by
    rw [sq, mul_assoc]
  have e2 : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) =
      (maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c) * (w 4 * firstPairValuationRatio w c ^ 8) := by
    rw [h4, show firstPairValuationRatio w c ^ 8 = firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 4 by rw [← pow_add]]
    simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    simp only [mul_comm, mul_assoc, mul_left_comm]
  rw [e1, e2, mul_le_mul_iff_right₀ hq] at hle
  exact absurd hle (not_le.mpr hlt)

namespace algebraMapBound_42

theorem symbolEqMul_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      coordinateWronskian D g 3 1 * (δ (g 2 / g 3 * g 3) - g 2 / g 3 * δ (g 3) - g 3 * δ (g 2 / g 3)) -
      (δ (g 1 / g 3 * g 3) - g 1 / g 3 * δ (g 3) - g 3 * δ (g 1 / g 3)) * coordinateWronskian D g 3 2 := by
  rw [div_mul_cancel₀ _ h3, div_mul_cancel₀ _ h3]
  simp only [deletedCoordinateMinor, symbol, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply,
    Derivation.leibniz_div, smul_eq_mul, Fin.succAbove_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two]
  have e3Impl : (Fin.succ (2 : Fin 3) : Fin 4) = 3 := rfl
  rw [e3Impl]
  simp only [Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_one, Matrix.cons_val_zero]
  field_simp
  ring

theorem symbolLeMax_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h1 : g 1 ≠ 0) (h2 : g 2 ≠ 0) (h3 : g 3 ≠ 0) :
    w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2)) := by
  have hB := hap.mul (g 2 / g 3) (g 3)
  have hb := hap.mul (g 1 / g 3) (g 3)
  rw [show w (g 2 / g 3) * w (g 3) = w (g 2) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hB
  rw [show w (g 1 / g 3) * w (g 3) = w (g 1) by rw [← map_mul, div_mul_cancel₀ _ h3]] at hb
  simp only [Nat.cast_ofNat] at hB hb
  rw [symbolEqMul_6 D δ g h1 h2 h3]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (coordinateWronskian D g 3 1) * (w 2 * w (g 2)) := by gcongr
      _ = w 2 * (w (coordinateWronskian D g 3 1) * w (g 2)) := mul_left_comm _ _ _
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ (w 2 * w (g 1)) * w (coordinateWronskian D g 3 2) := by gcongr
      _ = w 2 * (w (g 1) * w (coordinateWronskian D g 3 2)) := mul_assoc _ _ _
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem castOfNatOneMulLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [Nat.cast_ofNat, one_mul, mul_one, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = -δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem mulBoundInProof_399 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (u v : F) (hu : u ≠ 0) (hvImpl : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have hw : w (u * v) ≠ 0 := (Valuation.ne_zero_iff w).mpr (mul_ne_zero hu hvImpl)
  rw [← Valuation.map_mul] at h
  rw [e, map_div₀]
  calc w (δ (u * v) - u * δ v - v * δ u) / w (u * v)
      ≤ w 2 * w (u * v) / w (u * v) := by gcongr; exact zero_le
    _ = w 2 := mul_div_cancel_right₀ _ hw

theorem powBoundInProof_1599 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (y : F) (hy : y ≠ 0) :
    ∀ n : ℕ, w (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) ≤ w 2
  | 0 => by simpa using castOfNatOneMulLe w δ hap
  | n + 1 => by
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - (n : F) * (δ y / y)) := by
      rw [pow_succ]
      push_cast
      ring
    rw [e]
    exact (Valuation.map_add w _ _).trans (max_le
      (mulBoundInProof_399 w δ hap _ _ (pow_ne_zero _ hy) hy)
      (powBoundInProof_1599 w δ hap y hy n))

theorem powLeAdd_50 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have hAlgebraMapEqMapPow : y ^ 8 ≠ 0 := pow_ne_zero _ hy
    have hq : x / y ^ 8 ≠ 0 := div_ne_zero hx hAlgebraMapEqMapPow
    have h1 := mulBoundInProof_399 w δ hap (x / y ^ 8) (y ^ 8) hq hAlgebraMapEqMapPow
    rw [div_mul_cancel₀ x hAlgebraMapEqMapPow] at h1
    have h2 := powBoundInProof_1599 w δ hap y hy 8
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine (Valuation.map_sub w _ _).trans (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h := mulBoundInProof_399 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy, div_one] at h
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 - (δ 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    exact (Valuation.map_sub w _ _).trans (max_le (castOfNatOneMulLe w δ hap) h)

theorem powStrictBound_47 {F : Type} [Field F] (w : Valuation F Γ) (Y a R E P : F)
    (h2 : w 2 < 1) (hY : w (Y - 1) < 1) (hPowStrictBound_3 : w 2 < w (Y ^ 4 - 1))
    (hR : w (R - (Y ^ 4 - 1)) ≤ max (w (2 * (Y ^ 2 - 1))) (max (w 4) (w (Y ^ 8 - 1))))
    (hE : w E < w P * w (Y ^ 4 - 1)) (numInProof_6 : E = P * (Y ^ 8 * a + R)) :
    w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1) := by
  set d := w (Y ^ 4 - 1) with hd
  have hHahnSeriesIdentity : w Y = 1 := by
    have e : Y = 1 + (Y - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hY]
  have hYLeP : ∀ n : ℕ, w (Y ^ n) = 1 := fun n => by rw [map_pow, hHahnSeriesIdentity, one_pow]
  have hd0Impl : 0 < d := lt_of_le_of_lt zero_le' hPowStrictBound_3
  have hd1Impl : d < 1 := by
    have e : Y ^ 4 - 1 = (Y - 1) * (Y ^ 3 + Y ^ 2 + Y + 1) := by ring
    have hq : w (Y ^ 3 + Y ^ 2 + Y + 1) ≤ 1 :=
      Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ (hYLeP 3).le
        (hYLeP 2).le) hHahnSeriesIdentity.le) (map_one w).le
    rw [hd, e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hY
  have h8Impl : w (Y ^ 8 - 1) = d ^ 2 := by
    have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hPowStrictBound_3, sq]
  have hdd : d ^ 2 < d := by rw [sq]; exact mul_lt_of_lt_one_left hd0Impl hd1Impl
  have hd2Impl : 0 < d ^ 2 := pow_pos hd0Impl 2
  have hInsertNotMem : w (R - (Y ^ 4 - 1)) < d := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ (by rw [h8Impl]; exact hdd)))
    · have hq : w (Y ^ 2 - 1) ≤ 1 := Valuation.map_sub_le _ (hYLeP 2).le (map_one w).le
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hPowStrictBound_3
    · have e : (4 : F) = 2 * 2 := by norm_num
      rw [e, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' h2.le) hPowStrictBound_3
  have hP : 0 < w P := by
    rcases eq_or_lt_of_le (zero_le' : (0 : Γ) ≤ w P) with h | h
    · rw [← h, zero_mul] at hE
      exact absurd hE (not_lt.mpr zero_le')
    · exact h
  have hS : w (Y ^ 8 * a + R) < d := by
    rw [numInProof_6, map_mul, mul_lt_mul_iff_right₀ hP] at hE
    exact hE
  set u := Y ^ 8 * a + (Y ^ 4 - 1) with starProjectionInProof
  have hu : w u < d := by
    have e : u = (Y ^ 8 * a + R) - (R - (Y ^ 4 - 1)) := by rw [starProjectionInProof]; ring
    rw [e]
    exact Valuation.map_sub_lt _ hS hInsertNotMem
  have key : Y ^ 16 * (a ^ 2 - (Y ^ 8 - 1)) =
      (Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2 := by
    rw [starProjectionInProof]; ring
  have hw : w (a ^ 2 - (Y ^ 8 - 1)) =
      w ((Y ^ 8 - 1) * (1 - Y ^ 16) - 2 * (Y ^ 4 - 1) - 2 * u * (Y ^ 4 - 1) + u ^ 2) := by
    rw [← key, map_mul, hYLeP, one_mul]
  rw [hw, h8Impl]
  have t1 : w ((Y ^ 8 - 1) * (1 - Y ^ 16)) < d ^ 2 := by
    have e : 1 - Y ^ 16 = -((Y ^ 8 - 1) * (Y ^ 8 + 1)) := by ring
    have hq : w (Y ^ 8 + 1) ≤ 1 := Valuation.map_add_le _ (hYLeP 8).le (map_one w).le
    have expInProof_148 : w (1 - Y ^ 16) < 1 := by
      rw [e, Valuation.map_neg, map_mul, h8Impl]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) (lt_trans hdd hd1Impl)
    rw [map_mul, h8Impl]
    exact mul_lt_of_lt_one_right hd2Impl expInProof_148
  have t2 : w (2 * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, ← hd, sq]
    exact mul_lt_mul_of_pos_right hPowStrictBound_3 hd0Impl
  have t3Impl : w (2 * u * (Y ^ 4 - 1)) < d ^ 2 := by
    rw [map_mul, map_mul, ← hd, sq]
    refine mul_lt_mul_of_pos_right ?_ hd0Impl
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h2.le) hu
  have univPiFinset : w (u ^ 2) < d ^ 2 := by
    rw [map_pow, sq, sq]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hu.le zero_le')
      (mul_lt_mul_of_pos_right hu hd0Impl)
  exact Valuation.map_add_lt _ (Valuation.map_sub_lt _ (Valuation.map_sub_lt _ t1 t2) t3Impl) univPiFinset

theorem ltTrichotomyMapPowEq_2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hb : w (x ^ 8 - y ^ 8) < N ^ 8) (hm : max (w x) (w y) = N) : w x = N ∧ w y = N := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, ← hm, max_eq_right h.le] at hb
    exact absurd hb (lt_irrefl _)
  · rw [← h, max_self] at hm
    exact ⟨hm, h ▸ hm⟩
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, ← hm, max_eq_left h.le] at hb
    exact absurd hb (lt_irrefl _)

theorem nIdentity_54 {F : Type} [Field F] (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ)
    (h : ∀ k, w (g k) = N) : maxCoordinateValuation w g = N := by
  unfold maxCoordinateValuation
  simp only [h]
  exact Finset.sup_const Finset.univ_nonempty N

theorem powEqOne_59 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) = 1) : w (x ^ 2 - 1) = 1 := by
  have hp : w (x + 1) = 1 := by
    rw [show x + 1 = (x - 1) + 2 by ring,
      Valuation.map_add_eq_of_lt_left _ (by rw [hx]; exact h2), hx]
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, map_mul, hx, hp, one_mul]

theorem subLtOne_22 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hle : w (x - 1) ≤ 1) (h8Impl : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine lt_of_le_of_ne hle fun h => ?_
  have a := powEqOne_59 w h2 x h
  have b := powEqOne_59 w h2 (x ^ 2) a
  have c := powEqOne_59 w h2 ((x ^ 2) ^ 2) b
  rw [show x ^ 8 = ((x ^ 2) ^ 2) ^ 2 by ring, c] at h8Impl
  exact lt_irrefl _ h8Impl

theorem lamIdentity_102 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (g : Fin 4 → F) (N : Γ) (h2 : w 2 < 1)
    (hg : ∀ k, g k ≠ 0) (hN : ∀ k, w (g k) = N) (hb : w (g 2 ^ 8 - g 3 ^ 8) < N ^ 8)
    (h01Impl : w (coordinateWronskian D g 0 1) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2))
    (h23 : w (coordinateWronskian D g 2 3) < Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2)) :
    (∀ k, w (g k) = maxCoordinateValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧ w (lam D g) = maxWronskianRatio D w g := by
  have hnA := nIdentity_54 w g N hN
  have inlInr : N ≠ 0 := by rw [← hN 0]; exact (map_ne_zero w).mpr (hg 0)
  have hNLeP : 0 < N := zero_lt_iff.mpr inlInr
  refine ⟨fun k => by rw [hnA, hN], ?_, ?_⟩
  · apply subLtOne_22 w h2
    · rw [show g 2 / g 3 - 1 = (g 2 - g 3) / g 3 by field_simp [hg 3], map_div₀, hN 3,
        div_le_one₀ hNLeP]
      exact Valuation.map_sub_le _ (hN 2).le (hN 3).le
    · rw [show (g 2 / g 3) ^ 8 - 1 = (g 2 ^ 8 - g 3 ^ 8) / g 3 ^ 8 by field_simp [hg 3],
        map_div₀, map_pow, hN 3, div_lt_one₀ (pow_pos hNLeP 8)]
      exact hb
  · set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2) with hM
    set u : Fin 4 → F := fun k => g 1 * g 3 * (D (g k) / g k) with hu
    have hNN : N * N ≠ 0 := mul_ne_zero inlInr inlInr
    have key : ∀ i j, w (coordinateWronskian D g i j) = w (u j - u i) := by
      intro i j
      have e : coordinateWronskian D g i j * (g 1 * g 3) = g i * g j * (u j - u i) := by
        simp only [coordinateWronskian, hu]
        field_simp [hg i, hg j]
      have e' := congrArg w e
      rw [map_mul, map_mul, map_mul, map_mul, hN, hN, hN, hN] at e'
      exact mul_right_cancel₀ hNN (by rw [e', mul_comm])
    have hM0Impl : 0 < M := lt_of_le_of_lt zero_le h01Impl
    have h31 : w (coordinateWronskian D g 3 1) = M := by
      refine le_antisymm (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2))
        (Finset.mem_univ (3, 1))) (not_lt.mp fun hlt => ?_)
      have hd : ∀ k, w (u k - u 1) < M := by
        intro k
        fin_cases k
        · show w (u 0 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact h01Impl
        · show w (u 1 - u 1) < M
          simp [hM0Impl]
        · show w (u 2 - u 1) < M
          rw [show u 2 - u 1 = (u 3 - u 1) - (u 3 - u 2) by ring]
          refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
          · rw [Valuation.map_sub_swap, ← key]; exact hlt
          · rw [← key]; exact h23
        · show w (u 3 - u 1) < M
          rw [Valuation.map_sub_swap, ← key]; exact hlt
      have hallImpl : M < M := by
        rw [Finset.sup_lt_iff (by simpa using hM0Impl)]
        intro q _
        rw [key, show u q.2 - u q.1 = (u q.2 - u 1) - (u q.1 - u 1) by ring]
        exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hd _) (hd _))
      exact lt_irrefl _ hallImpl
    rw [lam, map_div₀, map_mul, h31, hN, hN, maxWronskianRatio, hnA, sq]

theorem lamIdentity_104 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : ¬ firstPairValuationRatio w c < 1)
    (hR : firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ eighthPowerGapRatio w c < 1 ∧ pairedWronskianRatio D w c < maxWronskianRatio D w c ∧ maxScaledMinorRatio D w δ c < maxWronskianRatio D w c) :
    ∀ g ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)), (∀ k, w (g k) = maxCoordinateValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = maxWronskianRatio D w g := by
  have hNeInProof := hs.ne
  set N := maxCoordinateValuation w c with hXIdentity_2
  have hc0 : 0 < w (c 0) := (Valuation.pos_iff w).mpr (hNeInProof 0)
  have hle : ∀ k, w (c k) ≤ N := fun k =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ k)
  have hNLeP : 0 < N := lt_of_lt_of_le hc0 (hle 0)
  have inlInr : N ≠ 0 := hNLeP.ne'
  have hbe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination hs.eq
  have hb : w (eighthPowerDifference c) < N ^ 8 := by
    have h := hR.2.1
    unfold eighthPowerGapRatio at h
    rwa [div_lt_one₀ (pow_pos hNLeP 8)] at h
  have hMaxEqDivLtOne : max (w (c 0)) (w (c 1)) = N := by
    refine le_antisymm (max_le (hle 0) (hle 1)) (not_lt.mp fun hlt => hem ?_)
    unfold firstPairValuationRatio
    rw [div_lt_one₀ hNLeP]
    exact hlt
  obtain ⟨h0, h1⟩ := ltTrichotomyMapPowEq_2 w (c 0) (c 1) N (by unfold eighthPowerDifference at hb; exact hb) hMaxEqDivLtOne
  have hac : ∀ i, existsFrameFlat c (i + 2) = c i := by
    intro i
    fin_cases i <;> rfl
  have hMaxEqDivEqOneIffEq : max (w (c 2)) (w (c 3)) = N := by
    have h := hR.1
    unfold firstPairValuationRatio at h
    have hNa : 0 < maxCoordinateValuation w (existsFrameFlat c) := lt_of_lt_of_le hc0
      (by rw [← hac 0]; exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ _))
    rw [div_eq_one_iff_eq hNa.ne'] at h
    change max (w (c 2)) (w (c 3)) = maxCoordinateValuation w (existsFrameFlat c) at h
    refine le_antisymm (max_le (hle 2) (hle 3)) ?_
    rw [h, ← h0, ← hac 0]
    exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ _)
  obtain ⟨h2', h3⟩ := ltTrichotomyMapPowEq_2 w (c 2) (c 3) N (by rw [← hbe]; exact hb) hMaxEqDivEqOneIffEq
  have hN : ∀ k, w (c k) = N := by
    intro k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2'
    · exact h3
  have hnn := hR.2.2.1
  unfold pairedWronskianRatio maxWronskianRatio at hnn
  rw [div_lt_div_iff_of_pos_right (pow_pos hNLeP 2)] at hnn
  have hpa : ∀ i j, coordinateWronskian D (existsFrameFlat c) (i + 2) (j + 2) = coordinateWronskian D c i j := by
    intro i j
    simp only [coordinateWronskian, hac]
  have hMulEqOne_2 : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) ≤
      Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2) := by
    refine Finset.sup_le fun q _ => ?_
    rw [← hpa]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  intro g hg
  rcases hg with rfl | rfl
  · exact lamIdentity_102 D w g N h2 hNeInProof hN (by rw [← hbe]; exact hb)
      (lt_of_le_of_lt (le_max_left _ _) hnn) (lt_of_le_of_lt (le_max_right _ _) hnn)
  · have hPermIdentity : coordinateWronskian D (existsFrameFlat c) 0 1 = coordinateWronskian D c 2 3 := hpa 2 3
    have epsInProof_12 : coordinateWronskian D (existsFrameFlat c) 2 3 = coordinateWronskian D c 0 1 := hpa 0 1
    refine lamIdentity_102 D w (existsFrameFlat c) N h2 (fun k => ?_) (fun k => ?_) ?_ ?_ ?_
    · fin_cases k <;> exact hNeInProof _
    · fin_cases k
      · exact h2'
      · exact h3
      · exact h0
      · exact h1
    · show w (c 0 ^ 8 - c 1 ^ 8) < N ^ 8
      unfold eighthPowerDifference at hb
      exact hb
    · rw [hPermIdentity]
      exact lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hnn hMulEqOne_2)
    · rw [epsInProof_12]
      exact lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hnn hMulEqOne_2)

theorem powIdentity_656 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (h : w 4 < w (Y ^ 8 - 1)) : w 2 < w (Y ^ 4 - 1) ∧ w (Y ^ 8 - 1) = w (Y ^ 4 - 1) ^ 2 := by
  have h4 : w 4 = w 2 * w 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have e : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
  have hlt : w 2 < w (Y ^ 4 - 1) := by
    by_contra hle
    rw [not_lt] at hle
    have h1 : w ((Y ^ 4 - 1) + 2) ≤ w 2 := Valuation.map_add_le w hle le_rfl
    have h8Impl : w (Y ^ 8 - 1) ≤ w 4 := by
      rw [e, map_mul, h4]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h8Impl)
  refine ⟨hlt, ?_⟩
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left w hlt, sq]

theorem powLtOne_20 {F : Type} [Field F] (w : Valuation F Γ) (Y : F)
    (hY : w (Y - 1) < 1) : w (Y ^ 4 - 1) < 1 := by
  have hHahnSeriesIdentity : w Y ≤ 1 := by
    have e : Y = (Y - 1) + 1 := by ring
    rw [e]
    exact Valuation.map_add_le w hY.le (by rw [map_one])
  have hk : ∀ k : ℕ, w (Y ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' hHahnSeriesIdentity k
  have hs : w (((Y ^ 3 + Y ^ 2) + Y) + 1) ≤ 1 :=
    Valuation.map_add_le w (Valuation.map_add_le w (Valuation.map_add_le w (hk 3) (hk 2)) hHahnSeriesIdentity)
      (by rw [map_one])
  have e : Y ^ 4 - 1 = (Y - 1) * (((Y ^ 3 + Y ^ 2) + Y) + 1) := by ring
  rw [e, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hs) hY

theorem powEqLam_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : ¬ firstPairValuationRatio w c < 1)
    (hu : ∀ g ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)), (∀ k, w (g k) = maxCoordinateValuation w g) ∧ w (g 2 / g 3 - 1) < 1 ∧
      w (lam D g) = maxWronskianRatio D w g)
    (hpos : weightedWronskianRatio D w c = X ^ 2) (hlt : w 4 * firstPairValuationRatio w c ^ 8 < eighthPowerGapRatio w c)
    (hB2 : w (equivPermLam_2 D δ c) ^ 2 < X ^ 2)
    (hcc : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c))
      (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c))) :
    ∀ g ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)), w 2 < w ((g 2 / g 3) ^ 4 - 1) ∧
      X = maxWronskianRatio D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1) ∧
      w (equivPermLam_2 D δ g) < w ((g 3 / g 1) ^ 4 * lam D g ^ 2) * w ((g 2 / g 3) ^ 4 - 1) := by
  have hNeInProof := hs.ne
  obtain ⟨hu0, hLocGt, hAlgebraMapNeZero⟩ := hu c (Set.mem_insert _ _)
  obtain ⟨-, -, hlAImpl⟩ := hu (existsFrameFlat c) (Set.mem_insert_of_mem _ rfl)
  have hnA : maxCoordinateValuation w c ≠ 0 := by rw [← hu0 0]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 0)
  have hLtOfLtOfLeDistinct_2 : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hnA
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := by
    unfold firstPairValuationRatio
    rw [hu0 0, hu0 1, max_self, div_self hnA]
  rw [hUnfoldIdentity_7, one_pow, mul_one] at hlt
  have hEquivPermEqBy_2 : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
    have h3 := hNeInProof 3
    unfold eighthPowerDifference
    rw [div_pow]
    field_simp
    linear_combination hs.eq
  have hEquivPermIdentity_4 : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    have h1 := hNeInProof 1
    unfold eighthPowerDifference
    rw [div_pow]
    field_simp
  have hPowIdentity_790 : eighthPowerGapRatio w c = w ((c 2 / c 3) ^ 8 - 1) := by
    unfold eighthPowerGapRatio
    rw [hEquivPermEqBy_2, map_mul, map_pow, hu0 3, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  have hDepEqMulLeMul : eighthPowerGapRatio w c = w ((c 0 / c 1) ^ 8 - 1) := by
    unfold eighthPowerGapRatio
    rw [hEquivPermIdentity_4, map_mul, map_pow, hu0 1, mul_div_cancel_left₀ _ (pow_ne_zero _ hnA)]
  obtain ⟨frameInProof_8, sumFinsuppEquivProdFinsuppInProof_3⟩ := powIdentity_656 w (c 2 / c 3) (hPowIdentity_790 ▸ hlt)
  obtain ⟨frameInProof_4, tailInProof_5⟩ := powIdentity_656 w (c 0 / c 1) (hDepEqMulLeMul ▸ hlt)
  have hByIdentity_287 : w ((c 0 / c 1) ^ 4 - 1) = w ((c 2 / c 3) ^ 4 - 1) := by
    rw [← pow_left_inj₀ zero_le zero_le two_ne_zero, ← tailInProof_5, ← hDepEqMulLeMul, hPowIdentity_790, sumFinsuppEquivProdFinsuppInProof_3]
  have hd1Impl : w ((c 2 / c 3) ^ 4 - 1) < 1 := powLtOne_20 w _ hLocGt
  have hd0Impl : 0 < w ((c 2 / c 3) ^ 4 - 1) := lt_of_le_of_lt zero_le frameInProof_8
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  have hLamNonneg_2 : lam D c ≠ 0 :=
    div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hValueNeZero_27 : 0 < maxWronskianRatio D w c := by
    rw [← hAlgebraMapNeZero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hLamNonneg_2)
  have hPowEqPowPos_14 : 0 < maxWronskianRatio D w c ^ 2 := pow_pos hValueNeZero_27 2
  have hLamLeA : lam D (existsFrameFlat c) = - lam D c := by
    unfold lam coordinateWronskian existsFrameFlat
    simp only [Matrix.cons_val_one, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.cons_val_zero]
    ring
  have hMaxLeIdentity_3 : maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c := by
    rw [← hlAImpl, hLamLeA, Valuation.map_neg, hAlgebraMapNeZero]
  have hX : X = maxWronskianRatio D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1) := by
    have hp : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c := by
      unfold weightedWronskianRatio
      simp only [hUnfoldIdentity_7, one_pow, one_mul, mul_one]
      rw [max_eq_left hlt.le, sq, mul_div_assoc, mul_div_cancel_right₀ _ hNbNonneg]
    rw [hp, hPowIdentity_790, sumFinsuppEquivProdFinsuppInProof_3] at hpos
    have e : X ^ 2 = (maxWronskianRatio D w c ^ 2 * w ((c 2 / c 3) ^ 4 - 1)) ^ 2 := by
      rw [← hpos]
      simp only [mul_pow, ← pow_mul, Nat.reduceMul]
    exact (pow_left_inj₀ zero_le zero_le two_ne_zero).mp e
  have hClosedBallMembership : 0 < X := by rw [hX]; exact mul_pos hPowEqPowPos_14 hd0Impl
  have hEcImpl : w (equivPermLam_2 D δ c) < X := (sq_lt_sq₀ zero_le zero_le).mp hB2
  have hPowEqU : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * (2 * 2) by norm_num, map_mul, map_mul]
    exact mul_le_of_le_one_right' (mul_le_one' h2.le h2.le)
  have hLeTransIdentity_97 : w 8 ≤ 1 := le_trans hPowEqU h2.le
  have hdiff : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) < X := by
    by_cases ofMulPow_2 : (2 : F) = 0
    · rw [ofMulPow_2, map_zero, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hClosedBallMembership
    have h1 := hNeInProof 1
    have h3 := hNeInProof 3
    have hAddLeArithmetic : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
    have hEquivPermEqPow_7 : w (eighthPowerDifference c) = eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by
      unfold eighthPowerGapRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero 8 hnA)]
    have evalIdentity_27 : w 2 * w (essFiniteTypeEqTrdeg D c) = maxWronskianRatio D w c ^ 2 * eighthPowerGapRatio w c := by
      have e : essFiniteTypeEqTrdeg D c * (2 * c 1 ^ 4 * c 3 ^ 4) = lam D c ^ 2 * eighthPowerDifference c := by
        unfold essFiniteTypeEqTrdeg
        field_simp
      have e1 := congrArg w e
      simp only [map_mul, map_pow, hu0 1, hu0 3, hAlgebraMapNeZero, hEquivPermEqPow_7] at e1
      apply mul_right_cancel₀ (pow_ne_zero 8 hnA)
      calc w 2 * w (essFiniteTypeEqTrdeg D c) * maxCoordinateValuation w c ^ 8 = w (essFiniteTypeEqTrdeg D c) * (w 2 * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4) := by
            rw [show w 2 * maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 = w 2 * maxCoordinateValuation w c ^ 8 by
              rw [mul_assoc, ← pow_add]]
            ac_rfl
        _ = maxWronskianRatio D w c ^ 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8) := e1
        _ = maxWronskianRatio D w c ^ 2 * eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by rw [mul_assoc]
    have hG : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hEquivPermEqBy_2]
      field_simp
    have hbal : D (c 2 / c 3) * c 3 ^ 2 = coordinateWronskian D c 3 2 := by
      unfold coordinateWronskian
      rw [Derivation.leibniz_div]
      simp only [smul_eq_mul]
      field_simp
    have hcompG : D (eighthPowerDifference c / c 3 ^ 8) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [hG, map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow]
      simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat, Nat.reduceSub]
      ring
    have hwB : w (c 2 / c 3) = 1 := by
      rw [map_div₀, hu0 2, hu0 3, div_self hnA]
    have hByIdentity_828 : w (D (c 2 / c 3)) ≤ maxWronskianRatio D w c := by
      have e := congrArg w hbal
      rw [map_mul, map_pow, hu0 3] at e
      have hle : w (coordinateWronskian D c 3 2) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
        unfold maxWronskianRatio
        rw [div_mul_cancel₀ _ (pow_ne_zero 2 hnA)]
        exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
          (Finset.mem_univ (3, 2))
      rw [← e] at hle
      exact (mul_le_mul_iff_left₀ (pow_pos hLtOfLtOfLeDistinct_2 2)).mp hle
    set T := eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))
      with hTdef
    have eT : T * (2 * c 1 ^ 4) = lam D c * c 3 ^ 4 * D (eighthPowerDifference c / c 3 ^ 8) := by
      rw [hTdef]
      field_simp
    have hT : w 2 * w T ≤ w 8 * maxWronskianRatio D w c ^ 2 := by
      have e1 := congrArg w eT
      simp only [map_mul, map_pow, hu0 1, hu0 3, hAlgebraMapNeZero] at e1
      have e2 : w 2 * w T = maxWronskianRatio D w c * w (D (eighthPowerDifference c / c 3 ^ 8)) := by
        apply mul_right_cancel₀ (pow_ne_zero 4 hnA)
        calc w 2 * w T * maxCoordinateValuation w c ^ 4 = w T * (w 2 * maxCoordinateValuation w c ^ 4) := by ac_rfl
          _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 4 * w (D (eighthPowerDifference c / c 3 ^ 8)) := e1
          _ = _ := by ac_rfl
      rw [e2, hcompG, map_mul, map_mul, map_pow, hwB, one_pow, mul_one, sq]
      calc maxWronskianRatio D w c * (w 8 * w (D (c 2 / c 3))) ≤ maxWronskianRatio D w c * (w 8 * maxWronskianRatio D w c) := by
            gcongr
        _ = w 8 * (maxWronskianRatio D w c * maxWronskianRatio D w c) := by ac_rfl
    have hEMembership : w 2 * w (essFiniteTypeEqTrdeg D c) < X := by
      rw [evalIdentity_27, hX, hPowIdentity_790, sumFinsuppEquivProdFinsuppInProof_3]
      apply mul_lt_mul_of_pos_left _ hPowEqPowPos_14
      calc w ((c 2 / c 3) ^ 4 - 1) ^ 2 < w ((c 2 / c 3) ^ 4 - 1) * 1 := by
            rw [sq]
            exact mul_lt_mul_of_pos_left hd1Impl hd0Impl
        _ = _ := mul_one _
    have hbT : w 2 * w T < X := by
      refine lt_of_le_of_lt hT ?_
      rw [hX, mul_comm]
      exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hPowEqU frameInProof_8) hPowEqPowPos_14
    have hL : w (T - 8 * essFiniteTypeEqTrdeg D c) ≤ max (w T) (w (essFiniteTypeEqTrdeg D c)) :=
      Valuation.map_sub_le w (le_max_left _ _)
        (by rw [map_mul]; exact le_trans (mul_le_of_le_one_left' hLeTransIdentity_97) (le_max_right _ _))
    have hmax : ∀ a b : Γ, w 2 * a < X → w 2 * b < X → w 2 * max a b < X := by
      intro a b ha hb
      rcases le_total a b with h | h
      · rw [max_eq_right h]; exact hb
      · rw [max_eq_left h]; exact ha
    refine lt_of_le_of_lt hcc (hmax _ _ hEMembership ?_)
    exact lt_of_le_of_lt (by gcongr) (hmax _ _ hbT hEMembership)
  have hEAImpl : w (equivPermLam_2 D δ (existsFrameFlat c)) < X := by
    have e : equivPermLam_2 D δ (existsFrameFlat c) = (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) + equivPermLam_2 D δ c := by ring
    rw [e]
    exact Valuation.map_add_lt w hdiff hEcImpl
  have hMapDivIdentity_10 : w ((c 3 / c 1) ^ 4 * lam D c ^ 2) = maxWronskianRatio D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hAlgebraMapNeZero]
  have hMapDivIdentity_7 : w ((c 1 / c 3) ^ 4 * lam D (existsFrameFlat c) ^ 2) = maxWronskianRatio D w c ^ 2 := by
    rw [map_mul, map_pow, map_pow, map_div₀, hu0 3, hu0 1, div_self hnA, one_pow, one_mul, hlAImpl,
      hMaxLeIdentity_3]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro g (rfl | rfl)
  · refine ⟨frameInProof_8, hX, ?_⟩
    rw [hMapDivIdentity_10, ← hX]
    exact hEcImpl
  · show w 2 < w ((c 0 / c 1) ^ 4 - 1) ∧ X = maxWronskianRatio D w (existsFrameFlat c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ∧
      w (equivPermLam_2 D δ (existsFrameFlat c)) < w ((c 1 / c 3) ^ 4 * lam D (existsFrameFlat c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1)
    rw [hMaxLeIdentity_3, hMapDivIdentity_7, hByIdentity_287, ← hX]
    exact ⟨frameInProof_8, rfl, hEAImpl⟩

theorem lamIdentity_93 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0) :
    equivPerm_6 D δ g = (g 1 * g 2 * g 3) ^ 2 * ((4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) / g 0 ^ 7 := by
  have h0 := hg 0
  have h1 := hg 1
  have h2 := hg 2
  have h3 := hg 3
  unfold equivPerm_6 scaledDifferentialMinor lam coordinateWronskian
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem derivativeEqLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordinateValuation w g) :
    derivativeInProof_2 D w δ g = w ((4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3)) ^ 2 +
      lam D g * (D (g 2 / g 3) / (g 2 / g 3))) := by
  have hN : maxCoordinateValuation w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  unfold derivativeInProof_2
  rw [if_pos (hu 0), lamIdentity_93 D δ g hg, map_div₀, map_mul, map_pow, map_pow,
    map_mul, map_mul, hu 0, hu 1, hu 2, hu 3, mul_div_assoc', div_eq_iff (pow_ne_zero 7 hN)]
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem symbolLeMul_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F)
    (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordinateValuation w g)
    (hm : w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2))) :
    w (4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * w 2 * w 2 * maxWronskianRatio D w g := by
  have hN : maxCoordinateValuation w g ≠ 0 := by rw [← hu 0]; exact (Valuation.ne_zero_iff w).mpr (hg 0)
  have hP : g 1 * g 2 * g 3 ≠ 0 := mul_ne_zero (mul_ne_zero (hg 1) (hg 2)) (hg 3)
  have hsup : ∀ i j, w (coordinateWronskian D g i j) ≤ maxWronskianRatio D w g * maxCoordinateValuation w g ^ 2 := by
    intro i j
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hN)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D g q.1 q.2)) (Finset.mem_univ (i, j))
  have e1 : 4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3) - 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) =
      2 * 2 * (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) /
        (g 1 * g 2 * g 3) := by
    have h1 := hg 1
    have h2 := hg 2
    have h3 := hg 3
    field_simp
    ring
  have hmax : max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2)) ≤
      maxWronskianRatio D w g * maxCoordinateValuation w g ^ 2 * maxCoordinateValuation w g := by
    rw [hu 1, hu 2]
    refine max_le ?_ ?_
    · exact mul_le_mul_of_nonneg_right (hsup 3 1) zero_le'
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hsup 3 2) zero_le'
  have hpos : 0 < maxCoordinateValuation w g * maxCoordinateValuation w g * maxCoordinateValuation w g := by
    have := zero_lt_iff.mpr hN
    positivity
  rw [e1, map_div₀, map_mul, map_mul, map_mul, map_mul, hu 1, hu 2, hu 3, div_le_iff₀ hpos]
  calc w 2 * w 2 * w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3))
      ≤ w 2 * w 2 * (w 2 * (maxWronskianRatio D w g * maxCoordinateValuation w g ^ 2 * maxCoordinateValuation w g)) :=
        mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmax zero_le'))
          zero_le'
    _ = w 2 * w 2 * w 2 * maxWronskianRatio D w g * (maxCoordinateValuation w g * maxCoordinateValuation w g * maxCoordinateValuation w g) := by
        simp only [sq]; ac_rfl

theorem powStrictBound_74 {F : Type} [Field F] (w : Valuation F Γ) (Y L μ m a : F)
    (e : Γ) (h2 : w 2 < 1) (hL : w L = e) (he : e ≠ 0) (hd : w 2 < w (Y ^ 4 - 1))
    (hQ : w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * w (Y ^ 4 - 1)))
    (hε : w (m - a * L) ≤ w 2 * w 2 * w 2 * e)
    (ha : w (a ^ 2 - (Y ^ 8 - 1)) < w (Y ^ 8 - 1)) :
    w (μ + (Y ^ 8 - 1) * L) < w ((Y ^ 8 - 1) * L) := by
  set d := w (Y ^ 4 - 1) with hSubEqD
  have hd0Impl : 0 < d := lt_of_le_of_lt zero_le' hd
  have he0 : 0 < e := zero_lt_iff.mpr he
  have hV : w (Y ^ 8 - 1) = d * d := by
    have e1 : Y ^ 8 - 1 = (Y ^ 4 - 1) * ((Y ^ 4 - 1) + 2) := by ring
    rw [e1, map_mul, Valuation.map_add_eq_of_lt_left _ hd]
  have hwa : w a ≤ d := by
    have h := Valuation.map_eq_of_sub_lt w ha
    rw [map_pow, hV, sq] at h
    by_contra hc
    rw [not_le] at hc
    have h' := mul_self_lt_mul_self (zero_le') hc
    rw [h] at h'
    exact lt_irrefl _ h'
  have h8Impl : w 2 * w 2 * w 2 < d := by
    have h1 : w 2 * w 2 ≤ 1 := mul_le_one' h2.le h2.le
    calc w 2 * w 2 * w 2 ≤ 1 * w 2 := mul_le_mul_of_nonneg_right h1 zero_le'
      _ = w 2 := one_mul _
      _ < d := hd
  have hR : w (L * ((Y ^ 8 - 1) * L)) = d * d * (e * e) := by
    rw [map_mul, map_mul, hV, hL]; ac_rfl
  have hT : L * (μ + (Y ^ 8 - 1) * L) = (m ^ 2 + L * μ) - (a ^ 2 - (Y ^ 8 - 1)) * L ^ 2 -
      2 * a * L * (m - a * L) - (m - a * L) ^ 2 := by ring
  have hee : 0 < e * e := mul_pos he0 he0
  have t1 : w (m ^ 2 + L * μ) < d * d * (e * e) := by
    calc w (m ^ 2 + L * μ) ≤ w 2 * (e ^ 2 * d) := hQ
      _ < d * (e ^ 2 * d) := mul_lt_mul_of_pos_right hd (mul_pos (pow_pos he0 2) hd0Impl)
      _ = d * d * (e * e) := by simp only [sq]; ac_rfl
  have t2 : w ((a ^ 2 - (Y ^ 8 - 1)) * L ^ 2) < d * d * (e * e) := by
    rw [map_mul, map_pow, hL, ← hV, ← sq e]
    exact mul_lt_mul_of_pos_right ha (pow_pos he0 2)
  have t3Impl : w (2 * a * L * (m - a * L)) < d * d * (e * e) := by
    rw [map_mul, map_mul, map_mul, hL]
    calc w 2 * w a * e * w (m - a * L) ≤ w 2 * d * e * (w 2 * w 2 * w 2 * e) := by gcongr
      _ = (w 2 * w 2 * w 2 * w 2) * (d * (e * e)) := by ac_rfl
      _ ≤ (w 2 * w 2 * w 2) * (d * (e * e)) := by
          gcongr
          exact mul_le_of_le_one_right' h2.le
      _ < d * (d * (e * e)) := mul_lt_mul_of_pos_right h8Impl (mul_pos hd0Impl hee)
      _ = d * d * (e * e) := by ac_rfl
  have univPiFinset : w ((m - a * L) ^ 2) < d * d * (e * e) := by
    rw [map_pow, sq]
    calc w (m - a * L) * w (m - a * L) ≤ (w 2 * w 2 * w 2 * e) * (w 2 * w 2 * w 2 * e) :=
          mul_le_mul' hε hε
      _ = ((w 2 * w 2 * w 2) * (w 2 * w 2 * w 2)) * (e * e) := by ac_rfl
      _ < (d * d) * (e * e) :=
          mul_lt_mul_of_pos_right (mul_self_lt_mul_self zero_le' h8Impl) hee
  have hlt : w (L * (μ + (Y ^ 8 - 1) * L)) < w (L * ((Y ^ 8 - 1) * L)) := by
    rw [hR, hT]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ univPiFinset)
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ t3Impl)
    exact lt_of_le_of_lt (w.map_sub _ _) (max_lt t1 t2)
  rw [map_mul, map_mul w L ((Y ^ 8 - 1) * L), hL] at hlt
  exact (mul_lt_mul_iff_right₀ he0).mp hlt

theorem lamStrictBound_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (g : Fin 4 → F) (X : Γ)
    (h2 : w 2 < 1) (hg : ∀ k, g k ≠ 0) (hu : ∀ k, w (g k) = maxCoordinateValuation w g)
    (hla : w (lam D g) = maxWronskianRatio D w g) (hAlgebraMapNeZero : lam D g ≠ 0) (hPowStrictBound_3 : w 2 < w ((g 2 / g 3) ^ 4 - 1))
    (hX : X = maxWronskianRatio D w g ^ 2 * w ((g 2 / g 3) ^ 4 - 1)) (hnuImpl : derivativeInProof_2 D w δ g ≤ w 2 * X)
    (hm : w (deletedCoordinateMinor D g (δ ∘ g) 0 - g 1 * g 2 * g 3 * symbol D δ (g 2 / g 3) (g 1 / g 3)) ≤
      w 2 * max (w (coordinateWronskian D g 3 1) * w (g 2)) (w (g 1) * w (coordinateWronskian D g 3 2)))
    (ha : w ((4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) ^ 2 - ((g 2 / g 3) ^ 8 - 1)) <
      w ((g 2 / g 3) ^ 8 - 1)) :
    w (D (g 2 / g 3) / (g 2 / g 3) + ((g 2 / g 3) ^ 8 - 1) * lam D g) <
      w (((g 2 / g 3) ^ 8 - 1) * lam D g) := by
  have hQ := derivativeEqLam D w δ g hg hu
  rw [hQ, hX] at hnuImpl
  have hε := symbolLeMul_3 D w δ g hg hu hm
  have hL : 4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g * lam D g =
      4 * symbol D δ (g 2 / g 3) (g 1 / g 3) := div_mul_cancel₀ _ hAlgebraMapNeZero
  refine powStrictBound_74 w (g 2 / g 3) (lam D g) (D (g 2 / g 3) / (g 2 / g 3))
    (4 * deletedCoordinateMinor D g (δ ∘ g) 0 / (g 1 * g 2 * g 3))
    (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) (maxWronskianRatio D w g) h2 hla ?_ hPowStrictBound_3 hnuImpl ?_ ha
  · rw [← hla]; exact (Valuation.ne_zero_iff w).mpr hAlgebraMapNeZero
  · rw [hL]; exact hε

theorem subIdentity_288 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    D (x / y) / (x / y) = D x / x - D y / y := by
  have h := D.leibniz (x / y) y
  rw [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem powIdentity_541 {F : Type} [Field F] (w : Valuation F Γ) (x : F)
    (hx : w (x - 1) < 1) : w x = 1 ∧ w (x ^ 8 - 1) < 1 := by
  have h1 : w x = 1 := by
    have := Valuation.map_eq_of_sub_lt w (x := (1 : F)) (y := x) (by rwa [map_one])
    rwa [map_one] at this
  refine ⟨h1, ?_⟩
  rw [← geom_sum_mul x 8, map_mul]
  have hs : w (∑ i ∈ Finset.range 8, x ^ i) ≤ 1 := by
    apply Valuation.map_sum_le
    intro i _
    rw [map_pow, h1, one_pow]
  calc w (∑ i ∈ Finset.range 8, x ^ i) * w (x - 1) ≤ 1 * w (x - 1) := by gcongr
    _ < 1 := by rwa [one_mul]

theorem powIdentity_631 {F : Type} [Field F] (c0 c1 c2 c3Impl hLNonneg L1 L2 SubmoduleFinrankCondition : F)
    (h : c0 ^ 8 + c3Impl ^ 8 = c1 ^ 8 + c2 ^ 8)
    (hD : c0 ^ 8 * hLNonneg + c3Impl ^ 8 * SubmoduleFinrankCondition = c1 ^ 8 * L1 + c2 ^ 8 * L2) :
    c2 ^ 8 * (L2 - SubmoduleFinrankCondition) - c0 ^ 8 * (hLNonneg - L1) = (c0 ^ 8 - c1 ^ 8) * (L1 - SubmoduleFinrankCondition) := by
  linear_combination (-1 : F) * hD + SubmoduleFinrankCondition * h

theorem mulEqZero_62 {F : Type} [Field F] (c0 c1 c2 c3Impl d0 d1 d2 d3 : F)
    (h2 : (2 : F) = 0) (hc3 : c3Impl = -(c0 + c1 + c2)) (hD3EqAdd : d3 = -(d0 + d1 + d2)) :
    (c3Impl * d1 - c1 * d3) * (c2 - c3Impl) * (c0 - c1) - c1 * (c3Impl * d2 - c2 * d3) * (c0 - c1) +
      c3Impl * (c1 * d0 - c0 * d1) * (c2 - c3Impl) = 0 := by
  subst hc3 hD3EqAdd
  linear_combination
    c1 * (c0 + c1 + c2) * (c0 * d1 + c0 * d2 - c1 * d0 - c1 * d2 - c2 * d0 + c2 * d1) * h2

theorem lamInProof_62 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1)
    (hB : w (c 2 / c 3 - 1) < 1) (hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1)
    (bInProof_3 : w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) <
      w (((c 2 / c 3) ^ 8 - 1) * lam D c))
    (hABound_2 : w (D (existsFrameFlat c 2 / existsFrameFlat c 3) / (existsFrameFlat c 2 / existsFrameFlat c 3) +
        ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) * lam D (existsFrameFlat c)) <
      w (((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) * lam D (existsFrameFlat c))) :
    False := by
  have hNeInProof := hs.ne
  have hc0 := hNeInProof 0
  have hc1 := hNeInProof 1
  have hc2Impl := hNeInProof 2
  have hc3 := hNeInProof 3
  have hac : existsFrameFlat c 2 / existsFrameFlat c 3 = c 0 / c 1 := by simp [existsFrameFlat]
  have hLamIdentity_40 : lam D (existsFrameFlat c) = - lam D c := by
    simp only [lam, coordinateWronskian, existsFrameFlat]
    simp
    ring
  rw [hac, hLamIdentity_40] at hABound_2
  rw [hac] at hA
  have hlam : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam coordinateWronskian
    field_simp
  obtain ⟨hB1, sumFinsuppEquivProdFinsuppInProof_3⟩ := powIdentity_541 w (c 2 / c 3) hB
  obtain ⟨hA1, tailInProof_5⟩ := powIdentity_541 w (c 0 / c 1) hA
  by_cases hMulMemLattice_2 : (2 : F) = 0
  · have hsq : ∀ x y : F, (x + y) ^ 2 = x ^ 2 + y ^ 2 := fun x y => by
      linear_combination x * y * hMulMemLattice_2
    have hPowEqOnePow : ∀ x y : F, (x + y) ^ 8 = x ^ 8 + y ^ 8 := fun x y => by
      have e : (x + y) ^ 8 = (((x + y) ^ 2) ^ 2) ^ 2 := by ring
      rw [e, hsq, hsq, hsq]
      ring
    have hPowEqInvAnti_2 : (c 0 + c 1 + c 2 + c 3) ^ 8 = 0 := by
      rw [hPowEqOnePow, hPowEqOnePow, hPowEqOnePow]
      linear_combination hs.eq + (c 1 ^ 8 + c 2 ^ 8) * hMulMemLattice_2
    have hs0 : c 0 + c 1 + c 2 + c 3 = 0 := pow_eq_zero_iff (n := 8) (by norm_num) |>.1 hPowEqInvAnti_2
    have hLinearCombinationIdentity_5 : c 3 = -(c 0 + c 1 + c 2) := by linear_combination hs0
    have hDs : D (c 3) = -(D (c 0) + D (c 1) + D (c 2)) := by
      have h := congrArg D hs0
      simp only [map_add, map_zero] at h
      linear_combination h
    have hP := mulEqZero_62 (c 0) (c 1) (c 2) (c 3) (D (c 0)) (D (c 1)) (D (c 2))
      (D (c 3)) hMulMemLattice_2 hLinearCombinationIdentity_5 hDs
    have hidImpl : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) =
        D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
          -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) := by
      have e : lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1) -
          (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1) +
            -(D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1))) =
          ((c 3 * D (c 1) - c 1 * D (c 3)) * (c 2 - c 3) * (c 0 - c 1) -
            c 1 * (c 3 * D (c 2) - c 2 * D (c 3)) * (c 0 - c 1) +
            c 3 * (c 1 * D (c 0) - c 0 * D (c 1)) * (c 2 - c 3)) / (c 1 * c 3) ^ 2 := by
        rw [hlam, subIdentity_288 D _ _ hc2Impl hc3, subIdentity_288 D _ _ hc0 hc1]
        field_simp
        ring
      rw [hP, zero_div] at e
      exact sub_eq_zero.mp e
    have hPowIdentity_704 : (c 2 / c 3) ^ 8 - 1 = (c 2 / c 3 - 1) ^ 8 := by
      have h := hPowEqOnePow (c 2 / c 3) (-1)
      linear_combination (-1 : F) * h - hMulMemLattice_2
    have hPowIdentity_915 : (c 0 / c 1) ^ 8 - 1 = (c 0 / c 1 - 1) ^ 8 := by
      have h := hPowEqOnePow (c 0 / c 1) (-1)
      linear_combination (-1 : F) * h - hMulMemLattice_2
    rw [hPowIdentity_704] at bInProof_3
    rw [hPowIdentity_915] at hABound_2
    have hmuImpl : w (D (c 2 / c 3) / (c 2 / c 3)) = w ((c 2 / c 3 - 1) ^ 8 * lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 2 / c 3 - 1) ^ 8 * lam D c))
        (y := D (c 2 / c 3) / (c 2 / c 3)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact bInProof_3)
      rwa [Valuation.map_neg] at h
    have hnuImpl : w (D (c 0 / c 1) / (c 0 / c 1)) = w ((c 0 / c 1 - 1) ^ 8 * -lam D c) := by
      have h := Valuation.map_eq_of_sub_lt w (x := -((c 0 / c 1 - 1) ^ 8 * -lam D c))
        (y := D (c 0 / c 1) / (c 0 / c 1)) (by rw [sub_neg_eq_add, Valuation.map_neg]; exact hABound_2)
      rwa [Valuation.map_neg] at h
    have logInProof_161 : (c 2 / c 3 - 1) ^ 8 * lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' bInProof_3)
    have hExpLeMul_4 : (c 0 / c 1 - 1) ^ 8 * -lam D c ≠ 0 :=
      (Valuation.pos_iff w).1 (lt_of_le_of_lt zero_le' hABound_2)
    have hY0Impl : c 2 / c 3 - 1 ≠ 0 := fun h => logInProof_161 (by rw [h]; ring)
    have hClosedBallMembership : c 0 / c 1 - 1 ≠ 0 := fun h => hExpLeMul_4 (by rw [h]; ring)
    have hAlgebraMapNeZero : lam D c ≠ 0 := fun h => logInProof_161 (by rw [h]; ring)
    have hZImpl : 0 < w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) :=
      (Valuation.pos_iff w).2 (mul_ne_zero (mul_ne_zero hAlgebraMapNeZero hY0Impl) hClosedBallMembership)
    have hPowEqPowLtOne : w (c 2 / c 3 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hB (by norm_num)
    have hPowEqPowLtOne_2 : w (c 0 / c 1 - 1) ^ 7 < 1 := pow_lt_one₀ zero_le' hA (by norm_num)
    have t1 : w (D (c 2 / c 3) / (c 2 / c 3) * (c 2 / c 3) * (c 0 / c 1 - 1)) =
        w (c 2 / c 3 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hmuImpl, hB1, map_mul, map_pow, map_mul, map_mul, pow_succ, mul_one]
      ac_rfl
    have t2 : w (D (c 0 / c 1) / (c 0 / c 1) * (c 0 / c 1) * (c 2 / c 3 - 1)) =
        w (c 0 / c 1 - 1) ^ 7 * w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      rw [map_mul, map_mul, hnuImpl, hA1, map_mul, map_pow, Valuation.map_neg, map_mul, map_mul,
        pow_succ, mul_one]
      ac_rfl
    have hlt : w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) <
        w (lam D c * (c 2 / c 3 - 1) * (c 0 / c 1 - 1)) := by
      conv_lhs => rw [hidImpl]
      refine Valuation.map_add_lt w ?_ ?_
      · rw [t1]
        exact mul_lt_of_lt_one_left hZImpl hPowEqPowLtOne
      · rw [Valuation.map_neg, t2]
        exact mul_lt_of_lt_one_left hZImpl hPowEqPowLtOne_2
    exact lt_irrefl _ hlt
  have h8Impl : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 hMulMemLattice_2
  have hI : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) - c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1)) =
      eighthPowerDifference c * lam D c := by
    rw [subIdentity_288 D _ _ (hNeInProof 2) (hNeInProof 3),
      subIdentity_288 D _ _ (hNeInProof 0) (hNeInProof 1), hlam]
    unfold eighthPowerDifference
    apply powIdentity_631 _ _ _ _ _ _ _ _ hs.eq
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    have e : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := fun i => by
      field_simp [hNeInProof i]
    rw [e, e, e, e]
    apply mul_left_cancel₀ h8Impl
    norm_num at hD
    linear_combination hD
  have hbe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination hs.eq
  have hCBound_2 : c 2 ^ 8 * ((c 2 / c 3) ^ 8 - 1) = (c 2 / c 3) ^ 8 * eighthPowerDifference c := by
    rw [hbe]
    field_simp
  have hCNotMemAdjoin : c 0 ^ 8 * ((c 0 / c 1) ^ 8 - 1) = (c 0 / c 1) ^ 8 * eighthPowerDifference c := by
    unfold eighthPowerDifference
    field_simp
  have eB : c 2 ^ 8 * (((c 2 / c 3) ^ 8 - 1) * lam D c) = (c 2 / c 3) ^ 8 * (eighthPowerDifference c * lam D c) := by
    linear_combination lam D c * hCBound_2
  have eA : c 0 ^ 8 * (((c 0 / c 1) ^ 8 - 1) * -lam D c) =
      -((c 0 / c 1) ^ 8 * (eighthPowerDifference c * lam D c)) := by
    linear_combination -lam D c * hCNotMemAdjoin
  have hp2 : 0 < w (c 2 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNeInProof 2))
  have hp0 : 0 < w (c 0 ^ 8) := (Valuation.pos_iff w).2 (pow_ne_zero 8 (hNeInProof 0))
  have hw1 : w (c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c)) <
      w (eighthPowerDifference c * lam D c) := by
    calc _ = w (c 2 ^ 8) * w (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) :=
          map_mul _ _ _
      _ < w (c 2 ^ 8) * w (((c 2 / c 3) ^ 8 - 1) * lam D c) := mul_lt_mul_of_pos_left bInProof_3 hp2
      _ = w (eighthPowerDifference c * lam D c) := by
          rw [← map_mul, eB, map_mul, map_pow, hB1, one_pow, one_mul]
  have hw2Impl : w (c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) <
      w (eighthPowerDifference c * lam D c) := by
    calc _ = w (c 0 ^ 8) * w (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c) :=
          map_mul _ _ _
      _ < w (c 0 ^ 8) * w (((c 0 / c 1) ^ 8 - 1) * -lam D c) := mul_lt_mul_of_pos_left hABound_2 hp0
      _ = w (eighthPowerDifference c * lam D c) := by
          rw [← map_mul, eA, Valuation.map_neg, map_mul, map_pow, hA1, one_pow, one_mul]
  have key : eighthPowerDifference c * lam D c =
      c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3) + ((c 2 / c 3) ^ 8 - 1) * lam D c) +
      -(c 0 ^ 8 * (D (c 0 / c 1) / (c 0 / c 1) + ((c 0 / c 1) ^ 8 - 1) * -lam D c)) +
      -((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (eighthPowerDifference c * lam D c)) := by
    linear_combination (-1 : F) * hI - lam D c * hCBound_2 - lam D c * hCNotMemAdjoin
  have hpos : 0 < w (eighthPowerDifference c * lam D c) := lt_of_le_of_lt zero_le' hw1
  have hsum : w (2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) < 1 :=
    Valuation.map_add_lt w (Valuation.map_add_lt w h2 tailInProof_5) sumFinsuppEquivProdFinsuppInProof_3
  have h3 : w ((2 + ((c 0 / c 1) ^ 8 - 1) + ((c 2 / c 3) ^ 8 - 1)) * (eighthPowerDifference c * lam D c)) <
      w (eighthPowerDifference c * lam D c) := by
    rw [map_mul]
    exact mul_lt_of_lt_one_left hpos hsum
  have hlt : w (eighthPowerDifference c * lam D c) < w (eighthPowerDifference c * lam D c) := by
    conv_lhs => rw [key]
    refine Valuation.map_add_lt w (Valuation.map_add_lt w hw1 ?_) ?_
    · rwa [Valuation.map_neg]
    · rwa [Valuation.map_neg]
  exact lt_irrefl _ hlt

theorem mIdentity_39 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (M : Γ)
    (hx : w x = M) (hy : w y ≤ M) (h : w (x ^ 8 - y ^ 8) < M ^ 8) : w y = M := by
  by_contra hNeInProof
  have hlt : w y < M := lt_of_le_of_ne hy hNeInProof
  have h8Impl : w (y ^ 8) < w (x ^ 8) := by
    rw [map_pow, map_pow, hx]
    exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
  rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, hx] at h
  exact lt_irrefl _ h

theorem oneLeAdd_5 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (hx : 1 ≤ w x) (hy : w y < 1) : 1 ≤ w (x + y) := by
  rw [Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le hy hx)]
  exact hx

theorem subLtOne_16 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h2 : w 2 < 1) (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc
  rw [not_lt] at hc
  have t2 : ∀ k : ℕ, w (-(2 * A ^ k)) < 1 := by
    intro k
    rw [Valuation.map_neg, map_mul, map_pow, hA, one_pow, mul_one]
    exact h2
  have h1 : 1 ≤ w (A + 1) := by
    have := oneLeAdd_5 w (A - 1) 2 hc h2
    rwa [show A - 1 + 2 = A + 1 by ring] at this
  have h1Impl : 1 ≤ w ((A + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ h1
  have hq : 1 ≤ w (A ^ 2 + 1) := by
    have := oneLeAdd_5 w _ _ h1Impl (t2 1)
    rwa [show (A + 1) ^ 2 + -(2 * A ^ 1) = A ^ 2 + 1 by ring] at this
  have hq' : 1 ≤ w ((A ^ 2 + 1) ^ 2) := by
    rw [map_pow]
    exact one_le_pow₀ hq
  have ho : 1 ≤ w (A ^ 4 + 1) := by
    have := oneLeAdd_5 w _ _ hq' (t2 2)
    rwa [show (A ^ 2 + 1) ^ 2 + -(2 * A ^ 2) = A ^ 4 + 1 by ring] at this
  have e : A ^ 8 - 1 = (A - 1) * (A + 1) * (A ^ 2 + 1) * (A ^ 4 + 1) := by ring
  rw [e, map_mul, map_mul, map_mul] at h8Impl
  exact absurd h8Impl (not_lt.mpr (one_le_mul (one_le_mul (one_le_mul hc h1) hq) ho))

theorem addLtE_2 {F : Type} [Field F] (w : Valuation F Γ) (m e : Γ) (x y : F)
    (hx : w x * m < e) (hy : w y * m < e) : w (x + y) * m < e := by
  rcases le_total (w x) (w y) with h | h
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w h le_rfl) zero_le) hy
  · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Valuation.map_add_le w le_rfl h) zero_le) hx


theorem lamIdentity_128 {K F : Type} [Field K] [Field F] [Algebra K F] (h8Impl : (2 : F) ≠ 0)
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1)
    (hem : firstPairValuationRatio w c < 1) (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c) (hB1 : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) :
    w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 2) = maxCoordinateValuation w c ∧
      w (c 3) = maxCoordinateValuation w c ∧ w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1 ∧
      w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c ∧
      w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c := by
  have hNeInProof := hs.ne
  have hpos : ∀ i, 0 < w (c i) := fun i =>
    zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hNeInProof i))
  have hle : ∀ i, w (c i) ≤ maxCoordinateValuation w c := fun i =>
    Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ i)
  have inlInr : 0 < maxCoordinateValuation w c := lt_of_lt_of_le (hpos 2) (hle 2)
  have hMN : max (w (c 0)) (w (c 1)) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio
    rw [div_mul_cancel₀ _ inlInr.ne']
  have hMLtN : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
    have h := hem
    unfold firstPairValuationRatio at h
    have := (div_lt_iff₀ inlInr).mp h
    rwa [one_mul] at this
  have hbe : w (eighthPowerDifference c) < (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 := by
    have h := hB1
    unfold eighthPowerGapRatio at h
    rw [mul_pow]
    exact (div_lt_iff₀ (pow_pos inlInr 8)).mp h
  have hPowEqLtOfLeOfNe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination hs.eq
  have hEquivPermEqLtTrans : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    refine lt_trans hbe (pow_lt_pow_left₀ ?_ zero_le (by norm_num))
    rw [← hMN]
    exact hMLtN
  have h4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  obtain ⟨k, -, hk⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (fun i => w (c i))
  have hk' : maxCoordinateValuation w c = w (c k) := hk
  have h23 : w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
    rcases h4 k with rfl | rfl | rfl | rfl
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_left _ _) hMLtN))
    · exact absurd hk' (ne_of_gt (lt_of_le_of_lt (le_max_right _ _) hMLtN))
    · refine ⟨hk'.symm, mIdentity_39 w (c 2) (c 3) _ hk'.symm (hle 3) ?_⟩
      rw [← hPowEqLtOfLeOfNe]
      exact hEquivPermEqLtTrans
    · refine ⟨mIdentity_39 w (c 3) (c 2) _ hk'.symm (hle 2) ?_, hk'.symm⟩
      rw [Valuation.map_sub_swap, ← hPowEqLtOfLeOfNe]
      exact hEquivPermEqLtTrans
  have h01Impl : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c ∧ w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    have hb' : w (c 0 ^ 8 - c 1 ^ 8) < (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 := hbe
    rcases le_total (w (c 0)) (w (c 1)) with h | h
    · have e1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by rw [← hMN, max_eq_right h]
      refine ⟨mIdentity_39 w (c 1) (c 0)                        _ e1 (by rw [← e1]; exact h) ?_, e1⟩
      rw [Valuation.map_sub_swap]
      exact hb'
    · have e0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c := by rw [← hMN, max_eq_left h]
      exact ⟨e0, mIdentity_39 w (c 0) (c                        1) _ e0 (by rw [← e0]; exact h) hb'⟩
  have hM0Impl : 0 < firstPairValuationRatio w c * maxCoordinateValuation w c := by
    rw [← h01Impl.1]
    exact hpos 0
  have hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1 := by
    have hac : existsFrameFlat c 2 / existsFrameFlat c 3 = c 0 / c 1 := rfl
    rw [hac]
    apply subLtOne_16 w _ h2
    · rw [map_div₀, h01Impl.1, h01Impl.2, div_self hM0Impl.ne']
    · have e8 : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
        unfold eighthPowerDifference
        have := hNeInProof 1
        field_simp
      rw [e8, map_div₀, map_pow, h01Impl.2, div_lt_iff₀ (pow_pos hM0Impl 8), one_mul]
      exact hbe
  have hplImpl : ∀ i j, coordinateWronskian D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
    intro i j
    have := hNeInProof i
    have := hNeInProof j
    unfold coordinateWronskian
    field_simp
  have hlam : lam D c = D (c 1) / c 1 - D (c 3) / c 3 := by
    unfold lam
    rw [hplImpl]
    have := hNeInProof 1
    have := hNeInProof 3
    field_simp
  have hmuImpl : D (c 2 / c 3) / (c 2 / c 3) = D (c 2) / c 2 - D (c 3) / c 3 := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    have := hNeInProof 2
    have := hNeInProof 3
    field_simp
  have hPowEqOnePow : (8 : F) ≠ 0 := by
    have e : (8 : F) = 2 * 2 * 2 := by norm_num
    rw [e]
    exact mul_ne_zero (mul_ne_zero h8Impl h8Impl) h8Impl
  have hclImpl : ∀ i, c i ^ 8 * (D (c i) / c i) = c i ^ 7 * D (c i) := by
    intro i
    have := hNeInProof i
    field_simp
  have hI : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    have hD := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
    norm_num at hD
    rw [hclImpl, hclImpl, hclImpl, hclImpl]
    apply mul_left_cancel₀ hPowEqOnePow
    linear_combination hD
  have hI2 : c 2 ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) =
      c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1) + eighthPowerDifference c * lam D c := by
    rw [hmuImpl, hlam]
    unfold eighthPowerDifference
    linear_combination (-1 : F) * hI + (D (c 3) / c 3) * hs.eq
  obtain ⟨hc2Impl, hc3⟩ := h23
  obtain ⟨hc0, hc1⟩ := h01Impl
  have hN2 : 0 < maxCoordinateValuation w c ^ 2 := pow_pos inlInr 2
  have hm0 : 0 < firstPairValuationRatio w c := by
    refine zero_lt_iff.mpr (fun h0 => ?_)
    rw [h0, zero_mul] at hM0Impl
    exact lt_irrefl _ hM0Impl
  have hS : (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) =
      maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ hN2.ne']
  have hPowIdentity_792 : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := fun i j => by
    rw [← hS]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have expInProof_154 : w (lam D c) * firstPairValuationRatio w c * maxCoordinateValuation w c ^ 2 = w (coordinateWronskian D c 3 1) := by
    rw [hplImpl, map_mul, map_mul, hc3, hc1, ← hlam, sq]
    ac_rfl
  have hLLeM : w (lam D c) * firstPairValuationRatio w c ≤ maxWronskianRatio D w c := by
    have := hPowIdentity_792 3 1
    rw [← expInProof_154, mul_le_mul_iff_left₀ hN2] at this
    exact this
  have hL0Impl : 0 < w (lam D c) := by
    refine zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr ?_)
    unfold lam
    exact div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hnuImpl : w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairValuationRatio w c < maxWronskianRatio D w c := by
    have h := hpn
    unfold firstWronskianRatio at h
    rw [div_lt_iff₀ hN2, hplImpl, map_mul, map_mul, hc0, hc1, Valuation.map_sub_swap] at h
    have e1 : firstPairValuationRatio w c * maxCoordinateValuation w c * (firstPairValuationRatio w c * maxCoordinateValuation w c) * w (D (c 0) / c 0 - D (c 1) / c 1) =
        (w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairValuationRatio w c) * (firstPairValuationRatio w c * maxCoordinateValuation w c ^ 2) := by
      rw [sq]
      ac_rfl
    have e2 : firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 = maxWronskianRatio D w c * (firstPairValuationRatio w c * maxCoordinateValuation w c ^ 2) := by ac_rfl
    rw [e1, e2, mul_lt_mul_iff_left₀ (mul_pos hm0 hN2)] at h
    exact h
  have hPBound_5 : ∀ x : Γ, x ^ 8 = x * x ^ 7 := fun x => pow_succ' x 7
  have hPowEqBy_569 : w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c := by
    have T1 : w (c 0 ^ 8 * (D (c 0) / c 0 - D (c 1) / c 1)) <
        firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 := by
      rw [map_mul, map_pow, hc0]
      have e1 : (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 * w (D (c 0) / c 0 - D (c 1) / c 1) =
          (w (D (c 0) / c 0 - D (c 1) / c 1) * firstPairValuationRatio w c) * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := by
        rw [mul_pow, hPBound_5 (firstPairValuationRatio w c)]
        simp only [mul_comm, mul_left_comm, mul_assoc]
      have e2 : firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 =
          maxWronskianRatio D w c * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := by ac_rfl
      rw [e1, e2]
      exact mul_lt_mul_of_pos_right hnuImpl (mul_pos (pow_pos hm0 7) (pow_pos inlInr 8))
    have T2Impl : w (eighthPowerDifference c * lam D c) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 := by
      rw [map_mul]
      calc w (eighthPowerDifference c) * w (lam D c) < (firstPairValuationRatio w c * maxCoordinateValuation w c) ^ 8 * w (lam D c) :=
            mul_lt_mul_of_pos_right hbe hL0Impl
        _ = (w (lam D c) * firstPairValuationRatio w c) * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := by
            rw [mul_pow, hPBound_5 (firstPairValuationRatio w c)]
            simp only [mul_comm, mul_left_comm, mul_assoc]
        _ ≤ maxWronskianRatio D w c * (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 8) := mul_le_mul_of_nonneg_right hLLeM zero_le
        _ = firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 := by ac_rfl
    have h := Valuation.map_add_lt w T1 T2Impl
    rw [← hI2, map_mul, map_pow, hc2Impl] at h
    have e3Impl : firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 8 * (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) := by
      ac_rfl
    rw [e3Impl, mul_lt_mul_iff_right₀ (pow_pos inlInr 8)] at h
    exact h
  have hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c := by
    refine le_antisymm hLLeM (not_lt.mp fun hlt => ?_)
    have he0 : 0 < maxWronskianRatio D w c := lt_of_le_of_lt zero_le hlt
    have hmu1 : w (D (c 2 / c 3) / (c 2 / c 3)) < maxWronskianRatio D w c :=
      lt_of_lt_of_le hPowEqBy_569 (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le hem.le))
    have hrep : ∀ i, ∃ x, D (c i) / c i = D (c 3) / c 3 + x ∧ w x * firstPairValuationRatio w c < maxWronskianRatio D w c := by
      intro i
      rcases h4 i with rfl | rfl | rfl | rfl
      · refine ⟨lam D c + (D (c 0) / c 0 - D (c 1) / c 1), by rw [hlam]; ring, ?_⟩
        exact addLtE_2 w _ _ _ _ hlt hnuImpl
      · exact ⟨lam D c, by rw [hlam]; ring, hlt⟩
      · refine ⟨D (c 2 / c 3) / (c 2 / c 3), by rw [hmuImpl]; ring, ?_⟩
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hem.le) hmu1
      · refine ⟨0, by ring, ?_⟩
        rw [map_zero, zero_mul]
        exact he0
    have hd : ∀ i j, w (D (c j) / c j - D (c i) / c i) * firstPairValuationRatio w c < maxWronskianRatio D w c := by
      intro i j
      obtain ⟨x, hx, hxw⟩ := hrep i
      obtain ⟨y, hy, hyw⟩ := hrep j
      rw [hx, hy, show D (c 3) / c 3 + y - (D (c 3) / c 3 + x) = y + -x by ring]
      exact addLtE_2 w _ _ _ _ hyw (by rwa [Valuation.map_neg])
    have hA1 : ∀ i j, (i = 0 ∨ i = 1) → w (coordinateWronskian D c i j) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro i j hi
      have hci : w (c i) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
        rcases hi with rfl | rfl <;> assumption
      rw [hplImpl, map_mul, map_mul, hci]
      calc firstPairValuationRatio w c * maxCoordinateValuation w c * w (c j) * w (D (c j) / c j - D (c i) / c i)
          ≤ firstPairValuationRatio w c * maxCoordinateValuation w c * maxCoordinateValuation w c * w (D (c j) / c j - D (c i) / c i) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hle j) zero_le) zero_le
        _ = (w (D (c j) / c j - D (c i) / c i) * firstPairValuationRatio w c) * maxCoordinateValuation w c ^ 2 := by
            rw [sq]
            ac_rfl
        _ < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := mul_lt_mul_of_pos_right (hd i j) hN2
    have hMulMemAdjoin : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D c j i) := by
      intro i j
      rw [show coordinateWronskian D c i j = -coordinateWronskian D c j i by unfold coordinateWronskian; ring, Valuation.map_neg]
    have hMulEqZeroIdentity_2 : w (coordinateWronskian D c 2 3) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      rw [hplImpl, map_mul, map_mul, hc2Impl, hc3, Valuation.map_sub_swap, ← hmuImpl]
      have e4 : maxCoordinateValuation w c * maxCoordinateValuation w c * w (D (c 2 / c 3) / (c 2 / c 3)) =
          w (D (c 2 / c 3) / (c 2 / c 3)) * maxCoordinateValuation w c ^ 2 := by
        rw [sq]
        ac_rfl
      rw [e4]
      exact mul_lt_mul_of_pos_right hmu1 hN2
    have hz : ∀ i, w (coordinateWronskian D c i i) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      intro i
      rw [show coordinateWronskian D c i i = 0 by unfold coordinateWronskian; ring, map_zero]
      exact mul_pos he0 hN2
    have key : ∀ q ∈ (Finset.univ : Finset (Fin 4 × Fin 4)),
        w (coordinateWronskian D c q.1 q.2) < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      rintro ⟨i, j⟩ -
      show w (coordinateWronskian D c i j) < _
      rcases h4 i with rfl | rfl | rfl | rfl
      · exact hA1 0 j (Or.inl rfl)
      · exact hA1 1 j (Or.inr rfl)
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hMulMemAdjoin]
          exact hA1 0 2 (Or.inl rfl)
        · rw [hMulMemAdjoin]
          exact hA1 1 2 (Or.inr rfl)
        · exact hz 2
        · exact hMulEqZeroIdentity_2
      · rcases h4 j with rfl | rfl | rfl | rfl
        · rw [hMulMemAdjoin]
          exact hA1 0 3 (Or.inl rfl)
        · rw [hMulMemAdjoin]
          exact hA1 1 3 (Or.inr rfl)
        · rw [hMulMemAdjoin]
          exact hMulEqZeroIdentity_2
        · exact hz 3
    have hlt2 := (Finset.sup_lt_iff (lt_of_le_of_lt bot_le (mul_pos he0 hN2))).mpr key
    rw [hS] at hlt2
    exact lt_irrefl _ hlt2
  exact ⟨hc0, hc1, hc2Impl, hc3, hA, hla, hPowEqBy_569⟩

theorem lamIdentity_72 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) : lam D (existsFrameFlat c) = -lam D c := by
  have h1 : existsFrameFlat c 1 = c 3 := rfl
  have h3 : existsFrameFlat c 3 = c 1 := rfl
  simp only [lam, coordinateWronskian, h1, h3]
  ring

theorem powIff_70 {x y : Γ} : x ^ 2 ≤ y ^ 2 ↔ x ≤ y :=
  pow_le_pow_iff_left₀ (zero_le ..) (zero_le ..) two_ne_zero

theorem powIff_43 {x y : Γ} : x ^ 2 < y ^ 2 ↔ x < y := by
  simp only [lt_iff_not_ge, powIff_70]

theorem powIdentity_443 {F : Type} [Field F] (w : Valuation F Γ) (A : F)
    (h : w 4 < w (A ^ 8 - 1)) : w 2 < w (A ^ 4 - 1) ∧ w (A ^ 8 - 1) = w (A ^ 4 - 1) ^ 2 := by
  have e8 : A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) := by ring
  have e4 : (4 : F) = 2 * 2 := by norm_num
  have hd : w 2 < w (A ^ 4 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h1 : w ((A ^ 4 - 1) + 2) ≤ w 2 := w.map_add_le hle le_rfl
    have h2 : w (A ^ 8 - 1) ≤ w 4 := by
      rw [e8, map_mul, e4, map_mul]
      exact mul_le_mul' hle h1
    exact absurd h (not_lt.mpr h2)
  refine ⟨hd, ?_⟩
  rw [e8, map_mul, w.map_add_eq_of_lt_left hd, sq]


theorem powEqLam {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : firstPairValuationRatio w c < 1) (hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c)
    (hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1) (hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c)
    (hmuImpl : w (D (c 2 / c 3) / (c 2 / c 3)) < firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c)
    (hpos : weightedWronskianRatio D w c = X ^ 2) (hlt : w 4 * firstPairValuationRatio w c ^ 8 < eighthPowerGapRatio w c)
    (hB2 : w (equivPermLam_2 D δ c) ^ 2 < X ^ 2)
    (hcc : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c))
      (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c))) :
    w 2 < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) ∧
      X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) ∧
      w (equivPermLam_2 D δ (existsFrameFlat c)) < w ((existsFrameFlat c 3 / existsFrameFlat c 1) ^ 4 * lam D (existsFrameFlat c) ^ 2) *
        w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
  have hNeInProof := hs.ne
  have hCoeffEqPosOfNeZero := hNeInProof 0
  have hOneLeC_3 := hNeInProof 1
  have hC2NeNonZeroDivisors := hNeInProof 2
  have hSingle := hNeInProof 3
  have e2 : existsFrameFlat c 2 = c 0 := rfl
  have e3Impl : existsFrameFlat c 3 = c 1 := rfl
  have e1 : existsFrameFlat c 1 = c 3 := rfl
  rw [e2, e3Impl] at hA
  rw [e2, e3Impl, e1, lamIdentity_72]
  have hnA : maxCoordinateValuation w c ≠ 0 := by rw [← hc3]; exact (Valuation.ne_zero_iff w).mpr hSingle
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by
    intro h
    apply (Valuation.ne_zero_iff w).mpr hOneLeC_3
    rw [hc1, h, zero_mul]
  have symbolInProof_4 : 0 < firstPairValuationRatio w c := lt_of_le_of_ne (zero_le ..) (Ne.symm hEmNeZero)
  have hMapDivIdentity_7 : w (c 1 / c 3) = firstPairValuationRatio w c := by
    rw [map_div₀, hc1, hc3, mul_div_cancel_right₀ _ hnA]
  have hMapDivIdentity_10 : w (c 3 / c 1) * firstPairValuationRatio w c = 1 := by
    rw [← hMapDivIdentity_7, ← map_mul, div_mul_div_comm, mul_comm (c 3) (c 1),
      div_self (mul_ne_zero hOneLeC_3 hSingle), map_one]
  have hwB : w (c 2 / c 3) = 1 := by rw [map_div₀, hc2Impl, hc3, div_self hnA]
  have hbe : eighthPowerDifference c = c 1 ^ 8 * ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerDifference, div_pow, mul_sub, mul_div_cancel₀ _ (pow_ne_zero 8 hOneLeC_3), mul_one]
  have hnb : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 * w ((c 0 / c 1) ^ 8 - 1) := by
    rw [eighthPowerGapRatio, hbe, map_mul, map_pow, hc1, mul_pow, mul_right_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 8 hnA)]
  have h8Impl : w 4 < w ((c 0 / c 1) ^ 8 - 1) := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h := mul_le_mul_right hle (firstPairValuationRatio w c ^ 8)
    rw [← hnb, mul_comm] at h
    exact absurd hlt (not_lt.mpr h)
  obtain ⟨hd, hsq⟩ := powIdentity_443 w (c 0 / c 1) h8Impl
  have hd1Impl : w ((c 0 / c 1) ^ 4 - 1) < 1 := by
    have hA1 : w (c 0 / c 1) ≤ 1 := by
      have e : c 0 / c 1 = (c 0 / c 1 - 1) + 1 := by ring
      rw [e]
      exact w.map_add_le hA.le (le_of_eq w.map_one)
    have hP : w ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) ≤ 1 := by
      refine w.map_add_le (w.map_add_le (w.map_add_le ?_ ?_) hA1) (le_of_eq w.map_one) <;>
        rw [map_pow] <;> exact pow_le_one' hA1 _
    have e : (c 0 / c 1) ^ 4 - 1 =
        (c 0 / c 1 - 1) * ((c 0 / c 1) ^ 3 + (c 0 / c 1) ^ 2 + c 0 / c 1 + 1) := by ring
    rw [e, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hP) hA
  have hLamNonneg_2 : lam D c ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero hOneLeC_3 hSingle)
  have hwl : 0 < w (lam D c) := (Valuation.pos_iff w).mpr hLamNonneg_2
  have hep : maxWronskianRatio D w c = w (lam D c) * firstPairValuationRatio w c := hla.symm
  have hX : X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := ne_of_gt (lt_of_le_of_lt (zero_le ..) hlt)
    have hP : weightedWronskianRatio D w c = ((maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) ^ 2 := by
      rw [weightedWronskianRatio, max_eq_left hlt.le, div_eq_iff (mul_ne_zero (pow_ne_zero 4 hEmNeZero) hNbNonneg), hnb,
        hsq]
      simp only [pow_succ, pow_zero, one_mul, mul_pow]
      ac_rfl
    rw [hP] at hpos
    exact le_antisymm (powIff_70.mp hpos.ge) (powIff_70.mp hpos.le)
  have hd0Impl : 0 < w ((c 0 / c 1) ^ 4 - 1) := lt_of_le_of_lt (zero_le ..) hd
  have hZImpl : 0 < w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4 := mul_pos (pow_pos hwl 2) (pow_pos symbolInProof_4 4)
  have hXZ : X = w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) := by
    rw [hX, hep]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  have hClosedBallMembership : 0 < X := by rw [hXZ]; exact mul_pos hd0Impl hZImpl
  refine ⟨hd, hX, ?_⟩
  have hR : w ((c 1 / c 3) ^ 4 * (-lam D c) ^ 2) * w ((c 0 / c 1) ^ 4 - 1) = X := by
    rw [hXZ, map_mul, map_pow, map_pow, Valuation.map_neg, hMapDivIdentity_7]
    simp only [pow_succ, pow_zero, one_mul, mul_pow]
    ac_rfl
  rw [hR]
  have hE : w (equivPermLam_2 D δ c) < X := powIff_43.mp hB2
  have hdiff : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) < X := by
    by_cases memComplSingletonIff : (2 : F) = 0
    · have hw2Impl : w 2 = 0 := by rw [memComplSingletonIff, map_zero]
      rw [hw2Impl, zero_mul] at hcc
      exact lt_of_le_of_lt hcc hClosedBallMembership
    have hCardEqBy_65 : w 8 < w ((c 0 / c 1) ^ 4 - 1) := by
      have e : (8 : F) = 2 ^ 3 := by norm_num
      rw [e, map_pow, pow_succ']
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' h2.le _)) hd
    have hPowEqU : w 8 ≤ 1 := (hCardEqBy_65.trans hd1Impl).le
    have evalIdentity_27 : w 2 * w (essFiniteTypeEqTrdeg D c) < X := by
      have e : 2 * essFiniteTypeEqTrdeg D c = lam D c ^ 2 * (c 1 / c 3) ^ 4 * ((c 0 / c 1) ^ 8 - 1) := by
        rw [essFiniteTypeEqTrdeg, eighthPowerDifference]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_pow, map_pow, hMapDivIdentity_7, hsq]
      have e' : w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 =
          X * w ((c 0 / c 1) ^ 4 - 1) := by
        rw [hXZ]
        simp only [pow_succ, pow_zero, one_mul, mul_pow]
        ac_rfl
      rw [e']
      exact mul_lt_of_lt_one_right hClosedBallMembership hd1Impl
    have hPowEqLtOfLeOfNe : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by rw [eighthPowerDifference]; linear_combination hs.eq
    have hG1Impl : c 2 ^ 8 - c 3 ^ 8 ≠ 0 := hPowEqLtOfLeOfNe ▸ sub_ne_zero.mpr hs.off.1
    have hG : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
      rw [hPowEqLtOfLeOfNe, div_pow, sub_div, div_self (pow_ne_zero 8 hSingle)]
    have hG0Impl : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
      rw [← hG]
      exact div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero 8 hSingle)
    have hcompG : D ((c 2 / c 3) ^ 8 - 1) = 8 * (c 2 / c 3) ^ 7 * D (c 2 / c 3) := by
      rw [map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero, sub_zero, nsmul_eq_mul,
        smul_eq_mul]
      norm_num
      ring
    have hT : w 2 * w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) < X := by
      have hSubEqMvPolynomial : eighthPowerDifference c = c 3 ^ 8 * ((c 2 / c 3) ^ 8 - 1) := by
        rw [← hG, mul_div_cancel₀ _ (pow_ne_zero 8 hSingle)]
      have e : 2 * (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) =
          8 * lam D c * (c 3 / c 1) ^ 4 * (c 2 / c 3) ^ 8 * (D (c 2 / c 3) / (c 2 / c 3)) := by
        rw [hG, hcompG, hSubEqMvPolynomial]
        field_simp
      rw [← map_mul, e, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, hwB, one_pow,
        mul_one]
      calc w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * w (D (c 2 / c 3) / (c 2 / c 3))
          ≤ w 8 * w (lam D c) * w (c 3 / c 1) ^ 4 * (firstPairValuationRatio w c ^ 7 * maxWronskianRatio D w c) :=
            mul_le_mul_right hmuImpl.le _
        _ = w 8 * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) * (w (c 3 / c 1) * firstPairValuationRatio w c) ^ 4 := by
            rw [hep]
            simp only [pow_succ, pow_zero, one_mul, mul_pow]
            ac_rfl
        _ = w 8 * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) := by rw [hMapDivIdentity_10, one_pow, mul_one]
        _ < w ((c 0 / c 1) ^ 4 - 1) * (w (lam D c) ^ 2 * firstPairValuationRatio w c ^ 4) :=
            mul_lt_mul_of_pos_right hCardEqBy_65 hZImpl
        _ = X := hXZ.symm
    have hderivPowAt : w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) - 8 * essFiniteTypeEqTrdeg D c) ≤
        max (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) (w (essFiniteTypeEqTrdeg D c)) := by
      refine (Valuation.map_sub w _ _).trans (max_le_max le_rfl ?_)
      rw [map_mul]
      exact mul_le_of_le_one_left' hPowEqU
    calc w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c)
        ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) - 8 * essFiniteTypeEqTrdeg D c)) := hcc
      _ ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) :=
          mul_le_mul_right (max_le (le_max_left _ _)
            (hderivPowAt.trans (max_le (le_max_right _ _) (le_max_left _ _)))) _
      _ < X := by
          rcases max_choice (w (essFiniteTypeEqTrdeg D c)) (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) with hm | hm <;> rw [hm]
          exacts [evalIdentity_27, hT]
  have e : equivPermLam_2 D δ (existsFrameFlat c) = equivPermLam_2 D δ c + (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) := by ring
  rw [e]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt hE hdiff)

theorem zLtPow (n e p q d t z : Γ) (hn : n ≠ 0) (he : e ≠ 0) (hp : p ≠ 0)
    (he1 : e < 1) (hd : t < d)
    (hE2Impl : z ^ 2 ≤ max (t * (e ^ 2 * p ^ 2 * d) * n ^ 6) (e * p * n ^ 4 * q))
    (hE1 : p * n ^ 11 * q ≤ max (max (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) (e ^ 7 * n ^ 7 * z ^ 2))
      (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13)) :
    z < e * p * d * n ^ 3 := by
  by_contra hc
  rw [not_lt] at hc
  have hd0Impl : d ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hd)
  have hM : 0 < e ^ 2 * p ^ 2 * d * n ^ 6 := zero_lt_iff.mpr (by simp [he, hp, hd0Impl, hn])
  have hG : 0 < e * p * d * n ^ 3 := zero_lt_iff.mpr (by simp [he, hp, hd0Impl, hn])
  have hG2Impl : (e * p * d * n ^ 3) ^ 2 = d * (e ^ 2 * p ^ 2 * d * n ^ 6) := by
    simp only [mul_pow, ← pow_mul]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have ha : t * (e ^ 2 * p ^ 2 * d) * n ^ 6 < (e * p * d * n ^ 3) ^ 2 := by
    rw [hG2Impl, mul_assoc t]
    exact (mul_lt_mul_iff_left₀ hM).mpr hd
  have hz2 : (e * p * d * n ^ 3) ^ 2 ≤ z ^ 2 := pow_le_pow_left₀ zero_le hc 2
  have hz0Impl : 0 < z ^ 2 := lt_of_lt_of_le (pow_pos hG 2) hz2
  have hPowEqPowPos_6 : 0 < n ^ 7 := pow_pos (zero_lt_iff.mpr hn) 7
  have hq : z ^ 2 ≤ e * p * n ^ 4 * q := by
    rcases le_max_iff.mp hE2Impl with h | h
    · exact absurd (lt_of_le_of_lt h (lt_of_lt_of_le ha hz2)) (lt_irrefl _)
    · exact h
  have hlowImpl : z ^ 2 * n ^ 7 ≤ e * (p * n ^ 11 * q) := by
    calc z ^ 2 * n ^ 7 ≤ e * p * n ^ 4 * q * n ^ 7 := by gcongr
      _ = e * (p * n ^ 11 * q) := by
        simp only [pow_succ, pow_zero, one_mul]
        ac_rfl
  have hupImpl : e * (p * n ^ 11 * q) < z ^ 2 * n ^ 7 := by
    rcases le_max_iff.mp hE1 with h | h
    · rcases le_max_iff.mp h with h | h
      · calc e * (p * n ^ 11 * q) ≤ e * (t * (e ^ 2 * p ^ 2 * d) * n ^ 13) := by gcongr
          _ ≤ t * (e ^ 2 * p ^ 2 * d) * n ^ 13 := mul_le_of_le_one_left' he1.le
          _ = t * (e ^ 2 * p ^ 2 * d) * n ^ 6 * n ^ 7 := by rw [mul_assoc _ (n ^ 6), ← pow_add]
          _ < z ^ 2 * n ^ 7 := (mul_lt_mul_iff_left₀ hPowEqPowPos_6).mpr (lt_of_lt_of_le ha hz2)
      · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 7 * n ^ 7 * z ^ 2) := by gcongr
          _ = e ^ 8 * (z ^ 2 * n ^ 7) := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
          _ < z ^ 2 * n ^ 7 :=
            mul_lt_of_lt_one_left (mul_pos hz0Impl hPowEqPowPos_6) (pow_lt_one₀ zero_le he1 (by norm_num))
    · calc e * (p * n ^ 11 * q) ≤ e * (e ^ 9 * p ^ 2 * d ^ 2 * n ^ 13) := by gcongr
        _ = e ^ 8 * ((e * p * d * n ^ 3) ^ 2 * n ^ 7) := by
          simp only [mul_pow, ← pow_mul]
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
        _ < (e * p * d * n ^ 3) ^ 2 * n ^ 7 :=
          mul_lt_of_lt_one_left (mul_pos (pow_pos hG 2) hPowEqPowPos_6)
            (pow_lt_one₀ zero_le he1 (by norm_num))
        _ ≤ z ^ 2 * n ^ 7 := by gcongr
  exact absurd (lt_of_le_of_lt hlowImpl hupImpl) (lt_irrefl _)

theorem unfoldMatrixEq_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ (existsFrameFlat c) 0 = scaledDifferentialMinor D δ c 2 := by
  unfold scaledDifferentialMinor deletedCoordinateMinor
  congr 1
  simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

theorem powStrictBound_73 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : firstPairValuationRatio w c < 1) (hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c)
    (hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1) (hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c)
    (frameInProof_4 : w 2 < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1))
    (hX : X = (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1))
    (hDerivativeLeMul : derivativeInProof_2 D w δ c ≤ w 2 * X) (derivativeInProof_34 : derivativeInProof_2 D w δ (existsFrameFlat c) ≤ w 2 * X) :
    w (scaledDifferentialMinor D δ c 2) < firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
  have hMatrixNonneg : existsFrameFlat c 2 / existsFrameFlat c 3 = c 0 / c 1 := rfl
  rw [hMatrixNonneg] at frameInProof_4 hX ⊢
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hn0Impl : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr h2'
  have he0 : firstPairValuationRatio w c ≠ 0 := by
    intro h; apply (Valuation.ne_zero_iff w).mpr h0; rw [hc0, h, zero_mul]
  have hnpos : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn0Impl
  have hNeOfLtDistinct_2 : w (c 0) ≠ maxCoordinateValuation w c := by rw [hc0]; exact ne_of_lt (mul_lt_of_lt_one_left hnpos hem)
  have hnA : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
    have hle : firstPairValuationRatio w c * maxCoordinateValuation w c ≤ maxCoordinateValuation w c := mul_le_of_le_one_left' hem.le
    have hallImpl : ∀ i, w (existsFrameFlat c i) ≤ maxCoordinateValuation w c := by
      intro i; fin_cases i <;> simp [existsFrameFlat, hc0, hc1, hc2Impl, hc3, hle]
    apply le_antisymm (Finset.sup_le fun i _ => hallImpl i)
    rw [← hc2Impl]; exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 0)
  have hEquivPermEqPow : maxCoordinateValuation w c * w (equivPerm_8 D δ c) ≤ w 2 * X := by
    have e : derivativeInProof_2 D w δ c = maxCoordinateValuation w c * w (equivPerm_8 D δ c) := by
      unfold derivativeInProof_2; rw [if_neg hNeOfLtDistinct_2, if_pos hc2Impl]
    rwa [e] at hDerivativeLeMul
  have hEquivPermIdentity : maxCoordinateValuation w c * w (equivPerm_6 D δ (existsFrameFlat c)) ≤ w 2 * X := by
    have e : derivativeInProof_2 D w δ (existsFrameFlat c) = maxCoordinateValuation w c * w (equivPerm_6 D δ (existsFrameFlat c)) := by
      unfold derivativeInProof_2; rw [hnA, if_pos (show w (existsFrameFlat c 0) = maxCoordinateValuation w c from hc2Impl)]
    rwa [e] at derivativeInProof_34
  have hmi := unfoldMatrixEq_10 D δ c
  have hPowBound_90 : coordinateWronskian D (existsFrameFlat c) 1 3 = coordinateWronskian D c 3 1 := rfl
  have hPowBound_93 : coordinateWronskian D (existsFrameFlat c) 2 3 = coordinateWronskian D c 0 1 := rfl
  have hT : equivPerm_6 D δ (existsFrameFlat c) * c 2 ^ 7 =
      scaledDifferentialMinor D δ c 2 ^ 2 + c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1 := by
    unfold equivPerm_6
    rw [hmi, hPowBound_90, hPowBound_93]
    exact div_mul_cancel₀ _ (pow_ne_zero 7 h2')
  have hU : equivPerm_8 D δ c * c 2 ^ 14 = c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2 +
      coordinateWronskian D c 1 3 * (c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 + eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3) := by
    unfold equivPerm_8
    exact div_mul_cancel₀ _ (pow_ne_zero 14 h2')
  have hplImpl : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have e : coordinateWronskian D c 3 1 = lam D c * (c 1 * c 3) := by
      unfold lam; field_simp
    rw [e, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_succ, pow_zero, one_mul]
    ac_rfl
  have hLogEqPosLogEqZeroIff : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [← hplImpl, show coordinateWronskian D c 1 3 = - coordinateWronskian D c 3 1 by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hbe : w (eighthPowerDifference c) = firstPairValuationRatio w c ^ 8 * maxCoordinateValuation w c ^ 8 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 := by
    have e : eighthPowerDifference c = c 1 ^ 8 * (((c 0 / c 1) ^ 4 - 1) * (((c 0 / c 1) ^ 4 - 1) + 2)) := by
      unfold eighthPowerDifference; field_simp; ring
    rw [e, map_mul, map_mul, Valuation.map_add_eq_of_lt_left w frameInProof_4, map_pow, hc1, mul_pow, sq]
  have hX' : X = firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) := by
    rw [hX, mul_pow, mul_comm (maxWronskianRatio D w c ^ 2)]
  have hp0 : maxWronskianRatio D w c ≠ 0 := by
    rw [← hla]
    refine mul_ne_zero ((Valuation.ne_zero_iff w).mpr ?_) he0
    unfold lam
    exact div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero h1 h3)
  have hE2Impl : w (scaledDifferentialMinor D δ c 2) ^ 2 ≤ max (w 2 * (firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c ^ 2 *
      w ((c 0 / c 1) ^ 4 - 1)) * maxCoordinateValuation w c ^ 6) (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 4 * w (coordinateWronskian D c 0 1)) := by
    have e : scaledDifferentialMinor D δ c 2 ^ 2 = (scaledDifferentialMinor D δ c 2 ^ 2 + c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1) -
        c 3 * c 0 * coordinateWronskian D c 3 1 * coordinateWronskian D c 0 1 := by ring
    rw [← map_pow, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max ?_ (le_of_eq ?_))
    · rw [← hT, map_mul, map_pow, hc2Impl, ← hX']
      calc w (equivPerm_6 D δ (existsFrameFlat c)) * maxCoordinateValuation w c ^ 7 =
          maxCoordinateValuation w c * w (equivPerm_6 D δ (existsFrameFlat c)) * maxCoordinateValuation w c ^ 6 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w c ^ 6 := by gcongr
    · rw [map_mul, map_mul, map_mul, hc3, hc0, hplImpl]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  have hE1 : maxWronskianRatio D w c * maxCoordinateValuation w c ^ 11 * w (coordinateWronskian D c 0 1) ≤
      max (max (w 2 * (firstPairValuationRatio w c ^ 2 * maxWronskianRatio D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1)) * maxCoordinateValuation w c ^ 13)
        (firstPairValuationRatio w c ^ 7 * maxCoordinateValuation w c ^ 7 * w (scaledDifferentialMinor D δ c 2) ^ 2))
        (firstPairValuationRatio w c ^ 9 * maxWronskianRatio D w c ^ 2 * w ((c 0 / c 1) ^ 4 - 1) ^ 2 * maxCoordinateValuation w c ^ 13) := by
    have e : coordinateWronskian D c 1 3 * c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1 = (equivPerm_8 D δ c * c 2 ^ 14 -
        c 0 ^ 7 * scaledDifferentialMinor D δ c 2 ^ 2) - eighthPowerDifference c * c 0 * coordinateWronskian D c 1 3 ^ 2 := by
      rw [hU]
      ring
    have lhs : w (coordinateWronskian D c 1 3 * c 2 ^ 8 * c 3 * coordinateWronskian D c 0 1) =
        maxWronskianRatio D w c * maxCoordinateValuation w c ^ 11 * w (coordinateWronskian D c 0 1) := by
      rw [map_mul, map_mul, map_mul, map_pow, hLogEqPosLogEqZeroIff, hc2Impl, hc3]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
    rw [← lhs, e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le_max (le_trans (Valuation.map_sub _ _ _)
      (max_le_max ?_ (le_of_eq ?_))) (le_of_eq ?_))
    · rw [map_mul, map_pow, hc2Impl, ← hX']
      calc w (equivPerm_8 D δ c) * maxCoordinateValuation w c ^ 14 = maxCoordinateValuation w c * w (equivPerm_8 D δ c) * maxCoordinateValuation w c ^ 13 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w c ^ 13 := by gcongr
    · rw [map_mul, map_pow, map_pow, hc0, mul_pow]
    · rw [map_mul, map_mul, map_pow, hbe, hc0, hLogEqPosLogEqZeroIff]
      simp only [mul_pow, ← pow_mul]
      simp only [pow_succ, pow_zero, one_mul]
      ac_rfl
  exact zLtPow (maxCoordinateValuation w c) (firstPairValuationRatio w c) (maxWronskianRatio D w c) (w (coordinateWronskian D c 0 1))
    (w ((c 0 / c 1) ^ 4 - 1)) (w 2) (w (scaledDifferentialMinor D δ c 2)) hn0Impl he0 hp0 hem frameInProof_4 hE2Impl hE1

theorem mulIdentity_987 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ c 2 = 4 * deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 := by
  unfold scaledDifferentialMinor
  congr 1
  unfold deletedCoordinateMinor existsFrameFlat
  simp [Matrix.det_fin_three, Fin.succAbove] <;> ring

theorem inlInrValuation {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hem : firstPairValuationRatio w c < 1) (hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c)
    (hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c) (hc2Impl : w (c 2) = maxCoordinateValuation w c) (hc3 : w (c 3) = maxCoordinateValuation w c)
    (hla : w (lam D c) * firstPairValuationRatio w c = maxWronskianRatio D w c) (hpn : firstWronskianRatio D w c < firstPairValuationRatio w c * maxWronskianRatio D w c)
    (hA : w (existsFrameFlat c 2 / existsFrameFlat c 3 - 1) < 1) (frameInProof_4 : w 2 < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1))
    (hmi : w (scaledDifferentialMinor D δ c 2) < firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3)
    (hm : w (deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 - existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
        symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) ≤
      w 2 * max (w (coordinateWronskian D (existsFrameFlat c) 3 1) * w (existsFrameFlat c 2)) (w (existsFrameFlat c 1) * w (coordinateWronskian D (existsFrameFlat c) 3 2)))
    (ha : w ((4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) / lam D (existsFrameFlat c)) ^ 2 -
        ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1)) < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1)) :
    False := by
  have hNeInProof := hs.ne
  have hw1 : w (existsFrameFlat c 1) = maxCoordinateValuation w c := hc3
  have hw2Impl : w (existsFrameFlat c 2) = firstPairValuationRatio w c * maxCoordinateValuation w c := hc0
  have hPowIdentity_11 : w (existsFrameFlat c 3) = firstPairValuationRatio w c * maxCoordinateValuation w c := hc1
  have inlInr : maxCoordinateValuation w c ≠ 0 := by rw [← hc2Impl]; exact (Valuation.ne_zero_iff w).mpr (hNeInProof 2)
  have hl : lam D c * (c 1 * c 3) = coordinateWronskian D c 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hSymbol_8 : w (coordinateWronskian D c 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [← hl, map_mul, map_mul, hc1, hc3, ← hla]
    simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have hValuationDistinct_9 : coordinateWronskian D c 3 1 ≠ 0 := hs.atTopAlgebraMap 3 1 (by decide)
  have hP0 : maxWronskianRatio D w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hSymbol_8; exact hValuationDistinct_9 ((Valuation.zero_iff w).mp hSymbol_8)
  have hE0 : firstPairValuationRatio w c ≠ 0 := by
    intro h; rw [h, zero_mul] at hc0; exact hNeInProof 0 ((Valuation.zero_iff w).mp hc0)
  have hSymbol_19 : coordinateWronskian D (existsFrameFlat c) 3 1 = -(coordinateWronskian D c 3 1) := by simp [coordinateWronskian, existsFrameFlat] <;> ring
  have hq1Impl : w (coordinateWronskian D (existsFrameFlat c) 3 1) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    rw [hSymbol_19, Valuation.map_neg, hSymbol_8]
  have hq2Impl : w (coordinateWronskian D (existsFrameFlat c) 3 2) < firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
    have e1 : coordinateWronskian D (existsFrameFlat c) 3 2 = -(coordinateWronskian D c 0 1) := by simp [coordinateWronskian, existsFrameFlat] <;> ring
    have e2 : w (coordinateWronskian D c 0 1) = firstWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
      unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    rw [e1, Valuation.map_neg, e2]
    exact mul_lt_mul_of_pos_right hpn (zero_lt_iff.mpr (pow_ne_zero 2 inlInr))
  have hmax : max (w (coordinateWronskian D (existsFrameFlat c) 3 1) * w (existsFrameFlat c 2))
      (w (existsFrameFlat c 1) * w (coordinateWronskian D (existsFrameFlat c) 3 2)) ≤
      firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    apply max_le
    · rw [hq1Impl, hw2Impl]; apply le_of_eq
      simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
    · rw [hw1]
      calc maxCoordinateValuation w c * w (coordinateWronskian D (existsFrameFlat c) 3 2) ≤ maxCoordinateValuation w c * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
            mul_le_mul_right hq2Impl.le _
        _ = firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
            simp only [pow_two, pow_succ, mul_comm, mul_assoc, mul_left_comm]
  have hm' := hm.trans (mul_le_mul_right hmax (w 2))
  have hClosedBallMembership : firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero hE0 hP0) (pow_ne_zero 3 inlInr)
  have sideInProof_7 : w (4 * deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0) <
      firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
    rw [← mulIdentity_987]; exact hmi
  have h4 : w (4 : F) ≤ 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact mul_le_one' h2.le h2.le
  have hT : w (4 * (existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
      symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3))) <
      firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
    have e : 4 * (existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
        symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) =
        4 * deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 - 4 * (deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 -
          existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
            symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) := by ring
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt sideInProof_7 ?_)
    rw [map_mul]
    calc w 4 * w (deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 - existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
            symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) ≤
          1 * (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3)) := mul_le_mul' h4 hm'
      _ = w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) := one_mul _
      _ < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * (firstPairValuationRatio w c * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3) :=
          mul_lt_mul_of_pos_right frameInProof_4 (zero_lt_iff.mpr hClosedBallMembership)
      _ = firstPairValuationRatio w c * maxWronskianRatio D w c * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * maxCoordinateValuation w c ^ 3 := by
          simp only [mul_comm, mul_assoc, mul_left_comm]
  have hl' : lam D (existsFrameFlat c) * (existsFrameFlat c 1 * existsFrameFlat c 3) = coordinateWronskian D (existsFrameFlat c) 3 1 := by
    unfold lam; exact div_mul_cancel₀ _ (mul_ne_zero (hNeInProof 3) (hNeInProof 1))
  have hL0Impl : lam D (existsFrameFlat c) ≠ 0 := by
    intro h; rw [h, zero_mul, hSymbol_19, eq_comm, neg_eq_zero] at hl'; exact hValuationDistinct_9 hl'
  have primeFactorsInProof_7 : w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c = maxWronskianRatio D w c := by
    have e := congrArg w hl'
    rw [map_mul, map_mul, hw1, hPowIdentity_11, hq1Impl] at e
    refine mul_right_cancel₀ (pow_ne_zero 2 inlInr) ?_
    rw [← e]; simp only [pow_two, mul_comm, mul_assoc, mul_left_comm]
  have eT : 4 * (existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
      symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3)) =
      existsFrameFlat c 1 * existsFrameFlat c 2 * existsFrameFlat c 3 *
        (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) / lam D (existsFrameFlat c)) *
        lam D (existsFrameFlat c) := by
    rw [mul_assoc _ (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
      lam D (existsFrameFlat c)), div_mul_cancel₀ _ hL0Impl]
    ring
  rw [eT, map_mul, map_mul, map_mul, map_mul, hw1, hw2Impl, hPowIdentity_11] at hT
  have hwa : w (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
      lam D (existsFrameFlat c)) < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
    by_contra hle
    push_neg at hle
    refine absurd hT (not_lt.mpr ?_)
    rw [← primeFactorsInProof_7]
    calc firstPairValuationRatio w c * (w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c) * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) *
          maxCoordinateValuation w c ^ 3 = (firstPairValuationRatio w c * (w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c) * maxCoordinateValuation w c ^ 3) *
          w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
            simp only [mul_comm, mul_assoc, mul_left_comm]
      _ ≤ (firstPairValuationRatio w c * (w (lam D (existsFrameFlat c)) * firstPairValuationRatio w c) * maxCoordinateValuation w c ^ 3) *
          w (4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
            lam D (existsFrameFlat c)) := mul_le_mul_right hle _
      _ = _ := by simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_assoc, mul_left_comm]
  have hPowIdentity_826 : w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) =
      w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) := by
    have e : (existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1 =
        ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) * (((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 4 - 1) + 2) := by ring
    rw [e, map_mul, Valuation.map_add_eq_of_lt_left w frameInProof_4]
  have ha2Impl : w ((4 * symbol D δ (existsFrameFlat c 2 / existsFrameFlat c 3) (existsFrameFlat c 1 / existsFrameFlat c 3) /
      lam D (existsFrameFlat c)) ^ 2) < w ((existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 - 1) := by
    rw [map_pow, hPowIdentity_826, ← pow_two]
    exact pow_lt_pow_left₀ hwa zero_le' two_ne_zero
  rw [Valuation.map_sub_eq_of_lt_right w ha2Impl] at ha
  exact lt_irrefl _ ha

theorem subEqEquivPerm_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c =
      essFiniteTypeEqTrdeg D c * (δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold equivPermLam_2 symbol essFiniteTypeEqTrdeg lam coordinateWronskian eighthPowerDifference existsFrameFlat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem lamIdentity_123 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (g : Fin 4 → F) (hg : ∀ k, g k ≠ 0)
    (heq : g 0 ^ 8 + g 3 ^ 8 = g 1 ^ 8 + g 2 ^ 8) (hY : (g 2 / g 3) ^ 8 ≠ 1) (hl : lam D g ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ g = (g 3 / g 1) ^ 4 * lam D g ^ 2 * ((g 2 / g 3) ^ 8 *
      (4 * symbol D δ (g 2 / g 3) (g 1 / g 3) / lam D g) +
      (δ ((g 2 / g 3) ^ 8 - 1) / 2 - 4 * (g 2 / g 3) ^ 7 * δ (g 2 / g 3))) := by
  have h1 := hg 1
  have h3 := hg 3
  have e : eighthPowerDifference g / g 3 ^ 8 = (g 2 / g 3) ^ 8 - 1 := by
    unfold eighthPowerDifference
    rw [div_pow]
    field_simp
    linear_combination heq
  have hHahnSeriesIdentity : (g 2 / g 3) ^ 8 - 1 ≠ 0 := sub_ne_zero.mpr hY
  have hbe : eighthPowerDifference g = g 3 ^ 8 * ((g 2 / g 3) ^ 8 - 1) := by
    rw [← e]
    field_simp
  have hD : D (g 1 / g 3) = lam D g * (g 1 / g 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  have hB0 : g 2 / g 3 ≠ 0 := div_ne_zero (hg 2) h3
  have hb0Impl : g 1 / g 3 ≠ 0 := div_ne_zero h1 h3
  unfold equivPermLam_2
  rw [e, hbe]
  unfold symbol
  rw [hD, map_sub, Derivation.leibniz_pow, Derivation.map_one_eq_zero]
  simp only [smul_eq_mul, nsmul_eq_mul]
  generalize δ ((g 2 / g 3) ^ 8 - 1) = sg
  generalize δ (g 2 / g 3) = sBImpl
  generalize δ (g 1 / g 3) = constantCoeffEqAdd
  generalize D (g 2 / g 3) = dBImpl
  generalize g 2 / g 3 = Y at hHahnSeriesIdentity hB0 ⊢
  generalize lam D g = la at hl ⊢
  field_simp
  ring

theorem subLeMax_34 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (ofMulPow_2 : (2 : F) ≠ 0) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c))
      (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c)) := by
  have hx : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := powLeAdd_50 w δ hap _ _ hx hy
  have e1 : eighthPowerDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = eighthPowerDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hcomapImpl
  rw [inv_div] at submoduleMatrix_8
  rw [subEqEquivPerm_2 D δ c hs ofMulPow_2]
  set L := eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
    8 * essFiniteTypeEqTrdeg D c with hL
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc _ ≤ w (essFiniteTypeEqTrdeg D c) * w 2 := by gcongr
      _ = w 2 * w (essFiniteTypeEqTrdeg D c) := mul_comm _ _
      _ ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w L) := by gcongr; exact le_max_left _ _
  · rw [map_mul]
    calc _ ≤ w L * w 2 := by gcongr
      _ = w 2 * w L := mul_comm _ _
      _ ≤ w 2 * max (w (essFiniteTypeEqTrdeg D c)) (w L) := by gcongr; exact le_max_right _ _

end algebraMapBound_42

theorem hzAlgebraMap_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 < eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)))
    (hnd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hem : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1)
    (hR' : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) = 1 ∧ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)) < 1 ∧
      pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ∧ maxScaledMinorRatio D
        S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) :=
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ hw2Impl hap hz' hs (i, s)).1
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize subMemSubmodule a (algebraMap K F z) (i, s) = c at *
  have hNeInProof : ∀ k, c k ≠ 0 := hscImpl.ne
  have hSymbol_40 : ∀ k, existsFrameFlat c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [existsFrameFlat, hscImpl.ne]
  have hPowIdentity_702 : existsFrameFlat c 0 ^ 8 + existsFrameFlat c 3 ^ 8 = existsFrameFlat c 1 ^ 8 + existsFrameFlat c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hscImpl.eq
  have hPowDistinct_11 : (existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 1))]
    exact hscImpl.off.1
  have hlAImpl : lam D (existsFrameFlat c) ≠ 0 :=
    div_ne_zero (hscImpl.atTopAlgebraMap 1 3 (by decide)) (mul_ne_zero (hNeInProof 3) (hNeInProof 1))
  have hcc := algebraMapBound_42.subLeMax_34 D S.finsuppStrictBound S.δ0 c hscImpl ofMulPow_2 hap
  have hDerivativeLeMul : derivativeInProof_2 D S.finsuppStrictBound S.δ0 c ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 0)) algebraMapInProof_177
  have derivativeInProof_34 : derivativeInProof_2 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 2)) algebraMapInProof_177
  have hLamIdentityIdentity_2 := algebraMapBound_42.lamIdentity_123 D S.δ0 (existsFrameFlat c) hSymbol_40 hPowIdentity_702 hPowDistinct_11 hlAImpl ofMulPow_2
  have prodEqMul := algebraMapBound_42.symbolLeMax_6 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) hap (hSymbol_40 1) (hSymbol_40 2) (hSymbol_40 3)
  have hPowEqPowLePowLeft_16 : (c 2 / c 3) ^ 8 ≠ 1 := by
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 3))]
    intro h
    apply hscImpl.off.1
    linear_combination hscImpl.eq + h
  have hl : lam D c ≠ 0 := div_ne_zero (hscImpl.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hu := algebraMapBound_42.lamIdentity_104 D S.finsuppStrictBound S.δ0 c hscImpl hw2Impl hem hR'
  have hf := algebraMapBound_42.powEqLam_6 D S.finsuppStrictBound S.δ0 c X hscImpl hw2Impl hem hu hpos hlt hB.2 hcc
  have hmcImpl : c ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)) := Set.mem_insert _ _
  have charZeroSubEqZero : existsFrameFlat c ∈ ({c, existsFrameFlat c} : Set (Fin 4 → F)) := Set.mem_insert_of_mem _ rfl
  obtain ⟨hu1, hHahnSeriesIdentity, hLogEqBy_148⟩ := hu c hmcImpl
  obtain ⟨hu2, hOneIdentity_12, hSymbol_82⟩ := hu (existsFrameFlat c) charZeroSubEqZero
  obtain ⟨idealInProof_67, hX1, hE1⟩ := hf c hmcImpl
  obtain ⟨h42, hX2, hE2Impl⟩ := hf (existsFrameFlat c) charZeroSubEqZero
  have hLamIdentityIdentity := algebraMapBound_42.lamIdentity_123 D S.δ0 c hNeInProof hscImpl.eq hPowEqPowLePowLeft_16 hl ofMulPow_2
  have a1 := algebraMapBound_42.powStrictBound_47 S.finsuppStrictBound _ _ _ _ _ hw2Impl hHahnSeriesIdentity idealInProof_67
    ((arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 hw2Impl hap).2 _ hHahnSeriesIdentity) hE1 hLamIdentityIdentity
  have a2 := algebraMapBound_42.powStrictBound_47 S.finsuppStrictBound _ _ _ _ _ hw2Impl hOneIdentity_12 h42
    ((arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 hw2Impl hap).2 _ hOneIdentity_12) hE2Impl hLamIdentityIdentity_2
  have m1 := algebraMapBound_42.symbolLeMax_6 D S.finsuppStrictBound S.δ0 c hap (hNeInProof 1) (hNeInProof 2) (hNeInProof 3)
  have r1 := algebraMapBound_42.lamStrictBound_5 D S.finsuppStrictBound S.δ0 c X hw2Impl hNeInProof hu1 hLogEqBy_148 hl idealInProof_67 hX1 hDerivativeLeMul m1 a1
  have r2 := algebraMapBound_42.lamStrictBound_5 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) X hw2Impl hSymbol_40 hu2 hSymbol_82 hlAImpl h42 hX2
    derivativeInProof_34 prodEqMul a2
  exact algebraMapBound_42.lamInProof_62 D S.finsuppStrictBound c hscImpl hw2Impl hHahnSeriesIdentity hOneIdentity_12 r1 r2

theorem hzAlgebraMap_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)))
      ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hlt : S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 < eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s)))
    (hnd : (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z)
      (i, s))) ^ 2) ^ 2 < X ^ 2)
    (algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < 1)
    (hR' : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) *
      maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ∧
      scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) 2 < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) *
        maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) :
    False := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) :=
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ hw2Impl hap hz' hs (i, s)).1
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have h := (algebraMap K F).injective.ne (two_ne_zero (α := K))
    rwa [map_ofNat, map_zero] at h
  generalize subMemSubmodule a (algebraMap K F z) (i, s) = c at *
  have hNeInProof : ∀ k, c k ≠ 0 := hscImpl.ne
  have hSymbol_40 : ∀ k, existsFrameFlat c k ≠ 0 := by
    intro k
    fin_cases k <;> simp [existsFrameFlat, hscImpl.ne]
  have hPowIdentity_702 : existsFrameFlat c 0 ^ 8 + existsFrameFlat c 3 ^ 8 = existsFrameFlat c 1 ^ 8 + existsFrameFlat c 2 ^ 8 := by
    show c 2 ^ 8 + c 1 ^ 8 = c 3 ^ 8 + c 0 ^ 8
    linear_combination (-1 : F) * hscImpl.eq
  have hPowDistinct_11 : (existsFrameFlat c 2 / existsFrameFlat c 3) ^ 8 ≠ 1 := by
    show (c 0 / c 1) ^ 8 ≠ 1
    rw [div_pow, Ne, div_eq_one_iff_eq (pow_ne_zero _ (hNeInProof 1))]
    exact hscImpl.off.1
  have hlAImpl : lam D (existsFrameFlat c) ≠ 0 :=
    div_ne_zero (hscImpl.atTopAlgebraMap 1 3 (by decide)) (mul_ne_zero (hNeInProof 3) (hNeInProof 1))
  have hcc := algebraMapBound_42.subLeMax_34 D S.finsuppStrictBound S.δ0 c hscImpl ofMulPow_2 hap
  have hDerivativeLeMul : derivativeInProof_2 D S.finsuppStrictBound S.δ0 c ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 0)) algebraMapInProof_177
  have derivativeInProof_34 : derivativeInProof_2 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) ≤ S.finsuppStrictBound 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D S.finsuppStrictBound S.δ0 (equivPermLam k c)) (Finset.mem_univ 2)) algebraMapInProof_177
  have hLamIdentityIdentity_2 := algebraMapBound_42.lamIdentity_123 D S.δ0 (existsFrameFlat c) hSymbol_40 hPowIdentity_702 hPowDistinct_11 hlAImpl ofMulPow_2
  have prodEqMul := algebraMapBound_42.symbolLeMax_6 D S.finsuppStrictBound S.δ0 (existsFrameFlat c) hap (hSymbol_40 1) (hSymbol_40 2) (hSymbol_40 3)
  obtain ⟨hc0, hc1, hc2Impl, hc3, hA', hla, hmuImpl⟩ :=
    algebraMapBound_42.lamIdentity_128 ofMulPow_2 D S.finsuppStrictBound c hscImpl hw2Impl hem hR'.1 hB.1
  obtain ⟨frameInProof_4, hX, hE⟩ := algebraMapBound_42.powEqLam D S.finsuppStrictBound S.δ0 c X hscImpl hw2Impl hem hc0 hc1 hc2Impl hc3
    hA' hla hmuImpl hpos hlt hB.2 hcc
  have a2 := algebraMapBound_42.powStrictBound_47 S.finsuppStrictBound _ _ _ _ _ hw2Impl hA' frameInProof_4
    ((arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 hw2Impl hap).2 _ hA') hE hLamIdentityIdentity_2
  have hmi := algebraMapBound_42.powStrictBound_73 D S.finsuppStrictBound S.δ0 c X hscImpl hw2Impl hem hc0 hc1 hc2Impl hc3 hA' hla
    frameInProof_4 hX hDerivativeLeMul derivativeInProof_34
  exact algebraMapBound_42.inlInrValuation D S.finsuppStrictBound S.δ0 c hscImpl hw2Impl hem hc0 hc1 hc2Impl hc3 hla hR'.1 hA' frameInProof_4
    hmi prodEqMul a2

theorem algebraMapBound_42 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) :
    eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8
      := by
  have hX : X ≠ 0 := by
    rintro rfl
    exact absurd hB.2 (by simp)
  have hem : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≠ 0 := by
    intro h0
    have := hB.1
    rw [h0] at this
    simp at this
  by_cases hd : X ^ 2 ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a
    (algebraMap K F z) (i, s))) ^ 2) ^ 2
  · exact powBoundInProof_1582 D S.finsuppStrictBound _ X hX hpos hem hd
  by_contra hlt
  rw [not_le] at hlt hd
  have algebraMapInProof_177 : univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X := by
    have e : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = univSup_4 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap
      K F z) (i, s)) := by
      unfold maxNonnegativeNonnegative
      rw [h2, if_neg (not_le.mpr hd)]
    rw [← e]
    exact hN
  have hR0Impl := hR
  unfold ToMultisetCondition at hR0Impl
  split_ifs at hR0Impl with h1
  · exact hzAlgebraMap_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos hlt hd
      algebraMapInProof_177 h1 hR0Impl
  · exact hzAlgebraMap_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos hlt hd
      algebraMapInProof_177 h1 hR0Impl

theorem maxIdentity_189 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  simp [maxCoordinateValuation, Finset.sup, Fin.univ_succ, max_assoc]

theorem strictMonoOnPowLeftStrictMonoOnEq {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNeInProof
  have hm : StrictMonoOn (fun g : Γ => g ^ 8) {g | 0 ≤ g} := pow_left_strictMonoOn₀ (by norm_num)
  rcases lt_or_gt_of_ne hNeInProof with hl | hl
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w x from zero_le) (show (0:Γ) ≤ w y from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact hm (show (0:Γ) ≤ w y from zero_le) (show (0:Γ) ≤ w x from zero_le) hl
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem mulIdentity_1048 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (i j k : Fin 4) : b k * coordinateWronskian D b i j = b j * coordinateWronskian D b i k - b i * coordinateWronskian D b j k := by
  unfold coordinateWronskian; ring

theorem powEqEquivPerm_10 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) {b : Fin 4 → F} (hs : SubMatrixRelEqCases D b) :
    b 0 * b 1 * b 2 ^ 8 * coordinateWronskian D b 3 2 =
      b 2 * b 3 * b 0 ^ 8 * coordinateWronskian D b 1 0 + b 0 * b 2 * eighthPowerDifference b * coordinateWronskian D b 3 1 := by
  have h8Impl := congrArg D hs.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at h8Impl
  have hR : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have h80 : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h80
    push_cast at h8Impl
    linear_combination h8Impl
  unfold coordinateWronskian eighthPowerDifference
  linear_combination (-(b 0 * b 1 * b 2 * b 3)) * hR + (b 0 * b 1 * b 2 * D (b 3)) * hs.eq

theorem equivPermIdentity_51 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} (hw2Impl : w 2 < 1) (hs : SubMatrixRelEqCases D b)
    (hR : ToMultisetCondition D w δ b) (algebraMapInProof_156 : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8) :
    w (b 0) = w (b 1) ∧ w (b 2) = maxCoordinateValuation w b ∧ w (b 3) = maxCoordinateValuation w b ∧ w (b 1) ≤ maxCoordinateValuation w b ∧
      w (eighthPowerDifference b) ≤ w 4 * w (b 1) ^ 8 ∧ w (coordinateWronskian D b 0 1) * maxCoordinateValuation w b <
        w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := by
  have hb : ∀ i, w (b i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).mpr (hs.ne i)
  have hN := maxIdentity_189 w b
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with hE
  set N := maxCoordinateValuation w b with hXIdentity_2
  have hInlInrDistinct : 0 < N := by
    rw [hN]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hOneBound_37 : w 4 < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hw2Impl.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hw2Impl
  have hMaxEqLeMaxLeft_7 : max (w (b 0)) (w (b 1)) ≤ N := by rw [hN]; exact le_max_left _ _
  have hValueNonneg_63 : 0 < max (w (b 0)) (w (b 1)) :=
    lt_of_lt_of_le (zero_lt_iff.mpr (hb 0)) (le_max_left _ _)
  have hbe : w (eighthPowerDifference b) ≤ w 4 * max (w (b 0)) (w (b 1)) ^ 8 := by
    unfold eighthPowerGapRatio firstPairValuationRatio at algebraMapInProof_156
    rw [div_pow, mul_div_assoc', div_le_div_iff_of_pos_right (pow_pos hInlInrDistinct 8)] at algebraMapInProof_156
    exact algebraMapInProof_156
  have hEquivPermEqDivLtOne : w (b 0 ^ 8 - b 1 ^ 8) < max (w (b 0)) (w (b 1)) ^ 8 :=
    lt_of_le_of_lt hbe (mul_lt_of_lt_one_left (pow_pos hValueNonneg_63 8) hOneBound_37)
  have h01Impl := strictMonoOnPowLeftStrictMonoOnEq w hEquivPermEqDivLtOne
  rw [h01Impl, max_self] at hbe hMaxEqLeMaxLeft_7 hValueNonneg_63
  have hE0 : 0 < E := by
    have hNeInProof : w (coordinateWronskian D b 0 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide))
    exact lt_of_lt_of_le (zero_lt_iff.mpr hNeInProof)
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (0, 1)))
  have key : max (w (b 2)) (w (b 3)) = N ∧ w (coordinateWronskian D b 0 1) * N < w (b 1) * E := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · unfold firstPairValuationRatio at hem
      rw [h01Impl, max_self] at hem
      have hlt : w (b 1) < N := by
        rw [← div_lt_div_iff_of_pos_right hInlInrDistinct, div_self hInlInrDistinct.ne']; exact hem
      refine ⟨?_, ?_⟩
      · rw [hN, h01Impl, max_self] at *
        rcases le_total (w (b 1)) (max (w (b 2)) (w (b 3))) with h | h
        · exact (max_eq_right h).symm ▸ rfl
        · exact absurd (max_eq_left h ▸ hlt) (lt_irrefl _)
      · have h1 := hR.1
        unfold firstWronskianRatio firstPairValuationRatio maxWronskianRatio at h1
        rw [h01Impl, max_self] at h1
        have h3 := mul_lt_mul_of_pos_right h1 (pow_pos hInlInrDistinct 3)
        have e1 : w (coordinateWronskian D b 0 1) / N ^ 2 * N ^ 3 = w (coordinateWronskian D b 0 1) * N := by field_simp
        have e2 : w (b 1) / N * (E / N ^ 2) * N ^ 3 = w (b 1) * E := by field_simp
        rw [e1, e2] at h3
        exact h3
    · have hLogEqBy_13 : w (b 1) = N := by
        apply le_antisymm hMaxEqLeMaxLeft_7
        unfold firstPairValuationRatio at hem
        rw [h01Impl, max_self, ← hXIdentity_2, not_lt, le_div_iff₀ hInlInrDistinct, one_mul] at hem
        exact hem
      refine ⟨?_, ?_⟩
      · have h1 := hR.1
        unfold firstPairValuationRatio at h1
        rw [maxIdentity_189] at h1
        simp only [existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h1
        have hden : max (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) ≠ 0 :=
          ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hb 0))
            (le_trans (le_max_left _ _) (le_max_right _ _)))
        rw [div_eq_one_iff_eq hden] at h1
        have hle : w (b 1) ≤ max (w (b 2)) (w (b 3)) := by
          rw [h1, ← h01Impl]; exact le_trans (le_max_left _ _) (le_max_right _ _)
        rw [hN, h01Impl, max_self, max_eq_right hle]
      · have h1 := hR.2.2.1
        unfold pairedWronskianRatio maxWronskianRatio at h1
        rw [div_lt_div_iff_of_pos_right (pow_pos hInlInrDistinct 2)] at h1
        have h2 : w (coordinateWronskian D b 0 1) < E := lt_of_le_of_lt (le_max_left _ _) h1
        rw [hLogEqBy_13, mul_comm N E]
        exact mul_lt_mul_of_pos_right h2 hInlInrDistinct
  obtain ⟨hmax, hplImpl⟩ := key
  have hEquivPermEqUnfold : eighthPowerDifference b = b 2 ^ 8 - b 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
  have hMaxEqBy_42 : w (b 2 ^ 8 - b 3 ^ 8) < max (w (b 2)) (w (b 3)) ^ 8 := by
    rw [← hEquivPermEqUnfold, hmax]
    calc w (eighthPowerDifference b) ≤ w 4 * w (b 1) ^ 8 := hbe
      _ < w (b 1) ^ 8 := mul_lt_of_lt_one_left (pow_pos hValueNonneg_63 8) hOneBound_37
      _ ≤ N ^ 8 := pow_le_pow_left₀ zero_le hMaxEqLeMaxLeft_7 8
  have h23 := strictMonoOnPowLeftStrictMonoOnEq w hMaxEqBy_42
  rw [h23, max_self] at hmax
  exact ⟨h01Impl, h23.trans hmax, hmax, hMaxEqLeMaxLeft_7, hbe, hplImpl⟩

theorem univIdentity_97 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {b : Fin 4 → F} (hs : SubMatrixRelEqCases D b) (hOneBound_37 : w 4 < 1)
    (h01Impl : w (b 0) = w (b 1)) (h2 : w (b 2) = w (b 3)) (hMN : w (b 1) ≤ w (b 3))
    (hbe : w (eighthPowerDifference b) ≤ w 4 * w (b 1) ^ 8)
    (hplImpl : w (coordinateWronskian D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) :
    w (coordinateWronskian D b 3 1) = Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := by
  set E := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) with hE
  set M := w (b 1) with hM
  set N := w (b 3) with hNdImpl
  have hb : ∀ i, 0 < w (b i) := fun i => zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne i))
  have hM0Impl : 0 < M := hb 1
  have inlInr : 0 < N := hb 3
  have hle : ∀ i j, w (coordinateWronskian D b i j) ≤ E := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) (Finset.mem_univ (i, j))
  have hMulMemAdjoin : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D b j i) := by
    intro i j; rw [show coordinateWronskian D b i j = -coordinateWronskian D b j i by unfold coordinateWronskian; ring, Valuation.map_neg]
  have hE0 : 0 < E := lt_of_lt_of_le (zero_lt_iff.mpr
    ((Valuation.ne_zero_iff w).mpr (hs.atTopAlgebraMap 0 1 (by decide)))) (hle 0 1)
  by_contra hNeInProof
  have h31 : w (coordinateWronskian D b 3 1) < E := lt_of_le_of_ne (hle 3 1) hNeInProof
  have hPowEqPowLtPowLeft_2 : M ^ 7 ≤ N ^ 7 := pow_le_pow_left₀ zero_le hMN 7
  have hByIdentity_253 : w (coordinateWronskian D b 0 1) < E := by
    apply lt_of_mul_lt_mul_right (a := N) _ zero_le
    calc w (coordinateWronskian D b 0 1) * N < M * E := hplImpl
      _ ≤ N * E := mul_le_mul_of_nonneg_right hMN zero_le
      _ = E * N := mul_comm _ _
  have hByIdentity_775 : w (coordinateWronskian D b 3 2) < E := by
    have hidImpl := powEqEquivPerm_10 D hs
    have hlhs : w (b 0 * b 1 * b 2 ^ 8 * coordinateWronskian D b 3 2) = M * M * N ^ 8 * w (coordinateWronskian D b 3 2) := by
      simp only [map_mul, map_pow]; rw [h01Impl, h2]
    have ht1Impl : w (b 2 * b 3 * b 0 ^ 8 * coordinateWronskian D b 1 0) < M * M * N ^ 8 * E := by
      simp only [map_mul, map_pow]; rw [h01Impl, h2, hMulMemAdjoin 1 0]
      calc N * N * M ^ 8 * w (coordinateWronskian D b 0 1) = N * M ^ 8 * (w (coordinateWronskian D b 0 1) * N) := by field_simp
        _ < N * M ^ 8 * (M * E) := mul_lt_mul_of_pos_left hplImpl (mul_pos inlInr (pow_pos   hM0Impl 8))
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hPowEqPowLtPowLeft_2 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have ht2Impl : w (b 0 * b 2 * eighthPowerDifference b * coordinateWronskian D b 3 1) < M * M * N ^ 8 * E := by
      simp only [map_mul]; rw [h01Impl, h2]
      calc M * N * w (eighthPowerDifference b) * w (coordinateWronskian D b 3 1) ≤ M * N * w (eighthPowerDifference b) * E :=
            mul_le_mul_of_nonneg_left (hle 3 1) zero_le
        _ ≤ M * N * (w 4 * M ^ 8) * E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbe zero_le) zero_le
        _ < M * N * M ^ 8 * E := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
            (mul_lt_of_lt_one_left (pow_pos hM0Impl 8) hOneBound_37) (mul_pos hM0Impl inlInr)) hE0
        _ = M * M * E * N * M ^ 7 := by field_simp
        _ ≤ M * M * E * N * N ^ 7 := mul_le_mul_of_nonneg_left hPowEqPowLtPowLeft_2 zero_le
        _ = M * M * N ^ 8 * E := by field_simp
    have h := lt_of_le_of_lt (Valuation.map_add w _ _) (max_lt ht1Impl ht2Impl)
    rw [← hidImpl, hlhs] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hSymbol_17 : w (coordinateWronskian D b 2 3) < E := by rw [hMulMemAdjoin]; exact hByIdentity_775
  have hByIdentity_444 : w (coordinateWronskian D b 3 0) < E := by
    have hc := congrArg w (mulIdentity_1048 D b 3 0 1)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * coordinateWronskian D b 3 1) < M * E by
        rw [map_mul, h01Impl]; exact mul_lt_mul_of_pos_left h31 hM0Impl)
      (show w (b 3 * coordinateWronskian D b 0 1) < M * E by
        rw [map_mul, mul_comm]; exact hplImpl))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hByIdentity_417 : w (coordinateWronskian D b 2 1) < E := by
    have hc := congrArg w (mulIdentity_1048 D b 2 1 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 1 * coordinateWronskian D b 2 3) < N * E by
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hSymbol_17 inlInr))
      (show w (b 2 * coordinateWronskian D b 1 3) < N * E by
        rw [map_mul, h2, hMulMemAdjoin]; exact mul_lt_mul_of_pos_left h31 inlInr))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hByIdentity_592 : w (coordinateWronskian D b 2 0) < E := by
    have hc := congrArg w (mulIdentity_1048 D b 2 0 3)
    have h := lt_of_le_of_lt (Valuation.map_sub w _ _) (max_lt
      (show w (b 0 * coordinateWronskian D b 2 3) < N * E by
        rw [map_mul, h01Impl]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hMN zero_le)
          (mul_lt_mul_of_pos_left hSymbol_17 inlInr))
      (show w (b 2 * coordinateWronskian D b 0 3) < N * E by
        rw [map_mul, h2, hMulMemAdjoin]; exact mul_lt_mul_of_pos_left hByIdentity_444 inlInr))
    rw [← hc, map_mul] at h
    exact lt_of_mul_lt_mul_left h zero_le
  have hallImpl : ∀ i j, w (coordinateWronskian D b i j) < E := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      first
      | exact hByIdentity_253 | exact hSymbol_17 | exact hByIdentity_775 | exact hByIdentity_444 | exact hByIdentity_417 | exact hByIdentity_592
      | (rw [hMulMemAdjoin]; first | exact hByIdentity_253 | exact hByIdentity_444 | exact hByIdentity_417 | exact hByIdentity_592 | exact h31)
      | (simp [coordinateWronskian]; exact hE0)
      | exact h31
  have hbot : (⊥ : Γ) < E := lt_of_le_of_lt bot_le hE0
  exact lt_irrefl E ((Finset.sup_lt_iff hbot).mpr fun q _ => hallImpl q.1 q.2)

theorem xIdentity_224 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} {w : Valuation F Γ} {δ : F → F} {b : Fin 4 → F} {X : Γ}
    (hw2Impl : w 2 < 1) (hs : SubMatrixRelEqCases D b) (hR : ToMultisetCondition D w δ b) (hpos : weightedWronskianRatio D w b = X ^ 2)
    (algebraMapInProof_156 : eighthPowerGapRatio w b ≤ w 4 * firstPairValuationRatio w b ^ 8) : w (essFiniteTypeEqTrdeg D b) = X := by
  obtain ⟨h01Impl, coreInProof_93, hPowEqExp, hMN, hbe, hplImpl⟩ := equivPermIdentity_51 hw2Impl hs hR algebraMapInProof_156
  have e4 : w 4 = w 2 * w 2 := by rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
  have hOneBound_37 : w 4 < 1 := by
    rw [e4]
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_of_nonneg_left hw2Impl.le zero_le
      _ = w 2 := mul_one _
      _ < 1 := hw2Impl
  have hLeTransIdentity_35 : w (b 1) ≤ w (b 3) := by rw [hPowEqExp]; exact hMN
  have hLogEqPosLogEqZeroIff : w (coordinateWronskian D b 0 1) * w (b 3) <
      w (b 1) * Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2) := by
    rw [hPowEqExp]; exact hplImpl
  have hE := univIdentity_97 hs hOneBound_37 h01Impl (coreInProof_93.trans hPowEqExp.symm) hLeTransIdentity_35 hbe hLogEqPosLogEqZeroIff
  have injectivePos_2 := hpos
  unfold weightedWronskianRatio at injectivePos_2
  rw [max_eq_right algebraMapInProof_156] at injectivePos_2
  unfold maxWronskianRatio firstPairValuationRatio eighthPowerGapRatio at injectivePos_2
  rw [← hE, h01Impl, max_self, ← hPowEqExp, e4] at injectivePos_2
  have hM0Impl : w (b 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 1)
  have inlInr : w (b 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr (hs.ne 3)
  have ht0Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr two_ne_zero
  have hsq : w (essFiniteTypeEqTrdeg D b) ^ 2 = X ^ 2 := by
    rw [← injectivePos_2]
    unfold essFiniteTypeEqTrdeg lam
    simp only [map_div₀, map_mul, map_pow]
    field_simp
  exact (pow_left_strictMonoOn₀ (M₀ := Γ) two_ne_zero).injOn
    (show (0 : Γ) ≤ w (essFiniteTypeEqTrdeg D b) from zero_le) (show (0 : Γ) ≤ X from zero_le) hsq

theorem algebraMapEqX_16 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hz' : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have aevalElim_16 := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' hs (i, s)).1
  exact xIdentity_224 hw2Impl aevalElim_16 hR hpos algebraMapInProof_156


theorem primrecSuccIff_63 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ ≤ γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' ≤ primrecSucc γ) := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [e, Prod.Lex.toLex_le_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only at h2; omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by simp only; omega⟩

theorem leOfNotGtLeAntisymmLt {γ γ' : Γ} (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') : γ < γ' := by
  by_contra hn
  have hle : γ' ≤ γ := le_of_not_gt hn
  have h0 : γ ≠ 0 := fun e => h' (le_antisymm (e ▸ hle) zero_le)
  rcases (primrecSuccIff_63 h' h0).mp hle with h1 | ⟨h1, -⟩ <;> linarith

theorem ltOfLeOfLtZeroLeLt_4 {γ γ' : Γ} (h : γ ≠ 0) (hlt : γ < γ') (ho : primrecSucc γ = primrecSucc γ') :
    logLeNatAbs γ < logLeNatAbs γ' := by
  have h' : γ' ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le hlt)
  rcases (primrecSuccIff_63 h h').mp hlt.le with h1 | ⟨h1, -⟩
  · exact h1
  · exact absurd (finitePlaceMaximalIdealInjEq h h' h1 ho) (ne_of_lt hlt)

theorem valuationNeZeroIffLt_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {γ : Γ} (ho : primrecSucc γ = 0) (g : F)
    (h : γ < S.finsuppStrictBound g) : γ < S.w d g := by
  have hg : g ≠ 0 := by
    rintro rfl
    simp at h
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  by_cases h0 : γ = 0
  · rw [h0]; exact zero_lt_iff.mpr hd
  apply leOfNotGtLeAntisymmLt hd
  rw [S.size d g]
  exact ltOfLeOfLtZeroLeLt_4 h0 h (by rw [ho, S.hPrimrecSuccEqZero])

theorem valuationNeZeroIffLt_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) {g h : F}
    (hlt : S.finsuppStrictBound g < S.finsuppStrictBound h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by
    rintro rfl
    simp at hlt
  have hd : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).mpr hh
  by_cases hg : g = 0
  · rw [hg, map_zero]; exact zero_lt_iff.mpr hd
  apply leOfNotGtLeAntisymmLt hd
  rw [S.size d g, S.size d h]
  exact ltOfLeOfLtZeroLeLt_4 ((Valuation.ne_zero_iff _).mpr hg) hlt (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero])

theorem ltOrGtOfNeMapPowEq_2 {F : Type} [Field F] {w : Valuation F Γ} {x y : F}
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hl | hl
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow,
      max_eq_right hl.le] at h
    exact lt_irrefl _ h
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left hl.le] at h
    exact lt_irrefl _ h

theorem maxIdentity_253 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    fin_cases j <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun j => w (c j)) (Finset.mem_univ _)

theorem algebraMapMapOfNatEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, algebraMapIdentity_27 S d]

theorem divEqMulInvMulLeMulLeftLe_3 {a b : Γ} (c : Γ) (h : a ≤ b) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

theorem symbolEq_3 {F : Type} (c : Fin 4 → F) :
    existsFrameFlat c 0 = c 2 ∧ existsFrameFlat c 1 = c 3 ∧ existsFrameFlat c 2 = c 0 ∧ existsFrameFlat c 3 = c 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem cIdentity_40 {F : Type} (c : Fin 4 → F) : existsFrameFlat (existsFrameFlat c) = c := by
  funext j; fin_cases j <;> rfl

theorem cIdentityEq_3 {F : Type} (s s' : Bool) (x : Fin 4 → F) :
    resultantIffRoots s' x = resultantIffRoots s x ∨ resultantIffRoots s' x = existsFrameFlat (resultantIffRoots s x) := by
  cases s <;> cases s' <;> simp [resultantIffRoots, cIdentity_40]

theorem maxIdentityMaxCommEq_7 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  rw [maxIdentity_253, maxIdentity_253]; exact max_comm _ _

theorem univBound_21 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (k l : Fin 4) :
    w (coordinateWronskian D c k l) ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2) := by
  have h : ∀ j : Fin 4, existsFrameFlat c (j + 2) = c j := by intro j; fin_cases j <;> rfl
  have e : coordinateWronskian D (existsFrameFlat c) (k + 2) (l + 2) = coordinateWronskian D c k l := by simp only [coordinateWronskian, h]
  exact Finset.le_sup_of_le (Finset.mem_univ (k + 2, l + 2)) (le_of_eq (by rw [← e]))

theorem lamIdentity_69 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) :
    lamInProof_67 D b = lamInProof_63 D b + 2 * essFiniteTypeEqTrdeg D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  have hD := congrArg D hb.eq
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have key1Impl :
      b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3) = 0 := by
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination (-1 : F) * hD
  have key2Impl : b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8 = 0 := by linear_combination hb.eq
  have e1 : lamInProof_67 D b - lamInProof_63 D b - 2 * essFiniteTypeEqTrdeg D b = lam D b / (b 1 ^ 4 * b 3 ^ 4) *
      ((b 2 ^ 7 * D (b 2) - b 0 ^ 7 * D (b 0) + b 1 ^ 7 * D (b 1) - b 3 ^ 7 * D (b 3)) +
        D (b 3) / b 3 * (b 0 ^ 8 - b 1 ^ 8 - b 2 ^ 8 + b 3 ^ 8)) := by
    unfold lamInProof_67 lamInProof_63 essFiniteTypeEqTrdeg eighthPowerDifference lam coordinateWronskian
    field_simp
    ring
  rw [key1Impl, key2Impl] at e1
  linear_combination e1

theorem equivPermLinearCombinationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) : essFiniteTypeEqTrdeg D (existsFrameFlat b) = essFiniteTypeEqTrdeg D b := by
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  have hbe : eighthPowerDifference (existsFrameFlat b) = eighthPowerDifference b := by
    show b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
    linear_combination (-1 : F) * hb.eq
  have hlam : lam D (existsFrameFlat b) = - lam D b := by
    show coordinateWronskian D (existsFrameFlat b) 3 1 / (b 3 * b 1) = -(coordinateWronskian D b 3 1 / (b 1 * b 3))
    simp only [coordinateWronskian, symbolEq_3]
    field_simp
    ring
  unfold essFiniteTypeEqTrdeg
  rw [hlam, hbe]
  show (-lam D b) ^ 2 * eighthPowerDifference b / (2 * b 3 ^ 4 * b 1 ^ 4) =
    lam D b ^ 2 * eighthPowerDifference b / (2 * b 1 ^ 4 * b 3 ^ 4)
  ring

theorem lamIdentity_80 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) : lamInProof_63 D (existsFrameFlat b) = -lamInProof_67 D b := by
  have h1 := hb.ne 1
  have h2 := hb.ne 2
  have h3 := hb.ne 3
  unfold lamInProof_63 lamInProof_67 lam
  simp only [coordinateWronskian, symbolEq_3]
  field_simp
  ring

theorem lamIdentity_95 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : SubMatrixRelEqCases D b) : lamInProof_67 D (existsFrameFlat b) = -lamInProof_63 D b := by
  have h0 := hb.ne 0
  have h1 := hb.ne 1
  have h3 := hb.ne 3
  unfold lamInProof_63 lamInProof_67 lam
  simp only [coordinateWronskian, symbolEq_3]
  field_simp
  ring

theorem pushNegValuationLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hb1 : b 1 ≠ 0)
    (h01Impl : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hR : ToMultisetCondition D w δ b) :
    w (b 1) ≤ w (b 3) := by
  by_contra hlt
  push_neg at hlt
  have hP : w (b 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hb1
  have hN : maxCoordinateValuation w b = w (b 1) := by
    rw [maxIdentity_253, h01Impl, h23, max_self, max_self, max_eq_left hlt.le]
  have hem : firstPairValuationRatio w b = 1 := by rw [firstPairValuationRatio, h01Impl, max_self, hN, div_self hP]
  unfold ToMultisetCondition at hR
  rw [if_neg (by rw [hem]; exact lt_irrefl 1)] at hR
  have he := hR.1
  rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, hN, div_eq_one_iff_eq hP] at he
  have heImpl : max (w (b 2)) (w (b 3)) = w (b 1) := he
  rw [h23, max_self] at heImpl
  exact absurd heImpl (ne_of_lt hlt)

theorem lamLtMul {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (X : Γ) (g : F)
    (hb : SubMatrixRelEqCases D b) (hX : X ≠ 0)
    (h01Impl : w (b 0) = w (b 1)) (h23 : w (b 2) = w (b 3)) (hPQ : w (b 1) ≤ w (b 3))
    (algebraMapInProof_156 : w (eighthPowerDifference b) < w (4 * b 1 ^ 8))
    (hg : w g ≤ Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
    (hG : X ^ 2 < w ((2 * (b 1 / b 3 * (g / b 3 ^ 2)) ^ 2) ^ 2))
    (hx : maxNonnegative_3 D w δ b ≤ X ^ 2) (hN : maxNonnegativeNonnegative D w δ b ≤ w 2 * X) :
    w (essFiniteTypeEqTrdeg D b) ≤ X ∧ w (lamInProof_63 D b) ≤ w 2 * X ∧ w (lamInProof_67 D b) ≤ w 2 * X ∧
      (w (b 1) < w (b 3) → w (lamInProof_63 D b) < w 2 * X) := by
  have hb0Impl := hb.ne 0
  have hb1 := hb.ne 1
  have coeffInProof_53 := hb.ne 3
  have hQ : w (b 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr coeffInProof_53
  have hRootNeValuation : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hN' : maxCoordinateValuation w b = w (b 3) := by
    rw [maxIdentity_253, h01Impl, h23, max_self, max_self, max_eq_right hPQ]
  have hem : firstPairValuationRatio w b = w (b 1 / b 3) := by
    rw [firstPairValuationRatio, h01Impl, max_self, hN', map_div₀]
  have hep : maxWronskianRatio D w b = (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) /
      w (b 3) ^ 2 := by rw [maxWronskianRatio, hN']
  have hUnivBound : ∀ x : F, w x ≤ (Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2)) →
      w (x / b 3 ^ 2) ≤ maxWronskianRatio D w b := by
    intro x hx'
    rw [hep, map_div₀, map_pow]
    exact divEqMulInvMulLeMulLeftLe_3 _ hx'
  have hPowIdentity_208 : w (coordinateWronskian D b 3 1 / b 3 ^ 2) ≤ maxWronskianRatio D w b :=
    hUnivBound _ (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
      (Finset.mem_univ (3, 1)))
  have hnb : eighthPowerGapRatio w b = w (eighthPowerDifference b / b 3 ^ 8) := by rw [eighthPowerGapRatio, hN', map_div₀, map_pow]
  have hPowEqMapMul_3 : w 4 * firstPairValuationRatio w b ^ 8 = w (4 * (b 1 / b 3) ^ 8) := by rw [hem, map_mul, map_pow]
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hr : w (eighthPowerDifference b / (4 * b 1 ^ 8)) < 1 := by
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le algebraMapInProof_156)).mpr algebraMapInProof_156
  have hPowEqBy_665 : eighthPowerGapRatio w b < w 4 * firstPairValuationRatio w b ^ 8 := by
    have e : eighthPowerDifference b / b 3 ^ 8 = 4 * (b 1 / b 3) ^ 8 * (eighthPowerDifference b / (4 * b 1 ^ 8)) := by
      field_simp
    rw [hnb, hPowEqMapMul_3, e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ?_) hr
    exact (Valuation.ne_zero_iff _).mpr (by simp [hb1, coeffInProof_53, h4])
  have hPowEqBy_559 : w (essFiniteTypeEqTrdeg D b) ^ 2 ≤ weightedWronskianRatio D w b := by
    rw [weightedWronskianRatio, max_eq_right hPowEqBy_665.le]
    have cardInProof_2 : essFiniteTypeEqTrdeg D b ^ 2 = (coordinateWronskian D b 3 1 / b 3 ^ 2) ^ 4 * (eighthPowerDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8)) := by
      unfold essFiniteTypeEqTrdeg lam
      field_simp
      ring
    have eW : w ((coordinateWronskian D b 3 1 / b 3 ^ 2) ^ 4 * (eighthPowerDifference b / b 3 ^ 8) ^ 2 /
        ((b 1 / b 3) ^ 4 * (4 * (b 1 / b 3) ^ 8))) = w (coordinateWronskian D b 3 1 / b 3 ^ 2) ^ 4 * eighthPowerGapRatio w b ^ 2 /
        (firstPairValuationRatio w b ^ 4 * (w 4 * firstPairValuationRatio w b ^ 8)) := by
      rw [hnb, hem]
      simp only [map_mul, map_div₀, map_pow]
    rw [← map_pow, cardInProof_2, eW]
    exact divEqMulInvMulLeMulLeftLe_3 _ (mul_le_mul_left (pow_le_pow_left' hPowIdentity_208 4) _)
  have hPowEqPolynomial_2 : weightedWronskianRatio D w b ≤ maxNonnegative_3 D w δ b := le_max_of_le_left (le_max_right _ _)
  have evalIdentity_27 : w (essFiniteTypeEqTrdeg D b) ≤ X :=
    (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).mp ((hPowEqBy_559.trans hPowEqPolynomial_2).trans hx)
  have hbrImpl : maxNonnegative_3 D w δ b ≤ (w 2 * (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 2) ^ 2 := by
    refine hx.trans (hG.le.trans ?_)
    rw [map_pow, map_mul, map_pow, map_mul, ← hem]
    exact pow_le_pow_left' (mul_le_mul_right (pow_le_pow_left'
      (mul_le_mul_right (hUnivBound g hg) _) 2) _) 2
  have hNeInProof : pairedWronskianRatio D w b * maxWronskianRatio D w b ≤ w 2 * X := by
    have e : maxNonnegativeNonnegative D w δ b = pairedWronskianRatio D w b * maxWronskianRatio D w b := by rw [maxNonnegativeNonnegative, if_pos hbrImpl]
    exact e ▸ hN
  have hPolynomialIdentityEqDistNonneg : w (coordinateWronskian D b 0 1 / b 3 ^ 2) ≤ pairedWronskianRatio D w b := by
    rw [pairedWronskianRatio, hN', map_div₀, map_pow]
    exact divEqMulInvMulLeMulLeftLe_3 _ (le_max_left _ _)
  have eT : lamInProof_63 D b = coordinateWronskian D b 0 1 / b 3 ^ 2 * (coordinateWronskian D b 3 1 / b 3 ^ 2) * (b 0 / b 1) ^ 7 *
      (b 1 / b 3) * (-1) := by
    unfold lamInProof_63 lam coordinateWronskian
    field_simp
    ring
  have hT : w (lamInProof_63 D b) ≤ w 2 * X * w (b 1 / b 3) := by
    have hb01 : w (b 0 / b 1) = 1 := by
      rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff _).mpr hb1)]
    rw [eT, Valuation.map_mul, Valuation.map_neg, map_one, mul_one, Valuation.map_mul,
      Valuation.map_mul, map_pow, hb01, one_pow, mul_one, Valuation.map_mul]
    exact mul_le_mul_left ((mul_le_mul' hPolynomialIdentityEqDistNonneg hPowIdentity_208).trans hNeInProof) _
  have hq1Impl : w (b 1 / b 3) ≤ 1 := by
    rw [map_div₀]; exact (div_le_one₀ (zero_lt_iff.mpr hQ)).mpr hPQ
  have hMulEqZeroLtIff : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hRootNeValuation hX)
  have h12 : w (lamInProof_63 D b) ≤ w 2 * X := hT.trans (mul_le_of_le_one_right' hq1Impl)
  refine ⟨evalIdentity_27, h12, ?_, fun hlt => hT.trans_lt (mul_lt_of_lt_one_right hMulEqZeroLtIff ?_)⟩
  · rw [lamIdentity_69 D b hb]
    refine (Valuation.map_add _ _ _).trans (max_le h12 ?_)
    rw [map_mul]
    exact mul_le_mul_right evalIdentity_27 _
  · rw [map_div₀]; exact (div_lt_one₀ (zero_lt_iff.mpr hQ)).mpr hlt

theorem lamLtAlgebraMap (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hlt : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set ζ := algebraMap K F z with hζ
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  set c := subMemSubmodule a ζ (i, s) with hc
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hscImpl : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ memComplSingletonIff S.subgroupEquivIdentity hz' hs (i, s)).1
  have hc0 := hscImpl.ne 0
  have hc1 := hscImpl.ne 1
  have hc3 := hscImpl.ne 3
  have hX : X ≠ 0 := ht.1.1
  have hbe : c 2 ^ 8 - c 3 ^ 8 = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hscImpl.eq
  have h4 : ∀ w : Valuation F Γ, w 2 < 1 → w 4 ≤ 1 := by
    intro w hw
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' hw.le hw.le
  have hLtOfLtOfLeDistinct_2 := maxIdentity_253 S.finsuppStrictBound c
  have hFractionalIdealDistinct : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr hc0)) ?_)
    rw [hLtOfLtOfLeDistinct_2]; exact le_max_of_le_left (le_max_left _ _)
  have hlt' : S.finsuppStrictBound (eighthPowerDifference c) < S.finsuppStrictBound 4 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := by
    have h := hlt
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rwa [div_pow, ← mul_div_assoc,
      div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 8 hFractionalIdealDistinct))] at h
  have hPermIdentity : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) :=
    ltOrGtOfNeMapPowEq_2 (lt_of_lt_of_le hlt' (mul_le_of_le_one_left' (h4 _ memComplSingletonIff)))
  have hM0Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = S.finsuppStrictBound (c 1) := by rw [hPermIdentity, max_self]
  have hMaxIdentity_40 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
    have hR' := hR
    unfold ToMultisetCondition at hR'
    split_ifs at hR' with hem
    · unfold firstPairValuationRatio at hem
      rw [div_lt_one₀ (zero_lt_iff.mpr hFractionalIdealDistinct)] at hem
      rw [hLtOfLtOfLeDistinct_2] at hem ⊢
      rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hem; exact absurd hem (lt_irrefl _)
    · have he := hR'.1
      rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, div_eq_one_iff_eq hFractionalIdealDistinct] at he
      exact he
  have epsInProof_12 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := by
    apply ltOrGtOfNeMapPowEq_2
    rw [hbe, hMaxIdentity_40]
    refine lt_of_lt_of_le hlt' ((mul_le_of_le_one_left' (h4 _ memComplSingletonIff)).trans
      (pow_le_pow_left' ?_ 8))
    rw [hLtOfLtOfLeDistinct_2]; exact le_max_left _ _
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 3) := by rw [← hMaxIdentity_40, epsInProof_12, max_self]
  have h13 : S.finsuppStrictBound (c 1) ≤ S.finsuppStrictBound (c 3) := by
    rw [← inlInr, hLtOfLtOfLeDistinct_2]; exact le_max_of_le_left (le_max_right _ _)
  have hd1Impl : S.finsuppStrictBound (eighthPowerDifference c) < S.finsuppStrictBound (4 * c 1 ^ 8) := by rw [map_mul, map_pow, ← hM0Impl]; exact hlt'
  have hD3EqAdd : S.finsuppStrictBound (eighthPowerDifference c) < S.finsuppStrictBound (4 * c 3 ^ 8) := lt_of_lt_of_le hd1Impl (by
    rw [map_mul, map_pow, map_mul, map_pow]; exact mul_le_mul_right (pow_le_pow_left' h13 8) _)
  obtain ⟨q0, -, hq0Impl⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
  have hg0 : S.finsuppStrictBound (coordinateWronskian D c q0.1 q0.2) ≠ 0 := by
    rw [← hq0Impl]
    refine ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff S.finsuppStrictBound).mpr
      (hscImpl.atTopAlgebraMap 0 1 (by decide)))) ?_)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (0, 1))
  have hgne : coordinateWronskian D c q0.1 q0.2 ≠ 0 := (Valuation.ne_zero_iff _).mp hg0
  have hMvPolynomialEqDegree : X ^ 2 < S.finsuppStrictBound ((2 * (c 1 / c 3 * (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2) := by
    have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c = S.finsuppStrictBound (c 1 / c 3) := by rw [firstPairValuationRatio, hM0Impl, inlInr, map_div₀]
    have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound c = S.finsuppStrictBound (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) := by
      rw [maxWronskianRatio, hq0Impl, inlInr, map_div₀, map_pow]
    have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c = S.finsuppStrictBound (eighthPowerDifference c / c 3 ^ 8) := by rw [eighthPowerGapRatio, inlInr, map_div₀, map_pow]
    rw [← hpos, weightedWronskianRatio, max_eq_right hlt.le, hEmNeZero, hValueNeZero_27, hNbNonneg]
    have e : (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8)) =
        (2 * (c 1 / c 3 * (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (eighthPowerDifference c / (4 * c 1 ^ 8)) ^ 2 := by
      field_simp
      ring
    have e' : S.finsuppStrictBound (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * S.finsuppStrictBound (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        (S.finsuppStrictBound (c 1 / c 3) ^ 4 * (S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1 / c 3) ^ 8)) =
        S.finsuppStrictBound ((coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (4 * (c 1 / c 3) ^ 8))) := by
      simp only [map_mul, map_div₀, map_pow]
    rw [e', e, map_mul]
    refine mul_lt_of_lt_one_right (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr
      (by simp [hc1, hc3, hgne]))) ?_
    rw [map_pow]
    refine pow_lt_one₀ zero_le ?_ two_ne_zero
    rw [map_div₀]
    exact (div_lt_one₀ (lt_of_le_of_lt zero_le hd1Impl)).mpr hd1Impl
  have hHeightLe : X ^ 2 < S.finsuppStrictBound ((2 * (c 3 / c 1 * (coordinateWronskian D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2) := by
    refine lt_of_lt_of_le hMvPolynomialEqDegree ?_
    have e : (2 * (c 3 / c 1 * (coordinateWronskian D c q0.1 q0.2 / c 1 ^ 2)) ^ 2) ^ 2 =
        (2 * (c 1 / c 3 * (coordinateWronskian D c q0.1 q0.2 / c 3 ^ 2)) ^ 2) ^ 2 * (c 3 / c 1) ^ 16 := by
      field_simp
    rw [e, map_mul]
    refine le_mul_of_one_le_right' ?_
    rw [map_pow]
    refine one_le_pow₀ ?_
    rw [map_div₀]
    exact (one_le_div₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hc1))).mpr h13
  have hPrimrecSuccEqZero_3 : primrecSucc (X ^ 2) = 0 := by rw [← hS0, ← map_pow]; exact S.hPrimrecSuccEqZero _
  intro d
  have hw2Impl := algebraMapMapOfNatEq_2 S d
  have h2InProof_3 : S.w d 2 < 1 := hw2Impl ▸ memComplSingletonIff
  have hFinrankEqFinrankPos := valuationNeZeroIffLt_8 S d hd1Impl
  have hNormEqMulLeMulOfNonnegRight := valuationNeZeroIffLt_8 S d hD3EqAdd
  have aIdentity_3 : S.w d (c 0) = S.w d (c 1) := by
    apply ltOrGtOfNeMapPowEq_2
    refine lt_of_lt_of_le hFinrankEqFinrankPos ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h2InProof_3)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hAddEqValuation_4 : S.w d (c 2) = S.w d (c 3) := by
    apply ltOrGtOfNeMapPowEq_2
    rw [hbe]
    refine lt_of_lt_of_le hNormEqMulLeMulOfNonnegRight ?_
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_left' (h4 _ h2InProof_3)).trans (pow_le_pow_left' (le_max_right _ _) 8)
  have hMaxIdentity_15 : maxCoordinateValuation (S.w d) c = max (S.w d (c 1)) (S.w d (c 3)) := by
    rw [maxIdentity_253, aIdentity_3, hAddEqValuation_4, max_self, max_self]
  obtain ⟨s', hR'⟩ := ((hAnalyticAtLeMax K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hch := maxNonnegative_6 pderivInProof_11 S a ζ hz' hs d (i, s')
  have hScIdentity_6 := hch.1
  obtain ⟨hx', hN', -⟩ := hch.2 hR'
  have hxd : maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s')) ≤ X ^ 2 := hx' ▸ ht.1.2.2.2 d
  have hNdImpl : maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s')) ≤ S.w d 2 * X := hN' ▸ ht.2.2.2 d
  have hP : S.w d (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc1
  have hQ : S.w d (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr hc3
  rcases cIdentityEq_3 s s' (evalEqZero_3 ζ i a) with hs' | hs'
  ·
    have hcc : subMemSubmodule a ζ (i, s') = c := hs'
    rw [hcc] at hR' hxd hNdImpl
    have hPQ := pushNegValuationLe D (S.w d) (S.δ d) c hc1 aIdentity_3 hAddEqValuation_4 hR'
    obtain ⟨h1, h2, h3, h4Impl⟩ := lamLtMul D (S.w d) (S.δ d) c X (coordinateWronskian D c q0.1 q0.2) hscImpl
      hX aIdentity_3 hAddEqValuation_4 hPQ hFinrankEqFinrankPos (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ q0)) (valuationNeZeroIffLt_4 S d hPrimrecSuccEqZero_3 _ hMvPolynomialEqDegree) hxd hNdImpl
    rw [hw2Impl] at h2 h3 h4Impl
    refine ⟨h1, h2, h3, fun hem => h4Impl ?_, fun hem => ?_⟩
    · by_contra hn
      have hle : S.w d (c 3) ≤ S.w d (c 1) := le_of_not_gt hn
      rw [firstPairValuationRatio, aIdentity_3, max_self, hMaxIdentity_15, max_eq_left hle, div_self hP] at hem
      exact lt_irrefl _ hem
    · rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, hMaxIdentity_15, max_eq_right hPQ] at hem
      have symbolInProof_4 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hAddEqValuation_4, max_self, div_self hQ] at symbolInProof_4
      exact absurd symbolInProof_4 (lt_irrefl _)
  ·
    have hcc : subMemSubmodule a ζ (i, s') = existsFrameFlat c := hs'
    rw [hcc] at hR' hxd hNdImpl hScIdentity_6
    have hPQ := pushNegValuationLe D (S.w d) (S.δ d) (existsFrameFlat c) hc3 hAddEqValuation_4 aIdentity_3 hR'
    have hPQ' : S.w d (c 3) ≤ S.w d (c 1) := hPQ
    have hbx : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by rw [← hbe]; rfl
    obtain ⟨h1, h2, h3, h4Impl⟩ := lamLtMul D (S.w d) (S.δ d) (existsFrameFlat c) X
      (coordinateWronskian D c q0.1 q0.2) hScIdentity_6 hX hAddEqValuation_4 aIdentity_3 hPQ (by rw [hbx]; exact hNormEqMulLeMulOfNonnegRight)
      (univBound_21 D (S.w d) c q0.1 q0.2)
      (valuationNeZeroIffLt_4 S d hPrimrecSuccEqZero_3 _ hHeightLe) hxd hNdImpl
    rw [hw2Impl, lamIdentity_80 D c hscImpl, Valuation.map_neg] at h2 h4Impl
    rw [hw2Impl, lamIdentity_95 D c hscImpl, Valuation.map_neg] at h3
    rw [equivPermLinearCombinationEq_3 D c hscImpl] at h1
    refine ⟨h1, h3, h2, fun hem => ?_, fun hem => h4Impl ?_⟩
    · rw [firstPairValuationRatio, aIdentity_3, max_self, hMaxIdentity_15, max_eq_left hPQ', div_self hP] at hem
      exact absurd hem (lt_irrefl _)
    · by_contra hn
      have hle : S.w d (c 1) ≤ S.w d (c 3) := le_of_not_gt hn
      rw [firstPairValuationRatio, maxIdentityMaxCommEq_7, hMaxIdentity_15, max_eq_right hle] at hem
      have symbolInProof_4 : max (S.w d (c 2)) (S.w d (c 3)) / S.w d (c 3) < 1 := hem
      rw [hAddEqValuation_4, max_self, div_self hQ] at symbolInProof_4
      exact lt_irrefl _ symbolInProof_4

theorem powIdentity_1049 {F : Type} [Field F] {x y : F} (hx : x ≠ 0) :
    x ^ 8 * (y / x) = x ^ 7 * y := by
  field_simp

theorem mulEqSub_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (i j : Fin 4) (hi : c i ≠ 0) (hj : c j ≠ 0) :
    coordinateWronskian D c i j / (c i * c j) = D (c j) / c j - D (c i) / c i := by
  unfold coordinateWronskian
  field_simp

theorem powIdentity_749 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F)
    (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 8 * (coordinateWronskian D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (coordinateWronskian D c 1 0 / (c 1 * c 0)) =
      coordinateWronskian D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8) := by
  have h8Impl := congrArg D heq
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h8Impl
  have hD : c 0 ^ 8 * (D (c 0) / c 0) + c 3 ^ 8 * (D (c 3) / c 3) =
      c 1 ^ 8 * (D (c 1) / c 1) + c 2 ^ 8 * (D (c 2) / c 2) := by
    rw [powIdentity_1049 (hNeInProof 0), powIdentity_1049 (hNeInProof 1), powIdentity_1049 (hNeInProof 2),
      powIdentity_1049 (hNeInProof 3)]
    have hPowEqOnePow : (8 : F) * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1)
        - c 2 ^ 7 * D (c 2)) = 0 := by
      norm_num at h8Impl
      linear_combination h8Impl
    rcases mul_eq_zero.mp hPowEqOnePow with h | h
    · exact absurd h (by norm_num)
    · linear_combination h
  rw [mulEqSub_22 D c 3 2 (hNeInProof 3) (hNeInProof 2), mulEqSub_22 D c 1 0 (hNeInProof 1) (hNeInProof 0),
    mulEqSub_22 D c 3 1 (hNeInProof 3) (hNeInProof 1)]
  linear_combination (-1 : F) * hD + (D (c 3) / c 3) * heq

theorem lamEqMul_4 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    lamInProof_67 D c - lamInProof_63 D c = 2 * essFiniteTypeEqTrdeg D c := by
  have hk := powIdentity_749 D c hNeInProof heq
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  calc lamInProof_67 D c - lamInProof_63 D c = lam D c / (c 1 ^ 4 * c 3 ^ 4) *
        (c 2 ^ 8 * (coordinateWronskian D c 3 2 / (c 3 * c 2)) - c 0 ^ 8 * (coordinateWronskian D c 1 0 / (c 1 * c 0))) := by
        unfold lamInProof_67 lamInProof_63
        field_simp
    _ = lam D c / (c 1 ^ 4 * c 3 ^ 4) * (coordinateWronskian D c 3 1 / (c 3 * c 1) * (c 0 ^ 8 - c 1 ^ 8)) := by
        rw [hk]
    _ = 2 * essFiniteTypeEqTrdeg D c := by
        unfold essFiniteTypeEqTrdeg eighthPowerDifference lam
        field_simp

theorem xBound_22 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (X : Γ)
    (hNeInProof : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (h12 : S.w d (lamInProof_63 D c) ≤ S.finsuppStrictBound 2 * X) (ltTransPolynomialIdentityLt : S.w d (lamInProof_67 D c) ≤ S.finsuppStrictBound 2 * X) :
    S.w d (essFiniteTypeEqTrdeg D c) ≤ X := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  have hw2Impl : S.w d 2 = S.finsuppStrictBound 2 := by
    by_cases h2 : (2 : F) = 0
    · exact absurd h2 two_ne_zero
    have hK : (2 : K) ≠ 0 := by
      intro h
      apply h2
      rw [e, h, map_zero]
    have h0 : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr hK
    rw [e]
    exact finitePlaceMaximalIdealInjEq (by simpa using h0) (by simpa using h0) (S.size d _) (by rw [S.const d 2, S.hPrimrecSuccEqZero])
  have hz : S.w d 2 ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact two_ne_zero
  have hm : S.w d 2 * S.w d (essFiniteTypeEqTrdeg D c) ≤ S.w d 2 * X := by
    rw [← map_mul, ← lamEqMul_4 D c hNeInProof heq, hw2Impl]
    exact le_trans (Valuation.map_sub _ _ _) (max_le ltTransPolynomialIdentityLt h12)
  calc S.w d (essFiniteTypeEqTrdeg D c) = (S.w d 2)⁻¹ * (S.w d 2 * S.w d (essFiniteTypeEqTrdeg D c)) := by
        rw [inv_mul_cancel_left₀ hz]
    _ ≤ (S.w d 2)⁻¹ * (S.w d 2 * X) := by gcongr
    _ = X := inv_mul_cancel_left₀ hz _

theorem lamIdentity_114 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    lamInProof_63 D (existsFrameFlat c) = - lamInProof_67 D c := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  simp only [lamInProof_63, lamInProof_67, lam, coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem lamIdentity_91 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    lamInProof_67 D (existsFrameFlat c) = - lamInProof_63 D c := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  simp only [lamInProof_63, lamInProof_67, lam, coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  field_simp
  ring

theorem linearCombinationEquivPermEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    essFiniteTypeEqTrdeg D (existsFrameFlat c) = essFiniteTypeEqTrdeg D c := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -heq
  simp only [essFiniteTypeEqTrdeg, eighthPowerDifference, lam, coordinateWronskian, existsFrameFlat, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [hb]
  field_simp
  ring

def withZeroMap_8 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem monotoneInProof_83 : Monotone withZeroMap_8 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem multiplicativeIdentity_15 {γ : Γ} (h : γ ≠ 0) :
    withZeroMap_8 γ =
      ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [xEqHahnSeries h]
  unfold withZeroMap_8
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem mapZeroConvRhsEq {γ : Γ} (h : primrecSucc γ = 0) : withZeroMap_8 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [multiplicativeIdentity_15 h0]
  conv_rhs => rw [xEqHahnSeries h0, h, neg_zero]

theorem mapZeroValuationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    withZeroMap_8 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [multiplicativeIdentity_15 h1, S.size d g]
  conv_rhs => rw [xEqHahnSeries h0, S.hPrimrecSuccEqZero g, neg_zero]

theorem unfoldApplySupEqSupCompOfLinearEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_8 (maxCoordinateValuation (S.w d) b) = maxCoordinateValuation S.finsuppStrictBound b := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_83 (map_zero _)]
  simp only [Function.comp_def, mapZeroValuationEq_3]

theorem unfoldMapDivEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_8 (firstPairValuationRatio (S.w d) b) = firstPairValuationRatio S.finsuppStrictBound b := by
  unfold firstPairValuationRatio
  rw [map_div₀, monotoneInProof_83.map_max, mapZeroValuationEq_3, mapZeroValuationEq_3,
    unfoldApplySupEqSupCompOfLinearEq]

theorem yStrictBound_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) {Y : Γ} (hY : primrecSucc Y = 0)
    (h : S.finsuppStrictBound g < Y) : S.w d g < Y := by
  by_contra hc
  have h1 := monotoneInProof_83 (not_lt.mp hc)
  rw [mapZeroConvRhsEq hY, mapZeroValuationEq_3] at h1
  exact absurd h (not_lt.mpr h1)

theorem algebraMapMapOfNatEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : S.w d 2 = S.finsuppStrictBound 2 := by
  have e : (2 : F) = algebraMap K F 2 := (map_ofNat (algebraMap K F) 2).symm
  rw [e, algebraMapIdentity_27 S d]

theorem monotoneMapMul {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := by
  have hp := fun x => mapZeroValuationEq_3 S d x
  obtain ⟨haddImpl, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := monotoneInProof_83 (haddImpl g h)
    rwa [map_mul, monotoneInProof_83.map_max, hp, hp, hp, hp] at this
  · have := monotoneInProof_83 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := monotoneInProof_83 hpr
    rwa [map_mul, hp, hp] at this

theorem bIdentity_32 {F : Type} (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext j
  fin_cases j <;> rfl

theorem bIdentityEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    subMemSubmodule a ζ (i, !s) = existsFrameFlat (subMemSubmodule a ζ (i, s)) := by
  cases s <;> simp [subMemSubmodule, resultantIffRoots, bIdentity_32]

theorem unfoldLeAntisymmEq_34 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1)
  · refine Finset.sup_le fun j _ => ?_
    fin_cases j
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ 1)

theorem oneIdentity_218 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F)
    (h : firstPairValuationRatio (S.w d) b = 1) : firstPairValuationRatio S.finsuppStrictBound b = 1 := by
  rw [← unfoldMapDivEq_2 S d, h, map_one]

theorem unfoldMatrixEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) :
    deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) 0 = deletedCoordinateMinor D c (δ ∘ c) 2 := by
  unfold deletedCoordinateMinor
  simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

def lamInProof_60 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) : F :=
  2 * (c 1 / c 3) ^ 4 * lam D c ^ 2

def symbolInProof_2 {F : Type} [Field F] (c : Fin 4 → F) : F := ((c 0 / c 1) ^ 4 - 1) / 2

def symbolLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  2 * symbol D δ (c 0 / c 1) (c 1 / c 3) / lam D c

def lamSymbolLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) : F :=
  c 2 * equivPerm_6 D δ (existsFrameFlat c) / 2 - lamInProof_60 D c * symbolLam D δ c ^ 2 - lamInProof_63 D c / 2

def PrimrecSuccCondition_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ) : Prop :=
  SubMatrixRelEqCases D c ∧ X ≠ 0 ∧ primrecSucc X = 0 ∧ ToMultisetCondition D S.finsuppStrictBound S.δ0 c ∧ S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) ∧
    S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c ∧ S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c ∧ eighthPowerGapRatio S.finsuppStrictBound c = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound c ^ 8 ∧
    X = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ∧ S.finsuppStrictBound (essFiniteTypeEqTrdeg D c) = X ∧
    pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ S.finsuppStrictBound 2 * X ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 c) < X

namespace lamLtAlgebraMap_2

theorem leSupMemUnivEq_7 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hmax : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c) (hlt : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8) :
    w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c := by
  have h2 : w (c 2) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  rcases lt_or_eq_of_le h2 with l2Impl | e2
  · exfalso
    have e3Impl : w (c 3) = maxCoordinateValuation w c := by
      rcases max_choice (w (c 2)) (w (c 3)) with h | h <;> rw [h] at hmax
      · exact absurd hmax (ne_of_lt l2Impl)
      · exact hmax
    have hl : w (c 2 ^ 8) < w (c 3 ^ 8) := by
      rw [map_pow, map_pow, e3Impl]
      exact pow_lt_pow_left₀ l2Impl zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w hl, map_pow, e3Impl] at hlt
    exact lt_irrefl _ hlt
  · refine ⟨e2, ?_⟩
    rcases lt_or_eq_of_le h3 with expLeNorm | e3Impl
    · exfalso
      have hl : w (c 3 ^ 8) < w (c 2 ^ 8) := by
        rw [map_pow, map_pow, e2]
        exact pow_lt_pow_left₀ expLeNorm zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left w hl, map_pow, e2] at hlt
      exact lt_irrefl _ hlt
    · exact e3Impl


theorem linearCombinationLeSupLe {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hR : ToMultisetCondition D w δ c) :
    w (c 2) = maxCoordinateValuation w c ∧ w (c 3) = maxCoordinateValuation w c ∧ firstPairValuationRatio w (existsFrameFlat c) = 1 ∧ firstPairValuationRatio w c ≤ 1 := by
  have hb : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hs.eq
  have h0 : w (c 0) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 0)
  have h1 : w (c 1) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
  have h2 : w (c 2) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 2)
  have h3 : w (c 3) ≤ maxCoordinateValuation w c := Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 3)
  have hN : 0 < maxCoordinateValuation w c :=
    lt_of_lt_of_le (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr (hs.ne 0))) h0
  have hkeyImpl : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c ∧ w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    unfold ToMultisetCondition at hR
    split_ifs at hR with hem
    · unfold firstPairValuationRatio at hem
      rw [div_lt_one₀ hN] at hem
      have analyticAtInProof : w (c 0) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_left _ _) hem
      have l1 : w (c 1) < maxCoordinateValuation w c := lt_of_le_of_lt (le_max_right _ _) hem
      refine ⟨?_, ?_⟩
      · rcases le_or_gt (maxCoordinateValuation w c) (max (w (c 2)) (w (c 3))) with h | h
        · exact le_antisymm (max_le h2 h3) h
        · exfalso
          have hs' : maxCoordinateValuation w c < maxCoordinateValuation w c := by
            refine (Finset.sup_lt_iff hN).mpr fun j _ => ?_
            fin_cases j
            · exact analyticAtInProof
            · exact l1
            · exact lt_of_le_of_lt (le_max_left _ _) h
            · exact lt_of_le_of_lt (le_max_right _ _) h
          exact lt_irrefl _ hs'
      · rw [hb]
        apply Valuation.map_sub_lt
        · rw [map_pow]
          exact pow_lt_pow_left₀ analyticAtInProof zero_le (by norm_num)
        · rw [map_pow]
          exact pow_lt_pow_left₀ l1 zero_le (by norm_num)
    · obtain ⟨hA, hnb, -, -⟩ := hR
      unfold firstPairValuationRatio at hA
      rw [unfoldLeAntisymmEq_34, div_eq_one_iff_eq hN.ne'] at hA
      refine ⟨hA, ?_⟩
      unfold eighthPowerGapRatio eighthPowerDifference at hnb
      rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero 8 hN.ne'))] at hnb
      rw [hb]
      exact hnb
  obtain ⟨e2, e3Impl⟩ := leSupMemUnivEq_7 w c hkeyImpl.1 hkeyImpl.2
  refine ⟨e2, e3Impl, ?_, ?_⟩
  · unfold firstPairValuationRatio
    rw [unfoldLeAntisymmEq_34]
    show max (w (c 2)) (w (c 3)) / maxCoordinateValuation w c = 1
    rw [hkeyImpl.1, div_self hN.ne']
  · unfold firstPairValuationRatio
    rw [div_le_one₀ hN]
    exact max_le h0 h1

theorem addIdentity_865 {F : Type} (c : Fin 4 → F) (i : Fin 4) :
    existsFrameFlat c i = c (i + 2) := by
  fin_cases i <;> rfl

theorem addIdentity_986 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j : Fin 4) :
    coordinateWronskian D (existsFrameFlat c) i j = coordinateWronskian D c (i + 2) (j + 2) := by
  simp only [coordinateWronskian, addIdentity_865]

theorem addEqI_2 (i : Fin 4) : i + 2 + 2 = i := by
  rw [add_assoc, show (2 : Fin 4) + 2 = 0 from rfl, add_zero]

theorem unfoldLeAntisymmEq_43 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq_34]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [addIdentity_986]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))
  · refine Finset.sup_le fun q _ => ?_
    have hq : coordinateWronskian D c q.1 q.2 = coordinateWronskian D (existsFrameFlat c) (q.1 + 2) (q.2 + 2) := by
      rw [addIdentity_986, addEqI_2, addEqI_2]
    rw [hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat c) q.1 q.2))
      (Finset.mem_univ (q.1 + 2, q.2 + 2))

theorem nonnegativeIdentity_23 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) :
    pairedWronskianRatio D w (existsFrameFlat c) = pairedWronskianRatio D w c := by
  unfold pairedWronskianRatio
  rw [unfoldLeAntisymmEq_34]
  show max (w (coordinateWronskian D c 2 3)) (w (coordinateWronskian D c 0 1)) / _ = _
  rw [max_comm]

theorem unfoldEquivPermEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    eighthPowerGapRatio w (existsFrameFlat c) = eighthPowerGapRatio w c := by
  unfold eighthPowerGapRatio
  rw [unfoldLeAntisymmEq_34]
  have hb : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  rw [hb]

theorem addIdentity_856 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D (existsFrameFlat c) (δ ∘ existsFrameFlat c) k = deletedCoordinateMinor D c (δ ∘ c) (k + 2) := by
  fin_cases k <;>
  · unfold deletedCoordinateMinor
    simp [Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
    ring

theorem addIdentity_705 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (k : Fin 4) :
    scaledMinorValuationRatio D w δ (existsFrameFlat c) k = scaledMinorValuationRatio D w δ c (k + 2) := by
  unfold scaledMinorValuationRatio scaledDifferentialMinor
  rw [addIdentity_856, unfoldLeAntisymmEq_34]

theorem unfoldLeAntisymmEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat c) = maxScaledMinorRatio D w δ c := by
  unfold maxScaledMinorRatio
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    rw [addIdentity_705]
    exact Finset.le_sup (f := scaledMinorValuationRatio D w δ c) (Finset.mem_univ _)
  · refine Finset.sup_le fun k _ => ?_
    rw [← addEqI_2 k, ← addIdentity_705]
    exact Finset.le_sup (f := scaledMinorValuationRatio D w δ (existsFrameFlat c)) (Finset.mem_univ _)

theorem ltIrreflUnfoldEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hR : ToMultisetCondition D w δ c) (h1 : firstPairValuationRatio w c = 1) :
    ToMultisetCondition D w δ (existsFrameFlat c) ∧ maxWronskianRatio D w (existsFrameFlat c) = maxWronskianRatio D w c := by
  have hep := unfoldLeAntisymmEq_43 D w c
  have hn1 : ¬ firstPairValuationRatio w c < 1 := by rw [h1]; exact lt_irrefl 1
  unfold ToMultisetCondition at hR
  rw [if_neg hn1] at hR
  obtain ⟨ha, hb, hnn, hj⟩ := hR
  refine ⟨?_, hep⟩
  unfold ToMultisetCondition
  rw [if_neg (by rw [ha]; exact lt_irrefl 1), bIdentity_32, hep,
    unfoldEquivPermEq_2 D w c hs, nonnegativeIdentity_23, unfoldLeAntisymmEq_9]
  exact ⟨h1, hb, hnn, hj⟩

theorem lamLtMul_4 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1) (hX : X ≠ 0) (hR : ToMultisetCondition D w δ c)
    (hZImpl : maxNonnegative_3 D w δ c ≤ X ^ 2) (hN : maxNonnegativeNonnegative D w δ c ≤ w 2 * X)
    (algebraMapInProof_156 : maxNonnegative_3 D w δ c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2) :
    w (lamInProof_63 D c) ≤ w 2 * X ∧ w (lamInProof_67 D c) ≤ w 2 * X ∧
      (firstPairValuationRatio w c < 1 → w (lamInProof_63 D c) < w 2 * X) := by
  obtain ⟨hc2Impl, hc3, -, hle1⟩ := linearCombinationLeSupLe D w δ c hs hR
  have hNeInProof := hs.ne
  have hw : ∀ i, w (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hNeInProof i)
  have hA0Impl : maxCoordinateValuation w c ≠ 0 := by rw [← hc3]; exact hw 3
  have hw2Impl : w (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hOneBound_37 : w (4 : F) = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hem : firstPairValuationRatio w c ≠ 0 := by
    unfold firstPairValuationRatio
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (hw 0)) (le_max_left _ _))) hA0Impl
  have hP : ∀ i j, w (coordinateWronskian D c i j) / maxCoordinateValuation w c ^ 2 ≤ maxWronskianRatio D w c := fun i j => by
    unfold maxWronskianRatio
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul'
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j)))
      le_rfl
  have hep : maxWronskianRatio D w c ≠ 0 := by
    have h01Impl : w (coordinateWronskian D c 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.atTopAlgebraMap 0 1 (by decide))
    exact ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr (div_ne_zero h01Impl (pow_ne_zero _ hA0Impl))) (hP 0 1))
  have hpd : weightedWronskianRatio D w c ≤ (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) algebraMapInProof_156
  have hnb : eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 := by
    by_contra h
    rw [not_le] at h
    have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
    unfold weightedWronskianRatio at hpd
    rw [max_eq_left h.le] at hpd
    rw [hOneBound_37] at h
    have e1 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / (firstPairValuationRatio w c ^ 4 * eighthPowerGapRatio w c) =
        maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c / firstPairValuationRatio w c ^ 4 := by
      field_simp
    have e2 : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 * firstPairValuationRatio w c ^ 4 =
        maxWronskianRatio D w c ^ 4 * (w 2 ^ 2 * firstPairValuationRatio w c ^ 8) := by
      field_simp
    rw [e1, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hem)), e2] at hpd
    have := mul_lt_mul_of_pos_left h (zero_lt_iff.mpr (pow_ne_zero 4 hep))
    exact absurd (lt_of_le_of_lt hpd this) (lt_irrefl _)
  have hValuationIdentity_22 : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 := by
    refine lt_of_le_of_lt hnb (mul_lt_of_lt_one_left (zero_lt_iff.mpr (pow_ne_zero _ hem)) ?_)
    rw [hOneBound_37]
    exact pow_lt_one₀ zero_le h2 (by norm_num)
  have h01Impl : w (c 0) = w (c 1) := by
    by_contra h
    have hb : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold eighthPowerDifference
      rcases lt_or_gt_of_ne h with h' | h'
      · rw [max_eq_right h'.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
      · rw [max_eq_left h'.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]
        exact pow_lt_pow_left₀ h' zero_le (by norm_num)
    have : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by
      unfold eighthPowerGapRatio firstPairValuationRatio
      rw [hb, div_pow]
    exact absurd this (ne_of_lt hValuationIdentity_22)
  have hc1 : w (c 1) = firstPairValuationRatio w c * maxCoordinateValuation w c := by
    unfold firstPairValuationRatio
    rw [h01Impl, max_self, div_mul_cancel₀ _ hA0Impl]
  have hc0 : w (c 0) = firstPairValuationRatio w c * maxCoordinateValuation w c := h01Impl.trans hc1
  have integerInProof_16 : pairedWronskianRatio D w c * maxWronskianRatio D w c ≤ w 2 * X := by
    have e : maxNonnegativeNonnegative D w δ c = pairedWronskianRatio D w c * maxWronskianRatio D w c := by
      unfold maxNonnegativeNonnegative
      simp only [algebraMapInProof_156, ite_true]
    rw [← e]
    exact hN
  have hPowEqOneLePow_13 : w (coordinateWronskian D c 1 0) / maxCoordinateValuation w c ^ 2 ≤ pairedWronskianRatio D w c := by
    have e : coordinateWronskian D c 1 0 = -(coordinateWronskian D c 0 1) := by
      unfold coordinateWronskian
      ring
    unfold pairedWronskianRatio
    rw [e, Valuation.map_neg, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have h12 : w (lamInProof_63 D c) ≤ w 2 * X * firstPairValuationRatio w c := by
    have e : w (lamInProof_63 D c) =
        w (coordinateWronskian D c 3 1) / maxCoordinateValuation w c ^ 2 * (w (coordinateWronskian D c 1 0) / maxCoordinateValuation w c ^ 2) * firstPairValuationRatio w c := by
      simp only [lamInProof_63, lam, map_mul, map_div₀, map_pow]
      rw [hc0, hc1, hc3]
      field_simp
    rw [e]
    refine mul_le_mul' (le_trans ?_ integerInProof_16) le_rfl
    rw [mul_comm (pairedWronskianRatio D w c)]
    exact mul_le_mul' (hP 3 1) hPowEqOneLePow_13
  have hpos : 0 < w 2 * X := zero_lt_iff.mpr (mul_ne_zero hw2Impl hX)
  have hValuationIdentity_11 : w (lamInProof_63 D c) ≤ w 2 * X :=
    le_trans h12 (mul_le_of_le_one_right zero_le hle1)
  have evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) ≤ X := by
    have hbe : w (eighthPowerDifference c) = eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by
      unfold eighthPowerGapRatio
      rw [div_mul_cancel₀ _ (pow_ne_zero _ hA0Impl)]
    have e : w (essFiniteTypeEqTrdeg D c) =
        (w (coordinateWronskian D c 3 1) / maxCoordinateValuation w c ^ 2) ^ 2 * (eighthPowerGapRatio w c / (w 2 * firstPairValuationRatio w c ^ 6)) := by
      simp only [essFiniteTypeEqTrdeg, lam, map_mul, map_div₀, map_pow]
      rw [hbe, hc1, hc3]
      field_simp
    have hq : w (essFiniteTypeEqTrdeg D c) ≤ maxWronskianRatio D w c ^ 2 * (eighthPowerGapRatio w c / (w 2 * firstPairValuationRatio w c ^ 6)) := by
      rw [e]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (hP 3 1) 2) le_rfl
    have epsilonMulVecMulVec : weightedWronskianRatio D w c = (maxWronskianRatio D w c ^ 2 * (eighthPowerGapRatio w c / (w 2 * firstPairValuationRatio w c ^ 6))) ^ 2 := by
      unfold weightedWronskianRatio
      rw [max_eq_right hnb, hOneBound_37]
      field_simp
    have hz : weightedWronskianRatio D w c ≤ X ^ 2 :=
      le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hZImpl
    rw [epsilonMulVecMulVec] at hz
    exact le_trans hq ((pow_le_pow_iff_left₀ zero_le zero_le (by norm_num)).mp hz)
  refine ⟨hValuationIdentity_11, ?_, fun hlt => lt_of_le_of_lt h12 (mul_lt_of_lt_one_right hpos hlt)⟩
  have hsub := lamEqMul_4 D c hNeInProof hs.eq
  have e : lamInProof_67 D c = 2 * essFiniteTypeEqTrdeg D c + lamInProof_63 D c := sub_eq_iff_eq_add.mp hsub
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ hValuationIdentity_11)
  rw [map_mul]
  exact mul_le_mul' le_rfl evalIdentity_27

theorem lamEqPow_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    lamInProof_60 D c * symbolInProof_2 c =
      (c 1 / c 3 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) ^ 2 * ((c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4) := by
  unfold lamInProof_60 symbolInProof_2 lam
  field_simp

theorem equivPermEqPow_3 {F : Type} [Field F] (c : Fin 4 → F) (h1 : c 1 ≠ 0)
    (h3 : c 3 ≠ 0) :
    eighthPowerDifference c / c 3 ^ 8 =
      (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 * ((c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4) * (c 1 / c 3) ^ 8 := by
  unfold eighthPowerDifference
  field_simp
  ring

theorem lamLeX {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1) (hR : ToMultisetCondition D w δ c) (hb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8)
    (hZImpl : maxNonnegative_3 D w δ c ≤ X ^ 2)
    (hnd : (w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 < maxNonnegative_3 D w δ c) :
    w (lamInProof_60 D c * symbolInProof_2 c) ≤ X := by
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  obtain ⟨-, hc3, -, -⟩ := linearCombinationLeSupLe D w δ c hs hR
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr h3
  have hb' : eighthPowerGapRatio w c = w (eighthPowerDifference c) / w (c 3) ^ 8 := by unfold eighthPowerGapRatio; rw [← hc3]
  have symbolInProof_4 : firstPairValuationRatio w c = max (w (c 0)) (w (c 1)) / w (c 3) := by unfold firstPairValuationRatio; rw [← hc3]
  have h01Impl : w (c 0) = w (c 1) := by
    by_contra hNeInProof
    refine lt_irrefl (eighthPowerGapRatio w c) (lt_of_lt_of_le hb (le_of_eq ?_))
    rw [hb', symbolInProof_4, div_pow]
    congr 1
    unfold eighthPowerDifference
    rcases lt_or_gt_of_ne hNeInProof with h | h
    · have hlt : w (c 0 ^ 8) < w (c 1 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right w hlt, map_pow]
    · have hlt : w (c 1 ^ 8) < w (c 0 ^ 8) := by
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left w hlt, map_pow]
  have hem : firstPairValuationRatio w c = w (c 1 / c 3) := by rw [symbolInProof_4, h01Impl, max_self, map_div₀]
  obtain ⟨Y, hY⟩ : ∃ Y : F, Y = (c 0 ^ 4 - c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  obtain ⟨Z, hZIdentity⟩ : ∃ Z : F, Z = (c 0 ^ 4 + c 1 ^ 4) / c 1 ^ 4 := ⟨_, rfl⟩
  have hnb : eighthPowerGapRatio w c = w Y * w Z * firstPairValuationRatio w c ^ 8 := by
    have e := congrArg w (equivPermEqPow_3 c h1 h3)
    rw [← hY, ← hZIdentity] at e
    rw [hb', hem]
    simpa only [map_mul, map_div₀, map_pow] using e
  have hE : w (coordinateWronskian D c 3 1 / c 3 ^ 2) ≤ maxWronskianRatio D w c := by
    unfold maxWronskianRatio
    rw [map_div₀, map_pow, hc3]
    exact (div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 (hc3 ▸ hN)))).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hL : w (lamInProof_60 D c * symbolInProof_2 c) =
      (firstPairValuationRatio w c * w (coordinateWronskian D c 3 1 / c 3 ^ 2)) ^ 2 * w Y := by
    rw [lamEqPow_6 D c h1 h3 ofMulPow_2, ← hY, hem]
    simp only [map_mul, map_pow]
  rw [← pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero]
  refine le_trans ?_ hZImpl
  rcases le_or_gt (w Y) (w 2) with hy | hy
  ·
    have hle : w (lamInProof_60 D c * symbolInProof_2 c) ≤
        w 2 * (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2 := by
      rw [hL, mul_comm (w 2)]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl hE) 2) hy
    exact (lt_of_le_of_lt (pow_le_pow_left₀ zero_le hle 2) hnd).le
  ·
    have hz : w Z = w Y := by
      have e : Z = Y + 2 := by rw [hZIdentity, hY]; field_simp; ring
      rw [e, Valuation.map_add_eq_of_lt_left w hy]
    have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow w 2 2]; norm_num
    have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = eighthPowerGapRatio w c := by
      apply max_eq_left
      rw [hnb, hz, h4, ← sq]
      exact mul_le_mul' (pow_le_pow_left₀ zero_le hy.le 2) le_rfl
    have hY0Impl : Y ≠ 0 := (Valuation.ne_zero_iff w).mp (ne_of_gt (lt_of_le_of_lt zero_le hy))
    have he0 : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    have hEquivPermEqPow_4 : eighthPowerGapRatio w c = w (Y * Y * (c 1 / c 3) ^ 8) := by
      rw [hnb, hz, hem]; simp only [map_mul, map_pow]
    have hpos : weightedWronskianRatio D w c = maxWronskianRatio D w c ^ 4 * (w Y * w Y * firstPairValuationRatio w c ^ 4) := by
      unfold weightedWronskianRatio
      rw [hmax, mul_div_assoc, hEquivPermEqPow_4, hem]
      congr 1
      simp only [← map_pow, ← map_mul, ← map_div₀]
      congr 1
      field_simp
    have hsq : w (lamInProof_60 D c * symbolInProof_2 c) ^ 2 =
        w (coordinateWronskian D c 3 1 / c 3 ^ 2) ^ 4 * (w Y * w Y * firstPairValuationRatio w c ^ 4) := by
      rw [hL, hem]
      simp only [← map_pow, ← map_mul]
      congr 1
      ring
    unfold maxNonnegative_3
    refine le_max_of_le_left (le_max_of_le_right ?_)
    rw [hpos, hsq]
    exact mul_le_mul' (pow_le_pow_left₀ zero_le hE 4) le_rfl

theorem symbolEqMul {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -((δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * coordinateWronskian D c 3 1) +
        c 3 / c 1 * (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          coordinateWronskian D c 1 0 := by
  unfold deletedCoordinateMinor symbol coordinateWronskian
  simp only [Matrix.det_fin_three, Matrix.of_apply, Function.comp_apply, Derivation.leibniz_div,
    smul_eq_mul]
  simp [Fin.succAbove]
  field_simp
  ring

theorem symbolLeMax_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h0 : c 0 ≠ 0) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    w (deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 2 * max (w (c 0) * w (coordinateWronskian D c 3 1)) (w (c 3) * w (coordinateWronskian D c 1 0)) := by
  have e2 : w ((2 : ℕ) : F) = w 2 := by rw [Nat.cast_ofNat]
  have hA := hap.mul (c 0 / c 1) (c 1)
  have hB := hap.mul (c 1 / c 3) (c 3)
  rw [e2, ← map_mul, div_mul_cancel₀ _ h1] at hA
  rw [e2, ← map_mul, div_mul_cancel₀ _ h3] at hB
  rw [symbolEqMul D δ c h0 h1 h3]
  have hw1 : w (c 1) ≠ 0 := by simpa using h1
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_right (le_max_left _ _) _)
    rw [Valuation.map_neg, map_mul, ← mul_assoc]
    exact mul_le_mul_left hA _
  · refine le_trans ?_ (mul_le_mul_right (le_max_right _ _) _)
    rw [map_mul, map_mul, map_div₀]
    calc w (c 3) / w (c 1) * w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) *
          w (coordinateWronskian D c 1 0) ≤ w (c 3) / w (c 1) * (w 2 * w (c 1)) * w (coordinateWronskian D c 1 0) := by
          gcongr
      _ = w 2 * (w (c 3) * w (coordinateWronskian D c 1 0)) := by
          rw [div_eq_mul_inv]
          calc w (c 3) * (w (c 1))⁻¹ * (w 2 * w (c 1)) * w (coordinateWronskian D c 1 0)
              = w 2 * (w (c 3) * w (coordinateWronskian D c 1 0)) * ((w (c 1))⁻¹ * w (c 1)) := by
                simp only [mul_comm, mul_left_comm, mul_assoc]
            _ = _ := by rw [inv_mul_cancel₀ hw1, mul_one]

theorem powIdentity_873 {M : Type} [CommMonoid M] (e t m : M) :
    e ^ 4 * (t * t * m ^ 8) ^ 2 = (t * (m * e) ^ 2) ^ 2 * (m ^ 4 * (t * t * m ^ 8)) := by
  simp only [pow_succ, pow_zero, one_mul]
  ac_rfl

theorem algebraMapInProof_134 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (heq : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    PrimrecSuccCondition_6 S (subMemSubmodule a (algebraMap K F z) (i, s)) X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by
    have e : (2 : F) = ((2 : ℕ) : F) := by norm_num
    rw [e]; exact S.small
  obtain ⟨⟨hClosedBallMembership, subgroupZMod_3, -⟩, -⟩ := ht
  set c := subMemSubmodule a (algebraMap K F z) (i, s) with hc
  have hscImpl : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) hw2Impl S.subgroupEquivIdentity hz' hs (i, s)).1
  obtain ⟨hc2Impl, hc3, -, -⟩ := linearCombinationLeSupLe D S.finsuppStrictBound S.δ0 c hscImpl hR
  have hp0 : 0 < S.finsuppStrictBound (c 0) :=
    lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr (hscImpl.ne 0)))
  have hnA : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    refine (lt_of_lt_of_le hp0 ?_).ne'
    exact Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0)
  have hem : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
    unfold firstPairValuationRatio
    exact div_ne_zero (lt_of_lt_of_le hp0 (le_max_left _ _)).ne' hnA
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hRootNeValuation : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c ≠ 0 := by
    rw [heq, h4]; exact mul_ne_zero (mul_ne_zero hRootNeValuation hRootNeValuation) (pow_ne_zero _ hem)
  have h01Impl : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) := by
    by_contra hNeInProof
    have e8 : eighthPowerGapRatio S.finsuppStrictBound c = firstPairValuationRatio S.finsuppStrictBound c ^ 8 := by
      unfold eighthPowerGapRatio firstPairValuationRatio eighthPowerDifference
      rw [div_pow]
      congr 1
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
      · rw [max_eq_left h.le, Valuation.map_sub_eq_of_lt_left, map_pow]
        rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le' (by norm_num)
    exact absurd hB.1 (by rw [e8]; exact lt_irrefl _)
  have hX : X = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 := by
    have hp := hpos
    unfold weightedWronskianRatio at hp
    rw [← heq, max_self, div_eq_iff (mul_ne_zero (pow_ne_zero _ hem) hNbNonneg), heq, h4,
      powIdentity_873] at hp
    have hZ0 : firstPairValuationRatio S.finsuppStrictBound c ^ 4 * (S.finsuppStrictBound 2 * S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound c ^ 8) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hem) (mul_ne_zero (mul_ne_zero hRootNeValuation hRootNeValuation) (pow_ne_zero _ hem))
    exact ((pow_left_inj₀ zero_le' zero_le' two_ne_zero).mp (mul_right_cancel₀ hZ0 hp)).symm
  have hN' : pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ S.finsuppStrictBound 2 * X := by
    unfold maxNonnegativeNonnegative at hN
    rwa [if_pos (le_of_eq (by rw [h2, hX]))] at hN
  exact ⟨hscImpl, hClosedBallMembership, subgroupZMod_3, hR, h01Impl, hc2Impl, hc3, heq, hX, hS0, hN',
    lt_of_pow_lt_pow_left₀ 2 zero_le' hB.2⟩

theorem oneBound_325 {F : Type} [Field F] (w : Valuation F Γ) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact le_trans (Valuation.map_add _ _ _) (max_le ih (le_of_eq (map_one w)))

theorem mulOneOneMulLe_8 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := hap.mul 1 1
  simp only [mul_one, one_mul, map_one] at h
  have e : δ 1 - δ 1 - δ 1 = - δ 1 := by ring
  rwa [e, Valuation.map_neg] at h

theorem mulBoundInProof_347 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x * y) / (x * y) - δ x / x - δ y / y) ≤ w 2 := by
  have h := hap.mul x y
  have e : δ (x * y) / (x * y) - δ x / x - δ y / y =
      (δ (x * y) - x * δ y - y * δ x) * (x * y)⁻¹ := by
    field_simp
    ring
  have hxy : w (x * y) ≠ 0 := (Valuation.ne_zero_iff _).mpr (mul_ne_zero hx hy)
  rw [e, map_mul, map_inv₀]
  calc w (δ (x * y) - x * δ y - y * δ x) * (w (x * y))⁻¹
      ≤ w 2 * (w x * w y) * (w (x * y))⁻¹ := mul_le_mul_left h _
    _ = w 2 := by rw [← map_mul, mul_assoc, mul_inv_cancel₀ hxy, mul_one]

theorem addBound_722 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) :
    w (δ x⁻¹ / x⁻¹ + δ x / x) ≤ w 2 := by
  have h := mulBoundInProof_347 hap hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, div_one] at h
  have e : δ x⁻¹ / x⁻¹ + δ x / x = δ 1 - (δ 1 - δ x / x - δ x⁻¹ / x⁻¹) := by ring
  rw [e]
  exact le_trans (Valuation.map_sub _ _ _) (max_le (mulOneOneMulLe_8 hap) h)

theorem powBoundInProof_1502 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) {x : F} (hx : x ≠ 0) (n : ℕ) :
    w (δ (x ^ n) / x ^ n - n * (δ x / x)) ≤ w 2 := by
  induction n with
  | zero => simpa using mulOneOneMulLe_8 hap
  | succ n ih =>
    have h := mulBoundInProof_347 hap (pow_ne_zero n hx) hx
    have e : δ (x ^ (n + 1)) / x ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ x / x) =
        (δ (x ^ n * x) / (x ^ n * x) - δ (x ^ n) / x ^ n - δ x / x) +
          (δ (x ^ n) / x ^ n - n * (δ x / x)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem symbolEqMul_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    symbol D δ g h = δ g / g * (D h / h) - δ h / h * (D g / g) := by
  unfold symbol
  field_simp

theorem derivationLeibnizInvEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {h : F} (hh : h ≠ 0) : D h⁻¹ / h⁻¹ = -(D h / h) := by
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem powEqAdd_27 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {g k : F} (hg : g ≠ 0) (hk : k ≠ 0) :
    D (g * k ^ 8) / (g * k ^ 8) = D g / g + 8 * (D k / k) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, nsmul_eq_mul,
    smul_eq_mul]
  field_simp
  push_cast
  ring

theorem symbolLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) {w : Valuation F Γ} {δ : F → F} (hap : IsHomogeneousSubalgebraCondition 2 w δ) {g h : F}
    (hg : g ≠ 0) (hh : h ≠ 0) :
    w (symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h) ≤
      w 2 * max (w (D h / h)) (w (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
  have hk : h⁻¹ ≠ 0 := inv_ne_zero hh
  have hKBound_2 : h⁻¹ ^ 8 ≠ 0 := pow_ne_zero 8 hk
  have hg' : g * h⁻¹ ^ 8 ≠ 0 := mul_ne_zero hg hKBound_2
  have hE2Impl := addBound_722 hap hh
  have hE1 : w (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) ≤ w 2 := by
    have e : δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h) =
        (δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g - δ (h⁻¹ ^ 8) / h⁻¹ ^ 8) +
          (δ (h⁻¹ ^ 8) / h⁻¹ ^ 8 - ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹)) +
          ((8 : ℕ) : F) * (δ h⁻¹ / h⁻¹ + δ h / h) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le (mulBoundInProof_347 hap hg hKBound_2) (powBoundInProof_1502 hap hk 8))) ?_)
    rw [map_mul]
    calc w ((8 : ℕ) : F) * w (δ h⁻¹ / h⁻¹ + δ h / h) ≤ 1 * w 2 :=
          mul_le_mul' (oneBound_325 w 8) hE2Impl
      _ = w 2 := one_mul _
  have key : symbol D δ (g * h⁻¹ ^ 8) h⁻¹ + symbol D δ g h =
      -((δ (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8) - δ g / g + 8 * (δ h / h)) * (D h / h) +
        (δ h⁻¹ / h⁻¹ + δ h / h) * (D (g * h⁻¹ ^ 8) / (g * h⁻¹ ^ 8))) := by
    rw [symbolEqMul_5 D δ hg' hk, symbolEqMul_5 D δ hg hh,
      powEqAdd_27 D hg hk, derivationLeibnizInvEq_3 D hh]
    ring
  rw [key, Valuation.map_neg]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
  · exact le_trans (mul_le_mul_left hE1 _) (mul_le_mul_right (le_max_left _ _) _)
  · exact le_trans (mul_le_mul_left hE2Impl _) (mul_le_mul_right (le_max_right _ _) _)

theorem subEqEquivPerm_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c = -(eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
      (symbol D δ (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
        symbol D δ (eighthPowerDifference c / c 3 ^ 8) (c 1 / c 3)) := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have e5 : existsFrameFlat c 1 = c 3 := rfl
  have e6 : existsFrameFlat c 3 = c 1 := rfl
  have e3Impl : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * heq
  have e1 : eighthPowerDifference (existsFrameFlat c) / existsFrameFlat c 3 ^ 8 = eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 := by
    rw [e3Impl, e6]
    field_simp
  have e2 : existsFrameFlat c 1 / existsFrameFlat c 3 = (c 1 / c 3)⁻¹ := by
    rw [e5, e6, inv_div]
  have e4 : lam D (existsFrameFlat c) = - lam D c := by
    show (c 1 * D (c 3) - c 3 * D (c 1)) / (c 3 * c 1) =
      -((c 3 * D (c 1) - c 1 * D (c 3)) / (c 1 * c 3))
    field_simp
    ring
  unfold equivPermLam_2
  rw [e1, e2, e3Impl, e4, e5, e6]
  field_simp
  ring

theorem lamIdentity_75 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) / (c 1 / c 3) = lam D c := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  unfold lam coordinateWronskian
  field_simp

theorem equivPermIdentity_29 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (hb : c 0 ^ 8 ≠ c 1 ^ 8) :
    D (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) / (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) =
      8 * c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c) := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have hb' : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hb
  have eg : eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8 = (c 0 ^ 8 - c 1 ^ 8) / c 1 ^ 8 := by
    unfold eighthPowerDifference
    field_simp
  rw [eg, Derivation.leibniz_div, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  unfold coordinateWronskian eighthPowerDifference
  field_simp
  push_cast
  ring

theorem xStrictBound_5 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1)
    (c : Fin 4 → F) (X N : Γ) (hNeInProof : ∀ i, c i ≠ 0) (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hb : c 0 ^ 8 ≠ c 1 ^ 8) (hc : ∀ i, w (c i) = N) (hnA : maxCoordinateValuation w c = N)
    (hbe : w (eighthPowerDifference c) = w 4 * N ^ 8) (hClosedBallMembership : X ≠ 0) (hX : X = w 2 * maxWronskianRatio D w c ^ 2)
    (evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = X) (hnn : pairedWronskianRatio D w c * maxWronskianRatio D w c ≤ w 2 * X)
    (symbolInProof_6 : w (equivPermLam_2 D δ c) < X) :
    w (equivPermLam_2 D δ (existsFrameFlat c)) < X := by
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have ht0Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have inlInr : N ≠ 0 := by rw [← hc 0]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 0)
  have hOneBound_37 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hPowEqU : w 8 = w 2 * w 2 * w 2 := by rw [← map_mul, ← map_mul]; norm_num
  have hlam : w (lam D c) ^ 2 * w 2 = X := by
    have e : essFiniteTypeEqTrdeg D c = lam D c ^ 2 * (eighthPowerDifference c / (2 * c 1 ^ 4 * c 3 ^ 4)) := by
      unfold essFiniteTypeEqTrdeg
      ring
    rw [← evalIdentity_27, e, map_mul, map_pow, map_div₀, map_mul, map_mul, map_pow, map_pow, hc 1, hc 3,
      hbe, hOneBound_37]
    congr 1
    field_simp
  have hep : w (lam D c) = maxWronskianRatio D w c := by
    have e : w (lam D c) ^ 2 * w 2 = maxWronskianRatio D w c ^ 2 * w 2 := by rw [hlam, hX, mul_comm]
    exact pow_left_injective two_ne_zero (mul_right_cancel₀ ht0Impl e)
  have hValueNeZero_27 : maxWronskianRatio D w c ≠ 0 := by
    intro h
    apply hClosedBallMembership
    rw [hX, h]
    simp
  have hQ : w (8 * c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c)) = w 2 * (w (coordinateWronskian D c 1 0) / N ^ 2) := by
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, hPowEqU, hc 0, hc 1, hbe, hOneBound_37]
    field_simp
  have hplImpl : w (coordinateWronskian D c 1 0) ≤ max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := by
    have e : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by
      unfold coordinateWronskian
      ring
    rw [e, Valuation.map_neg]
    exact le_max_left _ _
  have hNonnegativeEqUnfold_2 : w (coordinateWronskian D c 1 0) / N ^ 2 ≤ pairedWronskianRatio D w c := by
    unfold pairedWronskianRatio
    rw [hnA, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_left hplImpl _
  have nonnegativeInProof_10 : pairedWronskianRatio D w c ≤ w 2 * w 2 * maxWronskianRatio D w c := by
    refine le_of_mul_le_mul_right ?_ (zero_lt_iff.mpr hValueNeZero_27)
    calc pairedWronskianRatio D w c * maxWronskianRatio D w c ≤ w 2 * X := hnn
      _ = w 2 * w 2 * maxWronskianRatio D w c * maxWronskianRatio D w c := by rw [hX]; simp only [sq, mul_assoc]
  have ht1Impl : w 2 ≤ 1 := le_of_lt h2
  have hleInProof : w (8 * c 0 ^ 7 * coordinateWronskian D c 1 0 / (c 1 * eighthPowerDifference c)) ≤ w (lam D c) := by
    rw [hQ, hep]
    calc w 2 * (w (coordinateWronskian D c 1 0) / N ^ 2) ≤ w 2 * (w 2 * w 2 * maxWronskianRatio D w c) :=
          mul_le_mul_right (le_trans hNonnegativeEqUnfold_2 nonnegativeInProof_10) _
      _ ≤ 1 * (1 * 1 * maxWronskianRatio D w c) :=
          mul_le_mul' ht1Impl (mul_le_mul_left (mul_le_mul' ht1Impl ht1Impl) _)
      _ = maxWronskianRatio D w c := by simp
  have hg : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hb) (pow_ne_zero 8 h3)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
  have hMulMemAdjoin := symbolLeMax_2 D hap hg hh
  rw [lamIdentity_75 D c hNeInProof, equivPermIdentity_29 D c hNeInProof hb, max_eq_left hleInProof] at hMulMemAdjoin
  have hEquivPermIdentity_8 : essFiniteTypeEqTrdeg D c = eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * lam D c := by
    unfold essFiniteTypeEqTrdeg
    ring
  have hdiff : w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) ≤ w 2 * X := by
    rw [subEqEquivPerm_7 D δ c hNeInProof heq, map_mul, Valuation.map_neg]
    calc w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) *
          w (symbol D δ (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3)⁻¹ ^ 8) (c 1 / c 3)⁻¹ +
            symbol D δ (eighthPowerDifference c / c 3 ^ 8) (c 1 / c 3))
        ≤ w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4)) * (w 2 * w (lam D c)) :=
          mul_le_mul_right hMulMemAdjoin _
      _ = w 2 * w (essFiniteTypeEqTrdeg D c) := by rw [hEquivPermIdentity_8, map_mul, mul_left_comm]
      _ = w 2 * X := by rw [evalIdentity_27]
  have hlt : w 2 * X < X := by
    calc w 2 * X < 1 * X := mul_lt_mul_of_pos_right h2 (zero_lt_iff.mpr hClosedBallMembership)
      _ = X := one_mul X
  have e : equivPermLam_2 D δ (existsFrameFlat c) = (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) + equivPermLam_2 D δ c := by ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (lt_of_le_of_lt hdiff hlt) symbolInProof_6)

theorem charZeroCharZeroOfInjectiveAlgebra_46 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X) (h1 : firstPairValuationRatio S.finsuppStrictBound c = 1)
    (hs' : SubMatrixRelEqCases D (existsFrameFlat c)) :
    PrimrecSuccCondition_6 S (existsFrameFlat c) X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, subgroupZMod_3, hR, h01Impl, h2n, valuationIdentity_252, hnb, hXe, evalIdentity_27, hnn, symbolInProof_6⟩ := hC
  obtain ⟨-, -, hSingleIdentityDivisibility, -⟩ := linearCombinationLeSupLe D S.finsuppStrictBound S.δ0 c hs hR
  obtain ⟨hRLeA, hep⟩ := ltIrreflUnfoldEq D S.finsuppStrictBound S.δ0 c hs hR h1
  have hNeInProof := hs.ne
  have hNoetherian := unfoldLeAntisymmEq_34 S.finsuppStrictBound c
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← h2n]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 2)
  have hmax : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
    have e := h1
    unfold firstPairValuationRatio at e
    exact (div_eq_one_iff_eq inlInr).mp e
  have hc0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← hmax, ← h01Impl, max_self]
  have hc1 : S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h01Impl, hc0]
  have e3Impl : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination (-1 : F) * hs.eq
  have hUnfoldIdentity_25 : eighthPowerGapRatio S.finsuppStrictBound (existsFrameFlat c) = eighthPowerGapRatio S.finsuppStrictBound c := by unfold eighthPowerGapRatio; rw [e3Impl, hNoetherian]
  have hPosSemidefIdentity : pairedWronskianRatio D S.finsuppStrictBound (existsFrameFlat c) = pairedWronskianRatio D S.finsuppStrictBound c := by
    show max (S.finsuppStrictBound (coordinateWronskian D c 2 3)) (S.finsuppStrictBound (coordinateWronskian D c 0 1)) / maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) ^ 2 = _
    rw [max_comm, hNoetherian]
    rfl
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
    have e := hnb
    rw [h1, one_pow, mul_one] at e
    unfold eighthPowerGapRatio at e
    exact (div_eq_iff (pow_ne_zero 8 inlInr)).mp e
  have hci : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
    intro i
    fin_cases i
    · exact hc0
    · exact hc1
    · exact h2n
    · exact valuationIdentity_252
  refine ⟨hs', hX, subgroupZMod_3, hRLeA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3)
    rw [h2n, valuationIdentity_252]
  · show S.finsuppStrictBound (c 0) = _
    rw [hNoetherian, hc0]
  · show S.finsuppStrictBound (c 1) = _
    rw [hNoetherian, hc1]
  · rw [hUnfoldIdentity_25, hnb, hSingleIdentityDivisibility, h1]
  · rw [hXe, hSingleIdentityDivisibility, h1, hep]
  · rw [linearCombinationEquivPermEq D c hNeInProof hs.eq, evalIdentity_27]
  · rw [hPosSemidefIdentity, hep]
    exact hnn
  · refine xStrictBound_5 D S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity S.small c X (maxCoordinateValuation S.finsuppStrictBound c) hNeInProof hs.eq hs.off.1
      hci rfl hbe hX ?_ evalIdentity_27 hnn symbolInProof_6
    rw [hXe, h1, one_mul]

theorem powBoundInProof_1635 {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (g : F) (n : ℕ) :
    w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) ≤ w 2 * w g ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul (g ^ (n + 1)) g
    simp only [Nat.cast_ofNat] at hm
    have e : δ (g ^ (n + 1 + 1)) - (((n + 1 : ℕ) : F) + 1) * g ^ (n + 1) * δ g =
        (δ (g ^ (n + 1) * g) - g ^ (n + 1) * δ g - g * δ (g ^ (n + 1))) +
          g * (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ (w g) (n + 1)]
    · rw [map_mul]
      calc w g * w (δ (g ^ (n + 1)) - ((n : F) + 1) * g ^ n * δ g)
          ≤ w g * (w 2 * w g ^ (n + 1)) := mul_le_mul' le_rfl ih
        _ = w 2 * w g ^ (n + 1 + 1) := by rw [pow_succ (w g) (n + 1)]; ac_rfl

theorem oneStrictBound_73 {F : Type} [Field F] (w : Valuation F Γ) {x y : F} (hy : y ≠ 0)
    (h : w x < w y) : w (x / y) < 1 := by
  rw [map_div₀]
  exact (div_lt_one₀ ((Valuation.pos_iff w).mpr hy)).mpr h

theorem symbolLtOne (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0) (hDb : D b ≠ 0)
    (hA1 : w (A - 1) < 1) (hA2 : w (A ^ 2 - 1) < 1) (hE : w (A ^ 8 - 1) = w 4) :
    w ((A ^ 8 - 1) * symbol D δ (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2)) < 1 := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hOrderBound : (4 : F) ≠ 0 := by norm_num
  have hZeroLtIffIdentity_4 : 0 < w 2 := (Valuation.pos_iff w).mpr memComplSingletonIff
  have hOneBound_37 : w 4 = w 2 * w 2 := by rw [← map_mul]; norm_num
  have hValuationIdentity_103 : 0 < w 4 := (Valuation.pos_iff w).mpr hOrderBound
  have hE0 : A ^ 8 - 1 ≠ 0 := by
    intro h
    rw [h, map_zero] at hE
    exact absurd hE.symm (ne_of_gt hValuationIdentity_103)
  have hP0 : b ^ 8 ≠ 0 := pow_ne_zero _ hb
  set E := A ^ 8 - 1 with hBallIdentity_2
  set P := b ^ 8 with hPdef
  have hDE : D E = 8 * A ^ 7 * D A := by
    rw [hBallIdentity_2, map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have polynomialInProof_117 : D P = 8 * b ^ 7 * D b := by
    rw [hPdef, Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul]
    norm_num
    ring
  have hMulEqPow_8 : D (P * E) = P * (8 * A ^ 7 * D A) + E * (8 * b ^ 7 * D b) := by
    rw [Derivation.leibniz, hDE, polynomialInProof_117, smul_eq_mul, smul_eq_mul]
  have key : E * symbol D δ (P * E) b / (4 * (D b / b)) -
      (A ^ 8 * (2 * symbol D δ A b / (D b / b)) + (A ^ 4 - 1) / 2) =
      (δ E / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) / 2 +
        (δ (P * E) - P * δ E - E * δ P) / (4 * P) +
        E * (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) / (4 * P) := by
    unfold symbol
    rw [hMulEqPow_8]
    rw [hPdef]
    field_simp
    push_cast
    ring
  rw [key]
  have hr := (arithmeticAllDegreesForm K F w δ h2 hap).2 A hA1
  refine Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_
  · apply oneStrictBound_73 w memComplSingletonIff
    refine lt_of_le_of_lt hr (max_lt ?_ (max_lt ?_ ?_))
    · rw [map_mul]; exact mul_lt_of_lt_one_right hZeroLtIffIdentity_4 hA2
    · rw [hOneBound_37]; exact mul_lt_of_lt_one_right hZeroLtIffIdentity_4 h2
    · rw [hE, hOneBound_37]; exact mul_lt_of_lt_one_right hZeroLtIffIdentity_4 h2
  · apply oneStrictBound_73 w (mul_ne_zero hOrderBound hP0)
    have hm := hap.mul P E
    simp only [Nat.cast_ofNat] at hm
    refine lt_of_le_of_lt hm ?_
    rw [map_mul, hE]
    have hpos : 0 < w P * w 4 := mul_pos ((Valuation.pos_iff w).mpr hP0) hValuationIdentity_103
    calc w 2 * (w P * w 4) < w P * w 4 := mul_lt_of_lt_one_left hpos h2
      _ = w 4 * w P := mul_comm _ _
  · apply oneStrictBound_73 w (mul_ne_zero hOrderBound hP0)
    have hp : w (δ P - (((7 : ℕ) : F) + 1) * b ^ 7 * δ b) ≤ w 2 * w b ^ 8 :=
      powBoundInProof_1635 hap b 7
    rw [map_mul, map_mul, hE]
    refine mul_lt_mul_of_pos_left (lt_of_le_of_lt hp ?_) hValuationIdentity_103
    have hpos : 0 < w P := (Valuation.pos_iff w).mpr hP0
    rw [hPdef, map_pow] at hpos ⊢
    exact mul_lt_of_lt_one_left hpos h2

theorem symbolLtOne_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (A b : F) (hA : A ≠ 0) (hb : b ≠ 0)
    (hDb : D b ≠ 0) (hμ : w (D A / A) ≤ w 4 * w (D b / b)) :
    w (2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b)) < 1 := by
  have hAlgebraMapNeZero : D b / b ≠ 0 := div_ne_zero hDb hb
  have hlpImpl : 0 < w (D b / b) := (Valuation.pos_iff w).mpr hAlgebraMapNeZero
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' (le_of_lt h2) (le_of_lt h2)
  have e : 2 * symbol D δ' A b / (D b / b) - 2 * symbol D δ A b / (D b / b) =
      2 * ((δ' A - δ A - φ * D A) / A) -
        2 * ((D A / A) / (D b / b)) * ((δ' b - δ b - φ * D b) / b) := by
    unfold symbol
    field_simp
    ring
  rw [e]
  have hq : ∀ g, g ≠ 0 → w ((δ' g - δ g - φ * D g) / g) ≤ w 2 := fun g hg => by
    rw [map_div₀]
    exact (div_le_iff₀ ((Valuation.pos_iff w).mpr hg)).mpr (hc g)
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul]
    exact mul_lt_one' h2 (lt_of_le_of_lt (hq A hA) h2)
  · rw [map_mul, map_mul]
    have hy : w ((D A / A) / (D b / b)) ≤ 1 := by
      rw [map_div₀]
      exact (div_le_one₀ hlpImpl).mpr (le_trans hμ (mul_le_of_le_one_left (zero_le') hOneBound_37))
    refine mul_lt_one' ?_ (lt_of_le_of_lt (hq b hb) h2)
    exact lt_of_le_of_lt (mul_le_of_le_one_right (zero_le') hy) h2

theorem lamLtX_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X) (d : S.Dir) :
    S.finsuppStrictBound (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c)) < X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, h01Impl, -, hLtOfLeOfLtIdentity_5, hnb, -, evalIdentity_27, hnn, symbolInProof_6⟩ := hC
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have memComplSingletonIff : (2 : F) ≠ 0 := two_ne_zero
  have hOrderBound : (4 : F) ≠ 0 := by norm_num
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hZeroLtIffIdentity_4 : 0 < S.finsuppStrictBound 2 := (Valuation.pos_iff _).mpr memComplSingletonIff
  have hOneBound_37 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hValuationIdentity_103 : 0 < S.finsuppStrictBound 4 := (Valuation.pos_iff _).mpr hOrderBound
  have hMulLtOneIdentity : S.finsuppStrictBound 4 < 1 := by rw [hOneBound_37]; exact mul_lt_one' hw2Impl hw2Impl
  have hUnderIdentity : 0 < X := zero_lt_iff.mpr hX
  have hValuationIdentity_23 : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound S.δ0 := S.subgroupEquivIdentity
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have h := hφ g
    simp only [Nat.cast_ofNat] at h
    exact h
  have hnA : maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 3) := hLtOfLeOfLtIdentity_5.symm
  have hValuationIdentity_50 : 0 < S.finsuppStrictBound (c 1) := (Valuation.pos_iff _).mpr h1
  have hValuationIdentity_79 : 0 < S.finsuppStrictBound (c 3) := (Valuation.pos_iff _).mpr h3
  have hDimEqPowLePowRight : S.finsuppStrictBound (c 1) ≤ S.finsuppStrictBound (c 3) := by
    rw [← hnA]
    exact Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 1)
  set A := c 0 / c 1 with hAEqAdd
  set b := c 1 / c 3 with hBEqMatrix
  have hA0Impl : A ≠ 0 := div_ne_zero h0 h1
  have hb0Impl : b ≠ 0 := div_ne_zero h1 h3
  have hwA : S.finsuppStrictBound A = 1 := by rw [hAEqAdd, map_div₀, h01Impl, div_self (ne_of_gt hValuationIdentity_50)]
  have hwb : S.finsuppStrictBound b ≤ 1 := by
    rw [hBEqMatrix, map_div₀]
    exact (div_le_one₀ hValuationIdentity_79).mpr hDimEqPowLePowRight
  have hCoeffEqPosOfNeZero : c 0 = A * c 1 := by rw [hAEqAdd]; field_simp
  have hOneLeC_3 : c 1 = b * c 3 := by rw [hBEqMatrix]; field_simp
  have lamInProof_78 : lamInProof_60 D c = 2 * b ^ 4 * lam D c ^ 2 := rfl
  have hat : ∀ δ, symbolLam D δ c = 2 * symbol D δ A b / lam D c := fun δ => rfl
  have ha1Impl : symbolInProof_2 c = (A ^ 4 - 1) / 2 := rfl
  have hbe : eighthPowerDifference c / c 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    unfold eighthPowerDifference
    rw [hAEqAdd, hBEqMatrix]
    field_simp
  have hPowEqSqLe : equivPermLam_2 D S.δ0 c =
      eighthPowerDifference c * lam D c * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (2 * c 1 ^ 4 * c 3 ^ 4) := by
    unfold equivPermLam_2
    rw [hbe]
  clear_value A b
  have hSymbol_8 : coordinateWronskian D c 3 1 = c 3 ^ 2 * D b := by
    unfold coordinateWronskian
    rw [hOneLeC_3, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hEvalDistinct_3 : coordinateWronskian D c 1 0 = c 1 ^ 2 * D A := by
    unfold coordinateWronskian
    rw [hCoeffEqPosOfNeZero, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring
  have hDb0 : D b ≠ 0 := by
    intro h
    apply hs.atTopAlgebraMap 3 1 (by decide)
    rw [hSymbol_8, h, mul_zero]
  have hSymbol_2 : D A ≠ 0 := by
    intro h
    apply hs.atTopAlgebraMap 1 0 (by decide)
    rw [hEvalDistinct_3, h, mul_zero]
  have hlam : lam D c = D b / b := by
    unfold lam
    rw [hSymbol_8, hOneLeC_3]
    field_simp
  rw [hlam] at lamInProof_78 hat hPowEqSqLe
  have hE : S.finsuppStrictBound (A ^ 8 - 1) = S.finsuppStrictBound 4 := by
    have h := hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rw [h01Impl, max_self, hnA] at h
    have h' : S.finsuppStrictBound (b ^ 8 * (A ^ 8 - 1)) = S.finsuppStrictBound 4 * S.finsuppStrictBound (b ^ 8) := by
      rw [← hbe, map_div₀, map_pow, h, hBEqMatrix, map_pow, map_div₀]
    rw [map_mul, mul_comm (S.finsuppStrictBound 4)] at h'
    exact mul_left_cancel₀ ((Valuation.ne_zero_iff _).mpr (pow_ne_zero 8 hb0Impl)) h'
  have hValuationEqBy_2 : ∀ x : F, S.finsuppStrictBound x ≤ 1 → S.finsuppStrictBound (x - 1) ≤ 1 := fun x hx =>
    le_trans (Valuation.map_sub _ _ _) (max_le hx (le_of_eq (map_one _)))
  have hMatrixNonneg_4 : ∀ x : F, S.finsuppStrictBound 2 < S.finsuppStrictBound x → S.finsuppStrictBound (x + 2) = S.finsuppStrictBound x := fun x hx =>
    Valuation.map_add_eq_of_lt_left _ hx
  have hA1 : S.finsuppStrictBound (A - 1) < 1 := by
    by_contra hNeInProof
    have e1 : S.finsuppStrictBound (A - 1) = 1 := le_antisymm (hValuationEqBy_2 A (le_of_eq hwA)) (not_lt.mp hNeInProof)
    have g : ∀ y : F, S.finsuppStrictBound y = 1 → S.finsuppStrictBound (y + 2) = 1 := fun y hy => by
      rw [hMatrixNonneg_4 y (by rw [hy]; exact hw2Impl), hy]
    have e2 : S.finsuppStrictBound (A ^ 2 - 1) = 1 := by
      rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul, e1, g _ e1, one_mul]
    have e4 : S.finsuppStrictBound (A ^ 4 - 1) = 1 := by
      rw [show A ^ 4 - 1 = (A ^ 2 - 1) * ((A ^ 2 - 1) + 2) by ring, map_mul, e2, g _ e2, one_mul]
    have e8 : S.finsuppStrictBound (A ^ 8 - 1) = 1 := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, e4, g _ e4, one_mul]
    rw [hE] at e8
    exact absurd e8 (ne_of_lt hMulLtOneIdentity)
  have hA2 : S.finsuppStrictBound (A ^ 2 - 1) < 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * ((A - 1) + 2) by ring, map_mul]
    exact mul_lt_one' hA1 (Valuation.map_add_lt _ hA1 hw2Impl)
  have frameInProof_4 : S.finsuppStrictBound (A ^ 4 - 1) ≤ S.finsuppStrictBound 2 := by
    by_contra hNeInProof
    have hgt := not_le.mp hNeInProof
    have e : S.finsuppStrictBound (A ^ 8 - 1) = S.finsuppStrictBound (A ^ 4 - 1) * S.finsuppStrictBound (A ^ 4 - 1) := by
      rw [show A ^ 8 - 1 = (A ^ 4 - 1) * ((A ^ 4 - 1) + 2) by ring, map_mul, hMatrixNonneg_4 _ hgt]
    rw [hE, hOneBound_37] at e
    have hlt : S.finsuppStrictBound 2 * S.finsuppStrictBound 2 < S.finsuppStrictBound (A ^ 4 - 1) * S.finsuppStrictBound (A ^ 4 - 1) :=
      mul_lt_mul'' hgt hgt zero_le' zero_le'
    exact absurd e (ne_of_lt hlt)
  have hSymbolEqBy : S.finsuppStrictBound (symbolInProof_2 c) ≤ 1 := by
    rw [ha1Impl, map_div₀]
    exact (div_le_one₀ hZeroLtIffIdentity_4).mpr frameInProof_4
  have hμ : S.finsuppStrictBound (D A / A) ≤ S.finsuppStrictBound 4 * S.finsuppStrictBound (D b / b) := by
    have hn1 : S.finsuppStrictBound (coordinateWronskian D c 0 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ pairedWronskianRatio D S.finsuppStrictBound c := by
      unfold pairedWronskianRatio
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have he1 : S.finsuppStrictBound (coordinateWronskian D c 3 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound c := by
      unfold maxWronskianRatio
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
        (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    have hprodImpl := le_trans (mul_le_mul' hn1 he1) hnn
    rw [hnA, ← evalIdentity_27] at hprodImpl
    have hP : S.finsuppStrictBound (coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) ≤ S.finsuppStrictBound (2 * essFiniteTypeEqTrdeg D c) := by
      rw [map_mul, map_mul, map_div₀, map_div₀, map_pow]
      exact hprodImpl
    have hPowBound_94 : coordinateWronskian D c 0 1 = - (c 1 ^ 2 * D A) := by
      rw [← hEvalDistinct_3]
      unfold coordinateWronskian
      ring
    have hidImpl : 2 * essFiniteTypeEqTrdeg D c = -(coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) *
        (D b / b * (A ^ 8 - 1) * b / (A * (D A / A))) := by
      rw [hPowBound_94, hSymbol_8]
      unfold essFiniteTypeEqTrdeg eighthPowerDifference
      rw [hlam, hCoeffEqPosOfNeZero, hOneLeC_3]
      field_simp
    have hP0 : 0 < S.finsuppStrictBound (coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2)) := by
      rw [Valuation.pos_iff, hPowBound_94, hSymbol_8]
      have n1 : c 1 ^ 2 * D A ≠ 0 := mul_ne_zero (pow_ne_zero _ h1) hSymbol_2
      have n2Impl : c 3 ^ 2 * D b ≠ 0 := mul_ne_zero (pow_ne_zero _ h3) hDb0
      exact mul_ne_zero (div_ne_zero (neg_ne_zero.mpr n1) (pow_ne_zero _ h3))
        (div_ne_zero n2Impl (pow_ne_zero _ h3))
    generalize hQ : coordinateWronskian D c 0 1 / c 3 ^ 2 * (coordinateWronskian D c 3 1 / c 3 ^ 2) = Q at hP hidImpl hP0
    generalize hZImpl : D b / b * (A ^ 8 - 1) * b / (A * (D A / A)) = Z at hidImpl
    rw [hidImpl, map_mul, Valuation.map_neg] at hP
    have hAevalIdentityIdentity_4 : 1 ≤ S.finsuppStrictBound Z := by
      rw [← mul_le_mul_iff_right₀ hP0, mul_one]
      exact hP
    rw [← hZImpl, map_div₀, map_mul, map_mul, map_mul, hwA, one_mul, hE] at hAevalIdentityIdentity_4
    have hμp : 0 < S.finsuppStrictBound (D A / A) := (Valuation.pos_iff _).mpr (div_ne_zero hSymbol_2 hA0Impl)
    rw [le_div_iff₀ hμp, one_mul] at hAevalIdentityIdentity_4
    calc S.finsuppStrictBound (D A / A) ≤ S.finsuppStrictBound (D b / b) * S.finsuppStrictBound 4 * S.finsuppStrictBound b := hAevalIdentityIdentity_4
      _ ≤ S.finsuppStrictBound (D b / b) * S.finsuppStrictBound 4 := mul_le_of_le_one_right zero_le' hwb
      _ = S.finsuppStrictBound 4 * S.finsuppStrictBound (D b / b) := mul_comm _ _
  have hSubmoduleIdentity_68 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
    have e : lamInProof_60 D c * (A ^ 8 - 1) = 4 * essFiniteTypeEqTrdeg D c := by
      rw [lamInProof_78]
      unfold essFiniteTypeEqTrdeg eighthPowerDifference
      rw [hlam, hCoeffEqPosOfNeZero, hOneLeC_3]
      field_simp
      ring
    have e' := congrArg S.finsuppStrictBound e
    rw [map_mul, map_mul, hE, evalIdentity_27, mul_comm] at e'
    exact mul_left_cancel₀ (ne_of_gt hValuationIdentity_103) e'
  have hm := symbolLtOne arithmeticAllDegreesForm D S.finsuppStrictBound S.δ0 hw2Impl hValuationIdentity_23 A b hA0Impl hb0Impl hDb0 hA1 hA2 hE
  have hY : S.finsuppStrictBound ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) < 1 := by
    have e : equivPermLam_2 D S.δ0 c = lamInProof_60 D c *
        ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b))) := by
      rw [hPowEqSqLe, lamInProof_78]
      generalize symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b = s
      unfold eighthPowerDifference
      rw [hCoeffEqPosOfNeZero, hOneLeC_3]
      field_simp
      ring
    have h := symbolInProof_6
    rw [e, map_mul, hSubmoduleIdentity_68] at h
    exact (mul_lt_mul_iff_right₀ hUnderIdentity).mp (by rw [mul_one]; exact h)
  rw [← hat S.δ0] at hm
  rw [← ha1Impl] at hm
  have hZ0 : S.finsuppStrictBound (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c) < 1 := by
    have e : A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c =
        (A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
          ((A ^ 8 - 1) * symbol D S.δ0 (b ^ 8 * (A ^ 8 - 1)) b / (4 * (D b / b)) -
            (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c)) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ hY hm
  have hMulNeMulNeZero_7 : S.finsuppStrictBound (symbolLam D S.δ0 c) ≤ 1 := by
    have e : A ^ 8 * symbolLam D S.δ0 c =
        (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c) - symbolInProof_2 c := by ring
    have h := le_trans (Valuation.map_sub _ _ _) (max_le (le_of_lt hZ0) hSymbolEqBy)
    rw [← e, map_mul, map_pow, hwA, one_pow, one_mul] at h
    exact h
  have hs0 : S.finsuppStrictBound (symbolLam D S.δ0 c + symbolInProof_2 c) < 1 := by
    have e : symbolLam D S.δ0 c + symbolInProof_2 c =
        (A ^ 8 * symbolLam D S.δ0 c + symbolInProof_2 c) -
          (A ^ 8 - 1) * symbolLam D S.δ0 c := by ring
    rw [e]
    refine Valuation.map_sub_lt _ hZ0 ?_
    rw [map_mul, hE]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le' hMulNeMulNeZero_7) hMulLtOneIdentity
  have hdir := symbolLtOne_2 D S.finsuppStrictBound S.δ0 (S.δ d) φ hw2Impl hc A b hA0Impl hb0Impl hDb0 hμ
  rw [← hat S.δ0, ← hat (S.δ d)] at hdir
  have hsdImpl : S.finsuppStrictBound (symbolLam D (S.δ d) c + symbolInProof_2 c) < 1 := by
    have e : symbolLam D (S.δ d) c + symbolInProof_2 c =
        (symbolLam D S.δ0 c + symbolInProof_2 c) +
          (symbolLam D (S.δ d) c - symbolLam D S.δ0 c) := by ring
    rw [e]
    exact Valuation.map_add_lt _ hs0 hdir
  rw [map_mul, hSubmoduleIdentity_68]
  exact mul_lt_of_lt_one_right hUnderIdentity hsdImpl

theorem subLtOne_26 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  have h1 : w (x - 1) ≤ 1 := Valuation.map_sub_le w hx (by rw [Valuation.map_one])
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hs : w ((x - 1) ^ 2) < 1 := by
    rw [e]
    refine Valuation.map_sub_lt w h ?_
    rw [Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h1) h2
  by_contra hc
  push_neg at hc
  rw [Valuation.map_pow, sq] at hs
  exact absurd hs (not_lt.mpr (one_le_mul hc hc))

theorem subLtOne_18 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (hx : w x ≤ 1) (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  have hp : ∀ n : ℕ, w (x ^ n) ≤ 1 := fun n => by
    rw [Valuation.map_pow]; exact pow_le_one' hx n
  have h4 : w (x ^ 4 - 1) < 1 :=
    subLtOne_26 w h2 (hp 4) (by rw [← pow_mul]; exact h)
  have h2' : w (x ^ 2 - 1) < 1 :=
    subLtOne_26 w h2 (hp 2) (by rw [← pow_mul]; exact h4)
  exact subLtOne_26 w h2 hx h2'

theorem oneIdentity_426 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (h : w (x - 1) < 1) : w x = 1 := by
  have e : x = 1 - (1 - x) := by ring
  have h' : w (1 - x) < w 1 := by rw [Valuation.map_sub_swap, Valuation.map_one]; exact h
  rw [e, Valuation.map_sub_eq_of_lt_left w h', Valuation.map_one]

theorem mulLtOne_29 {F : Type} [Field F] (w : Valuation F Γ) {x y : F}
    (hx : w (x - 1) < 1) (hy : w (y - 1) < 1) : w (x * y - 1) < 1 := by
  have e : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [e]
  refine Valuation.map_add_lt w ?_ hx
  rw [Valuation.map_mul, oneIdentity_426 w hx, one_mul]
  exact hy

theorem subLtOne_9 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) : w (x⁻¹ - 1) < 1 := by
  have h1 := oneIdentity_426 w hx
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at h1
    exact zero_ne_one h1
  have e : x⁻¹ - 1 = -(x - 1) * x⁻¹ := by field_simp; ring
  rw [e, Valuation.map_mul, Valuation.map_neg, Valuation.map_inv, h1, inv_one, mul_one]
  exact hx

theorem powLtOne_24 {F : Type} [Field F] (w : Valuation F Γ) {x : F}
    (hx : w (x - 1) < 1) (n : ℕ) : w (x ^ n - 1) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact mulLtOne_29 w ih hx

theorem zLtX {X y z : Γ} (hX : X ≠ 0) (hz : z ≤ X * y) (hy : y < 1) : z < X :=
  lt_of_le_of_lt hz (mul_lt_of_lt_one_right (zero_lt_iff.mpr hX) hy)

theorem xStrictBound_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X) (d : S.Dir) :
    S.finsuppStrictBound (lamSymbolLam D (S.δ d) c) < X := by
  have hH := lamLtX_3 arithmeticAllDegreesForm D S c X hC d
  have hCF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hs, hX, -, -, h01Impl, hExpIdentity_9, hLtOfLeOfLtIdentity_5, hnb, hXe, evalIdentity_27, hnn, -⟩ := hC
  have hap : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := monotoneMapMul S d
  have hE := symbolLeMax_5 D S.finsuppStrictBound (S.δ d) c hap (hs.ne 0) (hs.ne 1) (hs.ne 3)
  have ht : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hSymbol_8 : coordinateWronskian D c 3 1 ≠ 0 := hs.atTopAlgebraMap 3 1 (by decide)
  have hl : lam D c ≠ 0 := div_ne_zero hSymbol_8 (mul_ne_zero h1 h3)
  have key : lamSymbolLam D (S.δ d) c =
      lamInProof_60 D c * symbolLam D (S.δ d) c ^ 2 *
          ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) +
        8 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6 -
        4 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) / c 2 ^ 6 -
        lamInProof_63 D c / 2 * (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) := by
    have hm : scaledDifferentialMinor D (S.δ d) (existsFrameFlat c) 0 = 4 * deletedCoordinateMinor D c (S.δ d ∘ c) 2 := by
      unfold scaledDifferentialMinor
      rw [unfoldMatrixEq_9]
    have hPowIdentity_46 : coordinateWronskian D (existsFrameFlat c) 1 3 = coordinateWronskian D c 3 1 := rfl
    have hLtOfLeOfLtIdentity_3 : coordinateWronskian D (existsFrameFlat c) 2 3 = coordinateWronskian D c 0 1 := rfl
    have hMulEqZeroIdentity : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
    have a0 : existsFrameFlat c 0 = c 2 := rfl
    have a1 : existsFrameFlat c 1 = c 3 := rfl
    have a2 : existsFrameFlat c 2 = c 0 := rfl
    unfold lamSymbolLam equivPerm_6
    rw [hm, hPowIdentity_46, hLtOfLeOfLtIdentity_3, a0, a1, a2]
    simp only [lamInProof_60, symbolLam, lamInProof_63, lam, hMulEqZeroIdentity]
    generalize deletedCoordinateMinor D c (S.δ d ∘ c) 2 = scaledMinorValuationRatio
    generalize symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) = subIsSymm
    generalize coordinateWronskian D c 0 1 = Q
    generalize coordinateWronskian D c 3 1 = P at hSymbol_8 ⊢
    field_simp
    ring
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← hLtOfLeOfLtIdentity_5]; exact (Valuation.ne_zero_iff _).mpr h3
  have hN : 0 < maxCoordinateValuation S.finsuppStrictBound c := zero_lt_iff.mpr inlInr
  have ha0 : S.finsuppStrictBound (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr h1
  have hem : firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c = S.finsuppStrictBound (c 1) := by
    unfold firstPairValuationRatio
    rw [h01Impl, max_self, div_mul_cancel₀ _ inlInr]
  have hep : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
  have hnn' : S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ pairedWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    have hMulEqZeroIdentity : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
    rw [hMulEqZeroIdentity, Valuation.map_neg]
    unfold pairedWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
    exact le_max_left _ _
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num, Valuation.map_pow]
  have h8Impl : S.finsuppStrictBound 8 = S.finsuppStrictBound 2 ^ 3 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, Valuation.map_pow]
  have hExpEqGcongr : S.finsuppStrictBound 4 < 1 := by
    rw [h4, sq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' ht.le) ht
  have hValuationDistinct_35 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1) ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio at h
    rw [div_eq_iff (pow_ne_zero 8 inlInr)] at h
    rw [h, ← hem, mul_pow, mul_assoc]
  have hLogEqBy_13 : S.finsuppStrictBound (c 1) ≤ maxCoordinateValuation S.finsuppStrictBound c :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound (c i)) (Finset.mem_univ 1)
  have he1 : firstPairValuationRatio S.finsuppStrictBound c ≤ 1 := by
    unfold firstPairValuationRatio
    rw [h01Impl, max_self, div_le_one₀ hN]
    exact hLogEqBy_13
  have hp0 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := by
    intro h
    apply hX
    rw [hXe, h]
    simp
  have hNonnegativeEqBy_9 : pairedWronskianRatio D S.finsuppStrictBound c ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    have h := mul_le_mul' hnn (le_refl (maxWronskianRatio D S.finsuppStrictBound c)⁻¹)
    rw [mul_inv_cancel_right₀ hp0, hXe] at h
    refine le_trans h ?_
    have e : S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) * (maxWronskianRatio D S.finsuppStrictBound c)⁻¹ =
        (S.finsuppStrictBound 2 * S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound c) * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) *
          (maxWronskianRatio D S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c)⁻¹) := by
      rw [sq]; ac_rfl
    rw [e, mul_inv_cancel₀ hp0, mul_one]
    exact mul_le_of_le_one_left' (mul_le_one' (mul_le_one' ht.le ht.le) he1)
  have hLamIdentity_59 : essFiniteTypeEqTrdeg D c = lamInProof_60 D c *
      (symbolInProof_2 c ^ 2 + symbolInProof_2 c) := by
    unfold essFiniteTypeEqTrdeg lamInProof_60 symbolInProof_2 eighthPowerDifference
    field_simp
    ring
  have haI : symbolInProof_2 c ^ 2 + symbolInProof_2 c = eighthPowerDifference c / (4 * c 1 ^ 8) := by
    unfold symbolInProof_2 eighthPowerDifference
    field_simp
    ring
  have ha1Impl : S.finsuppStrictBound (symbolInProof_2 c ^ 2 + symbolInProof_2 c) = 1 := by
    rw [haI, Valuation.map_div, Valuation.map_mul, Valuation.map_pow, hbe]
    exact div_self (mul_ne_zero hValuationDistinct_35 (pow_ne_zero 8 ha0))
  have lamInProof_78 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
    rw [← evalIdentity_27, hLamIdentity_59, Valuation.map_mul, ha1Impl, mul_one]
  have hSymbolEqBy_2 : S.finsuppStrictBound (symbolInProof_2 c) ≤ 1 := by
    by_contra hc
    push_neg at hc
    have e : symbolInProof_2 c ^ 2 + symbolInProof_2 c =
        symbolInProof_2 c * (symbolInProof_2 c + 1) := by ring
    have haddImpl : S.finsuppStrictBound (symbolInProof_2 c + 1) = S.finsuppStrictBound (symbolInProof_2 c) :=
      Valuation.map_add_eq_of_lt_left _ (by rw [Valuation.map_one]; exact hc)
    rw [e, Valuation.map_mul, haddImpl] at ha1Impl
    exact absurd ha1Impl (ne_of_gt (lt_of_lt_of_le hc (le_mul_of_one_le_right' hc.le)))
  have powIdentity_75 : S.finsuppStrictBound (symbolLam D (S.δ d) c + symbolInProof_2 c) < 1 := by
    rw [Valuation.map_mul, lamInProof_78] at hH
    by_contra hc
    push_neg at hc
    exact absurd hH (not_lt.mpr (le_mul_of_one_le_right' hc))
  have hat : S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤ 1 := by
    have e : symbolLam D (S.δ d) c =
        (symbolLam D (S.δ d) c + symbolInProof_2 c) - symbolInProof_2 c := by ring
    rw [e]
    exact Valuation.map_sub_le _ powIdentity_75.le hSymbolEqBy_2
  have hAv : S.finsuppStrictBound (c 0 / c 1) = 1 := by rw [Valuation.map_div, h01Impl, div_self ha0]
  have tailInProof_5 : S.finsuppStrictBound ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by unfold eighthPowerDifference; field_simp
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, mul_div_assoc,
      div_self (pow_ne_zero 8 ha0), mul_one]
    exact hExpEqGcongr
  have hA : S.finsuppStrictBound (c 0 / c 1 - 1) < 1 := subLtOne_18 S.finsuppStrictBound ht hAv.le tailInProof_5
  have hOneBound_30 : S.finsuppStrictBound (c 2 / c 3) = 1 := by
    rw [Valuation.map_div, hExpIdentity_9, hLtOfLeOfLtIdentity_5, div_self inlInr]
  have sumFinsuppEquivProdFinsuppInProof_3 : S.finsuppStrictBound ((c 2 / c 3) ^ 8 - 1) < 1 := by
    have e : (c 2 / c 3) ^ 8 - 1 = eighthPowerDifference c / c 3 ^ 8 := by
      unfold eighthPowerDifference
      field_simp
      linear_combination -hs.eq
    rw [e, Valuation.map_div, Valuation.map_pow, hbe, hLtOfLeOfLtIdentity_5, div_lt_one₀ (pow_pos hN 8)]
    calc S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1) ^ 8 ≤ S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by gcongr
      _ < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := mul_lt_of_lt_one_left (pow_pos hN 8) hExpEqGcongr
  have hB : S.finsuppStrictBound (c 2 / c 3 - 1) < 1 := subLtOne_18 S.finsuppStrictBound ht hOneBound_30.le sumFinsuppEquivProdFinsuppInProof_3
  have hR : S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) < 1 :=
    mulLtOne_29 S.finsuppStrictBound (powLtOne_24 S.finsuppStrictBound hA 2)
      (powLtOne_24 S.finsuppStrictBound (subLtOne_9 S.finsuppStrictBound hB) 6)
  have hQ : S.finsuppStrictBound (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < 1 :=
    Valuation.map_add_lt _ ht (mulLtOne_29 S.finsuppStrictBound
      (powLtOne_24 S.finsuppStrictBound (subLtOne_9 S.finsuppStrictBound hA) 6)
      (powLtOne_24 S.finsuppStrictBound (subLtOne_9 S.finsuppStrictBound hB) 6))
  have htp : ∀ n : ℕ, S.finsuppStrictBound 2 ^ (n + 1) < 1 := fun n => by
    rw [pow_succ]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (pow_le_one' ht.le n)) ht
  have htposImpl : 0 < S.finsuppStrictBound 2 := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr two_ne_zero)
  have hK : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) ^ 2 = X * maxCoordinateValuation S.finsuppStrictBound c ^ 6 := by
    rw [hXe]
    simp only [mul_pow, pow_succ, pow_zero, one_mul]
    ac_rfl
  have hEb : S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
      S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    refine le_trans hE (mul_le_mul' le_rfl (max_le ?_ ?_))
    · rw [h01Impl]
      calc S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 3 1) ≤ S.finsuppStrictBound (c 1) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
            gcongr
            exact hep 3 1
        _ = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
            rw [← hem]
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
    · rw [hLtOfLeOfLtIdentity_5]
      calc maxCoordinateValuation S.finsuppStrictBound c * S.finsuppStrictBound (coordinateWronskian D c 1 0) ≤ maxCoordinateValuation S.finsuppStrictBound c * (pairedWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
            gcongr
        _ ≤ maxCoordinateValuation S.finsuppStrictBound c * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by gcongr
        _ = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3 := by
            simp only [pow_succ, pow_zero, one_mul]
            ac_rfl
  have hubImpl : S.finsuppStrictBound (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) ≤
      S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_mul, h01Impl]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (c 1) * S.finsuppStrictBound (coordinateWronskian D c 3 1) * S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤
          S.finsuppStrictBound 2 * S.finsuppStrictBound (c 1) * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) * 1 := by
          gcongr
          exact hep 3 1
      _ = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) := by
          rw [← hem]
          simp only [pow_succ, pow_zero, one_mul, mul_one]
          ac_rfl
  have coefficientNormInProof : S.finsuppStrictBound (lamInProof_60 D c * symbolLam D (S.δ d) c ^ 2 *
      ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1)) < X := by
    refine zLtX hX ?_ hR
    rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, lamInProof_78]
    calc X * S.finsuppStrictBound (symbolLam D (S.δ d) c) ^ 2 *
          S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) ≤
          X * 1 * S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by
          gcongr
          exact pow_le_one' hat 2
      _ = X * S.finsuppStrictBound ((c 0 / c 1) ^ 2 * ((c 2 / c 3)⁻¹) ^ 6 - 1) := by rw [mul_one]
  have hT2Impl : S.finsuppStrictBound (8 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, h8Impl, hExpIdentity_9,
      div_lt_iff₀ (pow_pos hN 6)]
    refine zLtX (mul_ne_zero hX (pow_ne_zero 6 inlInr)) ?_ (htp 3)
    calc S.finsuppStrictBound 2 ^ 3 * S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ^ 2 ≤
          S.finsuppStrictBound 2 ^ 3 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) ^ 2 := by
          gcongr
      _ = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) ^ 2 * S.finsuppStrictBound 2 ^ (3 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * maxCoordinateValuation S.finsuppStrictBound c ^ 6 * S.finsuppStrictBound 2 ^ (3 + 1) := by rw [hK]
  have coefficientNormMvPolynomial : S.finsuppStrictBound (4 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
      c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
      (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) / c 2 ^ 6) < X := by
    rw [Valuation.map_div, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, h4, hExpIdentity_9,
      div_lt_iff₀ (pow_pos hN 6)]
    refine zLtX (mul_ne_zero hX (pow_ne_zero 6 inlInr)) ?_ (htp 2)
    calc S.finsuppStrictBound 2 ^ 2 * S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
          c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
          S.finsuppStrictBound (2 * c 0 * coordinateWronskian D c 3 1 * symbolLam D (S.δ d) c) ≤
          S.finsuppStrictBound 2 ^ 2 * (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) *
          (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3)) := by
          gcongr
      _ = S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 3) ^ 2 * S.finsuppStrictBound 2 ^ (2 + 1) := by
          simp only [mul_pow, pow_succ, pow_zero, one_mul]
          ac_rfl
      _ = X * maxCoordinateValuation S.finsuppStrictBound c ^ 6 * S.finsuppStrictBound 2 ^ (2 + 1) := by rw [hK]
  have hcoordEach_2 : S.finsuppStrictBound (lamInProof_63 D c / 2 *
      (2 + (((c 0 / c 1)⁻¹) ^ 6 * ((c 2 / c 3)⁻¹) ^ 6 - 1))) < X := by
    refine zLtX hX ?_ hQ
    rw [Valuation.map_mul]
    refine mul_le_mul' ?_ le_rfl
    have e : lamInProof_63 D c = coordinateWronskian D c 3 1 * coordinateWronskian D c 1 0 * c 0 ^ 7 / (c 1 ^ 6 * c 3 ^ 5) := by
      unfold lamInProof_63 lam
      field_simp
    rw [Valuation.map_div, div_le_iff₀ htposImpl, e, Valuation.map_div, Valuation.map_mul,
      Valuation.map_mul, Valuation.map_pow, Valuation.map_mul, Valuation.map_pow,
      Valuation.map_pow, h01Impl, hLtOfLeOfLtIdentity_5, div_le_iff₀ (mul_pos (pow_pos (zero_lt_iff.mpr ha0) 6)
        (pow_pos hN 5))]
    calc S.finsuppStrictBound (coordinateWronskian D c 3 1) * S.finsuppStrictBound (coordinateWronskian D c 1 0) * S.finsuppStrictBound (c 1) ^ 7 ≤
          (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) * (pairedWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) * S.finsuppStrictBound (c 1) ^ 7 := by
          gcongr
          exact hep 3 1
      _ = pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c * S.finsuppStrictBound (c 1) * (S.finsuppStrictBound (c 1) ^ 6 * maxCoordinateValuation S.finsuppStrictBound c ^ 4) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
      _ ≤ S.finsuppStrictBound 2 * X * maxCoordinateValuation S.finsuppStrictBound c * (S.finsuppStrictBound (c 1) ^ 6 * maxCoordinateValuation S.finsuppStrictBound c ^ 4) := by gcongr
      _ = X * S.finsuppStrictBound 2 * (S.finsuppStrictBound (c 1) ^ 6 * maxCoordinateValuation S.finsuppStrictBound c ^ 5) := by
          simp only [pow_succ, pow_zero, one_mul]
          ac_rfl
  rw [key]
  exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ (Valuation.map_add_lt _ coefficientNormInProof hT2Impl) coefficientNormMvPolynomial) hcoordEach_2

theorem onePointIdentity_52 {F : Type} [Field F] [CharZero F] (charZeroSubmodule hMaxEqBy_8 s submoduleInProof_19 a1 tt e1 onePoint_2 : F)
    (lamInProof_78 : submoduleInProof_19 ≠ 0) (hsub : charZeroSubmodule - hMaxEqBy_8 = 2 * s) (hs : s = submoduleInProof_19 * (a1 ^ 2 + a1))
    (he : e1 = onePoint_2 / 2 - submoduleInProof_19 * tt ^ 2 - hMaxEqBy_8 / 2) :
    charZeroSubmodule = 2 * (onePoint_2 / 2 + submoduleInProof_19 * a1 + 2 * a1 * (submoduleInProof_19 * (tt + a1)) - (submoduleInProof_19 * (tt + a1)) ^ 2 / submoduleInProof_19 - e1) := by
  have h : (submoduleInProof_19 * (tt + a1)) ^ 2 / submoduleInProof_19 = submoduleInProof_19 * (tt + a1) ^ 2 := by
    field_simp
  rw [h, he]
  linear_combination (norm := skip) hsub + 2 * hs
  field_simp
  ring

theorem lamIdentity_131 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (h1 : c 1 ≠ 0) (h3 : c 3 ≠ 0) :
    essFiniteTypeEqTrdeg D c = lamInProof_60 D c * (symbolInProof_2 c ^ 2 + symbolInProof_2 c) := by
  unfold essFiniteTypeEqTrdeg eighthPowerDifference lamInProof_60 symbolInProof_2
  field_simp
  ring

theorem powEqEquivPerm_5 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F)
    (h1 : c 1 ≠ 0) :
    symbolInProof_2 c ^ 2 + symbolInProof_2 c = eighthPowerDifference c / (4 * c 1 ^ 8) := by
  unfold symbolInProof_2 eighthPowerDifference
  field_simp
  ring

theorem mulEqPow_79 {F : Type} [Field F] [CharZero F] (c : Fin 4 → F) :
    2 * symbolInProof_2 c = (c 0 / c 1) ^ 4 - 1 := by
  unfold symbolInProof_2
  field_simp


theorem lamLeMul_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X)
    (d : S.Dir) (hR : ToMultisetCondition D (S.w d) (S.δ d) c)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : maxNonnegativeNonnegative D (S.w d) (S.δ d) c ≤ S.finsuppStrictBound 2 * X)
    (hnd : (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2 < maxNonnegative_3 D (S.w d) (S.δ d) c) :
    S.w d (lamInProof_67 D c) ≤ S.finsuppStrictBound 2 * X := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hH := lamLtX_3 arithmeticAllDegreesForm D S c X hC d
  have hI := xStrictBound_2 arithmeticAllDegreesForm D S c X hC d
  obtain ⟨hs, hX, subgroupZMod_3, -, h01Impl, h2n, -, hnb, -, evalIdentity_27, -, -⟩ := hC
  have hw2Impl : S.w d 2 = S.finsuppStrictBound 2 := algebraMapMapOfNatEq_5 S d
  have hSmallIdentity_2 : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hRootNeValuation : S.finsuppStrictBound (2 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hLtOfLeOfNeIdentity_5 : 0 < S.finsuppStrictBound (2 : F) := lt_of_le_of_ne zero_le (Ne.symm hRootNeValuation)
  have hXPos : 0 < X := lt_of_le_of_ne zero_le (Ne.symm hX)
  have hc : ∀ i, S.finsuppStrictBound (c i) ≠ 0 := fun i => (Valuation.ne_zero_iff _).mpr (hs.ne i)
  have hnA : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← h2n]; exact hc 2
  have hmax : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = S.finsuppStrictBound (c 1) := by rw [h01Impl, max_self]
  have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * S.finsuppStrictBound (c 1) ^ 8 := by
    have h := hnb
    unfold eighthPowerGapRatio firstPairValuationRatio at h
    rw [hmax, div_pow, mul_div_assoc', div_left_inj' (pow_ne_zero 8 hnA)] at h
    exact h
  have hValuationDistinct_35 : S.finsuppStrictBound (4 : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
  have lamInProof_78 : lamInProof_60 D c ≠ 0 := by
    simp [lamInProof_60, lam, hs.ne, hs.atTopAlgebraMap 3 1 (by decide)]
  have hLamIdentity_57 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
    have h := evalIdentity_27
    rw [lamIdentity_131 D c (hs.ne 1) (hs.ne 3), map_mul,
      powEqEquivPerm_5 c (hs.ne 1), map_div₀, map_mul, map_pow, hbe,
      div_self (mul_ne_zero hValuationDistinct_35 (pow_ne_zero 8 (hc 1))), mul_one] at h
    exact h
  have hidImpl := onePointIdentity_52 (lamInProof_67 D c) (lamInProof_63 D c) (essFiniteTypeEqTrdeg D c) (lamInProof_60 D c)
    (symbolInProof_2 c) (symbolLam D (S.δ d) c) (lamSymbolLam D (S.δ d) c)
    (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c)) lamInProof_78 (lamEqMul_4 D c hs.ne hs.eq)
    (lamIdentity_131 D c (hs.ne 1) (hs.ne 3)) rfl
  have hPowBound_4 : S.w d (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c)) ≤ S.finsuppStrictBound 2 * X := by
    have hA := (linearCombinationLeSupLe D (S.w d) (S.δ d) c hs hR).1
    have hz : maxNonnegativeNonnegative D (S.w d) (S.δ d) c = univSup_4 D (S.w d) (S.δ d) c := by
      unfold maxNonnegativeNonnegative
      rw [if_neg (not_le.mpr hnd)]
    have hle : derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam 2 c) ≤ univSup_4 D (S.w d) (S.δ d) c :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 2)
    have hk : equivPermLam 2 c = existsFrameFlat c := rfl
    have e0 : existsFrameFlat c 0 = c 2 := rfl
    have hnuImpl : derivativeInProof_2 D (S.w d) (S.δ d) (existsFrameFlat c) = S.w d (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c)) := by
      unfold derivativeInProof_2
      rw [unfoldLeAntisymmEq_34, e0, if_pos hA, map_mul, hA]
    rw [← hnuImpl, ← hk]
    exact le_trans hle (hz ▸ hN)
  have hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := by
    by_contra hcon
    have h1 := monotoneInProof_83 (not_lt.mp hcon)
    have hpr : withZeroMap_8 (eighthPowerGapRatio (S.w d) c) = eighthPowerGapRatio S.finsuppStrictBound c := by
      unfold eighthPowerGapRatio
      rw [map_div₀, map_pow, mapZeroValuationEq_3, unfoldApplySupEqSupCompOfLinearEq]
    rw [map_pow, unfoldMapDivEq_2, hpr, hnb] at h1
    have hem : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
      unfold firstPairValuationRatio
      rw [hmax]
      exact div_ne_zero (hc 1) hnA
    have h4 : S.finsuppStrictBound 4 < 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact mul_lt_one' hSmallIdentity_2 hSmallIdentity_2
    exact absurd h1 (not_le.mpr (mul_lt_of_lt_one_left
      (pow_pos (lt_of_le_of_ne zero_le (Ne.symm hem)) 8) h4))
  have hD := lamLeX D (S.w d) (S.δ d) c X hs (oneStrictBound_51 S d) hR hPowIdentity_156 hZImpl hnd
  have h3 : S.finsuppStrictBound (2 * symbolInProof_2 c * (lamInProof_60 D c *
      (symbolLam D (S.δ d) c + symbolInProof_2 c))) < X := by
    have h1 : S.finsuppStrictBound ((c 0 / c 1) ^ 4 - 1) ≤ 1 := Valuation.map_sub_le _
      (by rw [map_pow, map_div₀, h01Impl, div_self (hc 1), one_pow]) (by rw [map_one])
    rw [map_mul, mulEqPow_79]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' h1) hH
  have h4 : S.finsuppStrictBound ((lamInProof_60 D c *
      (symbolLam D (S.δ d) c + symbolInProof_2 c)) ^ 2 / lamInProof_60 D c) < X := by
    rw [map_div₀, map_pow, hLamIdentity_57, div_lt_iff₀ hXPos, pow_two]
    exact mul_lt_mul'' hH hH zero_le zero_le
  have hN2 : S.w d (c 2 * equivPerm_6 D (S.δ d) (existsFrameFlat c) / 2) ≤ X := by
    rw [map_div₀, hw2Impl, div_le_iff₀ hLtOfLeOfNeIdentity_5, mul_comm X]
    exact hPowBound_4
  rw [hidImpl, map_mul, hw2Impl]
  gcongr
  exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ hN2 hD) (yStrictBound_4 S d _ subgroupZMod_3 h3).le)
    (yStrictBound_4 S d _ subgroupZMod_3 h4).le) (yStrictBound_4 S d _ subgroupZMod_3 hI).le

theorem mulStrictBound_26 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) {X : Γ} (hX : primrecSucc X = 0)
    (h : S.finsuppStrictBound g < S.finsuppStrictBound 2 * X) : S.w d g < S.finsuppStrictBound 2 * X := by
  by_contra hc
  have h1 := monotoneInProof_83 (not_lt.mp hc)
  rw [map_mul, mapZeroConvRhsEq hX, mapZeroConvRhsEq (S.hPrimrecSuccEqZero 2),
    mapZeroValuationEq_3] at h1
  exact absurd h (not_lt.mpr h1)

theorem unfoldMapDivEq_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_8 (eighthPowerGapRatio (S.w d) b) = eighthPowerGapRatio S.finsuppStrictBound b := by
  unfold eighthPowerGapRatio
  rw [map_div₀, map_pow, mapZeroValuationEq_3, unfoldApplySupEqSupCompOfLinearEq]

theorem mulEqLam_2 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    c 0 * equivPerm_8 D δ c / 2 = c 0 ^ 8 * scaledDifferentialMinor D δ c 2 ^ 2 / (2 * c 2 ^ 14) +
      lamInProof_63 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) +
      essFiniteTypeEqTrdeg D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  unfold equivPerm_8 lamInProof_63 essFiniteTypeEqTrdeg lam eighthPowerDifference coordinateWronskian
  field_simp
  ring

theorem powEqLam_3 {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0)
    (hl : lam D c ≠ 0) :
    c 0 ^ 8 * scaledDifferentialMinor D δ c 2 ^ 2 / (2 * c 2 ^ 14) + essFiniteTypeEqTrdeg D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) =
      c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 * (lamInProof_60 D c * symbolInProof_2 c) +
      c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (lamInProof_60 D c * (symbolLam D δ c + symbolInProof_2 c) *
            (symbolLam D δ c + symbolInProof_2 c) -
          2 * symbolInProof_2 c *
            (lamInProof_60 D c * (symbolLam D δ c + symbolInProof_2 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lamInProof_60 D c * symbolLam D δ c) *
            symbolLam D δ c) +
      8 * c 0 ^ 8 * (deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3)) *
        (deletedCoordinateMinor D c (δ ∘ c) 2 + c 0 * c 1 * c 3 * symbol D δ (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * symbolLam D δ c) / c 2 ^ 14 := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h2 := hNeInProof 2
  have h3 := hNeInProof 3
  unfold scaledDifferentialMinor essFiniteTypeEqTrdeg eighthPowerDifference lamInProof_60 symbolInProof_2 symbolLam
  generalize deletedCoordinateMinor D c (δ ∘ c) 2 = m
  generalize symbol D δ (c 0 / c 1) (c 1 / c 3) = y
  generalize hL : lam D c = L at hl ⊢
  field_simp
  ring

theorem lamLtMul_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X)
    (d : S.Dir) (hR : ToMultisetCondition D (S.w d) (S.δ d) c)
    (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ X ^ 2) (hN : maxNonnegativeNonnegative D (S.w d) (S.δ d) c ≤ S.finsuppStrictBound 2 * X)
    (hnd : (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2 < maxNonnegative_3 D (S.w d) (S.δ d) c) (hV : firstPairValuationRatio (S.w d) c < 1) :
    S.w d (lamInProof_63 D c) < S.finsuppStrictBound 2 * X := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hC0Impl := hC
  obtain ⟨hs, hX, hPrimrecSuccEqZero_7, hR0Impl, h01Impl, h2InProof_4, lamInProof_81, hNbNonneg, hXe, evalIdentity_27, hnn, symbolInProof_6⟩ := hC
  have hNeInProof := hs.ne
  have hNoetherian : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [← lamInProof_81]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  have hSymbol_52 : S.finsuppStrictBound 2 < 1 := by rw [← algebraMapMapOfNatEq_5 S d]; exact oneStrictBound_51 S d
  have hUnderIdentity : 0 < X := zero_lt_iff.mpr hX
  have hep : ∀ i j, S.finsuppStrictBound (coordinateWronskian D c i j) ≤ maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2 := by
    intro i j
    have h := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    unfold maxWronskianRatio
    rwa [div_mul_cancel₀ _ (pow_ne_zero 2 hNoetherian)]
  obtain ⟨-, -, -, hEmNeZero⟩ := linearCombinationLeSupLe D S.finsuppStrictBound S.δ0 c hs hR0Impl
  have hc0 : S.finsuppStrictBound (c 0) = firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := by
    unfold firstPairValuationRatio; rw [← h01Impl, max_self, div_mul_cancel₀ _ hNoetherian]
  have hc1 : S.finsuppStrictBound (c 1) = firstPairValuationRatio S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c := h01Impl ▸ hc0
  rcases lt_or_eq_of_le hEmNeZero with hlt | heq1
  ·
    apply mulStrictBound_26 S d _ hPrimrecSuccEqZero_7
    have hem : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
      intro h; rw [h, zero_mul] at hc0; exact (hNeInProof 0) ((Valuation.zero_iff _).mp hc0)
    have addBoundCls : S.finsuppStrictBound (lamInProof_63 D c) = firstPairValuationRatio S.finsuppStrictBound c * (S.finsuppStrictBound (coordinateWronskian D c 3 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2) *
        (S.finsuppStrictBound (coordinateWronskian D c 1 0) / maxCoordinateValuation S.finsuppStrictBound c ^ 2) := by
      unfold lamInProof_63 lam
      simp only [map_mul, map_div₀, map_pow]
      rw [hc0, hc1, lamInProof_81]
      field_simp
    have h31 : S.finsuppStrictBound (coordinateWronskian D c 3 1) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound c := by
      rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 2 hNoetherian))]; exact hep 3 1
    have h10Impl : S.finsuppStrictBound (coordinateWronskian D c 1 0) / maxCoordinateValuation S.finsuppStrictBound c ^ 2 ≤ pairedWronskianRatio D S.finsuppStrictBound c := by
      have e : coordinateWronskian D c 1 0 = - coordinateWronskian D c 0 1 := by unfold coordinateWronskian; ring
      unfold pairedWronskianRatio
      rw [e, Valuation.map_neg, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 2 hNoetherian))]
      exact le_max_left _ _
    calc S.finsuppStrictBound (lamInProof_63 D c) ≤ firstPairValuationRatio S.finsuppStrictBound c * (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) := by
          rw [addBoundCls, mul_assoc]
          exact mul_le_mul_right (by rw [mul_comm (pairedWronskianRatio D S.finsuppStrictBound c)]; exact mul_le_mul' h31 h10Impl) _
      _ ≤ firstPairValuationRatio S.finsuppStrictBound c * (S.finsuppStrictBound 2 * X) := mul_le_mul_right hnn _
      _ < S.finsuppStrictBound 2 * X := mul_lt_of_lt_one_left (zero_lt_iff.mpr (mul_ne_zero hw2Impl hX)) hlt
  ·
    have hH := lamLtX_3 arithmeticAllDegreesForm D S c X hC0Impl d
    rw [heq1, one_mul] at hc0 hc1
    rw [heq1, one_pow, mul_one] at hNbNonneg
    rw [heq1, one_mul] at hXe
    have hOneBound_37 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
    have hMulLtOneIdentity : S.finsuppStrictBound 4 < 1 := by
      rw [hOneBound_37]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hSymbol_52.le) hSymbol_52
    have hValuationDistinct_46 : S.finsuppStrictBound 4 ≠ 0 := (Valuation.ne_zero_iff _).mpr (by norm_num)
    have hByIdentity_714 : S.finsuppStrictBound 8 < 1 := by
      rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hMulLtOneIdentity.le) hSymbol_52
    have hbe : S.finsuppStrictBound (eighthPowerDifference c) = S.finsuppStrictBound 4 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      unfold eighthPowerGapRatio at hNbNonneg; rwa [div_eq_iff (pow_ne_zero 8 hNoetherian)] at hNbNonneg
    have tailInProof_5 : S.finsuppStrictBound ((c 0 / c 1) ^ 8 - 1) = S.finsuppStrictBound 4 := by
      have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
        have := hNeInProof 1
        unfold eighthPowerDifference; field_simp
      rw [e, map_div₀, map_pow, hbe, hc1]
      field_simp
    have lamInProof_78 : S.finsuppStrictBound (lamInProof_60 D c) = X := by
      have e : essFiniteTypeEqTrdeg D c = lamInProof_60 D c * (((c 0 / c 1) ^ 8 - 1) / 4) := by
        have := hNeInProof 1
        have := hNeInProof 3
        unfold essFiniteTypeEqTrdeg eighthPowerDifference lamInProof_60; field_simp; ring
      rw [e, map_mul, map_div₀, tailInProof_5, div_self hValuationDistinct_46, mul_one] at evalIdentity_27
      exact evalIdentity_27
    have ha1Impl : S.finsuppStrictBound (symbolInProof_2 c) ≤ 1 := by
      have e : symbolInProof_2 c * (symbolInProof_2 c + 1) = ((c 0 / c 1) ^ 8 - 1) / 4 := by
        unfold symbolInProof_2; ring
      have h1 : S.finsuppStrictBound (symbolInProof_2 c * (symbolInProof_2 c + 1)) = 1 := by
        rw [e, map_div₀, tailInProof_5, div_self hValuationDistinct_46]
      by_contra hc
      have hc' := not_le.mp hc
      have h2 : S.finsuppStrictBound (symbolInProof_2 c + 1) = S.finsuppStrictBound (symbolInProof_2 c) :=
        Valuation.map_add_eq_of_lt_left _ (by rw [map_one]; exact hc')
      rw [map_mul, h2] at h1
      have h3 : S.finsuppStrictBound (symbolInProof_2 c) ≤
          S.finsuppStrictBound (symbolInProof_2 c) * S.finsuppStrictBound (symbolInProof_2 c) :=
        le_mul_of_one_le_left' hc'.le
      exact (lt_of_lt_of_le hc' h3).ne' h1
    have hk : S.finsuppStrictBound (symbolLam D (S.δ d) c + symbolInProof_2 c) < 1 := by
      have h := hH
      rw [map_mul, lamInProof_78] at h
      exact (mul_lt_mul_iff_right₀ hUnderIdentity).mp (by rwa [mul_one])
    have htA : S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤ 1 := by
      have e : symbolLam D (S.δ d) c =
          (symbolLam D (S.δ d) c + symbolInProof_2 c) - symbolInProof_2 c := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hk.le ha1Impl)
    have hT : S.finsuppStrictBound (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c) *
            (symbolLam D (S.δ d) c + symbolInProof_2 c) -
          2 * symbolInProof_2 c *
            (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lamInProof_60 D c * symbolLam D (S.δ d) c) *
            symbolLam D (S.δ d) c) < X := by
      apply Valuation.map_add_lt
      · apply Valuation.map_sub_lt
        · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hk.le) hH
        · rw [map_mul, map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_left' (mul_le_one' hSymbol_52.le ha1Impl)) hH
      · rw [map_mul, map_mul, tailInProof_5, map_mul, lamInProof_78]
        calc S.finsuppStrictBound 4 * (X * S.finsuppStrictBound (symbolLam D (S.δ d) c)) *
              S.finsuppStrictBound (symbolLam D (S.δ d) c) ≤ S.finsuppStrictBound 4 * X := by
              rw [mul_assoc]
              exact mul_le_mul_right (le_trans (mul_le_of_le_one_right' htA)
                (mul_le_of_le_one_right' htA)) _
          _ < X := mul_lt_of_lt_one_left hUnderIdentity hMulLtOneIdentity
    have hP0 : S.finsuppStrictBound (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hc0, hc1, h2InProof_4, lamInProof_81]
      field_simp
    have hPdimT := yStrictBound_4 S d (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14 *
        (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c) *
            (symbolLam D (S.δ d) c + symbolInProof_2 c) -
          2 * symbolInProof_2 c *
            (lamInProof_60 D c * (symbolLam D (S.δ d) c + symbolInProof_2 c)) +
          ((c 0 / c 1) ^ 8 - 1) * (lamInProof_60 D c * symbolLam D (S.δ d) c) *
            symbolLam D (S.δ d) c)) hPrimrecSuccEqZero_7 (by rw [map_mul, hP0, one_mul]; exact hT)
    have hE0 := symbolLeMax_5 D S.finsuppStrictBound (S.δ d) c (monotoneMapMul S d) (hNeInProof 0) (hNeInProof 1)
      (hNeInProof 3)
    have hM : maxCoordinateValuation S.finsuppStrictBound c * (maxWronskianRatio D S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c ^ 2) =
        maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
      rw [pow_two]; ac_rfl
    have hε : S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) ≤
        S.finsuppStrictBound 2 * (maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) := by
      rw [← hM]
      refine le_trans hE0 (mul_le_mul_right (max_le ?_ ?_) _)
      · rw [hc0]; exact mul_le_mul_right (hep 3 1) _
      · rw [lamInProof_81]; exact mul_le_mul_right (hep 1 0) _
    have hlam : S.finsuppStrictBound (lam D c) ≤ maxWronskianRatio D S.finsuppStrictBound c := by
      unfold lam
      rw [map_div₀, map_mul, hc1, lamInProof_81, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hNoetherian hNoetherian)),
        ← pow_two]
      exact hep 3 1
    have hs2Impl : S.finsuppStrictBound (c 0 * c 1 * c 3 * lam D c * symbolLam D (S.δ d) c) ≤
        maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
      simp only [map_mul]
      rw [hc0, hc1, lamInProof_81]
      exact le_trans (mul_le_mul' (mul_le_mul_right hlam _) htA) (le_of_eq (mul_one _))
    have hε2 : S.finsuppStrictBound (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
        c 0 * c 1 * c 3 * lam D c * symbolLam D (S.δ d) c) ≤
        maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hε (mul_le_of_le_one_left' hSymbol_52.le)) hs2Impl)
    have padicValNatInProof_3 : S.finsuppStrictBound (8 * c 0 ^ 8 * (deletedCoordinateMinor D c (S.δ d ∘ c) 2 +
        c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3)) *
        (deletedCoordinateMinor D c (S.δ d ∘ c) 2 + c 0 * c 1 * c 3 * symbol D (S.δ d) (c 0 / c 1) (c 1 / c 3) -
          c 0 * c 1 * c 3 * lam D c * symbolLam D (S.δ d) c) / c 2 ^ 14) < X := by
      rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, hc0, h2InProof_4]
      calc _ ≤ S.finsuppStrictBound 8 * maxCoordinateValuation S.finsuppStrictBound c ^ 8 *
            (S.finsuppStrictBound 2 * (maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c)) *
            (maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxCoordinateValuation S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) / maxCoordinateValuation S.finsuppStrictBound c ^ 14 := by
            rw [div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero 14 hNoetherian))]
            exact mul_le_mul' (mul_le_mul_right hε _) hε2
        _ = S.finsuppStrictBound 8 * X := by rw [hXe]; field_simp
        _ < X := mul_lt_of_lt_one_left hUnderIdentity hByIdentity_714
    have detFinThree_13 := yStrictBound_4 S d _ hPrimrecSuccEqZero_7 padicValNatInProof_3
    obtain ⟨h2InProof_3, lamInProof_82, -, -⟩ := linearCombinationLeSupLe D (S.w d) (S.δ d) c hs hR
    have hn : maxCoordinateValuation (S.w d) c ≠ 0 := by rw [← lamInProof_82]; exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
    have hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := by
      by_contra hc
      have h := monotoneInProof_83 (not_lt.mp hc)
      rw [map_pow, unfoldMapDivEq_2, heq1, one_pow, unfoldMapDivEq_4, hNbNonneg] at h
      exact absurd h (not_le.mpr hMulLtOneIdentity)
    have hcd : S.w d (c 0) = S.w d (c 1) := by
      by_contra hc
      have h : eighthPowerGapRatio (S.w d) c = firstPairValuationRatio (S.w d) c ^ 8 := by
        unfold eighthPowerGapRatio firstPairValuationRatio eighthPowerDifference
        rw [div_pow]
        congr 1
        rcases lt_or_gt_of_ne hc with hl | hl
        · rw [Valuation.map_sub_eq_of_lt_right _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_right hl.le]
        · rw [Valuation.map_sub_eq_of_lt_left _
            (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hl zero_le' (by norm_num)),
            map_pow, max_eq_left hl.le]
      exact absurd h (ne_of_lt hPowIdentity_156)
    have hMulIdentity_34 : S.w d (c 0) = firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) c := by
      unfold firstPairValuationRatio; rw [← hcd, max_self, div_mul_cancel₀ _ hn]
    have hMulIdentity_429 : S.w d (c 1) = firstPairValuationRatio (S.w d) c * maxCoordinateValuation (S.w d) c := hcd ▸ hMulIdentity_34
    have he : firstPairValuationRatio (S.w d) c ≠ 0 := by
      intro h; rw [h, zero_mul] at hMulIdentity_34; exact (hNeInProof 0) ((Valuation.zero_iff _).mp hMulIdentity_34)
    have hNeOfLtDistinct_2 : S.w d (c 0) ≠ maxCoordinateValuation (S.w d) c := by
      rw [hMulIdentity_34]; exact ne_of_lt (mul_lt_of_lt_one_left (zero_lt_iff.mpr hn) hV)
    have hnuImpl : maxCoordinateValuation (S.w d) c * S.w d (equivPerm_8 D (S.δ d) c) ≤ S.finsuppStrictBound 2 * X := by
      have hz : maxNonnegativeNonnegative D (S.w d) (S.δ d) c = univSup_4 D (S.w d) (S.δ d) c := by
        unfold maxNonnegativeNonnegative; rw [if_neg (not_le.mpr hnd)]
      have h1 : derivativeInProof_2 D (S.w d) (S.δ d) c ≤ univSup_4 D (S.w d) (S.δ d) c := by
        unfold univSup_4
        exact Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k c)) (Finset.mem_univ 0)
      unfold derivativeInProof_2 at h1
      rw [if_neg hNeOfLtDistinct_2, if_pos h2InProof_3] at h1
      exact le_trans h1 (hz ▸ hN)
    have hDd := lamLeX D (S.w d) (S.δ d) c X hs (oneStrictBound_51 S d) hR hPowIdentity_156 hZImpl hnd
    have ht1Impl : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14 *
        (lamInProof_60 D c * symbolInProof_2 c)) < X := by
      have absoluteValueInProof_13 : S.w d (c 0 ^ 6 * c 1 ^ 2 * c 3 ^ 6 / c 2 ^ 14) = firstPairValuationRatio (S.w d) c ^ 8 := by
        simp only [map_div₀, map_mul, map_pow]
        rw [hMulIdentity_34, hMulIdentity_429, h2InProof_3, lamInProof_82]
        field_simp
      rw [map_mul, absoluteValueInProof_13]
      exact lt_of_le_of_lt (mul_le_mul_right hDd _)
        (mul_lt_of_lt_one_left hUnderIdentity (pow_lt_one₀ zero_le' hV (by norm_num)))
    have htBImpl : S.w d (c 0 * equivPerm_8 D (S.δ d) c / 2) < X := by
      rw [map_div₀, map_mul, hMulIdentity_34, algebraMapMapOfNatEq_5, mul_assoc]
      calc firstPairValuationRatio (S.w d) c * (maxCoordinateValuation (S.w d) c * S.w d (equivPerm_8 D (S.δ d) c)) / S.finsuppStrictBound 2 ≤
            firstPairValuationRatio (S.w d) c * (S.finsuppStrictBound 2 * X) / S.finsuppStrictBound 2 :=
            (div_le_div_iff_of_pos_right (zero_lt_iff.mpr hw2Impl)).mpr (mul_le_mul_right hnuImpl _)
        _ = firstPairValuationRatio (S.w d) c * X := by field_simp
        _ < X := mul_lt_of_lt_one_left hUnderIdentity hV
    have hInsertNotMem : S.w d (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) = 1 := by
      simp only [map_div₀, map_mul, map_pow]
      rw [hMulIdentity_34, hMulIdentity_429, h2InProof_3, lamInProof_82]
      field_simp
    have hl : lam D c ≠ 0 := div_ne_zero (hs.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
    have hidImpl := mulEqLam_2 D (S.δ d) c hNeInProof
    have hspImpl := powEqLam_3 D (S.δ d) c hNeInProof hl
    have e1 : lamInProof_63 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6)) =
        c 0 * equivPerm_8 D (S.δ d) c / 2 - (c 0 ^ 8 * scaledDifferentialMinor D (S.δ d) c 2 ^ 2 / (2 * c 2 ^ 14) +
          essFiniteTypeEqTrdeg D c * (c 0 ^ 2 * c 1 ^ 6 * c 3 ^ 6 / c 2 ^ 14)) := by
      rw [hidImpl]; ring
    have hlt : S.w d (lamInProof_63 D c / 2 * (c 1 ^ 6 * c 3 ^ 6 / (c 0 ^ 6 * c 2 ^ 6))) < X := by
      rw [e1, hspImpl]
      exact Valuation.map_sub_lt _ htBImpl (Valuation.map_add_lt _ (Valuation.map_add_lt _ ht1Impl hPdimT) detFinThree_13)
    rw [map_mul, hInsertNotMem, mul_one] at hlt
    have e2 : lamInProof_63 D c = 2 * (lamInProof_63 D c / 2) := by ring
    rw [e2, map_mul, algebraMapMapOfNatEq_5]
    exact mul_lt_mul_of_pos_left hlt (zero_lt_iff.mpr hw2Impl)

end lamLtAlgebraMap_2

theorem lamLtMul_3 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) {K F : Type} [Field K] [IsAlgClosed K] [CharZero K]
    [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (c : Fin 4 → F) (X : Γ)
    (hC : PrimrecSuccCondition_6 S c X)
    (arithmeticSubmoduleMatrix_87 : firstPairValuationRatio S.finsuppStrictBound c = 1 → PrimrecSuccCondition_6 S (existsFrameFlat c) X)
    (d : S.Dir) (hR : ToMultisetCondition D (S.w d) (S.δ d) c) (hZImpl : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ X ^ 2)
    (hN : maxNonnegativeNonnegative D (S.w d) (S.δ d) c ≤ S.finsuppStrictBound 2 * X)
    (hRLeA : firstPairValuationRatio (S.w d) c = 1 → maxNonnegative_3 D (S.w d) (S.δ d) (existsFrameFlat c) = maxNonnegative_3 D (S.w d) (S.δ d) c ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (existsFrameFlat c) = maxNonnegativeNonnegative D (S.w d) (S.δ d) c) :
    S.w d (lamInProof_63 D c) ≤ S.finsuppStrictBound 2 * X ∧ S.w d (lamInProof_67 D c) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) c < 1 → S.w d (lamInProof_63 D c) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 → S.w d (lamInProof_67 D c) < S.finsuppStrictBound 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hs : SubMatrixRelEqCases D c := hC.1
  have hX : X ≠ 0 := hC.2.1
  have hw2Impl := algebraMapMapOfNatEq_5 S d
  obtain ⟨-, -, hSingleIdentityDivisibility, hem⟩ := lamLtAlgebraMap_2.linearCombinationLeSupLe D (S.w d) (S.δ d) c hs hR
  have hna : ¬ firstPairValuationRatio (S.w d) (existsFrameFlat c) < 1 := by rw [hSingleIdentityDivisibility]; exact lt_irrefl 1
  by_cases algebraMapInProof_156 : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ (S.w d 2 * (firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ^ 2
  · obtain ⟨t1, t2, t3Impl⟩ := lamLtAlgebraMap_2.lamLtMul_4 D (S.w d) (S.δ d) c X hs
      (oneStrictBound_51 S d) hX hR hZImpl (by rw [hw2Impl]; exact hN) algebraMapInProof_156
    rw [hw2Impl] at t1 t2 t3Impl
    exact ⟨t1, t2, t3Impl, fun h => absurd h hna⟩
  · push_neg at algebraMapInProof_156
    have t2 := lamLtAlgebraMap_2.lamLeMul_3 arithmeticAllDegreesForm D S c X hC d hR hZImpl hN algebraMapInProof_156
    have t3Impl := fun h => lamLtAlgebraMap_2.lamLtMul_2 arithmeticAllDegreesForm D S c X hC d hR hZImpl hN algebraMapInProof_156 h
    refine ⟨?_, t2, t3Impl, fun h => absurd h hna⟩
    rcases lt_or_eq_of_le hem with h | h
    · exact le_of_lt (t3Impl h)
    · have hOneIdentityIdentity_2 := arithmeticSubmoduleMatrix_87 (oneIdentity_218 S d c h)
      obtain ⟨hLeSuccOfLeIdentity, hep⟩ := lamLtAlgebraMap_2.ltIrreflUnfoldEq D (S.w d) (S.δ d) c hs hR h
      obtain ⟨hz2, integerInProof_16⟩ := hRLeA h
      have hToListEqSublist : (S.w d 2 * (firstPairValuationRatio (S.w d) (existsFrameFlat c) * maxWronskianRatio D (S.w d) (existsFrameFlat c)) ^ 2) ^ 2 <
          maxNonnegative_3 D (S.w d) (S.δ d) (existsFrameFlat c) := by
        rw [hSingleIdentityDivisibility, hep, hz2, ← h]
        exact algebraMapInProof_156
      have := lamLtAlgebraMap_2.lamLeMul_3 arithmeticAllDegreesForm D S (existsFrameFlat c) X hOneIdentityIdentity_2 d hLeSuccOfLeIdentity
        (by rw [hz2]; exact hZImpl) (by rw [integerInProof_16]; exact hN) hToListEqSublist
      rwa [lamIdentity_91 D c hs.ne, Valuation.map_neg] at this

theorem oneIdentity_217 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D (existsFrameFlat c))
    (hR : ToMultisetCondition D (S.w d) (S.δ d) (existsFrameFlat c)) : firstPairValuationRatio S.finsuppStrictBound c = 1 := by
  obtain ⟨h2, -, -, -⟩ := lamLtAlgebraMap_2.linearCombinationLeSupLe D (S.w d) (S.δ d) (existsFrameFlat c) hs hR
  have h0 : S.finsuppStrictBound (c 0) = maxCoordinateValuation S.finsuppStrictBound c := by
    rw [← mapZeroValuationEq_3 S d, ← unfoldApplySupEqSupCompOfLinearEq S d, ← unfoldLeAntisymmEq_34]
    exact congrArg withZeroMap_8 h2
  have hNeInProof : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by
    rw [← h0]
    exact (Valuation.ne_zero_iff _).mpr (hs.ne 2)
  have hm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
    apply le_antisymm
    · exact max_le (Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 0))
        (Finset.le_sup (f := fun j => S.finsuppStrictBound (c j)) (Finset.mem_univ 1))
    · rw [← h0]; exact le_max_left _ _
  unfold firstPairValuationRatio
  rw [hm, div_self hNeInProof]

theorem lamLtAlgebraMap_2 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (heq : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8) :
    ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) := by
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hC := lamLtAlgebraMap_2.algebraMapInProof_134 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA
    hB hpos algebraMapInProof_156 hS0 heq
  intro d
  have aevalElim_16 : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q =>
    (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d q).1
  have hw2Impl := algebraMapMapOfNatEq_5 S d
  have hcd : ∀ s', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) →
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) ≤ X ^ 2 ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) ≤ S.finsuppStrictBound 2 * X := by
    intro s' h
    obtain ⟨hx2, hxNImpl, -⟩ := (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    refine ⟨by rw [← hx2]; exact ht.1.2.2.2 d, ?_⟩
    rw [← hxNImpl, ← hw2Impl]
    exact ht.2.2.2 d
  have hRLeA : ∀ s', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) →
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s')) = 1 →
      maxNonnegative_3 D (S.w d) (S.δ d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s'))) =
        maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) ∧
      maxNonnegativeNonnegative D (S.w d) (S.δ d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s'))) =
        maxNonnegativeNonnegative D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s')) := by
    intro s' h h1
    have hR' := (lamLtAlgebraMap_2.ltIrreflUnfoldEq D (S.w d) (S.δ d) _ (aevalElim_16 _) h h1).1
    rw [← bIdentityEq] at hR' ⊢
    obtain ⟨e1, e2, -⟩ := (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d (i, !s')).2 hR'
    obtain ⟨f1, f2, -⟩ := (maxNonnegative_6 pderivInProof_11 S a (algebraMap K F z) hz' hs d (i, s')).2 h
    exact ⟨e1.symm.trans f1, e2.symm.trans f2⟩
  have arithmeticSubmoduleMatrix_87 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = 1 →
      PrimrecSuccCondition_6 S (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) X := fun h1 =>
    lamLtAlgebraMap_2.charZeroCharZeroOfInjectiveAlgebra_46 arithmeticAllDegreesForm D S _ X hC h1
      (by rw [← bIdentityEq]; exact aevalElim_16 _)
  obtain ⟨s', hR'⟩ := ((hAnalyticAtLeMax K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
  have hNeInProof := (aevalElim_16 (i, s)).ne
  have heqs := (aevalElim_16 (i, s)).eq
  rcases Bool.eq_or_eq_not s' s with e | e
  · subst e
    obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := lamLtMul_3 arithmeticAllDegreesForm D S _ X hC arithmeticSubmoduleMatrix_87 d hR' (hcd _ hR').1
      (hcd _ hR').2 (hRLeA _ hR')
    exact ⟨xBound_22 S d _ X hNeInProof heqs t1 t2, t1, t2, t3Impl, univPiFinset⟩
  · subst e
    rw [bIdentityEq] at hR'
    have hDerivativeIdentity_8 := hcd _ (by rw [bIdentityEq]; exact hR')
    rw [bIdentityEq] at hDerivativeIdentity_8
    have h1 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = 1 :=
      oneIdentity_217 S d _ (by rw [← bIdentityEq]; exact aevalElim_16 _) hR'
    have hLeSuccOfLeIdentity := hRLeA (!s) (by rw [bIdentityEq]; exact hR')
    rw [bIdentityEq] at hLeSuccOfLeIdentity
    obtain ⟨t1, t2, t3Impl, univPiFinset⟩ := lamLtMul_3 arithmeticAllDegreesForm D S _ X (arithmeticSubmoduleMatrix_87 h1)
      (fun _ => by rw [bIdentity_32]; exact hC) d hR' hDerivativeIdentity_8.1 hDerivativeIdentity_8.2 hLeSuccOfLeIdentity
    rw [lamIdentity_114 D _ hNeInProof, Valuation.map_neg] at t1 t3Impl
    rw [lamIdentity_91 D _ hNeInProof, Valuation.map_neg] at t2 univPiFinset
    rw [bIdentity_32] at univPiFinset
    exact ⟨xBound_22 S d _ X hNeInProof heqs t2 t1, t2, t1, univPiFinset, t3Impl⟩

theorem primrecSuccIff_6 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    γ < γ' ↔ logLeNatAbs γ < logLeNatAbs γ' ∨ (logLeNatAbs γ = logLeNatAbs γ' ∧ primrecSucc γ' < primrecSucc γ) := by
  have e : γ < γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) < toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt]
  rw [e, Prod.Lex.toLex_lt_toLex]
  constructor
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩
  · rintro (h1 | ⟨h1, h2⟩)
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by omega⟩

theorem valueEqZero_1460 : logLeNatAbs (1 : Γ) = 0 := by
  simp [logLeNatAbs]
  rfl

theorem primrecSuccEqZero_64 : primrecSucc (1 : Γ) = 0 := by
  simp [primrecSucc]
  rfl

theorem primrecSuccIdentity_69 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) :
    primrecSucc (γ * γ') = primrecSucc γ + primrecSucc γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  have e : ∀ t : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (t : Γ) = -(ofLex (Multiplicative.toAdd t)).2 :=
    fun t => by simp [primrecSucc]
  rw [← WithZero.coe_mul, e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem bStrictBound_5 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) (g : F) {B : Γ} (hB : B ≠ 0) (hPrimrecSuccEqZero_14 : primrecSucc B = 0)
    (hle : ∀ d, S.w d g ≤ B) (d0 : S.Dir) (hlt : S.w d0 g < B) : S.finsuppStrictBound g < B := by
  by_contra hgeImpl
  push_neg at hgeImpl
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at hgeImpl
    exact hB (le_antisymm hgeImpl zero_le')
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : ∀ d, S.w d g ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hg
  rcases lt_trichotomy (logLeNatAbs B) (logLeNatAbs (S.finsuppStrictBound g)) with h1 | h1 | h1
  · have : B < S.w d0 g :=
      (primrecSuccIff_6 hB (hd d0)).mpr (Or.inl (by rw [S.size]; exact h1))
    exact absurd (hle d0) (not_le.mpr this)
  · have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => by
      have := (valuationIffComap (hd d) hB (by rw [S.size]; exact h1.symm)).mp (hle d)
      omega
    have h2 := primrecSuccEqZero_5 S g subgroupZMod_3 d0
    have heq : S.w d0 g = B :=
      finitePlaceMaximalIdealInjEq (hd d0) hB (by rw [S.size]; exact h1.symm) (by rw [h2, hPrimrecSuccEqZero_14])
    exact absurd heq (ne_of_lt hlt)
  · have : S.finsuppStrictBound g < B := (primrecSuccIff_6 h0 hB).mpr (Or.inl h1)
    exact absurd hgeImpl (not_le.mpr this)

theorem oneStrictBound_133 {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof p K F D) {g : F} (h : S.finsuppStrictBound g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    exact zero_lt_one
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rcases (primrecSuccIff_6 h0 one_ne_zero).mp h with h1 | ⟨-, h2⟩
  · exact (primrecSuccIff_6 hd one_ne_zero).mpr (Or.inl (by rw [S.size]; exact h1))
  · rw [S.hPrimrecSuccEqZero, primrecSuccEqZero_64] at h2
    exact absurd h2 (lt_irrefl 0)

theorem mapEqOfSubLtMapOneEq {F : Type} [Field F] (w : Valuation F Γ) {u v : F} (hvImpl : v ≠ 0)
    (h : w (u / v - 1) < 1) : w u = w v := by
  have h1 : w (u / v) = 1 := by
    have := w.map_eq_of_sub_lt (x := 1) (y := u / v) (by rwa [map_one])
    rwa [map_one] at this
  have e : u = u / v * v := by field_simp
  rw [e, map_mul, h1, one_mul]

theorem subLtOne_19 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {x : F}
    (h : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  push_neg at hx
  have haddImpl : ∀ A : F, 1 ≤ w A → w (A + 2) = w A := fun A hA =>
    w.map_add_eq_of_lt_left (lt_of_lt_of_le h2 hA)
  have hm : ∀ A B : F, 1 ≤ w A → 1 ≤ w B → 1 ≤ w (A * B) := fun A B hA hB => by
    rw [map_mul]
    exact one_le_mul hA hB
  have a1 : 1 ≤ w (x - 1 + 2) := by rw [haddImpl _ hx]; exact hx
  have a2 := hm _ _ hx a1
  have a3 : 1 ≤ w ((x - 1) * (x - 1 + 2) + 2) := by rw [haddImpl _ a2]; exact a2
  have a4Impl := hm _ _ a2 a3
  have ackBound_2 : 1 ≤ w ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by
    rw [haddImpl _ a4Impl]; exact a4Impl
  have ackBound_3 := hm _ _ a4Impl ackBound_2
  have e : x ^ 8 - 1 = (x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) *
      ((x - 1) * (x - 1 + 2) * ((x - 1) * (x - 1 + 2) + 2) + 2) := by ring
  rw [e] at h
  exact absurd h (not_lt.mpr ackBound_3)

theorem subLtOne_7 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) {u v : F}
    (hvImpl : v ≠ 0) (h : w (u ^ 8 - v ^ 8) < max (w u) (w v) ^ 8) : w (u / v - 1) < 1 := by
  rcases le_or_gt (w u) (w v) with huv | huv
  · rw [max_eq_right huv] at h
    apply subLtOne_19 w h2
    have e : (u / v) ^ 8 - 1 = (u ^ 8 - v ^ 8) / v ^ 8 := by field_simp
    have hp : 0 < w v ^ 8 := pow_pos (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hvImpl)) 8
    rw [e, map_div₀, map_pow, div_lt_one₀ hp]
    exact h
  · rw [max_eq_left huv.le] at h
    have e : w (u ^ 8 - v ^ 8) = w u ^ 8 := by
      rw [w.map_sub_eq_of_lt_left, map_pow]
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ huv zero_le' (by norm_num)
    rw [e] at h
    exact absurd h (lt_irrefl _)

theorem algebraMapLtOne_50 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x y : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1)
    (hy : ∃ κ : K, w (y - algebraMap K F κ) < 1) (hxl : w x ≤ 1) (uniformPoints_2 : w y ≤ 1) :
    ∃ κ : K, w (x * y - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  obtain ⟨l, hl⟩ := hy
  refine ⟨κ * l, ?_⟩
  have hL : w (algebraMap K F l) ≤ 1 := by
    have e : algebraMap K F l = y - (y - algebraMap K F l) := by ring
    rw [e]
    exact w.map_sub_le uniformPoints_2 hl.le
  have e : x * y - algebraMap K F (κ * l) =
      x * (y - algebraMap K F l) + algebraMap K F l * (x - algebraMap K F κ) := by
    rw [map_mul]
    ring
  rw [e]
  apply w.map_add_lt
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hxl) hl
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le' hL) hk

theorem algebraMapLtOne_38 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) {x : F} (hx : ∃ κ : K, w (x - algebraMap K F κ) < 1) (h1 : w x = 1) :
    ∃ κ : K, w (x⁻¹ - algebraMap K F κ) < 1 := by
  obtain ⟨κ, hk⟩ := hx
  have hK : w (algebraMap K F κ) = 1 := by
    have := w.map_eq_of_sub_lt (x := x) (y := algebraMap K F κ)
      (by rw [w.map_sub_swap, h1]; exact hk)
    rwa [h1] at this
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at h1
    exact zero_ne_one h1
  have hk0Impl : algebraMap K F κ ≠ 0 := by
    intro h
    rw [h, map_zero] at hK
    exact zero_ne_one hK
  refine ⟨κ⁻¹, ?_⟩
  have e : x⁻¹ - algebraMap K F κ⁻¹ =
      (algebraMap K F κ - x) * x⁻¹ * (algebraMap K F κ)⁻¹ := by
    rw [map_inv₀]
    field_simp
  rw [e, map_mul, map_mul, map_inv₀, map_inv₀, h1, hK, inv_one, mul_one, mul_one,
    w.map_sub_swap]
  exact hk

theorem maxIdentity_143 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem algebraMapLtOne_52 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (h3 : w (c 3) = maxCoordinateValuation w c)
    (hR : ∀ j, ∃ κ : K, w (c j / c 3 - algebraMap K F κ) < 1) :
    ∀ i j, w (c i) = maxCoordinateValuation w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1 := by
  have hn : maxCoordinateValuation w c ≠ 0 := by
    rw [← h3]
    exact (Valuation.ne_zero_iff _).mpr (hNeInProof 3)
  have hle : ∀ j, w (c j / c 3) ≤ 1 := fun j => by
    rw [map_div₀, h3, div_le_one₀ (zero_lt_iff.mpr hn)]
    exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ j)
  intro i j hi
  have hi1 : w (c i / c 3) = 1 := by rw [map_div₀, hi, h3, div_self hn]
  have e : c j / c i = c j / c 3 * (c i / c 3)⁻¹ := by
    have := hNeInProof i
    have := hNeInProof 3
    field_simp
  rw [e]
  apply algebraMapLtOne_50 w (hR j) (algebraMapLtOne_38 w (hR i) hi1) (hle j)
  rw [map_inv₀, hi1, inv_one]

theorem algebraMapLtOne_55 {K F : Type} [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (a c : Fin 4 → F)
    (hac : ∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧ a k = algebraMap K F u * c k')
    (hca : ∀ k', ∃ k, w (c k') = w (a k))
    (hc : ∀ i j, w (c i) = maxCoordinateValuation w c → ∃ κ : K, w (c j / c i - algebraMap K F κ) < 1) :
    ∀ i j, w (a i) = maxCoordinateValuation w a → ∃ κ : K, w (a j / a i - algebraMap K F κ) < 1 := by
  intro i j hi
  obtain ⟨i', u, hu, condInr⟩ := hac i
  obtain ⟨j', u', hu', argInProof⟩ := hac j
  have hci : w (c i') = w (a i) := by rw [condInr, map_mul, hu, one_mul]
  have htop : w (c i') = maxCoordinateValuation w c := by
    apply le_antisymm (Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ i'))
    apply Finset.sup_le
    intro k _
    obtain ⟨mvPolynomialInProof, hk0Impl⟩ := hca k
    show w (c k) ≤ w (c i')
    rw [hk0Impl, hci, hi]
    exact Finset.le_sup (f := fun k => w (a k)) (Finset.mem_univ mvPolynomialInProof)
  obtain ⟨κ, hk⟩ := hc i' j' htop
  refine ⟨u' / u * κ, ?_⟩
  have e : a j / a i - algebraMap K F (u' / u * κ) =
      algebraMap K F (u' / u) * (c j' / c i' - algebraMap K F κ) := by
    rw [condInr, argInProof, map_mul, map_div₀]
    ring
  rw [e, map_mul, map_div₀ (algebraMap K F), map_div₀ w, hu, hu', div_one, one_mul]
  exact hk

theorem algebraMapIdentity_543 {K F : Type} [Field K] [Field F] [Algebra K F]
    (w : Valuation F Γ) (a : Fin 4 → F) (z : K) (hz : w (algebraMap K F z) = 1) (hz0Impl : z ≠ 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ (k' : Fin 4) (u : K), w (algebraMap K F u) = 1 ∧
      a k = algebraMap K F u * subMemSubmodule a (algebraMap K F z) q k') ∧
    ∀ k', ∃ k, w (subMemSubmodule a (algebraMap K F z) q k') = w (a k) := by
  have h1 : w (algebraMap K F 1) = 1 := by simp
  have hi : w (algebraMap K F z⁻¹) = 1 := by rw [map_inv₀, map_inv₀, hz, inv_one]
  have hValueNonneg_2 : algebraMap K F z ≠ 0 := (map_ne_zero _).mpr hz0Impl
  obtain ⟨i, s⟩ := q
  constructor
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨1, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨2, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨3, 1, h1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]; done)
      | (refine ⟨1, z⁻¹, hi, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hValueNonneg_2]; done)
      | (refine ⟨3, z⁻¹, hi, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hValueNonneg_2]; done)
  · intro k
    fin_cases i <;> cases s <;> fin_cases k <;>
      first
      | (refine ⟨0, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)
      | (refine ⟨1, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)
      | (refine ⟨2, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)
      | (refine ⟨3, ?_⟩; simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, hz]; done)

theorem lamEqMul_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hc : SubMatrixRelEqCases D c) (h2 : (2 : F) ≠ 0) :
    lamInProof_67 D c - lamInProof_63 D c = 2 * essFiniteTypeEqTrdeg D c := by
  have h0 := hc.ne 0
  have h1 := hc.ne 1
  have h3 := hc.ne 3
  have h8Impl : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 * 2 * 2 by norm_num]
    exact mul_ne_zero (mul_ne_zero h2 h2) h2
  have hE : c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8 = 0 := by rw [hc.eq]; ring
  have hS : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) = 0 := by
    have h := congrArg D hc.eq
    simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, Nat.reduceSub,
      Nat.cast_ofNat] at h
    apply mul_left_cancel₀ h8Impl
    linear_combination h
  have key : lamInProof_67 D c - lamInProof_63 D c - 2 * essFiniteTypeEqTrdeg D c =
      lam D c / (c 1 ^ 4 * c 3 ^ 5) * (D (c 3) * (c 0 ^ 8 + c 3 ^ 8 - c 1 ^ 8 - c 2 ^ 8) -
        c 3 * (c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) - c 1 ^ 7 * D (c 1) -
          c 2 ^ 7 * D (c 2))) := by
    have h2' := hc.ne 2
    unfold lamInProof_67 lamInProof_63 essFiniteTypeEqTrdeg eighthPowerDifference lam coordinateWronskian
    field_simp
    ring
  rw [hE, hS] at key
  linear_combination key

theorem notAlgebraMapSmall (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X)) :
    ¬ MatrixAlgCondition S a := by
  set c := subMemSubmodule a (algebraMap K F z) (i, s) with hc
  have hw2Impl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have hZBound_5 : algebraMap K F z ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hscImpl : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ hw2Impl S.subgroupEquivIdentity hZBound_5 hs (i, s)).1
  have hNeInProof := hscImpl.ne
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).mpr two_ne_zero
  have hz0Impl : z ≠ 0 := by
    rintro rfl
    norm_num at hz
  have hζ1 : S.finsuppStrictBound (algebraMap K F z) = 1 := by
    have h8Impl : S.finsuppStrictBound (algebraMap K F z) ^ 8 = 1 := by
      rw [← map_pow, hZBound_5, Valuation.map_neg, map_one]
    rcases lt_trichotomy (S.finsuppStrictBound (algebraMap K F z)) 1 with h | h | h
    · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le' h (by norm_num)))
    · exact h
    · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))
  suffices hP : ∀ i j, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c →
      ∃ κ : K, S.finsuppStrictBound (c j / c i - algebraMap K F κ) < 1 by
    obtain ⟨hac, hca⟩ := algebraMapIdentity_543 S.finsuppStrictBound a z hζ1 hz0Impl (i, s)
    have hPa := algebraMapLtOne_55 S.finsuppStrictBound a c hac hca hP
    rintro ⟨i0, j0Impl, hi0Impl, hno⟩
    obtain ⟨κ, hk⟩ := hPa i0 j0Impl hi0Impl
    exact hno κ hk
  have hvImpl : ∀ k, S.finsuppStrictBound (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff _).mpr (hNeInProof k)
  have hnA := maxIdentity_143 S.finsuppStrictBound c
  have hnpos : 0 < maxCoordinateValuation S.finsuppStrictBound c := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.mpr (hvImpl 3)) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := ne_of_gt hnpos
  have heq : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hscImpl.eq
  have hb01 : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) ≤ max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := by
    apply S.finsuppStrictBound.map_sub_le <;> rw [map_pow] <;>
      exact pow_le_pow_left₀ zero_le' (by simp) 8
  by_cases hem : firstPairValuationRatio S.finsuppStrictBound c < 1
  · have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c := (div_lt_one₀ hnpos).mp hem
    have h23 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
      rw [hnA] at h01Impl ⊢
      rcases le_total (max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1))) (max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3))) with
        h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at h01Impl
        exact absurd h01Impl (lt_irrefl _)
    have hValuationIdentity_22 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) ^ 8 := by
      rw [heq, h23]
      exact lt_of_le_of_lt hb01 (pow_lt_pow_left₀ h01Impl zero_le' (by norm_num))
    have hPowEqPowLePowRight_72 := subLtOne_7 S.finsuppStrictBound hw2Impl (hNeInProof 3) hValuationIdentity_22
    have hSymbol_51 := mapEqOfSubLtMapOneEq S.finsuppStrictBound (hNeInProof 3) hPowEqPowLePowRight_72
    have h3 : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h23, hSymbol_51, max_self]
    apply algebraMapLtOne_52 S.finsuppStrictBound c hNeInProof h3
    intro j
    fin_cases j
    · refine ⟨0, ?_⟩
      show S.finsuppStrictBound (c 0 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_left _ _) h01Impl
    · refine ⟨0, ?_⟩
      show S.finsuppStrictBound (c 1 / c 3 - algebraMap K F 0) < 1
      rw [map_zero, sub_zero, map_div₀, h3, div_lt_one₀ hnpos]
      exact lt_of_le_of_lt (le_max_right _ _) h01Impl
    · refine ⟨1, ?_⟩
      show S.finsuppStrictBound (c 2 / c 3 - algebraMap K F 1) < 1
      rw [map_one]
      exact hPowEqPowLePowRight_72
    · refine ⟨1, ?_⟩
      show S.finsuppStrictBound (c 3 / c 3 - algebraMap K F 1) < 1
      rw [div_self (hNeInProof 3), map_one, sub_self, map_zero]
      exact zero_lt_one
  · have hR' := hR
    unfold ToMultisetCondition at hR'
    rw [if_neg hem] at hR'
    obtain ⟨hEps, hnb, -, -⟩ := hR'
    have h01Impl : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
      have hle : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ≤ maxCoordinateValuation S.finsuppStrictBound c := by
        rw [hnA]
        exact le_max_left _ _
      exact le_antisymm hle (not_lt.mp fun h => hem ((div_lt_one₀ hnpos).mpr h))
    have hA : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat c) = maxCoordinateValuation S.finsuppStrictBound c := by
      rw [maxIdentity_143, maxIdentity_143]
      exact max_comm _ _
    have h23 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
      unfold firstPairValuationRatio at hEps
      rw [hA, div_eq_one_iff_eq hn0Impl] at hEps
      exact hEps
    have hb : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      unfold eighthPowerGapRatio eighthPowerDifference at hnb
      rwa [div_lt_one₀ (pow_pos hnpos 8)] at hnb
    have hIooIdentity_2 := subLtOne_7 S.finsuppStrictBound hw2Impl (hNeInProof 1) (by rw [h01Impl]; exact hb)
    have hPowEqPowLePowRight_72 := subLtOne_7 S.finsuppStrictBound hw2Impl (hNeInProof 3) (by rw [h23, heq]; exact hb)
    have hRpowLeOneOfOneLeOfNonposIdentity := mapEqOfSubLtMapOneEq S.finsuppStrictBound (hNeInProof 1) hIooIdentity_2
    have hSymbol_51 := mapEqOfSubLtMapOneEq S.finsuppStrictBound (hNeInProof 3) hPowEqPowLePowRight_72
    have h1 : S.finsuppStrictBound (c 1) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h01Impl, hRpowLeOneOfOneLeOfNonposIdentity, max_self]
    have h3 : S.finsuppStrictBound (c 3) = maxCoordinateValuation S.finsuppStrictBound c := by rw [← h23, hSymbol_51, max_self]
    have hg1 : S.finsuppStrictBound (c 1 / c 3) = 1 := by rw [map_div₀, h1, h3, div_self hn0Impl]
    by_cases hred : ∃ κ : K, S.finsuppStrictBound (c 1 / c 3 - algebraMap K F κ) < 1
    · apply algebraMapLtOne_52 S.finsuppStrictBound c hNeInProof h3
      intro j
      fin_cases j
      · show ∃ κ : K, S.finsuppStrictBound (c 0 / c 3 - algebraMap K F κ) < 1
        have e : c 0 / c 3 = c 0 / c 1 * (c 1 / c 3) := by
          have := hNeInProof 1
          have := hNeInProof 3
          field_simp
        rw [e]
        refine algebraMapLtOne_50 S.finsuppStrictBound ⟨1, by rw [map_one]; exact hIooIdentity_2⟩ hred ?_ hg1.le
        rw [map_div₀, hRpowLeOneOfOneLeOfNonposIdentity, div_self (hvImpl 1)]
      · exact hred
      · refine ⟨1, ?_⟩
        show S.finsuppStrictBound (c 2 / c 3 - algebraMap K F 1) < 1
        rw [map_one]
        exact hPowEqPowLePowRight_72
      · refine ⟨1, ?_⟩
        show S.finsuppStrictBound (c 3 / c 3 - algebraMap K F 1) < 1
        rw [div_self (hNeInProof 3), map_one, sub_self, map_zero]
        exact zero_lt_one
    · exfalso
      have primeCondition_25 : ¬ ∃ κ : K, S.finsuppStrictBound (c 3 / c 1 - algebraMap K F κ) < 1 := by
        intro h
        apply hred
        have := algebraMapLtOne_38 S.finsuppStrictBound h (by rw [map_div₀, h1, h3, div_self hn0Impl])
        rwa [inv_div] at this
      obtain ⟨d1, hd1Impl⟩ : ∃ d, 1 < S.w d (c 1 / c 3) := by
        by_contra hn
        push_neg at hn
        exact hred (S.regular _ hn)
      obtain ⟨d2, hd2Impl⟩ : ∃ d, 1 < S.w d (c 3 / c 1) := by
        by_contra hn
        push_neg at hn
        exact primeCondition_25 (S.regular _ hn)
      have hpos : ∀ d k, 0 < S.w d (c k) := fun d k =>
        zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof k))
      have symbolInProof_5 : ∀ d, S.w d (c 0) = S.w d (c 1) := fun d =>
        mapEqOfSubLtMapOneEq (S.w d) (hNeInProof 1) (oneStrictBound_133 S hIooIdentity_2 d)
      have symbolInProof_8 : ∀ d, S.w d (c 2) = S.w d (c 3) := fun d =>
        mapEqOfSubLtMapOneEq (S.w d) (hNeInProof 3) (oneStrictBound_133 S hPowEqPowLePowRight_72 d)
      have l1 : S.w d1 (c 3) < S.w d1 (c 1) := by
        rwa [map_div₀, one_lt_div₀ (hpos d1 3)] at hd1Impl
      have l2Impl : S.w d2 (c 1) < S.w d2 (c 3) := by
        rwa [map_div₀, one_lt_div₀ (hpos d2 1)] at hd2Impl
      have hByIdentity_250 : firstPairValuationRatio (S.w d2) c < 1 := by
        have hle3 : S.w d2 (c 3) ≤ maxCoordinateValuation (S.w d2) c :=
          Finset.le_sup (f := fun k => S.w d2 (c k)) (Finset.mem_univ 3)
        unfold firstPairValuationRatio
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d2 3) hle3), symbolInProof_5, max_self]
        exact lt_of_lt_of_le l2Impl hle3
      have hValuationIdentity_30 : firstPairValuationRatio (S.w d1) (existsFrameFlat c) < 1 := by
        have hle1 : S.w d1 (c 1) ≤ maxCoordinateValuation (S.w d1) (existsFrameFlat c) :=
          Finset.le_sup (f := fun k => S.w d1 (existsFrameFlat c k)) (Finset.mem_univ 3)
        unfold firstPairValuationRatio
        rw [div_lt_one₀ (lt_of_lt_of_le (hpos d1 1) hle1)]
        show max (S.w d1 (c 2)) (S.w d1 (c 3)) < maxCoordinateValuation (S.w d1) (existsFrameFlat c)
        rw [symbolInProof_8, max_self]
        exact lt_of_lt_of_le l1 hle1
      have hB : S.finsuppStrictBound 2 * X ≠ 0 := mul_ne_zero ((Valuation.ne_zero_iff _).mpr memComplSingletonIff) ht.1.1
      have hPrimrecSuccEqZero_14 : primrecSucc (S.finsuppStrictBound 2 * X) = 0 := by
        rw [primrecSuccIdentity_69 ((Valuation.ne_zero_iff _).mpr memComplSingletonIff) ht.1.1, S.hPrimrecSuccEqZero, ht.1.2.1]
        rfl
      have hAddCommIdentity := bStrictBound_5 S (lamInProof_63 D c) hB hPrimrecSuccEqZero_14 (fun d => (hreg d).2.1) d2
        ((hreg d2).2.2.2.1 hByIdentity_250)
      have hDimEqAdd_2 := bStrictBound_5 S (lamInProof_67 D c) hB hPrimrecSuccEqZero_14 (fun d => (hreg d).2.2.1) d1
        ((hreg d1).2.2.2.2 hValuationIdentity_30)
      have hlt : S.finsuppStrictBound (2 * essFiniteTypeEqTrdeg D c) < S.finsuppStrictBound 2 * X := by
        rw [← lamEqMul_6 D c hscImpl memComplSingletonIff]
        exact S.finsuppStrictBound.map_sub_lt hDimEqAdd_2 hAddCommIdentity
      rw [map_mul, hS0] at hlt
      exact lt_irrefl _ hlt

def withZeroMap_5 : Γ →*₀ Γ :=
  WithZero.map' (AddMonoidHom.toMultiplicative
    { toFun := fun x => toLex ((ofLex x).1, (0 : ℤ))
      map_zero' := rfl
      map_add' := fun _ _ => rfl })

theorem monotoneInProof_78 : Monotone withZeroMap_5 := by
  apply WithZero.map'_mono
  intro x y h
  rw [AddMonoidHom.toMultiplicative_apply_apply, AddMonoidHom.toMultiplicative_apply_apply,
    Multiplicative.ofAdd_le]
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  show toLex (_, (0 : ℤ)) ≤ toLex (_, (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le h1 with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_refl _⟩

theorem multiplicativeIdentity_42 {γ : Γ} (h : γ ≠ 0) :
    withZeroMap_5 γ =
      ((Multiplicative.ofAdd (toLex (logLeNatAbs γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  conv_lhs => rw [xEqHahnSeries h]
  unfold withZeroMap_5
  rw [WithZero.map'_coe, AddMonoidHom.toMultiplicative_apply_apply]
  rfl

theorem mapZeroConvRhsEq_2 {γ : Γ} (h : primrecSucc γ = 0) : withZeroMap_5 γ = γ := by
  by_cases h0 : γ = 0
  · rw [h0, map_zero]
  rw [multiplicativeIdentity_42 h0]
  conv_rhs => rw [xEqHahnSeries h0, h, neg_zero]

theorem mapZeroValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) :
    withZeroMap_5 (S.w d g) = S.finsuppStrictBound g := by
  by_cases hg : g = 0
  · rw [hg, map_zero, map_zero, map_zero]
  have h1 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  rw [multiplicativeIdentity_42 h1, S.size d g]
  conv_rhs => rw [xEqHahnSeries h0, S.hPrimrecSuccEqZero g, neg_zero]

theorem unfoldApplySupEqSupCompOfLinearEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_5 (maxCoordinateValuation (S.w d) b) = maxCoordinateValuation S.finsuppStrictBound b := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_78 (map_zero _)]
  simp only [Function.comp_def, mapZeroValuationEq]

theorem unfoldMapDivEq_3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_5 (eighthPowerGapRatio (S.w d) b) = eighthPowerGapRatio S.finsuppStrictBound b := by
  unfold eighthPowerGapRatio
  rw [map_div₀, map_pow, mapZeroValuationEq, unfoldApplySupEqSupCompOfLinearEq_2]

theorem unfoldMapDivEq_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) :
    withZeroMap_5 (smallerPairValuationRatio (S.w d) b) = smallerPairValuationRatio S.finsuppStrictBound b := by
  unfold smallerPairValuationRatio
  rw [map_div₀, monotoneInProof_78.map_min, monotoneInProof_78.map_max,
    monotoneInProof_78.map_max, mapZeroValuationEq, mapZeroValuationEq, mapZeroValuationEq,
    mapZeroValuationEq, unfoldApplySupEqSupCompOfLinearEq_2]

theorem subEqEquivPerm_8 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (h1 : b 1 ≠ 0) (h3 : b 3 ≠ 0)
    (hb : eighthPowerDifference b ≠ 0) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ' b - equivPermLam_2 D δ b =
      essFiniteTypeEqTrdeg D b * ((δ' (eighthPowerDifference b / b 3 ^ 8) - δ (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8)) /
        (eighthPowerDifference b / b 3 ^ 8)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8))) := by
  unfold equivPermLam_2 symbol essFiniteTypeEqTrdeg lam coordinateWronskian
  rw [Derivation.leibniz_div D (b 1) (b 3)]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem unfoldLamEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8)
    (s : Bool) : essFiniteTypeEqTrdeg D (resultantIffRoots s b) = essFiniteTypeEqTrdeg D b := by
  cases s
  · simp [resultantIffRoots]
  · show essFiniteTypeEqTrdeg D (existsFrameFlat b) = essFiniteTypeEqTrdeg D b
    unfold essFiniteTypeEqTrdeg lam eighthPowerDifference coordinateWronskian existsFrameFlat
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have e : b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8 := by linear_combination (-1 : F) * hb
    rw [e]
    ring

theorem xIdentity_135 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) (b : Fin 4 → F) (X : Γ)
    (aevalElim_16 : SubMatrixRelEqCases D b) (ofMulPow_2 : (2 : F) ≠ 0) (evalIdentity_27 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D b) = X)
    (hT : S.finsuppStrictBound 2 * S.finsuppStrictBound (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) *
      (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8))) < X)
    (hX : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b) = X) : S.finsuppStrictBound (equivPermLam_2 D S.δ0 b) = X := by
  obtain ⟨φ, hφ⟩ := S.compat d
  have hbe : eighthPowerDifference b ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  have hd := subEqEquivPerm_8 D S.δ0 (S.δ d) φ b (aevalElim_16.ne 1) (aevalElim_16.ne 3) hbe ofMulPow_2
  have hClosedBallMembership : 0 < X := lt_of_le_of_lt zero_le hT
  have hg : S.finsuppStrictBound (eighthPowerDifference b / b 3 ^ 8) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero hbe (pow_ne_zero _ (aevalElim_16.ne 3)))
  have hh : S.finsuppStrictBound (b 1 / b 3) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (div_ne_zero (aevalElim_16.ne 1) (aevalElim_16.ne 3))
  have e1 := div_le_of_le_mul₀ zero_le zero_le (hφ (eighthPowerDifference b / b 3 ^ 8))
  have e2 := div_le_of_le_mul₀ zero_le zero_le (hφ (b 1 / b 3))
  simp only [Nat.cast_ofNat] at e1 e2
  have t1 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D b * ((S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) -
      φ * D (eighthPowerDifference b / b 3 ^ 8)) / (eighthPowerDifference b / b 3 ^ 8))) < X := by
    rw [map_mul, map_div₀, evalIdentity_27]
    calc X * (S.finsuppStrictBound (S.δ d (eighthPowerDifference b / b 3 ^ 8) - S.δ0 (eighthPowerDifference b / b 3 ^ 8) - φ * D (eighthPowerDifference b / b 3 ^ 8)) /
          S.finsuppStrictBound (eighthPowerDifference b / b 3 ^ 8)) ≤ X * S.finsuppStrictBound 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hClosedBallMembership S.small
  have t2 : S.finsuppStrictBound ((S.δ d (b 1 / b 3) - S.δ0 (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
      (eighthPowerDifference b * lam D b / (2 * b 1 ^ 4 * b 3 ^ 4) * (D (eighthPowerDifference b / b 3 ^ 8) / (eighthPowerDifference b / b 3 ^ 8)))) < X := by
    rw [map_mul, map_div₀]
    refine lt_of_le_of_lt ?_ hT
    gcongr
  have hdiff : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) < X := by
    rw [hd]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt t1 t2)
  have := S.finsuppStrictBound.map_sub_eq_of_lt_left (x := equivPermLam_2 D (S.δ d) b)
    (y := equivPermLam_2 D (S.δ d) b - equivPermLam_2 D S.δ0 b) (by rw [hX]; exact hdiff)
  rwa [sub_sub_cancel, hX] at this

namespace fullAlgebraMap

theorem maxIdentity_241 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp [le_max_iff]
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_) <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)

theorem powEqMax_2 {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w x ≠ w y) : w (x ^ 8 - y ^ 8) = max (w x) (w y) ^ 8 := by
  rcases lt_or_gt_of_ne h with h | h
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, max_eq_right h.le]
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, max_eq_left h.le]

theorem maxIdentityValuationEq {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hB : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) (hR : ToMultisetCondition D w δ c) :
    w (c 0) = w (c 1) ∧ w (c 3) = maxCoordinateValuation w c := by
  have hnA := maxIdentity_241 w c
  have h0 : w (c 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
  have hle0 : w (c 0) ≤ maxCoordinateValuation w c := by rw [hnA]; exact le_max_of_le_left (le_max_left _ _)
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation w c ≠ 0 := (lt_of_lt_of_le (zero_lt_iff.mpr h0) hle0).ne'
  have hM : max (w (c 0)) (w (c 1)) ≤ maxCoordinateValuation w c := by rw [hnA]; exact le_max_left _ _
  have hbe : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    by_contra hc
    replace hc := not_lt.mp hc
    refine absurd hB (not_lt.mpr ?_)
    simp only [eighthPowerGapRatio, firstPairValuationRatio, div_eq_mul_inv, mul_pow, inv_pow]
    exact mul_le_mul_left hc _
  have hEquivPermIdentity_4 : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 :=
    lt_of_lt_of_le hbe (pow_le_pow_left' hM 8)
  have epsInProof_12 : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by
    unfold eighthPowerDifference; linear_combination hs.eq
  refine ⟨?_, ?_⟩
  · by_contra h
    have := powEqMax_2 w (c 0) (c 1) h
    rw [← eighthPowerDifference] at this
    exact absurd hbe (by rw [this]; exact lt_irrefl _)
  ·
    have h23 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
      unfold ToMultisetCondition at hR
      split_ifs at hR with hem
      · have hlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
          by_contra hc
          replace hc := not_lt.mp hc
          refine absurd hem (not_lt.mpr ?_)
          unfold firstPairValuationRatio
          rw [← div_self hLtOfLtOfLeDistinct_2]
          simp only [div_eq_mul_inv]
          exact mul_le_mul_left hc _
        rw [hnA] at hlt ⊢
        rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
        · rw [max_eq_right h]
        · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
      · have hx := hR.1
        have valuationCondition_95 : maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
          rw [maxIdentity_241, hnA]; simp [existsFrameFlat, max_comm]
        unfold firstPairValuationRatio at hx
        rw [valuationCondition_95, div_eq_one_iff_eq hLtOfLtOfLeDistinct_2] at hx
        simpa [existsFrameFlat] using hx
    by_contra h3
    have hLtOfLeOfNeIdentity_4 : w (c 3) < maxCoordinateValuation w c := lt_of_le_of_ne (h23 ▸ le_max_right _ _) h3
    have h2 : w (c 2) = maxCoordinateValuation w c := by
      rcases le_total (w (c 2)) (w (c 3)) with h | h
      · rw [max_eq_right h] at h23; exact absurd h23 h3
      · rwa [max_eq_left h] at h23
    have hNeInProof : w (c 2) ≠ w (c 3) := by rw [h2]; exact hLtOfLeOfNeIdentity_4.ne'
    have := powEqMax_2 w (c 2) (c 3) hNeInProof
    rw [← epsInProof_12, h23] at this
    exact absurd hEquivPermIdentity_4 (by rw [this]; exact lt_irrefl _)

theorem equivPermEqPow_10 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (ofMulPow_2 : (2 : F) ≠ 0) :
    2 * (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) =
      8 * (c 1 / c 3) * (coordinateWronskian D c 1 0 / c 3 ^ 2) * (coordinateWronskian D c 3 1 / c 3 ^ 2) * (c 0 / c 1) ^ 7 +
        2 ^ 4 * essFiniteTypeEqTrdeg D c := by
  have h0 := hs.ne 0
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  rw [Derivation.leibniz_div D (eighthPowerDifference c) (c 3 ^ 8)]
  unfold essFiniteTypeEqTrdeg lam coordinateWronskian eighthPowerDifference at *
  simp only [map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem equivPermLtX {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (X : Γ) (hs : SubMatrixRelEqCases D c)
    (h2 : w 2 < 1) (hA : (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 < X ^ 2) (h01Impl : w (c 0) = w (c 1))
    (h3 : w (c 3) = maxCoordinateValuation w c) (evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = X) :
    w 2 * w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) < X := by
  have hClosedBallMembership : 0 < X := by
    have h := lt_of_le_of_lt zero_le hA
    exact zero_lt_iff.mpr (fun h0 => by simp [h0] at h)
  by_cases ofMulPow_2 : (2 : F) = 0
  · rw [ofMulPow_2, map_zero, zero_mul]
    exact hClosedBallMembership
  have hNeInProof : pairedWronskianRatio D w c * maxWronskianRatio D w c < X := by
    by_contra hc
    exact absurd hA (not_lt.mpr (pow_le_pow_left' (not_lt.mp hc) 2))
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 3)
  have hLogEqBy_13 : w (c 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 1)
  rw [← map_mul, equivPermEqPow_10 D c hs ofMulPow_2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · refine lt_of_le_of_lt ?_ hNeInProof
    have e8 : w 8 ≤ 1 := by
      rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]
      exact pow_le_one' h2.le 3
    have hAddEqValuation : w (c 1 / c 3) ≤ 1 := by
      rw [map_div₀]
      refine (div_le_one₀ (zero_lt_iff.mpr hN)).mpr ?_
      rw [h3]
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ 1)
    have hPowIdentity_844 : w (c 0 / c 1) ^ 7 = 1 := by
      rw [map_div₀, h01Impl, div_self hLogEqBy_13, one_pow]
    have subNeZero : w (coordinateWronskian D c 1 0 / c 3 ^ 2) ≤ pairedWronskianRatio D w c := by
      unfold pairedWronskianRatio
      rw [map_div₀, map_pow, h3, show coordinateWronskian D c 1 0 = -coordinateWronskian D c 0 1 by unfold coordinateWronskian; ring,
        Valuation.map_neg]
      simp only [div_eq_mul_inv]
      exact mul_le_mul' (le_max_left _ _) le_rfl
    have hPowEqZpowNeg : w (coordinateWronskian D c 3 1 / c 3 ^ 2) ≤ maxWronskianRatio D w c := by
      unfold maxWronskianRatio
      rw [map_div₀, map_pow, h3]
      simp only [div_eq_mul_inv]
      exact mul_le_mul'
        (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
          (Finset.mem_univ ((3 : Fin 4), (1 : Fin 4)))) le_rfl
    rw [map_mul, map_pow, hPowIdentity_844, mul_one, map_mul, map_mul, map_mul]
    calc w 8 * w (c 1 / c 3) * w (coordinateWronskian D c 1 0 / c 3 ^ 2) * w (coordinateWronskian D c 3 1 / c 3 ^ 2)
        ≤ 1 * 1 * pairedWronskianRatio D w c * maxWronskianRatio D w c := mul_le_mul' (mul_le_mul' (mul_le_mul' e8 hAddEqValuation) subNeZero) hPowEqZpowNeg
      _ = pairedWronskianRatio D w c * maxWronskianRatio D w c := by rw [one_mul, one_mul]
  · rw [map_mul, evalIdentity_27, map_pow]
    exact mul_lt_of_lt_one_left hClosedBallMembership (pow_lt_one' h2 (by norm_num))

theorem mulBoundInProof_417 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (u v : F) (hu : u ≠ 0) (hvImpl : v ≠ 0) :
    w (δ (u * v) / (u * v) - δ u / u - δ v / v) ≤ w 2 := by
  have h := hap.mul u v
  simp only [Nat.cast_ofNat] at h
  have e : δ (u * v) / (u * v) - δ u / u - δ v / v =
      (δ (u * v) - u * δ v - v * δ u) / (u * v) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul]
  exact div_le_of_le_mul₀ zero_le zero_le h

theorem mulBoundOneNeZeroLe {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ 1) ≤ w 2 := by
  have h := mulBoundInProof_417 w δ hap 1 1 one_ne_zero one_ne_zero
  have e : δ (1 * 1) / (1 * 1) - δ 1 / 1 - δ 1 / 1 = -δ 1 := by
    simp only [mul_one, div_one, sub_self, zero_sub]
  rwa [e, Valuation.map_neg] at h

theorem powBoundInProof_967 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (y : F) (hy : y ≠ 0) (n : ℕ) :
    w (δ (y ^ n) / y ^ n - n * (δ y / y)) ≤ w 2 := by
  induction n with
  | zero => simpa using mulBoundOneNeZeroLe w δ hap
  | succ n ih =>
    have h := mulBoundInProof_417 w δ hap (y ^ n) y (pow_ne_zero _ hy) hy
    have e : δ (y ^ (n + 1)) / y ^ (n + 1) - ((n + 1 : ℕ) : F) * (δ y / y) =
        (δ (y ^ n * y) / (y ^ n * y) - δ (y ^ n) / y ^ n - δ y / y) +
          (δ (y ^ n) / y ^ n - n * (δ y / y)) := by
      rw [← pow_succ]
      push_cast
      ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le h ih)

theorem powLeAdd_41 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y)) ≤ w 2 ∧
      w (δ y⁻¹ / y⁻¹ + δ y / y) ≤ w 2 := by
  constructor
  · have h1 := mulBoundInProof_417 w δ hap (x / y ^ 8) (y ^ 8)
      (div_ne_zero hx (pow_ne_zero _ hy)) (pow_ne_zero _ hy)
    have h2 := powBoundInProof_967 w δ hap y hy 8
    rw [div_mul_cancel₀ x (pow_ne_zero 8 hy)] at h1
    have e : δ (x / y ^ 8) / (x / y ^ 8) - δ x / x + 8 * (δ y / y) =
        -(δ x / x - δ (x / y ^ 8) / (x / y ^ 8) - δ (y ^ 8) / y ^ 8) -
          (δ (y ^ 8) / y ^ 8 - ((8 : ℕ) : F) * (δ y / y)) := by
      push_cast
      ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h2)
    rwa [Valuation.map_neg]
  · have h1 := mulBoundInProof_417 w δ hap y⁻¹ y (inv_ne_zero hy) hy
    rw [inv_mul_cancel₀ hy] at h1
    have h0 := mulBoundOneNeZeroLe w δ hap
    have e : δ y⁻¹ / y⁻¹ + δ y / y = δ 1 / 1 - (δ 1 / 1 - δ y⁻¹ / y⁻¹ - δ y / y) := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ h1)
    rwa [div_one]

theorem subEqEquivPerm_6 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (h2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c =
      essFiniteTypeEqTrdeg D c * (δ (eighthPowerDifference c / c 1 ^ 8) / (eighthPowerDifference c / c 1 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8) +
        8 * (δ (c 1 / c 3) / (c 1 / c 3))) +
      (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c) * (δ (c 3 / c 1) / (c 3 / c 1) + δ (c 1 / c 3) / (c 1 / c 3)) := by
  have e : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * hs.eq
  have h1 := hs.ne 1
  have h3 := hs.ne 3
  have hb : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := sub_ne_zero.mpr hs.off.1
  unfold equivPermLam_2 symbol essFiniteTypeEqTrdeg lam coordinateWronskian eighthPowerDifference existsFrameFlat
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [e, Derivation.leibniz_div D (c 1) (c 3), Derivation.leibniz_div D (c 3) (c 1),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 1 ^ 8),
    Derivation.leibniz_div D (c 0 ^ 8 - c 1 ^ 8) (c 3 ^ 8),
    Derivation.leibniz_pow, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem subLtX_5 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (X : Γ)
    (hs : SubMatrixRelEqCases D c) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = X)
    (hT : w 2 * w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
      (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) < X) :
    w (equivPermLam_2 D δ (existsFrameFlat c) - equivPermLam_2 D δ c) < X := by
  have hClosedBallMembership : 0 < X := lt_of_le_of_lt zero_le hT
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    intro h0
    have e0 : essFiniteTypeEqTrdeg D c = 0 := by unfold essFiniteTypeEqTrdeg; rw [h0]; simp
    rw [e0, map_zero] at evalIdentity_27
    rw [← evalIdentity_27] at hClosedBallMembership
    exact lt_irrefl _ hClosedBallMembership
  have hx : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.mpr hs.off.1) (pow_ne_zero _ (hs.ne 3))
  have hy : c 1 / c 3 ≠ 0 := div_ne_zero (hs.ne 1) (hs.ne 3)
  obtain ⟨hcomapImpl, submoduleMatrix_8⟩ := powLeAdd_41 w δ hap _ _ hx hy
  have e1 : eighthPowerDifference c / c 3 ^ 8 / (c 1 / c 3) ^ 8 = eighthPowerDifference c / c 1 ^ 8 := by
    have := hs.ne 1
    have := hs.ne 3
    field_simp
  rw [e1] at hcomapImpl
  rw [inv_div] at submoduleMatrix_8
  have h8Impl : w 8 ≤ 1 := by
    have e8 : (8 : F) = 2 ^ 3 := by norm_num
    rw [e8, map_pow]
    exact pow_le_one' h2.le 3
  rw [subEqEquivPerm_6 D δ c hs ofMulPow_2]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
  · rw [map_mul, evalIdentity_27]
    calc X * _ ≤ X * w 2 := by gcongr
      _ < X := mul_lt_of_lt_one_right hClosedBallMembership h2
  · rw [map_mul]
    have hm : w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) * (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)) -
        8 * essFiniteTypeEqTrdeg D c) ≤ max (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
          (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) (w (8 * essFiniteTypeEqTrdeg D c)) := Valuation.map_sub _ _ _
    rcases le_total (w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
        (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8)))) (w (8 * essFiniteTypeEqTrdeg D c)) with hle | hle
    · rw [max_eq_right hle] at hm
      calc _ ≤ w (8 * essFiniteTypeEqTrdeg D c) * w 2 := by gcongr
        _ ≤ X * w 2 := by
          gcongr
          rw [map_mul, evalIdentity_27]
          exact mul_le_of_le_one_left' h8Impl
        _ < X := mul_lt_of_lt_one_right hClosedBallMembership h2
    · rw [max_eq_left hle] at hm
      calc _ ≤ w (eighthPowerDifference c * lam D c / (2 * c 1 ^ 4 * c 3 ^ 4) *
            (D (eighthPowerDifference c / c 3 ^ 8) / (eighthPowerDifference c / c 3 ^ 8))) * w 2 := by gcongr
        _ < X := by rw [mul_comm]; exact hT

theorem monotoneMapMul_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) (d : S.Dir) : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := by
  have hp := fun x => mapZeroValuationEq S d x
  obtain ⟨haddImpl, hmul, hpr⟩ := S.ap d
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := monotoneInProof_78 (haddImpl g h)
    rwa [map_mul, monotoneInProof_78.map_max, hp, hp, hp, hp] at this
  · have := monotoneInProof_78 (hmul g h)
    rwa [map_mul, map_mul, hp, hp, hp, hp] at this
  · have := monotoneInProof_78 hpr
    rwa [map_mul, hp, hp] at this

end fullAlgebraMap


theorem fullAlgebraMap (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X) :
    ∀ d, ¬ FullImpl D (S.w d) (S.δ d) (evalEqZero_3 (algebraMap K F z) i a) X := by
  intro d finiteDimensionalInProof_43
  have hnfImpl := powDistinct_36 hZImpl hF
  rcases finiteDimensionalInProof_43.2 with h | h
  · apply hnfImpl.1
    have := congrArg withZeroMap_5 h
    rwa [unfoldMapDivEq_3, map_pow, unfoldMapDivEq_5] at this
  · have hX : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a)) = X := by
      have := congrArg withZeroMap_5 h
      rwa [mapZeroValuationEq, mapZeroConvRhsEq_2 ht.1.2.1] at this
    have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
    have aevalElim_16 : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) (i, s)) := (maxNonnegative_6 pderivInProof_11 S a _ hz' hs d (i, s)).1
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      rw [← map_ofNat (algebraMap K F) 2]
      exact (map_ne_zero _).mpr two_ne_zero
    have hsmImpl : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
    have hA := nonnegativeLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
    have hB := algebraMapStrictBound_17 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
    have hpos := powIdentity_29 D S.finsuppStrictBound S.δ0 _ X h2 hA hB.1 hB.2
    have algebraMapInProof_156 := algebraMapBound_42 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos
    have hS0 := algebraMapEqX_16 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hpos algebraMapInProof_156
    have hP := Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.maxIdentityValuationEq D S.finsuppStrictBound S.δ0 _ aevalElim_16 hB.1 hR
    have hT := Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.equivPermLtX D S.finsuppStrictBound _ X aevalElim_16 hsmImpl hA
      hP.1 hP.2 hS0
    have hXc : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, s))) = X := by
      cases s
      · simpa [subMemSubmodule, resultantIffRoots] using hX
      · have hE := Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.subLtX_5 D S.finsuppStrictBound (S.δ d) _ X
          aevalElim_16 hsmImpl (Arithmetic.FourTermEighthPowers.submoduleInProof_378.fullAlgebraMap.monotoneMapMul_2 S d) hS0 hT
        have hb : existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, true)) = evalEqZero_3 (algebraMap K F z) i a := by
          funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, existsFrameFlat]
        rw [hb] at hE
        have := S.finsuppStrictBound.map_sub_eq_of_lt_left (x := equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a))
          (y := equivPermLam_2 D (S.δ d) (evalEqZero_3 (algebraMap K F z) i a) -
            equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, true))) (by rw [hX]; exact hE)
        rwa [sub_sub_cancel, hX] at this
    have h0 := xIdentity_135 S d _ X aevalElim_16 ofMulPow_2 hS0 hT hXc
    have hlt := hB.2
    rw [h0] at hlt
    exact lt_irrefl _ hlt

theorem toLexPrimrecSuccLe_2 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : γ ≤ γ') :
    logLeNatAbs γ ≤ logLeNatAbs γ' := by
  have e : γ ≤ γ' ↔ toLex (logLeNatAbs γ, -primrecSucc γ) ≤ toLex (logLeNatAbs γ', -primrecSucc γ') := by
    conv_lhs => rw [xEqHahnSeries h, xEqHahnSeries h']
    rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rcases Prod.Lex.toLex_le_toLex.mp (e.mp hl) with h1 | ⟨h2, -⟩
  · exact h1.le
  · exact h2.le

theorem ltOrGeAbsurdLt {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rcases lt_or_ge γ γ' with h1 | h1
  · exact h1
  · exact absurd (toLexPrimrecSuccLe_2 h' h h1) (not_le.mpr hl)

theorem primrecSuccIdentity_116 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  rw [← WithZero.coe_one]
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem primrecSuccIdentity_76 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  have e : ∀ m : Multiplicative (ℝ ×ₗ ℤ), primrecSucc (m : Γ) = -(ofLex (Multiplicative.toAdd m)).2 :=
    fun m => by simp [primrecSucc]
  rw [e, e, e, toAdd_mul, ofLex_add, Prod.snd_add]
  ring

theorem primrecSuccIdentity_94 {x : Γ} (hx : x ≠ 0) (n : ℕ) : primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simp [primrecSuccIdentity_116.2]
  | succ n ih =>
    rw [pow_succ, primrecSuccIdentity_76 (pow_ne_zero _ hx) hx, ih]
    push_cast
    ring

theorem primrecSuccIdentity_195 {x : Γ} (hx : x ≠ 0) : primrecSucc x⁻¹ = -primrecSucc x := by
  have h := primrecSuccIdentity_76 hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, primrecSuccIdentity_116.2] at h
  linarith

theorem oneStrictBound_65 {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DualNumberInProof 2 K F D) {g : F} (hg : S.finsuppStrictBound g < 1) (d : S.Dir) :
    S.w d g < 1 := by
  by_cases g0Impl : g = 0
  · rw [g0Impl, map_zero]; exact zero_lt_one
  have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).mpr g0Impl
  have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr g0Impl
  have hl : logLeNatAbs (S.finsuppStrictBound g) < logLeNatAbs 1 := by
    rcases (toLexPrimrecSuccLe_2 h0 one_ne_zero hg.le).lt_or_eq with h | h
    · exact h
    · exact absurd (finitePlaceMaximalIdealInjEq h0 one_ne_zero h (by rw [S.hPrimrecSuccEqZero, primrecSuccIdentity_116.2])) hg.ne
  exact ltOrGeAbsurdLt hd one_ne_zero (by rw [S.size]; exact hl)

theorem oneStrictBound_46 {F : Type} [Field F] (w : Valuation F Γ) (h : w 2 < 1) : w 4 < 1 := by
  have e : (4 : F) = 2 * 2 := by norm_num
  rw [e, map_mul]
  calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul_right h.le _
    _ = w 2 := mul_one _
    _ < 1 := h

theorem ltOrGtOfNeMapPowEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F)
    (h : w (x ^ 8 - y ^ 8) < max (w x) (w y) ^ 8) : w x = w y := by
  by_contra hNeInProof
  rcases lt_or_gt_of_ne hNeInProof with hlt | hlt
  · have h8Impl : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right w h8Impl, map_pow, max_eq_right hlt.le] at h
    exact lt_irrefl _ h
  · have h8Impl : w (y ^ 8) < w (x ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left w h8Impl, map_pow, max_eq_left hlt.le] at h
    exact lt_irrefl _ h

theorem maxIdentity_135 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w c = max (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    fin_cases k <;> simp
  · have l : ∀ k, w (c k) ≤ Finset.univ.sup fun k => w (c k) := fun k =>
      Finset.le_sup (f := fun k => w (c k)) (Finset.mem_univ k)
    exact max_le (max_le (l 0) (l 1)) (max_le (l 2) (l 3))

theorem powIffEquivPerm_2 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) :
    eighthPowerGapRatio w c ≤ w 4 * firstPairValuationRatio w c ^ 8 ↔ w (eighthPowerDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8 := by
  have hA : 0 < maxCoordinateValuation w c ^ 8 := by
    rw [maxIdentity_135]
    exact pow_pos (lt_max_of_lt_left (lt_max_of_lt_left
      (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0))))) 8
  unfold eighthPowerGapRatio firstPairValuationRatio
  rw [div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right hA]

theorem maxPowPosEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hc : ∀ k, c k ≠ 0) (h4 : w 4 < 1) (hd : w (eighthPowerDifference c) ≤ w 4 * max (w (c 0)) (w (c 1)) ^ 8) :
    w (c 0) = w (c 1) := by
  apply ltOrGtOfNeMapPowEq w
  have hM : 0 < max (w (c 0)) (w (c 1)) ^ 8 :=
    pow_pos (lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc 0)))) 8
  calc w (c 0 ^ 8 - c 1 ^ 8) = w (eighthPowerDifference c) := rfl
    _ ≤ _ := hd
    _ < 1 * max (w (c 0)) (w (c 1)) ^ 8 := mul_lt_mul_of_pos_right h4 hM
    _ = _ := one_mul _

theorem oneIdentity_478 {F : Type} [Field F] (w : Valuation F Γ) {ζ : F} (hz : ζ ^ 8 = -1) :
    w ζ = 1 :=
  pow_left_injective (M := Γ) (n := 8) (by norm_num) (by
    show w ζ ^ 8 = 1 ^ 8
    rw [← map_pow, hz, Valuation.map_neg, map_one, one_pow])

theorem mapMulOneMulEq_9 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b b' u : Fin 4 → F) (σ τ : Fin 4 → Fin 4)
    (hστ : ∀ k, σ (τ k) = k) (hu : ∀ k, w (u k) = 1 ∧ D (u k) = 0)
    (hb : ∀ k, b' k = u k * b (σ k)) :
    (∀ k, w (b' k) = w (b (σ k))) ∧ maxCoordinateValuation w b' = maxCoordinateValuation w b ∧ maxWronskianRatio D w b' = maxWronskianRatio D w b := by
  have hw : ∀ k, w (b' k) = w (b (σ k)) := fun k => by rw [hb, map_mul, (hu k).1, one_mul]
  have hplImpl : ∀ i j, w (coordinateWronskian D b' i j) = w (coordinateWronskian D b (σ i) (σ j)) := by
    intro i j
    have e : coordinateWronskian D b' i j = u i * u j * coordinateWronskian D b (σ i) (σ j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, (hu i).2, (hu j).2, smul_eq_mul]
      ring
    rw [e, map_mul, map_mul, (hu i).1, (hu j).1, one_mul, one_mul]
  have hA : maxCoordinateValuation w b' = maxCoordinateValuation w b := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun k _ =>
        (hw k).trans_le (Finset.le_sup (f := fun k => w (b k)) (Finset.mem_univ _))
    · refine Finset.sup_le fun k _ => ?_
      calc w (b k) = w (b' (τ k)) := by rw [hw, hστ]
        _ ≤ _ := Finset.le_sup (f := fun k => w (b' k)) (Finset.mem_univ _)
  refine ⟨hw, hA, ?_⟩
  unfold maxWronskianRatio
  rw [hA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => (hplImpl q.1 q.2).trans_le
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2)))
  · refine Finset.sup_le fun q _ => ?_
    calc w (coordinateWronskian D b q.1 q.2) = w (coordinateWronskian D b' (τ q.1) (τ q.2)) := by rw [hplImpl, hστ, hστ]
      _ ≤ _ := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian     D b' q.1 q.2))
          (Finset.mem_univ (τ q.1, τ q.2))

theorem mulIdentity_962 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (q : Fin 3 × Bool) :
    ∃ (σ τ : Fin 4 → Fin 4) (u : Fin 4 → F), (∀ k, σ (τ k) = k) ∧ (∀ k, u k = 1 ∨ u k = ζ) ∧
      ∀ k, subMemSubmodule a ζ q k = u k * a (σ k) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by intro k; fin_cases k <;> rfl,
      fun _ => Or.inl rfl, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by intro k; fin_cases k <;> rfl,
      by intro k; fin_cases k <;> simp, by intro k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

theorem mulIdentityHuEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) {ζ : F} (hz : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) :
    (∀ k, ∃ k', w (subMemSubmodule a ζ q k) = w (a k')) ∧ (∀ k, ∃ k', w (a k) = w (subMemSubmodule a ζ q k')) ∧
      maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a ∧ maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  obtain ⟨σ, τ, u, hστ, hu, hb⟩ := mulIdentity_962 ζ a q
  have hu' : ∀ k, w (u k) = 1 ∧ D (u k) = 0 := by
    intro k
    rcases hu k with h | h <;> rw [h]
    · exact ⟨map_one w, D.map_one_eq_zero⟩
    · exact ⟨oneIdentity_478 w hz, hD⟩
  obtain ⟨h1, h2, h3⟩ := mapMulOneMulEq_9 D w a (subMemSubmodule a ζ q) u σ τ hστ hu' hb
  exact ⟨fun k => ⟨σ k, h1 k⟩, fun k => ⟨τ k, by rw [h1, hστ]⟩, h2, h3⟩

theorem maxIdentity_199 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b ∧ maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b ∧ smallerPairValuationRatio w (existsFrameFlat b) = smallerPairValuationRatio w b ∧
      firstPairValuationRatio w (existsFrameFlat b) = max (w (b 2)) (w (b 3)) / maxCoordinateValuation w b := by
  obtain ⟨-, h2, h3⟩ := mapMulOneMulEq_9 D w b (existsFrameFlat b) (fun _ => 1) ![2, 3, 0, 1]
    ![2, 3, 0, 1] (by intro k; fin_cases k <;> rfl) (fun _ => ⟨map_one w, D.map_one_eq_zero⟩)
    (by intro k; fin_cases k <;> simp [existsFrameFlat])
  refine ⟨h2, h3, ?_, ?_⟩
  · show min (max (w (b 2)) (w (b 3))) (max (w (b 0)) (w (b 1))) / maxCoordinateValuation w (existsFrameFlat b) = _
    rw [h2, min_comm]
    rfl
  · show max (w (b 2)) (w (b 3)) / maxCoordinateValuation w (existsFrameFlat b) = _
    rw [h2]

theorem maxIdentityEq_2 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (b : Fin 4 → F) (s : Bool) :
    smallerPairValuationRatio w (resultantIffRoots s b) = smallerPairValuationRatio w b := by
  cases s
  · rfl
  · exact (maxIdentity_199 D w b).2.2.1

theorem absurdFinCasesEq {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (i : Fin 3)
    (s s' : Bool) (h : s' ≠ s) : subMemSubmodule a ζ (i, s') = existsFrameFlat (subMemSubmodule a ζ (i, s)) := by
  cases s <;> cases s'
  · exact absurd rfl h
  · rfl
  · funext k; fin_cases k <;> rfl
  · exact absurd rfl h

theorem equivPermIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hc : ∀ k, c k ≠ 0) (h2 : (2 : F) ≠ 0) (hbe : eighthPowerDifference c ≠ 0)
    (hplImpl : coordinateWronskian D c 3 1 ≠ 0) (h01Impl : w (c 0) = w (c 1)) (h23 : w (c 2) = w (c 3))
    (h13 : w (c 1) ≤ w (c 3)) (hh : w (eighthPowerDifference c) ≤ w 4 * w (c 1) ^ 8) :
    maxCoordinateValuation w c = w (c 3) ∧ firstPairValuationRatio w c = w (c 1) / w (c 3) ∧ smallerPairValuationRatio w c = w (c 1) / w (c 3) ∧
      w (essFiniteTypeEqTrdeg D c) ^ 2 ≤ weightedWronskianRatio D w c ∧ (w (essFiniteTypeEqTrdeg D c) ^ 2 = weightedWronskianRatio D w c →
        w (essFiniteTypeEqTrdeg D c) = w 2 * (maxWronskianRatio D w c * firstPairValuationRatio w c) ^ 2 * (w (eighthPowerDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) := by
  have hw : ∀ k, w (c k) ≠ 0 := fun k => (Valuation.ne_zero_iff w).mpr (hc k)
  have hw2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff w).mpr h2
  have hwb : w (eighthPowerDifference c) ≠ 0 := (Valuation.ne_zero_iff w).mpr hbe
  have hwp : w (coordinateWronskian D c 3 1) ≠ 0 := (Valuation.ne_zero_iff w).mpr hplImpl
  have hw1 := hw 1
  have hPowIdentity_11 := hw 3
  have hnA : maxCoordinateValuation w c = w (c 3) := by
    rw [maxIdentity_135, h01Impl, h23, max_self, max_self, max_eq_right h13]
  have hem : firstPairValuationRatio w c = w (c 1) / w (c 3) := by unfold firstPairValuationRatio; rw [hnA, h01Impl, max_self]
  have hscImpl : smallerPairValuationRatio w c = w (c 1) / w (c 3) := by
    unfold smallerPairValuationRatio; rw [hnA, h01Impl, h23, max_self, max_self, min_eq_left h13]
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have hnb : eighthPowerGapRatio w c = w (eighthPowerDifference c) / w (c 3) ^ 8 := by unfold eighthPowerGapRatio; rw [hnA]
  have hValuationEqMulLeOne : 0 < w (c 3) := zero_lt_iff.mpr hPowIdentity_11
  have hP : w (coordinateWronskian D c 3 1) / w (c 3) ^ 2 ≤ maxWronskianRatio D w c := by
    unfold maxWronskianRatio; rw [hnA]
    exact (div_le_div_iff_of_pos_right (pow_pos hValuationEqMulLeOne 2)).mpr
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (3, 1)))
  have hmax : max (eighthPowerGapRatio w c) (w 4 * firstPairValuationRatio w c ^ 8) = w 4 * firstPairValuationRatio w c ^ 8 := by
    apply max_eq_right
    rw [hnb, hem, div_pow, ← mul_div_assoc]
    exact (div_le_div_iff_of_pos_right (pow_pos hValuationEqMulLeOne 8)).mpr hh
  have hExpIdentity_7 : weightedWronskianRatio D w c = (w 2 * (maxWronskianRatio D w c * (w (c 1) / w (c 3))) ^ 2 *
      (w (eighthPowerDifference c) / (w 2 ^ 2 * w (c 1) ^ 8))) ^ 2 := by
    unfold weightedWronskianRatio; rw [hmax, hnb, hem, h4]; field_simp
  have evalIdentity_27 : w (essFiniteTypeEqTrdeg D c) = w 2 * (w (coordinateWronskian D c 3 1) / w (c 3) ^ 2 * (w (c 1) / w (c 3))) ^ 2 *
      (w (eighthPowerDifference c) / (w 2 ^ 2 * w (c 1) ^ 8)) := by
    unfold essFiniteTypeEqTrdeg lam; simp only [map_div₀, map_mul, map_pow]; field_simp
  refine ⟨hnA, hem, hscImpl, ?_, ?_⟩
  · rw [evalIdentity_27, hExpIdentity_7]
    apply pow_le_pow_left₀ zero_le'
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact pow_le_pow_left₀ zero_le' (mul_le_mul_left hP _) 2
  · intro heq
    rw [hem]
    exact pow_left_injective (M := Γ) (n := 2) two_ne_zero (heq.trans hExpIdentity_7)


theorem powLeAlgebraMap (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X))
    (hM : ¬ MatrixAlgCondition S a)
    (hLogLePow_14 : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a)) :
    ∀ d, X ^ 2 ≤ xi2 D (S.w d) (S.δ d) a (algebraMap K F z) := by
  set ζ : F := algebraMap K F z with hζ
  set c := subMemSubmodule a ζ (i, s) with hCEqAdd
  have hz' : ζ ^ 8 = -1 := by rw [hζ, ← map_pow, hz, map_neg, map_one]
  have hDz : D ζ = 0 := D.map_algebraMap z
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by exact_mod_cast S.small
  have aevalElim_16 : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ memComplSingletonIff S.subgroupEquivIdentity hz' hs (i, s)).1
  have hc0 : ∀ k, c k ≠ 0 := aevalElim_16.ne
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  have hplImpl : coordinateWronskian D c 3 1 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 1 (by decide)
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]; exact (map_ne_zero _).mpr two_ne_zero
  have hSymbol_16 : (4 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 4]; exact (map_ne_zero _).mpr (by norm_num)
  have hSubEqMvPolynomial : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination aevalElim_16.eq
  have hEquivPermIdentity_4 : eighthPowerDifference (existsFrameFlat c) = eighthPowerDifference c := by
    show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8
    linear_combination -aevalElim_16.eq
  have hClosedBallMembership : X ≠ 0 := ht.1.1
  have hPrimrecSuccEqZero_3 : primrecSucc X = 0 := ht.1.2.1
  have hE : ∀ d, S.w d (essFiniteTypeEqTrdeg D c) = X := by
    have hNeInProof : essFiniteTypeEqTrdeg D c ≠ 0 := by
      intro h0; rw [h0, map_zero] at hS0; exact hClosedBallMembership hS0.symm
    have hnd : ∀ d, S.w d (essFiniteTypeEqTrdeg D c) ≠ 0 := fun d => (Valuation.ne_zero_iff _).mpr hNeInProof
    have hlg : ∀ d, logLeNatAbs (S.w d (essFiniteTypeEqTrdeg D c)) = logLeNatAbs X := fun d => by rw [S.size, hS0]
    have subgroupZMod_3 : ∀ d, 0 ≤ primrecSucc (S.w d (essFiniteTypeEqTrdeg D c)) := fun d => by
      have h := (valuationIffComap (hnd d) hClosedBallMembership (hlg d)).mp (hreg d).1
      rwa [hPrimrecSuccEqZero_3] at h
    intro d
    exact finitePlaceMaximalIdealInjEq (hnd d) hClosedBallMembership (hlg d) (by rw [primrecSuccEqZero_5 S _ subgroupZMod_3 d, hPrimrecSuccEqZero_3])
  have hValuation : ∀ w : Valuation F Γ,
      w (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 ↔ w (eighthPowerDifference c) ≤ w 4 * w (c 1) ^ 8 := by
    intro w
    have hp : 0 < w 4 * w (c 1) ^ 8 := zero_lt_iff.mpr (mul_ne_zero
      ((Valuation.ne_zero_iff _).mpr hSymbol_16) (pow_ne_zero _ ((Valuation.ne_zero_iff _).mpr (hc0 1))))
    rw [map_div₀, map_mul, map_pow, div_le_one₀ hp]
  have hOrderBound : S.finsuppStrictBound 4 < 1 := oneStrictBound_46 S.finsuppStrictBound memComplSingletonIff
  have hd0Impl : S.finsuppStrictBound (eighthPowerDifference c) ≤ S.finsuppStrictBound 4 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 :=
    (powIffEquivPerm_2 S.finsuppStrictBound c hc0).mp algebraMapInProof_156
  have hSymbol_25 : S.finsuppStrictBound (c 0) = S.finsuppStrictBound (c 1) := maxPowPosEq S.finsuppStrictBound c hc0 hOrderBound hd0Impl
  have hValuationDistinct_20 : S.finsuppStrictBound (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rw [hValuation]; rw [hSymbol_25, max_self] at hd0Impl; exact hd0Impl
  have hLeTransIdentity := maxIdentity_135 S.finsuppStrictBound c
  have hM0Impl : 0 < max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) :=
    lt_max_of_lt_left (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 0)))
  have hEquivPermEqBy_6 : S.finsuppStrictBound (eighthPowerDifference c) < max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := by
    refine hd0Impl.trans_lt ?_
    calc S.finsuppStrictBound 4 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8
        < 1 * max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) ^ 8 := mul_lt_mul_of_pos_right hOrderBound (pow_pos hM0Impl 8)
      _ = _ := one_mul _
  have hF1Impl : ∀ d, S.w d (c 2) = S.w d (c 3) ∧ S.w d (c 1) ≤ S.w d (c 3) ∧
      S.w d (c 0) ≤ S.w d (c 3) := by
    by_cases hA : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < maxCoordinateValuation S.finsuppStrictBound c
    · rw [hLeTransIdentity] at hA
      have hlt : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) < max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) := by
        rcases lt_max_iff.mp hA with h | h
        · exact absurd h (lt_irrefl _)
        · exact h
      have epsInProof_12 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := ltOrGtOfNeMapPowEq S.finsuppStrictBound (c 2) (c 3) (by
        rw [← hSubEqMvPolynomial]; exact hEquivPermEqBy_6.trans (pow_lt_pow_left₀ hlt zero_le' (by norm_num)))
      rw [epsInProof_12, max_self] at hlt
      have hValuationEqMulLeOne : 0 < S.finsuppStrictBound (c 3) := lt_of_le_of_lt zero_le' hlt
      have tendstoGtAtTop : S.finsuppStrictBound (c 0 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hValuationEqMulLeOne]; exact (le_max_left _ _).trans_lt hlt
      have r1 : S.finsuppStrictBound (c 1 / c 3) < 1 := by
        rw [map_div₀, div_lt_one₀ hValuationEqMulLeOne]; exact (le_max_right _ _).trans_lt hlt
      intro d
      have lamInProof_82 : 0 < S.w d (c 3) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hc0 3))
      have d0 := oneStrictBound_65 S tendstoGtAtTop d
      have d1 := oneStrictBound_65 S r1 d
      rw [map_div₀, div_lt_one₀ lamInProof_82] at d0 d1
      have hb : S.w d (c 2 ^ 8 - c 3 ^ 8) < max (S.w d (c 2)) (S.w d (c 3)) ^ 8 := by
        rw [← hSubEqMvPolynomial]
        calc S.w d (eighthPowerDifference c) ≤ max (S.w d (c 0 ^ 8)) (S.w d (c 1 ^ 8)) := Valuation.map_sub _ _ _
          _ < S.w d (c 3) ^ 8 := by
            rw [map_pow, map_pow]
            exact max_lt (pow_lt_pow_left₀ d0 zero_le' (by norm_num))
              (pow_lt_pow_left₀ d1 zero_le' (by norm_num))
          _ ≤ _ := pow_le_pow_left₀ zero_le' (le_max_right _ _) 8
      exact ⟨ltOrGtOfNeMapPowEq (S.w d) _ _ hb, d1.le, d0.le⟩
    · have hMatrixNonneg : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c :=
        le_antisymm (by rw [hLeTransIdentity]; exact le_max_left _ _) (not_lt.mp hA)
      have hLtOfLtOfLeDistinct_2 : 0 < maxCoordinateValuation S.finsuppStrictBound c := hMatrixNonneg ▸ hM0Impl
      have hUnfoldIdentity_7 : ¬ firstPairValuationRatio S.finsuppStrictBound c < 1 := by unfold firstPairValuationRatio; rw [div_lt_one₀ hLtOfLtOfLeDistinct_2]; exact hA
      have hRLeA := hR
      unfold ToMultisetCondition at hRLeA
      rw [if_neg hUnfoldIdentity_7] at hRLeA
      have hac := hRLeA.1
      rw [(maxIdentity_199 D S.finsuppStrictBound c).2.2.2, div_eq_one_iff_eq hLtOfLtOfLeDistinct_2.ne'] at hac
      have epsInProof_12 : S.finsuppStrictBound (c 2) = S.finsuppStrictBound (c 3) := ltOrGtOfNeMapPowEq S.finsuppStrictBound (c 2) (c 3) (by
        rw [← hSubEqMvPolynomial, hac, ← hMatrixNonneg]; exact hEquivPermEqBy_6)
      have hOfMulPow : ∀ k, S.finsuppStrictBound (c k) = maxCoordinateValuation S.finsuppStrictBound c := by
        intro k
        rw [hSymbol_25, max_self] at hMatrixNonneg
        rw [epsInProof_12, max_self] at hac
        fin_cases k
        · exact hSymbol_25.trans hMatrixNonneg
        · exact hMatrixNonneg
        · exact epsInProof_12.trans hac
        · exact hac
      obtain ⟨-, hv2Impl, algebraMapInProof_153, -⟩ := mulIdentityHuEq D S.finsuppStrictBound a hz' hDz (i, s)
      rw [← hCEqAdd] at hv2Impl algebraMapInProof_153
      have ha : ∀ k, S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a := by
        intro k; obtain ⟨k', hk'⟩ := hv2Impl k; rw [hk', hOfMulPow, algebraMapInProof_153]
      have groupInProof_3 := hM
      unfold MatrixAlgCondition at groupInProof_3
      push_neg at groupInProof_3
      intro d
      have hj : ∀ j, S.w d (a j) = S.w d (a 0) := by
        intro j
        obtain ⟨k, hk⟩ := groupInProof_3 0 j (ha 0)
        have ha0 : S.finsuppStrictBound (a 0) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.ne 0)
        have hq : S.finsuppStrictBound (a j / a 0) = 1 := by
          rw [map_div₀, ha j, ← ha 0]; exact div_self ha0
        have hk1Impl : S.finsuppStrictBound (algebraMap K F k) = 1 := by
          rw [← hq]
          exact Valuation.map_eq_of_sub_lt _ (by rw [Valuation.map_sub_swap, hq]; exact hk)
        have factorialInProof_2 : S.w d (algebraMap K F k) = 1 := by rw [algebraMapIdentity_27 S d k, hk1Impl]
        have hd := oneStrictBound_65 S hk d
        have e : S.w d (a j / a 0) = 1 := by
          rw [← factorialInProof_2]; exact Valuation.map_eq_of_sub_lt _ (by rw [factorialInProof_2]; exact hd)
        rwa [map_div₀, div_eq_one_iff_eq ((Valuation.ne_zero_iff _).mpr (hs.ne 0))] at e
      obtain ⟨hw1, -, -, -⟩ := mulIdentityHuEq D (S.w d) a hz' hDz (i, s)
      rw [← hCEqAdd] at hw1
      have hcd : ∀ k, S.w d (c k) = S.w d (a 0) := by
        intro k; obtain ⟨k', hk'⟩ := hw1 k; rw [hk', hj]
      exact ⟨(hcd 2).trans (hcd 3).symm, ((hcd 1).trans (hcd 3).symm).le,
        ((hcd 0).trans (hcd 3).symm).le⟩
  have hmainImpl : ∀ d, S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 →
      X ^ 2 ≤ weightedWronskianRatio D (S.w d) c ∧ weightedWronskianRatio D (S.w d) c ≤ xi2 D (S.w d) (S.δ d) a ζ ∧
      (X ^ 2 = weightedWronskianRatio D (S.w d) c → X = S.w d 2 * (maxWronskianRatio D (S.w d) c * firstPairValuationRatio (S.w d) c) ^ 2 *
        (S.w d (eighthPowerDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8))) ∧
      smallerPairValuationRatio (S.w d) c = firstPairValuationRatio (S.w d) c := by
    intro d hle
    obtain ⟨hAddEqValuation_4, f1, pairIdentity⟩ := hF1Impl d
    have hb := (hValuation (S.w d)).mp hle
    have hCardEqBy_9 := oneStrictBound_46 (S.w d) (oneStrictBound_51 S d)
    have aIdentity_3 : S.w d (c 0) = S.w d (c 1) := maxPowPosEq (S.w d) c hc0 hCardEqBy_9
      (hb.trans (mul_le_mul_right (pow_le_pow_left₀ zero_le' (le_max_right _ _) 8) _))
    obtain ⟨hnA, hem, hscImpl, hle2, heq2⟩ :=
      equivPermIdentity_46 D (S.w d) c hc0 ofMulPow_2 hbe hplImpl aIdentity_3 hAddEqValuation_4 f1 hb
    rw [hE d] at hle2 heq2
    refine ⟨hle2, ?_, heq2, by rw [hscImpl, hem]⟩
    obtain ⟨s', hR'⟩ : ∃ s', ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a ζ (i, s')) :=
      ((hAnalyticAtLeMax K F D S a z X hz hs).2 d).2.2 i ⟨s, hR⟩
    have hx := ((maxNonnegative_6 pderivInProof_11 S a ζ hz' hs d (i, s')).2 hR').1
    have hz2 : weightedWronskianRatio D (S.w d) (subMemSubmodule a ζ (i, s')) ≤ xi2 D (S.w d) (S.δ d) a ζ := by
      rw [hx]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
    by_cases hss : s' = s
    · rw [hss] at hz2; exact hz2
    · rw [absurdFinCasesEq a ζ i s s' hss, ← hCEqAdd] at hR' hz2
      obtain ⟨hA', valuationEp, -, symbolInProof_4⟩ := maxIdentity_199 D (S.w d) c
      have hUnfoldIdentity_7 : firstPairValuationRatio (S.w d) (existsFrameFlat c) = 1 := by
        rw [symbolInProof_4, hnA, hAddEqValuation_4, max_self, div_self ((Valuation.ne_zero_iff _).mpr (hc0 3))]
      unfold ToMultisetCondition at hR'
      rw [if_neg (by rw [hUnfoldIdentity_7]; exact lt_irrefl 1)] at hR'
      have hcc : existsFrameFlat (existsFrameFlat c) = c := by funext k; fin_cases k <;> rfl
      have hHRIdentity_4 : firstPairValuationRatio (S.w d) c = 1 := by rw [← hcc]; exact hR'.1
      have hp : weightedWronskianRatio D (S.w d) (existsFrameFlat c) = weightedWronskianRatio D (S.w d) c := by
        unfold weightedWronskianRatio eighthPowerGapRatio; rw [valuationEp, hA', hEquivPermIdentity_4, hUnfoldIdentity_7, hHRIdentity_4]
      rw [hp] at hz2; exact hz2
  have hNeInProof : eighthPowerDifference c / (4 * c 1 ^ 8) ≠ 0 :=
    div_ne_zero hbe (mul_ne_zero hSymbol_16 (pow_ne_zero _ (hc0 1)))
  have hallImpl : ∀ d, S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
    rcases hValuationDistinct_20.lt_or_eq with hlt | heq
    · exact fun d => (oneStrictBound_65 S hlt d).le
    · have hnd : ∀ d, S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≠ 0 :=
        fun d => (Valuation.ne_zero_iff _).mpr hNeInProof
      have swapApplyDef : S.finsuppStrictBound (eighthPowerDifference c / (4 * c 1 ^ 8)) ≠ 0 := (Valuation.ne_zero_iff _).mpr hNeInProof
      have subgroupZMod_3 : ∀ d, primrecSucc (S.w d (eighthPowerDifference c / (4 * c 1 ^ 8))) ≤ 0 := by
        intro d
        by_contra hpos
        push_neg at hpos
        have hle : S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) ≤ 1 := by
          rw [← heq]
          exact (valuationIffComap (hnd d) swapApplyDef (S.size d _)).mpr (by rw [S.hPrimrecSuccEqZero]; exact hpos.le)
        obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := hmainImpl d hle
        have hx : xi2 D (S.w d) (S.δ d) a ζ = X ^ 2 := le_antisymm (ht.1.2.2.2 d) (p1.trans p2)
        have hY := p3Impl (le_antisymm p1 (p2.trans hx.le))
        have hT := hLogLePow_14 d hx
        obtain ⟨-, -, -, hPowIdentity_157⟩ := mulIdentityHuEq D (S.w d) a hz' hDz (i, s)
        rw [← hCEqAdd] at hPowIdentity_157
        have hMaxIdentity_32 : smallerPairValuationRatio (S.w d) (evalEqZero_3 ζ i a) = smallerPairValuationRatio (S.w d) c :=
          (maxIdentityEq_2 D (S.w d) (evalEqZero_3 ζ i a) s).symm
        rw [hMaxIdentity_32, ← hPowIdentity_157, primrecGtPair, mul_comm] at hT
        have hMapPowIdentity_2 : S.w d 4 = S.w d 2 ^ 2 := by rw [← map_pow]; norm_num
        have derivationInProof_133 : S.w d (eighthPowerDifference c / (4 * c 1 ^ 8)) =
            S.w d (eighthPowerDifference c) / (S.w d 2 ^ 2 * S.w d (c 1) ^ 8) := by
          rw [map_div₀, map_mul, map_pow, hMapPowIdentity_2]
        rw [← derivationInProof_133] at hY
        have hX' := hClosedBallMembership
        rw [hY] at hX'
        have hA1 := left_ne_zero_of_mul hX'
        have hW := right_ne_zero_of_mul hX'
        have hw2Impl := left_ne_zero_of_mul hA1
        have hRightNeZeroOfMulIdentity := right_ne_zero_of_mul hA1
        have coreInProof_94 : maxWronskianRatio D (S.w d) c * firstPairValuationRatio (S.w d) c ≠ 0 := fun h0 => hRightNeZeroOfMulIdentity (by rw [h0]; simp)
        have e := congrArg primrecSucc hY
        rw [primrecSuccIdentity_76 hA1 hW, primrecSuccIdentity_76 hw2Impl hRightNeZeroOfMulIdentity,
          primrecSuccIdentity_94 coreInProof_94] at e
        have powBoundInProof : primrecSucc (S.w d 2) = 0 := by
          have h := S.const d 2
          rwa [map_ofNat] at h
        push_cast at e
        linarith
      have hz0Impl : ∀ d, primrecSucc (S.w d (eighthPowerDifference c / (4 * c 1 ^ 8))) = 0 := by
        have hinv := primrecSuccEqZero_5 S (eighthPowerDifference c / (4 * c 1 ^ 8))⁻¹ (fun d => by
          rw [map_inv₀, primrecSuccIdentity_195 (hnd d)]; linarith [subgroupZMod_3 d])
        intro d
        have h := hinv d
        rw [map_inv₀, primrecSuccIdentity_195 (hnd d)] at h
        linarith
      intro d
      exact (finitePlaceMaximalIdealInjEq (hnd d) swapApplyDef (S.size d _) (by rw [hz0Impl d, S.hPrimrecSuccEqZero])).trans_le hValuationDistinct_20
  intro d
  obtain ⟨p1, p2, -⟩ := hmainImpl d (hallImpl d)
  exact p1.trans p2

def toFunToLex_5 : ℝ ×ₗ ℤ →+ ℝ ×ₗ ℤ where
  toFun x := toLex ((ofLex x).1, 0)
  map_zero' := rfl
  map_add' x y := by
    show toLex ((ofLex x).1 + (ofLex y).1, (0 : ℤ)) =
      toLex ((ofLex x).1, 0) + toLex ((ofLex y).1, 0)
    rfl

def withZeroMap : Γ →*₀ Γ := WithZero.map' (AddMonoidHom.toMultiplicative toFunToLex_5)

theorem multiplicativeIdentity_38 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    withZeroMap (x : Γ) = ((Multiplicative.ofAdd
      (toLex ((ofLex (Multiplicative.toAdd x)).1, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := rfl

theorem monotoneInProof_73 : Monotone withZeroMap := by
  intro x y h
  rcases eq_or_ne x 0 with hx | hx
  · rw [hx, map_zero]; exact zero_le
  have hy : y ≠ 0 := fun hy => hx (le_antisymm (hy ▸ h) zero_le)
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [multiplicativeIdentity_38, multiplicativeIdentity_38, WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  rw [WithZero.coe_le_coe] at h
  have h1 := Prod.Lex.monotone_fst _ _ (Multiplicative.toAdd_le.mpr h)
  rw [Prod.Lex.toLex_le_toLex]
  rcases h1.lt_or_eq with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ⟨h2, le_rfl⟩

theorem eqOrNeMapZeroEq_2 (γ : Γ) : logLeNatAbs (withZeroMap γ) = logLeNatAbs γ := by
  rcases eq_or_ne γ 0 with h | h
  · rw [h, map_zero]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  rw [multiplicativeIdentity_38]
  simp [logLeNatAbs]

theorem withZeroNeZeroIffExistsEq_9 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ = logLeNatAbs γ') :
    withZeroMap γ = withZeroMap γ' := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp h'
  simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl
  rw [multiplicativeIdentity_38, multiplicativeIdentity_38, hl]

theorem withZeroCoeLtCoeLt_6 {γ γ' : Γ} (h : γ ≠ 0) (h' : γ' ≠ 0) (hl : logLeNatAbs γ < logLeNatAbs γ') :
    γ < γ' := by
  rw [xEqHahnSeries h, xEqHahnSeries h', WithZero.coe_lt_coe, Multiplicative.ofAdd_lt,
    Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem primrecSuccIdentity_82 : logLeNatAbs (1 : Γ) = 0 ∧ primrecSucc (1 : Γ) = 0 := by
  constructor <;> simp [logLeNatAbs, primrecSucc] <;> rfl

theorem monotoneIdentity_13 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation (v.map withZeroMap monotoneInProof_73) b = withZeroMap (maxCoordinateValuation v b) := by
  unfold maxCoordinateValuation
  rw [Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_73 (map_zero _)]
  rfl

theorem monotoneIdentity_14 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    smallerPairValuationRatio (v.map withZeroMap monotoneInProof_73) b = withZeroMap (smallerPairValuationRatio v b) := by
  unfold smallerPairValuationRatio
  rw [map_div₀, monotoneInProof_73.map_min, monotoneInProof_73.map_max,
    monotoneInProof_73.map_max, monotoneIdentity_13]
  rfl

theorem monotoneIdentity_17 {K F : Type} [Field F] [Field K] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (b : Fin 4 → F) :
    maxWronskianRatio D (v.map withZeroMap monotoneInProof_73) b = withZeroMap (maxWronskianRatio D v b) := by
  unfold maxWronskianRatio
  rw [map_div₀, map_pow, monotoneIdentity_13,
    Finset.apply_sup_eq_sup_comp_of_linearOrder _ monotoneInProof_73 (map_zero _)]
  rfl

theorem monotoneIdentity_15 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) :
    (S.w d).map withZeroMap monotoneInProof_73 =
      S.finsuppStrictBound.map withZeroMap monotoneInProof_73 := by
  refine Valuation.ext fun x => ?_
  rw [Valuation.map_apply, Valuation.map_apply]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  exact withZeroNeZeroIffExistsEq_9 ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hx)
    (S.size d x)

theorem oneStrictBound_137 {p : ℕ} {K F : Type} [Field F] [Field K] [Algebra K F]
    {D : Derivation K F F}
    (S : DualNumberInProof p K F D) (d : S.Dir) (x : F) (h : S.finsuppStrictBound x < 1) : S.w d x < 1 := by
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx]
  have h0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  have hl : logLeNatAbs (S.finsuppStrictBound x) < 0 := by
    by_contra hc
    replace hc := not_lt.mp hc
    rcases hc.lt_or_eq with hc | hc
    · have := withZeroCoeLtCoeLt_6 one_ne_zero h0 (primrecSuccIdentity_82.1 ▸ hc)
      exact absurd h (not_lt.mpr this.le)
    · have := (valuationIffComap one_ne_zero h0 (primrecSuccIdentity_82.1.trans hc)).mpr
        (by rw [S.hPrimrecSuccEqZero, primrecSuccIdentity_82.2])
      exact absurd h (not_lt.mpr this)
  exact withZeroCoeLtCoeLt_6 hd one_ne_zero
    (by rw [S.size, primrecSuccIdentity_82.1]; exact hl)

theorem oneIdentity_307 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1) :
    v ζ = 1 := by
  have h8Impl : v ζ ^ 8 = 1 := by rw [← map_pow, hz, Valuation.map_neg, map_one]
  rcases lt_trichotomy (v ζ) 1 with h | h | h
  · exact absurd h8Impl (ne_of_lt (pow_lt_one₀ zero_le h (by norm_num)))
  · exact h
  · exact absurd h8Impl (ne_of_gt (one_lt_pow₀ h (by norm_num)))

theorem maxIdentity_69 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation v b = max (max (v (b 0)) (v (b 1))) (max (v (b 2)) (v (b 3))) := by
  unfold maxCoordinateValuation
  rw [show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert, max_assoc]

theorem oneIdentityMaxIdentityEq_2 {F : Type} [Field F] (v : Valuation F Γ) (ζ : F) (hz : ζ ^ 8 = -1)
    (i : Fin 3)
    (a : Fin 4 → F) : maxCoordinateValuation v (evalEqZero_3 ζ i a) = maxCoordinateValuation v a := by
  have hu := oneIdentity_307 v ζ hz
  rw [maxIdentity_69, maxIdentity_69]
  fin_cases i <;> simp [evalEqZero_3, hu] <;> simp only [max_comm, max_left_comm]

theorem maxIdentity_267 {F : Type} [Field F] (v : Valuation F Γ) (b : Fin 4 → F) :
    smallerPairValuationRatio v b = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) / maxCoordinateValuation v b ^ 2 := by
  unfold smallerPairValuationRatio
  rw [maxIdentity_69]
  set x := max (v (b 0)) (v (b 1))
  set y := max (v (b 2)) (v (b 3))
  rcases eq_or_ne (max x y) 0 with h0 | h0
  · have hx : x = 0 := le_antisymm (h0 ▸ le_max_left x y) zero_le
    have hy : y = 0 := le_antisymm (h0 ▸ le_max_right x y) zero_le
    simp [hx, hy]
  rw [← min_mul_max x y, sq, ← div_div, mul_div_assoc, div_self h0, mul_one]

theorem primrecSuccEqZero_152 (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice) (hAnalyticAtLeMax : ForAllDataValCondition) {K F : Type} [Field K]
    [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (a : Fin 4 → F)
    (z : K) (X : Γ) (hz : z ^ 8 = -1) (hs : SubMatrixRelEqCases D a) (ht : Top S a (algebraMap K F z) X) (i : Fin 3)
    (hZImpl : MaxNonnegativeFullCondition D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X)
    (hF : ¬ FullImpl D S.finsuppStrictBound S.δ0 (evalEqZero_3 (algebraMap K F z) i a) X) (s : Bool)
    (hR : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)))
    (h2 : maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2)
    (hN : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 2 * X)
    (hA : (pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2) (hB : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8 ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) (i, s))) ^ 2 < X ^ 2)
    (hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) = X ^ 2) (algebraMapInProof_156 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ≤ S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (i, s)) ^ 8)
    (hS0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) = X)
    (hreg : ∀ d, S.w d (essFiniteTypeEqTrdeg D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ X ∧
      S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) ≤ S.finsuppStrictBound 2 * X ∧
      (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) (i, s)) < 1 → S.w d (lamInProof_63 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X) ∧
      (firstPairValuationRatio (S.w d) (existsFrameFlat (subMemSubmodule a (algebraMap K F z) (i, s))) < 1 →
        S.w d (lamInProof_67 D (subMemSubmodule a (algebraMap K F z) (i, s))) < S.finsuppStrictBound 2 * X))
    (hM : ¬ MatrixAlgCondition S a)
    (hLogLePow_14 : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 →
      0 ≤ primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a))
    (hx : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2) :
    ∀ d, primrecSucc (smallerPairValuationRatio (S.w d) (evalEqZero_3 (algebraMap K F z) i a) * maxWronskianRatio D (S.w d) a) = 0 := by
  have hz' : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  set b := evalEqZero_3 (algebraMap K F z) i a with hBEqMatrix
  have hsbImpl : SubMatrixRelEqCases D b := by
    have := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) S.small S.subgroupEquivIdentity hz' hs (i, false)).1
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hnA : ∀ v : Valuation F Γ, maxCoordinateValuation v b = maxCoordinateValuation v a := fun v =>
    oneIdentityMaxIdentityEq_2 v _ hz' i a
  obtain ⟨i0, -, hi0Impl⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun k => S.finsuppStrictBound (a k))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
  obtain ⟨j, hj0, hj⟩ : ∃ j, S.finsuppStrictBound (b j) = max (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) ∧
      ∀ v : Valuation F Γ, v (b j) ≤ max (v (b 0)) (v (b 1)) := by
    rcases le_total (S.finsuppStrictBound (b 0)) (S.finsuppStrictBound (b 1)) with h | h
    · exact ⟨1, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨0, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  obtain ⟨k, hk0Impl, hk⟩ : ∃ k, S.finsuppStrictBound (b k) = max (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) ∧
      ∀ v : Valuation F Γ, v (b k) ≤ max (v (b 2)) (v (b 3)) := by
    rcases le_total (S.finsuppStrictBound (b 2)) (S.finsuppStrictBound (b 3)) with h | h
    · exact ⟨3, (max_eq_right h).symm, fun v => le_max_right _ _⟩
    · exact ⟨2, (max_eq_left h).symm, fun v => le_max_left _ _⟩
  have hMdImpl : ∀ d, maxCoordinateValuation (S.w d) a = S.w d (a i0) := by
    intro d
    refine le_antisymm (Finset.sup_le fun l _ => ?_) (Finset.le_sup (f := fun k => S.w d (a k))
      (Finset.mem_univ i0))
    have hNeInProof : a i0 ≠ 0 := hs.ne i0
    obtain ⟨κ, hκ⟩ : ∃ κ : K, S.finsuppStrictBound (a l / a i0 - algebraMap K F κ) < 1 := by
      by_contra hc
      exact hM ⟨i0, l, hi0Impl.symm, fun c h => hc ⟨c, h⟩⟩
    have hy0 : S.finsuppStrictBound (a l / a i0) ≤ 1 := by
      rw [Valuation.map_div, div_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hNeInProof)),
        ← hi0Impl]
      exact Finset.le_sup (f := fun k => S.finsuppStrictBound (a k)) (Finset.mem_univ l)
    have hValueNonneg_22 : S.finsuppStrictBound (algebraMap K F κ) ≤ 1 := by
      have e : algebraMap K F κ = a l / a i0 - (a l / a i0 - algebraMap K F κ) := by ring
      rw [e]
      exact le_trans (Valuation.map_sub _ _ _) (max_le hy0 hκ.le)
    have distInProof_13 : S.w d (a l / a i0) ≤ 1 := by
      have e : a l / a i0 = (a l / a i0 - algebraMap K F κ) + algebraMap K F κ := by ring
      rw [e]
      exact le_trans (Valuation.map_add _ _ _)
        (max_le (oneStrictBound_137 S d _ hκ).le (by rw [algebraMapIdentity_27 S d κ]; exact hValueNonneg_22))
    have e : a l = a l / a i0 * a i0 := (div_mul_cancel₀ _ hNeInProof).symm
    show S.w d (a l) ≤ S.w d (a i0)
    rw [e, map_mul]
    exact mul_le_of_le_one_left' distInProof_13
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a i0) := hi0Impl
  have hSymbol_22 : coordinateWronskian D a q.1 q.2 ≠ 0 := by
    have h1 : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≠ 0 := (Valuation.ne_zero_iff _).mpr (hs.atTopAlgebraMap 0 1 (by decide))
    have h2 : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≤ S.finsuppStrictBound (coordinateWronskian D a q.1 q.2) := by
      rw [← hq]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ ((0, 1) : Fin 4 × Fin 4))
    intro h
    rw [h, map_zero] at h2
    exact h1 (le_antisymm h2 zero_le)
  set g := b j * b k * coordinateWronskian D a q.1 q.2 / a i0 ^ 4 with hgdef
  have hgne : g ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (hsbImpl.ne j) (hsbImpl.ne k)) hSymbol_22) (pow_ne_zero _ (hs.ne i0))
  have hP : ∀ v : Valuation F Γ, maxCoordinateValuation v a = v (a i0) →
      smallerPairValuationRatio v b * maxWronskianRatio D v a = max (v (b 0)) (v (b 1)) * max (v (b 2)) (v (b 3)) *
        (Finset.univ.sup fun q : Fin 4 × Fin 4 => v (coordinateWronskian D a q.1 q.2)) / v (a i0) ^ 4 := by
    intro v hvImpl
    rw [maxIdentity_267, maxWronskianRatio, hnA, hvImpl, div_mul_div_comm, ← pow_add]
  have hg : ∀ v : Valuation F Γ,
      v g = v (b j) * v (b k) * v (coordinateWronskian D a q.1 q.2) / v (a i0) ^ 4 := by
    intro v
    simp only [hgdef, map_div₀, map_mul, map_pow]
  have hg0 : S.finsuppStrictBound g = smallerPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a := by
    rw [hP S.finsuppStrictBound hn0Impl, hg, hj0, hk0Impl, hq]
  have hgd : ∀ d, S.w d g ≤ smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a := by
    intro d
    rw [hP (S.w d) (hMdImpl d), hg]
    apply div_le_div_of_nonneg_right _ zero_le
    exact mul_le_mul' (mul_le_mul' (hj _) (hk _))
      (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.w d (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ q))
  have hlg : ∀ d, logLeNatAbs (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a) = logLeNatAbs (S.w d g) := by
    intro d
    have hfl : withZeroMap (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a) =
        withZeroMap (smallerPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a) := by
      rw [map_mul, map_mul, ← monotoneIdentity_14, ← monotoneIdentity_14, ← monotoneIdentity_17,
        ← monotoneIdentity_17, monotoneIdentity_15]
    calc logLeNatAbs (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a)
        = logLeNatAbs (withZeroMap (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a)) := (eqOrNeMapZeroEq_2 _).symm
      _ = logLeNatAbs (withZeroMap (smallerPairValuationRatio S.finsuppStrictBound b * maxWronskianRatio D S.finsuppStrictBound a)) := by rw [hfl]
      _ = logLeNatAbs (S.finsuppStrictBound g) := by rw [eqOrNeMapZeroEq_2, hg0]
      _ = logLeNatAbs (S.w d g) := (S.size d g).symm
  have subgroupZMod_3 : ∀ d, primrecSucc (smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a) ≤ primrecSucc (S.w d g) := by
    intro d
    have hMem_25 : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hgne
    have hNatDegreeLeN : smallerPairValuationRatio (S.w d) b * maxWronskianRatio D (S.w d) a ≠ 0 := fun h =>
      hMem_25 (le_antisymm (h ▸ hgd d) zero_le)
    exact (valuationIffComap hMem_25 hNatDegreeLeN (hlg d).symm).mp (hgd d)
  have hnn : ∀ d, 0 ≤ primrecSucc (S.w d g) := fun d => le_trans (hLogLePow_14 d (hx d)) (subgroupZMod_3 d)
  intro d
  exact le_antisymm (primrecSuccEqZero_5 S g hnn d ▸ subgroupZMod_3 d) (hLogLePow_14 d (hx d))

end submoduleInProof_378

theorem submoduleInProof_378 : submoduleInProof_22 ForAllDataTopCondition := by
  intro arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax K F _ _ _ _ _ D S a z X hz hs ht i hZImpl hF
  obtain ⟨s, hR, h2, hN⟩ := id hZImpl
  have hA := submoduleInProof_378.nonnegativeLtPow_3 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
  have hB := submoduleInProof_378.algebraMapStrictBound_17 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN
  have hpos := submoduleInProof_378.powIdentity_29 D S.finsuppStrictBound S.δ0 _ X h2 hA hB.1 hB.2
  have algebraMapInProof_156 := submoduleInProof_378.algebraMapBound_42 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos
  have hS0 := submoduleInProof_378.algebraMapEqX_16 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hpos algebraMapInProof_156
  have hreg := (lt_or_eq_of_le algebraMapInProof_156).elim
    (fun hlt => submoduleInProof_378.lamLtAlgebraMap arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hlt)
    (fun heq => submoduleInProof_378.lamLtAlgebraMap_2 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 heq)
  have hM := submoduleInProof_378.notAlgebraMapSmall arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hreg
  refine ⟨hM, submoduleInProof_378.fullAlgebraMap arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN, fun hLogLePow_14 => ?_⟩
  have hx : ∀ d, xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = X ^ 2 := fun d =>
    le_antisymm (ht.1.2.2.2 d)
      (submoduleInProof_378.powLeAlgebraMap arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hreg hM hLogLePow_14 d)
  exact fun d => ⟨hx d,
    submoduleInProof_378.primrecSuccEqZero_152 arithmeticAllDegreesForm pderivInProof_11 hAnalyticAtLeMax D S a z X hz hs ht i hZImpl hF s hR h2 hN hA hB hpos algebraMapInProof_156 hS0 hreg hM hLogLePow_14 hx d⟩

end Arithmetic.FourTermEighthPowers
