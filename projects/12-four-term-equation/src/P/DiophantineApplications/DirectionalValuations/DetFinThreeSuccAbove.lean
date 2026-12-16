import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

def multiplicativeInProof_7 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).1, map_zero' := rfl, map_add' := fun _ _ => rfl }

def withZeroMultiplicative_3 : Γ →*₀ WithZero (Multiplicative ℝ) := WithZero.map' multiplicativeInProof_7

def multiplicativeInProof_5 : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative ℤ :=
  AddMonoidHom.toMultiplicative
    { toFun := fun x => (ofLex x).2, map_zero' := rfl, map_add' := fun _ _ => rfl }

def withZeroMultiplicative_9 : Γ →*₀ WithZero (Multiplicative ℤ) := WithZero.map' multiplicativeInProof_5

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3
local notation "O" => withZeroMultiplicative_9

lemma monotoneInProof_35 : Monotone L := by
  apply WithZero.map'_mono
  intro x y h
  change (ofLex (Multiplicative.toAdd x)).1 ≤ (ofLex (Multiplicative.toAdd y)).1
  have h' : Multiplicative.toAdd x ≤ Multiplicative.toAdd y := h
  rcases (Prod.Lex.le_iff).1 h' with h1 | ⟨h1, _⟩
  · exact h1.le
  · exact h1.le

lemma maxIdentity_118 (x y : Γ) : L (max x y) = max (L x) (L y) := monotoneInProof_35.map_max

lemma supIdentity_21 {β : Type*} (s : Finset β) (f : β → Γ) : L (s.sup f) = s.sup (fun b => L (f b)) := by
  have := Finset.apply_sup_eq_sup_comp (s := s) (f := f) (L : Γ → WithZero (Multiplicative ℝ))
    (fun x y => maxIdentity_118 x y) (map_zero L)
  exact this

lemma iffWithZeroRecZeroCoe_3 {x : Γ} : L x = 0 ↔ x = 0 := by
  constructor
  · intro h
    induction x using WithZero.recZeroCoe with
    | zero => rfl
    | coe u => simp [withZeroMultiplicative_3] at h
  · rintro rfl; exact map_zero L

def Z (x : Γ) : Prop := O x = 0 ∨ O x = 1

lemma inlMapZero_3 : Z 0 := Or.inl (map_zero O)
lemma inrMapOne : Z 1 := Or.inr (map_one O)
lemma unfoldMapMul_2 {x y : Γ} (hx : Z x) (hy : Z y) : Z (x * y) := by
  unfold Z at *; rw [map_mul]
  rcases hx with h | h <;> rcases hy with h' | h' <;> simp [h, h']
lemma unfoldMapInv {x : Γ} (hx : Z x) : Z x⁻¹ := by
  unfold Z at *; rw [map_inv₀]
  rcases hx with h | h <;> simp [h]
lemma divEqMulInvSucc {x y : Γ} (hx : Z x) (hy : Z y) : Z (x / y) := by
  rw [div_eq_mul_inv]; exact unfoldMapMul_2 hx (unfoldMapInv hy)
lemma succPowSucc_15 {x : Γ} (hx : Z x) (n : ℕ) : Z (x ^ n) := by
  induction n with
  | zero => simpa using inrMapOne
  | succ n ih => rw [pow_succ]; exact unfoldMapMul_2 ih hx
lemma maxInProof_69 {x y : Γ} (hx : Z x) (hy : Z y) : Z (max x y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx
lemma supInProof_3 {β : Type*} (s : Finset β) (f : β → Γ) (h : ∀ b, Z (f b)) : Z (s.sup f) :=
  Finset.sup_induction inlMapZero_3 (fun _ h1 _ h2 => maxInProof_69 h1 h2) (fun b _ => h b)

lemma withZeroRecZeroCoe {x : Γ} (h : primrecSucc x = 0) : Z x := by
  induction x using WithZero.recZeroCoe with
  | zero => exact inlMapZero_3
  | coe u =>
    right
    simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h
    simp only [withZeroMultiplicative_9, WithZero.map'_coe]
    congr 1

lemma withZeroRecZeroCoeLt {x y : Γ} (hx : Z x) (hy : Z y) (h : x < y) : L x < L y := by
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd h (not_lt_zero (a := x))
  | coe v =>
    induction x using WithZero.recZeroCoe with
    | zero =>
      rw [map_zero]
      exact zero_lt_iff.mpr (fun h0 => by simpa using iffWithZeroRecZeroCoe_3.mp h0)
    | coe u =>
      simp only [withZeroMultiplicative_3, WithZero.map'_coe, WithZero.coe_lt_coe]
      rw [WithZero.coe_lt_coe] at h
      rcases hx with hx | hx
      · simp [withZeroMultiplicative_9] at hx
      rcases hy with hy | hy
      · simp [withZeroMultiplicative_9] at hy
      simp only [withZeroMultiplicative_9, WithZero.map'_coe] at hx hy
      have hx' : multiplicativeInProof_5 u = 1 := by exact_mod_cast hx
      have hy' : multiplicativeInProof_5 v = 1 := by exact_mod_cast hy
      have h' : Multiplicative.toAdd u < Multiplicative.toAdd v := h
      rcases Prod.Lex.lt_iff.1 h' with h1 | ⟨_, h2⟩
      · exact h1
      · exfalso
        have e1 : (ofLex (Multiplicative.toAdd u)).2 = 0 := congrArg Multiplicative.toAdd hx'
        have e2 : (ofLex (Multiplicative.toAdd v)).2 = 0 := congrArg Multiplicative.toAdd hy'
        rw [e1, e2] at h2; exact lt_irrefl _ h2

lemma xLtY_7 {x y : Γ} (h : L x < L y) : x < y := by
  by_contra h'
  exact absurd (monotoneInProof_35 (not_lt.mp h')) (not_le.mpr h)

lemma withZeroRecZeroCoeEq {x y : Γ} (h0 : x = 0 ↔ y = 0) (h : logLeNatAbs x = logLeNatAbs y) : L x = L y := by
  induction x using WithZero.recZeroCoe with
  | zero => rw [h0.mp rfl]
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (h0.mpr rfl) (WithZero.coe_ne_zero)
    | coe v =>
      simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h
      simp only [withZeroMultiplicative_3, WithZero.map'_coe]
      congr 1

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma supIdentityEq_2 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (maxCoordinateValuation w' a) = L (maxCoordinateValuation w a) := by
  simp only [maxCoordinateValuation, supIdentity_21, H]

lemma mapDivMapPowEq (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (maxWronskianRatio D w' a) = L (maxWronskianRatio D w a) := by
  simp only [maxWronskianRatio, map_div₀, map_pow, supIdentity_21, H, supIdentityEq_2 w w' H]

lemma nonnegativeIdentity_28 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (pairedWronskianRatio D w' a) = L (pairedWronskianRatio D w a) := by
  simp only [pairedWronskianRatio, map_div₀, map_pow, maxIdentity_118, H, supIdentityEq_2 w w' H]

lemma mapDivMaxIdentityEq (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (firstPairValuationRatio w' a) = L (firstPairValuationRatio w a) := by
  simp only [firstPairValuationRatio, map_div₀, maxIdentity_118, H, supIdentityEq_2 w w' H]

lemma mapDivMapPowEq_4 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (eighthPowerGapRatio w' a) = L (eighthPowerGapRatio w a) := by
  simp only [eighthPowerGapRatio, map_div₀, map_pow, H, supIdentityEq_2 w w' H]

lemma mapDivMapPowEq_2 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (firstWronskianRatio D w' a) = L (firstWronskianRatio D w a) := by
  simp only [firstWronskianRatio, map_div₀, map_pow, H, supIdentityEq_2 w w' H]

lemma mapDivMapMulEq (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (a : Fin 4 → F) :
    L (weightedWronskianRatio D w' a) = L (weightedWronskianRatio D w a) := by
  simp only [weightedWronskianRatio, map_div₀, map_mul, map_pow, maxIdentity_118, mapDivMapPowEq w w' H, mapDivMapPowEq_4 w w' H, mapDivMaxIdentityEq w w' H, H]

variable (w : Valuation F Γ) (hw : ∀ g, Z (w g))
include hw

lemma supNonnegative_2 (a : Fin 4 → F) : Z (maxCoordinateValuation w a) := supInProof_3 _ _ fun _ => hw _
lemma supSupNonnegative (a : Fin 4 → F) : Z (maxWronskianRatio D w a) :=
  divEqMulInvSucc (supInProof_3 _ _ fun _ => hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma nonnegativeInProof_8 (a : Fin 4 → F) : Z (pairedWronskianRatio D w a) := divEqMulInvSucc (maxInProof_69 (hw _) (hw _)) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma maxSupNonnegative (a : Fin 4 → F) : Z (firstPairValuationRatio w a) := divEqMulInvSucc (maxInProof_69 (hw _) (hw _)) (supNonnegative_2 w hw a)
lemma supNonnegative (a : Fin 4 → F) : Z (eighthPowerGapRatio w a) := divEqMulInvSucc (hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma supNonnegativeSup (a : Fin 4 → F) : Z (firstWronskianRatio D w a) := divEqMulInvSucc (hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma supNonnegativeSup_2 (δ : F → F) (a : Fin 4 → F) (k : Fin 4) : Z (scaledMinorValuationRatio D w δ a k) :=
  divEqMulInvSucc (hw _) (succPowSucc_15 (supNonnegative_2 w hw a) _)
lemma supInProof_4 (δ : F → F) (a : Fin 4 → F) : Z (maxScaledMinorRatio D w δ a) := supInProof_3 _ _ fun k => supNonnegativeSup_2 w hw δ a k

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma mapDivMapPowEq_3 (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F)
    (k : Fin 4) : L (scaledMinorValuationRatio D w' δ a k) = L (scaledMinorValuationRatio D w δ a k) := by
  simp only [scaledMinorValuationRatio, map_div₀, map_pow, H, supIdentityEq_2 w w' H]

lemma supIdentityEq (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a : Fin 4 → F) :
    L (maxScaledMinorRatio D w' δ a) = L (maxScaledMinorRatio D w δ a) := by
  simp only [maxScaledMinorRatio, supIdentity_21, mapDivMapPowEq_3 w w' H]

def σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma finCasesEq_10 (b : Fin 4 → F) (i : Fin 4) : existsFrameFlat b i = b (σ i) := by
  fin_cases i <;> rfl

lemma iIdentity_6 (i : Fin 4) : σ (σ i) = i := by fin_cases i <;> rfl

lemma aIdentity_28 (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext i; rw [finCasesEq_10, finCasesEq_10, iIdentity_6]

lemma unfoldLeAntisymmEq (w : Valuation F Γ) (b : Fin 4 → F) : maxCoordinateValuation w (existsFrameFlat b) = maxCoordinateValuation w b := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · exact Finset.sup_le fun i _ => by
      rw [finCasesEq_10]; exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ _)
  · exact Finset.sup_le fun i _ => by
      have : b i = existsFrameFlat b (σ i) := by rw [finCasesEq_10, iIdentity_6]
      rw [this]; exact Finset.le_sup (f := fun i => w (existsFrameFlat b i)) (Finset.mem_univ _)

lemma equivPermIdentity_10 (b : Fin 4 → F) (i j : Fin 4) : coordinateWronskian D (existsFrameFlat b) i j = coordinateWronskian D b (σ i) (σ j) := by
  simp only [coordinateWronskian, finCasesEq_10]

lemma unfoldLeAntisymmEq_2 (w : Valuation F Γ) (b : Fin 4 → F) : maxWronskianRatio D w (existsFrameFlat b) = maxWronskianRatio D w b := by
  unfold maxWronskianRatio
  rw [unfoldLeAntisymmEq]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [equivPermIdentity_10]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))
  · exact Finset.sup_le fun q _ => by
      have : coordinateWronskian D b q.1 q.2 = coordinateWronskian D (existsFrameFlat b) (σ q.1) (σ q.2) := by rw [equivPermIdentity_10, iIdentity_6, iIdentity_6]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (existsFrameFlat b) q.1 q.2))
        (Finset.mem_univ (σ q.1, σ q.2))

lemma matrixDetFinThreeEq (δ : F → F) (b : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat b) 2 = scaledDifferentialMinor D δ b 0 := by
  simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring_nf
  try simp

lemma subEqMul_13 (δ δ' : F → F) (φ : F) (a : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ' a k - scaledDifferentialMinor D δ a k = 4 * deletedCoordinateMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
  fin_cases k <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring

lemma succAboveIdentity_3 (a e : Fin 4 → F) (k : Fin 4) : deletedCoordinateMinor D a e k =
    e (k.succAbove 0) * coordinateWronskian D a (k.succAbove 1) (k.succAbove 2) -
    e (k.succAbove 1) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 2) +
    e (k.succAbove 2) * coordinateWronskian D a (k.succAbove 0) (k.succAbove 1) := by
  simp [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]
  ring

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma leSupMemUnivLe (w : Valuation F Γ) (a : Fin 4 → F) (i : Fin 4) : w (a i) ≤ maxCoordinateValuation w a :=
  Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)

lemma valueNeZero_157 (w : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0) : maxCoordinateValuation w a ≠ 0 := by
  intro h
  have := leSupMemUnivLe w a 0
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact ha 0 this

lemma powBoundInProof_53 (w : Valuation F Γ) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D a i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  unfold maxWronskianRatio
  rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (i, j))

lemma oneBound_480 (w : Valuation F Γ) (a : Fin 4 → F) : firstPairValuationRatio w a ≤ 1 := by
  unfold firstPairValuationRatio
  by_cases hn : maxCoordinateValuation w a = 0
  · rw [hn, div_zero]; exact zero_le
  · rw [div_le_one₀ (zero_lt_iff.mpr hn)]
    exact max_le (leSupMemUnivLe w a 0) (leSupMemUnivLe w a 1)

lemma divEqMulInvMulLeMulLeftLe_4 {x y n : Γ} (h : x ≤ y) : x / n ≤ y / n := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_le_mul_left h _

lemma nonnegativeBound_14 (w : Valuation F Γ) (a : Fin 4 → F) : firstWronskianRatio D w a ≤ pairedWronskianRatio D w a :=
  divEqMulInvMulLeMulLeftLe_4 (le_max_left _ _)

lemma nonnegativeBound_17 (w : Valuation F Γ) (b : Fin 4 → F) : firstWronskianRatio D w (existsFrameFlat b) ≤ pairedWronskianRatio D w b := by
  unfold firstWronskianRatio pairedWronskianRatio
  rw [unfoldLeAntisymmEq, equivPermIdentity_10]
  exact divEqMulInvMulLeMulLeftLe_4 (le_max_right _ _)

lemma leSupMemUnivLe_7 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (k : Fin 4) :
    scaledMinorValuationRatio D w δ a k ≤ maxScaledMinorRatio D w δ a :=
  Finset.le_sup (f := scaledMinorValuationRatio D w δ a) (Finset.mem_univ k)

lemma unfoldEqInProof_66 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    scaledMinorValuationRatio D w δ (existsFrameFlat b) 2 = scaledMinorValuationRatio D w δ b 0 := by
  unfold scaledMinorValuationRatio; rw [matrixDetFinThreeEq, unfoldLeAntisymmEq]

lemma maxBound_89 {x y c n : Γ} (hn : n ≠ 0) (h : x ≤ max y (c * n)) : x / n ≤ max (y / n) c := by
  rcases le_max_iff.mp h with h | h
  · exact le_trans (divEqMulInvMulLeMulLeftLe_4 h) (le_max_left _ _)
  · refine le_trans (divEqMulInvMulLeMulLeftLe_4 h) ?_
    rw [mul_div_cancel_right₀ _ hn]; exact le_max_right _ _

lemma mulIdentity_213 (w : Valuation F Γ) : w 8 = w 4 * w 2 := by
  rw [← map_mul]; norm_num

lemma logLeMax (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (k : Fin 4) :
    w (scaledDifferentialMinor D δ' a k) ≤ max (w (scaledDifferentialMinor D δ a k)) (w 8 * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by
  have e := subEqMul_13 (D := D) δ δ' φ a k
  have e' : scaledDifferentialMinor D δ' a k =
      scaledDifferentialMinor D δ a k + 4 * deletedCoordinateMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) k := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, succAboveIdentity_3]
  have hb : ∀ i j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * coordinateWronskian D a j l) ≤
      w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by
    intro i j l
    rw [map_mul]
    calc _ ≤ (w 2 * maxCoordinateValuation w a) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (leSupMemUnivLe w a i) _)) (powBoundInProof_53 w a hn j l)
      _ = w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
  calc w 4 * _ ≤ w 4 * (w 2 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _))
          (hb _ _ _)) _
    _ = w 8 * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [mulIdentity_213]; ac_rfl

lemma maxBound_110 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (k : Fin 4) :
    scaledMinorValuationRatio D w δ' a k ≤ max (scaledMinorValuationRatio D w δ a k) (w 8 * maxWronskianRatio D w a) := by
  unfold scaledMinorValuationRatio
  apply maxBound_89 (pow_ne_zero _ hn)
  exact logLeMax w δ δ' φ hc a hn k

lemma maxBound_173 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) :
    maxScaledMinorRatio D w δ' a ≤ max (maxScaledMinorRatio D w δ a) (w 8 * maxWronskianRatio D w a) :=
  Finset.sup_le fun k _ => le_trans (maxBound_110 w δ δ' φ hc a hn k)
    (max_le_max (leSupMemUnivLe_7 w δ a k) le_rfl)

lemma addIdentity_717 (a e : Fin 4 → F) :
    deletedCoordinateMinor D a e 2 = e 0 * coordinateWronskian D a 1 3 - e 1 * coordinateWronskian D a 0 3 + e 3 * coordinateWronskian D a 0 1 := by
  rw [succAboveIdentity_3]; rfl

lemma maxBound_68 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) :
    scaledMinorValuationRatio D w δ' a 2 ≤ max (scaledMinorValuationRatio D w δ a 2) (w 8 * max (firstPairValuationRatio w a * maxWronskianRatio D w a) (firstWronskianRatio D w a)) := by
  unfold scaledMinorValuationRatio
  apply maxBound_89 (pow_ne_zero _ hn)
  have e := subEqMul_13 (D := D) δ δ' φ a 2
  have e' : scaledDifferentialMinor D δ' a 2 =
      scaledDifferentialMinor D δ a 2 + 4 * deletedCoordinateMinor D a (fun i => δ' (a i) - δ (a i) - φ * D (a i)) 2 := by
    rw [← e]; ring
  rw [e']
  refine le_trans (Valuation.map_add _ _ _) (max_le_max le_rfl ?_)
  rw [map_mul, addIdentity_717]
  set M := max (firstPairValuationRatio w a * maxWronskianRatio D w a) (firstWronskianRatio D w a)
  have hem : firstPairValuationRatio w a * maxCoordinateValuation w a = max (w (a 0)) (w (a 1)) := by unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  have hpn : firstWronskianRatio D w a * maxCoordinateValuation w a ^ 2 = w (coordinateWronskian D a 0 1) := by
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hs : ∀ i, i = 0 ∨ i = 1 → ∀ j l, w ((δ' (a i) - δ (a i) - φ * D (a i)) * coordinateWronskian D a j l) ≤
      w 2 * (M * maxCoordinateValuation w a ^ 3) := by
    intro i hi j l
    rw [map_mul]
    have hai : w (a i) ≤ firstPairValuationRatio w a * maxCoordinateValuation w a := by
      rw [hem]; rcases hi with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    calc _ ≤ (w 2 * (firstPairValuationRatio w a * maxCoordinateValuation w a)) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right hai _)) (powBoundInProof_53 w a hn j l)
      _ = w 2 * ((firstPairValuationRatio w a * maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * maxCoordinateValuation w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
  have h3 : w ((δ' (a 3) - δ (a 3) - φ * D (a 3)) * coordinateWronskian D a 0 1) ≤ w 2 * (M * maxCoordinateValuation w a ^ 3) := by
    rw [map_mul, ← hpn]
    calc _ ≤ (w 2 * maxCoordinateValuation w a) * (firstWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (le_trans (hc _) (mul_le_mul_right (leSupMemUnivLe w a 3) _)) le_rfl
      _ = w 2 * (firstWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by rw [pow_succ' _ 2]; ac_rfl
      _ ≤ w 2 * (M * maxCoordinateValuation w a ^ 3) := mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  calc w 4 * _ ≤ w 4 * (w 2 * (M * maxCoordinateValuation w a ^ 3)) :=
        mul_le_mul_right (Valuation.map_add_le _ (Valuation.map_sub_le _ (hs 0 (Or.inl rfl) _ _)
          (hs 1 (Or.inr rfl) _ _)) h3) _
    _ = w 8 * M * maxCoordinateValuation w a ^ 3 := by rw [mulIdentity_213]; ac_rfl

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma oneStrictBound_43 (w : Valuation F Γ) (h2 : w 2 < 1) : w 8 < 1 := by
  have : (8 : F) = 2 ^ 3 := by norm_num
  rw [this, map_pow]; exact pow_lt_one₀ zero_le h2 (by norm_num)

lemma aevalMembership_14 (finsuppStrictBound w' : Valuation F Γ) (δ0 δ' : F → F) (φ : F) (hZImpl : ∀ g, Z (finsuppStrictBound g))
    (H : ∀ g, L (w' g) = L (finsuppStrictBound g)) (hc : ∀ g, finsuppStrictBound (δ' g - δ0 g - φ * D g) ≤ finsuppStrictBound 2 * finsuppStrictBound g)
    (h2 : finsuppStrictBound 2 < 1) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (R : ToMultisetCondition D finsuppStrictBound δ0 b) :
    ToMultisetCondition D w' δ' b ∨ (¬ firstPairValuationRatio finsuppStrictBound b < 1 ∧ ToMultisetCondition D w' δ' (existsFrameFlat b)) := by
  have hn : maxCoordinateValuation finsuppStrictBound b ≠ 0 := valueNeZero_157 finsuppStrictBound b hb
  have h8Impl := oneStrictBound_43 finsuppStrictBound h2
  unfold ToMultisetCondition at R
  split_ifs at R with hem
  · obtain ⟨r1, r2⟩ := R
    left; unfold ToMultisetCondition
    have symbolInProof_4 : firstPairValuationRatio w' b < 1 := by
      apply xLtY_7
      rw [mapDivMaxIdentityEq finsuppStrictBound w' H, map_one]
      simpa using withZeroRecZeroCoeLt (maxSupNonnegative finsuppStrictBound hZImpl b) inrMapOne hem
    rw [if_pos symbolInProof_4]
    have hpos : 0 < firstPairValuationRatio finsuppStrictBound b * maxWronskianRatio D finsuppStrictBound b := lt_of_le_of_lt zero_le r1
    refine ⟨?_, ?_⟩
    · apply xLtY_7
      rw [mapDivMapPowEq_2 finsuppStrictBound w' H, map_mul, mapDivMaxIdentityEq finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H, ← map_mul]
      exact withZeroRecZeroCoeLt (supNonnegativeSup finsuppStrictBound hZImpl b) (unfoldMapMul_2 (maxSupNonnegative finsuppStrictBound hZImpl b) (supSupNonnegative finsuppStrictBound hZImpl b)) r1
    · have hm : scaledMinorValuationRatio D finsuppStrictBound δ' b 2 < firstPairValuationRatio finsuppStrictBound b * maxWronskianRatio D finsuppStrictBound b := by
        refine lt_of_le_of_lt (maxBound_68 finsuppStrictBound δ0 δ' φ hc b hn) (max_lt r2 ?_)
        rw [max_eq_left r1.le]
        exact mul_lt_of_lt_one_left hpos h8Impl
      apply xLtY_7
      rw [mapDivMapPowEq_3 finsuppStrictBound w' H, map_mul, mapDivMaxIdentityEq finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H, ← map_mul]
      exact withZeroRecZeroCoeLt (supNonnegativeSup_2 finsuppStrictBound hZImpl δ' b 2) (unfoldMapMul_2 (maxSupNonnegative finsuppStrictBound hZImpl b) (supSupNonnegative finsuppStrictBound hZImpl b)) hm
  · obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ := R
    have e1 : firstPairValuationRatio finsuppStrictBound b = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp hem)
    have hep : 0 < maxWronskianRatio D finsuppStrictBound b := lt_of_le_of_lt zero_le r2
    have hjm : maxScaledMinorRatio D finsuppStrictBound δ' b < maxWronskianRatio D finsuppStrictBound b :=
      lt_of_le_of_lt (maxBound_173 finsuppStrictBound δ0 δ' φ hc b hn) (max_lt addBound (mul_lt_of_lt_one_left hep h8Impl))
    have hMapOneIdentity_3 : L (firstPairValuationRatio w' b) = 1 := by rw [mapDivMaxIdentityEq finsuppStrictBound w' H, e1, map_one]
    have hMapOneIdentity_4 : L (firstPairValuationRatio w' (existsFrameFlat b)) = 1 := by rw [mapDivMaxIdentityEq finsuppStrictBound w' H, tendstoGtAtTop, map_one]
    have hNonnegativeEqBy_10 : L (pairedWronskianRatio D w' b) < L (maxWronskianRatio D w' b) := by
      rw [nonnegativeIdentity_28 finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H]; exact withZeroRecZeroCoeLt (nonnegativeInProof_8 finsuppStrictBound hZImpl b) (supSupNonnegative finsuppStrictBound hZImpl b) r2
    have hByIdentity_394 : L (maxScaledMinorRatio D w' δ' b) < L (maxWronskianRatio D w' b) := by
      rw [supIdentityEq finsuppStrictBound w' H, mapDivMapPowEq finsuppStrictBound w' H]; exact withZeroRecZeroCoeLt (supInProof_4 finsuppStrictBound hZImpl δ' b) (supSupNonnegative finsuppStrictBound hZImpl b) hjm
    have hNonnegativeEqMonotone : L (firstWronskianRatio D w' b) ≤ L (pairedWronskianRatio D w' b) := monotoneInProof_35 (nonnegativeBound_14 w' b)
    have hMonotoneIdentity_6 : L (scaledMinorValuationRatio D w' δ' b 2) ≤ L (maxScaledMinorRatio D w' δ' b) := monotoneInProof_35 (leSupMemUnivLe_7 w' δ' b 2)
    by_cases hb1 : firstPairValuationRatio w' b < 1
    · left; unfold ToMultisetCondition; rw [if_pos hb1]
      constructor
      · apply xLtY_7; rw [map_mul, hMapOneIdentity_3, one_mul]; exact lt_of_le_of_lt hNonnegativeEqMonotone hNonnegativeEqBy_10
      · apply xLtY_7; rw [map_mul, hMapOneIdentity_3, one_mul]; exact lt_of_le_of_lt hMonotoneIdentity_6 hByIdentity_394
    · by_cases hx1 : firstPairValuationRatio w' (existsFrameFlat b) = 1
      · left; unfold ToMultisetCondition; rw [if_neg hb1]
        refine ⟨hx1, ?_, xLtY_7 hNonnegativeEqBy_10, xLtY_7 hByIdentity_394⟩
        apply xLtY_7
        rw [mapDivMapPowEq_4 finsuppStrictBound w' H, map_one]
        simpa using withZeroRecZeroCoeLt (supNonnegative finsuppStrictBound hZImpl b) inrMapOne r1
      · right
        refine ⟨hem, ?_⟩
        have hx : firstPairValuationRatio w' (existsFrameFlat b) < 1 := lt_of_le_of_ne (oneBound_480 _ _) hx1
        unfold ToMultisetCondition; rw [if_pos hx, unfoldLeAntisymmEq_2]
        constructor
        · apply xLtY_7; rw [map_mul, hMapOneIdentity_4, one_mul]
          exact lt_of_le_of_lt (monotoneInProof_35 (nonnegativeBound_17 w' b)) hNonnegativeEqBy_10
        · apply xLtY_7; rw [map_mul, hMapOneIdentity_4, one_mul, unfoldEqInProof_66]
          exact lt_of_le_of_lt (monotoneInProof_35 (leSupMemUnivLe_7 w' δ' b 0)) hByIdentity_394

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

lemma withZeroRecZeroCoeEq_3 {x y : Γ} (h : L x = L y) : logLeNatAbs x = logLeNatAbs y := by
  induction x using WithZero.recZeroCoe with
  | zero =>
    induction y using WithZero.recZeroCoe with
    | zero => rfl
    | coe v => exact absurd (iffWithZeroRecZeroCoe_3.mp (by rw [← h, map_zero])) WithZero.coe_ne_zero
  | coe u =>
    induction y using WithZero.recZeroCoe with
    | zero => exact absurd (iffWithZeroRecZeroCoe_3.mp (by rw [h, map_zero])) WithZero.coe_ne_zero
    | coe v =>
      simp only [withZeroMultiplicative_3, WithZero.map'_coe, WithZero.coe_inj] at h
      simp only [logLeNatAbs, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe]
      exact congrArg Multiplicative.toAdd h

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma notTrueFalseEqTrueEq (a : Fin 4 → F) (ζ : F) (i : Fin 3) (s : Bool) :
    subMemSubmodule a ζ (i, !s) = existsFrameFlat (subMemSubmodule a ζ (i, s)) := by
  cases s
  · rfl
  · simp only [subMemSubmodule, resultantIffRoots, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    rw [aIdentity_28]

lemma finCasesMatrixEq (δ : F → F) (b : Fin 4 → F) (k : Fin 4) :
    scaledDifferentialMinor D δ (existsFrameFlat b) k = scaledDifferentialMinor D δ b (σ k) := by
  fin_cases k <;> simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove, σ] <;> ring_nf <;>
    try simp

lemma unfoldLeAntisymmEq_56 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) :
    maxScaledMinorRatio D w δ (existsFrameFlat b) = maxScaledMinorRatio D w δ b := by
  have e : ∀ k, scaledMinorValuationRatio D w δ (existsFrameFlat b) k = scaledMinorValuationRatio D w δ b (σ k) := by
    intro k; unfold scaledMinorValuationRatio; rw [finCasesMatrixEq, unfoldLeAntisymmEq]
  unfold maxScaledMinorRatio
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact leSupMemUnivLe_7 w δ b _
  · exact Finset.sup_le fun k _ => by
      rw [← iIdentity_6 k, ← e]; exact leSupMemUnivLe_7 w δ (existsFrameFlat b) _

lemma nonnegativeIdentity_5 (w : Valuation F Γ) (b : Fin 4 → F) : pairedWronskianRatio D w (existsFrameFlat b) = pairedWronskianRatio D w b := by
  unfold pairedWronskianRatio; rw [unfoldLeAntisymmEq, equivPermIdentity_10, equivPermIdentity_10, max_comm]; rfl

lemma unfoldEqInProof_12 (w : Valuation F Γ) (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    eighthPowerGapRatio w (existsFrameFlat b) = eighthPowerGapRatio w b := by
  unfold eighthPowerGapRatio; rw [unfoldLeAntisymmEq]
  congr 2
  unfold eighthPowerDifference
  simp only [finCasesEq_10]
  change b 2 ^ 8 - b 3 ^ 8 = b 0 ^ 8 - b 1 ^ 8
  linear_combination -hb

lemma unfoldIfNeg_2 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F)
    (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) (R : ToMultisetCondition D w δ b) (hem : ¬ firstPairValuationRatio w b < 1) :
    ToMultisetCondition D w δ (existsFrameFlat b) := by
  unfold ToMultisetCondition at R ⊢
  rw [if_neg hem] at R
  obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ := R
  rw [if_neg (by rw [tendstoGtAtTop]; exact lt_irrefl 1), aIdentity_28, unfoldEqInProof_12 w b hb, nonnegativeIdentity_5,
    unfoldLeAntisymmEq_2, unfoldLeAntisymmEq_56]
  exact ⟨le_antisymm (oneBound_480 _ _) (not_lt.mp hem), r1, r2, addBound⟩

lemma nonnegativeNeZero (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) : pairedWronskianRatio D w b ≠ 0 := by
  unfold pairedWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_157 w b hs.ne))
  intro h
  have := le_max_left (w (coordinateWronskian D b 0 1)) (w (coordinateWronskian D b 2 3))
  rw [h, le_zero_iff, Valuation.zero_iff] at this
  exact hs.atTopAlgebraMap 0 1 (by decide) this

lemma valueNeZero_346 (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) : firstWronskianRatio D w b ≠ 0 := by
  unfold firstWronskianRatio
  refine div_ne_zero ?_ (pow_ne_zero _ (valueNeZero_157 w b hs.ne))
  rw [Ne, Valuation.zero_iff]; exact hs.atTopAlgebraMap 0 1 (by decide)

lemma valueNeZero_266 (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) : maxWronskianRatio D w b ≠ 0 := by
  intro h
  have := powBoundInProof_53 (D := D) w b (valueNeZero_157 w b hs.ne) 0 1
  rw [h, zero_mul, le_zero_iff, Valuation.zero_iff] at this
  exact hs.atTopAlgebraMap 0 1 (by decide) this

lemma valueNeZero_600 (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) :
    maxNonnegative_3 D w δ b ≠ 0 := by
  have h : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (nonnegativeNeZero w b hs) (valueNeZero_266 w b hs))
  have hle : (pairedWronskianRatio D w b * maxWronskianRatio D w b) ^ 2 ≤ maxNonnegative_3 D w δ b := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  intro h0
  rw [h0, le_zero_iff] at hle
  exact h hle

lemma valueNeZero_387 (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (ha : SubMatrixRelEqCases D a)
    (hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a ζ q)) : xi2 D w δ a ζ ≠ 0 := by
  unfold xi2
  split_ifs with h1 h2
  · exact valueNeZero_600 w δ _ (hs _)
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (mul_ne_zero (valueNeZero_346 w _ (hs _)) (valueNeZero_266 w a ha))
  · refine pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _)))
    exact zero_lt_iff.mpr (valueNeZero_266 w a ha)

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

def RealRangeCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) → ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
  eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 8 →
  logLeNatAbs (maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) =
    logLeNatAbs (maxNonnegative_3 D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))

def SearchProcedureCondition_2 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

theorem reduce (hI : RealRangeCondition) (hO : SearchProcedureCondition_2) : AlgPlaceMaxCondition := by
  intro arithmeticAllDegreesForm hC K F _ _ _ _ _ D S a z X hz ha
  show _ ∧ _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ d g, L (S.w d g) = L (S.finsuppStrictBound g) := fun d g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : ∀ d, S.w d 2 < 1 := fun d => xLtY_7 (by
    rw [H d, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have hC0Impl := hC K F D S.finsuppStrictBound S.δ0 a (algebraMap K F z) h2 S.subgroupEquivIdentity hζ ha
  have carrierInProof_16 := fun d => hC K F D (S.w d) (S.δ d) a (algebraMap K F z) (h2InProof_3 d) (S.ap d) hζ ha
  have hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q => (hC0Impl q).1
  have hcomp : ∀ d, ∃ φ : F, ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro d
    obtain ⟨φ, hφ⟩ := S.compat d
    exact ⟨φ, fun g => by have := hφ g; rwa [Nat.cast_ofNat] at this⟩
  refine ⟨valueNeZero_387 _ _ a _ ha hs, fun d => ⟨valueNeZero_387 _ _ a _ ha hs, ?_, ?_⟩⟩
  · obtain ⟨φ, hc⟩ := hcomp d
    have key : ∀ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) →
        ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
        logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) =
          logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
      intro q tendstoGtAtTop fractionRingAlgebraMap
      rw [((carrierInProof_16 d) q).2 fractionRingAlgebraMap |>.1, (hC0Impl q).2 tendstoGtAtTop |>.1]
      by_cases hnb :
          eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 8
      · exact hI K F D S a z d q hz ha arithmeticAllDegreesForm hC tendstoGtAtTop fractionRingAlgebraMap hnb
      · have hNbNonneg :
            ¬ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8 := by
          intro h
          apply hnb
          apply xLtY_7
          rw [mapDivMapPowEq_4 _ _ (H d), map_pow, mapDivMaxIdentityEq _ _ (H d), ← map_pow]
          exact withZeroRecZeroCoeLt (supNonnegative _ hZImpl _) (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8) h
        apply withZeroRecZeroCoeEq_3
        unfold maxNonnegative_3
        rw [if_neg hnb, if_neg hNbNonneg]
        simp only [maxIdentity_118, map_pow, map_mul, map_zero, nonnegativeIdentity_28 _ _ (H d), mapDivMapPowEq _ _ (H d),
          mapDivMapMulEq _ _ (H d)]
    by_cases hR : ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)
    · obtain ⟨⟨i, s⟩, hq⟩ := hR
      rcases aevalMembership_14 S.finsuppStrictBound (S.w d) S.δ0 (S.δ d) φ hZImpl (H d) hc h2 _ (hs _).ne hq with h1 | ⟨hem, h1⟩
      · exact key _ hq h1
      · have hq' : ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) (i, !s)) := by
          rw [notTrueFalseEqTrueEq]; exact unfoldIfNeg_2 _ _ _ (hs _).eq hq hem
        have h1Impl : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) (i, !s)) := by
          rw [notTrueFalseEqTrueEq]; exact h1
        exact key _ hq' h1Impl
    · exact hO K F D S a z d hz ha arithmeticAllDegreesForm hC hR
  · rintro i ⟨s, hs0⟩
    obtain ⟨φ, hc⟩ := hcomp d
    rcases aevalMembership_14 S.finsuppStrictBound (S.w d) S.δ0 (S.δ d) φ hZImpl (H d) hc h2 _ (hs _).ne hs0 with h1 | ⟨_, h1⟩
    · exact ⟨s, h1⟩
    · exact ⟨!s, by rw [notTrueFalseEqTrueEq]; exact h1⟩

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

def IsAlgClosedCharZeroCondition_11 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  (∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

def DepDistCondition : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  (¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) →
  (∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma maxIdentity_251 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F)
    (hn : maxCoordinateValuation w a ≠ 0) : max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ' a) = max (maxWronskianRatio D w a) (maxScaledMinorRatio D w δ a) := by
  have h8Impl : w 8 ≤ 1 := (oneStrictBound_43 w h2).le
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have hle : ∀ x y : Γ, x ≤ max y (w 8 * maxWronskianRatio D w a) → max (maxWronskianRatio D w a) x ≤ max (maxWronskianRatio D w a) y := by
    intro x y h
    refine max_le (le_max_left _ _) (le_trans h (max_le (le_max_right _ _) ?_))
    exact le_trans (mul_le_of_le_one_left zero_le h8Impl) (le_max_left _ _)
  exact le_antisymm (hle _ _ (maxBound_173 w δ δ' φ hc a hn)) (hle _ _ (maxBound_173 w δ' δ (-φ) hc' a hn))

end

theorem algebraMapInProof_90 (hR : IsAlgClosedCharZeroCondition_11) (hC : DepDistCondition) : SearchProcedureCondition_2 := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl
  by_cases hInsertNotMem : ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)
  · exact hR K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem
  by_cases detFinThree_13 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
  · exact hC K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem detFinThree_13
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have hE0 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := by
    rintro ⟨q, hq⟩
    apply detFinThree_13
    refine ⟨q, xLtY_7 ?_⟩
    rw [mapDivMaxIdentityEq _ _ H, map_one]
    simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hq
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  unfold xi2
  rw [dif_neg hInsertNotMem, dif_neg detFinThree_13, dif_neg hR0Impl, dif_neg hE0]
  apply withZeroRecZeroCoeEq_3
  rw [map_pow, map_pow, maxIdentity_118, maxIdentity_118, mapDivMapPowEq _ _ H, supIdentityEq _ _ H, ← maxIdentity_118, ← maxIdentity_118,
    maxIdentity_251 S.finsuppStrictBound S.δ0 (S.δ d) φ hc h2 a (valueNeZero_157 _ a ha.ne)]

theorem reduceAlgebraMap (hI : RealRangeCondition) (hR : IsAlgClosedCharZeroCondition_11) (hC : DepDistCondition) : AlgPlaceMaxCondition := reduce hI (algebraMapInProof_90 hR hC)

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma oneIdentity_122 (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) : w ζ = 1 := by
  have h : w ζ ^ 8 = 1 := by rw [← map_pow, hζ, Valuation.map_neg, map_one]
  rcases lt_trichotomy (w ζ) 1 with h1 | h1 | h1
  · exact absurd h (ne_of_lt (pow_lt_one₀ zero_le h1 (by norm_num)))
  · exact h1
  · exact absurd h (ne_of_gt (one_lt_pow₀ h1 (by norm_num)))

lemma maxIdentity_208 (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (max (w (b 0)) (w (b 1))) (max (w (b 2)) (w (b 3))) := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · exact max_le (max_le (leSupMemUnivLe w b 0) (leSupMemUnivLe w b 1)) (max_le (leSupMemUnivLe w b 2) (leSupMemUnivLe w b 3))

def P : Fin 3 × Bool → Fin 4 × Fin 4
  | (0, false) => (0, 1) | (0, true) => (2, 3) | (1, false) => (0, 2) | (1, true) => (1, 3)
  | (2, false) => (0, 3) | (2, true) => (2, 1)

lemma oneIdentityMaxIdentityEq (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) :
    maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := by
  have h1 := oneIdentity_122 w ζ hζ
  obtain ⟨i, s⟩ := q
  rw [maxIdentity_208, maxIdentity_208]
  fin_cases i <;> cases s <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, h1, max_comm, max_left_comm]

lemma iffOneIdentityUnfold (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hn : maxCoordinateValuation w a ≠ 0)
    (q : Fin 3 × Bool) :
    firstPairValuationRatio w (subMemSubmodule a ζ q) < 1 ↔ w (a (P q).1) < maxCoordinateValuation w a ∧ w (a (P q).2) < maxCoordinateValuation w a := by
  have h1 := oneIdentity_122 w ζ hζ
  unfold firstPairValuationRatio
  rw [oneIdentityMaxIdentityEq w a ζ hζ, div_lt_one₀ (zero_lt_iff.mpr hn), max_lt_iff]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, h1, P]

lemma mIdentity_62 (i j k l m : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hli : l ≠ i)
    (hlj : l ≠ j) (hlk : l ≠ k) (hm : m ≠ l) : m = i ∨ m = j ∨ m = k := by
  revert i j k l m; decide

lemma aevalIdentity_8 (w : Valuation F Γ) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (hn : maxCoordinateValuation w a ≠ 0) (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h1 : w (a i) < maxCoordinateValuation w a) (h2 : w (a j) < maxCoordinateValuation w a) (h3 : w (a k) < maxCoordinateValuation w a) : False := by
  have hl : ∃ l, w (a l) = maxCoordinateValuation w a ∧ ∀ m, m ≠ l → w (a m) < maxCoordinateValuation w a := by
    have hex := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4)) Finset.univ_nonempty
      (fun i => w (a i))
    obtain ⟨l, -, hl⟩ := hex
    refine ⟨l, hl.symm, fun m hm => ?_⟩
    have hli : l ≠ i := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h1)
    have hlj : l ≠ j := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h2)
    have hlk : l ≠ k := fun e => by rw [e] at hl; exact absurd hl (ne_of_gt h3)
    have : m = i ∨ m = j ∨ m = k := mIdentity_62 i j k l m hij hik hjk hli hlj hlk hm
    rcases this with rfl | rfl | rfl <;> assumption
  obtain ⟨l, hl, hm⟩ := hl
  have p : ∀ m, m ≠ l → w (a m ^ 8) < maxCoordinateValuation w a ^ 8 := fun m h => by
    rw [map_pow]; exact pow_lt_pow_left₀ (hm m h) zero_le (by norm_num)
  have hLogEqLogNonneg_13 : w (a l ^ 8) = maxCoordinateValuation w a ^ 8 := by rw [map_pow, hl]
  fin_cases l
  · have e : a 0 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 3 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 3 (by decide))
    simp only [Fin.zero_eta, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this
  · have e : a 1 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 2 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 2 (by decide))
    simp only [Fin.mk_one, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this
  · have e : a 2 ^ 8 = a 0 ^ 8 + a 3 ^ 8 + -(a 1 ^ 8) := by linear_combination -ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 0 (by decide)) (p 3 (by decide)))
      (by rw [Valuation.map_neg]; exact p 1 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this
  · have e : a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8 + -(a 0 ^ 8) := by linear_combination ha
    have := Valuation.map_add_lt w (Valuation.map_add_lt w (p 1 (by decide)) (p 2 (by decide)))
      (by rw [Valuation.map_neg]; exact p 0 (by decide))
    simp only [Fin.reduceFinMk, Fin.isValue] at hLogEqLogNonneg_13
    rw [← e, hLogEqLogNonneg_13] at this; exact lt_irrefl _ this

lemma qIdentity_41 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordinateValuation w a ≠ 0) (q q' : Fin 3 × Bool)
    (h : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) (h' : firstPairValuationRatio w (subMemSubmodule a ζ q') < 1) : q = q' := by
  rw [iffOneIdentityUnfold w a ζ hζ hn] at h h'
  obtain ⟨i, s⟩ := q
  obtain ⟨i', s'⟩ := q'
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := h'
  fin_cases i <;> cases s <;> fin_cases i' <;> cases s' <;> simp only [P] at h1 h2 h3 h4 <;>
    first
    | rfl
    | exact (aevalIdentity_8 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h3).elim
    | exact (aevalIdentity_8 w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h2 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h1 h3 h4).elim
    | exact (three w a ha hn _ _ _ (by decide) (by decide) (by decide) h2 h3 h4).elim

end

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

lemma derivationLeibnizEq_2 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (coordinateWronskian D (subMemSubmodule a ζ (2, false)) 0 1) = w (coordinateWronskian D a 0 3) := by
  have e : coordinateWronskian D (subMemSubmodule a ζ (2, false)) 0 1 = ζ * coordinateWronskian D a 0 3 := by
    simp [coordinateWronskian, subMemSubmodule, resultantIffRoots, evalEqZero_3, Derivation.leibniz, hD]; ring
  rw [e, map_mul, oneIdentity_122 w ζ hζ, one_mul]

lemma derivationLeibnizEq_4 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) :
    w (coordinateWronskian D (subMemSubmodule a ζ (2, true)) 0 1) = w (coordinateWronskian D a 2 1) := by
  have e : coordinateWronskian D (subMemSubmodule a ζ (2, true)) 0 1 = ζ * coordinateWronskian D a 2 1 := by
    simp [coordinateWronskian, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Derivation.leibniz, hD]; ring
  rw [e, map_mul, oneIdentity_122 w ζ hζ, one_mul]

lemma finCasesDoneEq_2 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : w (coordinateWronskian D (subMemSubmodule a ζ q) 0 1) = w (coordinateWronskian D a (P q).1 (P q).2) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  all_goals first
    | (simp [coordinateWronskian, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, P]; done)
    | exact derivationLeibnizEq_2 w a ζ hζ hD
    | exact derivationLeibnizEq_4 w a ζ hζ hD

lemma unfoldDivLeIffLe_2 (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool) : firstWronskianRatio D w (subMemSubmodule a ζ q) ≤ maxWronskianRatio D w a := by
  unfold firstWronskianRatio
  rw [oneIdentityMaxIdentityEq w a ζ hζ, finCasesDoneEq_2 w a ζ hζ hD, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact powBoundInProof_53 w a hn _ _

lemma maxIdentity_22 {X m m' E : Γ} (h1 : m' ≤ max m E) (h2 : m ≤ max m' E) (hE : E ^ 2 ≤ X) :
    max X (m' ^ 2) = max X (m ^ 2) := by
  have one : ∀ x y : Γ, y ≤ max x E → max X (y ^ 2) ≤ max X (x ^ 2) := by
    intro x y h
    refine max_le (le_max_left _ _) ?_
    rcases le_max_iff.mp h with h | h
    · exact le_trans (pow_le_pow_left₀ zero_le h 2) (le_max_right _ _)
    · exact le_trans (le_trans (pow_le_pow_left₀ zero_le h 2) hE) (le_max_left _ _)
  exact le_antisymm (one _ _ h1) (one _ _ h2)

lemma maxIdentity_219 (w : Valuation F Γ) (δ δ' : F → F) (φ : F)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (h2 : w 2 < 1) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool)
    (hs : SubMatrixRelEqCases D (subMemSubmodule a ζ q)) (he : firstPairValuationRatio w (subMemSubmodule a ζ q) < 1) (hR : ¬ ToMultisetCondition D w δ (subMemSubmodule a ζ q)) :
    max (firstWronskianRatio D w (subMemSubmodule a ζ q) * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ' (subMemSubmodule a ζ q) 2 ^ 2) =
      max (firstWronskianRatio D w (subMemSubmodule a ζ q) * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ (subMemSubmodule a ζ q) 2 ^ 2) := by
  set c := subMemSubmodule a ζ q
  have hnc : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hc' : ∀ g, w (δ g - δ' g - (-φ) * D g) ≤ w 2 * w g := by
    intro g
    rw [show δ g - δ' g - (-φ) * D g = -(δ' g - δ g - φ * D g) by ring, Valuation.map_neg]
    exact hc g
  have e1 := maxBound_68 w δ δ' φ hc c hnc
  have e2 := maxBound_68 w δ' δ (-φ) hc' c hnc
  have h8Impl := oneStrictBound_43 w h2
  unfold ToMultisetCondition at hR
  rw [if_pos he, not_and_or, not_lt, not_lt] at hR
  rcases le_or_gt (firstPairValuationRatio w c * maxWronskianRatio D w c) (firstWronskianRatio D w c) with hA | hB
  · rw [max_eq_right hA] at e1 e2
    refine maxIdentity_22 e1 e2 ?_
    calc (w 8 * firstWronskianRatio D w c) ^ 2 ≤ firstWronskianRatio D w c ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le h8Impl.le) 2
      _ = firstWronskianRatio D w c * firstWronskianRatio D w c := sq _
      _ ≤ firstWronskianRatio D w c * maxWronskianRatio D w a := mul_le_mul_right (unfoldDivLeIffLe_2 w a ζ hζ hD hn q) _
  · rw [max_eq_left hB.le] at e1 e2
    have hpos : 0 < firstPairValuationRatio w c * maxWronskianRatio D w c := lt_of_le_of_lt zero_le hB
    have hm0 : firstPairValuationRatio w c * maxWronskianRatio D w c ≤ scaledMinorValuationRatio D w δ c 2 := by
      rcases hR with h | h
      · exact absurd h (not_le.mpr hB)
      · exact h
    have hE : w 8 * (firstPairValuationRatio w c * maxWronskianRatio D w c) < scaledMinorValuationRatio D w δ c 2 :=
      lt_of_lt_of_le (mul_lt_of_lt_one_left hpos h8Impl) hm0
    have hle : scaledMinorValuationRatio D w δ c 2 ≤ scaledMinorValuationRatio D w δ' c 2 := by
      rcases le_max_iff.mp e2 with h | h
      · exact h
      · exact absurd h (not_le.mpr hE)
    have hgeImpl : scaledMinorValuationRatio D w δ' c 2 ≤ scaledMinorValuationRatio D w δ c 2 := le_trans e1 (max_le le_rfl hE.le)
    rw [le_antisymm hgeImpl hle]

end

lemma maxIdentity_233 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w w' : Valuation F Γ) (H : ∀ g, L (w' g) = L (w g)) (δ : F → F) (a c : Fin 4 → F) :
    L (max (firstWronskianRatio D w' c * maxWronskianRatio D w' a) (scaledMinorValuationRatio D w' δ c 2 ^ 2) ^ 2) =
      L (max (firstWronskianRatio D w c * maxWronskianRatio D w a) (scaledMinorValuationRatio D w δ c 2 ^ 2) ^ 2) := by
  simp only [map_pow, maxIdentity_118, map_mul, mapDivMapPowEq_2 w w' H, mapDivMapPowEq w w' H, mapDivMapPowEq_3 w w' H]

def ArithmeticCarrier_5 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir),
  z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  (¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) →
  (¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) →
  (∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) →
  logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z))

theorem algebraMapSwap (hV : ArithmeticCarrier_5) : DepDistCondition := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem detFinThree_13
  by_cases hE0 : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
  swap
  · exact hV K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q =>
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hq0Impl := hE0.choose_spec
  have hNatDegreeStrictBound := detFinThree_13.choose_spec
  have hAlgebraMapEqBy_64 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) hE0.choose) < 1 := by
    apply xLtY_7
    rw [mapDivMaxIdentityEq _ _ H, map_one]
    simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hq0Impl
  have heq : detFinThree_13.choose = hE0.choose :=
    qIdentity_41 (S.w d) a _ hζ ha.eq (valueNeZero_157 _ a ha.ne) _ _ hNatDegreeStrictBound hAlgebraMapEqBy_64
  unfold xi2
  rw [dif_neg hInsertNotMem, dif_pos detFinThree_13, dif_neg hR0Impl, dif_pos hE0, heq]
  apply withZeroRecZeroCoeEq_3
  rw [maxIdentity_233 S.finsuppStrictBound (S.w d) H,
    maxIdentity_219 S.finsuppStrictBound S.δ0 (S.δ d) φ hc h2 a _ hζ hD (valueNeZero_157 _ a ha.ne) _ (hs _) hq0Impl
    (fun h => hR0Impl ⟨_, h⟩)]

theorem detFinThree_9 (hI : RealRangeCondition) (hR : IsAlgClosedCharZeroCondition_11) (hV : ArithmeticCarrier_5) : AlgPlaceMaxCondition := reduceAlgebraMap hI hR (algebraMapSwap hV)

end arithmeticCarrier_2

namespace arithmeticCarrier_2

local notation "L" => withZeroMultiplicative_3

lemma zeroLtIffPowNeZeroEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) : w (c 0) = w (c 1) ∧ w (c 3) = maxCoordinateValuation w c := by
  have hN := valueNeZero_157 w c hs.ne
  have hNLeP : 0 < maxCoordinateValuation w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have hEquivPermEqLtTrans : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    have h1 : eighthPowerGapRatio w c < 1 := lt_of_lt_of_le hnb (pow_le_one₀ zero_le (oneBound_480 w c))
    unfold eighthPowerGapRatio at h1; rwa [div_lt_one₀ hNLeP] at h1
  have h01Impl : w (c 0) = w (c 1) := by
    by_contra hNeInProof
    have key : w (eighthPowerDifference c) = max (w (c 0)) (w (c 1)) ^ 8 := by
      unfold eighthPowerDifference
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    have : eighthPowerGapRatio w c = firstPairValuationRatio w c ^ 8 := by unfold eighthPowerGapRatio firstPairValuationRatio; rw [key, div_pow]
    exact absurd this (ne_of_lt hnb)
  have hm : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    unfold ToMultisetCondition at hr
    split_ifs at hr with hem
    · have h4 := maxIdentity_208 w c
      have hlt : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
        unfold firstPairValuationRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hN)] at hem
      apply le_antisymm (max_le (leSupMemUnivLe w c 2) (leSupMemUnivLe w c 3))
      rw [h4] at hlt ⊢
      rcases le_total (max (w (c 0)) (w (c 1))) (max (w (c 2)) (w (c 3))) with h | h
      · rw [max_eq_right h]
      · rw [max_eq_left h] at hlt; exact absurd hlt (lt_irrefl _)
    · have h1 := hr.1
      unfold firstPairValuationRatio at h1
      rw [unfoldLeAntisymmEq, div_eq_one_iff_eq hN] at h1
      simpa [existsFrameFlat] using h1
  have h23 : w (c 2) = w (c 3) := by
    by_contra hNeInProof
    have e : eighthPowerDifference c = c 2 ^ 8 - c 3 ^ 8 := by unfold eighthPowerDifference; linear_combination hs.eq
    have key : w (eighthPowerDifference c) = maxCoordinateValuation w c ^ 8 := by
      rw [e, ← hm]
      rcases lt_or_gt_of_ne hNeInProof with h | h
      · rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_right h.le]
      · rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
          map_pow, max_eq_left h.le]
    exact absurd key (ne_of_lt hEquivPermEqLtTrans)
  refine ⟨h01Impl, ?_⟩
  rw [← hm, h23, max_self]

lemma subEqEquivPerm_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (p r : F) (hc : ∀ i, c i ≠ 0)
    (hbe : eighthPowerDifference c ≠ 0) (h2 : (2 : F) ≠ 0) (hp : p ≠ 0) (hr : r ≠ 0) :
    equivPermLam_2 D δ' c - equivPermLam_2 D δ c =
      eighthPowerDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (coordinateWronskian D c 3 1 / p) ^ 2 *
        ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) /
          (2 * (eighthPowerDifference c / c 3 ^ 8))) -
      8 * ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) *
        (eighthPowerDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 * (coordinateWronskian D c 3 1 / p) ^ 2 -
          coordinateWronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) *
            (r / c 3 ^ 2 * (p / c 3 ^ 2))) := by
  have h8Impl : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := fun x => by
    simp only [Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have h0 := hc 0
  have h1 := hc 1
  have h3 := hc 3
  have realInProof_52 : D (c 1 / c 3) = (c 3 * D (c 1) - c 1 * D (c 3)) / c 3 ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    field_simp
  have hEquivPermEqPow_5 : D (eighthPowerDifference c) = 8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1) := by
    unfold eighthPowerDifference; rw [map_sub, h8Impl, h8Impl]
  have hcompG : D (eighthPowerDifference c / c 3 ^ 8) = (c 3 ^ 8 * (8 * c 0 ^ 7 * D (c 0) - 8 * c 1 ^ 7 * D (c 1)) -
      eighthPowerDifference c * (8 * c 3 ^ 7 * D (c 3))) / (c 3 ^ 8) ^ 2 := by
    simp only [Derivation.leibniz_div, smul_eq_mul]
    rw [hEquivPermEqPow_5, h8Impl]
    field_simp
  unfold equivPermLam_2 symbol lam
  rw [hcompG, realInProof_52]
  generalize δ' (eighthPowerDifference c / c 3 ^ 8) = x1
  generalize δ (eighthPowerDifference c / c 3 ^ 8) = x2Impl
  generalize δ' (c 1 / c 3) = powBoundInProof_2
  generalize δ (c 1 / c 3) = powBoundInProof_8
  have hSubEqMvPolynomial : c 0 ^ 8 - c 1 ^ 8 ≠ 0 := hbe
  unfold eighthPowerDifference coordinateWronskian
  field_simp
  ring

theorem powLeMax_20 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) :
    w (equivPermLam_2 D δ' c - equivPermLam_2 D δ c) ^ 2 ≤ max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) := by
  by_cases memComplSingletonIff : (2 : F) = 0
  · have e : ∀ d : F → F, equivPermLam_2 D d c = 0 := fun d => by simp [equivPermLam_2, memComplSingletonIff]
    rw [e δ', e δ, sub_zero, map_zero, zero_pow two_ne_zero]; exact zero_le
  have hNeInProof := hs.ne
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have hw0 : ∀ {x : F}, x ≠ 0 → w x ≠ 0 := fun hx => by rw [Ne, Valuation.zero_iff]; exact hx
  have hpos : ∀ {x : F}, x ≠ 0 → 0 < w x := fun hx => zero_lt_iff.mpr (hw0 hx)
  obtain ⟨h01Impl, h3⟩ := zeroLtIffPowNeZeroEq D w δ c hs hr hnb
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q => w (coordinateWronskian D c q.1 q.2))
  have hIsMaximalEqIdeal : ∀ i j, w (coordinateWronskian D c i j) ≤ w (coordinateWronskian D c q.1 q.2) := fun i j => by
    rw [← hq]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  set p := coordinateWronskian D c q.1 q.2 with hSpanIdentity
  have hAddNeOff_2 : w (coordinateWronskian D c 0 1) ≠ 0 := hw0 (hs.atTopAlgebraMap 0 1 (by decide))
  have hp0 : p ≠ 0 := by
    intro h
    have := hIsMaximalEqIdeal 0 1
    rw [h, map_zero, le_zero_iff] at this
    exact hAddNeOff_2 this
  obtain ⟨r, hrv⟩ : ∃ r, w r = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) := by
    rcases le_total (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) with h | h
    · exact ⟨_, (max_eq_right h).symm⟩
    · exact ⟨_, (max_eq_left h).symm⟩
  have hIooIdentity_2 : w (coordinateWronskian D c 0 1) ≤ w r := hrv ▸ le_max_left _ _
  have hr0 : r ≠ 0 := by
    intro h
    rw [h, map_zero, le_zero_iff] at hIooIdentity_2
    exact hAddNeOff_2 hIooIdentity_2
  have hem : firstPairValuationRatio w c = w (c 1 / c 3) := by unfold firstPairValuationRatio; rw [h01Impl, max_self, map_div₀, h3]
  have hEquivPermIdentity_2 : eighthPowerGapRatio w c = w (eighthPowerDifference c / c 3 ^ 8) := by unfold eighthPowerGapRatio; rw [map_div₀, map_pow, h3]
  have hEquivIdentity_6 : maxWronskianRatio D w c = w (p / c 3 ^ 2) := by unfold maxWronskianRatio; rw [hq, map_div₀, map_pow, h3]
  have hNonnegativeEqUnfold_2 : pairedWronskianRatio D w c = w (r / c 3 ^ 2) := by unfold pairedWronskianRatio; rw [← hrv, map_div₀, map_pow, h3]
  set A := r / c 3 ^ 2 * (p / c 3 ^ 2) with hAEqAdd
  set B := eighthPowerDifference c / c 3 ^ 8 * (p / c 3 ^ 2) ^ 2 / (c 1 / c 3) ^ 6 with hBdefImpl
  have hExpEqBy_4 : w 8 ≤ 1 := (oneStrictBound_43 w h2).le
  have hs1 : w (coordinateWronskian D c 3 1 / p) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos hp0)]; exact hIsMaximalEqIdeal 3 1
  have h13 : w (c 1 / c 3) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (hNeInProof 3)), h3]; exact leSupMemUnivLe w c 1
  have ht1Impl : w ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) ≤ 1 := by
    rw [map_mul, map_mul, map_pow, map_div₀, h01Impl, div_self (hw0 (hNeInProof 1)), one_pow, one_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' h13 (by rw [map_div₀, div_le_one₀ (hpos hr0)]; exact hIooIdentity_2)
      _ = 1 := one_mul 1
  have hG : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero _ (hNeInProof 3))
  have hH : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hu1 : w ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) /
      (2 * (eighthPowerDifference c / c 3 ^ 8))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero memComplSingletonIff hG)), map_mul]; exact hc _
  have hu2 : w ((δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) / (2 * (c 1 / c 3))) ≤ 1 := by
    rw [map_div₀, div_le_one₀ (hpos (mul_ne_zero memComplSingletonIff hH)), map_mul]; exact hc _
  have hBs : w (B * (coordinateWronskian D c 3 1 / p) ^ 2) ≤ w B := by
    rw [map_mul, map_pow]
    calc _ ≤ w B * 1 := mul_le_mul' le_rfl (pow_le_one₀ zero_le hs1)
      _ = w B := mul_one _
  have hAs : w (coordinateWronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) * A) ≤ w A := by
    rw [map_mul, map_mul]
    calc _ ≤ 1 * 1 * w A := mul_le_mul' (mul_le_mul' hs1 ht1Impl) le_rfl
      _ = w A := by rw [one_mul, one_mul]
  have hX : w (equivPermLam_2 D δ' c - equivPermLam_2 D δ c) ≤ max (w A) (w B) := by
    rw [subEqEquivPerm_5 D δ δ' φ c p r hNeInProof hbe memComplSingletonIff hp0 hr0, ← hBdefImpl, ← hAEqAdd]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
    · refine le_trans ?_ (le_max_right _ _)
      rw [map_mul]
      calc _ ≤ w B * 1 := mul_le_mul' hBs hu1
        _ = w B := mul_one _
    · rw [map_mul, map_mul]
      have hinImpl : w (B * (coordinateWronskian D c 3 1 / p) ^ 2 -
          coordinateWronskian D c 3 1 / p * ((c 0 / c 1) ^ 7 * (c 1 / c 3) * (coordinateWronskian D c 0 1 / r)) * A) ≤
          max (w A) (w B) :=
        le_trans (Valuation.map_sub _ _ _)
          (max_le (le_trans hBs (le_max_right _ _)) (le_trans hAs (le_max_left _ _)))
      calc _ ≤ 1 * 1 * max (w A) (w B) := mul_le_mul' (mul_le_mul' hExpEqBy_4 hu2) hinImpl
        _ = max (w A) (w B) := by rw [one_mul, one_mul]
  have h4 : w 4 ≤ 1 := by
    have : (4 : F) = 2 ^ 2 := by norm_num
    rw [this, map_pow]; exact pow_le_one₀ zero_le h2.le
  have hEmNeZero : firstPairValuationRatio w c ≠ 0 := by rw [hem]; exact hw0 hH
  have hNbNonneg : eighthPowerGapRatio w c ≠ 0 := by rw [hEquivPermIdentity_2]; exact hw0 hG
  have hExpIdentity_7 : maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) ≤ weightedWronskianRatio D w c := by
    unfold weightedWronskianRatio
    apply div_le_div_of_nonneg_left zero_le
    · exact zero_lt_iff.mpr (mul_ne_zero (pow_ne_zero _ hEmNeZero)
        (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hNbNonneg) (le_max_left _ _))))
    · refine mul_le_mul' le_rfl (max_le hnb.le ?_)
      calc w 4 * firstPairValuationRatio w c ^ 8 ≤ 1 * firstPairValuationRatio w c ^ 8 := mul_le_mul' h4 le_rfl
        _ = firstPairValuationRatio w c ^ 8 := one_mul _
  have hPowEqSqSqrt_2 : w B ^ 2 = maxWronskianRatio D w c ^ 4 * eighthPowerGapRatio w c ^ 2 / (firstPairValuationRatio w c ^ 4 * firstPairValuationRatio w c ^ 8) := by
    rw [hEquivIdentity_6, hEquivPermIdentity_2, hem, ← map_pow]
    have e : B ^ 2 = (p / c 3 ^ 2) ^ 4 * (eighthPowerDifference c / c 3 ^ 8) ^ 2 /
        ((c 1 / c 3) ^ 4 * (c 1 / c 3) ^ 8) := by rw [hBdefImpl]; ring
    rw [e]; simp only [map_pow, map_mul, map_div₀]
  have hMvPolynomialIdentity_6 : w A = pairedWronskianRatio D w c * maxWronskianRatio D w c := by rw [hNonnegativeEqUnfold_2, hEquivIdentity_6, hAEqAdd, map_mul]
  have hsq := pow_le_pow_left₀ zero_le hX 2
  rcases le_total (w A) (w B) with h | h
  · rw [max_eq_right h, hPowEqSqSqrt_2] at hsq
    exact le_trans hsq (le_trans hExpIdentity_7 (le_max_right _ _))
  · rw [max_eq_left h, hMvPolynomialIdentity_6] at hsq
    exact le_trans hsq (le_max_left _ _)

lemma mulBoundInProof_294 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma powBoundInProof_1388 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := mulBoundInProof_294 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma powBoundInProof_1133 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := powBoundInProof_1388 w δ hap h2 x (δ x) (by simp)
  have s2 := powBoundInProof_1388 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have s3Impl := powBoundInProof_1388 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have e3Impl : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, e3Impl] at s3Impl
  exact s3Impl

lemma subLtOne_45 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have p3Impl : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have primrecGtPair : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, p3Impl, one_mul]
  have primrecGt : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ primrecGtPair
  have mulVecAddMulVecSmul : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, primrecGtPair, primrecGt, one_mul]
  rw [mulVecAddMulVecSmul] at h8Impl
  exact lt_irrefl _ h8Impl

lemma powBoundInProof_1894 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (tailInProof_5 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := subLtOne_45 w h2 A hA tailInProof_5
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have hEvalDistinct : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have hAlgebraMapMembership := hR A hA1
  have hPowBoundIdentity_17 := powBoundInProof_1133 w δ hap h2 h
  set G := A ^ 8 - 1 with hGdef
  have hG1Impl : w G ≤ 1 := tailInProof_5.le
  have hMulBoundIdentity_10 := mulBoundInProof_294 w δ hap (h ^ 8) G
  have inlEqInr_2 := mulBoundInProof_294 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [hGdef, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hD2Impl : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, hD2Impl]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = e3Impl at inlEqInr_2
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at hAlgebraMapMembership
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at hPowBoundIdentity_17
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at hMulBoundIdentity_10
  have r1 : w (4 * A ^ 7 * e3Impl / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hEvalDistinct, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w e3Impl ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' hOneBound_37 inlEqInr_2
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' hw2Impl le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans hAlgebraMapMembership (max_le ?_ (max_le hOneBound_37 hG1Impl))
      rw [map_mul]
      exact mul_le_one' hw2Impl (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have addBound : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero memComplSingletonIff (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' hG1Impl hPowBoundIdentity_17
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := hMulBoundIdentity_10
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hG1Impl)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have lastInProof_6 : w (-(4 * A ^ 7 * e3Impl / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) addBound
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) lastInProof_6
      _ = w h ^ 2 * T ^ 2 := mul_one _

theorem powLeMax_17 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c) (hem : firstPairValuationRatio w c < 1)
    (hnb : eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8) :
    w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4) := by
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hnp : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have hmxImpl : max (w (c 0)) (w (c 1)) < maxCoordinateValuation w c := by
    have := hem; unfold firstPairValuationRatio at this; rwa [div_lt_one₀ hnp] at this
  have hbe : w (eighthPowerDifference c) < max (w (c 0)) (w (c 1)) ^ 8 := by
    have := hnb; unfold eighthPowerGapRatio firstPairValuationRatio at this
    rwa [div_pow, div_lt_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
  have h01Impl : w (c 0) = w (c 1) := by
    rcases lt_trichotomy (w (c 0)) (w (c 1)) with hlt | heq | hgt
    · exfalso
      have e : w (eighthPowerDifference c) = w (c 1) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_right _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_right hlt.le] at hbe; exact lt_irrefl _ hbe
    · exact heq
    · exfalso
      have e : w (eighthPowerDifference c) = w (c 0) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_left _ (by
          rw [map_pow, map_pow]; exact pow_lt_pow_left₀ hgt zero_le (by norm_num)), map_pow]
      rw [e, max_eq_left hgt.le] at hbe; exact lt_irrefl _ hbe
  have h3 : w (c 3) = maxCoordinateValuation w c := by
    apply le_antisymm (leSupMemUnivLe w c 3)
    by_contra h3Impl
    have hlt := not_le.mp h3Impl
    have e4 := maxIdentity_208 w c
    have h2n : w (c 2) = maxCoordinateValuation w c := by
      apply le_antisymm (leSupMemUnivLe w c 2)
      by_contra h2'
      have := max_lt hmxImpl (max_lt (not_le.mp h2') hlt)
      rw [← e4] at this; exact lt_irrefl _ this
    have eq : c 3 ^ 8 - c 2 ^ 8 = -(eighthPowerDifference c) := by unfold eighthPowerDifference; linear_combination hs.eq
    have hvImpl : w (c 3 ^ 8 - c 2 ^ 8) = maxCoordinateValuation w c ^ 8 := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by
        rw [map_pow, map_pow, h2n]; exact pow_lt_pow_left₀ hlt zero_le (by norm_num)), map_pow, h2n]
    rw [eq, Valuation.map_neg] at hvImpl
    have hp : max (w (c 0)) (w (c 1)) ^ 8 < maxCoordinateValuation w c ^ 8 := pow_lt_pow_left₀ hmxImpl zero_le (by norm_num)
    rw [hvImpl] at hbe; exact lt_irrefl _ (lt_trans hbe hp)
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, hh1Impl⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have hAevalDistinct_3 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [hh1Impl, mul_zero])
  obtain ⟨A, hA0Impl⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have derivationInProof_133 : w (c 1) = w (c 3) * w h := by rw [hh1Impl, map_mul]
  have symbolInProof_4 : firstPairValuationRatio w c = w h := by
    unfold firstPairValuationRatio; rw [h01Impl, max_self, ← h3, derivationInProof_133, mul_div_cancel_left₀ _ hN]
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 := h01Impl
      rw [hA0Impl, hh1Impl, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr hAevalDistinct_3)) e
  have hbeqImpl : A ^ 8 - 1 = eighthPowerDifference c / (c 3 * h) ^ 8 := by
    unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
  have hG0Impl : A ^ 8 - 1 ≠ 0 := by
    rw [hbeqImpl]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 hAevalDistinct_3))
    unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  have tailInProof_5 : w (A ^ 8 - 1) < 1 := by
    rw [hbeqImpl, map_div₀, map_pow, div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _
      ((Valuation.ne_zero_iff w).mpr (mul_ne_zero hc3 hAevalDistinct_3)))), ← hh1Impl]
    rwa [h01Impl, max_self] at hbe
  have symbolInProof_6 : equivPermLam_2 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : eighthPowerDifference c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
    have hq : c 1 / c 3 = h := by rw [hh1Impl]; field_simp
    unfold equivPermLam_2 symbol lam coordinateWronskian
    rw [hg, hq]
    unfold eighthPowerDifference
    rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hradImpl := hr
  unfold ToMultisetCondition at hradImpl
  rw [if_pos hem] at hradImpl
  have hmn := hradImpl.2
  have hT : w (D h) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 1 = c 3 ^ 2 * D h := by
      unfold coordinateWronskian; rw [hh1Impl, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hTuImpl : w (D (h * A)) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold coordinateWronskian; rw [hA0Impl, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * maxWronskianRatio D w c := by
    have hPowIdentity_550 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaledDifferentialMinor D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaledDifferentialMinor
      rw [addIdentity_717]
      simp only [Function.comp_apply]
      unfold coordinateWronskian
      rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaledDifferentialMinor D δ c 2) ≤ w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      have e : w (scaledDifferentialMinor D δ c 2) = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3 := by
        unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, ← symbolInProof_4]; exact mul_le_mul' le_rfl hmn.le
    have e4 := mulBoundInProof_294 w δ hap (c 3) (h * A)
    have e5 := mulBoundInProof_294 w δ hap (c 3) h
    have hw2Impl : w 2 ≤ 1 := h2.le
    have hOneBound_37 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at e4
    have hrestImpl : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤ w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [map_mul, map_mul, map_pow]
      have hinImpl : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * maxWronskianRatio D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' e4 hT
        · rw [map_mul]; exact mul_le_mul' e5 hTuImpl
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * maxWronskianRatio D w c) :=
            mul_le_mul' (mul_le_mul' hOneBound_37 le_rfl) (le_trans hinImpl
              (mul_le_mul' (mul_le_mul' hw2Impl le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have hallImpl : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [hPowIdentity_550]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) hrestImpl
    rw [map_mul, map_pow] at hallImpl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hallImpl
  have hbound := powBoundInProof_1894 D w δ hap h2 memComplSingletonIff ((arithmeticAllDegreesForm K F w δ h2 hap).2) h A hAevalDistinct_3 hA tailInProof_5
    (maxWronskianRatio D w c) hT hY
  rw [← symbolInProof_6, ← symbolInProof_4] at hbound
  calc w (equivPermLam_2 D δ c) ^ 2 ≤ ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 2) ^ 2 := pow_le_pow_left' hbound 2
    _ = (firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

lemma xLeY_31 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (withZeroRecZeroCoeLt hy hx (not_le.mp h')))

lemma unfoldLeAntisymmEq_38 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a c : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ k, ∃ i, π i = k)
    (hn : maxCoordinateValuation w c = maxCoordinateValuation w a) (hp : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D a (π i) (π j))) :
    maxWronskianRatio D w c = maxWronskianRatio D w a := by
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun q _ => ?_
    rw [hp]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (π q.1, π q.2))
  · refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, hi⟩ := hπ q.1
    obtain ⟨j, hj⟩ := hπ q.2
    have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (i, j))
    have e := hp i j
    rw [hi, hj] at e
    exact le_trans e.symm.le this

lemma mulIdentity_1173 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, w (u i) = 1)
    (hD : ∀ i, D (u i) = 0) (i j : Fin 4) :
    w (coordinateWronskian D (fun k => u k * a (π k)) i j) = w (coordinateWronskian D a (π i) (π j)) := by
  have e : coordinateWronskian D (fun k => u k * a (π k)) i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
    simp only [coordinateWronskian, Derivation.leibniz, hD, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]

lemma oneIdentityKeyEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 := oneIdentity_122 w ζ hζ
  have key : ∃ (u : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ k, ∃ i, π i = k) ∧
      (∀ i, w (u i) = 1) ∧ (∀ i, D (u i) = 0) ∧ subMemSubmodule a ζ q = fun k => u k * a (π k) := by
    have oneMemPow : ∀ i : Fin 4, w ((fun _ => (1 : F)) i) = 1 := fun _ => map_one w
    have powBoundInProof : ∀ i : Fin 4, D ((fun _ => (1 : F)) i) = 0 := fun _ => D.map_one_eq_zero
    have z1Impl : ∀ i : Fin 4, w (![1, ζ, 1, ζ] i) = 1 := fun i => by
      fin_cases i <;> simp [h1]
    have z2Impl : ∀ i : Fin 4, D (![1, ζ, 1, ζ] i) = 0 := fun i => by
      fin_cases i <;> simp [hD]
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨_, ![0, 1, 2, 3], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨_, ![2, 3, 0, 1], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨_, ![0, 2, 1, 3], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨_, ![1, 3, 0, 2], by decide, oneMemPow, powBoundInProof, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨_, ![0, 3, 2, 1], by decide, z1Impl, z2Impl, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨_, ![2, 1, 0, 3], by decide, z1Impl, z2Impl, by
        funext k; fin_cases k <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  obtain ⟨u, π, hπ, hu, hValuationEqOne, hc⟩ := key
  refine unfoldLeAntisymmEq_38 w a _ π hπ (oneIdentityMaxIdentityEq w a ζ hζ q) fun i j => ?_
  rw [hc]
  exact mulIdentity_1173 w a u π hu hValuationEqOne i j

lemma powEqEquivPerm_4 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (b : Fin 4 → F) (hb : b 0 ^ 8 + b 3 ^ 8 = b 1 ^ 8 + b 2 ^ 8) :
    b 0 * b 2 ^ 7 * coordinateWronskian D b 2 3 = b 3 * b 1 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 0 3 ∧
    b 1 * b 3 ^ 7 * coordinateWronskian D b 2 3 = b 2 * b 0 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 1 2 := by
  have R : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) = b 1 ^ 7 * D (b 1) + b 2 ^ 7 * D (b 2) := by
    have hd := congrArg D hb
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hd
    norm_num at hd
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination hd
  constructor
  · unfold coordinateWronskian eighthPowerDifference; linear_combination (b 0 * b 3) * R - (b 0 * D (b 3)) * hb
  · unfold coordinateWronskian eighthPowerDifference; linear_combination (b 1 * b 2) * R - (b 1 * D (b 2)) * hb

lemma nonnegativeLeMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] [CharZero F]
    {D : Derivation K F F} (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b)
    (he : firstPairValuationRatio w b < 1) : pairedWronskianRatio D w b ≤ max (firstWronskianRatio D w b) (firstPairValuationRatio w b * maxWronskianRatio D w b) := by
  have hn : maxCoordinateValuation w b ≠ 0 := valueNeZero_157 w b hs.ne
  have hn0Impl : 0 < maxCoordinateValuation w b := zero_lt_iff.mpr hn
  have hP : ∀ i j, w (coordinateWronskian D b i j) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := powBoundInProof_53 w b hn
  have hpn : w (coordinateWronskian D b 0 1) = firstWronskianRatio D w b * maxCoordinateValuation w b ^ 2 := by
    unfold firstWronskianRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hTendstoEqBy : firstPairValuationRatio w b * maxCoordinateValuation w b = max (w (b 0)) (w (b 1)) := by
    unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
  have subIff_4 : max (w (b 0)) (w (b 1)) < maxCoordinateValuation w b := by
    have := he; unfold firstPairValuationRatio at this; rwa [div_lt_one₀ hn0Impl] at this
  have hbe : w (eighthPowerDifference b) ≤ max (w (b 0)) (w (b 1)) ^ 8 := by
    calc w (eighthPowerDifference b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
      _ ≤ _ := by
        rw [map_pow, map_pow]
        exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
          (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)
  set n := maxCoordinateValuation w b with natDegreeInProof_33
  set M := max (firstWronskianRatio D w b) (firstPairValuationRatio w b * maxWronskianRatio D w b) with hM
  set t := max (w (b 0)) (w (b 1)) with ht
  have h0 : w (b 0) < n := lt_of_le_of_lt (le_max_left _ _) subIff_4
  have h1 : w (b 1) < n := lt_of_le_of_lt (le_max_right _ _) subIff_4
  have h2 : w (b 2) = n := le_antisymm (leSupMemUnivLe w b 2) (not_lt.mp fun h =>
    aevalIdentity_8 w b hs.eq hn 0 1 2 (by decide) (by decide) (by decide) h0 h1 h)
  have h3 : w (b 3) = n := le_antisymm (leSupMemUnivLe w b 3) (not_lt.mp fun h =>
    aevalIdentity_8 w b hs.eq hn 0 1 3 (by decide) (by decide) (by decide) h0 h1 h)
  have hp1 : w (coordinateWronskian D b 0 1) ≤ M * n ^ 2 := by
    rw [hpn]; exact mul_le_mul' (le_max_left _ _) le_rfl
  have hnt : n * t ^ 7 ≤ t * n ^ 7 := by
    calc n * t ^ 7 = t * (n * t ^ 6) := by rw [(pow_succ t 6 : t ^ 7 = t ^ 6 * t)]; ac_rfl
      _ ≤ t * (n * n ^ 6) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le subIff_4.le 6))
      _ = t * n ^ 7 := by rw [(pow_succ' n 6 : n ^ 7 = n * n ^ 6)]
  have key : ∀ x y : Γ, x ≤ max (n * t ^ 7 * w (coordinateWronskian D b 0 1)) (t ^ 8 * y) →
      y ≤ maxWronskianRatio D w b * n ^ 2 → x ≤ t * n ^ 7 * (M * n ^ 2) := by
    intro x y hx hy
    refine le_trans hx (max_le ?_ ?_)
    · calc n * t ^ 7 * w (coordinateWronskian D b 0 1) ≤ n * t ^ 7 * (M * n ^ 2) := mul_le_mul' le_rfl hp1
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
    · calc t ^ 8 * y ≤ t ^ 8 * (maxWronskianRatio D w b * n ^ 2) := mul_le_mul' le_rfl hy
        _ = t ^ 7 * (firstPairValuationRatio w b * n) * (maxWronskianRatio D w b * n ^ 2) := by
          rw [hTendstoEqBy, (pow_succ t 7 : t ^ 8 = t ^ 7 * t)]
        _ = n * t ^ 7 * ((firstPairValuationRatio w b * maxWronskianRatio D w b) * n ^ 2) := by ac_rfl
        _ ≤ n * t ^ 7 * (M * n ^ 2) :=
          mul_le_mul' le_rfl (mul_le_mul' (le_max_right _ _) le_rfl)
        _ ≤ t * n ^ 7 * (M * n ^ 2) := mul_le_mul' hnt le_rfl
  have htne : t ≠ 0 := by
    intro h0Impl
    have := le_max_left (w (b 0)) (w (b 1))
    rw [← ht, h0Impl, le_zero_iff, Valuation.zero_iff] at this
    exact hs.ne 0 this
  have ht0Impl : 0 < t * n ^ 7 := zero_lt_iff.mpr (mul_ne_zero htne (pow_ne_zero _ hn))
  obtain ⟨e1, e2⟩ := powEqEquivPerm_4 (D := D) b hs.eq
  have hSymbol_7 : w (coordinateWronskian D b 2 3) ≤ M * n ^ 2 := by
    apply le_of_mul_le_mul_left _ ht0Impl
    rcases le_total (w (b 1)) (w (b 0)) with h | h
    · have htbImpl : t = w (b 0) := max_eq_left h
      apply key _ (w (coordinateWronskian D b 0 3)) _ (hP 0 3)
      calc t * n ^ 7 * w (coordinateWronskian D b 2 3) = w (b 0 * b 2 ^ 7 * coordinateWronskian D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h2, htbImpl]
        _ = w (b 3 * b 1 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 0 3) := by rw [e1]
        _ ≤ max (w (b 3 * b 1 ^ 7 * coordinateWronskian D b 0 1)) (w (eighthPowerDifference b * coordinateWronskian D b 0 3)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h3]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_right _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
    · have htbImpl : t = w (b 1) := max_eq_right h
      apply key _ (w (coordinateWronskian D b 1 2)) _ (hP 1 2)
      calc t * n ^ 7 * w (coordinateWronskian D b 2 3) = w (b 1 * b 3 ^ 7 * coordinateWronskian D b 2 3) := by
            rw [map_mul, map_mul, map_pow, h3, htbImpl]
        _ = w (b 2 * b 0 ^ 7 * coordinateWronskian D b 0 1 + eighthPowerDifference b * coordinateWronskian D b 1 2) := by rw [e2]
        _ ≤ max (w (b 2 * b 0 ^ 7 * coordinateWronskian D b 0 1)) (w (eighthPowerDifference b * coordinateWronskian D b 1 2)) :=
            Valuation.map_add _ _ _
        _ ≤ _ := by
            refine max_le_max ?_ ?_
            · rw [map_mul, map_mul, map_pow, h2]
              exact mul_le_mul' (mul_le_mul' le_rfl
                (pow_le_pow_left₀ zero_le (le_max_left _ _) 7)) le_rfl
            · rw [map_mul]; exact mul_le_mul' hbe le_rfl
  unfold pairedWronskianRatio
  rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  exact max_le hp1 hSymbol_7

lemma powBoundInProof_1320 {F : Type} [Field F]
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) : eighthPowerGapRatio w b ≤ firstPairValuationRatio w b ^ 8 := by
  unfold eighthPowerGapRatio firstPairValuationRatio
  rw [div_pow, div_le_div_iff_of_pos_right (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (eighthPowerDifference b) ≤ max (w (b 0 ^ 8)) (w (b 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ _ := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
        (pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma powBoundInProof_1469 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hn : maxCoordinateValuation w b ≠ 0) :
    weightedWronskianRatio D w b ≤ (firstPairValuationRatio w b * maxWronskianRatio D w b) ^ 4 := by
  unfold weightedWronskianRatio
  set E := firstPairValuationRatio w b
  set P := maxWronskianRatio D w b
  set N := eighthPowerGapRatio w b
  set m := max N (w 4 * E ^ 8)
  by_cases h0 : E ^ 4 * m = 0
  · rw [h0, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr h0)]
  have hN : N ≤ E ^ 8 := powBoundInProof_1320 w b hn
  calc P ^ 4 * N ^ 2 = (P ^ 4 * N) * N := by rw [sq, mul_assoc]
    _ ≤ (P ^ 4 * E ^ 8) * m := mul_le_mul' (mul_le_mul' le_rfl hN) (le_max_left _ _)
    _ = (E * P) ^ 4 * (E ^ 4 * m) := by
      rw [mul_pow, (pow_add E 4 4 : E ^ 8 = E ^ 4 * E ^ 4)]
      simp only [mul_assoc, mul_comm, mul_left_comm]

theorem algebraMapIdentity_263 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hp : ¬ firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  have hs : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hn : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hnc : maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := valueNeZero_157 _ _ hs.ne
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  have hAlgebraMapNeRatFunc : ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := ⟨q, hE0⟩
  have hch : hAlgebraMapNeRatFunc.choose = q := qIdentity_41 S.finsuppStrictBound a _ hζ ha.eq hn _ _ hAlgebraMapNeRatFunc.choose_spec hE0
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound a)
        (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) 2 ^ 2) ^ 2 := by
    unfold xi2; rw [dif_neg hR0Impl, dif_pos hAlgebraMapNeRatFunc, hch]
  have detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := xLtY_7 (by
    rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hE0)
  have hPowIdentity_132 := hInsertNotMem
  unfold ToMultisetCondition at hPowIdentity_132
  rw [if_pos detFinThree_13] at hPowIdentity_132
  obtain ⟨r1, r2⟩ := hPowIdentity_132
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  set E := firstPairValuationRatio S.finsuppStrictBound c with hBallIdentity_2
  set P := maxWronskianRatio D S.finsuppStrictBound c with hPdef
  have hMulIdentity_505 : Z (E * P) := unfoldMapMul_2 (maxSupNonnegative _ hZImpl _) (supSupNonnegative _ hZImpl _)
  have hP : maxWronskianRatio D S.finsuppStrictBound a = P := (oneIdentityKeyEq S.finsuppStrictBound a _ hζ hD q).symm
  have hpn : firstWronskianRatio D S.finsuppStrictBound c = E * P := by
    refine le_antisymm (xLeY_31 (supNonnegativeSup _ hZImpl _) hMulIdentity_505 ?_) (not_lt.mp hp)
    have := monotoneInProof_35 r1.le
    rwa [mapDivMapPowEq_2 _ _ H, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, ← map_mul] at this
  have hm : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ E * P := by
    have hmdImpl : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ≤ E * P := by
      refine xLeY_31 (supNonnegativeSup_2 _ hZImpl _ _ _) hMulIdentity_505 ?_
      have := monotoneInProof_35 r2.le
      rwa [mapDivMapPowEq_3 _ _ H, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, ← map_mul] at this
    have := maxBound_68 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc c hnc
    rw [hpn, max_self] at this
    exact le_trans this (max_le hmdImpl (mul_le_of_le_one_left zero_le (oneStrictBound_43 _ h2).le))
  have hN : pairedWronskianRatio D S.finsuppStrictBound c = E * P := by
    refine le_antisymm ?_ (hpn ▸ nonnegativeBound_14 _ _)
    have := nonnegativeLeMax_2 S.finsuppStrictBound c hs hE0
    rwa [hpn, max_self] at this
  have hE1 : E ≤ 1 := oneBound_480 _ _
  have numInProof_6 : E * P ≤ P := mul_le_of_le_one_left zero_le hE1
  set T := (pairedWronskianRatio D S.finsuppStrictBound c * P) ^ 2 with hT
  have hClosedBallMembership : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = T := by
    rw [hx0, hP, hpn, hT, hN]
    congr 1
    apply max_eq_left
    calc scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ^ 2 ≤ (E * P) ^ 2 := pow_le_pow_left₀ zero_le hm 2
      _ = (E * P) * (E * P) := sq _
      _ ≤ E * P * P := mul_le_mul' le_rfl numInProof_6
  have hPowEqBy_391 : (E * P) ^ 4 ≤ T := by
    rw [hT, hN]
    calc (E * P) ^ 4 = ((E * P) * (E * P)) ^ 2 := by rw [← sq, ← pow_mul]
      _ ≤ (E * P * P) ^ 2 := pow_le_pow_left₀ zero_le (mul_le_mul' le_rfl numInProof_6) 2
  have hpos : weightedWronskianRatio D S.finsuppStrictBound c ≤ T := le_trans (powBoundInProof_1469 S.finsuppStrictBound c hnc) hPowEqBy_391
  have hA : L (max ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) (weightedWronskianRatio D (S.w d) c)) = L T := by
    rw [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, ← map_mul, ← map_pow,
      ← maxIdentity_118, max_eq_left hpos]
  rw [hxd, hClosedBallMembership]
  apply withZeroRecZeroCoeEq_3
  unfold maxNonnegative_3
  split_ifs with hPowIdentity_156
  · have hb := hB (S.w d) (S.δ d) c h2InProof_3 (S.ap d) hs hInsertNotMem detFinThree_13 hPowIdentity_156
    have hb' : L (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2) ≤ L T := by
      have := monotoneInProof_35 hb
      have e4 : L ((firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 4) = L ((E * P) ^ 4) := by
        rw [map_pow, map_pow, map_mul, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H]
      rw [maxIdentity_118, hA, e4, ← maxIdentity_118, max_eq_left hPowEqBy_391] at this
      exact this
    rw [maxIdentity_118, hA, max_eq_left hb']
  · rw [max_eq_left (zero_le : (0 : Γ) ≤ _), hA]

lemma valueNeZero_673 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (8 : F) ≠ 0 := by
  have h : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma powIdentity_855 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (a : Fin 4 → F) (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    a 2 ^ 7 * coordinateWronskian D a 2 3 = a 1 ^ 7 * coordinateWronskian D a 3 1 - a 0 ^ 7 * coordinateWronskian D a 3 0 := by
  have h := congrArg D ha
  simp only [map_add, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul] at h
  norm_num at h
  have h8Impl := valueNeZero_673 (K := K) (F := F)
  have hD : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have : (8 : F) * (a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) -
        a 2 ^ 7 * D (a 2)) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact absurd h' h8Impl
    · exact h'
  unfold coordinateWronskian
  linear_combination a 3 * hD - D (a 3) * ha

lemma subLtOne_50 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (h : w (x ^ 2 - 1) < 1) : w (x - 1) < 1 := by
  by_contra hx
  rw [not_lt] at hx
  have e : (x - 1) ^ 2 = (x ^ 2 - 1) - 2 * (x - 1) := by ring
  have hpos : 0 < w (x - 1) := lt_of_lt_of_le zero_lt_one hx
  have h3 : w (2 * (x - 1)) < w (x - 1) := by
    rw [map_mul]; exact mul_lt_of_lt_one_left hpos h2
  have h4 : w ((x ^ 2 - 1) - 2 * (x - 1)) < w (x - 1) :=
    lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (lt_of_lt_of_le h hx) h3)
  have h5 : w (x - 1) ≤ w (x - 1) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left zero_le hx
  rw [← e, map_pow] at h4
  exact absurd (lt_of_le_of_lt h5 h4) (lt_irrefl _)

lemma powBoundInProof_1858 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1)
    (y u : F) (hu : w (δ y - u) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * u) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * u = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - u) := by
    rw [sq]; ring
  rw [e]
  refine Valuation.map_add_le _ (by simpa [sq] using hm y y) ?_
  rw [map_mul, map_mul]
  calc w 2 * w y * w (δ y - u) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul_right hu _
    _ = w 2 * (w 2 * w y ^ 2) := by rw [sq]; ac_rfl
    _ ≤ 1 * (w 2 * w y ^ 2) := mul_le_mul_left h2 _
    _ = _ := one_mul _

lemma powBoundInProof_1867 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)) (h2 : w 2 ≤ 1) (x : F) :
    w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have h1 := powBoundInProof_1858 w δ hm h2 x (δ x) (by simp)
  have h3 := powBoundInProof_1858 w δ hm h2 (x ^ 2) (2 * x * δ x)
    (by rw [Valuation.map_pow w x 2]; exact h1)
  have h4 := powBoundInProof_1858 w δ hm h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [Valuation.map_pow w (x ^ 2) 2]; exact h3)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  rw [e1, e2] at h4
  simpa only [map_pow, ← pow_mul, Nat.reduceMul] using h4

lemma xLeY_22 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := mul_le_mul_left h c⁻¹
  simpa [mul_inv_cancel_right₀ hc] using this

lemma xLtY_6 {x y c : Γ} (h : x * c < y * c) : x < y := by
  rw [mul_comm x, mul_comm y] at h; exact lt_of_mul_lt_mul_left' h

lemma maxUnfoldLt {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordinateValuation w a ≠ 0) (hem : firstPairValuationRatio w a < 1) :
    w (a 0) < maxCoordinateValuation w a ∧ w (a 1) < maxCoordinateValuation w a ∧ w (a 2) = maxCoordinateValuation w a ∧ w (a 3) = maxCoordinateValuation w a := by
  have h01Impl : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    unfold firstPairValuationRatio at hem; rwa [div_lt_one₀ (zero_lt_iff.mpr hn)] at hem
  have h0 := lt_of_le_of_lt (le_max_left _ _) h01Impl
  have h1 := lt_of_le_of_lt (le_max_right _ _) h01Impl
  refine ⟨h0, h1, ?_, ?_⟩
  · by_contra h
    exact aevalIdentity_8 w a ha hn 0 1 2 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (leSupMemUnivLe w a 2) h)
  · by_contra h
    exact aevalIdentity_8 w a ha hn 0 1 3 (by decide) (by decide) (by decide) h0 h1
      (lt_of_le_of_ne (leSupMemUnivLe w a 3) h)

lemma neOfLtUnfoldEq {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (hnb : eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8) : w (a 0) = w (a 1) := by
  by_contra h
  apply ne_of_lt hnb
  unfold eighthPowerGapRatio firstPairValuationRatio
  rw [div_pow]
  congr 1
  unfold eighthPowerDifference
  rcases lt_or_gt_of_ne h with h | h
  · rw [Valuation.map_sub_eq_of_lt_right _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_right h.le]
  · rw [Valuation.map_sub_eq_of_lt_left _
      (by rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)),
      map_pow, max_eq_left h.le]

lemma unfoldValuationEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (i j : Fin 4) : w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
  rw [show coordinateWronskian D a j i = -coordinateWronskian D a i j by unfold coordinateWronskian; ring, Valuation.map_neg]

lemma powIdentity_450 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) (hn : maxCoordinateValuation w a ≠ 0)
    (h01Impl : w (a 0) = w (a 1)) (hm : w (a 1) < maxCoordinateValuation w a) (hm0 : 0 < w (a 1))
    (h2 : w (a 2) = maxCoordinateValuation w a) (h3 : w (a 3) = maxCoordinateValuation w a)
    (hp : w (coordinateWronskian D a 0 1) * maxCoordinateValuation w a < w (a 1) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2)) :
    w (coordinateWronskian D a 3 1) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  set N := maxCoordinateValuation w a with hN
  set m := w (a 1) with hMEqAdd
  set P := maxWronskianRatio D w a * N ^ 2 with hPdef
  have hNLeP : 0 < N := zero_lt_iff.mpr hn
  have hPle : ∀ i j, w (coordinateWronskian D a i j) ≤ P := fun i j => powBoundInProof_53 w a hn i j
  have hPp : 0 < P := by
    have := lt_of_le_of_lt zero_le hp
    have hP0 : P ≠ 0 := by
      intro h0; rw [h0, mul_zero] at this; exact lt_irrefl _ this
    exact zero_lt_iff.mpr hP0
  by_contra hNeInProof
  have hAddEqValuation_5 : w (coordinateWronskian D a 3 1) < P := lt_of_le_of_ne (hPle 3 1) hNeInProof
  have hAddEqAddComm_2 : w (coordinateWronskian D a 1 3) < P := by rw [unfoldValuationEq_3]; exact hAddEqValuation_5
  have aIdentity_3 : w (coordinateWronskian D a 0 1) < P := by
    refine xLtY_6 (c := N) (lt_of_lt_of_le hp ?_)
    rw [mul_comm P]; exact mul_le_mul_left hm.le _
  have hLeMaxOfLeRightIdentity : w (coordinateWronskian D a 0 3) < P := by
    have e : a 1 * coordinateWronskian D a 0 3 = -(a 0 * coordinateWronskian D a 3 1 + a 3 * coordinateWronskian D a 1 0) := by unfold coordinateWronskian; ring
    have hb : w (a 1 * coordinateWronskian D a 0 3) < m * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, h01Impl]; exact mul_lt_mul_of_pos_left hAddEqValuation_5 hm0
      · rw [map_mul, h3, unfoldValuationEq_3, mul_comm]; exact hp
    rw [map_mul] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hAddEqValuation_4 : w (coordinateWronskian D a 2 3) < P := by
    have e := powIdentity_855 D a ha
    have hb : w (a 2 ^ 7 * coordinateWronskian D a 2 3) < m ^ 7 * P := by
      rw [e]
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, map_pow]; exact mul_lt_mul_of_pos_left hAddEqValuation_5 (pow_pos hm0 7)
      · rw [map_mul, map_pow, h01Impl, unfoldValuationEq_3]
        exact mul_lt_mul_of_pos_left hLeMaxOfLeRightIdentity (pow_pos hm0 7)
    rw [map_mul, map_pow, h2] at hb
    have : N ^ 7 * w (coordinateWronskian D a 2 3) < N ^ 7 * P :=
      lt_of_lt_of_le hb (mul_le_mul_left (pow_le_pow_left₀ zero_le hm.le 7) _)
    exact lt_of_mul_lt_mul_left' this
  have hByIdentity_129 : w (coordinateWronskian D a 0 2) < P := by
    have e : a 3 * coordinateWronskian D a 0 2 = -(a 0 * coordinateWronskian D a 2 3 + a 2 * coordinateWronskian D a 3 0) := by unfold coordinateWronskian; ring
    have hb : w (a 3 * coordinateWronskian D a 0 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul, h01Impl]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hAddEqValuation_4 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2, unfoldValuationEq_3]; exact mul_lt_mul_of_pos_left hLeMaxOfLeRightIdentity hNLeP
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hAddEqValuation_2 : w (coordinateWronskian D a 1 2) < P := by
    have e : a 3 * coordinateWronskian D a 1 2 = -(a 1 * coordinateWronskian D a 2 3 + a 2 * coordinateWronskian D a 3 1) := by unfold coordinateWronskian; ring
    have hb : w (a 3 * coordinateWronskian D a 1 2) < N * P := by
      rw [e, Valuation.map_neg]
      refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hAddEqValuation_4 hm0) (mul_le_mul_left hm.le _)
      · rw [map_mul, h2]; exact mul_lt_mul_of_pos_left hAddEqValuation_5 hNLeP
    rw [map_mul, h3] at hb
    exact lt_of_mul_lt_mul_left' hb
  have hallImpl : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D a q.1 q.2) < P := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> dsimp only <;>
      first
      | (simp [coordinateWronskian]; exact hPp)
      | exact aIdentity_3 | exact hByIdentity_129 | exact hLeMaxOfLeRightIdentity | exact hAddEqValuation_2 | exact hAddEqAddComm_2 | exact hAddEqValuation_4
      | (rw [unfoldValuationEq_3]; exact aIdentity_3) | (rw [unfoldValuationEq_3]; exact hByIdentity_129)
      | (rw [unfoldValuationEq_3]; exact hLeMaxOfLeRightIdentity) | (rw [unfoldValuationEq_3]; exact hAddEqValuation_2)
      | (rw [unfoldValuationEq_3]; exact hAddEqAddComm_2) | (rw [unfoldValuationEq_3]; exact hAddEqValuation_4)
  have hsup : maxWronskianRatio D w a * N ^ 2 < P := by
    unfold maxWronskianRatio
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
    exact (Finset.sup_lt_iff hPp).mpr fun q _ => hallImpl q
  exact lt_irrefl _ hsup

lemma powIdentity_729 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (b G : F) (hb : b = a 1 / a 3) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0)
    (hg : eighthPowerDifference a / a 3 ^ 8 = b ^ 8 * G) (hG0Impl : G ≠ 0) (hDb0 : D b ≠ 0)
    (hplImpl : coordinateWronskian D a 3 1 = D b * a 3 ^ 2) (ofMulPow_2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ a * (2 * a 1 ^ 6) =
      a 3 ^ 6 * D b ^ 2 * (δ (b ^ 8 * G) - δ b * D (b ^ 8 * G) / D b) := by
  have hSubEqMvPolynomial : eighthPowerDifference a = b ^ 8 * G * a 3 ^ 8 := by rw [← hg]; field_simp
  unfold equivPermLam_2 lam symbol
  rw [hg, ← hb, hSubEqMvPolynomial, hplImpl]
  generalize δ (b ^ 8 * G) = u
  generalize δ b = v
  generalize D (b ^ 8 * G) = Dg
  generalize D b = IsIntegralIsIntegralAlgebraMap at hDb0 ⊢
  subst hb
  field_simp

lemma valueNeZero_349 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
  rwa [map_ofNat] at h

lemma powBoundInProof_1142 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D a) (hem : firstPairValuationRatio w a < 1)
    (hpn : firstWronskianRatio D w a < firstPairValuationRatio w a * maxWronskianRatio D w a) (hmn : firstPairValuationRatio w a * maxWronskianRatio D w a ≤ scaledMinorValuationRatio D w δ a 2)
    (hnb : eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8) :
    (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 ≤ w (equivPermLam_2 D δ a) := by
  have hn : maxCoordinateValuation w a ≠ 0 := valueNeZero_157 w a hs.ne
  obtain ⟨-, h1l, hN2, hPowBound_4⟩ := maxUnfoldLt w a hs.eq hn hem
  have h01Impl := neOfLtUnfoldEq w a hnb
  have hNeInProof : ∀ i, a i ≠ 0 := hs.ne
  have hm0 : 0 < w (a 1) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hNeInProof 1))
  have memComplSingletonIff : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr (valueNeZero_349 (K := K))
  have h2p : 0 < w 2 := zero_lt_iff.mpr memComplSingletonIff
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  obtain ⟨N, hNdImpl⟩ : ∃ N, N = maxCoordinateValuation w a := ⟨_, rfl⟩
  obtain ⟨m, hmdImpl⟩ : ∃ m, m = w (a 1) := ⟨_, rfl⟩
  rw [← hNdImpl] at hn hN2 hPowBound_4 h1l
  rw [← hmdImpl] at h01Impl hm0 h1l
  have hNLeP : 0 < N := zero_lt_iff.mpr hn
  have symbolInProof_4 : firstPairValuationRatio w a = m / N := by unfold firstPairValuationRatio; rw [h01Impl, ← hmdImpl, max_self, hNdImpl]
  have e3Impl : N ^ 3 = N ^ 2 * N := pow_succ N 2
  have hp : w (coordinateWronskian D a 0 1) * N < m * (maxWronskianRatio D w a * N ^ 2) := by
    have := mul_lt_mul_of_pos_right hpn (pow_pos hNLeP 3)
    unfold firstWronskianRatio at this
    rw [symbolInProof_4, ← hNdImpl] at this
    calc w (coordinateWronskian D a 0 1) * N = w (coordinateWronskian D a 0 1) / N ^ 2 * N ^ 3 := by
          rw [e3Impl, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      _ < m / N * maxWronskianRatio D w a * N ^ 3 := this
      _ = m * (maxWronskianRatio D w a * N ^ 2) := by
          rw [e3Impl, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
  have hPowIdentity_267 : w (coordinateWronskian D a 3 1) = maxWronskianRatio D w a * N ^ 2 := by
    subst hNdImpl hmdImpl; exact powIdentity_450 D w a hs.eq hn h01Impl h1l hm0 hN2 hPowBound_4 hp
  obtain ⟨P, hNatDegreeLeN⟩ : ∃ P, P = maxWronskianRatio D w a * N ^ 2 := ⟨_, rfl⟩
  rw [← hNatDegreeLeN] at hp hPowIdentity_267
  have hValueNeZero_27 : maxWronskianRatio D w a ≠ 0 := valueNeZero_266 w a hs
  have hPp : 0 < P := by
    rw [hNatDegreeLeN]; exact zero_lt_iff.mpr (mul_ne_zero hValueNeZero_27 (pow_ne_zero _ hn))

  have hmi : m * P ≤ w 4 * w (deletedCoordinateMinor D a (δ ∘ a) 2) := by
    have := mul_le_mul_left hmn (N ^ 3)
    unfold scaledMinorValuationRatio scaledDifferentialMinor at this
    rw [symbolInProof_4, ← hNdImpl, div_mul_cancel₀ _ (pow_ne_zero _ hn), map_mul] at this
    calc m * P = m / N * maxWronskianRatio D w a * N ^ 3 := by
          rw [hNatDegreeLeN, e3Impl, mul_comm (N ^ 2) N, mul_mul_mul_comm, div_mul_cancel₀ _ hn]
      _ ≤ _ := this
  obtain ⟨A, hA⟩ : ∃ A, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = a 1 / a 3 := ⟨_, rfl⟩
  have hMem_22 : w A = 1 := by rw [hA, Valuation.map_div, h01Impl, ← hmdImpl, div_self hm0.ne']
  have hbw : w b = m / N := by rw [hb, Valuation.map_div, ← hmdImpl, hPowBound_4]
  have hembImpl : firstPairValuationRatio w a = w b := by rw [symbolInProof_4, hbw]
  have isIntegralAdjoin_72 : w b * N = m := by rw [hbw, div_mul_cancel₀ _ hn]
  have hb0Impl : w b ≠ 0 := by
    intro h0; rw [h0, zero_mul] at isIntegralAdjoin_72; exact hm0.ne' isIntegralAdjoin_72.symm
  have hbe : eighthPowerDifference a = a 1 ^ 8 * (A ^ 8 - 1) := by
    rw [hA]; unfold eighthPowerDifference; have := hNeInProof 1; field_simp
  have hG0Impl : A ^ 8 - 1 ≠ 0 := by
    intro h0; apply hs.off.1
    have := hbe; rw [h0, mul_zero] at this; unfold eighthPowerDifference at this; exact sub_eq_zero.mp this
  have hMvPowerSeriesIdentity : w (A ^ 8 - 1) < 1 := by
    have := mul_lt_mul_of_pos_right hnb (pow_pos hNLeP 8)
    unfold eighthPowerGapRatio at this
    rw [symbolInProof_4, ← hNdImpl, div_mul_cancel₀ _ (pow_ne_zero _ hn), div_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn), hbe, map_mul, map_pow, ← hmdImpl] at this
    exact lt_of_mul_lt_mul_left' (by rwa [mul_one])
  have frameInProof_4 : w (A ^ 4 - 1) < 1 := subLtOne_50 w h2 (A ^ 4) (by rw [← pow_mul]; exact hMvPowerSeriesIdentity)
  have hA2 : w (A ^ 2 - 1) < 1 := subLtOne_50 w h2 (A ^ 2) (by rw [← pow_mul]; exact frameInProof_4)
  have hA1 : w (A - 1) < 1 := subLtOne_50 w h2 A hA2
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 A hA1
  have hDepth : w (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt hR (max_lt ?_ (max_lt ?_ hMvPowerSeriesIdentity))
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hA2.le) h2
    · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hDb : D b = coordinateWronskian D a 3 1 / a 3 ^ 2 := by
    rw [hb, Derivation.leibniz_div]; unfold coordinateWronskian; simp only [smul_eq_mul]
    have := hNeInProof 3; field_simp
  have hDA : D A = coordinateWronskian D a 1 0 / a 1 ^ 2 := by
    rw [hA, Derivation.leibniz_div]; unfold coordinateWronskian; simp only [smul_eq_mul]
    have := hNeInProof 1; field_simp
  have hAddEqSubringIdentity : w (D b) = maxWronskianRatio D w a := by
    rw [hDb, Valuation.map_div, map_pow, hPowBound_4, hPowIdentity_267, hNatDegreeLeN,
      mul_div_cancel_right₀ _ (pow_ne_zero _ hn)]
  have hDb0 : D b ≠ 0 := fun h => hValueNeZero_27 (by rw [← hAddEqSubringIdentity, h, map_zero])

  have he : w (δ (a 0) - A * δ (a 1) - a 1 * δ A) ≤ w 2 * m := by
    have := hm A (a 1)
    have e : A * a 1 = a 0 := by rw [hA]; have := hNeInProof 1; field_simp
    rwa [e, hMem_22, one_mul, ← hmdImpl] at this
  have heImpl : w (δ (a 1) - b * δ (a 3) - a 3 * δ b) ≤ w 2 * m := by
    have := hm b (a 3)
    have e : b * a 3 = a 1 := by rw [hb]; have := hNeInProof 3; field_simp
    rwa [e, hPowBound_4, isIntegralAdjoin_72] at this
  have SubDegCondition : (δ A * D b - δ b * D A) * (a 1 ^ 2 * a 3 ^ 2) = -(a 1 * deletedCoordinateMinor D a (δ ∘ a) 2) +
      (a 3 * coordinateWronskian D a 1 0 * (δ (a 1) - b * δ (a 3) - a 3 * δ b) -
        a 1 * coordinateWronskian D a 3 1 * (δ (a 0) - A * δ (a 1) - a 1 * δ A)) := by
    rw [addIdentity_717, hDb, hDA]
    simp only [Function.comp_apply]
    have h1 := hNeInProof 1; have h3 := hNeInProof 3
    subst hA hb; unfold coordinateWronskian; field_simp; ring
  have hMulIdentity_118 : w (deletedCoordinateMinor D a (δ ∘ a) 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hmi
    exact absurd (lt_of_lt_of_le (mul_pos hm0 hPp) hmi) (lt_irrefl _)
  have hZImpl : w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2) = m * w (deletedCoordinateMinor D a (δ ∘ a) 2) := by
    have h := congrArg w SubDegCondition
    rw [map_mul, map_mul, map_pow, map_pow, hPowBound_4, ← hmdImpl] at h
    rw [h, Valuation.map_add_eq_of_lt_left, Valuation.map_neg, map_mul, ← hmdImpl]
    rw [Valuation.map_neg, map_mul, ← hmdImpl]
    have hE : m * P * (w 2 * m) < m * w (deletedCoordinateMinor D a (δ ∘ a) 2) := by
      calc m * P * (w 2 * m) ≤ w 4 * w (deletedCoordinateMinor D a (δ ∘ a) 2) * (w 2 * m) :=
            mul_le_mul_left hmi _
        _ = w 8 * (m * w (deletedCoordinateMinor D a (δ ∘ a) 2)) := by rw [mulIdentity_213]; ac_rfl
        _ < m * w (deletedCoordinateMinor D a (δ ∘ a) 2) :=
            mul_lt_of_lt_one_left (mul_pos hm0 (zero_lt_iff.mpr hMulIdentity_118)) (oneStrictBound_43 w h2)
    refine lt_of_le_of_lt (Valuation.map_sub_le _ ?_ ?_) hE
    · rw [map_mul, map_mul, hPowBound_4, unfoldValuationEq_3 D w a 0 1]
      calc N * w (coordinateWronskian D a 0 1) * w (δ (a 1) - b * δ (a 3) - a 3 * δ b)
          ≤ N * w (coordinateWronskian D a 0 1) * (w 2 * m) := mul_le_mul_right heImpl _
        _ ≤ m * P * (w 2 * m) := mul_le_mul_left (by rw [mul_comm]; exact hp.le) _
    · rw [map_mul, map_mul, ← hmdImpl, hPowIdentity_267]
      exact mul_le_mul_right he _

  have hcompG : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, sub_zero, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have hPowIdentity_317 : δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b =
      8 * A ^ 7 * (δ A * D b - δ b * D A) / D b +
        2 * ((A ^ 4 - 1) + (δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) := by
    have ofMulPow_2 : (2 : F) ≠ 0 := valueNeZero_349 (K := K)
    rw [hcompG]; field_simp; ring
  have hk : w 2 * maxWronskianRatio D w a ≤ w 8 * w (δ A * D b - δ b * D A) := by
    refine xLeY_22 (mul_ne_zero (pow_ne_zero 2 hm0.ne') (pow_ne_zero 2 hn)) ?_
    calc w 2 * maxWronskianRatio D w a * (m ^ 2 * N ^ 2) = w 2 * m * (m * P) := by rw [hNatDegreeLeN, sq]; ac_rfl
      _ ≤ w 2 * m * (w 4 * w (deletedCoordinateMinor D a (δ ∘ a) 2)) := mul_le_mul_right hmi _
      _ = w 8 * (w (δ A * D b - δ b * D A) * (m ^ 2 * N ^ 2)) := by rw    [hZImpl, mulIdentity_213]; ac_rfl
      _ = _ := (mul_assoc _ _ _).symm
  have hPowEqBy_743 : w 2 ≤ w (8 * A ^ 7 * (δ A * D b - δ b * D A) / D b) := by
    rw [Valuation.map_div, map_mul, map_mul, map_pow, hMem_22, one_pow, mul_one, hAddEqSubringIdentity,
      le_div_iff₀ (zero_lt_iff.mpr hValueNeZero_27)]
    exact hk
  have hQ : w 2 ≤ w (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) := by
    rw [hPowIdentity_317, Valuation.map_add_eq_of_lt_left]
    · exact hPowEqBy_743
    · refine lt_of_lt_of_le ?_ hPowEqBy_743
      rw [map_mul]
      refine mul_lt_of_lt_one_right h2p
        (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt frameInProof_4 hDepth))
  have hAevalEqPow := powBoundInProof_1867 w δ hm h2.le b
  have he1 := hm (b ^ 8) (A ^ 8 - 1)
  have hCastSuccIdentity : D (b ^ 8 * (A ^ 8 - 1)) = 8 * b ^ 7 * D b * (A ^ 8 - 1) + b ^ 8 * D (A ^ 8 - 1) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      nsmul_eq_mul]
    norm_num; ring
  have IYImpl : δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b =
      b ^ 8 * (δ (A ^ 8 - 1) - δ b * D (A ^ 8 - 1) / D b) +
        ((A ^ 8 - 1) * (δ (b ^ 8) - 8 * b ^ 7 * δ b) +
          (δ (b ^ 8 * (A ^ 8 - 1)) - b ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (b ^ 8))) := by
    rw [hCastSuccIdentity]; field_simp; ring
  have hY : w b ^ 8 * w 2 ≤ w (δ (b ^ 8 * (A ^ 8 - 1)) - δ b * D (b ^ 8 * (A ^ 8 - 1)) / D b) := by
    rw [IYImpl, Valuation.map_add_eq_of_lt_left]
    · rw [map_mul, map_pow]; exact mul_le_mul_right hQ _
    · rw [map_mul, map_pow]
      have hx : 0 < w 2 * w b ^ 8 := mul_pos h2p (pow_pos (zero_lt_iff.mpr hb0Impl) 8)
      refine lt_of_lt_of_le ?_ (mul_le_mul_right hQ _)
      refine lt_of_le_of_lt (Valuation.map_add_le _ ?_ ?_)
        (by rw [mul_comm (w b ^ 8) (w 2)]; exact mul_lt_of_lt_one_right hx hMvPowerSeriesIdentity :
          w 2 * w b ^ 8 * w (A ^ 8 - 1) < w b ^ 8 * w 2)
      · rw [map_mul]
        calc w (A ^ 8 - 1) * w (δ (b ^ 8) - 8 * b ^ 7 * δ b) ≤ w (A ^ 8 - 1) * (w 2 * w b ^ 8) :=
              mul_le_mul_right hAevalEqPow _
          _ = w 2 * w b ^ 8 * w (A ^ 8 - 1) := by ac_rfl
      · rw [map_pow] at he1; rw [mul_assoc]; exact he1

  have hg : eighthPowerDifference a / a 3 ^ 8 = b ^ 8 * (A ^ 8 - 1) := by
    rw [hbe, hb]; have := hNeInProof 3; field_simp
  have hPowIdentityIdentity_9 := powIdentity_729 D δ a b (A ^ 8 - 1) hb (hNeInProof 1) (hNeInProof 3) hg hG0Impl hDb0
    (by rw [hDb]; have := hNeInProof 3; field_simp) (valueNeZero_349 (K := K))
  have hw := congrArg w hPowIdentityIdentity_9
  simp only [map_mul, map_pow] at hw
  rw [hPowBound_4, hAddEqSubringIdentity, ← hmdImpl] at hw
  rw [hembImpl]
  refine xLeY_22 (mul_ne_zero memComplSingletonIff (pow_ne_zero 6 hm0.ne')) ?_
  rw [hw]
  calc (w b * maxWronskianRatio D w a) ^ 2 * (w 2 * m ^ 6) = N ^ 6 * maxWronskianRatio D w a ^ 2 * (w b ^ 8 * w 2) := by
        rw [← isIntegralAdjoin_72, mul_pow, mul_pow, show w b ^ 8 = w b ^ 2 * w b ^ 6 by rw [← pow_add]]
        ac_rfl
    _ ≤ _ := mul_le_mul_right hY _

lemma nonnegativeLeMax_3 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (hs : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) : pairedWronskianRatio D w a ≤ max (firstWronskianRatio D w a) (firstPairValuationRatio w a ^ 7 * maxWronskianRatio D w a) := by
  have hn := valueNeZero_157 w a hs.ne
  obtain ⟨-, -, hN2, -⟩ := maxUnfoldLt w a hs.eq hn hem
  have hM : ∀ i, i = 0 ∨ i = 1 → w (a i) ≤ firstPairValuationRatio w a * maxCoordinateValuation w a := by
    intro i hi; unfold firstPairValuationRatio; rw [div_mul_cancel₀ _ hn]
    rcases hi with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  have h23 : w (coordinateWronskian D a 2 3) ≤ firstPairValuationRatio w a ^ 7 * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    have e := powIdentity_855 D a hs.eq
    have hb : w (a 2 ^ 7 * coordinateWronskian D a 2 3) ≤ (firstPairValuationRatio w a * maxCoordinateValuation w a) ^ 7 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) := by
      rw [e]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul, map_pow] <;>
        exact mul_le_mul' (pow_le_pow_left₀ zero_le (hM _ (by simp)) 7) (powBoundInProof_53 w a hn _ _)
    rw [map_mul, map_pow, hN2] at hb
    apply xLeY_22 (pow_ne_zero 7 hn)
    calc w (coordinateWronskian D a 2 3) * maxCoordinateValuation w a ^ 7 = maxCoordinateValuation w a ^ 7 * w (coordinateWronskian D a 2 3) := mul_comm _ _
      _ ≤ _ := hb
      _ = _ := by rw [mul_pow]; simp only [mul_comm, mul_assoc, mul_left_comm]
  unfold pairedWronskianRatio firstWronskianRatio
  exact maxBound_89 (pow_ne_zero _ hn) (max_le_max le_rfl h23)

lemma powBoundInProof_956 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    eighthPowerGapRatio w a ≤ firstPairValuationRatio w a ^ 8 := by
  unfold eighthPowerGapRatio firstPairValuationRatio; rw [div_pow]
  apply divEqMulInvMulLeMulLeftLe_4
  unfold eighthPowerDifference
  exact Valuation.map_sub_le _
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_left _ _) 8)
    (by rw [map_pow]; exact pow_le_pow_left₀ zero_le (le_max_right _ _) 8)

lemma powBoundInProof_1265 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) : weightedWronskianRatio D w a ≤ (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 4 := by
  have hnb := powBoundInProof_956 w a
  unfold weightedWronskianRatio
  by_cases hY : firstPairValuationRatio w a ^ 4 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8) = 0
  · rw [hY, div_zero]; exact zero_le
  rw [div_le_iff₀ (zero_lt_iff.mpr hY)]
  calc maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2
      ≤ maxWronskianRatio D w a ^ 4 * (firstPairValuationRatio w a ^ 8 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8)) :=
        mul_le_mul_right (by rw [sq]; exact mul_le_mul' hnb (le_max_left _ _)) _
    _ = (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 4 * (firstPairValuationRatio w a ^ 4 * max (eighthPowerGapRatio w a) (w 4 * firstPairValuationRatio w a ^ 8)) := by
        rw [mul_pow, show firstPairValuationRatio w a ^ 8 = firstPairValuationRatio w a ^ 4 * firstPairValuationRatio w a ^ 4 by rw [← pow_add]]
        simp only [mul_comm, mul_assoc, mul_left_comm]

lemma powIdentity_881 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (h4 : w 4 ≤ 1) (hm : firstPairValuationRatio w a ≠ 0)
    (ht : eighthPowerGapRatio w a = firstPairValuationRatio w a ^ 8) : weightedWronskianRatio D w a = (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 4 := by
  unfold weightedWronskianRatio
  rw [ht, max_eq_left (mul_le_of_le_one_left zero_le h4),
    div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
  simp only [mul_pow, ← pow_mul, ← pow_add]
  rw [mul_comm (firstPairValuationRatio w a ^ 4), mul_assoc, ← pow_add]

lemma mulIdentity_1006 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π : Fin 4 → Fin 4, Function.Surjective π ∧ ∃ u : Fin 4 → F, (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, subMemSubmodule a ζ q i = u i * a (π i) := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨![0, 1, 2, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 3, 0, 1], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 2, 1, 3], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![1, 3, 0, 2], by decide, ![1, 1, 1, 1], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨![0, 3, 2, 1], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨![2, 1, 0, 3], by decide, ![1, ζ, 1, ζ], fun i => by fin_cases i <;> simp,
      fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

lemma mulIdentityMapOneEq_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  obtain ⟨π, hπ, u, hu, hc⟩ := mulIdentity_1006 a ζ q
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact map_one w
    · rw [h]; exact oneIdentity_122 w ζ hζ
  have hValuationEqOne : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h]; exact D.map_one_eq_zero
    · rw [h]; exact hD
  have hplImpl : ∀ i j, w (coordinateWronskian D (subMemSubmodule a ζ q) i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    have e : coordinateWronskian D (subMemSubmodule a ζ q) i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
      unfold coordinateWronskian; rw [hc i, hc j, Derivation.leibniz, Derivation.leibniz, hValuationEqOne i, hValuationEqOne j]
      simp only [smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold maxWronskianRatio; rw [oneIdentityMaxIdentityEq w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun r _ => by
      rw [hplImpl]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (coordinateWronskian D a r.1 r.2))
        (Finset.mem_univ (π r.1, π r.2))
  · exact Finset.sup_le fun r _ => by
      obtain ⟨i, hi⟩ := hπ r.1
      obtain ⟨j, hj⟩ := hπ r.2
      have : w (coordinateWronskian D a r.1 r.2) = w (coordinateWronskian D (subMemSubmodule a ζ q) i j) := by rw [hplImpl, hi, hj]
      rw [this]
      exact Finset.le_sup (f := fun r : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a ζ q) r.1 r.2))
        (Finset.mem_univ (i, j))

lemma xLeY_20 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y := by
  by_contra h'
  exact absurd h (not_le.mpr (withZeroRecZeroCoeLt hy hx (not_le.mp h')))

lemma maxMonotone {F : Type} [Field F] (finsuppStrictBound w' : Valuation F Γ) (hZImpl : ∀ g, Z (finsuppStrictBound g))
    (H : ∀ g, L (w' g) = L (finsuppStrictBound g)) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w' δ) : IsHomogeneousSubalgebraCondition 2 finsuppStrictBound δ where
  add g h := xLeY_20 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (maxInProof_69 (hZImpl _) (hZImpl _))) (by
    have := monotoneInProof_35 (hap.add g h); simp only [map_mul, maxIdentity_118, H] at this
    simpa only [map_mul, maxIdentity_118] using this)
  mul g h := xLeY_20 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (hZImpl _))) (by
    have := monotoneInProof_35 (hap.mul g h); simp only [map_mul, H] at this
    simpa only [map_mul] using this)
  prime := xLeY_20 (hZImpl _) (unfoldMapMul_2 (hZImpl _) (hZImpl _)) (by
    have := monotoneInProof_35 hap.prime; simp only [map_mul, H] at this
    simpa only [map_mul] using this)

theorem algebraMapIdentity_292 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hp : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  obtain ⟨ζ, tgInProof⟩ : ∃ ζ, ζ = algebraMap K F z := ⟨_, rfl⟩
  rw [← tgInProof] at hR0Impl hInsertNotMem hE0 hp ⊢
  have hζ : ζ ^ 8 = -1 := by rw [tgInProof, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := by rw [tgInProof]; exact D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ h2 S.subgroupEquivIdentity hζ ha q).1
  have hxd : xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  have hAlgebraMapNeRatFunc : ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q') < 1 := ⟨q, hE0⟩
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a ζ =
      max (firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a ζ q) * maxWronskianRatio D S.finsuppStrictBound a) (scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q) 2 ^ 2) ^ 2 := by
    unfold xi2
    rw [dif_neg hR0Impl, dif_pos hAlgebraMapNeRatFunc,
      qIdentity_41 S.finsuppStrictBound a ζ hζ ha.eq (valueNeZero_157 _ a ha.ne) _ _ hAlgebraMapNeRatFunc.choose_spec hE0]
  have hDetFinThree_39 : ¬ ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a ζ q) := fun h => hR0Impl ⟨q, h⟩
  rw [hxd, hx0, ← mulIdentityMapOneEq_2 D S.finsuppStrictBound a ζ hζ hD q]
  generalize subMemSubmodule a ζ q = c at hscImpl hInsertNotMem hE0 hp hDetFinThree_39 ⊢
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ c hscImpl.ne
  have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) c < 1 := xLtY_7 (by
    rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hE0)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c ≠ 0 := by
    unfold firstPairValuationRatio
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le ?_ (le_max_left _ _))) hn0Impl
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr (hscImpl.ne 0))
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound c ≠ 0 := valueNeZero_266 _ c hscImpl
  have hee : 0 < firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := zero_lt_iff.mpr (mul_ne_zero hEmNeZero hValueNeZero_27)
  have h8Impl := oneStrictBound_43 S.finsuppStrictBound h2
  have hmn0 : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 := by
    have := hDetFinThree_39; unfold ToMultisetCondition at this; rw [if_pos hE0, not_and_or, not_lt, not_lt] at this
    rcases this with h | h
    · exact absurd hp (not_lt.mpr h)
    · exact h
  have e1 := maxBound_68 S.finsuppStrictBound S.δ0 (S.δ d) φ hc c hn0Impl
  have e2 := maxBound_68 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c hn0Impl
  rw [max_eq_left hp.le] at e1 e2
  have hMulEqBy_105 : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ≤ firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c := by
    have hr := hInsertNotMem; unfold ToMultisetCondition at hr; rw [if_pos hLeAntisymmIdentity_6] at hr
    apply xLeY_20 (supNonnegativeSup_2 _ hZImpl _ _ _) (unfoldMapMul_2 (maxSupNonnegative _ hZImpl _) (supSupNonnegative _ hZImpl _))
    have := monotoneInProof_35 hr.2.le
    rwa [mapDivMapPowEq_3 _ _ H, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, ← map_mul] at this
  have hMulIdentity_384 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 = firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c :=
    le_antisymm (le_trans e2 (max_le hMulEqBy_105 (mul_le_of_le_one_left zero_le h8Impl.le))) hmn0
  have hmn' : firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c ≤ scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 := by
    rcases le_max_iff.mp (le_trans hmn0 e2) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt h (mul_lt_of_lt_one_left hee h8Impl)) (lt_irrefl _)
  rw [hMulIdentity_384]
  apply withZeroRecZeroCoeEq_3
  have hsq : ∀ x y : Γ, max x y ^ 2 = max (x ^ 2) (y ^ 2) := fun x y =>
    (show Monotone (fun t : Γ => t ^ 2) from fun s t h => pow_le_pow_left₀ zero_le h 2).map_max
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hnn := nonnegativeLeMax_3 D S.finsuppStrictBound c hscImpl hE0
  have hpos := powBoundInProof_1265 D S.finsuppStrictBound c
  have hAlgebraMapEqBy_3 : Z (weightedWronskianRatio D S.finsuppStrictBound c) :=
    divEqMulInvSucc (unfoldMapMul_2 (succPowSucc_15 (supSupNonnegative _ hZImpl _) 4) (succPowSucc_15 (supNonnegative _ hZImpl _) 2))
      (unfoldMapMul_2 (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 4) (maxInProof_69 (supNonnegative _ hZImpl _) (unfoldMapMul_2 (hZImpl 4) (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8))))
  obtain ⟨X, hX⟩ : ∃ X, X = max (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) :=
    ⟨_, rfl⟩
  rw [← hX]
  have hNonnegativeEqBy_2 : (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ X ^ 2 := by
    apply pow_le_pow_left₀ zero_le
    rw [hX]
    rcases le_max_iff.mp hnn with h | h
    · exact le_max_of_le_left (mul_le_mul_left h _)
    · refine le_max_of_le_right (le_trans (mul_le_mul_left h _) ?_)
      calc firstPairValuationRatio S.finsuppStrictBound c ^ 7 * maxWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c
          = firstPairValuationRatio S.finsuppStrictBound c ^ 5 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 := by
            rw [mul_pow, show firstPairValuationRatio S.finsuppStrictBound c ^ 7 = firstPairValuationRatio S.finsuppStrictBound c ^ 5 * firstPairValuationRatio S.finsuppStrictBound c ^ 2 by rw [← pow_add],
              sq (maxWronskianRatio D S.finsuppStrictBound c)]
            simp only [mul_assoc]
        _ ≤ 1 * (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 :=
            mul_le_mul_left (pow_le_one₀ zero_le (oneBound_480 _ _)) _
        _ = _ := one_mul _
  have hPowEqBy_388 : (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 ≤ X ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_le_pow_left₀ zero_le (by rw [hX]; exact le_max_right _ _) 2
  have hMulEqBy_97 : (firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 ≤ (pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2 :=
    pow_le_pow_left₀ zero_le (mul_le_mul_left (nonnegativeBound_14 _ _) _) 2
  have hX2 : X ^ 2 = max ((firstWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4) := by
    rw [hX, hsq, ← pow_mul]
  have hPowIdentity_883 : eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8 → eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := fun h =>
    xLtY_7 (by
      rw [mapDivMapPowEq_4 _ _ H, map_pow, mapDivMaxIdentityEq _ _ H, ← map_pow]
      exact withZeroRecZeroCoeLt (supNonnegative _ hZImpl _) (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8) h)
  have hPowIdentity_786 : ¬ eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8 → weightedWronskianRatio D S.finsuppStrictBound c = (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4 :=
    fun h => powIdentity_881 D S.finsuppStrictBound c h4 hEmNeZero
      (le_antisymm (powBoundInProof_956 _ _) (not_lt.mp h))
  unfold maxNonnegative_3
  by_cases hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8
  · rw [if_pos hPowIdentity_156]
    have hL : L (max (max ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) (weightedWronskianRatio D (S.w d) c))
        (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2)) = L (max (max ((pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2)
          (weightedWronskianRatio D S.finsuppStrictBound c)) (S.finsuppStrictBound (equivPermLam_2 D (S.δ d) c) ^ 2)) := by
      simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, H]
    rw [hL]
    congr 1
    have hupImpl : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) c) ^ 2 ≤
        max (max ((pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound c))
          ((firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 4) := by
      have hb := hB (S.w d) (S.δ d) c h2InProof_3 (S.ap d) hscImpl hInsertNotMem hLeAntisymmIdentity_6 hPowIdentity_156
      apply xLeY_20 (succPowSucc_15 (hZImpl _) 2) (maxInProof_69 (maxInProof_69 (succPowSucc_15 (unfoldMapMul_2 (nonnegativeInProof_8 _ hZImpl _)
        (supSupNonnegative _ hZImpl _)) 2) hAlgebraMapEqBy_3) (succPowSucc_15 (unfoldMapMul_2 (maxSupNonnegative _ hZImpl _) (supSupNonnegative _ hZImpl _)) 4))
      have := monotoneInProof_35 hb
      simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, mapDivMaxIdentityEq _ _ H,
        H] at this
      simpa only [maxIdentity_118, map_pow, map_mul] using this
    apply le_antisymm
    · exact max_le (max_le hNonnegativeEqBy_2 (hpos.trans hPowEqBy_388))
        (hupImpl.trans (max_le (max_le hNonnegativeEqBy_2 (hpos.trans hPowEqBy_388)) hPowEqBy_388))
    · rw [hX2]
      refine max_le (hMulEqBy_97.trans (le_trans (le_max_left _ _) (le_max_left _ _))) ?_
      by_cases hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8
      · have hlowImpl := powBoundInProof_1142 D S.finsuppStrictBound (S.δ d) c arithmeticAllDegreesForm h2
          (maxMonotone S.finsuppStrictBound (S.w d) hZImpl H (S.δ d) (S.ap d)) hscImpl hE0 hp hmn' hNbNonneg
        refine le_trans ?_ (le_max_right _ _)
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
        exact pow_le_pow_left₀ zero_le hlowImpl 2
      · rw [← hPowIdentity_786 hNbNonneg]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · rw [if_neg hPowIdentity_156]
    have hNbNonneg : ¬ eighthPowerGapRatio S.finsuppStrictBound c < firstPairValuationRatio S.finsuppStrictBound c ^ 8 := fun h => hPowIdentity_156 (hPowIdentity_883 h)
    have hL : L (max (max ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) (weightedWronskianRatio D (S.w d) c)) 0) =
        L (max (max ((pairedWronskianRatio D S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound c)) 0) := by
      simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H, map_zero]
    rw [hL]
    congr 1
    rw [max_eq_left zero_le, hPowIdentity_786 hNbNonneg]
    refine le_antisymm (max_le hNonnegativeEqBy_2 hPowEqBy_388) ?_
    rw [hX2]
    exact max_le (hMulEqBy_97.trans (le_max_left _ _)) (le_max_right _ _)


lemma mulIdentity_997 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a s : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : Function.Surjective π)
    (hs : ∀ i, w (s i) = 1) (hDs : ∀ i, D (s i) = 0) :
    maxWronskianRatio D w (fun i => s i * a (π i)) = maxWronskianRatio D w a := by
  have hnA : maxCoordinateValuation w (fun i => s i * a (π i)) = maxCoordinateValuation w a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [map_mul, hs, one_mul]
        exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)
    · exact Finset.sup_le fun i _ => by
        obtain ⟨j, rfl⟩ := hπ i
        have : w (a (π j)) = w (s j * a (π j)) := by rw [map_mul, hs, one_mul]
        rw [this]
        exact Finset.le_sup (f := fun i => w (s i * a (π i))) (Finset.mem_univ j)
  have hplImpl : ∀ i j, w (coordinateWronskian D (fun i => s i * a (π i)) i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    have e : coordinateWronskian D (fun i => s i * a (π i)) i j = s i * s j * coordinateWronskian D a (π i) (π j) := by
      simp only [coordinateWronskian, Derivation.leibniz, hDs, smul_eq_mul, mul_zero, add_zero]; ring
    rw [e, map_mul, map_mul, hs, hs, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hplImpl]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      obtain ⟨i, hi⟩ := hπ q.1
      obtain ⟨j, hj⟩ := hπ q.2
      have : w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D (fun i => s i * a (π i)) i j) := by rw [hplImpl, hi, hj]
      rw [this]
      exact Finset.le_sup
        (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (fun i => s i * a (π i)) q.1 q.2))
        (Finset.mem_univ (i, j))

lemma surjectiveEqMul_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : ∃ (s : Fin 4 → F) (π : Fin 4 → Fin 4), Function.Surjective π ∧
      (∀ i, w (s i) = 1) ∧ (∀ i, D (s i) = 0) ∧ subMemSubmodule a ζ q = fun i => s i * a (π i) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hu : ∀ i, w (![1, ζ, 1, ζ] i) = 1 := by intro i; fin_cases i <;> simp [h1]
  have hd : ∀ i, D (![1, ζ, 1, ζ] i) = 0 := by intro i; fin_cases i <;> simp [hD]
  have hu1 : ∀ i, w (![(1 : F), 1, 1, 1] i) = 1 := by intro i; fin_cases i <;> simp
  have hd1Impl : ∀ i, D (![(1 : F), 1, 1, 1] i) = 0 := by intro i; fin_cases i <;> simp
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact ⟨_, ![0, 1, 2, 3], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨_, ![2, 3, 0, 1], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨_, ![0, 2, 1, 3], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨_, ![1, 3, 0, 2], by decide, hu1, hd1Impl, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
  · exact ⟨_, ![0, 3, 2, 1], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
  · exact ⟨_, ![2, 1, 0, 3], by decide, hu, hd, by
      funext j; fin_cases j <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩

lemma mulIdentityEq_7 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  obtain ⟨s, π, hπ, hs, hDs, e⟩ := surjectiveEqMul_2 (D := D) w a ζ hζ hD q
  rw [e]; exact mulIdentity_997 w a s π hπ hs hDs

lemma mulLeOne_33 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have h1 := oneIdentity_122 w ζ hζ
  have haddImpl := hap.add
  have hmul := hap.mul
  simp only [Nat.cast_ofNat] at haddImpl hmul
  have d0 : δ 0 = 0 := by
    have := hmul 0 0
    simpa using this
  have d1 : w (δ 1) ≤ w 2 := by
    have := hmul 1 1
    rw [show δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 by simp, Valuation.map_neg] at this
    simpa using this
  have matrixInProof_243 : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    rw [show δ (1 + -1) - δ 1 - δ (-1) = -(δ 1 + δ (-1)) by simp [d0]; ring,
      Valuation.map_neg] at this
    simp only [map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = (δ 1 + δ (-1)) + -(δ 1) := by ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le this (by rw [Valuation.map_neg]; exact d1))
  have ind : ∀ n : ℕ, w (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ) ≤ w 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := hmul (ζ ^ (n + 1)) ζ
      rw [map_pow, h1, one_pow, one_mul, mul_one] at hm
      rw [pow_succ ζ (n + 1)]
      calc w (δ (ζ ^ (n + 1) * ζ) - (((n + 1 : ℕ) : F) + 1) * ζ ^ (n + 1) * δ ζ)
          = w ((δ (ζ ^ (n + 1) * ζ) - ζ ^ (n + 1) * δ ζ - ζ * δ (ζ ^ (n + 1))) +
              ζ * (δ (ζ ^ (n + 1)) - ((n : F) + 1) * ζ ^ n * δ ζ)) := by
            congr 1; push_cast; ring
        _ ≤ w 2 := by
            refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
            rw [map_mul, h1, one_mul]; exact ih
  have h7 := ind 7
  rw [hζ] at h7
  have h8Impl : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) + -(δ (-1) - ((7 : ℕ) + 1) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le matrixInProof_243 (by rw [Valuation.map_neg]; exact h7))
  rw [map_mul, map_mul, map_pow, h1, one_pow, mul_one, mulIdentity_213] at h8Impl
  by_cases memComplSingletonIff : w 2 = 0
  · have : w 4 = 0 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul, memComplSingletonIff, zero_mul]
    rw [map_mul, this, zero_mul]; exact zero_le
  · rw [map_mul, ← div_self memComplSingletonIff, le_div_iff₀ (zero_lt_iff.mpr memComplSingletonIff)]
    calc w 4 * w (δ ζ) * w 2 = w 4 * w 2 * w (δ ζ) := by ac_rfl
      _ ≤ w 2 := h8Impl

lemma mulBoundInProof_409 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := oneIdentity_122 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  rw [h1, one_mul] at hm
  have h4 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ 1 * (w 2 * w x) := mul_le_mul' h4 hm
      _ ≤ w x := by rw [one_mul]; exact mul_le_of_le_one_left zero_le h2.le
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le (mulLeOne_33 w δ hap ζ hζ)

lemma finCasesMatrixEq_4 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (k : Fin 4) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) k = scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) ∨
      scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) k = -scaledDifferentialMinor D δ a (![0, 2, 1, 3] k) := by
  fin_cases k
  · right; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring
  · left; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
  · left; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
  · right; simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring

lemma powIdentity_1080 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k = ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDifferentialMinor D δ a (![0, 3, 2, 1] k) +
      4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a) (fun j => δ (evalEqZero_3 ζ 2 a j) -
        ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by
  fin_cases k <;>
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove, Derivation.leibniz, hD] <;> ring

lemma maxBound_148 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hch : evalEqZero_3 ζ 2 a = subMemSubmodule a ζ (2, false) := by simp [subMemSubmodule, resultantIffRoots]
  have hnc : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by rw [hch]; exact oneIdentityMaxIdentityEq w a ζ hζ _
  have hep : maxWronskianRatio D w (evalEqZero_3 ζ 2 a) = maxWronskianRatio D w a := by rw [hch]; exact mulIdentityEq_7 w a ζ hζ hD _
  have hX0NeAlgebraMap : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) ≠ 0 := by rw [hnc]; exact hn
  have hE : ∀ j, w (4 * (δ (evalEqZero_3 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j)) ≤ maxCoordinateValuation w a := by
    intro j
    fin_cases j
    · simp [evalEqZero_3]
    · simp only [evalEqZero_3]
      simp only [Fin.isValue, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
      exact le_trans (mulBoundInProof_409 w δ h2 hap ζ hζ _) (leSupMemUnivLe w a 3)
    · simp [evalEqZero_3]
    · simp only [evalEqZero_3]
      simp only [Fin.isValue, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_two]
      exact le_trans (mulBoundInProof_409 w δ h2 hap ζ hζ _) (leSupMemUnivLe w a 1)
  have hM : ∀ k, w (4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a) (fun j => δ (evalEqZero_3 ζ 2 a j) -
      ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    intro k
    set E := fun j => δ (evalEqZero_3 ζ 2 a j) - ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j
    have hb : ∀ j i l, w ((4 * E j) * coordinateWronskian D (evalEqZero_3 ζ 2 a) i l) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
      intro j i l
      rw [map_mul]
      calc _ ≤ maxCoordinateValuation w a * (maxWronskianRatio D w (evalEqZero_3 ζ 2 a) * maxCoordinateValuation w (evalEqZero_3 ζ 2 a) ^ 2) :=
            mul_le_mul' (hE j) (powBoundInProof_53 w _ hX0NeAlgebraMap i l)
        _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [hep, hnc, pow_succ' _ 2]; ac_rfl
    rw [succAboveIdentity_3]
    have e : 4 * (E (k.succAbove 0) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        E (k.succAbove 1) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        E (k.succAbove 2) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 1)) =
        (4 * E (k.succAbove 0)) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 1) (k.succAbove 2) -
        (4 * E (k.succAbove 1)) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 2) +
        (4 * E (k.succAbove 2)) * coordinateWronskian D (evalEqZero_3 ζ 2 a) (k.succAbove 0) (k.succAbove 1) := by ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)
  have hk : ∀ k, scaledMinorValuationRatio D w δ a (![0, 3, 2, 1] k) ≤ max (scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 2 a) k) (maxWronskianRatio D w a) := by
    intro k
    unfold scaledMinorValuationRatio
    rw [hnc]
    apply maxBound_89 (pow_ne_zero 3 hn)
    have e := powIdentity_1080 (D := D) δ a ζ hD k
    have hu : w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k) = 1 := by
      fin_cases k <;> simp [h1]
    have e' : ![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDifferentialMinor D δ a (![0, 3, 2, 1] k) =
        scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k - 4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a) (fun j => δ (evalEqZero_3 ζ 2 a j) -
          ![δ (a 0), ζ * δ (a 3), δ (a 2), ζ * δ (a 1)] j) k := by rw [e]; ring
    calc w (scaledDifferentialMinor D δ a (![0, 3, 2, 1] k))
        = w (![-ζ ^ 2, -ζ, -ζ ^ 2, -ζ] k * scaledDifferentialMinor D δ a (![0, 3, 2, 1] k)) := by
          rw [map_mul, hu, one_mul]
      _ ≤ _ := by rw [e']; exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl (hM k))
  refine Finset.sup_le fun l _ => ?_
  have hl : l = (![0, 3, 2, 1] : Fin 4 → Fin 4) (![0, 3, 2, 1] l) := by fin_cases l <;> rfl
  rw [hl]
  exact le_trans (hk _) (max_le_max (leSupMemUnivLe_7 w δ _ _) le_rfl)

lemma maxBound_179 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F)
    (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  obtain ⟨i, s⟩ := q
  have hs : maxScaledMinorRatio D w δ (subMemSubmodule a ζ (i, s)) = maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a) := by
    cases s
    · simp [subMemSubmodule, resultantIffRoots]
    · simp only [subMemSubmodule, resultantIffRoots, if_true]; exact unfoldLeAntisymmEq_56 w δ _
  rw [hs]
  fin_cases i
  · exact le_max_of_le_left (le_of_eq (by simp [evalEqZero_3]))
  · change maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 1 a)) (maxWronskianRatio D w a)
    refine le_max_of_le_left (le_of_eq ?_)
    have hnc : maxCoordinateValuation w (evalEqZero_3 ζ 1 a) = maxCoordinateValuation w a := by
      have : evalEqZero_3 ζ 1 a = subMemSubmodule a ζ (1, false) := by simp [subMemSubmodule, resultantIffRoots]
      rw [this]; exact oneIdentityMaxIdentityEq w a ζ hζ _
    have hk : ∀ k, scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 1 a) k = scaledMinorValuationRatio D w δ a (![0, 2, 1, 3] k) := by
      intro k
      unfold scaledMinorValuationRatio
      rw [hnc]
      rcases finCasesMatrixEq_4 (D := D) δ a ζ k with e | e <;> rw [e]
      rw [Valuation.map_neg]
    unfold maxScaledMinorRatio
    apply le_antisymm
    · exact Finset.sup_le fun l _ => by
        have hl : l = (![0, 2, 1, 3] : Fin 4 → Fin 4) (![0, 2, 1, 3] l) := by
          fin_cases l <;> rfl
        rw [hl, ← hk]; exact leSupMemUnivLe_7 w δ _ _
    · exact Finset.sup_le fun k _ => by rw [hk]; exact leSupMemUnivLe_7 w δ _ _
  · exact maxBound_148 w δ h2 hap a ζ hζ hD hn

lemma powIdentity_536 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (c e : Fin 4 → F)
    (h1 : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0)
    (h2 : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * deletedCoordinateMinor D c e 2 + c 2 ^ 7 * deletedCoordinateMinor D c e 0 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * coordinateWronskian D c 1 3 ∧
      c 1 ^ 7 * deletedCoordinateMinor D c e 2 + c 2 ^ 7 * deletedCoordinateMinor D c e 1 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * coordinateWronskian D c 0 3 ∧
      c 3 ^ 7 * deletedCoordinateMinor D c e 2 - c 2 ^ 7 * deletedCoordinateMinor D c e 3 =
        (c 0 ^ 7 * e 0 - c 1 ^ 7 * e 1 - c 2 ^ 7 * e 2 + c 3 ^ 7 * e 3) * coordinateWronskian D c 0 1 := by
  simp only [deletedCoordinateMinor, Matrix.det_fin_three, coordinateWronskian]
  simp [Fin.succAbove]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (D (c 1) * e 3 - D (c 3) * e 1) * h1 - (c 1 * e 3 - c 3 * e 1) * h2
  · linear_combination (D (c 0) * e 3 - D (c 3) * e 0) * h1 - (c 0 * e 3 - c 3 * e 0) * h2
  · linear_combination (D (c 0) * e 1 - D (c 1) * e 0) * h1 - (c 0 * e 1 - c 1 * e 0) * h2

lemma powBoundInProof_1768 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) (i : Fin 4)
    (n : ℕ) : w (c i ^ n) ≤ maxCoordinateValuation w c ^ n := by
  rw [map_pow]; exact pow_le_pow_left₀ zero_le (leSupMemUnivLe w c i) n

lemma powStrictBound_83 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (c : Fin 4 → F)
    (hn : maxCoordinateValuation w c ≠ 0) (i j : Fin 4) (hb : w (c i ^ 8 - c j ^ 8) < maxCoordinateValuation w c ^ 8) :
    w (c i ^ 4 - c j ^ 4) < maxCoordinateValuation w c ^ 4 := by
  have hP : w (c i ^ 4 - c j ^ 4) ≤ maxCoordinateValuation w c ^ 4 :=
    Valuation.map_sub_le _ (powBoundInProof_1768 w c i 4) (powBoundInProof_1768 w c j 4)
  refine lt_of_le_of_ne hP fun hE => ?_
  have h4 : 0 < maxCoordinateValuation w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hs : w (2 * c j ^ 4) < w (c i ^ 4 - c j ^ 4) := by
    rw [hE, map_mul]
    calc w 2 * w (c j ^ 4) ≤ w 2 * maxCoordinateValuation w c ^ 4 := mul_le_mul_right (powBoundInProof_1768 w c j 4) _
      _ < 1 * maxCoordinateValuation w c ^ 4 := mul_lt_mul_of_pos_right h2 h4
      _ = maxCoordinateValuation w c ^ 4 := one_mul _
  have e : c i ^ 8 - c j ^ 8 = (c i ^ 4 - c j ^ 4) * ((c i ^ 4 - c j ^ 4) + 2 * c j ^ 4) := by
    ring
  rw [e, map_mul, Valuation.map_add_eq_of_lt_left _ hs, hE, ← pow_add] at hb
  exact lt_irrefl _ hb

lemma powBoundInProof_1431 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hc : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8)
    (hn : maxCoordinateValuation w c ≠ 0) :
    w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
        ≤ maxCoordinateValuation w c ^ 8 ∧
      (w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 →
        w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
          < maxCoordinateValuation w c ^ 8) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).1 c hc
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
  set mvPolynomialInProof_18 := c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4
  have key : mvPolynomialInProof_18 ^ 2 / 2 = (c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) + mvPolynomialInProof_18 * c 3 ^ 4 := by
    simp only [mvPolynomialInProof_18]; linear_combination (-1 / 2 : F) * hc
  have hS : mvPolynomialInProof_18 = (c 0 ^ 4 - c 1 ^ 4) - (c 2 ^ 4 - c 3 ^ 4) := by simp only [mvPolynomialInProof_18]; ring
  have h8Impl : 0 < maxCoordinateValuation w c ^ 8 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hR' : w (T + mvPolynomialInProof_18 ^ 2 / 2) < maxCoordinateValuation w c ^ 8 :=
    lt_of_le_of_lt hR (lt_of_lt_of_eq (mul_lt_mul_of_pos_right h2 h8Impl) (one_mul _))
  have hT : w T ≤ max (w (T + mvPolynomialInProof_18 ^ 2 / 2)) (w (mvPolynomialInProof_18 ^ 2 / 2)) := by
    calc w T = w ((T + mvPolynomialInProof_18 ^ 2 / 2) - mvPolynomialInProof_18 ^ 2 / 2) := by rw [add_sub_cancel_right]
      _ ≤ _ := Valuation.map_sub _ _ _
  have primrecGtPair : ∀ i, w (c i ^ 4) ≤ maxCoordinateValuation w c ^ 4 := fun i => powBoundInProof_1768 w c i 4
  have hPowEqPowAdd_6 : maxCoordinateValuation w c ^ 8 = maxCoordinateValuation w c ^ 4 * maxCoordinateValuation w c ^ 4 := by rw [← pow_add]
  have hPR : ∀ x y : F, w x ≤ maxCoordinateValuation w c ^ 4 → w y ≤ maxCoordinateValuation w c ^ 4 →
      w (x * y + mvPolynomialInProof_18 * c 3 ^ 4) ≤ max (w x) (w mvPolynomialInProof_18) * maxCoordinateValuation w c ^ 4 := by
    intro x y hx hy
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · exact mul_le_mul' (le_max_left _ _) hy
    · exact mul_le_mul' (le_max_right _ _) (primrecGtPair 3)
  have hP1 : w (c 0 ^ 4 - c 1 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := Valuation.map_sub_le _ (primrecGtPair 0) (primrecGtPair 1)
  have hP2 : w (c 0 ^ 4 - c 2 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := Valuation.map_sub_le _ (primrecGtPair 0) (primrecGtPair 2)
  have hQ : w (c 2 ^ 4 - c 3 ^ 4) ≤ maxCoordinateValuation w c ^ 4 := Valuation.map_sub_le _ (primrecGtPair 2) (primrecGtPair 3)
  have mvPolynomialInProof_11 : w mvPolynomialInProof_18 ≤ max (w (c 0 ^ 4 - c 1 ^ 4)) (w (c 2 ^ 4 - c 3 ^ 4)) := by
    rw [hS]; exact Valuation.map_sub _ _ _
  constructor
  · refine le_trans hT (max_le hR'.le ?_)
    rw [key, hPowEqPowAdd_6]
    exact le_trans (hPR _ _ hP1 hP2)
      (mul_le_mul_left (max_le hP1 (le_trans mvPolynomialInProof_11 (max_le hP1 hQ))) _)
  · intro hb
    have hb' : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
      have : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination -hc
      rwa [this]
    have l1 := powStrictBound_83 w h2 c hn 0 1 hb
    have l2Impl := powStrictBound_83 w h2 c hn 2 3 hb'
    refine lt_of_le_of_lt hT (max_lt hR' ?_)
    rw [key, hPowEqPowAdd_6]
    have h4 : 0 < maxCoordinateValuation w c ^ 4 := zero_lt_iff.mpr (pow_ne_zero _ hn)
    exact lt_of_le_of_lt (hPR _ _ hP1 hP2)
      (mul_lt_mul_of_pos_right (max_lt l1 (lt_of_le_of_lt mvPolynomialInProof_11 (max_lt l1 l2Impl))) h4)

lemma maxBound_162 {F : Type} [Field F] (w : Valuation F Γ) (A B C : F)
    (h : A + B = C ∨ A - B = C) : w B ≤ max (w C) (w A) := by
  rcases h with h | h
  · have e : B = C - A := by rw [← h]; ring
    rw [e]; exact Valuation.map_sub _ _ _
  · have e : B = A - C := by rw [← h]; ring
    rw [e, max_comm]; exact Valuation.map_sub _ _ _

lemma charZeroCharZeroOfInjectiveAlgebraLe {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hc2Impl : w (c 2) = maxCoordinateValuation w c)
    (hlt : maxWronskianRatio D w c < maxScaledMinorRatio D w δ c ∨ (eighthPowerGapRatio w c < 1 ∧ maxWronskianRatio D w c ≤ maxScaledMinorRatio D w δ c)) :
    maxScaledMinorRatio D w δ c ≤ scaledMinorValuationRatio D w δ c 2 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have extInProof : c 0 ^ 7 * c 0 - c 1 ^ 7 * c 1 - c 2 ^ 7 * c 2 + c 3 ^ 7 * c 3 = 0 := by
    linear_combination hs.eq
  have hU2Impl : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    have h8Impl : (8 : F) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h8Impl
    linear_combination e
  have hI := powIdentity_536 (D := D) c (δ ∘ c) extInProof hU2Impl
  simp only [Function.comp_apply] at hI
  set T := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with hTdef
  have hF := powBoundInProof_1431 (K := K) arithmeticAllDegreesForm w δ h2 hap c hs.eq hn
  have i0 : c 0 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 0 = T * coordinateWronskian D c 1 3 := by
    simp only [scaledDifferentialMinor, hTdef]; linear_combination 4 * hI.1
  have i1Impl : c 1 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 1 = T * coordinateWronskian D c 0 3 := by
    simp only [scaledDifferentialMinor, hTdef]; linear_combination 4 * hI.2.1
  have i3Impl : c 3 ^ 7 * scaledDifferentialMinor D δ c 2 - c 2 ^ 7 * scaledDifferentialMinor D δ c 3 = T * coordinateWronskian D c 0 1 := by
    simp only [scaledDifferentialMinor, hTdef]; linear_combination 4 * hI.2.2
  obtain ⟨mvPolynomialInProof, -, hk⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (scaledMinorValuationRatio D w δ c)
  have hjm : maxScaledMinorRatio D w δ c = scaledMinorValuationRatio D w δ c mvPolynomialInProof := hk
  by_contra hlt2
  rw [not_le] at hlt2
  have h3 : 0 < maxCoordinateValuation w c ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h7 : 0 < maxCoordinateValuation w c ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have h10Impl : 0 < maxCoordinateValuation w c ^ 10 := zero_lt_iff.mpr (pow_ne_zero _ hn)
  have hmi : ∀ k, w (scaledDifferentialMinor D δ c k) = scaledMinorValuationRatio D w δ c k * maxCoordinateValuation w c ^ 3 := fun k => by
    unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
  have hPowIdentity_689 : ∀ x : Γ, maxCoordinateValuation w c ^ 7 * (x * maxCoordinateValuation w c ^ 3) = x * maxCoordinateValuation w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have hPowIdentity_815 : ∀ x : Γ, maxCoordinateValuation w c ^ 8 * (x * maxCoordinateValuation w c ^ 2) = x * maxCoordinateValuation w c ^ 10 := fun x => by
    rw [mul_left_comm, ← pow_add]
  have t1 : ∀ i j, w (T * coordinateWronskian D c i j) < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := by
    intro i j
    rw [map_mul]
    have hp := powBoundInProof_53 (D := D) w c hn i j
    rcases hlt with hA | ⟨hb, hB⟩
    · calc w T * w (coordinateWronskian D c i j) ≤ maxCoordinateValuation w c ^ 8 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := mul_le_mul' hF.1 hp
        _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 10 := hPowIdentity_815 _
        _ < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := mul_lt_mul_of_pos_right hA h10Impl
    · have hb' : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := by
        unfold eighthPowerGapRatio eighthPowerDifference at hb
        rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at hb
      have hep : 0 < maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 :=
        zero_lt_iff.mpr (mul_ne_zero (valueNeZero_266 w c hs) (pow_ne_zero _ hn))
      calc w T * w (coordinateWronskian D c i j) ≤ w T * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := mul_le_mul_right hp _
        _ < maxCoordinateValuation w c ^ 8 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) := mul_lt_mul_of_pos_right (hF.2 hb') hep
        _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 10 := hPowIdentity_815 _
        _ ≤ maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := mul_le_mul_left hB _
  have t2 : ∀ k, w (c k ^ 7 * scaledDifferentialMinor D δ c 2) < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := by
    intro k
    rw [map_mul, map_pow, hmi]
    calc w (c k) ^ 7 * (scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3)
        ≤ maxCoordinateValuation w c ^ 7 * (scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3) :=
          mul_le_mul_left (pow_le_pow_left₀ zero_le (leSupMemUnivLe w c k) 7) _
      _ = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 10 := hPowIdentity_689 _
      _ < maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := mul_lt_mul_of_pos_right hlt2 h10Impl
  have hEvalEqBy : w (c 2 ^ 7 * scaledDifferentialMinor D δ c mvPolynomialInProof) = maxScaledMinorRatio D w δ c * maxCoordinateValuation w c ^ 10 := by
    rw [map_mul, map_pow, hc2Impl, hmi, ← hjm, hPowIdentity_689]
  have fin : ∀ k i j, (c k ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c mvPolynomialInProof = T * coordinateWronskian D c i j ∨
      c k ^ 7 * scaledDifferentialMinor D δ c 2 - c 2 ^ 7 * scaledDifferentialMinor D δ c mvPolynomialInProof = T * coordinateWronskian D c i j) → False := by
    intro k i j h
    have := maxBound_162 w _ _ _ h
    rw [hEvalEqBy] at this
    exact absurd this (not_le.mpr (max_lt (t1 i j) (t2 k)))
  fin_cases mvPolynomialInProof
  · exact fin 0 1 3 (Or.inl i0)
  · exact fin 1 0 3 (Or.inl i1Impl)
  · exact absurd hjm (ne_of_gt hlt2)
  · exact fin 3 0 1 (Or.inr i3Impl)

lemma xEqY_114 {x y : Γ} (hx : Z x) (hy : Z y) (h : x ≤ y) (hL : L x = L y) : x = y := by
  rcases h.lt_or_eq with h | h
  · exact absurd hL (ne_of_lt (withZeroRecZeroCoeLt hx hy h))
  · exact h

lemma nonnegativeBound_19 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) : pairedWronskianRatio D w c ≤ maxWronskianRatio D w c := by
  unfold pairedWronskianRatio maxWronskianRatio
  exact divEqMulInvMulLeMulLeftLe_4 (max_le
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (0, 1)))
    (Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (2, 3))))

lemma oneBound_453 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (hn : maxCoordinateValuation w c ≠ 0) : eighthPowerGapRatio w c ≤ 1 := by
  unfold eighthPowerGapRatio eighthPowerDifference
  rw [div_le_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
  calc w (c 0 ^ 8 - c 1 ^ 8) ≤ max (w (c 0 ^ 8)) (w (c 1 ^ 8)) := Valuation.map_sub _ _ _
    _ ≤ maxCoordinateValuation w c ^ 8 := by
      rw [map_pow, map_pow]
      exact max_le (pow_le_pow_left₀ zero_le (leSupMemUnivLe w c 0) 8)
        (pow_le_pow_left₀ zero_le (leSupMemUnivLe w c 1) 8)

def IsAlgClosedCharZeroCondition_28 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
  [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
  (q : Fin 3 × Bool), z ^ 8 = -1 → SubMatrixRelEqCases D a → ValuationSubmonoidCondition → Choice →
  (¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q)) →
  ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) →
  firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 → firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a (algebraMap K F z) q)) = 1 →
  firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 →
  eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 →
  pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) →
  scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) 2 = maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) →
  maxScaledMinorRatio D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q) = maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) →
  withZeroMultiplicative_3 (maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 4) ≤
    withZeroMultiplicative_3 (S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2)

theorem algebraMapIdentity_459 (hTypeInProof_9 : IsAlgClosedCharZeroCondition_28) (K F : Type) [Field K] [IsAlgClosed K]
    [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F) (S : DualNumberInProof 2 K F D)
    (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤
        max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) =
      logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : ∀ q, SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := fun q =>
    (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hna : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have matrixInProof_660 : ∀ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 →
      firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q') < 1 := fun q' h =>
    xLtY_7 (by rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne h)
  have hAlgebraMapNeRatFunc : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', h'⟩
    have e := qIdentity_41 (S.w d) a _ hζ ha.eq (valueNeZero_157 _ a ha.ne) q' q (matrixInProof_660 q' h') detFinThree_13
    subst e; exact hE0 h'
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) :=
    (((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha) q).2 hInsertNotMem).1
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) =
      max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dif_neg hR0Impl, dif_neg hAlgebraMapNeRatFunc]
  have hAlgebraMapIdentity_291 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat (subMemSubmodule a (algebraMap K F z) q)) = 1 := by
    by_contra hx
    have hx' : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) (q.1, !q.2)) < 1 := by
      rw [notTrueFalseEqTrueEq]; exact lt_of_le_of_ne (oneBound_480 _ _) hx
    have e := qIdentity_41 (S.w d) a _ hζ ha.eq (valueNeZero_157 _ a ha.ne) _ q (matrixInProof_660 _ hx') detFinThree_13
    have e2 := congrArg Prod.snd e
    simp at e2
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have detFinThree_17 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1 := hAlgebraMapIdentity_291
  have hscImpl : SubMatrixRelEqCases D c := hs q
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ c hscImpl.ne
  have hDetFinThree_4 : maxCoordinateValuation (S.w d) c ≠ 0 := valueNeZero_157 _ c hscImpl.ne
  have hUnfoldIdentity_7 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp hE0)
  have hConstL : ¬ (eighthPowerGapRatio S.finsuppStrictBound c < 1 ∧ pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c ∧ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c < maxWronskianRatio D S.finsuppStrictBound c) := by
    rintro ⟨r1, r2, addBound⟩
    apply hR0Impl
    refine ⟨q, ?_⟩
    unfold ToMultisetCondition; rw [if_neg hE0]; exact ⟨detFinThree_17, r1, r2, addBound⟩
  have hPowIdentity_132 : scaledMinorValuationRatio D (S.w d) (S.δ d) c 2 < firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c := by
    have := hInsertNotMem; unfold ToMultisetCondition at this; rw [if_pos detFinThree_13] at this; exact this.2
  have hc2Impl : S.finsuppStrictBound (c 2) = maxCoordinateValuation S.finsuppStrictBound c := by
    have hd : S.w d (c 2) = maxCoordinateValuation (S.w d) c := by
      have hlt := detFinThree_13
      unfold firstPairValuationRatio at hlt
      rw [div_lt_one₀ (zero_lt_iff.mpr hDetFinThree_4), max_lt_iff] at hlt
      by_contra hNeInProof
      exact aevalIdentity_8 (S.w d) c hscImpl.eq hDetFinThree_4 0 1 2 (by decide) (by decide) (by decide) hlt.1 hlt.2
        (lt_of_le_of_ne (leSupMemUnivLe _ c 2) hNeInProof)
    apply xEqY_114 (hZImpl _) (supNonnegative_2 _ hZImpl c) (leSupMemUnivLe _ c 2)
    rw [← H, hd]; exact supIdentityEq_2 _ _ H c
  have hValuation_5 : ∀ w : Valuation F Γ, maxWronskianRatio D w c = maxWronskianRatio D w a := fun w =>
    mulIdentityEq_7 w a _ hζ hD q
  have h8Impl := oneStrictBound_43 S.finsuppStrictBound h2
  have hZeroLtIffIdentity_12 : 0 < maxWronskianRatio D S.finsuppStrictBound c := zero_lt_iff.mpr (valueNeZero_266 _ c hscImpl)
  have finsuppSingle_53 : S.finsuppStrictBound 8 * max (firstPairValuationRatio S.finsuppStrictBound c * maxWronskianRatio D S.finsuppStrictBound c) (firstWronskianRatio D S.finsuppStrictBound c) < maxWronskianRatio D S.finsuppStrictBound c := by
    refine lt_of_le_of_lt (mul_le_mul_right (max_le
      (mul_le_of_le_one_left zero_le (oneBound_480 _ _))
      (le_trans (nonnegativeBound_14 _ c) (nonnegativeBound_19 _ c))) _) (mul_lt_of_lt_one_left hZeroLtIffIdentity_12 h8Impl)
  have hmn : ∀ x, x ≤ scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 → maxWronskianRatio D S.finsuppStrictBound c ≤ x → x ≤ scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 := by
    intro x hx hex
    have e := maxBound_68 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c hnc
    rcases le_max_iff.mp (le_trans hx e) with h | h
    · exact h
    · exact absurd (lt_of_le_of_lt (le_trans hex h) finsuppSingle_53) (lt_irrefl _)
  have hByIdentity_649 : L (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2) ≤ L (maxWronskianRatio D S.finsuppStrictBound c) := by
    rw [← mapDivMapPowEq_3 S.finsuppStrictBound (S.w d) H, ← mapDivMapPowEq S.finsuppStrictBound (S.w d) H]
    exact monotoneInProof_35 (le_trans hPowIdentity_132.le (mul_le_of_le_one_left zero_le (oneBound_480 _ _)))
  have hJcImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c ≤ maxWronskianRatio D S.finsuppStrictBound c := by
    by_contra hlt
    push_neg at hlt
    have hm := charZeroCharZeroOfInjectiveAlgebraLe arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity c hscImpl hc2Impl (Or.inl hlt)
    have h1 := hmn _ hm hlt.le
    have h3 : L (maxWronskianRatio D S.finsuppStrictBound c) < L (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2) :=
      withZeroRecZeroCoeLt (supSupNonnegative _ hZImpl c) (supNonnegativeSup_2 _ hZImpl _ c 2) (lt_of_lt_of_le hlt h1)
    exact absurd hByIdentity_649 (not_le.mpr h3)
  have hInrEqEval : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    have := maxBound_179 S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity a _ hζ hD hna q
    refine le_trans this (max_le ?_ le_rfl)
    rw [← hValuation_5 S.finsuppStrictBound]; exact hJcImpl
  have hPowEqOnePow_2 : eighthPowerGapRatio S.finsuppStrictBound c ≤ 1 := oneBound_453 _ c hnc
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c ≠ 0 := by
    unfold eighthPowerGapRatio eighthPowerDifference
    exact div_ne_zero ((Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hscImpl.off.1))
      (pow_ne_zero _ hnc)
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    have e4 : (4 : F) = 2 * 2 := by norm_num
    rw [e4, map_mul]; exact mul_le_one' h2.le h2.le
  have hPosDefEqSelfOfNhds : weightedWronskianRatio D S.finsuppStrictBound c ≤ maxWronskianRatio D S.finsuppStrictBound c ^ 4 := by
    unfold weightedWronskianRatio
    rw [hUnfoldIdentity_7, one_pow, one_pow, one_mul, mul_one,
      div_le_iff₀ (lt_of_lt_of_le (zero_lt_iff.mpr hNbNonneg) (le_max_left _ _))]
    calc maxWronskianRatio D S.finsuppStrictBound c ^ 4 * eighthPowerGapRatio S.finsuppStrictBound c ^ 2 ≤ maxWronskianRatio D S.finsuppStrictBound c ^ 4 * eighthPowerGapRatio S.finsuppStrictBound c :=
          mul_le_mul_right (by rw [sq]; exact mul_le_of_le_one_left zero_le hPowEqOnePow_2) _
      _ ≤ maxWronskianRatio D S.finsuppStrictBound c ^ 4 * max (eighthPowerGapRatio S.finsuppStrictBound c) (S.finsuppStrictBound 4) := mul_le_mul_right (le_max_left _ _) _
  have hT : L (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) = L (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
    rw [hx0, max_eq_left hInrEqEval, hValuation_5]
  apply withZeroRecZeroCoeEq_3
  rw [hxd, hT]
  have hz1Impl : L ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ≤ L (maxNonnegative_3 D (S.w d) (S.δ d) c) :=
    monotoneInProof_35 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hz2 : L (weightedWronskianRatio D (S.w d) c) ≤ L (maxNonnegative_3 D (S.w d) (S.δ d) c) :=
    monotoneInProof_35 (le_trans (le_max_right _ _) (le_max_left _ _))
  have frameInProof_5 : L (maxWronskianRatio D S.finsuppStrictBound c ^ 4) = L (maxWronskianRatio D (S.w d) c ^ 4) := by
    rw [map_pow, map_pow, mapDivMapPowEq S.finsuppStrictBound (S.w d) H]
  apply le_antisymm
  · have e1 : L ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ≤ L (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
      rw [frameInProof_5]; apply monotoneInProof_35
      calc (pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 ≤ (maxWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 :=
            pow_le_pow_left₀ zero_le (mul_le_mul_left (nonnegativeBound_19 _ c) _) 2
        _ = maxWronskianRatio D (S.w d) c ^ 4 := by rw [← sq, ← pow_mul]
    have e2 : L (weightedWronskianRatio D (S.w d) c) ≤ L (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
      rw [mapDivMapMulEq S.finsuppStrictBound (S.w d) H]; exact monotoneInProof_35 hPosDefEqSelfOfNhds
    have e3Impl : L ((firstPairValuationRatio (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 4) ≤ L (maxWronskianRatio D S.finsuppStrictBound c ^ 4) := by
      rw [frameInProof_5]; apply monotoneInProof_35
      exact pow_le_pow_left₀ zero_le (mul_le_of_le_one_left zero_le (oneBound_480 _ _)) 4
    unfold maxNonnegative_3
    rw [maxIdentity_118, maxIdentity_118]
    refine max_le (max_le e1 e2) ?_
    split_ifs with hPowIdentity_156
    · have hb := hB (S.w d) (S.δ d) c h2InProof_3 (S.ap d) hscImpl hInsertNotMem detFinThree_13 hPowIdentity_156
      refine le_trans (monotoneInProof_35 hb) ?_
      rw [maxIdentity_118, maxIdentity_118]; exact max_le (max_le e1 e2) e3Impl
    · rw [map_zero]; exact zero_le
  · by_cases hnb : eighthPowerGapRatio S.finsuppStrictBound c < 1
    · by_cases hnn : pairedWronskianRatio D S.finsuppStrictBound c < maxWronskianRatio D S.finsuppStrictBound c
      · have hj : maxWronskianRatio D S.finsuppStrictBound c ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c := by
          by_contra h; exact hConstL ⟨hnb, hnn, not_le.mp h⟩
        have hjeqImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c = maxWronskianRatio D S.finsuppStrictBound c := le_antisymm hJcImpl hj
        have hm := charZeroCharZeroOfInjectiveAlgebraLe arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity c hscImpl hc2Impl (Or.inr ⟨hnb, hj⟩)
        have hmeq : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 = maxWronskianRatio D S.finsuppStrictBound c :=
          le_antisymm (le_trans (leSupMemUnivLe_7 _ _ c 2) hJcImpl) (le_trans hj hm)
        have algebraMapInProof_156 := hTypeInProof_9 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hUnfoldIdentity_7 detFinThree_17 detFinThree_13 hnb hnn hmeq hjeqImpl
        have hPowIdentity_156 : eighthPowerGapRatio (S.w d) c < firstPairValuationRatio (S.w d) c ^ 8 := xLtY_7 (by
          rw [mapDivMapPowEq_4 S.finsuppStrictBound (S.w d) H, map_pow, mapDivMaxIdentityEq S.finsuppStrictBound (S.w d) H, hUnfoldIdentity_7, map_one, one_pow]
          simpa using withZeroRecZeroCoeLt (supNonnegative _ hZImpl c) inrMapOne hnb)
        refine le_trans algebraMapInProof_156 (monotoneInProof_35 ?_)
        unfold maxNonnegative_3; rw [if_pos hPowIdentity_156]; exact le_max_right _ _
      · have hArithmeticEqBy_4 : pairedWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound c :=
          le_antisymm (nonnegativeBound_19 _ c) (not_lt.mp hnn)
        refine le_trans (le_of_eq ?_) hz1Impl
        rw [map_pow, map_pow, map_mul, nonnegativeIdentity_28 S.finsuppStrictBound (S.w d) H, mapDivMapPowEq S.finsuppStrictBound (S.w d) H, hArithmeticEqBy_4, ← sq,
          ← pow_mul]
    · have hLeAntisymmIdentity_13 : eighthPowerGapRatio S.finsuppStrictBound c = 1 := le_antisymm hPowEqOnePow_2 (not_lt.mp hnb)
      have hp : weightedWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound c ^ 4 := by
        unfold weightedWronskianRatio; rw [hUnfoldIdentity_7, hLeAntisymmIdentity_13]; simp [max_eq_left h4]
      refine le_trans (le_of_eq ?_) hz2
      rw [mapDivMapMulEq S.finsuppStrictBound (S.w d) H, hp]

namespace MaxLeftCommMap'MonoTheory_2

theorem leMaxLeftLeMaxRightEq_5 {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  have hx : w x ≤ N := hm ▸ le_max_left _ _
  have hy : w y ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hx with hx' | hx'
  · exfalso
    have minpolyInProof_4 : w y = N := by
      rcases max_choice (w x) (w y) with h | h
      · rw [h] at hm; exact absurd hm hx'.ne
      · rw [h] at hm; exact hm
    have hlt : w (x ^ 8) < w (y ^ 8) := by
      rw [map_pow, map_pow, minpolyInProof_4]; exact pow_lt_pow_left₀ hx' zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, minpolyInProof_4] at hb
    exact lt_irrefl _ hb
  · refine ⟨hx', ?_⟩
    rcases lt_or_eq_of_le hy with hy' | hy'
    · exfalso
      have hlt : w (y ^ 8) < w (x ^ 8) := by
        rw [map_pow, map_pow, hx']; exact pow_lt_pow_left₀ hy' zero_le (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hx'] at hb
      exact lt_irrefl _ hb
    · exact hy'

theorem unfoldLeAntisymmEq_11 {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F) :
    maxCoordinateValuation w (existsFrameFlat c) = maxCoordinateValuation w c := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i <;> simp only [existsFrameFlat] <;>
      exact Finset.le_sup (f := fun i => w (c i)) (Finset.mem_univ _)
  · refine Finset.sup_le fun i _ => ?_
    fin_cases i
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 2)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 3)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i => w (existsFrameFlat c i)) (Finset.mem_univ 1)

theorem divEqOneIffEqDivLtOneEq {F : Type} [Field F] (w : Valuation F Γ) (c : Fin 4 → F)
    (heq : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) (hn : maxCoordinateValuation w c ≠ 0)
    (hem : firstPairValuationRatio w c = 1) (detFinThree_17 : firstPairValuationRatio w (existsFrameFlat c) = 1) (hnb : eighthPowerGapRatio w c < 1) :
    ∀ i, w (c i) = maxCoordinateValuation w c := by
  have hp := leMaxLeftLeMaxRightEq_5 w (c 0) (c 1) (maxCoordinateValuation w c) ((div_eq_one_iff_eq hn).1 hem)
    ((div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb)
  have hmxImpl : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    have h := (div_eq_one_iff_eq (by rwa [unfoldLeAntisymmEq_11])).1 detFinThree_17
    rw [unfoldLeAntisymmEq_11] at h
    simpa [existsFrameFlat] using h
  have hb2 : w (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    have h8Impl : c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 := by linear_combination (-1 : F) * heq
    rw [h8Impl]; exact (div_lt_one₀ (pow_pos (zero_lt_iff.2 hn) 8)).1 hnb
  have hq := leMaxLeftLeMaxRightEq_5 w (c 2) (c 3) (maxCoordinateValuation w c) hmxImpl hb2
  intro i
  fin_cases i
  exacts [hp.1, hp.2, hq.1, hq.2]

theorem mulEqAdd_130 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (i j k : Fin 4) :
    c k * coordinateWronskian D c i j = c j * coordinateWronskian D c i k + c i * coordinateWronskian D c k j := by
  unfold coordinateWronskian; ring

theorem mStrictBound_7 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (c : Fin 4 → F) (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (hn : maxCoordinateValuation w c ≠ 0) (M : Γ) (i j k : Fin 4) (h1 : w (coordinateWronskian D c i k) < M)
    (h2 : w (coordinateWronskian D c k j) < M) : w (coordinateWronskian D c i j) < M := by
  have h0 : (0 : Γ) < maxCoordinateValuation w c := zero_lt_iff.mpr hn
  have h := congrArg w (mulEqAdd_130 D c i j k)
  rw [map_mul, hallImpl] at h
  have hle := Valuation.map_add w (c j * coordinateWronskian D c i k) (c i * coordinateWronskian D c k j)
  rw [← h, map_mul, map_mul, hallImpl, hallImpl, ← mul_max] at hle
  have hlt : maxCoordinateValuation w c * max (w (coordinateWronskian D c i k)) (w (coordinateWronskian D c k j)) < maxCoordinateValuation w c * M :=
    (mul_lt_mul_iff_right₀ h0).mpr (max_lt h1 h2)
  exact (mul_lt_mul_iff_right₀ h0).mp (lt_of_le_of_lt hle hlt)

theorem lamIdentity_144 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c) :
    w (lam D c) = maxWronskianRatio D w c := by
  have hn : maxCoordinateValuation w c ≠ 0 := by
    intro h
    have h0 := hallImpl 0
    rw [h, Valuation.zero_iff] at h0
    exact hNeInProof 0 h0
  set M := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2) with hM
  have hle : ∀ i j, w (coordinateWronskian D c i j) ≤ M := fun i j =>
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2)) (Finset.mem_univ (i, j))
  have hep : maxWronskianRatio D w c = M / maxCoordinateValuation w c ^ 2 := rfl
  have hnn' : pairedWronskianRatio D w c = max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) / maxCoordinateValuation w c ^ 2 := rfl
  have hmax : max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) < M := by
    by_contra h
    rw [not_lt] at h
    have h' : maxWronskianRatio D w c ≤ pairedWronskianRatio D w c := by
      rw [hep, hnn', div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_left h _
    exact absurd hnn (not_lt.mpr h')
  have h01Impl : w (coordinateWronskian D c 0 1) < M := lt_of_le_of_lt (le_max_left _ _) hmax
  have h23 : w (coordinateWronskian D c 2 3) < M := lt_of_le_of_lt (le_max_right _ _) hmax
  have h31 : w (coordinateWronskian D c 3 1) = M := by
    refine le_antisymm (hle 3 1) ?_
    by_contra h
    rw [not_le] at h
    have hM0Impl : (0 : Γ) < M := lt_of_le_of_lt zero_le h01Impl
    have hsym : ∀ i j, w (coordinateWronskian D c i j) < M → w (coordinateWronskian D c j i) < M := by
      intro i j hij
      have e : coordinateWronskian D c j i = - coordinateWronskian D c i j := by unfold coordinateWronskian; ring
      rwa [e, Valuation.map_neg]
    have hdiag : ∀ i, w (coordinateWronskian D c i i) < M := by
      intro i
      have e : coordinateWronskian D c i i = 0 := by unfold coordinateWronskian; ring
      rw [e, map_zero]
      exact hM0Impl
    have triImpl := mStrictBound_7 D w c hallImpl hn M
    have h13 := hsym _ _ h
    have hAddNeZero_2 := triImpl 0 3 1 h01Impl h13
    have h21 := triImpl 2 1 3 h23 h
    have hAddSubgroupBound := triImpl 0 2 3 hAddNeZero_2 (hsym _ _ h23)
    have h10Impl := hsym _ _ h01Impl
    have h32 := hsym _ _ h23
    have hPowBound_74 := hsym _ _ hAddNeZero_2
    have h12 := hsym _ _ h21
    have memComplSingletonIff := hsym _ _ hAddSubgroupBound
    have finsuppSingle_53 : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D c q.1 q.2) < M := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> first | exact hdiag _ | assumption
    have hlt : M < M := (Finset.sup_lt_iff (s := (Finset.univ : Finset (Fin 4 × Fin 4)))
      (lt_of_le_of_lt bot_le hM0Impl)).mpr (fun q _ => finsuppSingle_53 q)
    exact lt_irrefl _ hlt
  unfold lam
  rw [map_div₀, map_mul, hallImpl, hallImpl, h31, hep, sq]

theorem symbolEqMul_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
      -4 * (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) * coordinateWronskian D c 3 1 +
        4 * ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) * c 3 *
          coordinateWronskian D c 1 0 := by
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have s0 : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s1 : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2 : (2 : Fin 4).succAbove 2 = 3 := by decide
  unfold scaledDifferentialMinor deletedCoordinateMinor symbol coordinateWronskian
  rw [Matrix.det_fin_three, Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_fin_one, Function.comp_apply, smul_eq_mul, s0, s1, s2, Matrix.vecHead,
    Matrix.vecTail, Fin.succ_zero_eq_one]
  field_simp
  ring

theorem symbolLePow_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    w (scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) ≤
      w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
    intro g h
    have := hap.mul g h
    simpa only [Nat.cast_ofNat] using this
  have hE1 : w (δ (c 0) - c 0 / c 1 * δ (c 1) - c 1 * δ (c 0 / c 1)) ≤ w 2 * w (c 0) := by
    have := hm (c 0 / c 1) (c 1)
    rwa [← map_mul, div_mul_cancel₀ _ (hNeInProof 1)] at this
  have hE2Impl : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1) ≤ w 2 := by
    have := hm (c 1 / c 3) (c 3)
    rw [← map_mul, div_mul_cancel₀ _ (hNeInProof 3)] at this
    rw [div_eq_mul_inv, map_mul]
    calc _ ≤ w 2 * w (c 1) * w (c 1)⁻¹ := mul_le_mul' this le_rfl
      _ = w 2 := by rw [mul_assoc, ← map_mul, mul_inv_cancel₀ (hNeInProof 1), map_one, mul_one]
  have h8Impl : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  have hn3 : maxCoordinateValuation w c ^ 3 = maxCoordinateValuation w c ^ 2 * maxCoordinateValuation w c := pow_succ _ _
  have hc : ∀ i, w (c i) ≤ maxCoordinateValuation w c := leSupMemUnivLe w c
  have hp : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := powBoundInProof_53 w c hN
  rw [symbolEqMul_4 D δ c hNeInProof]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul, map_mul, Valuation.map_neg]
    calc _ ≤ w 4 * (w 2 * maxCoordinateValuation w c) * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
          mul_le_mul' (mul_le_mul' le_rfl (le_trans hE1 (mul_le_mul' le_rfl (hc 0)))) (hp 3 1)
      _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by rw [h8Impl, hn3]; ac_rfl
  · rw [map_mul, map_mul, map_mul]
    calc _ ≤ w 4 * w 2 * maxCoordinateValuation w c * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
          mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl hE2Impl) (hc 3)) (hp 1 0)
      _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by rw [h8Impl, hn3]; ac_rfl

theorem lamEqEquivPerm {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    lam D c = D (c 1 / c 3) / (c 1 / c 3) ∧
    eighthPowerDifference c / c 3 ^ 8 = (c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1) ∧
    equivPermLam_2 D δ c = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      (lam D c * δ (eighthPowerDifference c / c 3 ^ 8) - δ (c 1 / c 3) / (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) := by
  have hNeInProof := hs.ne
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have hb : eighthPowerDifference c ≠ 0 := by unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  have hl : lam D c = D (c 1 / c 3) / (c 1 / c 3) := by
    unfold lam coordinateWronskian
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  refine ⟨hl, ?_, ?_⟩
  · unfold eighthPowerDifference
    field_simp
  · have hG : eighthPowerDifference c / c 3 ^ 8 ≠ 0 := div_ne_zero hb (pow_ne_zero 8 h3)
    have hh : c 1 / c 3 ≠ 0 := div_ne_zero h1 h3
    unfold equivPermLam_2 symbol
    rw [hl]
    generalize hX : δ (eighthPowerDifference c / c 3 ^ 8) = X
    generalize hY : δ (c 1 / c 3) = Y
    generalize hP : D (c 1 / c 3) = P
    generalize hQ : D (eighthPowerDifference c / c 3 ^ 8) = Q
    have hbe : eighthPowerDifference c = c 3 ^ 8 * (eighthPowerDifference c / c 3 ^ 8) := by field_simp
    generalize hg : eighthPowerDifference c / c 3 ^ 8 = G at hG hbe
    rw [hbe]
    generalize hh' : c 1 / c 3 = h at hh
    have hc1 : c 1 = h * c 3 := by rw [← hh']; field_simp
    rw [hc1]
    rcases eq_or_ne (2 : F) 0 with h2 | h2
    · simp [h2]
    · field_simp

theorem powBoundInProof_1796 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h : F) (n : ℕ) :
    w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) ≤ w 2 * w h ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul h (h ^ (n + 1))
    have h2 : ((2 : ℕ) : F) = 2 := by norm_num
    rw [h2] at hm
    have key : δ (h ^ (n + 1 + 1)) - ((↑(n + 1) : F) + 1) * h ^ (n + 1) * δ h =
        (δ (h * h ^ (n + 1)) - h * δ (h ^ (n + 1)) - h ^ (n + 1) * δ h) +
          h * (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h) := by
      rw [show h * h ^ (n + 1) = h ^ (n + 1 + 1) by ring]
      push_cast
      ring
    rw [key]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_)
      rw [map_pow, pow_succ' (w h) (n + 1)]
    · rw [map_mul]
      calc w h * w (δ (h ^ (n + 1)) - ((n : F) + 1) * h ^ n * δ h)
          ≤ w h * (w 2 * w h ^ (n + 1)) := mul_le_mul_right ih _
        _ = w 2 * w h ^ (n + 1 + 1) := by rw [pow_succ' (w h) (n + 1), mul_left_comm]

theorem powBoundInProof_1802 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h G : F) :
    w (D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G)) ≤ w 2 * (w (D h / h) * (w h ^ 8 * w G)) := by
  by_cases hh : h = 0
  · subst hh
    simp
  have h2 : ((2 : ℕ) : F) = 2 := by norm_num
  have hm := hap.mul (h ^ 8) G
  rw [h2, map_pow] at hm
  have hp := powBoundInProof_1796 w δ hap h 7
  norm_num at hp
  have key : D h / h * δ (h ^ 8 * G) - δ h / h * D (h ^ 8 * G) -
      h ^ 8 * (D h / h * δ G - δ h / h * D G) =
      D h / h * ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) := by
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    field_simp
    push_cast
    ring
  have hb : w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
      G * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w 2 * (w h ^ 8 * w G) := by
    refine le_trans (Valuation.map_add _ _ _) (max_le hm ?_)
    rw [map_mul]
    calc w G * w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w G * (w 2 * w h ^ 8) :=
          mul_le_mul_right hp _
      _ = w 2 * (w h ^ 8 * w G) := by rw [mul_left_comm, mul_comm (w G)]
  rw [key, map_mul]
  calc w (D h / h) * w ((δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8)) +
        G * (δ (h ^ 8) - 8 * h ^ 7 * δ h))
      ≤ w (D h / h) * (w 2 * (w h ^ 8 * w G)) := mul_le_mul_right hb _
    _ = w 2 * (w (D h / h) * (w h ^ 8 * w G)) := mul_left_comm _ _ _

theorem symbolLeMax_9 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (A h : F) (hA : A ≠ 0) (hh : h ≠ 0) (hA1 : w (A - 1) < 1) :
    w (D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h) ≤
      w 2 * w (D h / h) *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at this
  have hDA : D (A ^ 8 - 1) = 8 * A ^ 7 * D A := by
    rw [map_sub, Derivation.map_one_eq_zero, Derivation.leibniz_pow]
    simp [nsmul_eq_mul, smul_eq_mul]
    ring
  set r := δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) with aevalCoeff_6
  have key : D h / h * δ (A ^ 8 - 1) - δ h / h * D (A ^ 8 - 1) - 8 * A ^ 8 * symbol D δ A h =
      D h / h * 2 * ((A ^ 4 - 1) + r) := by
    rw [hDA, aevalCoeff_6]
    unfold symbol
    field_simp
    ring
  have hr := (arithmeticAllDegreesForm K F w δ h2 hap).2 A hA1
  rw [key, map_mul, map_mul]
  calc w (D h / h) * w 2 * w ((A ^ 4 - 1) + r)
      ≤ w (D h / h) * w 2 * max (w (A ^ 4 - 1)) (w r) :=
        mul_le_mul_right (Valuation.map_add _ _ _) _
    _ ≤ w (D h / h) * w 2 *
        max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) :=
        mul_le_mul_right (max_le_max le_rfl hr) _
    _ = _ := by rw [mul_comm (w (D h / h)) (w 2)]

theorem subLtMax_2 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w (A ^ 8 - 1) < 1) :
    w (A - 1) < 1 ∧
      max (w (A ^ 4 - 1)) (max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1)))) < 1 := by
  have hmul : ∀ a b : Γ, a < 1 → b < 1 → a * b < 1 := fun a b ha hb =>
    lt_of_le_of_lt (mul_le_of_le_one_right' hb.le) ha
  have haddImpl : ∀ x : F, w 2 < w x → w (x + 2) = w x := fun x hx =>
    Valuation.map_add_eq_of_lt_left w hx
  have e2 : ∀ B : F, B ^ 2 - 1 = (B - 1) * ((B - 1) + 2) := fun B => by ring
  have h1 : w (A - 1) < 1 := by
    by_contra hgeImpl
    rw [not_lt] at hgeImpl
    have step : ∀ B : F, 1 ≤ w (B - 1) → w (B ^ 2 - 1) = w (B - 1) ^ 2 := fun B hB => by
      rw [e2, map_mul, haddImpl _ (lt_of_lt_of_le h2 hB), sq]
    have up : ∀ B : F, 1 ≤ w (B - 1) → 1 ≤ w (B ^ 2 - 1) := fun B hB => by
      rw [step B hB]; exact one_le_pow_of_one_le' hB 2
    have h2' := up A hgeImpl
    have h4 := up (A ^ 2) h2'
    have h8Impl := up (A ^ 4) (by rw [← pow_mul] at h4; exact h4)
    rw [← pow_mul] at h8Impl
    exact absurd hA (not_lt.mpr h8Impl)
  have hq : w (A ^ 2 - 1) < 1 := by
    rw [e2, map_mul]; exact hmul _ _ h1 (Valuation.map_add_lt w h1 h2)
  have hr : w (A ^ 2 + 1) < 1 := by
    have e : A ^ 2 + 1 = (A ^ 2 - 1) + 2 := by ring
    rw [e]; exact Valuation.map_add_lt w hq h2
  have hs : w (A ^ 4 - 1) < 1 := by
    have e : A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) := by ring
    rw [e, map_mul]; exact hmul _ _ hq hr
  have ht : w (2 * (A ^ 2 - 1)) < 1 := by rw [map_mul]; exact hmul _ _ h2 hq
  have hf : w (4 : F) < 1 := by
    have e : (4 : F) = 2 * 2 := by norm_num
    rw [e, map_mul]; exact hmul _ _ h2 h2
  exact ⟨h1, max_lt hs (max_lt ht (max_lt hf hA))⟩

theorem subEqEquivPerm_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ δ' : F → F) (φ : F) (c : Fin 4 → F) :
    equivPermLam_2 D δ' c - equivPermLam_2 D δ c = eighthPowerDifference c * lam D c *
      ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) * D (c 1 / c 3) -
        (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) * D (eighthPowerDifference c / c 3 ^ 8)) /
      (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) := by
  unfold equivPermLam_2 symbol
  ring

theorem powIdentity_629 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    D (c 1 / c 3) = coordinateWronskian D c 3 1 / c 3 ^ 2 := by
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul, coordinateWronskian]
  field_simp

theorem equivPermEqPow_4 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (c : Fin 4 → F) (hNeInProof : ∀ i, c i ≠ 0) :
    D (eighthPowerDifference c / c 3 ^ 8) = 8 * (c 0 ^ 7 * coordinateWronskian D c 3 0 - c 1 ^ 7 * coordinateWronskian D c 3 1) / c 3 ^ 9 := by
  have h3 := hNeInProof 3
  rw [Derivation.leibniz_div]
  simp only [eighthPowerDifference, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul, coordinateWronskian]
  field_simp
  ring

theorem subLtPow_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (h2 : w 2 < 1)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) :
    w (equivPermLam_2 D δ' c - equivPermLam_2 D δ c) < maxWronskianRatio D w c ^ 2 := by
  have hNeInProof := hs.ne
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hN2 : 0 < maxCoordinateValuation w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hN)
  have hT : maxWronskianRatio D w c ≠ 0 := valueNeZero_266 w c hs
  have hT0Impl : 0 < maxWronskianRatio D w c ^ 2 := zero_lt_iff.mpr (pow_ne_zero 2 hT)
  have h8Impl := oneStrictBound_43 w h2
  rw [subEqEquivPerm_4 D δ δ' φ c]
  by_cases two : (2 : F) = 0
  · rw [two]
    simp only [mul_zero, zero_mul, div_zero, map_zero]
    exact hT0Impl
  have w2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have isWeightedHomogeneousIffFilter : w (c 1 / c 3) = 1 := by rw [map_div₀, hallImpl, hallImpl, div_self hN]
  have hEquivPermEqPow_6 : w (eighthPowerDifference c) = eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 := by
    unfold eighthPowerGapRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  have mvPolynomialEval_5 : w (eighthPowerDifference c / c 3 ^ 8) = eighthPowerGapRatio w c := by
    rw [map_div₀, map_pow, hallImpl]; rfl
  have hLamEqBy_39 : w (lam D c) ≤ maxWronskianRatio D w c := by
    unfold lam
    rw [map_div₀, map_mul, hallImpl, hallImpl, ← sq, div_le_iff₀ hN2]
    exact powBoundInProof_53 w c hN 3 1
  have hByIdentity_729 : w (D (c 1 / c 3)) ≤ maxWronskianRatio D w c := by
    rw [powIdentity_629 D c hNeInProof, map_div₀, map_pow, hallImpl, div_le_iff₀ hN2]
    exact powBoundInProof_53 w c hN 3 1
  have hEquivPermEqBy_5 : w (D (eighthPowerDifference c / c 3 ^ 8)) ≤ w 8 * maxWronskianRatio D w c := by
    rw [equivPermEqPow_4 D c hNeInProof, map_div₀, map_mul, map_pow, hallImpl,
      div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero 9 hN))]
    have hsub : w (c 0 ^ 7 * coordinateWronskian D c 3 0 - c 1 ^ 7 * coordinateWronskian D c 3 1) ≤ maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul, map_pow, hallImpl]
      · calc maxCoordinateValuation w c ^ 7 * w (coordinateWronskian D c 3 0) ≤ maxCoordinateValuation w c ^ 7 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
              mul_le_mul_right (powBoundInProof_53 w c hN 3 0) _
          _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
      · calc maxCoordinateValuation w c ^ 7 * w (coordinateWronskian D c 3 1) ≤ maxCoordinateValuation w c ^ 7 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2) :=
              mul_le_mul_right (powBoundInProof_53 w c hN 3 1) _
          _ = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by
              rw [show (9 : ℕ) = 7 + 2 from rfl, pow_add]; ac_rfl
    calc w 8 * w (c 0 ^ 7 * coordinateWronskian D c 3 0 - c 1 ^ 7 * coordinateWronskian D c 3 1)
        ≤ w 8 * (maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9) := mul_le_mul_right hsub _
      _ = w 8 * maxWronskianRatio D w c * maxCoordinateValuation w c ^ 9 := by ac_rfl
  have hEquivPermBound : w (δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) ≤
      w 2 * eighthPowerGapRatio w c := by
    rw [← mvPolynomialEval_5]; exact hc _
  have hMulEqBy_227 : w (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) ≤ w 2 := by
    simpa [isWeightedHomogeneousIffFilter] using hc (c 1 / c 3)
  have placeValuation_2 : w ((δ' (eighthPowerDifference c / c 3 ^ 8) - δ (eighthPowerDifference c / c 3 ^ 8) - φ * D (eighthPowerDifference c / c 3 ^ 8)) *
        D (c 1 / c 3) - (δ' (c 1 / c 3) - δ (c 1 / c 3) - φ * D (c 1 / c 3)) *
        D (eighthPowerDifference c / c 3 ^ 8)) ≤ w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c) := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_) <;> rw [map_mul]
    · calc _ ≤ w 2 * eighthPowerGapRatio w c * maxWronskianRatio D w c := mul_le_mul' hEquivPermBound hByIdentity_729
        _ ≤ w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c) := by
          rw [mul_assoc]
          exact mul_le_mul_right (mul_le_mul_left (le_max_left _ _) _) _
    · calc _ ≤ w 2 * (w 8 * maxWronskianRatio D w c) := mul_le_mul' hMulEqBy_227 hEquivPermEqBy_5
        _ ≤ w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c) :=
          mul_le_mul_right (mul_le_mul_left (le_max_right _ _) _) _
  have hden : w (eighthPowerDifference c / c 3 ^ 8 * (c 1 / c 3) * 2 * c 1 ^ 4 * c 3 ^ 4) =
      w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8) := by
    simp only [map_mul, map_pow, mvPolynomialEval_5, isWeightedHomogeneousIffFilter, hallImpl, mul_one]
    rw [show (8 : ℕ) = 4 + 4 from rfl, pow_add]; ac_rfl
  have hM0Impl : eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 ≠ 0 := by
    rw [← hEquivPermEqPow_6]; exact (Valuation.ne_zero_iff _).mpr hbe
  have hpos : 0 < w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8) := zero_lt_iff.mpr (mul_ne_zero w2Impl hM0Impl)
  rw [map_div₀, hden, map_mul, map_mul, hEquivPermEqPow_6, div_lt_iff₀ hpos]
  have hm : max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c ^ 2 < maxWronskianRatio D w c ^ 2 :=
    mul_lt_of_lt_one_left hT0Impl (max_lt hnb h8Impl)
  calc eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 * w (lam D c) * w _
      ≤ eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8 * maxWronskianRatio D w c * (w 2 * (max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c)) :=
        mul_le_mul' (mul_le_mul_right hLamEqBy_39 _) placeValuation_2
    _ = max (eighthPowerGapRatio w c) (w 8) * maxWronskianRatio D w c ^ 2 * (w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8)) := by
        rw [sq]; ac_rfl
    _ < maxWronskianRatio D w c ^ 2 * (w 2 * (eighthPowerGapRatio w c * maxCoordinateValuation w c ^ 8)) := mul_lt_mul_of_pos_right hm hpos

theorem powBoundInProof_970 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) (hnn : pairedWronskianRatio D w c < maxWronskianRatio D w c)
    (hmn : scaledMinorValuationRatio D w δ c 2 = maxWronskianRatio D w c) :
    maxWronskianRatio D w c ^ 2 ≤ w (equivPermLam_2 D δ c) := by
  have hNeInProof := hs.ne
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hT0Impl : 0 < maxWronskianRatio D w c := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  have inlInr : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hN
  have two : (2 : F) ≠ 0 := by
    have h0 := (algebraMap K F).injective.ne (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat, map_zero] at h0
  have w2Impl : w 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two
  have wr : ∀ i j, w (c i / c j) = 1 := fun i j => by
    rw [map_div₀, hallImpl, hallImpl, div_self hN]
  obtain ⟨hl, hg, he⟩ := lamEqEquivPerm D δ c hs
  have hlam := lamIdentity_144 D w c hNeInProof hallImpl hnn
  have hA : c 0 / c 1 ≠ 0 := div_ne_zero (hNeInProof 0) (hNeInProof 1)
  have hh : c 1 / c 3 ≠ 0 := div_ne_zero (hNeInProof 1) (hNeInProof 3)
  have hmi : w (scaledDifferentialMinor D δ c 2) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    unfold scaledMinorValuationRatio at hmn; exact (div_eq_iff (pow_ne_zero 3 hN)).mp hmn
  have hC := symbolLePow_2 D w δ hap c hNeInProof
  have h8Impl := oneStrictBound_43 w h2
  have hlt : w (scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) <
      w (scaledDifferentialMinor D δ c 2) := by
    refine lt_of_le_of_lt hC ?_
    rw [hmi, mul_assoc]
    exact mul_lt_of_lt_one_left (mul_pos hT0Impl (pow_pos inlInr 3)) h8Impl
  have hX : w (4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) =
      maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (scaledDifferentialMinor D δ c 2 + 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3)) -
          scaledDifferentialMinor D δ c 2 := by ring
    rw [e, Valuation.map_sub_swap, Valuation.map_sub_eq_of_lt_left _ hlt, hmi]
  have hY : w (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) = maxWronskianRatio D w c := by
    have e : 4 * (c 0 * c 1 * c 3) * symbol D δ (c 0 / c 1) (c 1 / c 3) =
        (c 0 * c 1 * c 3) * (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, hallImpl, hallImpl, hallImpl] at hX
    have e3Impl : maxCoordinateValuation w c * maxCoordinateValuation w c * maxCoordinateValuation w c = maxCoordinateValuation w c ^ 3 := by rw [pow_three, mul_assoc]
    rw [e3Impl, mul_comm (maxWronskianRatio D w c)] at hX
    exact mul_left_cancel₀ (pow_ne_zero 3 hN) hX
  have hWMemM : w ((c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) = maxWronskianRatio D w c ^ 2 := by
    have e : (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
        symbol D δ (c 0 / c 1) (c 1 / c 3)) = (c 1 / c 3) ^ 4 * (c 0 / c 1) ^ 8 * lam D c *
        (4 * symbol D δ (c 0 / c 1) (c 1 / c 3)) := by ring
    rw [e, map_mul, map_mul, map_mul, map_pow, map_pow, hY, hlam, wr, wr, one_pow, one_pow,
      one_mul, one_mul, sq]
  have tailInProof_5 : w ((c 0 / c 1) ^ 8 - 1) < 1 := by
    have e : (c 0 / c 1) ^ 8 - 1 = eighthPowerDifference c / c 1 ^ 8 := by
      unfold eighthPowerDifference; field_simp [hNeInProof 1]
    rw [e, map_div₀, map_pow, hallImpl]; unfold eighthPowerGapRatio at hnb; exact hnb
  obtain ⟨hA1, hm⟩ := subLtMax_2 w h2 _ tailInProof_5
  have hE := powBoundInProof_1802 D w δ hap (c 1 / c 3) ((c 0 / c 1) ^ 8 - 1)
  have hF := symbolLeMax_9 D arithmeticAllDegreesForm w δ h2 hap (c 0 / c 1) (c 1 / c 3) hA hh hA1
  rw [← hl, hlam, wr, one_pow, one_mul] at hE
  rw [← hl, hlam] at hF
  have hP : c 3 ^ 4 / (2 * c 1 ^ 4) * (c 1 / c 3) ^ 8 * 8 = 4 * (c 1 / c 3) ^ 4 := by
    field_simp [hNeInProof 1, hNeInProof 3]; ring
  have key : equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) = c 3 ^ 4 / (2 * c 1 ^ 4) * lam D c *
      ((lam D c * δ ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          δ (c 1 / c 3) / (c 1 / c 3) * D ((c 1 / c 3) ^ 8 * ((c 0 / c 1) ^ 8 - 1)) -
          (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1))) +
        (c 1 / c 3) ^ 8 * (lam D c * δ ((c 0 / c 1) ^ 8 - 1) -
            δ (c 1 / c 3) / (c 1 / c 3) * D ((c 0 / c 1) ^ 8 - 1) -
          8 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by
    rw [he, hg]
    linear_combination (lam D c * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3)) * hP
  have hwP : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2 = 1 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hallImpl, hallImpl, div_mul_eq_mul_div,
      mul_comm (maxCoordinateValuation w c ^ 4) (w 2), div_self (mul_ne_zero w2Impl (pow_ne_zero 4 hN))]
  have monicInProof_33 : w ((c 0 / c 1) ^ 8 - 1) ≤
      max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
        (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))) :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hdiff : w (equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3))) < maxWronskianRatio D w c ^ 2 := by
    rw [key, map_mul, map_mul, hlam]
    refine lt_of_le_of_lt (mul_le_mul_right (Valuation.map_add_le w
      (le_trans hE (mul_le_mul_right (mul_le_mul_right monicInProof_33 _) _)) ?_) _) ?_
    · rw [Valuation.map_mul, map_pow, wr, one_pow, one_mul, ← mul_assoc]; exact hF
    have e : w (c 3 ^ 4 / (2 * c 1 ^ 4)) * maxWronskianRatio D w c * (w 2 * (maxWronskianRatio D w c *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1)))))) =
        (w (c 3 ^ 4 / (2 * c 1 ^ 4)) * w 2) * (maxWronskianRatio D w c ^ 2 *
        max (w ((c 0 / c 1) ^ 4 - 1)) (max (w (2 * ((c 0 / c 1) ^ 2 - 1)))
          (max (w 4) (w ((c 0 / c 1) ^ 8 - 1))))) := by
      rw [sq (maxWronskianRatio D w c)]; ac_rfl
    rw [e, hwP, one_mul]
    exact mul_lt_of_lt_one_right (pow_pos hT0Impl 2) hm
  have e : equivPermLam_2 D δ c = (c 1 / c 3) ^ 4 * lam D c * (4 * (c 0 / c 1) ^ 8 *
      symbol D δ (c 0 / c 1) (c 1 / c 3)) + (equivPermLam_2 D δ c - (c 1 / c 3) ^ 4 * lam D c *
      (4 * (c 0 / c 1) ^ 8 * symbol D δ (c 0 / c 1) (c 1 / c 3))) := by ring
  rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hWMemM]; exact hdiff), hWMemM]

theorem algebraMapMapPow : IsAlgClosedCharZeroCondition_28 := by
  intro K F _ _ _ _ _ D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 _ _ hem detFinThree_17 _ hnb hnn hmn _
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have hscImpl : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hnc : maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := valueNeZero_157 _ _ hscImpl.ne
  have hallImpl := divEqOneIffEqDivLtOneEq S.finsuppStrictBound _ hscImpl.eq hnc hem detFinThree_17 hnb
  have hlowImpl := powBoundInProof_970 D arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity _ hscImpl hallImpl hnb hnn hmn
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hch := subLtPow_4 D S.finsuppStrictBound S.δ0 (S.δ d) φ h2 hc _ hscImpl hallImpl hnb
  have heq : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) =
      S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q)) := by
    have e : equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) = equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q) +
        (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q)) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_lt_of_le hch hlowImpl)]
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  rw [map_pow withZeroMultiplicative_3 (S.w d _), H, ← map_pow, heq]
  apply monotoneInProof_35
  rw [show maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 4 =
    (maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 2) ^ 2 by rw [← pow_mul]]
  exact pow_le_pow_left₀ zero_le hlowImpl 2

end MaxLeftCommMap'MonoTheory_2

theorem algebraMapIdentity_272 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hB : ∀ (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F), w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → SubMatrixRelEqCases D c →
      ToMultisetCondition D w δ c → firstPairValuationRatio w c < 1 → eighthPowerGapRatio w c < firstPairValuationRatio w c ^ 8 →
      w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) ((firstPairValuationRatio w c * maxWronskianRatio D w c) ^ 4))
    (hE0 : ¬ firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) (detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  exact algebraMapIdentity_459 MaxLeftCommMap'MonoTheory_2.algebraMapMapPow K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hB hE0 detFinThree_13


lemma maxBound_48 {F : Type} [Field F] (w : Valuation F Γ) (N : Γ)
    (A C S T detFinThree_31 detFinThree_39 detFinThree_41 detFinThree_37 detFinThree_43 detFinThree_35 e1 e2 e3Impl : F)
    (hA : w A = N) (hC : w C = N) (hS : w S < N) (hT : w T < N)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w e3Impl = 1)
    (E : e1 * C ^ 7 * detFinThree_41 + e2 * S ^ 7 * detFinThree_31 + e3Impl * T ^ 7 * detFinThree_37 = 0)
    (L1 : C * detFinThree_37 = A * detFinThree_39 + T * detFinThree_41) (L2 : A * detFinThree_43 = C * detFinThree_31 - S * detFinThree_41)
    (SubmoduleFinrankCondition : A * detFinThree_35 = S * detFinThree_37 - T * detFinThree_31) :
    w detFinThree_41 ≤ max (w detFinThree_31) (w detFinThree_39) ∧ w detFinThree_37 ≤ max (w detFinThree_31) (w detFinThree_39) ∧
      w detFinThree_43 ≤ max (w detFinThree_31) (w detFinThree_39) ∧ w detFinThree_35 ≤ max (w detFinThree_31) (w detFinThree_39) := by
  have hN : 0 < N := lt_of_le_of_lt zero_le hS
  have k1Impl : w detFinThree_37 ≤ max (w detFinThree_39) (w detFinThree_41) := by
    apply le_of_mul_le_mul_left _ hN
    calc N * w detFinThree_37 = w (C * detFinThree_37) := by rw [map_mul, hC]
      _ = w (A * detFinThree_39 + T * detFinThree_41) := by rw [L1]
      _ ≤ max (w (A * detFinThree_39)) (w (T * detFinThree_41)) := Valuation.map_add _ _ _
      _ ≤ N * max (w detFinThree_39) (w detFinThree_41) := max_le
          (by rw [map_mul, hA]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_right _ _))
  have k2Impl : w detFinThree_41 ≤ max (w detFinThree_31) (w detFinThree_39) := by
    by_contra hlt
    push_neg at hlt
    have hpos : 0 < w detFinThree_41 := lt_of_le_of_lt zero_le hlt
    have hMulNonneg_2 : w detFinThree_37 ≤ w detFinThree_41 := k1Impl.trans (max_le (le_trans (le_max_right _ _) hlt.le) le_rfl)
    have e : e1 * C ^ 7 * detFinThree_41 = -(e2 * S ^ 7 * detFinThree_31 + e3Impl * T ^ 7 * detFinThree_37) := by
      linear_combination E
    have lhs : w (e1 * C ^ 7 * detFinThree_41) = N ^ 7 * w detFinThree_41 := by
      rw [map_mul, map_mul, h1, one_mul, map_pow, hC]
    have r1 : w (e2 * S ^ 7 * detFinThree_31) < N ^ 7 * w detFinThree_41 := by
      rw [map_mul, map_mul, h2, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right (le_trans (le_max_left _ _) hlt.le) _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hS zero_le (by norm_num)) hpos)
    have r2 : w (e3Impl * T ^ 7 * detFinThree_37) < N ^ 7 * w detFinThree_41 := by
      rw [map_mul, map_mul, h3, one_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_mul_right hMulNonneg_2 _)
        (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hT zero_le (by norm_num)) hpos)
    have r := Valuation.map_add_lt w r1 r2
    have e' : w (e1 * C ^ 7 * detFinThree_41) = w (e2 * S ^ 7 * detFinThree_31 + e3Impl * T ^ 7 * detFinThree_37) := by
      rw [e, Valuation.map_neg]
    rw [← e', lhs] at r
    exact lt_irrefl _ r
  have k3 : w detFinThree_37 ≤ max (w detFinThree_31) (w detFinThree_39) := k1Impl.trans (max_le (le_max_right _ _) k2Impl)
  refine ⟨k2Impl, k3, ?_, ?_⟩
  · apply le_of_mul_le_mul_left _ hN
    calc N * w detFinThree_43 = w (A * detFinThree_43) := by rw [map_mul, hA]
      _ = w (C * detFinThree_31 - S * detFinThree_41) := by rw [L2]
      _ ≤ max (w (C * detFinThree_31)) (w (S * detFinThree_41)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w detFinThree_31) (w detFinThree_39) := max_le
          (by rw [map_mul, hC]; exact mul_le_mul_right (le_max_left _ _) _)
          (by rw [map_mul]; exact mul_le_mul'   hS.le k2Impl)
  · apply le_of_mul_le_mul_left _ hN
    calc N * w detFinThree_35 = w (A * detFinThree_35) := by rw [map_mul, hA]
      _ = w (S * detFinThree_37 - T * detFinThree_31) := by rw [SubmoduleFinrankCondition]
      _ ≤ max (w (S * detFinThree_37)) (w (T * detFinThree_31)) := Valuation.map_sub _ _ _
      _ ≤ N * max (w detFinThree_31) (w detFinThree_39) := max_le
          (by rw [map_mul]; exact mul_le_mul'   hS.le k3)
          (by rw [map_mul]; exact mul_le_mul'   hT.le (le_max_left _ _))

lemma maxBound_107 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (B1Impl s B2Impl t : Fin 4) (e1 e2 e3Impl : F)
    (h1 : w e1 = 1) (h2 : w e2 = 1) (h3 : w e3Impl = 1)
    (E : e1 * b B2Impl ^ 7 * coordinateWronskian D b B1Impl B2Impl + e2 * b s ^ 7 * coordinateWronskian D b B1Impl s +
      e3Impl * b t ^ 7 * coordinateWronskian D b B1Impl t = 0)
    (hA : w (b B1Impl) = maxCoordinateValuation w b) (hC : w (b B2Impl) = maxCoordinateValuation w b) (hS : w (b s) < maxCoordinateValuation w b)
    (hT : w (b t) < maxCoordinateValuation w b) :
    w (coordinateWronskian D b B1Impl B2Impl) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) ∧
      w (coordinateWronskian D b B1Impl t) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) ∧
      w (coordinateWronskian D b B2Impl s) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) ∧
      w (coordinateWronskian D b s t) ≤ max (w (coordinateWronskian D b B1Impl s)) (w (coordinateWronskian D b B2Impl t)) :=
  maxBound_48 w _ _ _ _ _ _ _ _ _ _ _ e1 e2 e3Impl hA hC hS hT h1 h2 h3 E
    (by simp only [coordinateWronskian]; ring) (by simp only [coordinateWronskian]; ring) (by simp only [coordinateWronskian]; ring)

lemma valuationMapNegEq_11 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (k l : Fin 4) : w (coordinateWronskian D b l k) = w (coordinateWronskian D b k l) := by
  rw [show coordinateWronskian D b l k = -coordinateWronskian D b k l by simp only [coordinateWronskian]; ring, Valuation.map_neg]

lemma powBoundInProof_1500 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (Y : Γ) (h01Impl : w (coordinateWronskian D b 0 1) ≤ Y)
    (hAddSubgroupBound : w (coordinateWronskian D b 0 2) ≤ Y) (hAddNeZero_2 : w (coordinateWronskian D b 0 3) ≤ Y) (h12 : w (coordinateWronskian D b 1 2) ≤ Y)
    (h13 : w (coordinateWronskian D b 1 3) ≤ Y) (h23 : w (coordinateWronskian D b 2 3) ≤ Y) : maxWronskianRatio D w b ≤ Y / maxCoordinateValuation w b ^ 2 := by
  unfold maxWronskianRatio
  refine divEqMulInvMulLeMulLeftLe_4 (Finset.sup_le fun q _ => ?_)
  have h0 : ∀ k, w (coordinateWronskian D b k k) ≤ Y := fun k => by simp [coordinateWronskian]
  obtain ⟨k, l⟩ := q
  fin_cases k <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | exact h0 _
    | assumption
    | rwa [valuationMapNegEq_11]

lemma nonnegativeBound_12 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (b : Fin 4 → F) (hs : SubMatrixRelEqCases D b) (h8Impl : (8 : F) ≠ 0)
    (h01Impl : max (w (b 0)) (w (b 1)) = maxCoordinateValuation w b) (h23 : max (w (b 2)) (w (b 3)) = maxCoordinateValuation w b)
    (i j : Fin 4) (hij : i ≠ j) (hi : w (b i) < maxCoordinateValuation w b) (hj : w (b j) < maxCoordinateValuation w b) :
    maxWronskianRatio D w b ≤ pairedWronskianRatio D w b := by
  have heq : b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8 = 0 := by linear_combination hs.eq
  have hderImpl : b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
      b 2 ^ 7 * D (b 2) = 0 := by
    have hd : D (b 0 ^ 8 + b 3 ^ 8 - b 1 ^ 8 - b 2 ^ 8) = 0 := by rw [heq, map_zero]
    simp only [map_add, map_sub, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
      Nat.cast_ofNat, Nat.reduceSub] at hd
    have h : (8 : F) * (b 0 ^ 7 * D (b 0) + b 3 ^ 7 * D (b 3) - b 1 ^ 7 * D (b 1) -
        b 2 ^ 7 * D (b 2)) = 0 := by linear_combination hd
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h h8Impl
    · exact h
  have hValuePos_12 : ∀ x y : Γ, max x y = maxCoordinateValuation w b → x < maxCoordinateValuation w b → y = maxCoordinateValuation w b := by
    intro x y h hx
    rcases le_total x y with hxy | hxy
    · rwa [max_eq_right hxy] at h
    · rw [max_eq_left hxy] at h; exact absurd h (ne_of_lt hx)
  have h10Impl : max (w (b 1)) (w (b 0)) = maxCoordinateValuation w b := by rw [max_comm]; exact h01Impl
  have h32 : max (w (b 3)) (w (b 2)) = maxCoordinateValuation w b := by rw [max_comm]; exact h23
  have e1 : w (1 : F) = 1 := map_one w
  have hValuationIdentity_30 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  have key : ∀ s t : Fin 4, (s = 0 ∨ s = 1) → (t = 2 ∨ t = 3) → w (b s) < maxCoordinateValuation w b →
      w (b t) < maxCoordinateValuation w b → maxWronskianRatio D w b ≤ pairedWronskianRatio D w b := by
    rintro s t (rfl | rfl) (rfl | rfl) hs' ht' <;> unfold pairedWronskianRatio
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 1 0 3 2 1 1 (-1) e1 e1 hValuationIdentity_30
        (by simp only [coordinateWronskian]; linear_combination b 1 * hderImpl - D (b 1) * heq)
        (hValuePos_12 _ _ h01Impl hs') (hValuePos_12 _ _ h23 ht') hs' ht'
      rw [valuationMapNegEq_11 w b 0 1, valuationMapNegEq_11 w b 2 3] at k1Impl k2Impl k3 k4
      exact powBoundInProof_1500 w b _ (le_max_left _ _) k4
        (by rw [← valuationMapNegEq_11]; exact k3) k2Impl k1Impl (le_max_right _ _)
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 1 0 2 3 (-1) 1 1 hValuationIdentity_30 e1 e1
        (by simp only [coordinateWronskian]; linear_combination b 1 * hderImpl - D (b 1) * heq)
        (hValuePos_12 _ _ h01Impl hs') (hValuePos_12 _ _ h32 ht') hs' ht'
      rw [valuationMapNegEq_11 w b 0 1] at k1Impl k2Impl k3 k4
      exact powBoundInProof_1500 w b _ (le_max_left _ _)
        (by rw [← valuationMapNegEq_11]; exact k3) k4 k1Impl k2Impl (le_max_right _ _)
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 0 1 3 2 1 (-1) (-1) e1 hValuationIdentity_30 hValuationIdentity_30
        (by simp only [coordinateWronskian]; linear_combination b 0 * hderImpl - D (b 0) * heq)
        (hValuePos_12 _ _ h10Impl hs') (hValuePos_12 _ _ h23 ht') hs' ht'
      rw [valuationMapNegEq_11 w b 2 3] at k1Impl k2Impl k3 k4
      exact powBoundInProof_1500 w b _ (le_max_left _ _) k2Impl k1Impl k4
        (by rw [← valuationMapNegEq_11]; exact k3) (le_max_right _ _)
    · obtain ⟨k1Impl, k2Impl, k3, k4⟩ := maxBound_107 (D := D) w b 0 1 2 3 (-1) (-1) 1 hValuationIdentity_30 hValuationIdentity_30 e1
        (by simp only [coordinateWronskian]; linear_combination b 0 * hderImpl - D (b 0) * heq)
        (hValuePos_12 _ _ h10Impl hs') (hValuePos_12 _ _ h32 ht') hs' ht'
      exact powBoundInProof_1500 w b _ (le_max_left _ _) k1Impl k2Impl
        (by rw [← valuationMapNegEq_11]; exact k3) k4 (le_max_right _ _)
  fin_cases i <;> fin_cases j <;>
    first
    | exact absurd rfl hij
    | exact key _ _ (by decide) (by decide) hi hj
    | exact key _ _ (by decide) (by decide) hj hi
    | exact absurd h01Impl (ne_of_lt (max_lt hi hj))
    | exact absurd h01Impl (ne_of_lt (max_lt hj hi))
    | exact absurd h23 (ne_of_lt (max_lt hi hj))
    | exact absurd h23 (ne_of_lt (max_lt hj hi))

lemma nonnegativeBound_16 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (h8Impl : (8 : F) ≠ 0)
    (hn : maxCoordinateValuation w a ≠ 0) (q q' : Fin 3 × Bool) (hs : SubMatrixRelEqCases D (subMemSubmodule a ζ q))
    (h01Impl : firstPairValuationRatio w (subMemSubmodule a ζ q) = 1) (h23 : firstPairValuationRatio w (existsFrameFlat (subMemSubmodule a ζ q)) = 1)
    (h' : firstPairValuationRatio w (subMemSubmodule a ζ q') < 1) : maxWronskianRatio D w (subMemSubmodule a ζ q) ≤ pairedWronskianRatio D w (subMemSubmodule a ζ q) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hnc : maxCoordinateValuation w (subMemSubmodule a ζ q) = maxCoordinateValuation w a := oneIdentityMaxIdentityEq w a ζ hζ q
  have hnz : maxCoordinateValuation w (subMemSubmodule a ζ q) ≠ 0 := by rw [hnc]; exact hn
  rw [iffOneIdentityUnfold w a ζ hζ hn] at h'
  obtain ⟨hi, hj⟩ := h'
  have hP : (P q').1 ≠ (P q').2 := by
    obtain ⟨i, s⟩ := q'; fin_cases i <;> cases s <;> decide
  have key : ∃ π' : Fin 4 → Fin 4, Function.Injective π' ∧
      ∀ m, w (subMemSubmodule a ζ q (π' m)) = w (a m) := by
    obtain ⟨i, s⟩ := q
    fin_cases i <;> cases s
    · exact ⟨id, Function.injective_id, fun m => by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![2, 3, 0, 1], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨![0, 2, 1, 3], by decide, fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]⟩
    · exact ⟨![2, 0, 3, 1], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]⟩
    · exact ⟨![0, 3, 2, 1], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, map_mul, h1]⟩
    · exact ⟨![2, 1, 0, 3], by decide,
        fun m => by fin_cases m <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, h1]⟩
  obtain ⟨π', hinj, hπ⟩ := key
  have hPermIdentity : max (w (subMemSubmodule a ζ q 0)) (w (subMemSubmodule a ζ q 1)) = maxCoordinateValuation w (subMemSubmodule a ζ q) :=
    (div_eq_one_iff_eq hnz).mp h01Impl
  have epsInProof_12 : max (w (subMemSubmodule a ζ q 2)) (w (subMemSubmodule a ζ q 3)) = maxCoordinateValuation w (subMemSubmodule a ζ q) := by
    unfold firstPairValuationRatio at h23
    rw [unfoldLeAntisymmEq] at h23
    exact (div_eq_one_iff_eq hnz).mp h23
  exact nonnegativeBound_12 w _ hs h8Impl hPermIdentity epsInProof_12 (π' (P q').1) (π' (P q').2)
    (fun e => hP (hinj e)) (by rw [hπ, hnc]; exact hi) (by rw [hπ, hnc]; exact hj)

lemma derivationLeibnizEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b u : Fin 4 → F) (π π' : Fin 4 → Fin 4) (hπ : ∀ i, π (π' i) = i)
    (hb : ∀ i, b i = u i * a (π i)) (hu : ∀ i, w (u i) = 1) (hD : ∀ i, D (u i) = 0) :
    maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hplImpl : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    have e : coordinateWronskian D b i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
      simp only [coordinateWronskian, hb, Derivation.leibniz, hD, smul_eq_mul]; ring
    rw [e, map_mul, map_mul, hu, hu, one_mul, one_mul]
  have hnA : maxCoordinateValuation w b = maxCoordinateValuation w a := by
    apply le_antisymm
    · exact Finset.sup_le fun i _ => by
        rw [hb, map_mul, hu, one_mul]; exact leSupMemUnivLe w a (π i)
    · exact Finset.sup_le fun i _ => by
        have := leSupMemUnivLe w b (π' i)
        rw [hb, map_mul, hu, one_mul, hπ] at this; exact this
  unfold maxWronskianRatio
  rw [hnA]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hplImpl]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have := Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (π' q.1, π' q.2))
      rw [hplImpl (π' q.1) (π' q.2), hπ, hπ] at this
      exact this

lemma oneIdentityFinCasesEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 := oneIdentity_122 w ζ hζ
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · exact derivationLeibnizEq w a _ 1 id id (fun _ => rfl)
      (fun i => by simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) (fun _ => by simp) (fun _ => by simp)
  · exact derivationLeibnizEq w a _ 1 σ σ iIdentity_6
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, σ]) (fun _ => by simp)
      (fun _ => by simp)
  · exact derivationLeibnizEq w a _ 1 ![0, 2, 1, 3] ![0, 2, 1, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]) (fun _ => by simp) (fun _ => by simp)
  · exact derivationLeibnizEq w a _ 1 ![1, 3, 0, 2] ![2, 0, 3, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]) (fun _ => by simp)
      (fun _ => by simp)
  · exact derivationLeibnizEq w a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ![0, 3, 2, 1]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])
  · exact derivationLeibnizEq w a _ ![1, ζ, 1, ζ] ![2, 1, 0, 3] ![2, 1, 0, 3]
      (fun i => by fin_cases i <;> rfl)
      (fun i => by fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat])
      (fun i => by fin_cases i <;> simp [h1]) (fun i => by fin_cases i <;> simp [hD])

lemma mulBoundInProof_508 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) : w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := by
  have := hap.mul g h
  rwa [Nat.cast_ofNat] at this

lemma powBoundInProof_1947 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (y t : F) (hy : w (δ y - t) ≤ w 2 * w y) :
    w (δ (y ^ 2) - 2 * y * t) ≤ w 2 * w y ^ 2 := by
  have e : δ (y ^ 2) - 2 * y * t = (δ (y * y) - y * δ y - y * δ y) + 2 * y * (δ y - t) := by
    rw [sq]; ring
  rw [e]
  apply Valuation.map_add_le
  · calc _ ≤ w 2 * (w y * w y) := mulBoundInProof_508 w δ hap y y
      _ = w 2 * w y ^ 2 := by rw [sq]
  · rw [map_mul, map_mul]
    calc w 2 * w y * w (δ y - t) ≤ w 2 * w y * (w 2 * w y) := mul_le_mul' le_rfl hy
      _ ≤ 1 * w y * (w 2 * w y) := mul_le_mul' (mul_le_mul' h2.le le_rfl) le_rfl
      _ = w 2 * w y ^ 2 := by rw [one_mul, sq, mul_left_comm]

lemma powBoundInProof_1256 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (x : F) : w (δ (x ^ 8) - 8 * x ^ 7 * δ x) ≤ w 2 * w x ^ 8 := by
  have s1 := powBoundInProof_1947 w δ hap h2 x (δ x) (by simp)
  have s2 := powBoundInProof_1947 w δ hap h2 (x ^ 2) (2 * x * δ x) (by rw [map_pow]; exact s1)
  have s3Impl := powBoundInProof_1947 w δ hap h2 ((x ^ 2) ^ 2) (2 * x ^ 2 * (2 * x * δ x))
    (by rw [map_pow]; exact s2)
  have e1 : ((x ^ 2) ^ 2) ^ 2 = x ^ 8 := by ring
  have e2 : 2 * (x ^ 2) ^ 2 * (2 * x ^ 2 * (2 * x * δ x)) = 8 * x ^ 7 * δ x := by ring
  have e3Impl : w ((x ^ 2) ^ 2) ^ 2 = w x ^ 8 := by rw [← map_pow, e1, map_pow]
  rw [e1, e2, e3Impl] at s3Impl
  exact s3Impl

lemma subLtOne_15 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) < 1) : w (A - 1) < 1 := by
  by_contra hc'
  have hc := not_lt.mp hc'
  have h1 : w (A - 1) = 1 :=
    le_antisymm (le_trans (Valuation.map_sub _ _ _) (by simp [hA])) hc
  have step : ∀ y : F, w y = 1 → w (y + 2) = 1 := fun y hy => by
    rw [Valuation.map_add_eq_of_lt_left _ (by rw [hy]; exact h2), hy]
  have p1 : w (A + 1) = 1 := by rw [show A + 1 = (A - 1) + 2 by ring]; exact step _ h1
  have p2 : w (A ^ 2 - 1) = 1 := by
    rw [show A ^ 2 - 1 = (A - 1) * (A + 1) by ring, map_mul, h1, p1, one_mul]
  have p3Impl : w (A ^ 2 + 1) = 1 := by rw [show A ^ 2 + 1 = (A ^ 2 - 1) + 2 by ring]; exact step _ p2
  have primrecGtPair : w (A ^ 4 - 1) = 1 := by
    rw [show A ^ 4 - 1 = (A ^ 2 - 1) * (A ^ 2 + 1) by ring, map_mul, p2, p3Impl, one_mul]
  have primrecGt : w (A ^ 4 + 1) = 1 := by rw [show A ^ 4 + 1 = (A ^ 4 - 1) + 2 by ring]; exact step _ primrecGtPair
  have mulVecAddMulVecSmul : w (A ^ 8 - 1) = 1 := by
    rw [show A ^ 8 - 1 = (A ^ 4 - 1) * (A ^ 4 + 1) by ring, map_mul, primrecGtPair, primrecGt, one_mul]
  rw [mulVecAddMulVecSmul] at h8Impl
  exact lt_irrefl _ h8Impl

lemma powBoundInProof_960 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : (2 : F) ≠ 0)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (h A : F) (hh : h ≠ 0) (hA : w A = 1) (tailInProof_5 : w (A ^ 8 - 1) < 1) (T : Γ)
    (hT : w (D h) ≤ T) (hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * T) :
    w (D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6)) ≤
      (w h * T) ^ 2 := by
  have hA1 := subLtOne_15 w h2 A hA tailInProof_5
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
  have hAn : ∀ n : ℕ, w (A ^ n) = 1 := fun n => by rw [map_pow, hA, one_pow]
  have hEvalDistinct : 0 < w h := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr hh
  have hAlgebraMapMembership := hR A hA1
  have hPowBoundIdentity_17 := powBoundInProof_1256 w δ hap h2 h
  set G := A ^ 8 - 1 with hGdef
  have hG1Impl : w G ≤ 1 := tailInProof_5.le
  have hMulBoundIdentity_10 := mulBoundInProof_508 w δ hap (h ^ 8) G
  have inlEqInr_2 := mulBoundInProof_508 w δ hap h A
  have hD1 : D (h ^ 8 * G) = h ^ 8 * (8 * A ^ 7 * D A) + G * (8 * h ^ 7 * D h) := by
    simp only [hGdef, Derivation.leibniz, Derivation.leibniz_pow, map_sub,
      Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  have hD2Impl : D (h * A) = h * D A + A * D h := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
  have key : D h * (δ (h ^ 8 * G) * D h - δ h * D (h ^ 8 * G)) / (2 * h ^ 6) =
      A ^ 7 * h * D h * (4 * (δ (h * A) * D h - δ h * D (h * A))) + h ^ 2 * D h ^ 2 *
        (-(4 * A ^ 7 * (δ (h * A) - h * δ A - A * δ h) / h) +
          (A ^ 4 - 1 + (δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1))) +
          (G * (δ (h ^ 8) - 8 * h ^ 7 * δ h) + (δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8))) /
            (2 * h ^ 8)) := by
    rw [hD1, hD2Impl]
    field_simp
    ring
  rw [key]
  generalize 4 * (δ (h * A) * D h - δ h * D (h * A)) = Z at hY
  generalize δ (h * A) - h * δ A - A * δ h = e3Impl at inlEqInr_2
  generalize δ G / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1) = E at hAlgebraMapMembership
  generalize δ (h ^ 8) - 8 * h ^ 7 * δ h = e2 at hPowBoundIdentity_17
  generalize δ (h ^ 8 * G) - h ^ 8 * δ G - G * δ (h ^ 8) = e1 at hMulBoundIdentity_10
  have r1 : w (4 * A ^ 7 * e3Impl / h) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hEvalDistinct, map_mul, map_mul, hAn, mul_one]
    calc w 4 * w e3Impl ≤ 1 * (w 2 * (w h * w A)) := mul_le_mul' hOneBound_37 inlEqInr_2
      _ ≤ 1 * (1 * (w h * 1)) := by rw [hA]; exact mul_le_mul' le_rfl (mul_le_mul' hw2Impl le_rfl)
      _ = w h := by rw [one_mul, one_mul, mul_one]
  have r2 : w (A ^ 4 - 1 + E) ≤ 1 := by
    apply Valuation.map_add_le
    · exact le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self])
    · refine le_trans hAlgebraMapMembership (max_le ?_ (max_le hOneBound_37 hG1Impl))
      rw [map_mul]
      exact mul_le_one' hw2Impl (le_trans (Valuation.map_sub _ _ _) (by rw [hAn, map_one, max_self]))
  have addBound : w ((G * e2 + e1) / (2 * h ^ 8)) ≤ 1 := by
    have hd : 0 < w (2 * h ^ 8) := by
      rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr (mul_ne_zero memComplSingletonIff (pow_ne_zero _ hh))
    rw [map_div₀, div_le_one₀ hd, map_mul w 2, map_pow]
    apply Valuation.map_add_le
    · rw [map_mul]
      calc w G * w e2 ≤ 1 * (w 2 * w h ^ 8) := mul_le_mul' hG1Impl hPowBoundIdentity_17
        _ = w 2 * w h ^ 8 := one_mul _
    · calc w e1 ≤ w 2 * (w (h ^ 8) * w G) := hMulBoundIdentity_10
        _ ≤ w 2 * (w (h ^ 8) * 1) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hG1Impl)
        _ = w 2 * w h ^ 8 := by rw [mul_one, map_pow]
  have lastInProof_6 : w (-(4 * A ^ 7 * e3Impl / h) + (A ^ 4 - 1 + E) + (G * e2 + e1) / (2 * h ^ 8)) ≤ 1 :=
    Valuation.map_add_le _ (Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact r1) r2) addBound
  apply Valuation.map_add_le
  · rw [map_mul, map_mul, map_mul, hAn, one_mul, sq]
    exact mul_le_mul' (mul_le_mul' le_rfl hT) hY
  · rw [map_mul, map_mul, map_pow, map_pow, mul_pow]
    calc w h ^ 2 * w (D h) ^ 2 * _ ≤ w h ^ 2 * T ^ 2 * 1 :=
          mul_le_mul' (mul_le_mul' le_rfl (pow_le_pow_left' hT 2)) lastInProof_6
      _ = w h ^ 2 * T ^ 2 := mul_one _


namespace MaxLeftCommMap'MonoTheory

theorem mulLeOne_25 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have h := (map_ne_zero (algebraMap K F)).mpr (two_ne_zero : (2 : K) ≠ 0)
    rwa [map_ofNat] at h
  have hZeroLtIffIdentity_4 : 0 < w 2 := by rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr memComplSingletonIff
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
  have hζ1 : w ζ = 1 := oneIdentity_122 w ζ hζ
  have hAlgebraMapEqMapPow_3 : ζ ^ 8 - 1 = -2 := by rw [hζ]; ring
  have valuationAlgebraMap_5 : w (ζ - 1) < 1 :=
    subLtOne_15 w h2 ζ hζ1 (by rw [hAlgebraMapEqMapPow_3, Valuation.map_neg]; exact h2)
  have hR := (arithmeticAllDegreesForm K F w δ h2 hap).2 ζ valuationAlgebraMap_5
  rw [hAlgebraMapEqMapPow_3] at hR
  have hpowImpl : ∀ n : ℕ, w (ζ ^ n) = 1 := fun n => by rw [map_pow, hζ1, one_pow]
  have hsub1Impl : ∀ n : ℕ, w (ζ ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (by rw [hpowImpl, map_one, max_self])
  have sqrtCard_3 : max (w (2 * (ζ ^ 2 - 1))) (max (w 4) (w (-2 : F))) ≤ 1 := by
    refine max_le ?_ (max_le hOneBound_37 ?_)
    · rw [map_mul]; exact mul_le_one' hw2Impl (hsub1Impl 2)
    · rw [Valuation.map_neg]; exact hw2Impl
  have expSymSubmoduleEq := mulBoundInProof_508 w δ hap 0 0
  simp only [mul_zero, zero_mul, map_zero, sub_zero] at expSymSubmoduleEq
  have hValueNonneg : δ 0 = 0 := (Valuation.zero_iff w).mp (le_antisymm expSymSubmoduleEq zero_le)
  have hCardBound_3 := mulBoundInProof_508 w δ hap 1 1
  simp only [mul_one, map_one, one_mul, sub_sub_cancel_left, Valuation.map_neg] at hCardBound_3
  have a1 := hap.add 1 (-1)
  simp only [Nat.cast_ofNat, add_neg_cancel, hValueNonneg, map_one, Valuation.map_neg, max_self,
    mul_one] at a1
  have hm1 : w (δ (-1)) ≤ w 2 := by
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [Valuation.map_neg]; exact a1) hCardBound_3)
  have pr := hap.prime
  simp only [Nat.cast_ofNat] at pr
  have hd2Impl : w (δ 2) ≤ w 2 := by
    have e : δ 2 = (δ 2 - 2) + 2 := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans pr ?_) le_rfl)
    calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hw2Impl
      _ = w 2 := mul_one _
  have mm := mulBoundInProof_508 w δ hap (-1) 2
  rw [show ((-1 : F) * 2) = -2 by ring, Valuation.map_neg, map_one, one_mul] at mm
  have hByIdentity_545 : w (δ (-2)) ≤ w 2 := by
    have e : δ (-2) = (δ (-2) - -1 * δ 2 - 2 * δ (-1)) + (-1 * δ 2 + 2 * δ (-1)) := by ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans mm ?_) ?_)
    · calc w 2 * w 2 ≤ w 2 * 1 := mul_le_mul' le_rfl hw2Impl
        _ = w 2 := mul_one _
    · refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, Valuation.map_neg, map_one, one_mul]; exact hd2Impl
      · rw [map_mul]
        calc w 2 * w (δ (-1)) ≤ 1 * w 2 := mul_le_mul' hw2Impl hm1
          _ = w 2 := one_mul _
  have hq : w (δ (-2) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hZeroLtIffIdentity_4]; exact hByIdentity_545
  have e : 4 * ζ ^ 7 * δ ζ = δ (-2) / 2 - (ζ ^ 4 - 1) -
      (δ (-2) / 2 - 4 * ζ ^ 7 * δ ζ - (ζ ^ 4 - 1)) := by ring
  have hfin : w (4 * ζ ^ 7 * δ ζ) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_trans hR sqrtCard_3))
    exact le_trans (Valuation.map_sub _ _ _) (max_le hq (hsub1Impl 4))
  rwa [mul_right_comm, map_mul, hpowImpl, mul_one] at hfin

theorem finCasesMatrixEq_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) :
    maxScaledMinorRatio D w δ (evalEqZero_3 ζ 1 a) = maxScaledMinorRatio D w δ a := by
  have hmi : ∀ k, w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) k) = w (scaledDifferentialMinor D δ a (![0, 2, 1, 3] k)) := by
    intro k
    fin_cases k
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 0 = -scaledDifferentialMinor D δ a 0 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring
      show w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 0) = w (scaledDifferentialMinor D δ a 0)
      rw [this, Valuation.map_neg]
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 1 = scaledDifferentialMinor D δ a 2 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
      simp only [this]; rfl
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 2 = scaledDifferentialMinor D δ a 1 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]
      simp only [this]; rfl
    · have : scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 3 = -scaledDifferentialMinor D δ a 3 := by
        simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove]; ring
      show w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 1 a) 3) = w (scaledDifferentialMinor D δ a 3)
      rw [this, Valuation.map_neg]
  have hn : maxCoordinateValuation w (evalEqZero_3 ζ 1 a) = maxCoordinateValuation w a := by
    rw [maxIdentity_208, maxIdentity_208]
    simp only [evalEqZero_3, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
    rw [max_assoc, max_left_comm (w (a 2)) (w (a 1)), ← max_assoc]
  have e : ∀ k, scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 1 a) k = scaledMinorValuationRatio D w δ a (![0, 2, 1, 3] k) := by
    intro k; unfold scaledMinorValuationRatio; rw [hmi, hn]
  unfold maxScaledMinorRatio
  apply le_antisymm
  · exact Finset.sup_le fun k _ => by rw [e]; exact leSupMemUnivLe_7 w δ a _
  · refine Finset.sup_le fun k _ => ?_
    have : scaledMinorValuationRatio D w δ a k = scaledMinorValuationRatio D w δ (evalEqZero_3 ζ 1 a) (![0, 2, 1, 3] k) := by
      rw [e]; fin_cases k <;> rfl
    rw [this]; exact leSupMemUnivLe_7 w δ (evalEqZero_3 ζ 1 a) _

theorem mulBoundInProof_326 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (ζ x : F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have h1 := oneIdentity_122 w ζ hζ
  have hm := hap.mul ζ x
  simp only [Nat.cast_ofNat] at hm
  have hOneBound_37 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  apply Valuation.map_add_le
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * (1 * w x)) :=
          mul_le_mul' hOneBound_37 (le_trans hm (mul_le_mul' h2.le (by rw [h1])))
      _ = w x := by rw [one_mul, one_mul, one_mul]
  · rw [map_mul]
    exact mul_le_of_le_one_right' h4

theorem mulIdentity_1433 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hD : D ζ = 0) (k : Fin 4) :
    scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k + ζ ^ ((![2, 1, 2, 1] : Fin 4 → ℕ) k) *
        scaledDifferentialMinor D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) =
      4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k := by
  fin_cases k <;>
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, evalEqZero_3, Fin.succAbove, Derivation.leibniz, hD] <;> ring

theorem powBoundInProof_1429 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1)
    (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0) (i j : Fin 4) :
    w (coordinateWronskian D (evalEqZero_3 ζ 2 a) i j) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
  have h1 := oneIdentity_122 w ζ hζ
  have hb : ∀ i, evalEqZero_3 ζ 2 a i =
      (![1, ζ, 1, ζ] : Fin 4 → F) i * a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) := by
    intro i; fin_cases i <;> simp [evalEqZero_3]
  have hc : ∀ i, D ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 0 := by
    intro i; fin_cases i <;> simp [hD]
  have hw : ∀ i, w ((![1, ζ, 1, ζ] : Fin 4 → F) i) = 1 := by
    intro i; fin_cases i <;> simp [h1]
  have e : coordinateWronskian D (evalEqZero_3 ζ 2 a) i j = (![1, ζ, 1, ζ] : Fin 4 → F) i * (![1, ζ, 1, ζ] : Fin 4 → F) j *
      coordinateWronskian D a ((![0, 3, 2, 1] : Fin 4 → Fin 4) i) ((![0, 3, 2, 1] : Fin 4 → Fin 4) j) := by
    simp only [coordinateWronskian, hb, Derivation.leibniz, hc, smul_eq_mul, mul_zero, add_zero]; ring
  rw [e, map_mul, map_mul, hw, hw, one_mul, one_mul]
  exact powBoundInProof_53 w a hn _ _

theorem mulLePow_149 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordinateValuation w a ≠ 0) (k : Fin 4) :
    w (4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a)
        ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k) ≤
      maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
  set e : Fin 4 → F := ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] with he
  have heiImpl : ∀ i, w (4 * e i) ≤ maxCoordinateValuation w a := by
    intro i
    fin_cases i
    · simp [he]
    · exact le_trans (mulBoundInProof_326 w δ ζ (a 3) h2 hap hζ h4) (leSupMemUnivLe w a 3)
    · simp [he]
    · exact le_trans (mulBoundInProof_326 w δ ζ (a 1) h2 hap hζ h4) (leSupMemUnivLe w a 1)
  have hb : ∀ i j l, w (4 * (e i * coordinateWronskian D (evalEqZero_3 ζ 2 a) j l)) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    intro i j l
    rw [← mul_assoc, map_mul]
    calc _ ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' (heiImpl i) (powBoundInProof_1429 D w a ζ hζ hD hn j l)
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  rw [succAboveIdentity_3]
  rw [show ∀ x y z : F, 4 * (x - y + z) = 4 * x - 4 * y + 4 * z from fun x y z => by ring]
  exact Valuation.map_add_le _ (Valuation.map_sub_le _ (hb _ _ _) (hb _ _ _)) (hb _ _ _)

theorem maxBound_56 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordinateValuation w a ≠ 0) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
  have h1 := oneIdentity_122 w ζ hζ
  have hnb : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    simpa [subMemSubmodule, resultantIffRoots] using oneIdentityMaxIdentityEq w a ζ hζ (2, false)
  have hk : ∀ k, scaledMinorValuationRatio D w δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) ≤
      max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
    intro k
    unfold scaledMinorValuationRatio
    refine le_trans (maxBound_89 (y := w (scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k)) (pow_ne_zero _ hn) ?_)
      (max_le_max ?_ le_rfl)
    · have id := mulIdentity_1433 D δ a ζ hD k
      have hw : w (scaledDifferentialMinor D δ a ((![0, 3, 2, 1] : Fin 4 → Fin 4) k)) =
          w (4 * deletedCoordinateMinor D (evalEqZero_3 ζ 2 a)
            ![0, δ (ζ * a 3) - ζ * δ (a 3), 0, δ (ζ * a 1) - ζ * δ (a 1)] k -
            scaledDifferentialMinor D δ (evalEqZero_3 ζ 2 a) k) := by
        rw [← id, add_sub_cancel_left, map_mul, map_pow, h1, one_pow, one_mul]
      rw [hw]
      refine le_trans (Valuation.map_sub _ _ _) ?_
      rw [max_comm]
      exact max_le_max le_rfl (mulLePow_149 D w δ a ζ h2 hap hζ hD h4 hn k)
    · rw [← hnb]; exact leSupMemUnivLe_7 w δ (evalEqZero_3 ζ 2 a) k
  show Finset.univ.sup (scaledMinorValuationRatio D w δ a) ≤ _
  refine Finset.sup_le fun k _ => ?_
  have hkkImpl : k = (![0, 3, 2, 1] : Fin 4 → Fin 4) ((![0, 3, 2, 1] : Fin 4 → Fin 4) k) := by
    fin_cases k <;> rfl
  rw [hkkImpl]
  exact hk _

lemma leMaxLeftLeMaxRightEq_2 {F : Type} [Field F] (w : Valuation F Γ) (u v : F) (N : Γ)
    (hm : max (w u) (w v) = N) (hb : w (u ^ 8 - v ^ 8) < N ^ 8) : w u = N ∧ w v = N := by
  have hu : w u ≤ N := hm ▸ le_max_left _ _
  have hvImpl : w v ≤ N := hm ▸ le_max_right _ _
  rcases lt_or_eq_of_le hu with hu' | hu'
  · have hv' : w v = N := by
      rcases le_total (w u) (w v) with h | h
      · rwa [max_eq_right h] at hm
      · rw [max_eq_left h] at hm; exact absurd hm (ne_of_lt hu')
    have hlt : w (u ^ 8) < w (v ^ 8) := by
      rw [map_pow, map_pow, hv']; exact pow_lt_pow_left₀ hu' zero_le' (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, map_pow, hv'] at hb
    exact absurd hb (lt_irrefl _)
  · refine ⟨hu', ?_⟩
    rcases lt_or_eq_of_le hvImpl with hv' | hv'
    · have hlt : w (v ^ 8) < w (u ^ 8) := by
        rw [map_pow, map_pow, hu']; exact pow_lt_pow_left₀ hv' zero_le' (by norm_num)
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, map_pow, hu'] at hb
      exact absurd hb (lt_irrefl _)
    · exact hv'

theorem unfoldIfNegEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hem : ¬ firstPairValuationRatio w c < 1) : ∀ i, w (c i) = maxCoordinateValuation w c := by
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hradImpl := hr
  unfold ToMultisetCondition at hradImpl
  rw [if_neg hem] at hradImpl
  obtain ⟨valuationCondition_95, hnb, _, _⟩ := hradImpl
  have hUnfoldIdentity_7 : firstPairValuationRatio w c = 1 := le_antisymm (oneBound_480 w c) (not_lt.mp hem)
  have hPermIdentity : max (w (c 0)) (w (c 1)) = maxCoordinateValuation w c := (div_eq_one_iff_eq hn).mp hUnfoldIdentity_7
  have epsInProof_12 : max (w (c 2)) (w (c 3)) = maxCoordinateValuation w c := by
    unfold firstPairValuationRatio at valuationCondition_95
    rw [unfoldLeAntisymmEq] at valuationCondition_95
    exact (div_eq_one_iff_eq hn).mp valuationCondition_95
  have hb : w (eighthPowerDifference c) < maxCoordinateValuation w c ^ 8 := by
    unfold eighthPowerGapRatio at hnb
    exact (div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))).mp hnb
  have hb01 : w (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation w c ^ 8 := hb
  have hnnInProof_2 : w (c 3 ^ 8 - c 2 ^ 8) < maxCoordinateValuation w c ^ 8 := by
    rw [show c 3 ^ 8 - c 2 ^ 8 = -(c 0 ^ 8 - c 1 ^ 8) by linear_combination hs.eq,
      Valuation.map_neg]
    exact hb01
  obtain ⟨h0, h1⟩ := leMaxLeftLeMaxRightEq_2 w _ _ _ hPermIdentity hb01
  obtain ⟨h3, h2⟩ := leMaxLeftLeMaxRightEq_2 w _ _ _ (by rw [max_comm]; exact epsInProof_12) hnnInProof_2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem powBoundInProof_1466 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c)
    (heightLeFinrank : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) (hmn : scaledMinorValuationRatio D w δ c 2 < maxWronskianRatio D w c) :
    w (equivPermLam_2 D δ c) ≤ maxWronskianRatio D w c ^ 2 := by
  have hn : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hnp : 0 < maxCoordinateValuation w c := zero_lt_iff.mpr hn
  have memComplSingletonIff : (2 : F) ≠ 0 := by
    have e : algebraMap K F 2 = 2 := map_ofNat _ 2
    rw [← e]; exact (map_ne_zero _).mpr two_ne_zero
  have h3 : w (c 3) = maxCoordinateValuation w c := heightLeFinrank 3
  have hc3 : c 3 ≠ 0 := hs.ne 3
  have hN : w (c 3) ≠ 0 := (Valuation.ne_zero_iff w).mpr hc3
  obtain ⟨h, hh1Impl⟩ : ∃ h, c 1 = c 3 * h := ⟨c 1 / c 3, by field_simp⟩
  have hAevalDistinct_3 : h ≠ 0 := by rintro rfl; exact hs.ne 1 (by rw [hh1Impl, mul_zero])
  obtain ⟨A, hA0Impl⟩ : ∃ A, c 0 = c 3 * (h * A) := ⟨c 0 / (c 3 * h), by field_simp⟩
  have derivationInProof_133 : w (c 1) = w (c 3) * w h := by rw [hh1Impl, map_mul]
  have hDetFinThree_27 : w h = 1 := by
    have e : w (c 3) * w h = w (c 3) * 1 := by rw [← derivationInProof_133, mul_one, heightLeFinrank 1, h3]
    exact mul_left_cancel₀ hN e
  have hA : w A = 1 := by
    have e : w (c 3) * w h * w A = w (c 3) * w h * 1 := by
      have e0 : w (c 0) = w (c 1) := by rw [heightLeFinrank 0, heightLeFinrank 1]
      rw [hA0Impl, hh1Impl, map_mul, map_mul, map_mul, ← mul_assoc] at e0
      rw [mul_one]; exact e0
    exact mul_left_cancel₀ (mul_ne_zero hN ((Valuation.ne_zero_iff w).mpr hAevalDistinct_3)) e
  have hbeqImpl : A ^ 8 - 1 = eighthPowerDifference c / (c 3 * h) ^ 8 := by
    unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
  have hG0Impl : A ^ 8 - 1 ≠ 0 := by
    rw [hbeqImpl]; refine div_ne_zero ?_ (pow_ne_zero _ (mul_ne_zero hc3 hAevalDistinct_3))
    unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  have tailInProof_5 : w (A ^ 8 - 1) < 1 := by
    have hSpanGtDerivation := hnb
    unfold eighthPowerGapRatio at hSpanGtDerivation
    rw [hbeqImpl, map_div₀, map_pow, ← hh1Impl, heightLeFinrank 1]
    exact hSpanGtDerivation
  have symbolInProof_6 : equivPermLam_2 D δ c =
      D h * (δ (h ^ 8 * (A ^ 8 - 1)) * D h - δ h * D (h ^ 8 * (A ^ 8 - 1))) / (2 * h ^ 6) := by
    have hg : eighthPowerDifference c / c 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
      unfold eighthPowerDifference; rw [hA0Impl, hh1Impl]; field_simp
    have hq : c 1 / c 3 = h := by rw [hh1Impl]; field_simp
    unfold equivPermLam_2 symbol lam coordinateWronskian
    rw [hg, hq]
    unfold eighthPowerDifference
    rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) h]
    simp only [smul_eq_mul]
    field_simp
    ring
  have hT : w (D h) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 1 = c 3 ^ 2 * D h := by
      unfold coordinateWronskian; rw [hh1Impl, Derivation.leibniz D (c 3) h]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 1
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hTuImpl : w (D (h * A)) ≤ maxWronskianRatio D w c := by
    have e : coordinateWronskian D c 3 0 = c 3 ^ 2 * D (h * A) := by
      unfold coordinateWronskian; rw [hA0Impl, Derivation.leibniz D (c 3) (h * A)]; simp only [smul_eq_mul]; ring
    have hp := powBoundInProof_53 (D := D) w c hn 3 0
    rw [e, map_mul, map_pow, h3, mul_comm (maxWronskianRatio D w c)] at hp
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 2 hn))).mp hp
  have hY : w (4 * (δ (h * A) * D h - δ h * D (h * A))) ≤ w h * maxWronskianRatio D w c := by
    have hPowIdentity_550 : c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A))) = -(scaledDifferentialMinor D δ c 2) -
        4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) := by
      unfold scaledDifferentialMinor
      rw [addIdentity_717]
      simp only [Function.comp_apply]
      unfold coordinateWronskian
      rw [hA0Impl, hh1Impl, Derivation.leibniz D (c 3) (h * A), Derivation.leibniz D (c 3) h]
      simp only [smul_eq_mul]
      ring
    have hmi : w (scaledDifferentialMinor D δ c 2) ≤ w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      have e : w (scaledDifferentialMinor D δ c 2) = scaledMinorValuationRatio D w δ c 2 * maxCoordinateValuation w c ^ 3 := by
        unfold scaledMinorValuationRatio; rw [div_mul_cancel₀ _ (pow_ne_zero _ hn)]
      rw [e, h3, mul_comm, hDetFinThree_27, one_mul]; exact mul_le_mul' le_rfl hmn.le
    have e4 := mulBoundInProof_508 w δ hap (c 3) (h * A)
    have e5 := mulBoundInProof_508 w δ hap (c 3) h
    have hw2Impl : w 2 ≤ 1 := h2.le
    have hOneBound_37 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hw2Impl hw2Impl
    have hwu : w (h * A) = w h := by rw [map_mul, hA, mul_one]
    rw [hwu] at e4
    have hrestImpl : w (4 * c 3 ^ 2 * ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
        (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A))) ≤
        w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [map_mul, map_mul, map_pow]
      have hinImpl : w ((δ (c 3 * (h * A)) - c 3 * δ (h * A) - h * A * δ (c 3)) * D h -
          (δ (c 3 * h) - c 3 * δ h - h * δ (c 3)) * D (h * A)) ≤
          w 2 * (w (c 3) * w h) * maxWronskianRatio D w c := by
        apply Valuation.map_sub_le
        · rw [map_mul]; exact mul_le_mul' e4 hT
        · rw [map_mul]; exact mul_le_mul' e5 hTuImpl
      calc w 4 * w (c 3) ^ 2 * _ ≤ 1 * w (c 3) ^ 2 * (1 * (w (c 3) * w h) * maxWronskianRatio D w c) :=
            mul_le_mul' (mul_le_mul' hOneBound_37 le_rfl) (le_trans hinImpl
              (mul_le_mul' (mul_le_mul' hw2Impl le_rfl) le_rfl))
        _ = w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
            rw [one_mul, one_mul, show w (c 3) ^ 3 = w (c 3) ^ 2 * w (c 3) from pow_succ _ 2]
            ac_rfl
    have hallImpl : w (c 3 ^ 3 * (4 * (δ (h * A) * D h - δ h * D (h * A)))) ≤
        w (c 3) ^ 3 * (w h * maxWronskianRatio D w c) := by
      rw [hPowIdentity_550]
      exact Valuation.map_sub_le _ (by rw [Valuation.map_neg]; exact hmi) hrestImpl
    rw [map_mul, map_pow] at hallImpl
    exact (mul_le_mul_iff_right₀ (zero_lt_iff.mpr (pow_ne_zero 3 hN))).mp hallImpl
  have hbound := powBoundInProof_960 D w δ hap h2 memComplSingletonIff ((arithmeticAllDegreesForm K F w δ h2 hap).2) h A hAevalDistinct_3 hA tailInProof_5
    (maxWronskianRatio D w c) hT hY
  rw [← symbolInProof_6, hDetFinThree_27, one_mul] at hbound
  exact hbound

lemma maxBound_132 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F)
    (ζ : F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (hn : maxCoordinateValuation w a ≠ 0) (q : Fin 3 × Bool) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  obtain ⟨i, s⟩ := q
  have hCardBound_12 : maxScaledMinorRatio D w δ (subMemSubmodule a ζ (i, s)) = maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a) := by
    cases s
    · simp only [subMemSubmodule, resultantIffRoots, Bool.false_eq_true, ite_false]
    · simp only [subMemSubmodule, resultantIffRoots, ite_true]
      exact unfoldLeAntisymmEq_56 w δ _
  rw [hCardBound_12]
  fin_cases i
  · exact le_max_left _ _
  · rw [show ((⟨1, by decide⟩ : Fin 3)) = 1 from rfl, finCasesMatrixEq_5 D w δ a ζ]
    exact le_max_left _ _
  · exact maxBound_56 D w δ a ζ h2 hap hζ hD (mulLeOne_25 K F w δ ζ arithmeticAllDegreesForm h2 hap hζ) hn

lemma powLeMax_53 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c) (hr : ToMultisetCondition D w δ c)
    (hem : ¬ firstPairValuationRatio w c < 1) :
    w (equivPermLam_2 D δ c) ^ 2 ≤ max (max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c)) (maxWronskianRatio D w c ^ 4) := by
  have heightLeFinrank := unfoldIfNegEq_3 D w δ c hs hr hem
  have hradImpl := hr
  unfold ToMultisetCondition at hradImpl
  rw [if_neg hem] at hradImpl
  obtain ⟨_, hnb, _, hjm⟩ := hradImpl
  have hmn : scaledMinorValuationRatio D w δ c 2 < maxWronskianRatio D w c := lt_of_le_of_lt (leSupMemUnivLe_7 w δ c 2) hjm
  have hE := powBoundInProof_1466 K F D w δ c arithmeticAllDegreesForm h2 hap hs heightLeFinrank hnb hmn
  calc w (equivPermLam_2 D δ c) ^ 2 ≤ (maxWronskianRatio D w c ^ 2) ^ 2 := pow_le_pow_left' hE 2
    _ = maxWronskianRatio D w c ^ 4 := by rw [← pow_mul]
    _ ≤ _ := le_max_right _ _

end MaxLeftCommMap'MonoTheory


theorem algebraMapIdentity_202 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (detFinThree_13 : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (hn : ¬ eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have h8Impl : (8 : F) ≠ 0 := by
    have e : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
    rw [e, Ne, map_eq_zero_iff _ (algebraMap K F).injective]; norm_num
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have hs : SubMatrixRelEqCases D c := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ _ hs.ne
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) = maxNonnegative_3 D (S.w d) (S.δ d) c :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp detFinThree_13)
  have hPowIdentity_132 := hInsertNotMem
  unfold ToMultisetCondition at hPowIdentity_132
  rw [if_neg detFinThree_13] at hPowIdentity_132
  obtain ⟨hDetFinThree_47, hPowIdentity_156, hSymbol_6, hDetFinThree_46⟩ := hPowIdentity_132
  have hE0 : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    have hAlgebraMapIdentity_89 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q') < 1 := xLtY_7 (by
      rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hq')
    exact absurd (nonnegativeBound_16 (S.w d) a _ hζ h8Impl (valueNeZero_157 _ a ha.ne) q q' hs hLeAntisymmIdentity_6 hDetFinThree_47 hAlgebraMapIdentity_89)
      (not_le.mpr hSymbol_6)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound c = 1 := by
    refine le_antisymm (oneBound_480 _ _) (not_lt.mp fun h => ?_)
    have := withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne h
    rw [← mapDivMaxIdentityEq _ _ H, hLeAntisymmIdentity_6] at this; exact lt_irrefl _ this
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound c = 1 := by
    refine le_antisymm (not_lt.mp fun h => ?_) (not_lt.mp hn)
    have h1 := withZeroRecZeroCoeLt inrMapOne (supNonnegative _ hZImpl _) h
    have h3 := monotoneInProof_35 hPowIdentity_156.le
    rw [mapDivMapPowEq_4 _ _ H] at h3
    exact absurd h3 (not_le.mpr h1)
  have h4 : S.finsuppStrictBound 4 ≤ 1 := by
    have e4 : (4 : F) = 2 * 2 := by norm_num
    rw [e4, map_mul]; exact mul_le_one' h2.le h2.le
  have hPosDefEqSelfOfNhds : weightedWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound c ^ 4 := by
    unfold weightedWronskianRatio
    rw [hNbNonneg, hEmNeZero]
    simp only [one_pow, mul_one, max_eq_left h4, div_one]
  have hep := oneIdentityFinCasesEq (D := D) S.finsuppStrictBound a _ hζ hD q
  have hByIdentity_590 : L (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≤ L (maxWronskianRatio D S.finsuppStrictBound a) := by
    have e1 := MaxLeftCommMap'MonoTheory.maxBound_132 K F D S.finsuppStrictBound S.δ0 a _ arithmeticAllDegreesForm h2 S.subgroupEquivIdentity hζ hD hnA q
    have e2 := maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c hnc
    have e3Impl : L (maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) c) ≤ L (maxWronskianRatio D S.finsuppStrictBound c) := by
      rw [← supIdentityEq _ _ H, ← mapDivMapPowEq _ _ H]; exact monotoneInProof_35 hDetFinThree_46.le
    rw [hep] at e2 e3Impl
    have hPowEqOnePow : S.finsuppStrictBound 8 ≤ 1 := (oneStrictBound_43 _ h2).le
    refine le_trans (monotoneInProof_35 e1) ?_
    rw [maxIdentity_118]; refine max_le ?_ le_rfl
    refine le_trans (monotoneInProof_35 e2) ?_
    rw [maxIdentity_118]; exact max_le e3Impl (monotoneInProof_35 (mul_le_of_le_one_left zero_le hPowEqOnePow))
  have hmapSpan := MaxLeftCommMap'MonoTheory.powLeMax_53 K F D (S.w d) (S.δ d) c arithmeticAllDegreesForm h2InProof_3 (S.ap d) hs hInsertNotMem detFinThree_13
  have hMap_7 : L (maxWronskianRatio D (S.w d) c ^ 4) = L (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    rw [map_pow, mapDivMapPowEq _ _ H, hep]
  have hB : L (weightedWronskianRatio D (S.w d) c) = L (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    rw [mapDivMapMulEq _ _ H, hPosDefEqSelfOfNhds, map_pow, hep]
  have hA : L ((pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2) ≤ L (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    have e := monotoneInProof_35 hSymbol_6.le
    rw [nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, hep] at e
    rw [map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, hep]
    calc (L (pairedWronskianRatio D S.finsuppStrictBound c) * L (maxWronskianRatio D S.finsuppStrictBound a)) ^ 2 ≤ (L (maxWronskianRatio D S.finsuppStrictBound a) * L (maxWronskianRatio D S.finsuppStrictBound a)) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left e _) 2
      _ = L (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by rw [← sq, ← pow_mul]
  have hC : L (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2) ≤ L (maxWronskianRatio D S.finsuppStrictBound a) ^ 4 := by
    refine le_trans (monotoneInProof_35 hmapSpan) ?_
    rw [maxIdentity_118, maxIdentity_118, hB, hMap_7]
    exact max_le (max_le hA le_rfl) le_rfl
  rw [hxd]
  unfold xi2
  rw [dif_neg hR0Impl, dif_neg hE0]
  apply withZeroRecZeroCoeEq_3
  rw [map_pow, maxIdentity_118, max_eq_left hByIdentity_590]
  unfold maxNonnegative_3
  rw [if_pos (by rw [hLeAntisymmIdentity_6, one_pow]; exact hPowIdentity_156), maxIdentity_118, maxIdentity_118, hB]
  exact le_antisymm (max_le (max_le hA le_rfl) hC) (le_trans (le_max_right _ _) (le_max_left _ _))

lemma valueEqZero_868 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    δ 0 = 0 := by
  have := hap.mul 0 0
  simpa using this

lemma oneMulMapOneLe_3 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) :
    w (δ 1) ≤ w 2 := by
  have := hap.mul 1 1
  simp only [one_mul, map_one, mul_one, Nat.cast_ofNat] at this
  rwa [show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at this

lemma addNegCancelValuationLe_4 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) : w (δ (-1)) ≤ w 2 := by
  have h := hap.add 1 (-1)
  simp only [add_neg_cancel, valueEqZero_868 w δ hap, Valuation.map_neg, map_one, max_self,
    mul_one, Nat.cast_ofNat] at h
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (oneMulMapOneLe_3 w δ hap))
  rw [Valuation.map_neg]; exact h

lemma addLeMax_20 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g h : F) : w (δ (g - h) - δ g + δ h) ≤ w 2 * max (w g) (w h) := by
  have h1 := hap.add g (-h)
  have h2 := hap.mul (-1) h
  rw [Valuation.map_neg, Nat.cast_ofNat] at h1
  rw [Valuation.map_neg, map_one, one_mul, Nat.cast_ofNat, show (-1 : F) * h = -h by ring] at h2
  have e : δ (g - h) - δ g + δ h = (δ (g + -h) - δ g - δ (-h)) +
      ((δ (-h) - -1 * δ h - h * δ (-1)) + h * δ (-1)) := by rw [← sub_eq_add_neg]; ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le h1 ?_)
  refine le_trans (Valuation.map_add _ _ _) (max_le (le_trans h2 ?_) ?_)
  · exact mul_le_mul_right (le_max_right _ _) _
  · rw [map_mul, mul_comm]
    exact mul_le_mul' (addNegCancelValuationLe_4 w δ hap) (le_max_right _ _)

lemma powBoundInProof_965 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (x : F) (n : ℕ) : w (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) ≤ w 2 * w x ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := hap.mul x (x ^ (n + 1))
    simp only [Nat.cast_ofNat, map_pow] at hm
    have e : δ (x ^ (n + 1 + 1)) - ((((n + 1 : ℕ) : F)) + 1) * x ^ (n + 1) * δ x =
        (δ (x * x ^ (n + 1)) - x * δ (x ^ (n + 1)) - x ^ (n + 1) * δ x) +
        x * (δ (x ^ (n + 1)) - ((n : F) + 1) * x ^ n * δ x) := by
      rw [← pow_succ']; push_cast; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · refine le_trans hm (le_of_eq ?_); rw [pow_succ' (w x) (n + 1)]
    · rw [map_mul]
      calc w x * _ ≤ w x * (w 2 * w x ^ (n + 1)) := mul_le_mul_right ih _
        _ = _ := by rw [pow_succ' (w x) (n + 1)]; exact mul_left_comm _ _ _

lemma mulLeOne_24 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (ζ : F) (hζ : ζ ^ 8 = -1) (memComplSingletonIff : w 2 ≠ 0) : w 4 * w (δ ζ) ≤ 1 := by
  have hp := powBoundInProof_965 w δ hap ζ 7
  rw [show (7 + 1 : ℕ) = 8 from rfl, hζ, oneIdentity_122 w ζ hζ, one_pow, mul_one] at hp
  have h8Impl : w (8 * ζ ^ 7 * δ ζ) ≤ w 2 := by
    have e : 8 * ζ ^ 7 * δ ζ = δ (-1) - (δ (-1) - ((7 : ℕ) + 1 : F) * ζ ^ 7 * δ ζ) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _) (max_le (addNegCancelValuationLe_4 w δ hap) hp)
  rw [map_mul, map_mul, map_pow, oneIdentity_122 w ζ hζ, one_pow, mul_one, mulIdentity_213] at h8Impl
  have : w 2 * (w 4 * w (δ ζ)) ≤ w 2 * 1 := by
    rw [mul_one]
    calc w 2 * (w 4 * w (δ ζ)) = w 4 * w 2 * w (δ ζ) := by rw [mul_comm (w 4) (w 2), mul_assoc]
      _ ≤ _ := h8Impl
  exact le_of_mul_le_mul_left this (zero_lt_iff.mpr memComplSingletonIff)

lemma powLeMul_74 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (u v : F) (hvImpl : v ≠ 0) :
    w (δ (u / v) - (v * δ u - u * δ v) / v ^ 2) ≤ w 2 * w (u / v) := by
  have hm := hap.mul (u / v) v
  rw [Nat.cast_ofNat, div_mul_cancel₀ u hvImpl] at hm
  generalize δ (u / v) = t at hm ⊢
  have e : t - (v * δ u - u * δ v) / v ^ 2 = -(δ u - u / v * δ v - v * t) / v := by
    field_simp; ring
  rw [e, map_div₀, Valuation.map_neg,
    div_le_iff₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff w).mpr hvImpl))]
  refine le_trans hm (le_of_eq ?_)
  rw [mul_assoc]

lemma powBoundInProof_1012 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (c : Fin 4 → F) (hN : maxCoordinateValuation w c ≠ 0) (hu : ∀ i, w (c i) = maxCoordinateValuation w c)
    (i j k : Fin 4) : w (coordinateWronskian D c i j / c k ^ 2) ≤ maxWronskianRatio D w c := by
  rw [map_div₀, map_pow, hu, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
  exact powBoundInProof_53 w c hN i j

lemma maxBound_72 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (memComplSingletonIff : w 2 ≠ 0)
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hu : ∀ i, w (c i) = maxCoordinateValuation w c) :
    w (equivPermLam_2 D δ c) ≤ maxWronskianRatio D w c * max (scaledMinorValuationRatio D w δ c 2) (maxWronskianRatio D w c) := by
  have hNeInProof := hs.ne
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hNeInProof
  have hbe : eighthPowerDifference c ≠ 0 := sub_ne_zero.mpr hs.off.1
  have h0 := hNeInProof 0
  have h1 := hNeInProof 1
  have h3 := hNeInProof 3
  have two : (2 : F) ≠ 0 := fun h => memComplSingletonIff (by rw [h, map_zero])
  have hG : eighthPowerDifference c / c 3 ^ 8 = (c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8 := by
    rw [eighthPowerDifference]; field_simp
  have hDy : D (c 1 / c 3) = coordinateWronskian D c 3 1 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [coordinateWronskian, smul_eq_mul]; field_simp
  have hDx : D (c 0 / c 3) = coordinateWronskian D c 3 0 / c 3 ^ 2 := by
    rw [Derivation.leibniz_div]; simp only [coordinateWronskian, smul_eq_mul]; field_simp
  have hcompG : D (eighthPowerDifference c / c 3 ^ 8) =
      8 * (c 0 / c 3) ^ 7 * D (c 0 / c 3) - 8 * (c 1 / c 3) ^ 7 * D (c 1 / c 3) := by
    rw [hG, map_sub, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have hE : equivPermLam_2 D δ c = lam D c * c 3 ^ 5 / (2 * c 1 ^ 5) *
      (δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) := by
    unfold equivPermLam_2 symbol
    generalize δ (eighthPowerDifference c / c 3 ^ 8) = instLogDetMax
    generalize D (eighthPowerDifference c / c 3 ^ 8) = SubalgebraFinrankCondition
    generalize δ (c 1 / c 3) = valueEqZero_14
    generalize D (c 1 / c 3) = algebraMapIdentity_8
    field_simp
    try ring
  have wxImpl : w (c 0 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have wyImpl : w (c 1 / c 3) = 1 := by rw [map_div₀, hu, hu, div_self hN]
  have hE1 : w (δ (eighthPowerDifference c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
      8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) ≤ w 2 := by
    rw [hG]
    have p1 := powBoundInProof_965 w δ hap (c 0 / c 3) 7
    have p2 := powBoundInProof_965 w δ hap (c 1 / c 3) 7
    have s := addLeMax_20 w δ hap ((c 0 / c 3) ^ 8) ((c 1 / c 3) ^ 8)
    rw [show (7 + 1 : ℕ) = 8 from rfl, wxImpl, one_pow, mul_one] at p1
    rw [show (7 + 1 : ℕ) = 8 from rfl, wyImpl, one_pow, mul_one] at p2
    rw [map_pow, map_pow, wxImpl, wyImpl, one_pow, max_self, mul_one] at s
    have e : δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) =
        (δ ((c 0 / c 3) ^ 8 - (c 1 / c 3) ^ 8) - δ ((c 0 / c 3) ^ 8) + δ ((c 1 / c 3) ^ 8)) +
        (δ ((c 0 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 0 / c 3) ^ 7 * δ (c 0 / c 3)) -
        (δ ((c 1 / c 3) ^ 8) - (((7 : ℕ) : F) + 1) * (c 1 / c 3) ^ 7 * δ (c 1 / c 3)) := by
      push_cast; ring
    rw [e]
    exact le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le s p1)) p2)
  have hE2Impl := powLeMul_74 w δ hap (c 0) (c 3) h3
  have hMap_3 := powLeMul_74 w δ hap (c 1) (c 3) h3
  rw [wxImpl, mul_one] at hE2Impl
  rw [wyImpl, mul_one] at hMap_3
  have hQ : δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8) =
      (δ (eighthPowerDifference c / c 3 ^ 8) - (8 * (c 0 / c 3) ^ 7 * δ (c 0 / c 3) -
        8 * (c 1 / c 3) ^ 7 * δ (c 1 / c 3))) * (coordinateWronskian D c 3 1 / c 3 ^ 2) +
      8 * (c 0 / c 3) ^ 7 *
        ((δ (c 0 / c 3) - (c 3 * δ (c 0) - c 0 * δ (c 3)) / c 3 ^ 2) * (coordinateWronskian D c 3 1 / c 3 ^ 2) -
         (δ (c 1 / c 3) - (c 3 * δ (c 1) - c 1 * δ (c 3)) / c 3 ^ 2) * (coordinateWronskian D c 3 0 / c 3 ^ 2)) -
      2 * (c 0 / c 3) ^ 7 * scaledDifferentialMinor D δ c 2 / c 3 ^ 3 := by
    rw [hcompG, hDx, hDy]
    unfold scaledDifferentialMinor
    rw [addIdentity_717]
    simp only [Function.comp, coordinateWronskian]
    generalize δ (eighthPowerDifference c / c 3 ^ 8) = instLogDetMax
    generalize δ (c 0 / c 3) = derivationRatFunc_2
    generalize δ (c 1 / c 3) = valueEqZero_14
    field_simp
    ring
  have hPowBoundIdentity_31 := powBoundInProof_1012 (D := D) w c hN hu 3 1 3
  have hPowBoundIdentity_29 := powBoundInProof_1012 (D := D) w c hN hu 3 0 3
  have h8Impl : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  set M := max (scaledMinorValuationRatio D w δ c 2) (maxWronskianRatio D w c) with hM
  have hMaxEqBy_22 : maxWronskianRatio D w c ≤ M := le_max_right _ _
  have hQb : w (δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) ≤
      w 2 * M := by
    rw [hQ]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
      (max_le ?_ ?_)) ?_)
    · rw [map_mul]; exact mul_le_mul' hE1 (le_trans hPowBoundIdentity_31 hMaxEqBy_22)
    · rw [map_mul, map_mul, map_pow, wxImpl, one_pow, mul_one]
      refine le_trans (mul_le_of_le_one_left zero_le h8Impl) ?_
      refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ ?_)
      · rw [map_mul]; exact mul_le_mul' hE2Impl (le_trans hPowBoundIdentity_31 hMaxEqBy_22)
      · rw [map_mul]; exact mul_le_mul' hMap_3 (le_trans hPowBoundIdentity_29 hMaxEqBy_22)
    · rw [map_div₀, map_mul, map_mul, map_pow, wxImpl, one_pow, mul_one, map_pow, hu, mul_div_assoc]
      exact mul_le_mul_right (le_max_left _ _) _
  rw [hE, map_mul, map_div₀, map_mul, map_mul, map_pow, map_pow, hu, hu,
    mul_comm (w 2), div_mul_eq_div_div, mul_div_cancel_right₀ _ (pow_ne_zero _ hN),
    div_mul_eq_mul_div, mul_div_assoc]
  have hlam : w (lam D c) ≤ maxWronskianRatio D w c := by
    unfold lam
    rw [map_div₀, map_mul, hu, hu, div_le_iff₀ (zero_lt_iff.mpr (mul_ne_zero hN hN)), ← sq]
    exact powBoundInProof_53 w c hN 3 1
  have hq : w (δ (eighthPowerDifference c / c 3 ^ 8) * D (c 1 / c 3) - δ (c 1 / c 3) * D (eighthPowerDifference c / c 3 ^ 8)) / w 2
      ≤ M := by
    rw [div_le_iff₀ (zero_lt_iff.mpr memComplSingletonIff), mul_comm M]; exact hQb
  exact mul_le_mul' hlam hq

lemma mapMulOneMulEq_2 {F : Type} [Field F] (w : Valuation F Γ) (X Y u : F) (hu : w u = 1)
    (h : X = u * Y) : w X = w Y := by
  rw [h, map_mul, hu, one_mul]

lemma mulIdentity_1223 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hDt : ∀ i, D (t i) = 0)
    (hb : ∀ i, b i = t i * a (π i)) (i j : Fin 4) :
    coordinateWronskian D b i j = t i * t j * coordinateWronskian D a (π i) (π j) := by
  simp only [coordinateWronskian, hb, Derivation.leibniz, hDt, smul_eq_mul, mul_zero, add_zero]
  ring

lemma mulIdentityMapMulEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a b t : Fin 4 → F) (π : Fin 4 → Fin 4) (hπ : ∀ i, π (π i) = i)
    (hDt : ∀ i, D (t i) = 0) (hwt : ∀ i, w (t i) = 1) (hb : ∀ i, b i = t i * a (π i))
    (hn : maxCoordinateValuation w b = maxCoordinateValuation w a) : maxWronskianRatio D w b = maxWronskianRatio D w a := by
  have hw : ∀ i j, w (coordinateWronskian D b i j) = w (coordinateWronskian D a (π i) (π j)) := by
    intro i j
    rw [mulIdentity_1223 a b t π hDt hb, map_mul, map_mul, hwt, hwt, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hw]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have : w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D b (π q.1) (π q.2)) := by rw [hw, hπ, hπ]
      rw [this]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D b q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))

lemma mulIdentity_1130 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (a : Fin 4 → F) (i : Fin 3) :
    ∃ (t : Fin 4 → F) (π : Fin 4 → Fin 4), (∀ j, π (π j) = j) ∧ (∀ j, D (t j) = 0) ∧
      (∀ j, w (t j) = 1) ∧ ∀ j, evalEqZero_3 ζ i a j = t j * a (π j) := by
  have h1 := oneIdentity_122 w ζ hζ
  fin_cases i
  · refine ⟨![1, 1, 1, 1], ![0, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [evalEqZero_3]
  · refine ⟨![1, 1, 1, 1], ![0, 2, 1, 3], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [evalEqZero_3]
  · refine ⟨![1, ζ, 1, ζ], ![0, 3, 2, 1], ?_, ?_, ?_, ?_⟩ <;> intro j <;> fin_cases j <;>
      simp [evalEqZero_3, hD, h1]

lemma mulIdentityEq_6 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have hf : maxWronskianRatio D w (evalEqZero_3 ζ q.1 a) = maxWronskianRatio D w a := by
    obtain ⟨t, π, hπ, hDt, hwt, hb⟩ := mulIdentity_1130 D w ζ hζ hD a q.1
    refine mulIdentityMapMulEq_3 w a _ t π hπ hDt hwt hb ?_
    have := oneIdentityMaxIdentityEq w a ζ hζ (q.1, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  obtain ⟨i, s⟩ := q
  cases s
  · simpa [subMemSubmodule, resultantIffRoots] using hf
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]; rw [unfoldLeAntisymmEq_2]; exact hf

lemma addIdentity_710 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a e f : Fin 4 → F) (k : Fin 4) :
    deletedCoordinateMinor D a (fun j => e j + f j) k = deletedCoordinateMinor D a e k + deletedCoordinateMinor D a f k := by
  rw [succAboveIdentity_3, succAboveIdentity_3, succAboveIdentity_3]; ring

lemma mulBoundInProof_369 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h8Impl : w 8 ≤ 1) (t x : F) (hwt : w t = 1) (ht : w 4 * w (δ t) ≤ 1) :
    w (4 * (δ (t * x) - t * δ x)) ≤ w x := by
  have hm := hap.mul t x
  rw [Nat.cast_ofNat, hwt, one_mul] at hm
  have e : 4 * (δ (t * x) - t * δ x) = 4 * (δ (t * x) - t * δ x - x * δ t) + 4 * δ t * x := by ring
  rw [e]
  refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
  · rw [map_mul]
    calc w 4 * _ ≤ w 4 * (w 2 * w x) := mul_le_mul_right hm _
      _ = w 8 * w x := by rw [mulIdentity_213, mul_assoc]
      _ ≤ w x := mul_le_of_le_one_left zero_le h8Impl
  · rw [map_mul, map_mul]; exact mul_le_of_le_one_left zero_le ht

lemma maxBound_176 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (a b e' : Fin 4 → F) (k k' : Fin 4) (hN : maxCoordinateValuation w b ≠ 0)
    (hnA : maxCoordinateValuation w b = maxCoordinateValuation w a) (hep : maxWronskianRatio D w b = maxWronskianRatio D w a)
    (hminImpl : w (deletedCoordinateMinor D b e' k) = w (deletedCoordinateMinor D a (δ ∘ a) k'))
    (hErrBound : ∀ j, w (4 * (δ (b j) - e' j)) ≤ maxCoordinateValuation w b) :
    scaledMinorValuationRatio D w δ a k' ≤ max (scaledMinorValuationRatio D w δ b k) (maxWronskianRatio D w a) := by
  have e1 : scaledDifferentialMinor D δ b k = 4 * deletedCoordinateMinor D b e' k + 4 * deletedCoordinateMinor D b (fun j => δ (b j) - e' j) k := by
    unfold scaledDifferentialMinor
    rw [← mul_add, ← addIdentity_710]
    congr 2
    funext j
    simp
  have hb : w (4 * deletedCoordinateMinor D b (fun j => δ (b j) - e' j) k) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
    rw [succAboveIdentity_3]
    have t : ∀ i j l, w (4 * (δ (b i) - e' i) * coordinateWronskian D b j l) ≤ maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by
      intro i j l
      rw [map_mul]
      calc _ ≤ maxCoordinateValuation w b * (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 2) := mul_le_mul' (hErrBound i) (powBoundInProof_53 w b hN j l)
        _ = maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3 := by rw [pow_succ' _ 2]; exact mul_left_comm _ _ _
    have e : ∀ (u v s : F) (P Q R : F), 4 * (u * P - v * Q + s * R) =
        4 * u * P - 4 * v * Q + 4 * s * R := by intros; ring
    rw [e]
    exact Valuation.map_add_le _ (Valuation.map_sub_le _ (t _ _ _) (t _ _ _)) (t _ _ _)
  have ha : w (scaledDifferentialMinor D δ a k') ≤ max (w (scaledDifferentialMinor D δ b k)) (maxWronskianRatio D w b * maxCoordinateValuation w b ^ 3) := by
    have e2 : scaledDifferentialMinor D δ a k' = 4 * (deletedCoordinateMinor D a (δ ∘ a) k') := rfl
    have e3Impl : w (scaledDifferentialMinor D δ a k') = w (scaledDifferentialMinor D δ b k - 4 * deletedCoordinateMinor D b (fun j => δ (b j) - e' j) k) := by
      rw [e1, add_sub_cancel_right, e2, map_mul, map_mul, hminImpl]
    rw [e3Impl]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hb)
  unfold scaledMinorValuationRatio
  rw [← hnA, ← hep]
  exact maxBound_89 (pow_ne_zero _ hN) ha

lemma maxBound_83 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h8Impl : w 8 ≤ 1) (a b t : Fin 4 → F)
    (π : Fin 4 → Fin 4) (hb : ∀ j, b j = t j * a (π j)) (hwt : ∀ j, w (t j) = 1)
    (hOneIdentity_18 : ∀ j, w 4 * w (δ (t j)) ≤ 1) (hN : maxCoordinateValuation w b ≠ 0) (hnA : maxCoordinateValuation w b = maxCoordinateValuation w a)
    (hep : maxWronskianRatio D w b = maxWronskianRatio D w a)
    (hminImpl : ∀ k, w (deletedCoordinateMinor D b (fun j => t j * δ (a (π j))) (π k)) = w (deletedCoordinateMinor D a (δ ∘ a) k)) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ b) (maxWronskianRatio D w a) := by
  refine Finset.sup_le fun k _ => le_trans (maxBound_176 w δ a b _ (π k) k hN hnA hep
    (hminImpl k) ?_) (max_le_max (leSupMemUnivLe_7 w δ b _) le_rfl)
  intro j
  rw [hb j]
  refine le_trans (mulBoundInProof_369 w δ hap h8Impl (t j) (a (π j)) (hwt j) (hOneIdentity_18 j)) ?_
  rw [hnA]; exact leSupMemUnivLe w a _

lemma maxBound_147 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 ≤ 1) (memComplSingletonIff : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hN : maxCoordinateValuation w a ≠ 0)
    (q : Fin 3 × Bool) : maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  have h1 := oneIdentity_122 w ζ hζ
  have h8Impl : w (8 : F) ≤ 1 := by
    rw [show (8 : F) = 2 ^ 3 by norm_num, map_pow]; exact pow_le_one₀ zero_le h2
  have hδ1 : w 4 * w (δ 1) ≤ 1 :=
    le_trans (mul_le_mul_right (oneMulMapOneLe_3 w δ hap) _) (by rw [← mulIdentity_213]; exact h8Impl)
  have detFinThree_18 := mulLeOne_24 w δ hap ζ hζ memComplSingletonIff
  obtain ⟨i, s⟩ := q
  have hnA : maxCoordinateValuation w (evalEqZero_3 ζ i a) = maxCoordinateValuation w a := by
    have := oneIdentityMaxIdentityEq w a ζ hζ (i, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hep : maxWronskianRatio D w (evalEqZero_3 ζ i a) = maxWronskianRatio D w a := by
    have := mulIdentityEq_6 (D := D) w a ζ hζ hD (i, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hN' : maxCoordinateValuation w (evalEqZero_3 ζ i a) ≠ 0 := by rw [hnA]; exact hN
  have hf : maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a)) (maxWronskianRatio D w a) := by
    fin_cases i
    · exact le_max_left _ _
    · refine maxBound_83 w δ hap h8Impl a _ ![1, 1, 1, 1] ![0, 2, 1, 3] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [evalEqZero_3]
      · intro j; fin_cases j <;> simp
      · intro j; fin_cases j <;> simpa using hδ1
      · intro k
        fin_cases k
        all_goals
        first
        | (apply mapMulOneMulEq_2 w _ _ (1) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (-1) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (-ζ) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [minor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
    · refine maxBound_83 w δ hap h8Impl a _ ![1, ζ, 1, ζ] ![0, 3, 2, 1] ?_ ?_ ?_ hN' hnA hep ?_
      · intro j; fin_cases j <;> simp [evalEqZero_3]
      · intro j; fin_cases j <;> simp [h1]
      · intro j; fin_cases j <;> simpa using (by assumption : _)
      · intro k
        fin_cases k
        all_goals
        first
        | (apply mapMulOneMulEq_2 w _ _ (1) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (-1) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (ζ) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (-ζ) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (ζ ^ 2) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
        | (apply mapMulOneMulEq_2 w _ _ (-ζ ^ 2) (by simp [h1])
           simp [deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, evalEqZero_3, hD, Derivation.leibniz] <;> ring1)
  cases s
  · simpa [subMemSubmodule, resultantIffRoots] using hf
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]; rw [unfoldLeAntisymmEq_56]; exact hf

lemma xEqY_75 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h1 | h1 | h1
  · exact absurd h (ne_of_lt (withZeroRecZeroCoeLt hx hy h1))
  · exact h1
  · exact absurd h.symm (ne_of_lt (withZeroRecZeroCoeLt hy hx h1))

lemma unfoldEquivPermEq {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F)
    (hN : maxCoordinateValuation w b ≠ 0) (he : firstPairValuationRatio w b = 1) (hn : eighthPowerGapRatio w b < 1) :
    w (b 0) = maxCoordinateValuation w b ∧ w (b 1) = maxCoordinateValuation w b := by
  unfold firstPairValuationRatio at he
  unfold eighthPowerGapRatio eighthPowerDifference at hn
  rw [div_eq_one_iff_eq hN] at he
  rw [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))] at hn
  rcases lt_trichotomy (w (b 0)) (w (b 1)) with h | h | h
  · exfalso
    rw [max_eq_right h.le] at he
    have h8Impl : w (b 0 ^ 8) < w (b 1 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, map_pow, he] at hn
    exact lt_irrefl _ hn
  · rw [← h, max_self] at he; exact ⟨he, h ▸ he⟩
  · exfalso
    rw [max_eq_left h.le] at he
    have h8Impl : w (b 1 ^ 8) < w (b 0 ^ 8) := by
      rw [map_pow, map_pow]; exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, map_pow, he] at hn
    exact lt_irrefl _ hn

theorem algebraMapIdentity_175 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (detFinThree_13 : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (hn : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (ht : ¬ pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hValuationDistinct_34 : S.w d 2 ≠ 0 := (Valuation.ne_zero_iff _).mpr two_ne_zero
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g
    rw [Nat.cast_ofNat] at this
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact this
  have hs : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have hxd : xi2 D (S.w d) (S.δ d) a (algebraMap K F z) =
      maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a _ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  set c := subMemSubmodule a (algebraMap K F z) q with hCEqAdd
  have hNdImpl := valueNeZero_157 (S.w d) c hs.ne
  have hPowIdentity_132 := hInsertNotMem
  unfold ToMultisetCondition at hPowIdentity_132
  rw [if_neg detFinThree_13] at hPowIdentity_132
  obtain ⟨tendstoGtAtTop, r1, r2, addBound⟩ := hPowIdentity_132
  have e1 : firstPairValuationRatio (S.w d) c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp detFinThree_13)
  have u1 := unfoldEquivPermEq (S.w d) c hNdImpl e1 r1
  have primrecGtUnpair := unfoldEquivPermEq (S.w d) (existsFrameFlat c) (by rw [unfoldLeAntisymmEq]; exact hNdImpl) tendstoGtAtTop
    (by rw [unfoldEqInProof_12 _ _ hs.eq]; exact r1)
  rw [unfoldLeAntisymmEq] at primrecGtUnpair
  have hud : ∀ i, S.w d (c i) = maxCoordinateValuation (S.w d) c := by
    intro i
    fin_cases i
    · exact u1.1
    · exact u1.2
    · exact primrecGtUnpair.1
    · exact primrecGtUnpair.2
  have hu0 : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := fun i =>
    xEqY_75 (hZImpl _) (supNonnegative_2 _ hZImpl c) (by rw [← H, hud, supIdentityEq_2 _ _ H])
  have hua : ∀ i, S.finsuppStrictBound (a i) = maxCoordinateValuation S.finsuppStrictBound a := by
    obtain ⟨t, π, hπ, hDt, hwt, hb⟩ := mulIdentity_1130 D S.finsuppStrictBound _ hζ hD a q.1
    have hf : ∀ j, S.finsuppStrictBound (evalEqZero_3 (algebraMap K F z) q.1 a j) = maxCoordinateValuation S.finsuppStrictBound a := by
      rw [← oneIdentityMaxIdentityEq S.finsuppStrictBound a _ hζ q]
      obtain ⟨i', s⟩ := q
      cases s
      · intro j; exact hu0 j
      · intro j
        have := hu0 (σ j)
        simp only [hCEqAdd, subMemSubmodule, resultantIffRoots, ite_true, finCasesEq_10, iIdentity_6] at this
        exact this
    intro i
    have := hf (π i)
    rwa [hb, hπ, map_mul, hwt, one_mul] at this
  have hDetFinThree_38 := valueNeZero_157 S.finsuppStrictBound a ha.ne
  have hE0 : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q') < 1 := by
    rintro ⟨q', hq'⟩
    rw [iffOneIdentityUnfold S.finsuppStrictBound a _ hζ hDetFinThree_38] at hq'
    exact lt_irrefl _ (hua _ ▸ hq'.1)
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z) = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2
    rw [dif_neg hR0Impl, dif_neg hE0]
  have hZeroLtIffIdentity_12 : maxWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound a := mulIdentityEq_6 S.finsuppStrictBound a _ hζ hD q
  have hDetFinThree_42 : maxWronskianRatio D (S.w d) c = maxWronskianRatio D (S.w d) a := mulIdentityEq_6 (S.w d) a _ hζ hD q
  have hDetFinThree_17 : L (maxWronskianRatio D (S.w d) c) = L (maxWronskianRatio D S.finsuppStrictBound a) := by rw [mapDivMapPowEq _ _ H, hZeroLtIffIdentity_12]
  have hNonnegativeEqBy_10 : L (pairedWronskianRatio D (S.w d) c) = L (maxWronskianRatio D S.finsuppStrictBound a) := by
    apply le_antisymm
    · rw [← hDetFinThree_17]; exact monotoneInProof_35 r2.le
    · rw [nonnegativeIdentity_28 _ _ H, ← hZeroLtIffIdentity_12]; exact monotoneInProof_35 (not_lt.mp ht)
  have hjd : maxScaledMinorRatio D (S.w d) (S.δ d) a ≤ maxWronskianRatio D (S.w d) a := by
    refine le_trans (maxBound_147 (S.w d) (S.δ d) (S.ap d) h2InProof_3.le hValuationDistinct_34 a _ hζ hD
      (valueNeZero_157 _ a ha.ne) q) (max_le ?_ le_rfl)
    rw [← hDetFinThree_42]; exact addBound.le
  have hByIdentity_394 : L (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ≤ L (maxWronskianRatio D S.finsuppStrictBound a) := by
    have e := maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' a hDetFinThree_38
    have h8Impl : S.finsuppStrictBound 8 ≤ 1 := (oneStrictBound_43 S.finsuppStrictBound h2).le
    refine le_trans (monotoneInProof_35 e) ?_
    rw [maxIdentity_118]
    refine max_le ?_ (monotoneInProof_35 (mul_le_of_le_one_left zero_le h8Impl))
    rw [← supIdentityEq _ _ H, ← mapDivMapPowEq _ _ H]
    exact monotoneInProof_35 hjd
  have hPowEqSqLe : S.w d (equivPermLam_2 D (S.δ d) c) ≤ maxWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c := by
    refine le_trans (maxBound_72 (S.w d) (S.δ d) (S.ap d) h2InProof_3.le hValuationDistinct_34 c hs hud) ?_
    exact mul_le_mul_right (max_le (le_trans (leSupMemUnivLe_7 _ _ _ 2) addBound.le) le_rfl) _
  have hzu : maxNonnegative_3 D (S.w d) (S.δ d) c ≤ maxWronskianRatio D (S.w d) c ^ 4 := by
    have e4 : maxWronskianRatio D (S.w d) c ^ 4 = (maxWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 := by
      rw [← sq, ← pow_mul]
    unfold maxNonnegative_3
    refine max_le (max_le ?_ ?_) ?_
    · rw [e4]
      exact pow_le_pow_left₀ zero_le (mul_le_mul_left r2.le _) 2
    · unfold weightedWronskianRatio
      rw [e1, one_pow, one_pow, one_mul, mul_one]
      by_cases hm0 : max (eighthPowerGapRatio (S.w d) c) (S.w d 4) = 0
      · rw [hm0, div_zero]; exact zero_le
      · rw [div_le_iff₀ (zero_lt_iff.mpr hm0)]
        refine mul_le_mul_right ?_ _
        calc eighthPowerGapRatio (S.w d) c ^ 2 = eighthPowerGapRatio (S.w d) c * eighthPowerGapRatio (S.w d) c := sq _
          _ ≤ eighthPowerGapRatio (S.w d) c * 1 := mul_le_mul_right r1.le _
          _ = eighthPowerGapRatio (S.w d) c := mul_one _
          _ ≤ _ := le_max_left _ _
    · split_ifs
      · rw [e4]; exact pow_le_pow_left₀ zero_le hPowEqSqLe 2
      · exact zero_le
  have hzlImpl : (pairedWronskianRatio D (S.w d) c * maxWronskianRatio D (S.w d) c) ^ 2 ≤ maxNonnegative_3 D (S.w d) (S.δ d) c := by
    unfold maxNonnegative_3; exact le_trans (le_max_left _ _) (le_max_left _ _)
  apply withZeroRecZeroCoeEq_3
  rw [hxd, hx0]
  apply le_antisymm
  · refine le_trans (monotoneInProof_35 hzu) ?_
    rw [map_pow, map_pow, hDetFinThree_17, maxIdentity_118, max_eq_left hByIdentity_394]
  · refine le_trans ?_ (monotoneInProof_35 hzlImpl)
    rw [map_pow, map_pow, maxIdentity_118, max_eq_left hByIdentity_394, map_mul, hNonnegativeEqBy_10, hDetFinThree_17, ← sq, ← pow_mul]

theorem primeCastOfNat {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ δ' : F → F) (φ : F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hc : ∀ g, w (δ' g - δ g - φ * D g) ≤ w 2 * w g) : IsHomogeneousSubalgebraCondition 2 w δ' := by
  have a1 := hap.add
  have a2 := hap.mul
  have a3 := hap.prime
  simp only [Nat.cast_ofNat] at a1 a2 a3
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩ <;> simp only [Nat.cast_ofNat]
  · have e : δ' (g + h) - δ' g - δ' h = (δ (g + h) - δ g - δ h) +
        ((δ' (g + h) - δ (g + h) - φ * D (g + h)) - (δ' g - δ g - φ * D g) -
          (δ' h - δ h - φ * D h)) := by rw [D.map_add]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a1 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (mul_le_mul_right (Valuation.map_add _ _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_left _ _) _)
    · exact le_trans (hc _) (mul_le_mul_right (le_max_right _ _) _)
  · have e : δ' (g * h) - g * δ' h - h * δ' g = (δ (g * h) - g * δ h - h * δ g) +
        ((δ' (g * h) - δ (g * h) - φ * D (g * h)) - g * (δ' h - δ h - φ * D h) -
          h * (δ' g - δ g - φ * D g)) := by rw [D.leibniz]; simp only [smul_eq_mul]; ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le (a2 g h) ?_)
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le ?_ ?_)) ?_)
    · exact le_trans (hc _) (le_of_eq (by rw [map_mul]))
    · rw [map_mul]
      calc w g * w (δ' h - δ h - φ * D h) ≤ w g * (w 2 * w h) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
    · rw [map_mul]
      calc w h * w (δ' g - δ g - φ * D g) ≤ w h * (w 2 * w g) := mul_le_mul_right (hc _) _
        _ = w 2 * (w g * w h) := by ac_rfl
  · have hD : D 2 = 0 := by
      have := D.map_natCast 2
      simpa using this
    have e : δ' 2 - 2 = (δ 2 - 2) + (δ' 2 - δ 2 - φ * D 2) := by rw [hD]; ring
    rw [e]
    exact le_trans (Valuation.map_add _ _ _) (max_le a3 (hc _))

theorem mulIdentity_1204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hc : ∀ i, c i ≠ 0) (i j : Fin 4) :
    coordinateWronskian D c i j = c i * c j * (D (c j) / c j - D (c i) / c i) := by
  unfold coordinateWronskian; field_simp [hc i, hc j]

theorem powIdentity_967 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (ht : pairedWronskianRatio D w c < maxWronskianRatio D w c) : w (coordinateWronskian D c 1 3) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 2 := by
  set N := maxCoordinateValuation w c with hXIdentity_2
  have hN : N ≠ 0 := valueNeZero_157 w c hs.ne
  have hN2 : 0 < N ^ 2 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := maxWronskianRatio D w c with hE
  have hE0 : 0 < E := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  set x : Fin 4 → F := fun i => D (c i) / c i with hx
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) = N ^ 2 * w (x j - x i) := by
    intro i j
    rw [mulIdentity_1204 D c hs.ne i j, map_mul, map_mul, hallImpl i, hallImpl j, sq]
  have small : ∀ i j, w (coordinateWronskian D c i j) < E * N ^ 2 → w (x j - x i) < E := by
    intro i j h
    by_contra h'
    rw [not_lt] at h'
    have := mul_le_mul_right h' (N ^ 2)
    rw [← hplImpl, mul_comm] at this
    exact absurd h (not_lt.mpr this)
  have factorialBound : ∀ i j, w (x j - x i) < E → w (coordinateWronskian D c i j) < E * N ^ 2 := by
    intro i j h
    rw [hplImpl, mul_comm E]
    exact mul_lt_mul_of_pos_left h hN2
  have hnn : max (w (coordinateWronskian D c 0 1)) (w (coordinateWronskian D c 2 3)) < E * N ^ 2 := by
    have := ht
    unfold pairedWronskianRatio at this
    rwa [div_lt_iff₀ hN2] at this
  have h01Impl := small 0 1 (lt_of_le_of_lt (le_max_left _ _) hnn)
  have h23 := small 2 3 (lt_of_le_of_lt (le_max_right _ _) hnn)
  refine le_antisymm (powBoundInProof_53 w c hN 1 3) ?_
  by_contra hValuation_2
  rw [not_le] at hValuation_2
  have h13 := small 1 3 hValuation_2
  have hy : ∀ i, w (x i - x 3) < E := by
    intro i
    fin_cases i
    · have e : x 0 - x 3 = -(x 1 - x 0) - (x 3 - x 1) := by ring
      simp only [Fin.zero_eta, Fin.isValue]
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
        (max_lt (by rw [Valuation.map_neg]; exact h01Impl) h13)
    · have e : x 1 - x 3 = -(x 3 - x 1) := by ring
      simp only [Fin.mk_one, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h13
    · have e : x 2 - x 3 = -(x 3 - x 2) := by ring
      simp only [Fin.reduceFinMk, Fin.isValue]
      rw [e, Valuation.map_neg]; exact h23
    · simp only [Fin.reduceFinMk, Fin.isValue, sub_self, map_zero]; exact hE0
  have hPowEqBy_344 : ∀ i j, w (coordinateWronskian D c i j) < E * N ^ 2 := by
    intro i j
    apply factorialBound
    have e : x j - x i = (x j - x 3) - (x i - x 3) := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hy j) (hy i))
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4 × Fin 4))
    Finset.univ_nonempty (fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
  have hOneLeMul_5 : E * N ^ 2 = w (coordinateWronskian D c p.1 p.2) := by
    rw [hE]; unfold maxWronskianRatio; rw [hp, div_mul_cancel₀ _ (pow_ne_zero _ hN)]
  exact lt_irrefl _ (hOneLeMul_5 ▸ hPowEqBy_344 p.1 p.2)

theorem equivPermEqPow_15 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) : eighthPowerDifference c / c 3 ^ 8 = (c 2 / c 3) ^ 8 - 1 := by
  have h3 := hs.ne 3
  unfold eighthPowerDifference
  field_simp
  linear_combination hs.eq

theorem oneStrictBound_111 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (z : F)
    (hz : w z ≤ 1) (h : w (z ^ 2 + 2 * z) < 1) : w z < 1 := by
  by_contra h'
  have e : w z = 1 := le_antisymm hz (not_lt.mp h')
  have h1 : w (2 * z) < w (z ^ 2) := by
    rw [map_mul, map_pow, e]; simpa using h2
  rw [Valuation.map_add_eq_of_lt_left _ h1, map_pow, e, one_pow] at h
  exact lt_irrefl _ h

theorem subLtPow {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (B : F)
    (hB : w B = 1) (h8Impl : w (B ^ 8 - 1) < 1) : w (B - 1) < 1 ∧ w (B ^ 4 - 1) < 1 := by
  have le1Impl : ∀ n : ℕ, w (B ^ n - 1) ≤ 1 := fun n =>
    le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_pow, hB, one_pow]) (by rw [map_one]))
  have s4Impl : w (B ^ 4 - 1) < 1 := oneStrictBound_111 w h2 _ (le1Impl 4) (by
    have e : (B ^ 4 - 1) ^ 2 + 2 * (B ^ 4 - 1) = B ^ 8 - 1 := by ring
    rw [e]; exact h8Impl)
  have s2 : w (B ^ 2 - 1) < 1 := oneStrictBound_111 w h2 _ (le1Impl 2) (by
    have e : (B ^ 2 - 1) ^ 2 + 2 * (B ^ 2 - 1) = B ^ 4 - 1 := by ring
    rw [e]; exact s4Impl)
  have s1 : w (B - 1) < 1 := oneStrictBound_111 w h2 _ (by simpa using le1Impl 1) (by
    have e : (B - 1) ^ 2 + 2 * (B - 1) = B ^ 2 - 1 := by ring
    rw [e]; exact s2)
  exact ⟨s1, s4Impl⟩

theorem symbolIdentity_12 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (ofMulPow_2 : (2 : F) ≠ 0) :
    equivPermLam_2 D δ c = D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
            (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4 +
      (D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
        (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
          ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4 := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  have hg : (c 2 / c 3) ^ 8 - 1 ≠ 0 := by
    rw [← equivPermEqPow_15 D c hs]
    refine div_ne_zero ?_ (pow_ne_zero _ h3)
    unfold eighthPowerDifference; exact sub_ne_zero.mpr hs.off.1
  set B := c 2 / c 3 with hBd
  set h := c 1 / c 3 with hNatDegreeEqPolynomial
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have listHeightLog : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [hNatDegreeEqPolynomial]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have hCastSuccIdentity : D (B ^ 8 - 1) = 8 * B ^ 7 * D B := by
    rw [map_sub, D.leibniz_pow, D.map_one_eq_zero]; simp only [nsmul_eq_mul, smul_eq_mul]
    push_cast; ring
  have hlam : lam D c = D h / h := by
    unfold lam coordinateWronskian
    rw [hD1, hc1]
    field_simp
    ring
  have hbe : eighthPowerDifference c = (B ^ 8 - 1) * c 3 ^ 8 := by
    rw [← equivPermEqPow_15 D c hs]; field_simp
  unfold equivPermLam_2
  rw [equivPermEqPow_15 D c hs, ← hBd, ← hNatDegreeEqPolynomial, hlam, hbe, hc1]
  unfold symbol
  rw [hCastSuccIdentity]
  clear_value B h
  generalize δ (B ^ 8 - 1) = G
  generalize δ h = detIsHomogeneous
  generalize δ B = dBImpl
  generalize D h = mkSingle
  generalize D B = basisDerivation_2
  field_simp
  ring

theorem addIdentity_1234 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) :
    scaledDifferentialMinor D δ c 0 = 4 * (δ (c 1) * coordinateWronskian D c 2 3 - δ (c 2) * coordinateWronskian D c 1 3 + δ (c 3) * coordinateWronskian D c 1 2) ∧
    scaledDifferentialMinor D δ c 1 = 4 * (δ (c 0) * coordinateWronskian D c 2 3 - δ (c 2) * coordinateWronskian D c 0 3 + δ (c 3) * coordinateWronskian D c 0 2) ∧
    scaledDifferentialMinor D δ c 2 = 4 * (δ (c 0) * coordinateWronskian D c 1 3 - δ (c 1) * coordinateWronskian D c 0 3 + δ (c 3) * coordinateWronskian D c 0 1) ∧
    scaledDifferentialMinor D δ c 3 = 4 * (δ (c 0) * coordinateWronskian D c 1 2 - δ (c 1) * coordinateWronskian D c 0 2 + δ (c 2) * coordinateWronskian D c 0 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (unfold scaledDifferentialMinor; rw [succAboveIdentity_3]; rfl)

theorem symbolEqMul_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) :
    4 * symbol D δ (c 2 / c 3) (c 1 / c 3) = scaledDifferentialMinor D δ c 0 / (c 1 * c 2 * c 3) +
      4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) := by
  have h1 := hs.ne 1
  have h2 := hs.ne 2
  have h3 := hs.ne 3
  set B := c 2 / c 3 with hBd
  set h := c 1 / c 3 with hNatDegreeEqPolynomial
  have hB0 : B ≠ 0 := div_ne_zero h2 h3
  have listHeightLog : h ≠ 0 := div_ne_zero h1 h3
  have hc1 : c 1 = h * c 3 := by rw [hNatDegreeEqPolynomial]; field_simp
  have hc2Impl : c 2 = B * c 3 := by rw [hBd]; field_simp
  have hD1 : D (c 1) = h * D (c 3) + c 3 * D h := by
    rw [hc1, D.leibniz, smul_eq_mul, smul_eq_mul]
  have hD2Impl : D (c 2) = B * D (c 3) + c 3 * D B := by
    rw [hc2Impl, D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold symbol
  rw [(addIdentity_1234 D δ c).1]
  unfold coordinateWronskian
  generalize δ (c 1) = e1 at *
  generalize δ (c 2) = e2 at *
  generalize δ (c 3) = e3Impl at *
  generalize δ h = detIsHomogeneous
  generalize δ B = dBImpl
  rw [hD1, hD2Impl]
  clear_value B h
  rw [hc1, hc2Impl]
  generalize D h = mkSingle
  generalize D B = basisDerivation_2
  generalize D (c 3) = MatrixIntermediateFieldCondition_2
  field_simp
  ring

theorem powIdentity_533 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 1 - c 1 ^ 7 * scaledDifferentialMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 2 3 := by
  rw [(addIdentity_1234 D δ c).1, (addIdentity_1234 D δ c).2.1]
  unfold coordinateWronskian
  linear_combination (4 * (D (c 2) * δ (c 3) - D (c 3) * δ (c 2))) * hX -
    (4 * (c 2 * δ (c 3) - c 3 * δ (c 2))) * hY

theorem powIdentity_868 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 2 + c 2 ^ 7 * scaledDifferentialMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 1 3 := by
  rw [(addIdentity_1234 D δ c).1, (addIdentity_1234 D δ c).2.2.1]
  unfold coordinateWronskian
  linear_combination (4 * (D (c 1) * δ (c 3) - D (c 3) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 3) - c 3 * δ (c 1))) * hY

theorem powIdentity_746 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (c : Fin 4 → F)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    c 0 ^ 7 * scaledDifferentialMinor D δ c 3 + c 3 ^ 7 * scaledDifferentialMinor D δ c 0 =
      4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)) *
        coordinateWronskian D c 1 2 := by
  rw [(addIdentity_1234 D δ c).1, (addIdentity_1234 D δ c).2.2.2]
  unfold coordinateWronskian
  linear_combination (4 * (D (c 1) * δ (c 2) - D (c 2) * δ (c 1))) * hX -
    (4 * (c 1 * δ (c 2) - c 2 * δ (c 1))) * hY

theorem mulIdentity_1215 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (i : Fin 4) :
    D (c i / c 3) / (c i / c 3) = coordinateWronskian D c 3 i / (c i * c 3) := by
  have hi := hs.ne i
  have h3 := hs.ne 3
  have e : c i = c i / c 3 * c 3 := by field_simp
  have hD : D (c i) = c i / c 3 * D (c 3) + c 3 * D (c i / c 3) := by
    conv_lhs => rw [e]
    rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  unfold coordinateWronskian
  rw [hD]
  generalize D (c i / c 3) = X
  field_simp
  ring

theorem powIdentity_608 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c)
    (hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2)))
      < maxCoordinateValuation w c ^ 8)
    (hj1 : maxScaledMinorRatio D w δ c ≤ maxWronskianRatio D w c) (hj2 : maxWronskianRatio D w c ≤ maxScaledMinorRatio D w δ c)
    (hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0)
    (hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) + c 3 ^ 7 * D (c 3) = 0) :
    w (scaledDifferentialMinor D δ c 0) = maxWronskianRatio D w c * maxCoordinateValuation w c ^ 3 := by
  set N := maxCoordinateValuation w c with hNdImpl
  have hN : N ≠ 0 := valueNeZero_157 w c hs.ne
  have hPowBound_4 : 0 < N ^ 3 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  have extInProof_21 : 0 < N ^ 7 := zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := maxWronskianRatio D w c with detFinThree_13
  have hE : 0 < E := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  have primesInProof_23 : 0 < E * N ^ 2 := mul_pos hE (zero_lt_iff.mpr (pow_ne_zero _ hN))
  set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    with hSqrtIdentity
  have aMemIntermediateField_2 : w (scaledDifferentialMinor D δ c 0) ≤ E * N ^ 3 := by
    have := le_trans (leSupMemUnivLe_7 w δ c 0) hj1
    unfold scaledMinorValuationRatio at this
    rwa [div_le_iff₀ hPowBound_4] at this
  refine le_antisymm aMemIntermediateField_2 ?_
  by_contra hlt
  rw [not_le] at hlt
  have step : ∀ (m : Fin 4) (s : F) (i j : Fin 4), w s = N ^ 7 →
      c 0 ^ 7 * scaledDifferentialMinor D δ c m + s * scaledDifferentialMinor D δ c 0 = σ * coordinateWronskian D c i j → scaledMinorValuationRatio D w δ c m < E := by
    intro m s i j hPowEqLeSelfPow_33 e
    have h0 : w (c 0 ^ 7 * scaledDifferentialMinor D δ c m) < N ^ 7 * (E * N ^ 3) := by
      have e' : c 0 ^ 7 * scaledDifferentialMinor D δ c m = σ * coordinateWronskian D c i j - s * scaledDifferentialMinor D δ c 0 := by rw [← e]; ring
      rw [e']
      refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_)
      · rw [map_mul]
        calc w σ * w (coordinateWronskian D c i j) ≤ w σ * (E * N ^ 2) := mul_le_mul_right (powBoundInProof_53 w c hN i j) _
          _ < N ^ 8 * (E * N ^ 2) := mul_lt_mul_of_pos_right hσ primesInProof_23
          _ = N ^ 7 * (E * N ^ 3) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
      · rw [map_mul, hPowEqLeSelfPow_33]; exact mul_lt_mul_of_pos_left hlt extInProof_21
    rw [map_mul, map_pow, hallImpl 0] at h0
    unfold scaledMinorValuationRatio
    rw [div_lt_iff₀ hPowBound_4]
    by_contra h'
    rw [not_lt] at h'
    exact absurd h0 (not_lt.mpr (mul_le_mul_right h' _))
  have m1 := step 1 (-(c 1 ^ 7)) 2 3 (by rw [Valuation.map_neg, map_pow, hallImpl 1])
    (by rw [← powIdentity_533 D δ c hX hY]; ring)
  have prodEqMul := step 2 (c 2 ^ 7) 1 3 (by rw [map_pow, hallImpl 2]) (powIdentity_868 D δ c hX hY)
  have maxLeMaxRightMap := step 3 (c 3 ^ 7) 1 2 (by rw [map_pow, hallImpl 3]) (powIdentity_746 D δ c hX hY)
  have m0 : scaledMinorValuationRatio D w δ c 0 < E := by
    unfold scaledMinorValuationRatio; rw [div_lt_iff₀ hPowBound_4]; exact hlt
  have : maxScaledMinorRatio D w δ c < E := by
    unfold maxScaledMinorRatio
    rw [Finset.sup_lt_iff (by simpa using hE)]
    intro k _
    fin_cases k
    · exact m0
    · exact m1
    · exact prodEqMul
    · exact maxLeMaxRightMap
  exact absurd hj2 (not_le.mpr this)

theorem powIdentity_636 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ : F → F) (c : Fin 4 → F)
    (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hs : SubMatrixRelEqCases D c)
    (hallImpl : ∀ i, w (c i) = maxCoordinateValuation w c) (hnb : eighthPowerGapRatio w c < 1) (ht : pairedWronskianRatio D w c < maxWronskianRatio D w c)
    (hj1 : maxScaledMinorRatio D w δ c ≤ maxWronskianRatio D w c) (hj2 : maxWronskianRatio D w c ≤ maxScaledMinorRatio D w δ c) :
    w (equivPermLam_2 D δ c) = maxWronskianRatio D w c ^ 2 := by
  obtain ⟨R1Impl, R2Impl⟩ := arithmeticAllDegreesForm K F w δ h2 hap
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hDetFinThree_26 : (8 : F) ≠ 0 := by
    have : algebraMap K F 8 ≠ 0 := (map_ne_zero _).mpr (by norm_num)
    rwa [map_ofNat] at this
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  set N := maxCoordinateValuation w c with hNdImpl
  have hN : N ≠ 0 := valueNeZero_157 w c hs.ne
  have hNLeP : ∀ n : ℕ, 0 < N ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hN)
  set E := maxWronskianRatio D w c with detFinThree_13
  have hE : 0 < E := zero_lt_iff.mpr (valueNeZero_266 w c hs)
  have h1 := hs.ne 1
  have h2' := hs.ne 2
  have h3 := hs.ne 3
  have hLogBound_49 : w (c 2 / c 3) = 1 := by rw [map_div₀, hallImpl, hallImpl, div_self hN]
  have hHEqEval : w (c 1 / c 3) = 1 := by rw [map_div₀, hallImpl, hallImpl, div_self hN]
  have sumFinsuppEquivProdFinsuppInProof_3 : w ((c 2 / c 3) ^ 8 - 1) < 1 := by
    rw [← equivPermEqPow_15 D c hs, map_div₀, map_pow, hallImpl 3]
    exact hnb
  obtain ⟨hB1, frameInProof_8⟩ := subLtPow w h2 _ hLogBound_49 sumFinsuppEquivProdFinsuppInProof_3
  have h4 : w 4 < 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le h2.le) h2
  have hρ : w (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
      ((c 2 / c 3) ^ 4 - 1)) < 1 := by
    refine lt_of_le_of_lt (R2Impl _ hB1) (max_lt ?_ (max_lt h4 sumFinsuppEquivProdFinsuppInProof_3))
    rw [map_mul]
    have : w ((c 2 / c 3) ^ 2 - 1) ≤ 1 := le_trans (Valuation.map_sub _ _ _)
      (max_le (by rw [map_pow, hLogBound_49, one_pow]) (by rw [map_one]))
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le this) h2
  have hc4Impl : ∀ i, w (c i ^ 4) = N ^ 4 := fun i => by rw [map_pow, hallImpl]
  have hP : w (c 0 ^ 4 - c 1 ^ 4) < N ^ 4 := by
    by_contra hP'
    have ePImpl : w (c 0 ^ 4 - c 1 ^ 4) = N ^ 4 := le_antisymm
      (le_trans (Valuation.map_sub _ _ _) (max_le (hc4Impl 0).le (hc4Impl 1).le)) (not_lt.mp hP')
    have hb : eighthPowerDifference c = (c 0 ^ 4 - c 1 ^ 4) * ((c 0 ^ 4 - c 1 ^ 4) + 2 * c 1 ^ 4) := by
      unfold eighthPowerDifference; ring
    have h2InProof_4 : w (2 * c 1 ^ 4) < w (c 0 ^ 4 - c 1 ^ 4) := by
      rw [ePImpl, map_mul, hc4Impl]; exact mul_lt_of_lt_one_left (hNLeP 4) h2
    have : eighthPowerGapRatio w c = 1 := by
      unfold eighthPowerGapRatio
      rw [hb, map_mul, Valuation.map_add_eq_of_lt_left _ h2InProof_4, ePImpl, ← pow_add]
      exact div_self (pow_ne_zero _ hN)
    exact absurd hnb (by rw [this]; exact lt_irrefl 1)
  have hee : (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 =
      2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4) := by
    linear_combination (-1 : F) * hs.eq
  have hR : w (c 0 ^ 4 - c 2 ^ 4) ≤ N ^ 4 :=
    le_trans (Valuation.map_sub _ _ _) (max_le (hc4Impl 0).le (hc4Impl 2).le)
  have hBijectiveKerEqSpanEq : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ≤ N ^ 4 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_sub _ _ _)
      (max_le (le_trans (Valuation.map_add _ _ _) (max_le (hc4Impl 0).le (hc4Impl 3).le)) (hc4Impl 1).le))
      (hc4Impl 2).le)
  have hPR : w ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4)) < N ^ 8 := by
    rw [map_mul, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact lt_of_le_of_lt (mul_le_mul_right hR _) (mul_lt_mul_of_pos_right hP (hNLeP 4))
  have he : w (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) < N ^ 4 := by
    by_contra heImpl
    have e4 := le_antisymm hBijectiveKerEqSpanEq (not_lt.mp heImpl)
    have lhs : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2) = N ^ 8 := by
      rw [map_pow, e4, ← pow_mul]
    have rhs : w (2 * ((c 0 ^ 4 - c 1 ^ 4) * (c 0 ^ 4 - c 2 ^ 4) +
        (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) * c 3 ^ 4)) < N ^ 8 := by
      rw [map_mul]
      refine lt_of_le_of_lt (mul_le_mul_right (le_trans (Valuation.map_add _ _ _)
        (max_le hPR.le ?_)) _) (mul_lt_of_lt_one_left (hNLeP 8) h2)
      rw [map_mul, e4, hc4Impl, ← pow_add]
    rw [hee] at lhs
    exact absurd lhs (ne_of_lt rhs)
  have hsq : w ((c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2) < N ^ 8 := by
    rw [hee, mul_div_cancel_left₀ _ ofMulPow_2]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hPR ?_)
    rw [map_mul, hc4Impl, show (8 : ℕ) = 4 + 4 from rfl, pow_add]
    exact mul_lt_mul_of_pos_right he (hNLeP 4)
  have hσ : w (4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) -
      c 2 ^ 7 * δ (c 2))) < N ^ 8 := by
    have r1 := R1Impl c hs.eq
    rw [← hNdImpl] at r1
    set σ := 4 * (c 0 ^ 7 * δ (c 0) + c 3 ^ 7 * δ (c 3) - c 1 ^ 7 * δ (c 1) - c 2 ^ 7 * δ (c 2))
    set q := (c 0 ^ 4 + c 3 ^ 4 - c 1 ^ 4 - c 2 ^ 4) ^ 2 / 2
    have e : σ = (σ + q) - q := by ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _)
      (max_lt (lt_of_le_of_lt r1 (mul_lt_of_lt_one_left (hNLeP 8) h2)) hsq)
  have hX : c 0 ^ 8 - c 1 ^ 8 - c 2 ^ 8 + c 3 ^ 8 = 0 := by linear_combination hs.eq
  have hPowEqOneLePow_8 : ∀ x : F, D (x ^ 8) = 8 * x ^ 7 * D x := by
    intro x
    rw [D.leibniz_pow]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hY : c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
      c 3 ^ 7 * D (c 3) = 0 := by
    have e := congrArg D hs.eq
    rw [map_add, map_add, hPowEqOneLePow_8, hPowEqOneLePow_8, hPowEqOneLePow_8, hPowEqOneLePow_8] at e
    have : 8 * (c 0 ^ 7 * D (c 0) - c 1 ^ 7 * D (c 1) - c 2 ^ 7 * D (c 2) +
        c 3 ^ 7 * D (c 3)) = 0 := by linear_combination e
    exact (mul_eq_zero.mp this).resolve_left hDetFinThree_26
  have hm0 := powIdentity_608 D w δ c hs hallImpl hσ hj1 hj2 hX hY
  have hla : w (D (c 1 / c 3) / (c 1 / c 3)) = E := by
    rw [mulIdentity_1215 D c hs 1, map_div₀, map_mul, hallImpl, hallImpl,
      show coordinateWronskian D c 3 1 = -coordinateWronskian D c 1 3 by unfold coordinateWronskian; ring, Valuation.map_neg,
      powIdentity_967 D w c hs hallImpl ht, ← sq, mul_div_assoc, div_self (pow_ne_zero _ hN),
      mul_one]
  have hByIdentity_871 : w (D (c 2 / c 3) / (c 2 / c 3)) ≤ E := by
    rw [mulIdentity_1215 D c hs 2, map_div₀, map_mul, hallImpl, hallImpl, ← sq,
      div_le_iff₀ (hNLeP 2)]
    exact powBoundInProof_53 w c hN 3 2
  have hJImpl : w (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) = E := by
    rw [symbolEqMul_3 D δ c hs]
    have hmainImpl : w (scaledDifferentialMinor D δ c 0 / (c 1 * c 2 * c 3)) = E := by
      rw [map_div₀, map_mul, map_mul, hallImpl, hallImpl, hallImpl, hm0, ← sq, ← pow_succ,
        mul_div_assoc, div_self (pow_ne_zero _ hN), mul_one]
    have he1 : w (δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) ≤ w 2 * N := by
      have := am (c 2 / c 3) (c 3)
      rwa [show c 2 / c 3 * c 3 = c 2 by field_simp, hLogBound_49, hallImpl, one_mul] at this
    have he2Impl : w (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) ≤ w 2 * N := by
      have := am (c 1 / c 3) (c 3)
      rwa [show c 1 / c 3 * c 3 = c 1 by field_simp, hHEqEval, hallImpl, one_mul] at this
    have hErrBound : w (4 * (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3)) +
        (δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3)))) < E := by
      have b1Impl : w (-((δ (c 2) - c 2 / c 3 * δ (c 3) - c 3 * δ (c 2 / c 3)) / c 2) *
          (D (c 1 / c 3) / (c 1 / c 3))) ≤ w 2 * E := by
        rw [map_mul, Valuation.map_neg, map_div₀, hallImpl, hla]
        refine mul_le_mul_left ?_ _
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he1
      have b2Impl : w ((δ (c 1) - c 1 / c 3 * δ (c 3) - c 3 * δ (c 1 / c 3)) / c 1 *
          (D (c 2 / c 3) / (c 2 / c 3))) ≤ w 2 * E := by
        rw [map_mul, map_div₀, hallImpl]
        refine mul_le_mul' ?_ hByIdentity_871
        rw [div_le_iff₀ (zero_lt_iff.mpr hN)]; exact he2Impl
      rw [map_mul]
      calc w 4 * _ ≤ w 4 * (w 2 * E) :=
            mul_le_mul_right (le_trans (Valuation.map_add _ _ _) (max_le b1Impl b2Impl)) _
        _ = w 8 * E := by rw [mulIdentity_213]; ac_rfl
        _ < E := mul_lt_of_lt_one_left hE (oneStrictBound_43 w h2)
    rw [Valuation.map_add_eq_of_lt_left _ (hmainImpl ▸ hErrBound), hmainImpl]
  rw [symbolIdentity_12 D δ c hs ofMulPow_2]
  have hX' : w (D (c 1 / c 3) / (c 1 / c 3) * (c 2 / c 3) ^ 8 *
      (4 * symbol D δ (c 2 / c 3) (c 1 / c 3)) / (c 1 / c 3) ^ 4) = E ^ 2 := by
    rw [map_div₀, map_mul, map_mul, map_pow, map_pow, hla, hLogBound_49, hJImpl, hHEqEval, one_pow, one_pow,
      mul_one, div_one, sq]
  have hY' : w ((D (c 1 / c 3) / (c 1 / c 3)) ^ 2 * ((c 2 / c 3) ^ 4 - 1 +
      (δ ((c 2 / c 3) ^ 8 - 1) / 2 - 4 * (c 2 / c 3) ^ 7 * δ (c 2 / c 3) -
        ((c 2 / c 3) ^ 4 - 1))) / (c 1 / c 3) ^ 4) < E ^ 2 := by
    rw [map_div₀, map_mul, map_pow, map_pow, hla, hHEqEval, one_pow, div_one]
    calc E ^ 2 * _ < E ^ 2 * 1 := mul_lt_mul_of_pos_left
          (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt frameInProof_8 hρ)) (pow_pos hE 2)
      _ = E ^ 2 := mul_one _
  rw [Valuation.map_add_eq_of_lt_left _ (hX' ▸ hY'), hX']

theorem mulIdentity_1550 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hc : ∀ i, c i = u i * a (π i)) (i j : Fin 4) :
    coordinateWronskian D c i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
  unfold coordinateWronskian
  rw [hc, hc, D.leibniz, D.leibniz, hu, hu]
  simp only [smul_eq_mul, mul_zero, add_zero]
  ring

theorem mulIdentityMapMulEq {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a c u : Fin 4 → F) (π : Fin 4 → Fin 4) (hu : ∀ i, D (u i) = 0)
    (hw : ∀ i, w (u i) = 1) (hπ : ∀ i, π (π i) = i) (hc : ∀ i, c i = u i * a (π i))
    (hn : maxCoordinateValuation w c = maxCoordinateValuation w a) : maxWronskianRatio D w c = maxWronskianRatio D w a := by
  have e : ∀ i j, w (coordinateWronskian D c i j) = w (coordinateWronskian D a (π i) (π j)) := fun i j => by
    rw [mulIdentity_1550 D a c u π hu hc, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [hn]
  congr 1
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [e]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))
  · refine Finset.sup_le fun p _ => ?_
    have : w (coordinateWronskian D a p.1 p.2) = w (coordinateWronskian D c (π p.1) (π p.2)) := by rw [e, hπ, hπ]
    rw [this]
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D c q.1 q.2))
      (Finset.mem_univ (π p.1, π p.2))

theorem mulIdentity_909 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    evalEqZero_3 ζ 1 a i = (fun _ => (1 : F)) i * a (![0, 2, 1, 3] i) := by
  fin_cases i <;> simp [evalEqZero_3]

theorem mulIdentity_1389 {F : Type} [Field F] (ζ : F) (a : Fin 4 → F) (i : Fin 4) :
    evalEqZero_3 ζ 2 a i = ![1, ζ, 1, ζ] i * a (![0, 3, 2, 1] i) := by
  fin_cases i <;> simp [evalEqZero_3]

theorem oneIdentityFinCasesEq_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q) = maxWronskianRatio D w a := by
  have h1 := oneIdentity_122 w ζ hζ
  have hn : ∀ i, maxCoordinateValuation w (evalEqZero_3 ζ i a) = maxCoordinateValuation w a := fun i => by
    have := oneIdentityMaxIdentityEq w a ζ hζ (i, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hf : ∀ i, maxWronskianRatio D w (evalEqZero_3 ζ i a) = maxWronskianRatio D w a := by
    intro i
    fin_cases i
    · rfl
    · exact mulIdentityMapMulEq D w a _ _ _ (fun _ => D.map_one_eq_zero) (fun _ => map_one w)
        (by decide) (mulIdentity_909 ζ a) (hn 1)
    · refine mulIdentityMapMulEq D w a _ _ _ ?_ ?_ (by decide) (mulIdentity_1389 ζ a) (hn 2)
      · intro i; fin_cases i <;> simp [hD]
      · intro i; fin_cases i <;> simp [h1]
  obtain ⟨i, s⟩ := q
  cases s
  · exact hf i
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]
    rw [unfoldLeAntisymmEq_2]; exact hf i

theorem mapMulOneMulEq_7 {F : Type} [Field F] (w : Valuation F Γ) (x y s : F) (hs : w s = 1)
    (e : y = s * x) : w x = w y := by
  rw [e, map_mul, hs, one_mul]

theorem detFinThreeLe {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) :
    maxScaledMinorRatio D w δ a ≤ maxScaledMinorRatio D w δ (evalEqZero_3 ζ 1 a) := by
  have hn : maxCoordinateValuation w (evalEqZero_3 ζ 1 a) = maxCoordinateValuation w a := by
    have := oneIdentityMaxIdentityEq w a ζ hζ (1, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = evalEqZero_3 ζ 1 a := ⟨_, rfl⟩
  rw [← hcd] at hn ⊢
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = a 2 := by rw [hcd]; rfl
  have c2 : c 2 = a 1 := by rw [hcd]; rfl
  have c3Impl : c 3 = a 3 := by rw [hcd]; rfl
  have m := addIdentity_1234 D δ a
  have m' := addIdentity_1234 D δ c
  have e : ∀ k k' (s : F), w s = 1 → scaledDifferentialMinor D δ c k' = s * scaledDifferentialMinor D δ a k →
      scaledMinorValuationRatio D w δ a k ≤ maxScaledMinorRatio D w δ c := by
    intro k k' s hs h
    have : scaledMinorValuationRatio D w δ a k = scaledMinorValuationRatio D w δ c k' := by
      unfold scaledMinorValuationRatio; rw [mapMulOneMulEq_7 w _ _ s hs h, hn]
    rw [this]; exact leSupMemUnivLe_7 _ _ _ _
  have e0 := e 0 0 (-1) (by simp) (by rw [m.1, m'.1]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl]; ring)
  have e1 := e 1 2 1 (by simp)
    (by rw [m.2.1, m'.2.2.1]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl]; ring)
  have e2 := e 2 1 1 (by simp)
    (by rw [m.2.2.1, m'.2.1]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl]; ring)
  have e3Impl := e 3 3 (-1) (by simp)
    (by rw [m.2.2.2, m'.2.2.2]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3Impl

theorem addBoundLePow {F : Type} [Field F] (w : Valuation F Γ) (r1 addBound X Y : F) (N E : Γ)
    (h1 : w (4 * r1) ≤ N) (h3 : w (4 * addBound) ≤ N) (hX : w X ≤ E * N ^ 2) (hY : w Y ≤ E * N ^ 2) :
    w (4 * (r1 * X + addBound * Y)) ≤ E * N ^ 3 := by
  have e : 4 * (r1 * X + addBound * Y) = (4 * r1) * X + (4 * addBound) * Y := by ring
  rw [e]
  have b : ∀ r Z : F, w r ≤ N → w Z ≤ E * N ^ 2 → w (r * Z) ≤ E * N ^ 3 := by
    intro r Z hr hZImpl
    rw [map_mul]
    calc w r * w Z ≤ N * (E * N ^ 2) := mul_le_mul' hr hZImpl
      _ = E * N ^ 3 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
  exact le_trans (Valuation.map_add _ _ _) (max_le (b _ _ h1 hX) (b _ _ h3 hY))

theorem maxBound_204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hz4Impl : w (4 * δ ζ) ≤ 1) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ 2 a)) (maxWronskianRatio D w a) := by
  have hw1 := oneIdentity_122 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  have hn : maxCoordinateValuation w (evalEqZero_3 ζ 2 a) = maxCoordinateValuation w a := by
    have := oneIdentityMaxIdentityEq w a ζ hζ (2, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  have hep : maxWronskianRatio D w (evalEqZero_3 ζ 2 a) = maxWronskianRatio D w a := by
    have := oneIdentityFinCasesEq_3 D w a ζ hζ hD (2, false)
    simpa [subMemSubmodule, resultantIffRoots] using this
  obtain ⟨c, hcd⟩ : ∃ c, c = evalEqZero_3 ζ 2 a := ⟨_, rfl⟩
  rw [← hcd] at hn hep ⊢
  set N := maxCoordinateValuation w a with hNdImpl
  by_cases hN : N = 0
  · refine Finset.sup_le fun k _ => ?_
    unfold scaledMinorValuationRatio; rw [← hNdImpl, hN, zero_pow (by norm_num), div_zero]; exact zero_le
  have c0 : c 0 = a 0 := by rw [hcd]; rfl
  have c1 : c 1 = ζ * a 3 := by rw [hcd]; rfl
  have c2 : c 2 = a 2 := by rw [hcd]; rfl
  have c3Impl : c 3 = ζ * a 1 := by rw [hcd]; rfl
  have hDz : ∀ x, D (ζ * x) = ζ * D x := fun x => by
    rw [D.leibniz, hD, smul_zero, add_zero, smul_eq_mul]
  have hr : ∀ x, w x ≤ N → w (4 * (δ (ζ * x) - ζ * δ x)) ≤ N := by
    intro x hx
    have e : 4 * (δ (ζ * x) - ζ * δ x) = 4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by
      ring
    rw [e]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]
      refine le_trans (mul_le_of_le_one_left zero_le ?_) ?_
      · rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
        exact mul_le_one' h2.le h2.le
      · refine le_trans (am ζ x) ?_
        rw [hw1, one_mul]
        exact le_trans (mul_le_of_le_one_left zero_le h2.le) hx
    · rw [map_mul]; exact le_trans (mul_le_of_le_one_right zero_le hz4Impl) hx
  have r1 := hr (a 3) (leSupMemUnivLe w a 3)
  have addBound := hr (a 1) (leSupMemUnivLe w a 1)
  have hplImpl : ∀ i j, w (coordinateWronskian D c i j) ≤ maxWronskianRatio D w a * N ^ 2 := fun i j => by
    have := powBoundInProof_53 (D := D) w c (by rw [hn]; exact hN) i j
    rwa [hn, hep] at this
  have hPowIdentity_729 : ∀ i j, w (-coordinateWronskian D c i j) ≤ maxWronskianRatio D w a * N ^ 2 := fun i j => by
    rw [Valuation.map_neg]; exact hplImpl i j
  have h0 : w (0 : F) ≤ maxWronskianRatio D w a * N ^ 2 := by rw [map_zero]; exact zero_le
  have m := addIdentity_1234 D δ a
  have m' := addIdentity_1234 D δ c
  have e : ∀ k k' (s X Y : F), w s = 1 → w X ≤ maxWronskianRatio D w a * N ^ 2 → w Y ≤ maxWronskianRatio D w a * N ^ 2 →
      scaledDifferentialMinor D δ c k' - 4 * ((δ (ζ * a 3) - ζ * δ (a 3)) * X + (δ (ζ * a 1) - ζ * δ (a 1)) * Y) =
        s * scaledDifferentialMinor D δ a k → scaledMinorValuationRatio D w δ a k ≤ max (maxScaledMinorRatio D w δ c) (maxWronskianRatio D w a) := by
    intro k k' s X Y hs hX hY h
    have hb : w (scaledDifferentialMinor D δ a k) ≤ max (w (scaledDifferentialMinor D δ c k')) (maxWronskianRatio D w a * N ^ 3) := by
      rw [mapMulOneMulEq_7 w _ _ s hs h]
      exact le_trans (Valuation.map_sub _ _ _)
        (max_le_max le_rfl (addBoundLePow w _ _ X Y N _ r1 addBound hX hY))
    have := maxBound_89 (pow_ne_zero 3 hN) hb
    unfold scaledMinorValuationRatio
    refine le_trans this (max_le_max ?_ le_rfl)
    have : w (scaledDifferentialMinor D δ c k') / N ^ 3 = scaledMinorValuationRatio D w δ c k' := by unfold scaledMinorValuationRatio; rw [hn]
    rw [this]; exact leSupMemUnivLe_7 _ _ _ _
  have e0 := e 0 0 (-ζ ^ 2) (coordinateWronskian D c 2 3) (coordinateWronskian D c 1 2) (by simp [hw1]) (hplImpl 2 3) (hplImpl 1 2)
    (by rw [m.1, m'.1]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl, hDz]; ring)
  have e3Impl := e 3 1 (-ζ) 0 (coordinateWronskian D c 0 2) (by simp [hw1]) h0 (hplImpl 0 2)
    (by rw [m.2.2.2, m'.2.1]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl, hDz]; ring)
  have e2 := e 2 2 (-ζ ^ 2) (-coordinateWronskian D c 0 3) (coordinateWronskian D c 0 1) (by simp [hw1]) (hPowIdentity_729 0 3) (hplImpl 0 1)
    (by rw [m.2.2.1, m'.2.2.1]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl, hDz]; ring)
  have e1 := e 1 3 (-ζ) (-coordinateWronskian D c 0 2) 0 (by simp [hw1]) (hPowIdentity_729 0 2) h0
    (by rw [m.2.1, m'.2.2.2]; unfold coordinateWronskian; simp only [c0, c1, c2, c3Impl, hDz]; ring)
  refine Finset.sup_le fun k _ => ?_
  fin_cases k
  · exact e0
  · exact e1
  · exact e2
  · exact e3Impl

theorem mulLeOne_39 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (w : Valuation F Γ) (δ : F → F) (ζ : F) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h2 : w 2 < 1)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    have : algebraMap K F 2 ≠ 0 := (map_ne_zero _).mpr two_ne_zero
    rwa [map_ofNat] at this
  have hw1 := oneIdentity_122 w ζ hζ
  have am := hap.mul
  simp only [Nat.cast_ofNat] at am
  obtain ⟨b, hb⟩ : ∃ b : Fin 4 → F, b = ![1, 0, 0, ζ] := ⟨_, rfl⟩
  have b0Impl : b 0 = 1 := by rw [hb]; rfl
  have b1Impl : b 1 = 0 := by rw [hb]; rfl
  have b2Impl : b 2 = 0 := by rw [hb]; rfl
  have b3Impl : b 3 = ζ := by rw [hb]; rfl
  have r := (arithmeticAllDegreesForm K F w δ h2 hap).1 b (by rw [b0Impl, b1Impl, b2Impl, b3Impl, hζ]; ring)
  have hnb : maxCoordinateValuation w b = 1 := by
    rw [maxIdentity_208, b0Impl, b1Impl, b2Impl, b3Impl, map_one, map_zero, hw1]; simp
  rw [hnb, one_pow, mul_one, b0Impl, b1Impl, b2Impl, b3Impl] at r
  have hq : (1 ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4 : F) ^ 2 = 2 * ζ ^ 4 := by linear_combination hζ
  rw [hq, mul_div_cancel_left₀ _ ofMulPow_2] at r
  have hd1Impl : w (δ 1) ≤ 1 := by
    have := am 1 1
    rw [mul_one, one_mul, map_one, mul_one, show δ 1 - δ 1 - δ 1 = -δ 1 by ring,
      Valuation.map_neg] at this
    exact le_trans this (by simpa using h2.le)
  have h4 : w (4 : F) ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : ζ ^ 7 * (4 * δ ζ) = (4 * (1 ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ζ ^ 4) - (4 * δ 1 + ζ ^ 4) := by ring
  have : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le (le_trans r h2.le) ?_)
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_one' h4 hd1Impl
    · rw [map_pow, hw1, one_pow]
  rwa [map_mul, map_pow, hw1, one_pow, one_mul] at this

theorem maxBound_124 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (hz4Impl : w (4 * δ ζ) ≤ 1) (q : Fin 3 × Bool) :
    maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (subMemSubmodule a ζ q)) (maxWronskianRatio D w a) := by
  obtain ⟨i, s⟩ := q
  have hf : maxScaledMinorRatio D w δ a ≤ max (maxScaledMinorRatio D w δ (evalEqZero_3 ζ i a)) (maxWronskianRatio D w a) := by
    fin_cases i
    · exact le_max_of_le_left le_rfl
    · exact le_max_of_le_left (detFinThreeLe D w δ a ζ hζ)
    · exact maxBound_204 D w δ a ζ hζ hD h2 hap hz4Impl
  cases s
  · simpa [subMemSubmodule, resultantIffRoots] using hf
  · simp only [subMemSubmodule, resultantIffRoots, ite_true]
    rw [unfoldLeAntisymmEq_56]; exact hf

theorem oneIdentityFinCasesEq_2 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (q : Fin 3 × Bool) (h : ∀ i, w (subMemSubmodule a ζ q i) = maxCoordinateValuation w a) :
    ∀ j, w (a j) = maxCoordinateValuation w a := by
  have hw1 := oneIdentity_122 w ζ hζ
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  obtain ⟨i, s⟩ := q
  intro j
  fin_cases i <;> cases s <;> fin_cases j <;>
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, map_mul, hw1] at h0 h1 h2 h3 ⊢ <;> assumption

theorem ltOrEqOfLeLeMaxLeftEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (N : Γ)
    (hm : max (w x) (w y) = N) (hb : w (x ^ 8 - y ^ 8) < N ^ 8) : w x = N ∧ w y = N := by
  rcases lt_or_eq_of_le (le_max_left (w x) (w y)) with hx | hx <;>
    rcases lt_or_eq_of_le (le_max_right (w x) (w y)) with hy | hy
  · rw [hm] at hx hy
    exact absurd hm (ne_of_lt (max_lt hx hy))
  · rw [hm] at hx hy
    have e : x ^ 8 - y ^ 8 = -(y ^ 8) + x ^ 8 := by ring
    have : w (x ^ 8) < w (-(y ^ 8)) := by
      rw [Valuation.map_neg, map_pow, map_pow, hy]; exact pow_lt_pow_left₀ hx zero_le (by norm_num)
    rw [e, Valuation.map_add_eq_of_lt_left _ this, Valuation.map_neg, map_pow, hy] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy
    have : w (-(y ^ 8)) < w (x ^ 8) := by
      rw [Valuation.map_neg, map_pow, map_pow, hx]; exact pow_lt_pow_left₀ hy zero_le (by norm_num)
    rw [sub_eq_add_neg, Valuation.map_add_eq_of_lt_left _ this, map_pow, hx] at hb
    exact absurd hb (lt_irrefl _)
  · rw [hm] at hx hy; exact ⟨hx, hy⟩

theorem maxLePow_22 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (c : Fin 4 → F) (hs : SubMatrixRelEqCases D c) (he : firstPairValuationRatio w c = 1) (hnb : eighthPowerGapRatio w c ≤ 1) :
    max ((pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2) (weightedWronskianRatio D w c) ≤ maxWronskianRatio D w c ^ 4 := by
  have hN : maxCoordinateValuation w c ≠ 0 := valueNeZero_157 w c hs.ne
  have hnn : pairedWronskianRatio D w c ≤ maxWronskianRatio D w c := by
    unfold pairedWronskianRatio
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hN))]
    exact max_le (powBoundInProof_53 w c hN 0 1) (powBoundInProof_53 w c hN 2 3)
  refine max_le ?_ ?_
  · calc (pairedWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 ≤ (maxWronskianRatio D w c * maxWronskianRatio D w c) ^ 2 :=
          pow_le_pow_left₀ zero_le (mul_le_mul_left hnn _) 2
      _ = maxWronskianRatio D w c ^ 4 := by rw [← sq, ← pow_mul]
  · unfold weightedWronskianRatio
    rw [he, one_pow, one_pow, one_mul, mul_one, mul_div_assoc]
    refine mul_le_of_le_one_right zero_le ?_
    by_cases hm : max (eighthPowerGapRatio w c) (w 4) = 0
    · rw [hm, div_zero]; exact zero_le
    · rw [div_le_one₀ (zero_lt_iff.mpr hm), sq]
      exact le_trans (mul_le_of_le_one_right zero_le hnb) (le_max_left _ _)

theorem algebraMapIdentity_191 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir) (q : Fin 3 × Bool)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (detFinThree_13 : ¬ firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1) (hn : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (ht : pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  set ζ := algebraMap K F z with tgInProof
  have hζ : ζ ^ 8 = -1 := by rw [tgInProof, ← map_pow, hz, map_neg, map_one]
  have hD : D ζ = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hs : SubMatrixRelEqCases D (subMemSubmodule a ζ q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a ζ h2 S.subgroupEquivIdentity hζ ha q).1
  have hxd : xi2 D (S.w d) (S.δ d) a ζ = maxNonnegative_3 D (S.w d) (S.δ d) (subMemSubmodule a ζ q) :=
    ((pderivInProof_11 K F D (S.w d) (S.δ d) a ζ h2InProof_3 (S.ap d) hζ ha q).2 hInsertNotMem).1
  set c := subMemSubmodule a ζ q with hcd
  have hDetFinThree_31 : ∀ {x y : Γ}, Z x → Z y → L x ≤ L y → x ≤ y := fun hx hy h =>
    not_lt.mp fun h' => absurd (withZeroRecZeroCoeLt hy hx h') (not_lt.mpr h)
  have hLeAntisymmIdentity_7 : firstPairValuationRatio (S.w d) c = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp detFinThree_13)
  have mvPowerSeries := hInsertNotMem
  unfold ToMultisetCondition at mvPowerSeries
  rw [if_neg detFinThree_13] at mvPowerSeries
  obtain ⟨submatrixInProof, hSubmatrix_3, -, hSubmatrix_5⟩ := mvPowerSeries
  have matrixInj_2 : firstPairValuationRatio S.finsuppStrictBound c = 1 := le_antisymm (oneBound_480 _ _)
    (hDetFinThree_31 inrMapOne (maxSupNonnegative _ hZImpl _) (by rw [map_one, ← mapDivMaxIdentityEq S.finsuppStrictBound (S.w d) H c, hLeAntisymmIdentity_7, map_one]))
  have hLeAntisymmIdentity_14 : firstPairValuationRatio S.finsuppStrictBound (existsFrameFlat c) = 1 := le_antisymm (oneBound_480 _ _)
    (hDetFinThree_31 inrMapOne (maxSupNonnegative _ hZImpl _) (by rw [map_one, ← mapDivMaxIdentityEq S.finsuppStrictBound (S.w d) H (existsFrameFlat c), submatrixInProof, map_one]))
  have hj0 : maxWronskianRatio D S.finsuppStrictBound c ≤ maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c := by
    by_contra h
    apply hR0Impl
    refine ⟨q, ?_⟩
    unfold ToMultisetCondition
    rw [if_neg (by rw [matrixInj_2]; exact lt_irrefl 1)]
    exact ⟨hLeAntisymmIdentity_14, hn, ht, not_le.mp h⟩
  have inlInr : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := valueNeZero_157 _ c hs.ne
  have hValueNeZero_27 : 0 < maxWronskianRatio D S.finsuppStrictBound c := zero_lt_iff.mpr (valueNeZero_266 _ c hs)
  have hjd1 : maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) c ≤ maxWronskianRatio D S.finsuppStrictBound c :=
    hDetFinThree_31 (supInProof_4 _ hZImpl _ _) (supSupNonnegative _ hZImpl _)
      (by rw [← supIdentityEq S.finsuppStrictBound (S.w d) H, ← mapDivMapPowEq S.finsuppStrictBound (S.w d) H]; exact monotoneInProof_35 hSubmatrix_5.le)
  have hByIdentity_845 : maxWronskianRatio D S.finsuppStrictBound c ≤ maxScaledMinorRatio D S.finsuppStrictBound (S.δ d) c := by
    by_contra h
    rw [not_le] at h
    have := maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c inlInr
    exact absurd hj0 (not_le.mpr (lt_of_le_of_lt this
      (max_lt h (mul_lt_of_lt_one_left hValueNeZero_27 (oneStrictBound_43 _ h2)))))
  have hallImpl : ∀ i, S.finsuppStrictBound (c i) = maxCoordinateValuation S.finsuppStrictBound c := by
    have hMaxEqLeAntisymm : max (S.finsuppStrictBound (c 0)) (S.finsuppStrictBound (c 1)) = maxCoordinateValuation S.finsuppStrictBound c := by
      have := matrixInj_2; unfold firstPairValuationRatio at this; exact (div_eq_one_iff_eq inlInr).mp this
    have hMaxEqLeAntisymm_2 : max (S.finsuppStrictBound (c 2)) (S.finsuppStrictBound (c 3)) = maxCoordinateValuation S.finsuppStrictBound c := by
      have := hLeAntisymmIdentity_14; unfold firstPairValuationRatio at this
      rw [unfoldLeAntisymmEq] at this
      exact (div_eq_one_iff_eq inlInr).mp this
    have matrixInProof_123 : S.finsuppStrictBound (c 0 ^ 8 - c 1 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      have := hn; unfold eighthPowerGapRatio eighthPowerDifference at this
      rwa [div_lt_one₀ (zero_lt_iff.mpr (pow_ne_zero _ inlInr))] at this
    have matrixInProof_157 : S.finsuppStrictBound (c 2 ^ 8 - c 3 ^ 8) < maxCoordinateValuation S.finsuppStrictBound c ^ 8 := by
      rw [show c 2 ^ 8 - c 3 ^ 8 = c 0 ^ 8 - c 1 ^ 8 by linear_combination -hs.eq]; exact matrixInProof_123
    obtain ⟨p0, p1⟩ := ltOrEqOfLeLeMaxLeftEq S.finsuppStrictBound _ _ _ hMaxEqLeAntisymm matrixInProof_123
    obtain ⟨p2, p3Impl⟩ := ltOrEqOfLeLeMaxLeftEq S.finsuppStrictBound _ _ _ hMaxEqLeAntisymm_2 matrixInProof_157
    intro i
    fin_cases i
    · exact p0
    · exact p1
    · exact p2
    · exact p3Impl
  have hDetFinThree_3 : IsHomogeneousSubalgebraCondition 2 S.finsuppStrictBound (S.δ d) := primeCastOfNat D S.finsuppStrictBound S.δ0 (S.δ d) φ S.subgroupEquivIdentity hc
  have core := powIdentity_636 K F D S.finsuppStrictBound (S.δ d) c arithmeticAllDegreesForm h2 hDetFinThree_3 hs hallImpl hn ht hjd1 hByIdentity_845
  have hnc : maxCoordinateValuation S.finsuppStrictBound c = maxCoordinateValuation S.finsuppStrictBound a := oneIdentityMaxIdentityEq S.finsuppStrictBound a ζ hζ q
  have hDetFinThree_36 := oneIdentityFinCasesEq_2 S.finsuppStrictBound a ζ hζ q (fun i => by rw [← hnc]; exact hallImpl i)
  have hNa : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hE0 : ¬ ∃ q', firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a ζ q') < 1 := by
    rintro ⟨q', h⟩
    rw [iffOneIdentityUnfold S.finsuppStrictBound a ζ hζ hNa] at h
    exact absurd h.1 (by rw [hDetFinThree_36]; exact lt_irrefl _)
  have hx0 : xi2 D S.finsuppStrictBound S.δ0 a ζ = max (maxWronskianRatio D S.finsuppStrictBound a) (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 4 := by
    unfold xi2; rw [dif_neg hR0Impl, dif_neg hE0]
  have hValuation_5 : maxWronskianRatio D S.finsuppStrictBound c = maxWronskianRatio D S.finsuppStrictBound a := oneIdentityFinCasesEq_3 D S.finsuppStrictBound a ζ hζ hD q
  have hjc : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 c ≤ maxWronskianRatio D S.finsuppStrictBound c :=
    le_trans (maxBound_173 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' c inlInr)
      (max_le hjd1 (mul_le_of_le_one_left zero_le (oneStrictBound_43 _ h2).le))
  have hz4Impl := mulLeOne_39 K F S.finsuppStrictBound S.δ0 ζ arithmeticAllDegreesForm h2 S.subgroupEquivIdentity hζ
  have hjaImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a := by
    refine le_trans (maxBound_124 D S.finsuppStrictBound S.δ0 a ζ hζ hD h2 S.subgroupEquivIdentity hz4Impl q) (max_le ?_ le_rfl)
    rw [← hValuation_5]; exact hjc
  apply withZeroRecZeroCoeEq_3
  rw [hxd, hx0, max_eq_left hjaImpl]
  unfold maxNonnegative_3
  rw [if_pos (by rw [hLeAntisymmIdentity_7, one_pow]; exact hSubmatrix_3)]
  have hle := maxLePow_22 D (S.w d) c hs hLeAntisymmIdentity_7 hSubmatrix_3.le
  have residueEqZero_2 : L (S.w d (equivPermLam_2 D (S.δ d) c) ^ 2) = L (maxWronskianRatio D (S.w d) c ^ 4) := by
    rw [map_pow, H, core, map_pow, map_pow, mapDivMapPowEq S.finsuppStrictBound (S.w d) H, ← pow_mul]
  rw [maxIdentity_118, residueEqZero_2, max_eq_right (monotoneInProof_35 hle), map_pow, map_pow, mapDivMapPowEq S.finsuppStrictBound (S.w d) H, hValuation_5]


lemma xLeY_15 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x ≤ L y) : x ≤ y :=
  le_of_not_gt fun h' => not_le.mpr (withZeroRecZeroCoeLt hy hx h') h

lemma mulIdentity_1265 {F : Type} [Field F] (a : Fin 4 → F) (ζ : F) (q : Fin 3 × Bool) :
    ∃ π ρ : Fin 4 → Fin 4, ∃ u : Fin 4 → F, (∀ i, π (ρ i) = i) ∧ (∀ i, u i = 1 ∨ u i = ζ) ∧
      ∀ i, subMemSubmodule a ζ q i = u i * a (π i) := by
  obtain ⟨k, s⟩ := q
  fin_cases k <;> cases s
  · refine ⟨![0, 1, 2, 3], ![0, 1, 2, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨![2, 3, 0, 1], ![2, 3, 0, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 2, 1, 3], ![0, 2, 1, 3], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![1, 3, 0, 2], ![2, 0, 3, 1], fun _ => 1, by decide, fun _ => Or.inl rfl, ?_⟩
    intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![0, 3, 2, 1], ![0, 3, 2, 1], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]
  · refine ⟨![2, 1, 0, 3], ![2, 1, 0, 3], ![1, ζ, 1, ζ], by decide, ?_, ?_⟩
    · intro i; fin_cases i <;> simp
    · intro i; fin_cases i <;> simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat]

lemma mulIdentity_1201 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (a b u : Fin 4 → F) (π : Fin 4 → Fin 4) (hb : ∀ i, b i = u i * a (π i))
    (hu : ∀ i, D (u i) = 0) (i j : Fin 4) : coordinateWronskian D b i j = u i * u j * coordinateWronskian D a (π i) (π j) := by
  simp only [coordinateWronskian, hb, Derivation.leibniz, hu, smul_eq_mul, mul_zero, add_zero]
  ring

lemma mulIdentityMapOneEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0)
    (q0 : Fin 3 × Bool) : maxWronskianRatio D w (subMemSubmodule a ζ q0) = maxWronskianRatio D w a := by
  obtain ⟨π, ρ, u, hπ, hu, hc⟩ := mulIdentity_1265 a ζ q0
  have hw : ∀ i, w (u i) = 1 := fun i => by
    rcases hu i with h | h
    · rw [h, map_one]
    · rw [h, oneIdentity_122 w ζ hζ]
  have hValuationEqOne : ∀ i, D (u i) = 0 := fun i => by
    rcases hu i with h | h
    · rw [h, Derivation.map_one_eq_zero]
    · rw [h, hD]
  have hp : ∀ i j, w (coordinateWronskian D (subMemSubmodule a ζ q0) i j) = w (coordinateWronskian D a (π i) (π j)) := fun i j => by
    rw [mulIdentity_1201 a _ u π hc hValuationEqOne, map_mul, map_mul, hw, hw, one_mul, one_mul]
  unfold maxWronskianRatio
  rw [oneIdentityMaxIdentityEq w a ζ hζ]
  congr 1
  apply le_antisymm
  · exact Finset.sup_le fun q _ => by
      rw [hp]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2))
        (Finset.mem_univ (π q.1, π q.2))
  · exact Finset.sup_le fun q _ => by
      have e : w (coordinateWronskian D a q.1 q.2) = w (coordinateWronskian D (subMemSubmodule a ζ q0) (ρ q.1) (ρ q.2)) := by
        rw [hp, hπ, hπ]
      rw [e]
      exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D (subMemSubmodule a ζ q0) q.1 q.2))
        (Finset.mem_univ (ρ q.1, ρ q.2))

lemma mulLeOne_29 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F)
    (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : w 2 ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1) :
    w (4 * δ ζ) ≤ 1 := by
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have haddImpl : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h) := fun g h => by
    have := hap.add g h; rwa [Nat.cast_ofNat] at this
  have h1 := oneIdentity_122 w ζ hζ
  have hEquivEqBy : w 2 ≤ 1 := h2.le
  have hValueNonneg : δ 0 = 0 := by
    have := hm 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at this
    exact (Valuation.zero_iff w).mp (le_antisymm this zero_le)
  have hδ1 : w (δ 1) ≤ w 2 := by
    have := hm 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [one_mul, one_mul]; ring
    rwa [e, Valuation.map_neg, map_one, mul_one, mul_one] at this
  have hInlIdentity_5 : w (δ (-1)) ≤ w 2 := by
    have := haddImpl 1 (-1)
    simp only [add_neg_cancel, hValueNonneg, map_one, Valuation.map_neg, max_self, mul_one] at this
    have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
    rw [e]
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ hδ1)
    rw [Valuation.map_neg]; exact this
  have e1 := hm ζ ζ
  have e2 := hm (ζ * ζ) (ζ * ζ)
  have e3Impl := hm (ζ * ζ * (ζ * ζ)) (ζ * ζ * (ζ * ζ))
  have hLogIdentity_13 : ζ * ζ * (ζ * ζ) * (ζ * ζ * (ζ * ζ)) = -1 := by rw [← hζ]; ring
  rw [hLogIdentity_13] at e3Impl
  simp only [map_mul, h1, mul_one] at e1 e2 e3Impl
  have key : 2 * ζ ^ 7 * (4 * δ ζ) = δ (-1)
      - (δ (-1) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * (ζ * ζ) * δ (ζ * ζ * (ζ * ζ)))
      - 2 * (ζ * ζ * (ζ * ζ)) * (δ (ζ * ζ * (ζ * ζ)) - ζ * ζ * δ (ζ * ζ) - ζ * ζ * δ (ζ * ζ))
      - 4 * (ζ * ζ * (ζ * ζ)) * (ζ * ζ) * (δ (ζ * ζ) - ζ * δ ζ - ζ * δ ζ) := by ring
  have hw2Impl : w (2 * ζ ^ 7 * (4 * δ ζ)) ≤ w 2 := by
    rw [key]
    have submoduleInProof_20 : w 4 ≤ 1 := by
      rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' hEquivEqBy hEquivEqBy
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ hInlIdentity_5 ?_) ?_) ?_
    · exact e3Impl
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_mul_right e2 _) (mul_le_of_le_one_right zero_le hEquivEqBy)
    · simp only [map_mul, h1, mul_one]
      exact le_trans (mul_le_of_le_one_left zero_le submoduleInProof_20) e1
  rw [show (2 : F) * ζ ^ 7 * (4 * δ ζ) = 2 * (ζ ^ 7 * (4 * δ ζ)) by ring, map_mul, map_mul,
    map_pow, h1, one_pow, one_mul] at hw2Impl
  calc w (4 * δ ζ) = (w 2)⁻¹ * (w 2 * w (4 * δ ζ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ memComplSingletonIff, one_mul]
    _ ≤ (w 2)⁻¹ * w 2 := mul_le_mul_right hw2Impl _
    _ = 1 := inv_mul_cancel₀ memComplSingletonIff

lemma maxBound_181 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (h2 : w 2 < 1) (memComplSingletonIff : w 2 ≠ 0)
    (a : Fin 4 → F) (ζ : F) (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (hn : maxCoordinateValuation w a ≠ 0)
    (q0 : Fin 3 × Bool) :
    w (scaledDifferentialMinor D δ (subMemSubmodule a ζ q0) 2) ≤ max (maxScaledMinorRatio D w δ a) (maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 3 := by
  set M := max (maxScaledMinorRatio D w δ a) (maxWronskianRatio D w a) * maxCoordinateValuation w a ^ 3 with hM
  have h1 := oneIdentity_122 w ζ hζ
  have hk : ∀ k, w (scaledDifferentialMinor D δ a k) ≤ M := fun k => by
    have := leSupMemUnivLe_7 (D := D) w δ a k
    unfold scaledMinorValuationRatio at this
    rw [div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))] at this
    exact le_trans this (mul_le_mul_left (le_max_left _ _) _)
  have hMaxEqBy : maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 ≤ M := mul_le_mul_left (le_max_right _ _) _
  have hp : ∀ x j l, w x ≤ maxCoordinateValuation w a → w (x * coordinateWronskian D a j l) ≤ M := fun x j l hx => by
    rw [map_mul]
    refine le_trans ?_ hMaxEqBy
    calc w x * w (coordinateWronskian D a j l) ≤ maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) :=
          mul_le_mul' hx (powBoundInProof_53 w a hn j l)
      _ = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [pow_succ' _ 2]; ac_rfl
  have h4 := mulLeOne_29 w δ hap h2 memComplSingletonIff ζ hζ
  have hB : ∀ i j l, w (4 * δ ζ * (ζ * (a i * coordinateWronskian D a j l))) ≤ M := fun i j l => by
    rw [map_mul, Valuation.map_mul w ζ, h1, one_mul]
    exact le_trans (mul_le_of_le_one_left zero_le h4) (hp _ j l (leSupMemUnivLe w a i))
  have hm : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h) := fun g h => by
    have := hap.mul g h; rwa [Nat.cast_ofNat] at this
  have h8Impl : w 8 ≤ 1 := (oneStrictBound_43 w h2).le
  have hE : ∀ i j l, w (4 * (ζ * ((δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * coordinateWronskian D a j l))) ≤ M :=
    fun i j l => by
      have e := hm ζ (a i)
      rw [h1, one_mul] at e
      rw [map_mul, map_mul, h1, one_mul, map_mul]
      refine le_trans ?_ hMaxEqBy
      calc w 4 * (w (δ (ζ * a i) - ζ * δ (a i) - a i * δ ζ) * w (coordinateWronskian D a j l))
          ≤ w 4 * ((w 2 * maxCoordinateValuation w a) * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2)) :=
            mul_le_mul_right (mul_le_mul' (le_trans e (mul_le_mul_right (leSupMemUnivLe w a i) _))
              (powBoundInProof_53 w a hn j l)) _
        _ = w 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) := by rw [mulIdentity_213, pow_succ' _ 2]; ac_rfl
        _ ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := mul_le_of_le_one_left zero_le h8Impl
  have hneg : ∀ k, w (-(ζ ^ 2 * scaledDifferentialMinor D δ a k)) ≤ M := fun k => by
    rw [Valuation.map_neg, map_mul, map_pow, h1, one_pow, one_mul]; exact hk k
  obtain ⟨k, s⟩ := q0
  fin_cases k <;> cases s
  · convert hk 2 using 3
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · convert hk 0 using 2
    exact matrixDetFinThreeEq δ a
  · convert hk 1 using 2
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, subMemSubmodule, resultantIffRoots, evalEqZero_3, Fin.succAbove]
  · convert hk 0 using 1
    rw [← Valuation.map_neg]
    congr 1
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, Fin.succAbove]
    ring
  · calc w (scaledDifferentialMinor D δ (subMemSubmodule a ζ _) 2) = w (-(ζ ^ 2 * scaledDifferentialMinor D δ a 2) + 4 * δ ζ * (ζ * (a 0 * coordinateWronskian D a 1 3)) +
          (4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 0 3)) -
            4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 0 1)))) := by
          congr 1
          simp only [scaledDifferentialMinor, addIdentity_717]
          simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, coordinateWronskian, Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 2) (hB 0 1 3))
          (Valuation.map_sub_le _ (hE 1 0 3) (hE 3 0 1))
  · calc w (scaledDifferentialMinor D δ (subMemSubmodule a ζ _) 2) = w (-(ζ ^ 2 * scaledDifferentialMinor D δ a 0) + 4 * δ ζ * (ζ * (a 2 * coordinateWronskian D a 3 1)) +
          (4 * (ζ * ((δ (ζ * a 3) - ζ * δ (a 3) - a 3 * δ ζ) * coordinateWronskian D a 2 1)) -
            4 * (ζ * ((δ (ζ * a 1) - ζ * δ (a 1) - a 1 * δ ζ) * coordinateWronskian D a 2 3)))) := by
          congr 1
          simp only [scaledDifferentialMinor, addIdentity_717]
          simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, coordinateWronskian, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove,
            Derivation.leibniz, hD]
          ring
      _ ≤ M := Valuation.map_add_le _ (Valuation.map_add_le _ (hneg 0) (hB 2 3 1))
          (Valuation.map_sub_le _ (hE 3 2 1) (hE 1 2 3))

theorem algebraMapIdentity_186 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hE0 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (detFinThree_13 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hJImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := by
    have ofMulPow_2 : (2 : F) ≠ 0 := by
      have := (algebraMap K F).injective.ne (two_ne_zero (α := K))
      rwa [map_ofNat, map_zero] at this
    exact (Valuation.ne_zero_iff _).mpr ofMulPow_2
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hn : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hNatDegreeStrictBound := detFinThree_13.choose_spec
  have he1 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) detFinThree_13.choose) = 1 :=
    le_antisymm (oneBound_480 _ _) (not_lt.mp fun h => hE0 ⟨_, h⟩)
  have hep := mulIdentityMapOneEq S.finsuppStrictBound a _ hζ hD detFinThree_13.choose
  have houseCoeff : ¬ ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) detFinThree_13.choose) := fun h => hInsertNotMem ⟨_, h⟩
  unfold ToMultisetCondition at houseCoeff
  rw [if_pos hNatDegreeStrictBound, not_and_or, not_lt, not_lt] at houseCoeff
  unfold xi2
  rw [dif_neg hInsertNotMem, dif_pos detFinThree_13, dif_neg hR0Impl, dif_neg hE0]
  apply withZeroRecZeroCoeEq_3
  rw [maxIdentity_233 S.finsuppStrictBound (S.w d) H]
  congr 1
  rw [max_eq_left hJImpl]
  set c := subMemSubmodule a (algebraMap K F z) detFinThree_13.choose with hCEqAdd
  set e := maxWronskianRatio D S.finsuppStrictBound a with hedef
  have hnc : maxCoordinateValuation S.finsuppStrictBound c ≠ 0 := by rw [hCEqAdd, oneIdentityMaxIdentityEq S.finsuppStrictBound a _ hζ]; exact hn
  have hmn0 : scaledMinorValuationRatio D S.finsuppStrictBound S.δ0 c 2 ≤ e := by
    unfold scaledMinorValuationRatio
    rw [hCEqAdd, oneIdentityMaxIdentityEq S.finsuppStrictBound a _ hζ, div_le_iff₀ (zero_lt_iff.mpr (pow_ne_zero _ hn))]
    refine le_trans (maxBound_181 S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity h2 memComplSingletonIff a _ hζ hD hn _) ?_
    rw [max_eq_right hJImpl]
  have hMulEqBy_105 : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ≤ e := by
    refine le_trans (maxBound_110 S.finsuppStrictBound S.δ0 (S.δ d) φ hc c hnc 2) (max_le hmn0 ?_)
    rw [hCEqAdd, hep]
    exact mul_le_of_le_one_left zero_le (oneStrictBound_43 S.finsuppStrictBound h2).le
  have hupImpl : max (firstWronskianRatio D S.finsuppStrictBound c * e) (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ^ 2) ≤ e ^ 2 := by
    refine max_le ?_ (pow_le_pow_left₀ zero_le hMulEqBy_105 2)
    rw [sq]
    exact mul_le_mul_left (unfoldDivLeIffLe_2 S.finsuppStrictBound a _ hζ hD hn _) _
  have hlowImpl : e ^ 2 ≤ max (firstWronskianRatio D S.finsuppStrictBound c * e) (scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) c 2 ^ 2) := by
    rcases houseCoeff with h | h
    · have hL := monotoneInProof_35 h
      rw [map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, mapDivMapPowEq_2 _ _ H, he1, map_one, one_mul] at hL
      have h' := xLeY_15 (supSupNonnegative _ hZImpl _) (supNonnegativeSup _ hZImpl _) hL
      rw [hep] at h'
      rw [sq]
      exact le_trans (mul_le_mul_left h' _) (le_max_left _ _)
    · have hL := monotoneInProof_35 h
      rw [map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H, mapDivMapPowEq_3 _ _ H, he1, map_one, one_mul] at hL
      have h' := xLeY_15 (supSupNonnegative _ hZImpl _) (supNonnegativeSup_2 _ hZImpl _ _ _) hL
      rw [hep] at h'
      exact le_trans (pow_le_pow_left₀ zero_le h' 2) (le_max_right _ _)
  rw [le_antisymm hupImpl hlowImpl, ← pow_mul]

lemma xEqY_113 {x y : Γ} (hx : Z x) (hy : Z y) (h : L x = L y) : x = y := by
  rcases lt_trichotomy x y with h' | h' | h'
  · exact absurd h (ne_of_lt (withZeroRecZeroCoeLt hx hy h'))
  · exact h'
  · exact absurd h (ne_of_gt (withZeroRecZeroCoeLt hy hx h'))

lemma xLeY_27 {x y c : Γ} (hc : c ≠ 0) (h : x * c ≤ y * c) : x ≤ y := by
  have := divEqMulInvMulLeMulLeftLe_4 (n := c) h
  rwa [mul_div_cancel_right₀ _ hc, mul_div_cancel_right₀ _ hc] at this

lemma finCasesNe (q : Fin 3 × Bool) : (P q).1 ≠ (P q).2 := by
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s <;> decide

lemma powIdentity_559 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (δ : F → F) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8)
    (h2 : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0)
    (i j : Fin 4) (hij : i ≠ j) : ∃ k l : Fin 4, ∃ ε : F, (ε = 1 ∨ ε = -1) ∧
      scaledDifferentialMinor D δ a i * a j ^ 7 = ε * (scaledDifferentialMinor D δ a j * a i ^ 7) +
        4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2)) *
          coordinateWronskian D a k l := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · refine ⟨3, 2, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (-4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨2, 3, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 2)*δ (a 3) + D (a 3)*δ (a 2))) * h1
      + (4*(-(a 2)*δ (a 3) + (a 3)*δ (a 2))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 3) + D (a 3)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 3) + (a 3)*δ (a 1))) * h2
  · refine ⟨0, 3, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 3) + D (a 3)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 3) + (a 3)*δ (a 0))) * h2
  · exact absurd rfl hij
  · refine ⟨0, 1, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · refine ⟨1, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 1)*δ (a 2) + D (a 2)*δ (a 1))) * h1
      + (4*(-(a 1)*δ (a 2) + (a 2)*δ (a 1))) * h2
  · refine ⟨0, 2, -1, Or.inr rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (-4*(-D (a 0)*δ (a 2) + D (a 2)*δ (a 0))) * h1
      + (4*(-(a 0)*δ (a 2) + (a 2)*δ (a 0))) * h2
  · refine ⟨1, 0, 1, Or.inl rfl, ?_⟩
    simp [scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian]
    linear_combination (4*(-D (a 0)*δ (a 1) + D (a 1)*δ (a 0))) * h1
      + (-4*(-(a 0)*δ (a 1) + (a 1)*δ (a 0))) * h2
  · exact absurd rfl hij

lemma powBoundInProof_1540 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (h1 : a 0 ^ 8 + a 3 ^ 8 = a 1 ^ 8 + a 2 ^ 8) :
    w (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) - a 2 ^ 7 * δ (a 2))) ≤
      maxCoordinateValuation w a ^ 8 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hR := (arithmeticAllDegreesForm K F w δ h2 hA).1 a h1
  have h4 : ∀ i, w (a i ^ 4) ≤ maxCoordinateValuation w a ^ 4 := fun i => by
    rw [map_pow]; exact pow_le_pow_left₀ zero_le (leSupMemUnivLe w a i) 4
  have hP : w (a 0 ^ 4 - a 1 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 1)
  have hQ : w (a 0 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation w a ^ 4 := Valuation.map_sub_le _ (h4 0) (h4 2)
  have hE : w (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ≤ maxCoordinateValuation w a ^ 4 :=
    Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_add_le _ (h4 0) (h4 3)) (h4 1))
      (h4 2)
  have e : (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2 = (a 0 ^ 4 - a 1 ^ 4) *
      (a 0 ^ 4 - a 2 ^ 4) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) * a 3 ^ 4 := by
    linear_combination (-1 / 2 : F) * h1
  have hLogIdentity_13 : maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4 = maxCoordinateValuation w a ^ 8 := by rw [← pow_add]
  have hX : w ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) ≤ maxCoordinateValuation w a ^ 8 := by
    rw [e]
    refine Valuation.map_add_le _ ?_ ?_
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hP hQ
    · rw [map_mul, ← hLogIdentity_13]; exact mul_le_mul' hE (h4 3)
  have hw : w 2 * maxCoordinateValuation w a ^ 8 ≤ maxCoordinateValuation w a ^ 8 := mul_le_of_le_one_left zero_le h2.le
  refine le_trans (le_of_eq (congrArg w (add_sub_cancel_right _
    ((a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2))).symm) ?_
  exact le_trans (Valuation.map_sub _ _ _) (max_le (le_trans hR hw) hX)

lemma mulLeOne_15 {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) : w (4 * δ ζ) ≤ 1 := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  set v : Fin 4 → F := ![1, 0, 0, ζ] with hvImpl
  have v0 : v 0 = 1 := rfl
  have v1 : v 1 = 0 := rfl
  have v2 : v 2 = 0 := rfl
  have v3 : v 3 = ζ := rfl
  have hPowEqOneLePow_6 : v 0 ^ 8 + v 3 ^ 8 = v 1 ^ 8 + v 2 ^ 8 := by rw [v0, v1, v2, v3, hζ]; ring
  have hR := (arithmeticAllDegreesForm K F w δ h2 hA).1 v hPowEqOneLePow_6
  have hValuationLeOne : maxCoordinateValuation w v = 1 := by
    rw [maxIdentity_208, v0, v1, v2, v3, map_one, map_zero, oneIdentity_122 w ζ hζ]; simp
  rw [v0, v1, v2, v3, hValuationLeOne] at hR
  have e2 : ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = ζ ^ 4 := by
    rw [div_eq_iff two_ne_zero]; linear_combination hζ
  have e : 4 * ((1 : F) ^ 7 * δ 1 + ζ ^ 7 * δ ζ - 0 ^ 7 * δ 0 - 0 ^ 7 * δ 0) +
      ((1 : F) ^ 4 + ζ ^ 4 - 0 ^ 4 - 0 ^ 4) ^ 2 / 2 = 4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4 := by
    rw [e2]; ring
  rw [e, one_pow, mul_one] at hR
  have hd1Impl : w (δ 1) ≤ 1 := by
    have hm := hA.mul 1 1
    rw [one_mul, one_mul, map_one, mul_one, Nat.cast_ofNat,
      show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at hm
    exact le_trans hm (by rw [mul_one]; exact h2.le)
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have hz1Impl := oneIdentity_122 w ζ hζ
  have hb : w (ζ ^ 7 * (4 * δ ζ)) ≤ 1 := by
    rw [show ζ ^ 7 * (4 * δ ζ) = (4 * δ 1 + ζ ^ 7 * (4 * δ ζ) + ζ ^ 4) - 4 * δ 1 - ζ ^ 4 by ring]
    refine Valuation.map_sub_le _ (Valuation.map_sub_le _ (le_trans hR h2.le) ?_) ?_
    · rw [map_mul]; exact mul_le_one' hOneBound_37 hd1Impl
    · rw [map_pow, hz1Impl, one_pow]
  rwa [map_mul, map_pow, hz1Impl, one_pow, one_mul] at hb

lemma mulBoundInProof_269 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) (ζ : F) (hζ : ζ ^ 8 = -1) (h4 : w (4 * δ ζ) ≤ 1) (x : F) :
    w (4 * (δ (ζ * x) - ζ * δ x)) ≤ w x := by
  have hm := hA.mul ζ x
  rw [Nat.cast_ofNat, oneIdentity_122 w ζ hζ, one_mul] at hm
  have hOneBound_37 : w 4 ≤ 1 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]; exact mul_le_one' h2.le h2.le
  have e : 4 * (δ (ζ * x) - ζ * δ x) =
      4 * (δ (ζ * x) - ζ * δ x - x * δ ζ) + x * (4 * δ ζ) := by ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [map_mul]
    calc w 4 * w (δ (ζ * x) - ζ * δ x - x * δ ζ) ≤ 1 * (1 * w x) :=
          mul_le_mul' hOneBound_37 (le_trans hm (mul_le_mul' h2.le le_rfl))
      _ = w x := by rw [one_mul, one_mul]
  · rw [map_mul]; exact mul_le_of_le_one_right zero_le h4

lemma mulLePow_137 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (a : Fin 4 → F) (hn : maxCoordinateValuation w a ≠ 0) (ζ : F) (hζ : ζ ^ 8 = -1)
    (x y : F) (i j k l : Fin 4) (hx : w x ≤ maxCoordinateValuation w a) (hy : w y ≤ maxCoordinateValuation w a) :
    w (ζ * (x * coordinateWronskian D a i j - y * coordinateWronskian D a k l)) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
  have e : maxCoordinateValuation w a * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by
    rw [pow_succ' _ 2]; ac_rfl
  rw [map_mul, oneIdentity_122 w ζ hζ, one_mul]
  refine Valuation.map_sub_le _ ?_ ?_
  · rw [map_mul, ← e]; exact mul_le_mul' hx (powBoundInProof_53 w a hn i j)
  · rw [map_mul, ← e]; exact mul_le_mul' hy (powBoundInProof_53 w a hn k l)

lemma powDistinct_23 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (w : Valuation F Γ) (δ : F → F) (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (ζ : F)
    (hζ : ζ ^ 8 = -1) (hD : D ζ = 0) (h4 : w (4 * δ ζ) ≤ 1) (hn : maxCoordinateValuation w a ≠ 0)
    (q : Fin 3 × Bool) : ∃ k : Fin 4, (P q).1 ≠ k ∧ (P q).2 ≠ k ∧ ∃ u E : F, w u = 1 ∧
      w E ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 ∧ scaledDifferentialMinor D δ (subMemSubmodule a ζ q) 2 = u * scaledDifferentialMinor D δ a k + E := by
  have hz1Impl := oneIdentity_122 w ζ hζ
  have ht : ∀ i, w (4 * (δ (ζ * a i) - ζ * δ (a i))) ≤ maxCoordinateValuation w a := fun i =>
    le_trans (mulBoundInProof_269 w δ h2 hA ζ hζ h4 (a i)) (leSupMemUnivLe w a i)
  have hu : w (-ζ ^ 2) = 1 := by rw [Valuation.map_neg, map_pow, hz1Impl, one_pow]
  have h0 : w (0 : F) ≤ maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 := by rw [map_zero]; exact zero_le
  have hm1 : w (-1 : F) = 1 := by rw [Valuation.map_neg, map_one]
  obtain ⟨i, s⟩ := q
  fin_cases i <;> cases s
  · refine ⟨2, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3]
  · refine ⟨0, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, matrixDetFinThreeEq]
  · refine ⟨1, by decide, by decide, 1, 0, map_one w, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨0, by decide, by decide, -1, 0, hm1, h0, ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove] <;> ring
  · refine ⟨2, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 1) - ζ * δ (a 1)) * coordinateWronskian D a 0 3 -
        4 * (δ (ζ * a 3) - ζ * δ (a 3)) * coordinateWronskian D a 0 1), hu,
      mulLePow_137 w a hn ζ hζ _ _ 0 3 0 1 (ht 1) (ht 3), ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian,
      Derivation.leibniz, hD] <;> ring
  · refine ⟨0, by decide, by decide, -ζ ^ 2,
      ζ * (4 * (δ (ζ * a 3) - ζ * δ (a 3)) * coordinateWronskian D a 2 1 -
        4 * (δ (ζ * a 1) - ζ * δ (a 1)) * coordinateWronskian D a 2 3), hu,
      mulLePow_137 w a hn ζ hζ _ _ 2 1 2 3 (ht 3) (ht 1), ?_⟩
    simp [subMemSubmodule, resultantIffRoots, evalEqZero_3, existsFrameFlat, scaledDifferentialMinor, deletedCoordinateMinor, Matrix.det_fin_three, Fin.succAbove, coordinateWronskian,
      Derivation.leibniz, hD] <;> ring

lemma charZeroCharZeroOfInjectiveAlgebraEq {K F : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field F]
    [Algebra K F] {D : Derivation K F F} (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (w : Valuation F Γ) (δ : F → F)
    (h2 : w 2 < 1) (hA : IsHomogeneousSubalgebraCondition 2 w δ) (a : Fin 4 → F) (ha : SubMatrixRelEqCases D a) (k : Fin 4)
    (hk : w (a k) = maxCoordinateValuation w a) (hJImpl : maxWronskianRatio D w a < maxScaledMinorRatio D w δ a) : scaledMinorValuationRatio D w δ a k = maxScaledMinorRatio D w δ a := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have hn : maxCoordinateValuation w a ≠ 0 := valueNeZero_157 w a ha.ne
  have hD2Impl : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) - a 1 ^ 7 * D (a 1) - a 2 ^ 7 * D (a 2) = 0 := by
    have e := congrArg D ha.eq
    simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at e
    norm_num at e
    linear_combination (1 / 8 : F) * e
  have hh := powBoundInProof_1540 (K := K) arithmeticAllDegreesForm w δ h2 hA a ha.eq
  have hPowEqPowLtOne_3 : w (a k ^ 7) = maxCoordinateValuation w a ^ 7 := by rw [map_pow, hk]
  have subNeZero : maxCoordinateValuation w a ^ 8 * (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3 * maxCoordinateValuation w a ^ 7 := by
    rw [mul_left_comm, ← pow_add, mul_assoc, ← pow_add]
  have key : ∀ j, scaledMinorValuationRatio D w δ a j ≤ max (scaledMinorValuationRatio D w δ a k) (maxWronskianRatio D w a) := by
    intro j
    by_cases hjk : j = k
    · rw [hjk]; exact le_max_left _ _
    obtain ⟨k', l', ε, hε, e⟩ := powIdentity_559 δ a ha.eq hD2Impl j k hjk
    have hSubMemPow : w ε = 1 := by
      rcases hε with rfl | rfl
      · exact map_one w
      · rw [Valuation.map_neg, map_one]
    have hm : w (scaledDifferentialMinor D δ a j) * maxCoordinateValuation w a ^ 7 ≤
        max (w (scaledDifferentialMinor D δ a k)) (maxWronskianRatio D w a * maxCoordinateValuation w a ^ 3) * maxCoordinateValuation w a ^ 7 := by
      rw [← hPowEqPowLtOne_3, ← map_mul, e]
      refine le_trans (Valuation.map_add _ _ _) (max_le ?_ ?_)
      · rw [map_mul, hSubMemPow, one_mul, map_mul, hPowEqPowLtOne_3, map_pow]
        exact mul_le_mul' (le_max_left _ _) (pow_le_pow_left₀ zero_le (leSupMemUnivLe w a j) 7)
      · rw [map_mul, hPowEqPowLtOne_3]
        refine le_trans (mul_le_mul' hh (powBoundInProof_53 w a hn k' l')) ?_
        rw [subNeZero]; exact mul_le_mul' (le_max_right _ _) le_rfl
    exact maxBound_89 (pow_ne_zero 3 hn) (xLeY_27 (pow_ne_zero 7 hn) hm)
  refine le_antisymm (leSupMemUnivLe_7 w δ a k) ?_
  have hj : maxScaledMinorRatio D w δ a ≤ max (scaledMinorValuationRatio D w δ a k) (maxWronskianRatio D w a) := Finset.sup_le fun j _ => key j
  rcases le_max_iff.mp hj with h | h
  · exact h
  · exact absurd h (not_le.mpr hJImpl)

theorem algebraMapIdentity_254 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (z : K) (d : S.Dir)
    (hz : z ^ 8 = -1) (ha : SubMatrixRelEqCases D a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (pderivInProof_11 : Choice)
    (hR0Impl : ¬ ∃ q, ToMultisetCondition D S.finsuppStrictBound S.δ0 (subMemSubmodule a (algebraMap K F z) q))
    (hInsertNotMem : ¬ ∃ q, ToMultisetCondition D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
    (hE0 : ¬ ∃ q, firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1)
    (detFinThree_13 : ∃ q, firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1)
    (hJImpl : maxWronskianRatio D S.finsuppStrictBound a < maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) :
    logLeNatAbs (xi2 D (S.w d) (S.δ d) a (algebraMap K F z)) = logLeNatAbs (xi2 D S.finsuppStrictBound S.δ0 a (algebraMap K F z)) := by
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hD : D (algebraMap K F z) = 0 := D.map_algebraMap z
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hc' : ∀ g, S.finsuppStrictBound (S.δ0 g - S.δ d g - (-φ) * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := by
    intro g
    rw [show S.δ0 g - S.δ d g - (-φ) * D g = -(S.δ d g - S.δ0 g - φ * D g) by ring,
      Valuation.map_neg]
    exact hc g
  have hn : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := valueNeZero_157 _ a ha.ne
  have hnd : maxCoordinateValuation (S.w d) a ≠ 0 := valueNeZero_157 _ a ha.ne
  unfold xi2
  rw [dif_neg hInsertNotMem, dif_pos detFinThree_13, dif_neg hR0Impl, dif_neg hE0]
  set q := detFinThree_13.choose with rangePolynomial_2
  have hNatDegreeStrictBound : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := detFinThree_13.choose_spec
  have hCardEqBy_9 := mulLeOne_15 (K := K) arithmeticAllDegreesForm (S.w d) (S.δ d) h2InProof_3 (S.ap d) (algebraMap K F z) hζ
  obtain ⟨k, hk1Impl, hk2Impl, u, E, hu, hE, hmi⟩ :=
    powDistinct_23 (S.w d) (S.δ d) h2InProof_3 (S.ap d) a (algebraMap K F z) hζ hD hCardEqBy_9 hnd q
  have hq := (iffOneIdentityUnfold (S.w d) a (algebraMap K F z) hζ hnd q).mp hNatDegreeStrictBound
  have factorialInProof_2 : S.w d (a k) = maxCoordinateValuation (S.w d) a := le_antisymm (leSupMemUnivLe _ a k) (not_lt.mp fun h =>
    aevalIdentity_8 (S.w d) a ha.eq hnd _ _ _ (finCasesNe q) hk1Impl hk2Impl hq.1 hq.2 h)
  have hk0Impl : S.finsuppStrictBound (a k) = maxCoordinateValuation S.finsuppStrictBound a :=
    xEqY_113 (hZImpl _) (supNonnegative_2 _ hZImpl a) (by rw [← H, factorialInProof_2, supIdentityEq_2 S.finsuppStrictBound (S.w d) H])
  have polynomialPadicAlgCl_2 := charZeroCharZeroOfInjectiveAlgebraEq arithmeticAllDegreesForm S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity a ha k hk0Impl hJImpl
  have hPowEqU : S.finsuppStrictBound 8 * maxWronskianRatio D S.finsuppStrictBound a < maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a :=
    lt_of_le_of_lt (mul_le_of_le_one_left zero_le (oneStrictBound_43 S.finsuppStrictBound h2).le) hJImpl
  have e1 := maxBound_110 S.finsuppStrictBound S.δ0 (S.δ d) φ hc a hn k
  have e2 := maxBound_110 S.finsuppStrictBound (S.δ d) S.δ0 (-φ) hc' a hn k
  rw [polynomialPadicAlgCl_2] at e1 e2
  have hmdImpl : scaledMinorValuationRatio D S.finsuppStrictBound (S.δ d) a k = maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a := by
    refine le_antisymm (le_trans e1 (max_le le_rfl hPowEqU.le)) ?_
    rcases le_max_iff.mp e2 with h | h
    · exact h
    · exact absurd h (not_le.mpr hPowEqU)
  have hnc : maxCoordinateValuation (S.w d) (subMemSubmodule a (algebraMap K F z) q) = maxCoordinateValuation (S.w d) a :=
    oneIdentityMaxIdentityEq _ a (algebraMap K F z) hζ q
  have b1Impl : scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2 ≤
      max (scaledMinorValuationRatio D (S.w d) (S.δ d) a k) (maxWronskianRatio D (S.w d) a) := by
    unfold scaledMinorValuationRatio
    rw [hnc]
    apply maxBound_89 (pow_ne_zero 3 hnd)
    rw [hmi]
    refine le_trans (Valuation.map_add _ _ _) (max_le_max ?_ hE)
    rw [map_mul, hu, one_mul]
  have b2Impl : scaledMinorValuationRatio D (S.w d) (S.δ d) a k ≤
      max (scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2) (maxWronskianRatio D (S.w d) a) := by
    unfold scaledMinorValuationRatio
    rw [hnc]
    apply maxBound_89 (pow_ne_zero 3 hnd)
    have e : scaledDifferentialMinor D (S.δ d) a k = u⁻¹ * (scaledDifferentialMinor D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2 - E) := by
      have hu0 : u ≠ 0 := fun h0 => by rw [h0, map_zero] at hu; exact zero_ne_one hu
      rw [hmi]; field_simp; ring
    rw [e, map_mul, map_inv₀, hu, inv_one, one_mul]
    exact le_trans (Valuation.map_sub _ _ _) (max_le_max le_rfl hE)
  have LT : L (maxWronskianRatio D (S.w d) a) < L (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    rw [mapDivMapPowEq S.finsuppStrictBound (S.w d) H]; exact withZeroRecZeroCoeLt (supSupNonnegative _ hZImpl a) (supInProof_4 _ hZImpl _ a) hJImpl
  have CardDetCondition : L (scaledMinorValuationRatio D (S.w d) (S.δ d) a k) = L (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    rw [mapDivMapPowEq_3 S.finsuppStrictBound (S.w d) H, hmdImpl]
  have submoduleInProof_33 : L (scaledMinorValuationRatio D (S.w d) (S.δ d) (subMemSubmodule a (algebraMap K F z) q) 2) = L (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) := by
    apply le_antisymm
    · have := monotoneInProof_35 b1Impl
      rw [maxIdentity_118, CardDetCondition] at this
      exact le_trans this (max_le le_rfl LT.le)
    · have := monotoneInProof_35 b2Impl
      rw [maxIdentity_118, CardDetCondition] at this
      rcases le_max_iff.mp this with h | h
      · exact h
      · exact absurd h (not_le.mpr LT)
  have SubMembershipMemPtsCondition : L (firstWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ≤ L (maxWronskianRatio D (S.w d) a) :=
    monotoneInProof_35 (unfoldDivLeIffLe_2 _ a (algebraMap K F z) hζ hD hnd q)
  apply withZeroRecZeroCoeEq_3
  rw [max_eq_right hJImpl.le]
  simp only [map_pow, maxIdentity_118, map_mul, submoduleInProof_33]
  have hle : L (firstWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) * L (maxWronskianRatio D (S.w d) a) ≤
      L (maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a) ^ 2 := by
    rw [sq]; exact mul_le_mul' (le_trans SubMembershipMemPtsCondition LT.le) LT.le
  rw [max_eq_right hle, ← pow_mul]


theorem zMembershipEqOrNe : RealRangeCondition := by
  intro K F _ _ _ _ _ D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 tendstoGtAtTop fractionRingAlgebraMap hPowIdentity_156
  have hζ : (algebraMap K F z) ^ 8 = -1 := by rw [← map_pow, hz, map_neg, map_one]
  have hZImpl : ∀ g, Z (S.finsuppStrictBound g) := fun g => withZeroRecZeroCoe (S.hPrimrecSuccEqZero g)
  have H : ∀ g, L (S.w d g) = L (S.finsuppStrictBound g) := fun g =>
    withZeroRecZeroCoeEq (by simp only [Valuation.zero_iff]) (S.size d g)
  have h2 : S.finsuppStrictBound 2 < 1 := by have := S.small; rwa [Nat.cast_ofNat] at this
  have h2InProof_3 : S.w d 2 < 1 := xLtY_7 (by
    rw [H, map_one]; simpa using withZeroRecZeroCoeLt (hZImpl 2) inrMapOne h2)
  obtain ⟨φ, hφ⟩ := S.compat d
  have hc : ∀ g, S.finsuppStrictBound (S.δ d g - S.δ0 g - φ * D g) ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound g := fun g => by
    have := hφ g; rwa [Nat.cast_ofNat] at this
  have hs : SubMatrixRelEqCases D (subMemSubmodule a (algebraMap K F z) q) := (pderivInProof_11 K F D S.finsuppStrictBound S.δ0 a _ h2 S.subgroupEquivIdentity hζ ha q).1
  have gam_3 : L (max ((pairedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) (weightedWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q))) =
      L (max ((pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))) := by
    simp only [maxIdentity_118, map_pow, map_mul, nonnegativeIdentity_28 _ _ H, mapDivMapPowEq _ _ H, mapDivMapMulEq _ _ H]
  unfold maxNonnegative_3
  rw [if_pos hPowIdentity_156]
  by_cases hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8
  · rw [if_pos hNbNonneg]
    have hA := powLeMax_20 D S.finsuppStrictBound S.δ0 (S.δ d) φ _ h2 hc hs tendstoGtAtTop hNbNonneg
    apply withZeroRecZeroCoeEq_3
    have e : L (S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) = L (S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) := by
      rw [map_pow, map_pow, H]
    rw [maxIdentity_118, gam_3, e, ← maxIdentity_118]
    congr 1
    apply maxIdentity_22 _ _ hA
    · calc S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q))
          = S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q) + (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q))) := by
            rw [add_sub_cancel]
        _ ≤ _ := S.finsuppStrictBound.map_add _ _
    · calc S.finsuppStrictBound (equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q))
          = S.finsuppStrictBound (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q) - equivPermLam_2 D S.δ0 (subMemSubmodule a (algebraMap K F z) q))) := by
            rw [sub_sub_cancel]
        _ ≤ _ := S.finsuppStrictBound.map_sub _ _
  · rw [if_neg hNbNonneg, max_eq_left (zero_le' : (0 : Γ) ≤ _)]
    have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1 := by
      by_contra h
      have he : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = 1 := le_antisymm (oneBound_480 _ _) (not_lt.mp h)
      have submoduleSubsetSpan := tendstoGtAtTop
      unfold ToMultisetCondition at submoduleSubsetSpan
      rw [if_neg h] at submoduleSubsetSpan
      exact hNbNonneg (by rw [he, one_pow]; exact submoduleSubsetSpan.2.1)
    have hLeAntisymmIdentity_6 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1 := xLtY_7 (by
      rw [mapDivMaxIdentityEq _ _ H, map_one]; simpa using withZeroRecZeroCoeLt (maxSupNonnegative _ hZImpl _) inrMapOne hEmNeZero)
    have hBd := powLeMax_17 K F D (S.w d) (S.δ d) _ arithmeticAllDegreesForm h2InProof_3 (S.ap d) hs fractionRingAlgebraMap hLeAntisymmIdentity_6 hPowIdentity_156
    have valuationInProof_93 : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8 := by
      refine le_antisymm ?_ (not_lt.mp hNbNonneg)
      by_contra hlt
      have h1 := withZeroRecZeroCoeLt (succPowSucc_15 (maxSupNonnegative _ hZImpl _) 8) (supNonnegative _ hZImpl _) (not_le.mp hlt)
      have h3 : L (eighthPowerGapRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ≤ L (firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) ^ 8) := monotoneInProof_35 hPowIdentity_156.le
      rw [mapDivMapPowEq_4 _ _ H, map_pow, mapDivMaxIdentityEq _ _ H, ← map_pow] at h3
      exact absurd h3 (not_le.mpr h1)
    have hm : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ≠ 0 := by
      intro h0; rw [h0] at valuationInProof_93
      exact (Valuation.ne_zero_iff _).mpr (sub_ne_zero.mpr hs.off.1) (by
        have := congrArg (· * maxCoordinateValuation S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 8) valuationInProof_93
        simp only [eighthPowerGapRatio, zero_pow (by norm_num : 8 ≠ 0), zero_mul] at this
        rwa [div_mul_cancel₀ _ (pow_ne_zero _ (valueNeZero_157 _ _ hs.ne))] at this)
    have h4 : S.finsuppStrictBound 4 ≤ 1 := by
      have e4 : (4 : F) = 2 * 2 := by norm_num
      rw [e4, map_mul]; exact mul_le_one' h2.le h2.le
    have hpos : weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) = (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 4 := by
      unfold weightedWronskianRatio
      rw [valuationInProof_93, max_eq_left (mul_le_of_le_one_left zero_le' h4),
        div_eq_iff (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hm))]
      simp only [mul_pow, ← pow_mul, ← pow_add]
      rw [mul_comm (firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) ^ 4), mul_assoc, ← pow_add]
    apply withZeroRecZeroCoeEq_3
    have hle : L (S.w d (equivPermLam_2 D (S.δ d) (subMemSubmodule a (algebraMap K F z) q)) ^ 2) ≤
        L (max ((pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) ^ 2) (weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q))) := by
      have := monotoneInProof_35 hBd
      have e2 : L ((firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D (S.w d) (subMemSubmodule a (algebraMap K F z) q)) ^ 4) = L (weightedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)) := by
        rw [hpos]; simp only [map_pow, map_mul, mapDivMaxIdentityEq _ _ H, mapDivMapPowEq _ _ H]
      rw [maxIdentity_118, gam_3, e2] at this
      exact le_trans this (max_le le_rfl (monotoneInProof_35 (le_max_right _ _)))
    rw [maxIdentity_118, gam_3, max_eq_left hle]

theorem algebraMapAlgebr : IsAlgClosedCharZeroCondition_11 := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem
  obtain ⟨q, hq⟩ := hInsertNotMem
  have hB := fun w δ c h2 hap hs hr hem hnb => powLeMax_17 K F D w δ c arithmeticAllDegreesForm h2 hap hs hr hem hnb
  by_cases hE0 : firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
  · by_cases hp : firstWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < firstPairValuationRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) * maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)
    · exact algebraMapIdentity_292 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq hB hE0 hp
    · exact algebraMapIdentity_263 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq hB hE0 hp
  · by_cases detFinThree_13 : firstPairValuationRatio (S.w d) (subMemSubmodule a (algebraMap K F z) q) < 1
    · exact algebraMapIdentity_272 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq hB hE0 detFinThree_13
    · by_cases hn : eighthPowerGapRatio S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < 1
      · by_cases ht : pairedWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q) < maxWronskianRatio D S.finsuppStrictBound (subMemSubmodule a (algebraMap K F z) q)
        · exact algebraMapIdentity_191 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq detFinThree_13 hn ht
        · exact algebraMapIdentity_175 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq detFinThree_13 hn ht
      · exact algebraMapIdentity_202 K F D S a z d q hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hq detFinThree_13 hn

theorem arithmeticCarrier_3 : ArithmeticCarrier_5 := by
  intro K F _ _ _ _ _ D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13
  by_cases hJImpl : maxScaledMinorRatio D S.finsuppStrictBound S.δ0 a ≤ maxWronskianRatio D S.finsuppStrictBound a
  · exact algebraMapIdentity_186 K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13 hJImpl
  · exact algebraMapIdentity_254 K F D S a z d hz ha arithmeticAllDegreesForm pderivInProof_11 hR0Impl hInsertNotMem hE0 detFinThree_13 (not_le.mp hJImpl)

end arithmeticCarrier_2

theorem arithmeticCarrier_2 : AlgPlaceMaxCondition := by
  exact arithmeticCarrier_2.detFinThree_9 arithmeticCarrier_2.zMembershipEqOrNe arithmeticCarrier_2.algebraMapAlgebr arithmeticCarrier_2.arithmeticCarrier_3

end Arithmetic.FourTermEighthPowers
