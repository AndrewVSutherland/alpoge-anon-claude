import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace ofRealEqZero

def submoduleInProof_19 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  2 * (a 1 / a 3) ^ 4 * lam D a ^ 2

def coeffGt {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  2 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a

def aevalIdentity_46 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (a : Fin 4 → F) : F :=
  lam D a * (coordinateWronskian D a 0 1 / (a 0 * a 1)) * (a 0 / a 1) ^ 8 * (a 1 / a 3) ^ 4

def Q {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (a : Fin 4 → F) : F :=
  submoduleInProof_19 D a * (coeffGt D δ a ^ 2 + coeffGt D δ a) + aevalIdentity_46 D a / 2

theorem ofLexIdentity_11 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (a : Γ) = (ofLex (Multiplicative.toAdd a)).1 := by
  simp [logLeNatAbs]

theorem primrecSuccEqOfLex_14 (a : Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (a : Γ) = -(ofLex (Multiplicative.toAdd a)).2 := by
  simp [primrecSucc]

theorem xEqY_104 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) :
    x = y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [ofLexIdentity_11, ofLexIdentity_11] at hl
  rw [primrecSuccEqOfLex_14, primrecSuccEqOfLex_14, neg_inj] at ho
  have h : ofLex (Multiplicative.toAdd a) = ofLex (Multiplicative.toAdd b) := Prod.ext hl ho
  exact congrArg _ (Multiplicative.toAdd.injective (ofLex.injective h))

theorem mulEqPrimrecSucc_13 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [← WithZero.coe_mul, ofLexIdentity_11, ofLexIdentity_11, ofLexIdentity_11, primrecSuccEqOfLex_14, primrecSuccEqOfLex_14,
    primrecSuccEqOfLex_14, toAdd_mul]
  exact ⟨rfl, neg_add _ _⟩

theorem primrecSuccIff_35 (x y : Γ) (hx : x ≠ 0) (hy : y ≠ 0) :
    x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x) := by
  induction x using WithZero.recZeroCoe with
  | zero => exact absurd rfl hx
  | coe a =>
  induction y using WithZero.recZeroCoe with
  | zero => exact absurd rfl hy
  | coe b =>
  rw [WithZero.coe_lt_coe, ofLexIdentity_11, ofLexIdentity_11, primrecSuccEqOfLex_14, primrecSuccEqOfLex_14, neg_lt_neg_iff,
    ← Multiplicative.toAdd_lt]
  exact Prod.Lex.lt_iff

theorem symbolLeMul_2 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) :
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y) ∧
    (∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x))) ∧
    (∀ d g (Y : Γ), primrecSucc Y = 0 → (S.finsuppStrictBound g < Y → S.w d g < Y) ∧ (Y < S.finsuppStrictBound g → Y < S.w d g)) ∧
    (∀ g, g ≠ 0 → (∀ d, S.w d g ≤ S.finsuppStrictBound g) →
      ∃ c : K, S.finsuppStrictBound (algebraMap K F c) = S.finsuppStrictBound g ∧ S.finsuppStrictBound (g - algebraMap K F c) < S.finsuppStrictBound g) ∧
    ∀ d g h, g ≠ 0 → h ≠ 0 → S.finsuppStrictBound (symbol D (S.δ d) g h - symbol D S.δ0 g h) ≤
      S.finsuppStrictBound 2 * max (S.finsuppStrictBound (D g / g)) (S.finsuppStrictBound (D h / h)) := by
  refine ⟨mulEqPrimrecSucc_13, primrecSuccIff_35, ?_, ?_, ?_⟩
  · intro d g Y hY
    by_cases hg : g = 0
    · subst hg
      simp only [map_zero]
      exact ⟨id, fun h => absurd h (not_lt_zero)⟩
    have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hd : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hl := S.size d g
    have ho := S.hPrimrecSuccEqZero g
    by_cases hY0Impl : Y = 0
    · subst hY0Impl
      exact ⟨fun h => absurd h (not_lt_zero), fun _ => zero_lt_iff.2 hd⟩
    constructor
    · intro h
      rw [primrecSuccIff_35 _ _ h0 hY0Impl, ho, hY] at h
      rw [primrecSuccIff_35 _ _ hd hY0Impl, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
    · intro h
      rw [primrecSuccIff_35 _ _ hY0Impl h0, ho, hY] at h
      rw [primrecSuccIff_35 _ _ hY0Impl hd, hl]
      rcases h with h | h
      · exact Or.inl h
      · exact absurd h.2 (lt_irrefl 0)
  · intro g hg hle
    obtain ⟨c0, hc0⟩ := S.scale g
    have h0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
    have hCoeffNeMapZero_2 : algebraMap K F c0 ≠ 0 := by
      intro h
      rw [h, map_zero] at hc0
      exact h0 hc0
    have hMulNonnegIdentity_16 : ∀ d, S.w d (algebraMap K F c0) = S.finsuppStrictBound g := by
      intro d
      refine xEqY_104 _ _ ((Valuation.ne_zero_iff _).2 hCoeffNeMapZero_2) h0 ?_ ?_
      · rw [S.size, hc0]
      · rw [S.const, S.hPrimrecSuccEqZero]
    have hreg : ∀ d, S.w d (g / algebraMap K F c0) ≤ 1 := by
      intro d
      rw [map_div₀, hMulNonnegIdentity_16]
      calc S.w d g / S.finsuppStrictBound g ≤ S.finsuppStrictBound g / S.finsuppStrictBound g := by
            rw [div_eq_mul_inv, div_eq_mul_inv]
            exact mul_le_mul_left (hle d) _
        _ = 1 := div_self h0
    obtain ⟨c1, hc1⟩ := S.regular _ hreg
    have hq : S.finsuppStrictBound (g / algebraMap K F c0) = 1 := by
      rw [map_div₀, ← hc0, div_self h0]
    have hAlgebraMapIdentity_285 : S.finsuppStrictBound (algebraMap K F c1) = 1 := by
      rw [← hq]
      refine Valuation.map_eq_of_sub_lt _ ?_
      rw [Valuation.map_sub_swap, hq]
      exact hc1
    refine ⟨c0 * c1, ?_, ?_⟩
    · rw [map_mul, map_mul, hAlgebraMapIdentity_285, mul_one, hc0]
    · have he : g - algebraMap K F (c0 * c1) =
          algebraMap K F c0 * (g / algebraMap K F c0 - algebraMap K F c1) := by
        rw [map_mul]
        field_simp
      rw [he, map_mul, ← hc0]
      calc S.finsuppStrictBound g * S.finsuppStrictBound (g / algebraMap K F c0 - algebraMap K F c1) < S.finsuppStrictBound g * 1 :=
            mul_lt_mul_of_pos_left hc1 (zero_lt_iff.2 h0)
        _ = S.finsuppStrictBound g := mul_one _
  · intro d g h hg hh
    obtain ⟨φ, hφ⟩ := S.compat d
    have h2 : S.finsuppStrictBound ((2 : ℕ) : F) = S.finsuppStrictBound 2 := by norm_num
    have key : symbol D (S.δ d) g h - symbol D S.δ0 g h =
        (S.δ d g - S.δ0 g - φ * D g) / g * (D h / h) -
          (S.δ d h - S.δ0 h - φ * D h) / h * (D g / g) := by
      unfold symbol
      field_simp
      ring
    have valuationLePow : ∀ x : F, x ≠ 0 → S.finsuppStrictBound ((S.δ d x - S.δ0 x - φ * D x) / x) ≤ S.finsuppStrictBound 2 := by
      intro x hx
      have hx0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
      rw [map_div₀, div_eq_mul_inv]
      calc S.finsuppStrictBound (S.δ d x - S.δ0 x - φ * D x) * (S.finsuppStrictBound x)⁻¹ ≤ S.finsuppStrictBound 2 * S.finsuppStrictBound x * (S.finsuppStrictBound x)⁻¹ := by
            refine mul_le_mul_left ?_ _
            rw [← h2]
            exact hφ x
        _ = S.finsuppStrictBound 2 := mul_inv_cancel_right₀ hx0 _
    rw [key]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_mul_left (valuationLePow g hg) _).trans (mul_le_mul_right (le_max_right _ _) _)
    · rw [map_mul]
      exact (mul_le_mul_left (valuationLePow h hh) _).trans (mul_le_mul_right (le_max_left _ _) _)

theorem primrecSuccIdentity_211
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y ∧ primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  obtain ⟨h1, h2⟩ := hmul (x / y) y (div_ne_zero hx hy) hy
  rw [div_mul_cancel₀ x hy] at h1 h2
  constructor <;> linarith

theorem primrecSuccIdentity_174
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y) :
    logLeNatAbs 1 = 0 ∧ primrecSucc 1 = 0 := by
  obtain ⟨h1, h2⟩ := hmul 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h1 h2
  constructor <;> linarith

theorem powEqPrimrecSucc_7
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    {x : Γ} (hx : x ≠ 0) (n : ℕ) : logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero => simpa using primrecSuccIdentity_174 hmul
  | succ n ih =>
    obtain ⟨h1, h2⟩ := hmul (x ^ n) x (pow_ne_zero n hx) hx
    rw [pow_succ, h1, h2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem xLtY_3
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x < logLeNatAbs y) : x < y :=
  (hlt x y hx hy).2 (Or.inl h)

theorem absurdNotLeLe
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  by_contra h'
  exact absurd h (not_le.2 (xLtY_3 hlt hy hx (not_le.mp h')))

theorem symbolLt
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (subgroupZMod_3 : primrecSucc x = primrecSucc y) (h : x < y) : logLeNatAbs x < logLeNatAbs y := by
  rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
  · exact h'
  · omega

theorem xEqY_71
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | ⟨-, h'⟩
    · linarith
    · omega

theorem maxIdentity_205
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : logLeNatAbs (max x y) = max (logLeNatAbs x) (logLeNatAbs y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (absurdNotLeLe hlt hx hy h)]
  · rw [max_eq_left h, max_eq_left (absurdNotLeLe hlt hy hx h)]

theorem primrecSuccEqZero_98 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (max x y) = 0 := by
  rcases max_choice x y with h | h <;> rw [h] <;> assumption

theorem univEqMax_3 (f : Fin 4 → Γ) :
    Finset.univ.sup f = max (max (f 0) (f 1)) (max (f 2) (f 3)) := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [Finset.sup_insert, max_assoc]

theorem valuationNeZeroIffEq_10 {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) (h : firstPairValuationRatio v a < 1) : smallerPairValuationRatio v a = firstPairValuationRatio v a ∧ firstPairValuationRatio v (existsFrameFlat a) = 1 := by
  have hv0Impl : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have hnA : maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    univEqMax_3 fun i => v (a i)
  have h23 : max (v (a 2)) (v (a 3)) ≠ 0 := hm _ _ (hv0Impl 2) (hv0Impl 3)
  have hlt1 : max (v (a 0)) (v (a 1)) < max (v (a 2)) (v (a 3)) := by
    by_contra hc
    have he : maxCoordinateValuation v a = max (v (a 0)) (v (a 1)) := by
      rw [hnA]; exact max_eq_left (not_lt.mp hc)
    have h01Impl : max (v (a 0)) (v (a 1)) ≠ 0 := hm _ _ (hv0Impl 0) (hv0Impl 1)
    have h1 : firstPairValuationRatio v a = 1 := by unfold firstPairValuationRatio; rw [he]; exact div_self h01Impl
    rw [h1] at h; exact lt_irrefl _ h
  constructor
  · unfold smallerPairValuationRatio firstPairValuationRatio; rw [min_eq_left (le_of_lt hlt1)]
  · have isIntegralInProof_183 : maxCoordinateValuation v (existsFrameFlat a) = max (max (v (a 2)) (v (a 3))) (max (v (a 0)) (v (a 1))) :=
      univEqMax_3 fun i => v (existsFrameFlat a i)
    unfold firstPairValuationRatio
    rw [isIntegralInProof_183, max_eq_left (le_of_lt hlt1)]
    exact div_self h23

theorem equivPermDistinct
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {F : Type} [Field F] (v finsuppStrictBound : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : eighthPowerDifference a ≠ 0) (M N : ℝ) (hM : M = max (logLeNatAbs (finsuppStrictBound (a 0))) (logLeNatAbs (finsuppStrictBound (a 1))))
    (hN : N = max M (max (logLeNatAbs (finsuppStrictBound (a 2))) (logLeNatAbs (finsuppStrictBound (a 3)))))
    (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (finsuppStrictBound g)) :
    maxCoordinateValuation v a ≠ 0 ∧ logLeNatAbs (maxCoordinateValuation v a) = N ∧ firstPairValuationRatio v a ≠ 0 ∧ logLeNatAbs (firstPairValuationRatio v a) = M - N ∧ eighthPowerGapRatio v a ≠ 0 ∧
      logLeNatAbs (eighthPowerGapRatio v a) = logLeNatAbs (finsuppStrictBound (eighthPowerDifference a)) - 8 * N := by
  have hv0Impl : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have h01Impl := hm _ _ (hv0Impl 0) (hv0Impl 1)
  have h23 := hm _ _ (hv0Impl 2) (hv0Impl 3)
  have hnA : maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    univEqMax_3 fun i => v (a i)
  have hn0Impl : maxCoordinateValuation v a ≠ 0 := by rw [hnA]; exact hm _ _ h01Impl h23
  have hMDivisibility_2 : logLeNatAbs (max (v (a 0)) (v (a 1))) = M := by
    rw [maxIdentity_205 hlt (hv0Impl 0) (hv0Impl 1), hvImpl, hvImpl, hM]
  have hGLeLamIdentity : logLeNatAbs (maxCoordinateValuation v a) = N := by
    rw [hnA, maxIdentity_205 hlt h01Impl h23, hMDivisibility_2, maxIdentity_205 hlt (hv0Impl 2) (hv0Impl 3), hvImpl, hvImpl, hN]
  have hb0Impl : v (eighthPowerDifference a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hp0 : maxCoordinateValuation v a ^ 8 ≠ 0 := pow_ne_zero 8 hn0Impl
  refine ⟨hn0Impl, hGLeLamIdentity, div_ne_zero h01Impl hn0Impl, ?_, div_ne_zero hb0Impl hp0, ?_⟩
  · unfold firstPairValuationRatio; rw [(primrecSuccIdentity_211 hmul h01Impl hn0Impl).1, hMDivisibility_2, hGLeLamIdentity]
  · unfold eighthPowerGapRatio; rw [(primrecSuccIdentity_211 hmul hb0Impl hp0).1, hvImpl, (powEqPrimrecSucc_7 hmul hn0Impl 8).1, hGLeLamIdentity]; norm_num

theorem primrecSuccIdentity_107
    (hmul : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y)
    {F : Type} [Field F] (v : Valuation F Γ) (a : Fin 4 → F) (ha : ∀ i, a i ≠ 0)
    (hbe : eighthPowerDifference a ≠ 0) (h0 : ∀ g, primrecSucc (v g) = 0) : primrecSucc (firstPairValuationRatio v a) = 0 ∧ primrecSucc (eighthPowerGapRatio v a) = 0 := by
  have hv0Impl : ∀ i, v (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (ha i)
  have hm : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → max x y ≠ 0 := fun x y hx hy => by
    rcases max_choice x y with h | h <;> rw [h] <;> assumption
  have h01Impl := hm _ _ (hv0Impl 0) (hv0Impl 1)
  have hnA : maxCoordinateValuation v a = max (max (v (a 0)) (v (a 1))) (max (v (a 2)) (v (a 3))) :=
    univEqMax_3 fun i => v (a i)
  have hn0Impl : maxCoordinateValuation v a ≠ 0 := by rw [hnA]; exact hm _ _ h01Impl (hm _ _ (hv0Impl 2) (hv0Impl 3))
  have hb0Impl : v (eighthPowerDifference a) ≠ 0 := (Valuation.ne_zero_iff v).2 hbe
  have hPrimrecSuccIdentity_5 : primrecSucc (max (v (a 0)) (v (a 1))) = 0 := primrecSuccEqZero_98 (h0 _) (h0 _)
  have hSqrtEqLeMulOfOneLeLeft : primrecSucc (maxCoordinateValuation v a) = 0 := by
    rw [hnA]; exact primrecSuccEqZero_98 hPrimrecSuccIdentity_5 (primrecSuccEqZero_98 (h0 _) (h0 _))
  constructor
  · unfold firstPairValuationRatio; rw [(primrecSuccIdentity_211 hmul h01Impl hn0Impl).2, hPrimrecSuccIdentity_5, hSqrtEqLeMulOfOneLeLeft]; rfl
  · unfold eighthPowerGapRatio
    rw [(primrecSuccIdentity_211 hmul hb0Impl (pow_ne_zero 8 hn0Impl)).2, h0, (powEqPrimrecSucc_7 hmul hn0Impl 8).2, hSqrtEqLeMulOfOneLeLeft]; rfl

theorem powIdentity_1162 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (v : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (ha : ∀ i, a i ≠ 0)
    (h : firstPairValuationRatio v a < 1) (hf : FullImpl D v δ a X) (hnb : eighthPowerGapRatio v a ≠ smallerPairValuationRatio v a ^ 8) :
    ToMultisetCondition D v δ a ∧ maxNonnegative_3 D v δ a = X ^ 2 ∧ maxNonnegativeNonnegative D v δ a ≤ v 2 * X ∧ v (equivPermLam_2 D δ a) = X := by
  obtain ⟨⟨s, hr, hz, hznImpl⟩, aMemB⟩ := hf
  cases s with
  | true =>
    exfalso
    have hs : resultantIffRoots true a = existsFrameFlat a := by simp [resultantIffRoots]
    have hnot : ¬ firstPairValuationRatio v (existsFrameFlat a) < 1 := by rw [(valuationNeZeroIffEq_10 v a ha h).2]; exact lt_irrefl 1
    rw [hs] at hr
    simp only [ToMultisetCondition, hnot, ↓reduceIte] at hr
    have haaImpl : existsFrameFlat (existsFrameFlat a) = a := by funext i; fin_cases i <;> rfl
    rw [haaImpl] at hr
    exact absurd hr.1 (ne_of_lt h)
  | false =>
    have hs : resultantIffRoots false a = a := by simp [resultantIffRoots]
    rw [hs] at hr hz hznImpl
    exact ⟨hr, hz, hznImpl, aMemB.resolve_left hnb⟩


theorem powIdentity_827 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a) :
    (∀ d, S.w d 2 < 1 ∧ firstPairValuationRatio (S.w d) a < 1 ∧ ToMultisetCondition D (S.w d) (S.δ d) a ∧
      maxNonnegative_3 D (S.w d) (S.δ d) a = X ^ 2 ∧ maxNonnegativeNonnegative D (S.w d) (S.δ d) a ≤ S.w d 2 * X ∧
      S.w d (equivPermLam_2 D (S.δ d) a) = X) ∧
    S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1) ∧ eighthPowerGapRatio S.finsuppStrictBound a = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 ∧ ToMultisetCondition D S.finsuppStrictBound S.δ0 a ∧
      maxNonnegative_3 D S.finsuppStrictBound S.δ0 a = X ^ 2 ∧ maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 a ≤ S.finsuppStrictBound 2 * X ∧ S.finsuppStrictBound (equivPermLam_2 D S.δ0 a) = X := by
  obtain ⟨hmul, hlt, -⟩ := symbolLeMul_2 K F D S
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha := aevalElim_16.ne
  have hbe : eighthPowerDifference a ≠ 0 := sub_ne_zero.mpr aevalElim_16.off.1
  obtain ⟨M, hM⟩ : ∃ M, M = max (logLeNatAbs (S.finsuppStrictBound (a 0))) (logLeNatAbs (S.finsuppStrictBound (a 1))) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = max M (max (logLeNatAbs (S.finsuppStrictBound (a 2))) (logLeNatAbs (S.finsuppStrictBound (a 3)))) := ⟨_, rfl⟩
  have heightLeFinrank := fun (v : Valuation F Γ) (hvImpl : ∀ g, logLeNatAbs (v g) = logLeNatAbs (S.finsuppStrictBound g)) =>
    equivPermDistinct hmul hlt v S.finsuppStrictBound a ha hbe M N hM hN hvImpl
  obtain ⟨-, -, he0, hle0, hb0Impl, hLogEqLeTrans_6⟩ := heightLeFinrank S.finsuppStrictBound fun _ => rfl
  obtain ⟨hoe, hobImpl⟩ := primrecSuccIdentity_107 hmul S.finsuppStrictBound a ha hbe S.hPrimrecSuccEqZero
  have honeImpl := primrecSuccIdentity_174 hmul
  have hsmImpl : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have h4 : (4 : F) ≠ 0 := by norm_num
  have hw2Impl : S.finsuppStrictBound 2 ≠ 0 := (Valuation.ne_zero_iff _).2 h2
  have hL2 : logLeNatAbs (S.finsuppStrictBound 2) < 0 := by
    have h := symbolLt hlt hw2Impl one_ne_zero (by rw [S.hPrimrecSuccEqZero, honeImpl.2]) hsmImpl
    rwa [honeImpl.1] at h
  have frameInProof_5 : logLeNatAbs (S.finsuppStrictBound 4) < 0 := by
    have memComplSingletonIff_2 : (4 : F) = 2 * 2 := by norm_num
    rw [memComplSingletonIff_2, map_mul, (hmul _ _ hw2Impl hw2Impl).1]; linarith
  have hMN : M - N < 0 := by
    have h := symbolLt hlt he0 one_ne_zero (by rw [hoe, honeImpl.2]) hem
    rwa [hle0, honeImpl.1] at h
  have hLeAntisymmIdentity_6 : ∀ d, firstPairValuationRatio (S.w d) a < 1 := fun d => by
    obtain ⟨-, -, he, hle, -, -⟩ := heightLeFinrank (S.w d) (S.size d)
    exact xLtY_3 hlt he one_ne_zero (by rw [hle, honeImpl.1]; exact hMN)
  have hbdImpl : ∀ v : Valuation F Γ, (∀ g, logLeNatAbs (v g) = logLeNatAbs (S.finsuppStrictBound g)) → firstPairValuationRatio v a < 1 →
      v 4 * smallerPairValuationRatio v a ^ 8 ≠ 0 ∧ logLeNatAbs (v 4 * smallerPairValuationRatio v a ^ 8) = logLeNatAbs (S.finsuppStrictBound 4) + 8 * (M - N) := by
    intro v hvImpl h
    obtain ⟨-, -, he, hle, -, -⟩ := heightLeFinrank v hvImpl
    have hOrderBound : v 4 ≠ 0 := (Valuation.ne_zero_iff _).2 h4
    rw [(valuationNeZeroIffEq_10 v a ha h).1]
    refine ⟨mul_ne_zero hOrderBound (pow_ne_zero 8 he), ?_⟩
    rw [(hmul _ _ hOrderBound (pow_ne_zero 8 he)).1, (powEqPrimrecSucc_7 hmul he 8).1, hle, hvImpl]; norm_num
  have hkeyImpl : logLeNatAbs (S.finsuppStrictBound (eighthPowerDifference a)) - 8 * N = logLeNatAbs (S.finsuppStrictBound 4) + 8 * (M - N) := by
    obtain ⟨hq0Impl, hLqNonneg⟩ := hbdImpl S.finsuppStrictBound (fun _ => rfl) hem
    obtain ⟨hNatDegreeStrictBound, hLogEqBy_77⟩ := hbdImpl (S.w d0) (S.size d0) (hLeAntisymmIdentity_6 d0)
    obtain ⟨-, -, -, -, hbd0, hSize_9⟩ := heightLeFinrank (S.w d0) (S.size d0)
    have hCoeffNeMapZero : ¬ eighthPowerGapRatio S.finsuppStrictBound a < S.finsuppStrictBound 4 * smallerPairValuationRatio S.finsuppStrictBound a ^ 8 := hn0Impl
    have hn' : eighthPowerGapRatio (S.w d0) a < S.w d0 4 * smallerPairValuationRatio (S.w d0) a ^ 8 := hn
    have i1Impl := absurdNotLeLe hlt hq0Impl hb0Impl (not_lt.mp hCoeffNeMapZero)
    have i2Impl := absurdNotLeLe hlt hbd0 hNatDegreeStrictBound (le_of_lt hn')
    rw [hLqNonneg, hLogEqLeTrans_6] at i1Impl
    rw [hLogEqBy_77, hSize_9] at i2Impl
    linarith
  have hnb : ∀ v : Valuation F Γ, (∀ g, logLeNatAbs (v g) = logLeNatAbs (S.finsuppStrictBound g)) → firstPairValuationRatio v a < 1 →
      eighthPowerGapRatio v a ≠ smallerPairValuationRatio v a ^ 8 := by
    intro v hvImpl h heq
    obtain ⟨-, -, he, hle, -, hlb⟩ := heightLeFinrank v hvImpl
    rw [(valuationNeZeroIffEq_10 v a ha h).1] at heq
    have hl := congrArg logLeNatAbs heq
    rw [hlb, (powEqPrimrecSucc_7 hmul he 8).1, hle] at hl
    push_cast at hl
    linarith
  have hc := powIdentity_1162 D S.finsuppStrictBound S.δ0 a X ha hem hflatImpl.2.2.1 (hnb S.finsuppStrictBound (fun _ => rfl) hem)
  have hPowIdentity_771 : eighthPowerGapRatio S.finsuppStrictBound a = S.finsuppStrictBound 4 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 := by
    obtain ⟨hq0Impl, hLqNonneg⟩ := hbdImpl S.finsuppStrictBound (fun _ => rfl) hem
    rw [(valuationNeZeroIffEq_10 S.finsuppStrictBound a ha hem).1] at hq0Impl hLqNonneg
    refine xEqY_71 hlt hb0Impl hq0Impl (by rw [hLogEqLeTrans_6, hLqNonneg]; linarith) ?_
    rw [hobImpl, (hmul _ _ ((Valuation.ne_zero_iff _).2 h4) (pow_ne_zero 8 he0)).2, S.hPrimrecSuccEqZero,
      (powEqPrimrecSucc_7 hmul he0 8).2, hoe]
    simp
  have h01Impl : S.finsuppStrictBound (a 0) = S.finsuppStrictBound (a 1) := by
    have hx0 : S.finsuppStrictBound (a 0) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 0)
    have hx1 : S.finsuppStrictBound (a 1) ≠ 0 := (Valuation.ne_zero_iff _).2 (ha 1)
    have p0 := (powEqPrimrecSucc_7 hmul hx0 8).1
    have p1 := (powEqPrimrecSucc_7 hmul hx1 8).1
    by_contra hNeInProof
    rcases lt_or_gt_of_ne hNeInProof with hl | hl
    · have hlg := symbolLt hlt hx0 hx1 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hl
      have h8Impl : S.finsuppStrictBound (a 0 ^ 8) < S.finsuppStrictBound (a 1 ^ 8) := by
        rw [map_pow, map_pow]
        exact xLtY_3 hlt (pow_ne_zero 8 hx0) (pow_ne_zero 8 hx1)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.finsuppStrictBound (eighthPowerDifference a) = S.finsuppStrictBound (a 1 ^ 8) := S.finsuppStrictBound.map_sub_eq_of_lt_right h8Impl
      rw [hb, map_pow, p1, hM, max_eq_right (le_of_lt hlg)] at hkeyImpl
      push_cast at hkeyImpl
      linarith
    · have hlg := symbolLt hlt hx1 hx0 (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hl
      have h8Impl : S.finsuppStrictBound (a 1 ^ 8) < S.finsuppStrictBound (a 0 ^ 8) := by
        rw [map_pow, map_pow]
        exact xLtY_3 hlt (pow_ne_zero 8 hx1) (pow_ne_zero 8 hx0)
          (by rw [p0, p1]; push_cast; linarith)
      have hb : S.finsuppStrictBound (eighthPowerDifference a) = S.finsuppStrictBound (a 0 ^ 8) := S.finsuppStrictBound.map_sub_eq_of_lt_left h8Impl
      rw [hb, map_pow, p0, hM, max_eq_left (le_of_lt hlg)] at hkeyImpl
      push_cast at hkeyImpl
      linarith
  refine ⟨fun d => ?_, h01Impl, hPowIdentity_771, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  have hd2Impl : S.w d 2 < 1 := xLtY_3 hlt ((Valuation.ne_zero_iff _).2 h2) one_ne_zero
    (by rw [S.size, honeImpl.1]; exact hL2)
  obtain ⟨r1, r2, addBound, zMod_4⟩ := powIdentity_1162 D (S.w d) (S.δ d) a X ha (hLeAntisymmIdentity_6 d) (hflatImpl.2.2.2 d)
    (hnb _ (S.size d) (hLeAntisymmIdentity_6 d))
  exact ⟨hd2Impl, hLeAntisymmIdentity_6 d, r1, r2, addBound, zMod_4⟩

theorem leAntisymmZeroLeLe_6 {x y : Γ} (hx : x ≠ 0) (h : x ≤ y) : logLeNatAbs x ≤ logLeNatAbs y := by
  have hy : y ≠ 0 := by
    rintro rfl; exact hx (le_antisymm h zero_le)
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe]
  have h' : Multiplicative.toAdd a ≤ Multiplicative.toAdd b := by
    exact_mod_cast h
  exact (Prod.Lex.le_iff'.mp h').1

theorem mulEqPrimrecSucc_17 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x * y) = logLeNatAbs x + logLeNatAbs y ∧ primrecSucc (x * y) = primrecSucc x + primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, toAdd_mul]
  constructor
  · rfl
  · show -((ofLex (Multiplicative.toAdd a)).2 + (ofLex (Multiplicative.toAdd b)).2) = _
    ring

theorem xEqY_91 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) :
    x = y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe, neg_inj] at hl ho
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  exact Prod.ext hl ho

theorem primrecSuccIdentity_131 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) :
    logLeNatAbs (x / y) = logLeNatAbs x - logLeNatAbs y ∧ primrecSucc (x / y) = primrecSucc x - primrecSucc y := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := mulEqPrimrecSucc_17 hq hy
  rw [div_mul_cancel₀ x hy] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem powEqPrimrecSucc_10 {x : Γ} (hx : x ≠ 0) (n : ℕ) :
    logLeNatAbs (x ^ n) = n * logLeNatAbs x ∧ primrecSucc (x ^ n) = n * primrecSucc x := by
  induction n with
  | zero =>
    have h := mulEqPrimrecSucc_17 (one_ne_zero : (1 : Γ) ≠ 0) one_ne_zero
    rw [one_mul] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  | succ n ih =>
    rw [pow_succ, (mulEqPrimrecSucc_17 (pow_ne_zero n hx) hx).1,
      (mulEqPrimrecSucc_17 (pow_ne_zero n hx) hx).2, ih.1, ih.2]
    push_cast
    constructor <;> ring

theorem primrecSuccEqZero_52 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x * y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simpa [h1] using hy
  rw [(mulEqPrimrecSucc_17 h0 h1).2, hx, hy, add_zero]

theorem primrecSuccEqZero_49 {x y : Γ} (hx : primrecSucc x = 0) (hy : primrecSucc y = 0) : primrecSucc (x / y) = 0 := by
  by_cases h0 : x = 0
  · simpa [h0] using hx
  by_cases h1 : y = 0
  · simp [h1, primrecSucc]
  rw [(primrecSuccIdentity_131 h0 h1).2, hx, hy, sub_zero]

theorem primrecSuccEqZero_142 {x : Γ} (hx : primrecSucc x = 0) (n : ℕ) : primrecSucc (x ^ n) = 0 := by
  induction n with
  | zero =>
    by_cases h0 : (1 : Γ) = 0
    · exact absurd h0 one_ne_zero
    have h := (mulEqPrimrecSucc_17 h0 h0).2
    rw [one_mul] at h
    simp only [pow_zero]; linarith
  | succ n ih => rw [pow_succ]; exact primrecSuccEqZero_52 ih hx

theorem supIdentity_26 {ι : Type} (s : Finset ι) (hs : s.Nonempty) (f g : ι → Γ)
    (hz : ∀ i, f i = 0 ↔ g i = 0) (hl : ∀ i, logLeNatAbs (f i) = logLeNatAbs (g i)) :
    (s.sup f = 0 ↔ s.sup g = 0) ∧ logLeNatAbs (s.sup f) = logLeNatAbs (s.sup g) := by
  obtain ⟨i, hi, hfi⟩ := Finset.exists_mem_eq_sup s hs f
  obtain ⟨j, hj, hgjImpl⟩ := Finset.exists_mem_eq_sup s hs g
  have hb : f j ≤ f i := hfi ▸ Finset.le_sup hj
  have ha : g i ≤ g j := hgjImpl ▸ Finset.le_sup hi
  rw [hfi, hgjImpl]
  by_cases h0 : f i = 0
  · have hFEqMvPolynomial : f j = 0 := le_antisymm (h0 ▸ hb) zero_le
    have hLeAntisymmDistinct : g j = 0 := (hz j).mp hFEqMvPolynomial
    simp [h0, hLeAntisymmDistinct]
  · have hgi : g i ≠ 0 := fun h => h0 ((hz i).mpr h)
    have hLeAntisymmDistinct : g j ≠ 0 := fun h => hgi (le_antisymm (h ▸ ha) zero_le)
    have hFEqMvPolynomial : f j ≠ 0 := fun h => hLeAntisymmDistinct ((hz j).mp h)
    refine ⟨⟨fun h => absurd h h0, fun h => absurd h hLeAntisymmDistinct⟩, ?_⟩
    have h1 := leAntisymmZeroLeLe_6 hFEqMvPolynomial hb
    have h2 := leAntisymmZeroLeLe_6 hgi ha
    rw [hl i] at h1 ⊢; rw [hl j] at h1
    linarith

theorem maxIdentity_144 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (max x y = 0 ↔ max x' y' = 0) ∧ logLeNatAbs (max x y) = logLeNatAbs (max x' y') := by
  have h := supIdentity_26 Finset.univ Finset.univ_nonempty (fun b : Bool => if b then x else y)
    (fun b => if b then x' else y') (by intro b; cases b <;> simp [hx.1, hy.1])
    (by intro b; cases b <;> simp [hx.2, hy.2])
  simpa [Fintype.univ_bool, max_comm] using h

theorem mulIdentity_1567 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x * y = 0 ↔ x' * y' = 0) ∧ logLeNatAbs (x * y) = logLeNatAbs (x' * y') := by
  refine ⟨by simp [mul_eq_zero, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(mulEqPrimrecSucc_17 h0 h1).1, (mulEqPrimrecSucc_17 h0Impl h1Impl).1, hx.2, hy.2]

theorem powIdentity_959 {x x' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x') (n : ℕ) :
    (x ^ n = 0 ↔ x' ^ n = 0) ∧ logLeNatAbs (x ^ n) = logLeNatAbs (x' ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using mulIdentity_1567 ih hx

theorem iffDivEqZeroIffH0 {x y x' y' : Γ} (hx : (x = 0 ↔ x' = 0) ∧ logLeNatAbs x = logLeNatAbs x')
    (hy : (y = 0 ↔ y' = 0) ∧ logLeNatAbs y = logLeNatAbs y') :
    (x / y = 0 ↔ x' / y' = 0) ∧ logLeNatAbs (x / y) = logLeNatAbs (x' / y') := by
  refine ⟨by simp [div_eq_zero_iff, hx.1, hy.1], ?_⟩
  by_cases h0 : x = 0
  · have : x' = 0 := hx.1.mp h0
    simp [h0, this]
  by_cases h1 : y = 0
  · have : y' = 0 := hy.1.mp h1
    simp [h1, this]
  have h0Impl : x' ≠ 0 := fun h => h0 (hx.1.mpr h)
  have h1Impl : y' ≠ 0 := fun h => h1 (hy.1.mpr h)
  rw [(primrecSuccIdentity_131 h0 h1).1, (primrecSuccIdentity_131 h0Impl h1Impl).1, hx.2, hy.2]

theorem xEqPow_8 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a)
    (hb : maxNonnegative_3 D (S.w d0) (S.δ d0) a ≤ (S.w d0 2 * (firstPairValuationRatio (S.w d0) a * maxWronskianRatio D (S.w d0) a) ^ 2) ^ 2) :
    X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnb, -, hz0Impl, -, -⟩ := powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  obtain ⟨-, -, -, distMvPolynomial, -, -⟩ := hdir d0
  obtain ⟨hX, hPrimrecSuccEqZero_3, -⟩ := hflatImpl
  have hw : ∀ g, (S.w d0 g = 0 ↔ S.finsuppStrictBound g = 0) ∧ logLeNatAbs (S.w d0 g) = logLeNatAbs (S.finsuppStrictBound g) :=
    fun g => ⟨by simp, S.size d0 g⟩
  have hSupIdentityIdentity := supIdentity_26 Finset.univ Finset.univ_nonempty (fun i => S.w d0 (a i))
    (fun i => S.finsuppStrictBound (a i)) (fun i => (hw _).1) (fun i => (hw _).2)
  have naturalInProof_68 : (firstPairValuationRatio (S.w d0) a = 0 ↔ firstPairValuationRatio S.finsuppStrictBound a = 0) ∧ logLeNatAbs (firstPairValuationRatio (S.w d0) a) = logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) :=
    iffDivEqZeroIffH0 (maxIdentity_144 (hw _) (hw _)) hSupIdentityIdentity
  have hunitInProof_4 : (maxWronskianRatio D (S.w d0) a = 0 ↔ maxWronskianRatio D S.finsuppStrictBound a = 0) ∧ logLeNatAbs (maxWronskianRatio D (S.w d0) a) = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) :=
    iffDivEqZeroIffH0 (supIdentity_26 Finset.univ Finset.univ_nonempty _ _ (fun q => (hw _).1)
      (fun q => (hw _).2)) (powIdentity_959 hSupIdentityIdentity 2)
  have schemeInProof_21 := mulIdentity_1567 (hw 2) (powIdentity_959 (mulIdentity_1567 naturalInProof_68 hunitInProof_4) 2)
  have ha0 : S.finsuppStrictBound (a 0) ≠ 0 := by simpa using aevalElim_16.ne 0
  have hnA : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0)
    (Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)))
  have hM : max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr ha0) (le_max_left _ _))
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound a ≠ 0 := div_ne_zero hM hnA
  have hplImpl : S.finsuppStrictBound (coordinateWronskian D a 0 1) ≠ 0 := by simpa using aevalElim_16.atTopAlgebraMap 0 1 (by decide)
  have hValueNeZero_27 : maxWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    refine div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.mpr hplImpl) ?_)) (pow_ne_zero _ hnA)
    exact Finset.le_sup (f := fun q : Fin 4 × Fin 4 => S.finsuppStrictBound (coordinateWronskian D a q.1 q.2))
      (Finset.mem_univ ((0 : Fin 4), (1 : Fin 4)))
  have hbe : S.finsuppStrictBound (eighthPowerDifference a) ≠ 0 := by
    simpa [eighthPowerDifference, sub_eq_zero] using aevalElim_16.off.1
  have hNbNonneg : eighthPowerGapRatio S.finsuppStrictBound a ≠ 0 := div_ne_zero hbe (pow_ne_zero _ hnA)
  have h2 : S.finsuppStrictBound 2 ≠ 0 := by simp
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = firstPairValuationRatio S.finsuppStrictBound a := by
    have hlt : max (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) < maxCoordinateValuation S.finsuppStrictBound a :=
      (div_lt_one₀ (zero_lt_iff.mpr hnA)).mp hem
    unfold smallerPairValuationRatio firstPairValuationRatio
    rw [min_eq_left]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => S.finsuppStrictBound (a i))
    have hi' : maxCoordinateValuation S.finsuppStrictBound a = S.finsuppStrictBound (a i) := hi
    fin_cases i
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_left _ _))
    · exact absurd (hi' ▸ hlt) (not_lt.mpr (le_max_right _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_left _ _))
    · exact le_trans hlt.le (hi'.le.trans (le_max_right _ _))
  have hL : L = maxWronskianRatio D S.finsuppStrictBound a / firstPairValuationRatio S.finsuppStrictBound a := by
    rw [← hst.1]; unfold inlIdentityInr; rw [hscImpl]
  have hL0Impl : L ≠ 0 := hL ▸ div_ne_zero hValueNeZero_27 hEmNeZero
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have hAlgebraMapEqLL : logLeNatAbs L = logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) - logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) := hL ▸ (primrecSuccIdentity_131 hValueNeZero_27 hEmNeZero).1
  have hAddIdentity_227 : logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound a) = 2 * logLeNatAbs (S.finsuppStrictBound 2) + 8 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) := by
    rw [hnb, h4, (mulEqPrimrecSucc_17 (mul_ne_zero h2 h2) (pow_ne_zero _ hEmNeZero)).1,
      (mulEqPrimrecSucc_17 h2 h2).1, (powEqPrimrecSucc_10 hEmNeZero 8).1]
    push_cast; ring
  have hpos : weightedWronskianRatio D S.finsuppStrictBound a ≤ X ^ 2 := by
    rw [← hz0Impl]; unfold maxNonnegative_3; exact le_max_of_le_left (le_max_right _ _)
  have hLogEqMulPos : logLeNatAbs (weightedWronskianRatio D S.finsuppStrictBound a) = 4 * logLeNatAbs (maxWronskianRatio D S.finsuppStrictBound a) + logLeNatAbs (eighthPowerGapRatio S.finsuppStrictBound a) -
      4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) := by
    unfold weightedWronskianRatio
    rw [← hnb, max_self,
      (primrecSuccIdentity_131 (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
        (mul_ne_zero (pow_ne_zero _ hEmNeZero) hNbNonneg)).1,
      (mulEqPrimrecSucc_17 (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg)).1,
      (mulEqPrimrecSucc_17 (pow_ne_zero _ hEmNeZero) hNbNonneg).1, (powEqPrimrecSucc_10 hValueNeZero_27 4).1,
      (powEqPrimrecSucc_10 hNbNonneg 2).1, (powEqPrimrecSucc_10 hEmNeZero 4).1]
    push_cast; ring
  have hPosDefEqSelfOfNhds : weightedWronskianRatio D S.finsuppStrictBound a ≠ 0 := by
    unfold weightedWronskianRatio
    rw [← hnb, max_self]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ hValueNeZero_27) (pow_ne_zero _ hNbNonneg))
      (mul_ne_zero (pow_ne_zero _ hEmNeZero) hNbNonneg)
  have hlo := leAntisymmZeroLeLe_6 hPosDefEqSelfOfNhds hpos
  rw [(powEqPrimrecSucc_10 hX 2).1, hLogEqMulPos, hAddIdentity_227] at hlo
  have hupImpl := hb
  rw [distMvPolynomial] at hupImpl
  have hPolynomialGtAlgebraMap : S.w d0 2 * (firstPairValuationRatio (S.w d0) a * maxWronskianRatio D (S.w d0) a) ^ 2 ≠ 0 := by
    intro h
    rw [h, zero_pow two_ne_zero] at hupImpl
    exact pow_ne_zero 2 hX (le_antisymm hupImpl zero_le)
  have hhi := leAntisymmZeroLeLe_6 (pow_ne_zero _ hX) hupImpl
  rw [(powEqPrimrecSucc_10 hX 2).1, (powEqPrimrecSucc_10 hPolynomialGtAlgebraMap 2).1, schemeInProof_21.2,
    (mulEqPrimrecSucc_17 h2 (pow_ne_zero _ (mul_ne_zero hEmNeZero hValueNeZero_27))).1,
    (powEqPrimrecSucc_10 (mul_ne_zero hEmNeZero hValueNeZero_27) 2).1, (mulEqPrimrecSucc_17 hEmNeZero hValueNeZero_27).1] at hhi
  have hPrimrecSuccIdentity_49 : ∀ {ι : Type} (f : ι → F) (s : Finset ι), primrecSucc (s.sup fun i => S.finsuppStrictBound (f i)) = 0 := by
    intro ι f s
    rcases s.eq_empty_or_nonempty with hs | hs
    · simp [hs, primrecSucc]
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup s hs (fun i => S.finsuppStrictBound (f i))
    rw [hi]; exact S.hPrimrecSuccEqZero _
  have hPrimrecSuccIdentity_40 : primrecSucc (firstPairValuationRatio S.finsuppStrictBound a) = 0 := by
    unfold firstPairValuationRatio
    refine primrecSuccEqZero_49 ?_ (hPrimrecSuccIdentity_49 a Finset.univ)
    rcases max_choice (S.finsuppStrictBound (a 0)) (S.finsuppStrictBound (a 1)) with h | h <;> rw [h] <;> exact S.hPrimrecSuccEqZero _
  have hPrimrecSuccIdentity_37 : primrecSucc (maxWronskianRatio D S.finsuppStrictBound a) = 0 := by
    unfold maxWronskianRatio
    exact primrecSuccEqZero_49 (hPrimrecSuccIdentity_49 (fun q : Fin 4 × Fin 4 => coordinateWronskian D a q.1 q.2) Finset.univ)
      (primrecSuccEqZero_142 (hPrimrecSuccIdentity_49 a Finset.univ) 2)
  have hFinrankEqBy_5 : primrecSucc L = 0 := hL ▸ primrecSuccEqZero_49 hPrimrecSuccIdentity_37 hPrimrecSuccIdentity_40
  have hY0Impl : S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 (pow_ne_zero _ hEmNeZero)) (pow_ne_zero _ hL0Impl)
  have hLLeY : logLeNatAbs (S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) =
      logLeNatAbs (S.finsuppStrictBound 2) + 4 * logLeNatAbs (firstPairValuationRatio S.finsuppStrictBound a) + 2 * logLeNatAbs L := by
    rw [(mulEqPrimrecSucc_17 (mul_ne_zero h2 (pow_ne_zero _ hEmNeZero)) (pow_ne_zero _ hL0Impl)).1,
      (mulEqPrimrecSucc_17 h2 (pow_ne_zero _ hEmNeZero)).1, (powEqPrimrecSucc_10 hEmNeZero 4).1,
      (powEqPrimrecSucc_10 hL0Impl 2).1]
    push_cast; ring
  have hAboveEqAboveBound : primrecSucc (S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) = 0 :=
    primrecSuccEqZero_52 (primrecSuccEqZero_52 (S.hPrimrecSuccEqZero 2) (primrecSuccEqZero_142 hPrimrecSuccIdentity_40 4)) (primrecSuccEqZero_142 hFinrankEqBy_5 2)
  refine xEqY_91 hX hY0Impl ?_ (by rw [hPrimrecSuccEqZero_3, hAboveEqAboveBound])
  rw [hLLeY, hAlgebraMapEqLL]
  push_cast at hlo hhi
  linarith

theorem lamIdentity_66 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8) :
    w (a 0) = w (a 1) ∧ w (a 2) = maxCoordinateValuation w a ∧ w (a 3) = maxCoordinateValuation w a ∧ w (lam D a) * firstPairValuationRatio w a = maxWronskianRatio D w a ∧
      w (coordinateWronskian D a 2 3) ≤ max (firstPairValuationRatio w a ^ 6 * w (coordinateWronskian D a 0 1)) (eighthPowerGapRatio w a * w (lam D a) * maxCoordinateValuation w a ^ 2) := by
  unfold ToMultisetCondition at hradImpl
  simp only [hem, ↓reduceIte] at hradImpl
  have hIdealMembershipEqDiscr := hradImpl.1
  clear hradImpl
  unfold firstPairValuationRatio eighthPowerGapRatio at hb ⊢
  unfold firstPairValuationRatio at hem
  unfold firstWronskianRatio firstPairValuationRatio maxWronskianRatio at hIdealMembershipEqDiscr
  unfold maxWronskianRatio
  set N := maxCoordinateValuation w a with hXIdentity_2
  set T := Finset.univ.sup fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2) with hTdef
  have hNeInProof := aevalElim_16.ne
  have hle : ∀ i, w (a i) ≤ N := fun i => Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have hpos : ∀ i, 0 < w (a i) := fun i => (Valuation.pos_iff w).2 (hNeInProof i)
  have hNpos : 0 < N := lt_of_lt_of_le (hpos 0) (hle 0)
  have inlInr : N ≠ 0 := hNpos.ne'
  have hmxImpl : max (w (a 0)) (w (a 1)) < N := (div_lt_one₀ hNpos).1 hem
  have hb' : w (eighthPowerDifference a) < w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
    have h1 := (div_lt_iff₀ (pow_pos hNpos 8)).1 hb
    have e : w 2 * (max (w (a 0)) (w (a 1)) / N) ^ 8 * N ^ 8 =
        w 2 * max (w (a 0)) (w (a 1)) ^ 8 := by
      field_simp
    rwa [e] at h1
  have hB : w (eighthPowerDifference a) < max (w (a 0)) (w (a 1)) ^ 8 :=
    lt_of_lt_of_le hb' (mul_le_of_le_one_left zero_le h2.le)
  have h01Impl : w (a 0) = w (a 1) := by
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · have e : w (eighthPowerDifference a) = w (a 1) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_right h.le] at hB
      exact lt_irrefl _ hB
    · have e : w (eighthPowerDifference a) = w (a 0) ^ 8 := by
        unfold eighthPowerDifference
        rw [Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ h zero_le (by norm_num)
      rw [e, max_eq_left h.le] at hB
      exact lt_irrefl _ hB
  have hM : max (w (a 0)) (w (a 1)) = w (a 0) := by rw [h01Impl, max_self]
  rw [hM] at hb' hB hmxImpl hIdealMembershipEqDiscr ⊢
  have heq : eighthPowerDifference a = a 2 ^ 8 - a 3 ^ 8 := by
    unfold eighthPowerDifference
    linear_combination aevalElim_16.eq
  have hBN : w (eighthPowerDifference a) < N ^ 8 := lt_trans hB (pow_lt_pow_left₀ hmxImpl zero_le (by norm_num))
  have h23 : w (a 2) = N ∧ w (a 3) = N := by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (a i))
    have hi' : N = w (a i) := hi
    fin_cases i
    · change N = w (a 0) at hi'
      rw [hi'] at hmxImpl
      exact absurd hmxImpl (lt_irrefl _)
    · change N = w (a 1) at hi'
      rw [hi', ← h01Impl] at hmxImpl
      exact absurd hmxImpl (lt_irrefl _)
    · change N = w (a 2) at hi'
      refine ⟨hi'.symm, ?_⟩
      by_contra h
      have hlt : w (a 3) < w (a 2) := hi' ▸ lt_of_le_of_ne (hle 3) h
      have e : w (eighthPowerDifference a) = w (a 2) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_left, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
    · change N = w (a 3) at hi'
      refine ⟨?_, hi'.symm⟩
      by_contra h
      have hlt : w (a 2) < w (a 3) := hi' ▸ lt_of_le_of_ne (hle 2) h
      have e : w (eighthPowerDifference a) = w (a 3) ^ 8 := by
        rw [heq, Valuation.map_sub_eq_of_lt_right, Valuation.map_pow]
        rw [Valuation.map_pow, Valuation.map_pow]
        exact pow_lt_pow_left₀ hlt zero_le (by norm_num)
      rw [e, ← hi'] at hBN
      exact lt_irrefl _ hBN
  have ofMulPow_2 : (2 : F) ≠ 0 := by
    intro h
    rw [h, map_zero, zero_mul] at hb'
    exact not_lt_zero hb'
  have h8Impl : (8 : F) ≠ 0 := by
    have : (8 : F) = 2 ^ 3 := by norm_num
    rw [this]
    exact pow_ne_zero 3 ofMulPow_2
  have hd0Impl := congrArg D aevalElim_16.eq
  simp only [Derivation.leibniz_pow, map_add, smul_eq_mul, nsmul_eq_mul] at hd0Impl
  have hd : a 0 ^ 7 * D (a 0) + a 3 ^ 7 * D (a 3) = a 1 ^ 7 * D (a 1) + a 2 ^ 7 * D (a 2) := by
    apply mul_left_cancel₀ h8Impl
    linear_combination hd0Impl
  have hI : a 1 * a 2 ^ 7 * coordinateWronskian D a 2 3 = a 3 * a 0 ^ 7 * coordinateWronskian D a 0 1 - eighthPowerDifference a * coordinateWronskian D a 3 1 := by
    unfold coordinateWronskian eighthPowerDifference
    linear_combination (a 1 * a 3) * hd - (a 1 * D (a 3)) * aevalElim_16.eq
  have hc : 0 < w (a 0) * N ^ 7 := mul_pos (hpos 0) (pow_pos hNpos 7)
  have hw : w (coordinateWronskian D a 2 3) * (w (a 0) * N ^ 7) ≤
      max (N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1)) (w (eighthPowerDifference a) * w (coordinateWronskian D a 3 1)) := by
    have h := Valuation.map_sub w (a 3 * a 0 ^ 7 * coordinateWronskian D a 0 1) (eighthPowerDifference a * coordinateWronskian D a 3 1)
    rw [← hI] at h
    simp only [Valuation.map_mul, Valuation.map_pow, h23.1, h23.2, ← h01Impl] at h
    rw [mul_comm]
    exact h
  have hlam : w (lam D a) = w (coordinateWronskian D a 3 1) / (w (a 0) * N) := by
    unfold lam
    rw [Valuation.map_div, Valuation.map_mul, ← h01Impl, h23.2]
  have hInlInrDistinct : w (a 0) ≠ 0 := (hpos 0).ne'
  have h5 : w (coordinateWronskian D a 2 3) ≤ max ((w (a 0) / N) ^ 6 * w (coordinateWronskian D a 0 1))
      (w (eighthPowerDifference a) / N ^ 8 * w (lam D a) * N ^ 2) := by
    have eXImpl : (w (a 0) / N) ^ 6 * w (coordinateWronskian D a 0 1) * (w (a 0) * N ^ 7) =
        N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1) := by
      field_simp
    have mvPolynomialInProof_12 : w (eighthPowerDifference a) / N ^ 8 * w (lam D a) * N ^ 2 * (w (a 0) * N ^ 7) =
        w (eighthPowerDifference a) * w (coordinateWronskian D a 3 1) := by
      rw [hlam]
      field_simp
    rcases le_max_iff.1 hw with h | h
    · apply le_max_of_le_left
      rw [← mul_le_mul_iff_of_pos_right hc, eXImpl]
      exact h
    · apply le_max_of_le_right
      rw [← mul_le_mul_iff_of_pos_right hc, mvPolynomialInProof_12]
      exact h
  have hSymbol_32 : w (coordinateWronskian D a 3 1) ≤ T :=
    Finset.le_sup (f := fun q : Fin 4 × Fin 4 => w (coordinateWronskian D a q.1 q.2)) (Finset.mem_univ (3, 1))
  have hPowBound_94 : w (coordinateWronskian D a 0 1) * N < w (a 0) * T := by
    have h := mul_lt_mul_of_pos_right hIdealMembershipEqDiscr (pow_pos hNpos 3)
    have e1 : w (coordinateWronskian D a 0 1) / N ^ 2 * N ^ 3 = w (coordinateWronskian D a 0 1) * N := by
      field_simp
    have e2 : w (a 0) / N * (T / N ^ 2) * N ^ 3 = w (a 0) * T := by
      field_simp
    rwa [e1, e2] at h
  have hTeqImpl : w (coordinateWronskian D a 3 1) = T := by
    refine le_antisymm hSymbol_32 ?_
    by_contra hlt
    rw [not_le] at hlt
    have hLtOfLtOfLeIdentity : 0 < T := lt_of_le_of_lt zero_le hlt
    have hanti : ∀ i j, w (coordinateWronskian D a j i) = w (coordinateWronskian D a i j) := by
      intro i j
      rw [show coordinateWronskian D a j i = -coordinateWronskian D a i j by unfold coordinateWronskian; ring, Valuation.map_neg]
    have hdiag : ∀ i, w (coordinateWronskian D a i i) = 0 := by
      intro i
      rw [show coordinateWronskian D a i i = 0 by unfold coordinateWronskian; ring, map_zero]
    have hAlgebraMapAlgebraicClosure : w (coordinateWronskian D a 0 1) < T := by
      have h : w (coordinateWronskian D a 0 1) * N < T * N := by
        refine lt_of_lt_of_le hPowBound_94 ?_
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left (hle 0) zero_le
      exact (mul_lt_mul_iff_of_pos_right hNpos).1 h
    have hPowIdentity_46 : w (coordinateWronskian D a 1 3) < T := by
      rw [hanti]
      exact hlt
    have hUc : w (a 0) ^ 8 * T ≤ T * (w (a 0) * N ^ 7) := by
      have e : w (a 0) ^ 8 = w (a 0) * w (a 0) ^ 7 := by rw [← pow_succ']
      rw [mul_comm, e]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le (hle 0) 7) zero_le) zero_le
    have hLtOfLeOfLtIdentity_3 : w (coordinateWronskian D a 2 3) < T := by
      have extInProof : N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1) < w (a 0) ^ 8 * T := by
        calc N * w (a 0) ^ 7 * w (coordinateWronskian D a 0 1) = w (a 0) ^ 7 * (w (coordinateWronskian D a 0 1) * N) := by
              ac_rfl
          _ < w (a 0) ^ 7 * (w (a 0) * T) := mul_lt_mul_of_pos_left hPowBound_94 (pow_pos (hpos 0) 7)
          _ = w (a 0) ^ 8 * T := by rw [← mul_assoc, ← pow_succ]
      have h31 : 0 < w (coordinateWronskian D a 3 1) := (Valuation.pos_iff w).2 (aevalElim_16.atTopAlgebraMap 3 1 (by decide))
      have hU2Impl : w (eighthPowerDifference a) * w (coordinateWronskian D a 3 1) < w (a 0) ^ 8 * T :=
        mul_lt_mul hB hSymbol_32 h31 zero_le
      have h : w (coordinateWronskian D a 2 3) * (w (a 0) * N ^ 7) < T * (w (a 0) * N ^ 7) :=
        lt_of_le_of_lt hw (max_lt (lt_of_lt_of_le extInProof hUc) (lt_of_lt_of_le hU2Impl hUc))
      exact (mul_lt_mul_iff_of_pos_right hc).1 h
    have hLeTransIdentity_58 : w (coordinateWronskian D a 1 2) < T := by
      have rel : coordinateWronskian D a 1 2 * a 3 = -(coordinateWronskian D a 2 3 * a 1) - coordinateWronskian D a 3 1 * a 2 := by
        unfold coordinateWronskian
        ring
      have h : w (coordinateWronskian D a 1 2) * N < T * N := by
        have e := congrArg w rel
        rw [Valuation.map_mul, h23.2] at e
        rw [e]
        apply Valuation.map_sub_lt
        · rw [Valuation.map_neg, Valuation.map_mul, ← h01Impl]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hLtOfLeOfLtIdentity_3 (hle 0) zero_le hNpos
        · rw [Valuation.map_mul, h23.1]
          exact mul_lt_mul_of_pos_right hlt hNpos
      exact (mul_lt_mul_iff_of_pos_right hNpos).1 h
    have hAlgebraMapAlgebraicClosure_2 : w (coordinateWronskian D a 0 2) < T := by
      have rel : coordinateWronskian D a 0 2 * a 1 = coordinateWronskian D a 0 1 * a 2 + coordinateWronskian D a 1 2 * a 0 := by
        unfold coordinateWronskian
        ring
      have h : w (coordinateWronskian D a 0 2) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← h01Impl] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.1, mul_comm T]
          exact hPowBound_94
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right hLeTransIdentity_58 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have hByIdentity_105 : w (coordinateWronskian D a 0 3) < T := by
      have rel : coordinateWronskian D a 0 3 * a 1 = coordinateWronskian D a 0 1 * a 3 + coordinateWronskian D a 1 3 * a 0 := by
        unfold coordinateWronskian
        ring
      have h : w (coordinateWronskian D a 0 3) * w (a 0) < T * w (a 0) := by
        have e := congrArg w rel
        rw [Valuation.map_mul, ← h01Impl] at e
        rw [e]
        apply Valuation.map_add_lt
        · rw [Valuation.map_mul, h23.2, mul_comm T]
          exact hPowBound_94
        · rw [Valuation.map_mul]
          exact mul_lt_mul_of_pos_right hPowIdentity_46 (hpos 0)
      exact (mul_lt_mul_iff_of_pos_right (hpos 0)).1 h
    have hallImpl : ∀ q : Fin 4 × Fin 4, w (coordinateWronskian D a q.1 q.2) < T := by
      rintro ⟨i, j⟩
      fin_cases i <;> fin_cases j <;>
        first
        | exact hAlgebraMapAlgebraicClosure | exact hAlgebraMapAlgebraicClosure_2 | exact hByIdentity_105 | exact hLeTransIdentity_58 | exact hPowIdentity_46 | exact hLtOfLeOfLtIdentity_3 | exact hlt
        | (rw [hanti]; first | exact hAlgebraMapAlgebraicClosure | exact hAlgebraMapAlgebraicClosure_2 | exact hByIdentity_105 | exact hLeTransIdentity_58 | exact hLtOfLeOfLtIdentity_3)
        | (rw [hdiag]; exact hLtOfLtOfLeIdentity)
    have h : T < T :=
      (Finset.sup_lt_iff (s := Finset.univ) (lt_of_le_of_lt bot_le hlt)).2 (fun q _ => hallImpl q)
    exact lt_irrefl T h
  refine ⟨h01Impl, h23.1, h23.2, ?_, h5⟩
  rw [hlam, hTeqImpl]
  field_simp

theorem mulLtMax (t em maxWronskianRatio firstWronskianRatio scaledMinorValuationRatio nb X r wl : Γ) (ht : t < 1) (hem : em < 1) (hEmNeZero : em ≠ 0)
    (hep : maxWronskianRatio ≠ 0) (hpn0 : firstWronskianRatio ≠ 0) (hClosedBallMembership : X ≠ 0) (hnb : nb < t ^ 2 * em ^ 8)
    (hpn : firstWronskianRatio < em * maxWronskianRatio) (hX : t * (em * maxWronskianRatio) ^ 2 < X)
    (hE1 : maxWronskianRatio * firstWronskianRatio ≤ t * X ∨ maxWronskianRatio * firstWronskianRatio ≤ em ^ 7 * scaledMinorValuationRatio ^ 2 ∨ maxWronskianRatio * firstWronskianRatio ≤ nb * em * maxWronskianRatio ^ 2)
    (hE2Impl : scaledMinorValuationRatio ^ 2 ≤ t * X ∨ scaledMinorValuationRatio ^ 2 ≤ em * maxWronskianRatio * firstWronskianRatio)
    (hr : r ≤ em ^ 6 * firstWronskianRatio ∨ r ≤ nb * wl) (hwl : wl * em = maxWronskianRatio) :
    scaledMinorValuationRatio * em * maxWronskianRatio < X ∧ max firstWronskianRatio r * maxWronskianRatio < X := by
  have hUnderIdentity : 0 < X := zero_lt_iff.2 hClosedBallMembership
  have hemp : 0 < em := zero_lt_iff.2 hEmNeZero
  have hZeroLtIffIdentity_14 : 0 < maxWronskianRatio := zero_lt_iff.2 hep
  have ecInProof_2 : X * (t * (em * maxWronskianRatio) ^ 2) < X ^ 2 := by
    rw [pow_two X]; exact mul_lt_mul_of_pos_left hX hUnderIdentity
  have g1 : scaledMinorValuationRatio * em * maxWronskianRatio < X := by
    refine lt_of_not_ge fun h => ?_
    have hX2 : X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := by
      calc X ^ 2 ≤ (scaledMinorValuationRatio * em * maxWronskianRatio) ^ 2 := pow_le_pow_left₀ zero_le h 2
        _ = scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := by simp only [pow_two]; ac_rfl
    rcases hE2Impl with h2 | h2
    · have : X ^ 2 ≤ X * (t * (em * maxWronskianRatio) ^ 2) :=
        calc X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := hX2
          _ ≤ (t * X) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h2 le_rfl
          _ = X * (t * (em * maxWronskianRatio) ^ 2) := by ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this ecInProof_2)
    rcases hE1 with h1 | h1 | h1
    · have : X ^ 2 ≤ X * (t * (em * maxWronskianRatio) ^ 2) :=
        calc X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := hX2
          _ ≤ (em * maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h2 le_rfl
          _ = em * ((maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2) := by ac_rfl
          _ ≤ 1 * ((t * X) * (em * maxWronskianRatio) ^ 2) := mul_le_mul' hem.le (mul_le_mul' h1 le_rfl)
          _ = X * (t * (em * maxWronskianRatio) ^ 2) := by rw [one_mul]; ac_rfl
      exact lt_irrefl _ (lt_of_le_of_lt this ecInProof_2)
    · have hpos : 0 < maxWronskianRatio * firstWronskianRatio := zero_lt_iff.2 (mul_ne_zero hep hpn0)
      have h8Impl : em ^ 8 < 1 := pow_lt_one₀ zero_le hem (by norm_num)
      have : maxWronskianRatio * firstWronskianRatio < maxWronskianRatio * firstWronskianRatio :=
        calc maxWronskianRatio * firstWronskianRatio ≤ em ^ 7 * scaledMinorValuationRatio ^ 2 := h1
          _ ≤ em ^ 7 * (em * maxWronskianRatio * firstWronskianRatio) := mul_le_mul' le_rfl h2
          _ = em ^ 8 * (maxWronskianRatio * firstWronskianRatio) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < 1 * (maxWronskianRatio * firstWronskianRatio) := mul_lt_mul_of_pos_right h8Impl hpos
          _ = maxWronskianRatio * firstWronskianRatio := one_mul _
      exact lt_irrefl _ this
    · have hp : firstWronskianRatio ≤ nb * em * maxWronskianRatio := by
        refine le_of_mul_le_mul_left ?_ hZeroLtIffIdentity_14
        calc maxWronskianRatio * firstWronskianRatio ≤ nb * em * maxWronskianRatio ^ 2 := h1
          _ = maxWronskianRatio * (nb * em * maxWronskianRatio) := by simp only [pow_two]; ac_rfl
      have hY : 0 < (em * maxWronskianRatio) ^ 4 := pow_pos (mul_pos hemp hZeroLtIffIdentity_14) 4
      have : X ^ 2 < X ^ 2 :=
        calc X ^ 2 ≤ scaledMinorValuationRatio ^ 2 * (em * maxWronskianRatio) ^ 2 := hX2
          _ ≤ (em * maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h2 le_rfl
          _ ≤ (em * maxWronskianRatio * (nb * em * maxWronskianRatio)) * (em * maxWronskianRatio) ^ 2 :=
            mul_le_mul' (mul_le_mul' le_rfl hp) le_rfl
          _ = nb * (em * maxWronskianRatio) ^ 4 := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ < (t ^ 2 * em ^ 8) * (em * maxWronskianRatio) ^ 4 := mul_lt_mul_of_pos_right hnb hY
          _ ≤ (t ^ 2 * 1) * (em * maxWronskianRatio) ^ 4 :=
            mul_le_mul' (mul_le_mul' le_rfl (pow_le_one' hem.le 8)) le_rfl
          _ = (t * (em * maxWronskianRatio) ^ 2) ^ 2 := by simp only [pow_succ, pow_zero, one_mul, mul_one]; ac_rfl
          _ < X ^ 2 := pow_lt_pow_left₀ hX zero_le two_ne_zero
      exact lt_irrefl _ this
  have g2 : firstWronskianRatio * maxWronskianRatio < X := by
    refine lt_of_not_ge fun h => ?_
    rcases hE1 with h1 | h1 | h1
    · have : X < X :=
        calc X ≤ firstWronskianRatio * maxWronskianRatio := h
          _ = maxWronskianRatio * firstWronskianRatio := mul_comm _ _
          _ ≤ t * X := h1
          _ < 1 * X := mul_lt_mul_of_pos_right ht hUnderIdentity
          _ = X := one_mul X
      exact lt_irrefl _ this
    · have hg : (scaledMinorValuationRatio * em * maxWronskianRatio) ^ 2 < X ^ 2 := pow_lt_pow_left₀ g1 zero_le two_ne_zero
      have h7 : 0 < em ^ 7 := pow_pos hemp 7
      have : X * (em * maxWronskianRatio) ^ 2 < X * (em * maxWronskianRatio) ^ 2 :=
        calc X * (em * maxWronskianRatio) ^ 2 ≤ (maxWronskianRatio * firstWronskianRatio) * (em * maxWronskianRatio) ^ 2 :=
            mul_le_mul' (by rwa [mul_comm]) le_rfl
          _ ≤ (em ^ 7 * scaledMinorValuationRatio ^ 2) * (em * maxWronskianRatio) ^ 2 := mul_le_mul' h1 le_rfl
          _ = em ^ 7 * (scaledMinorValuationRatio * em * maxWronskianRatio) ^ 2 := by simp only [pow_two]; ac_rfl
          _ < em ^ 7 * X ^ 2 := mul_lt_mul_of_pos_left hg h7
          _ = X * (em ^ 7 * X) := by simp only [pow_two]; ac_rfl
          _ ≤ X * (em ^ 7 * (firstWronskianRatio * maxWronskianRatio)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl h)
          _ ≤ X * (em ^ 7 * (em * maxWronskianRatio * maxWronskianRatio)) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (mul_le_mul' hpn.le le_rfl))
          _ = X * ((em * maxWronskianRatio) ^ 2 * em ^ 6) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ X * ((em * maxWronskianRatio) ^ 2 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' le_rfl (pow_le_one' hem.le 6))
          _ = X * (em * maxWronskianRatio) ^ 2 := by rw [mul_one]
      exact lt_irrefl _ this
    · have hq : 0 < em * maxWronskianRatio ^ 2 := mul_pos hemp (pow_pos hZeroLtIffIdentity_14 2)
      have : X < X :=
        calc X ≤ firstWronskianRatio * maxWronskianRatio := h
          _ = maxWronskianRatio * firstWronskianRatio := mul_comm _ _
          _ ≤ nb * em * maxWronskianRatio ^ 2 := h1
          _ = nb * (em * maxWronskianRatio ^ 2) := mul_assoc _ _ _
          _ < (t ^ 2 * em ^ 8) * (em * maxWronskianRatio ^ 2) := mul_lt_mul_of_pos_right hnb hq
          _ = t * (em * maxWronskianRatio) ^ 2 * (t * em ^ 7) := by simp only [pow_succ, pow_zero, one_mul]; ac_rfl
          _ ≤ t * (em * maxWronskianRatio) ^ 2 * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 7))
          _ = t * (em * maxWronskianRatio) ^ 2 := by rw [mul_one, mul_one]
          _ < X := hX
      exact lt_irrefl _ this
  refine ⟨g1, ?_⟩
  rcases le_total firstWronskianRatio r with hpr | hpr
  · rw [max_eq_right hpr]
    rcases hr with h3 | h3
    · calc r * maxWronskianRatio ≤ (em ^ 6 * firstWronskianRatio) * maxWronskianRatio := mul_le_mul' h3 le_rfl
        _ ≤ (1 * firstWronskianRatio) * maxWronskianRatio := mul_le_mul' (mul_le_mul' (pow_le_one' hem.le 6) le_rfl) le_rfl
        _ = firstWronskianRatio * maxWronskianRatio := by rw [one_mul]
        _ < X := g2
    · refine lt_of_mul_lt_mul_left (a := em) ?_ zero_le
      calc em * (r * maxWronskianRatio) ≤ em * (nb * wl * maxWronskianRatio) := mul_le_mul' le_rfl (mul_le_mul' h3 le_rfl)
        _ = nb * maxWronskianRatio * (wl * em) := by ac_rfl
        _ = nb * maxWronskianRatio ^ 2 := by rw [hwl, pow_two, mul_assoc]
        _ < (t ^ 2 * em ^ 8) * maxWronskianRatio ^ 2 := mul_lt_mul_of_pos_right hnb (pow_pos hZeroLtIffIdentity_14 2)
        _ = em * (t * (em * maxWronskianRatio) ^ 2) * (t * em ^ 5) := by
            simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ em * (t * (em * maxWronskianRatio) ^ 2) * (1 * 1) :=
            mul_le_mul' le_rfl (mul_le_mul' ht.le (pow_le_one' hem.le 5))
        _ = em * (t * (em * maxWronskianRatio) ^ 2) := by rw [mul_one, mul_one]
        _ < em * X := mul_lt_mul_of_pos_left hX hemp
  · rw [max_eq_left hpr]; exact g2

theorem xBound_26 (x y1Impl y2 hRLeY u v1 v2 v3 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 (max v2 v3))
    (hu : u = x * c) (h1 : v1 ≤ y1Impl * c) (h2 : v2 = y2 * c) (h3 : v3 = hRLeY * c) :
    x ≤ y1Impl ∨ x ≤ y2 ∨ x ≤ hRLeY := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  rcases le_max_iff.1 h' with h'' | h''
  · exact Or.inr (Or.inl (le_of_mul_le_mul_right (hu ▸ h2 ▸ h'') hcp))
  · exact Or.inr (Or.inr (le_of_mul_le_mul_right (hu ▸ h3 ▸ h'') hcp))

theorem xBound_30 (x y1Impl y2 u v1 v2 c : Γ) (hc : c ≠ 0) (h : u ≤ max v1 v2)
    (hu : u = x * c) (h1 : v1 ≤ y1Impl * c) (h2 : v2 = y2 * c) : x ≤ y1Impl ∨ x ≤ y2 := by
  have hcp : 0 < c := zero_lt_iff.2 hc
  rcases le_max_iff.1 h with h' | h'
  · exact Or.inl (le_of_mul_le_mul_right (hu ▸ h'.trans h1) hcp)
  · exact Or.inr (le_of_mul_le_mul_right (hu ▸ h2 ▸ h') hcp)

theorem unfoldMatrixEq_14 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) : scaledDifferentialMinor D δ (existsFrameFlat a) 0 = scaledDifferentialMinor D δ a 2 := by
  unfold scaledDifferentialMinor
  congr 1
  simp [deletedCoordinateMinor, Matrix.det_fin_three, existsFrameFlat, Fin.succAbove]
  ring

theorem mulLtNonnegative_2 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hn : CondSuccCondition w a) (hX : X ≠ 0)
    (hz : maxNonnegative_3 D w δ a = X ^ 2) (algebraMapInProof_156 : ¬ maxNonnegative_3 D w δ a ≤ (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2)
    (algebraMapInProof_177 : univSup_4 D w δ a ≤ w 2 * X) :
    scaledMinorValuationRatio D w δ a 2 * firstPairValuationRatio w a * maxWronskianRatio D w a < X ∧ pairedWronskianRatio D w a * maxWronskianRatio D w a < X := by
  have hw0 : ∀ i, w (a i) ≠ 0 := fun i => (Valuation.ne_zero_iff w).2 (aevalElim_16.ne i)
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : maxCoordinateValuation w a ≠ 0 := by
    intro h
    have h0 := hle 0
    rw [h] at h0
    exact hw0 0 (le_antisymm h0 zero_le)
  have hNLeP : 0 < maxCoordinateValuation w a := zero_lt_iff.2 inlInr
  have hmax : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    have h := hem
    rw [firstPairValuationRatio, div_lt_iff₀ hNLeP, one_mul] at h
    exact h
  have hscImpl : smallerPairValuationRatio w a = firstPairValuationRatio w a := by
    have h23 : max (w (a 0)) (w (a 1)) ≤ max (w (a 2)) (w (a 3)) := by
      by_contra hc
      have hc' := lt_of_not_ge hc
      have key : ∀ i, w (a i) ≤ max (w (a 0)) (w (a 1)) := by
        intro i
        fin_cases i
        · exact le_max_left _ _
        · exact le_max_right _ _
        · exact (le_max_left _ _).trans hc'.le
        · exact (le_max_right _ _).trans hc'.le
      exact absurd (Finset.sup_le fun i _ => key i) (not_le.2 hmax)
    rw [smallerPairValuationRatio, firstPairValuationRatio, min_eq_left h23]
  have idealMembershipAddBound : w (4 : F) = w 2 ^ 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul, pow_two]
  have hnb : eighthPowerGapRatio w a < w 2 ^ 2 * firstPairValuationRatio w a ^ 8 := by
    have h := hn
    rw [CondSuccCondition, hscImpl, idealMembershipAddBound] at h
    exact h
  have hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8 :=
    hnb.trans_le (mul_le_mul' (by rw [pow_two]; exact mul_le_of_le_one_right' h2.le) le_rfl)
  obtain ⟨h01Impl, coreInProof_93, hPowEqExp, hlam, h23⟩ := lamIdentity_66 K F D w δ a h2 aevalElim_16 hem hradImpl hb
  have hP : w (coordinateWronskian D a 0 1) = firstWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    rw [firstWronskianRatio, div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)]
  have hM : w (scaledDifferentialMinor D δ a 2) = scaledMinorValuationRatio D w δ a 2 * maxCoordinateValuation w a ^ 3 := by
    rw [scaledMinorValuationRatio, div_mul_cancel₀ _ (pow_ne_zero 3 inlInr)]
  have hB : w (eighthPowerDifference a) = eighthPowerGapRatio w a * maxCoordinateValuation w a ^ 8 := by
    rw [eighthPowerGapRatio, div_mul_cancel₀ _ (pow_ne_zero 8 inlInr)]
  have hA : w (a 0) = firstPairValuationRatio w a * maxCoordinateValuation w a := by
    rw [firstPairValuationRatio, ← h01Impl, max_self, div_mul_cancel₀ _ inlInr]
  have hA1 : w (a 1) = firstPairValuationRatio w a * maxCoordinateValuation w a := h01Impl ▸ hA
  have hEmNeZero : firstPairValuationRatio w a ≠ 0 := by
    intro h
    have h' := hA
    rw [h, zero_mul] at h'
    exact hw0 0 h'
  have hQ : w (coordinateWronskian D a 3 1) = maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 := by
    have hNeInProof : firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a ≠ 0 := mul_ne_zero (mul_ne_zero hEmNeZero inlInr) inlInr
    rw [← hlam, lam, map_div₀, map_mul, hA1, hPowEqExp]
    calc w (coordinateWronskian D a 3 1)
        = w (coordinateWronskian D a 3 1) / (firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a) * (firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a) :=
          (div_mul_cancel₀ _ hNeInProof).symm
      _ = w (coordinateWronskian D a 3 1) / (firstPairValuationRatio w a * maxCoordinateValuation w a * maxCoordinateValuation w a) * firstPairValuationRatio w a * maxCoordinateValuation w a ^ 2 := by
          rw [pow_two]; ac_rfl
  have hValueNeZero_27 : maxWronskianRatio D w a ≠ 0 := by
    intro h
    have h' := hQ
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (aevalElim_16.atTopAlgebraMap 3 1 (by decide)) h'
  have hpn0 : firstWronskianRatio D w a ≠ 0 := by
    intro h
    have h' := hP
    rw [h, zero_mul] at h'
    exact (Valuation.ne_zero_iff w).2 (aevalElim_16.atTopAlgebraMap 0 1 (by decide)) h'
  have hrad' := hradImpl
  rw [ToMultisetCondition, if_pos hem] at hrad'
  have hDerivativeIdentity_3 : w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 < X := by
    rw [hz] at algebraMapInProof_156
    exact lt_of_pow_lt_pow_left₀ 2 zero_le (lt_of_not_ge algebraMapInProof_156)
  have hNeOfLtDistinct : w (a 0) ≠ maxCoordinateValuation w a := fun h => (ne_of_lt hmax) (by rw [← h01Impl, max_self, h])
  have hDerivativeIdentity_22 : derivativeInProof_2 D w δ a ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k a)) (Finset.mem_univ 0)) algebraMapInProof_177
  rw [derivativeInProof_2, if_neg hNeOfLtDistinct, if_pos coreInProof_93] at hDerivativeIdentity_22
  have hEquivPermEqPow : equivPerm_8 D δ a * a 2 ^ 14 = a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 +
      coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1 + eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3) := by
    rw [equivPerm_8, div_mul_cancel₀ _ (pow_ne_zero 14 (aevalElim_16.ne 2))]
  have hT2Impl : coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1) = equivPerm_8 D δ a * a 2 ^ 14 -
      (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2 + coordinateWronskian D a 1 3 * (eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)) := by
    rw [hEquivPermEqPow]; ring
  have hPowBound_90 : w (coordinateWronskian D a 1 3) = w (coordinateWronskian D a 3 1) := by
    rw [show coordinateWronskian D a 1 3 = -coordinateWronskian D a 3 1 by simp only [coordinateWronskian]; ring, Valuation.map_neg]
  have hPowLeMax : w (coordinateWronskian D a 1 3 * (a 2 ^ 8 * a 3 * coordinateWronskian D a 0 1)) ≤ max (w (equivPerm_8 D δ a * a 2 ^ 14))
      (max (w (a 0 ^ 7 * scaledDifferentialMinor D δ a 2 ^ 2)) (w (coordinateWronskian D a 1 3 * (eighthPowerDifference a * a 0 * coordinateWronskian D a 1 3)))) := by
    rw [hT2Impl]
    exact (Valuation.map_sub _ _ _).trans (max_le_max le_rfl (Valuation.map_add _ _ _))
  have hE1 := xBound_26 (maxWronskianRatio D w a * firstWronskianRatio D w a) (w 2 * X) (firstPairValuationRatio w a ^ 7 * scaledMinorValuationRatio D w δ a 2 ^ 2)
    (eighthPowerGapRatio w a * firstPairValuationRatio w a * maxWronskianRatio D w a ^ 2) _ _ _ _ (maxCoordinateValuation w a ^ 13) (pow_ne_zero 13 inlInr) hPowLeMax
    (by simp only [map_mul, map_pow, hPowBound_90, hQ, coreInProof_93, hPowEqExp, hP]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (equivPerm_8 D δ a * a 2 ^ 14) = maxCoordinateValuation w a * w (equivPerm_8 D δ a) * maxCoordinateValuation w a ^ 13 := by
            rw [map_mul, map_pow, coreInProof_93]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w a ^ 13 := mul_le_mul' hDerivativeIdentity_22 le_rfl)
    (by simp only [map_mul, map_pow, hA, hM]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by simp only [map_mul, hPowBound_90, hQ, hB, hA]
        simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hNa : maxCoordinateValuation w (existsFrameFlat a) = maxCoordinateValuation w a := by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    · fin_cases i
      · exact hle 2
      · exact hle 3
      · exact hle 0
      · exact hle 1
    · rw [← coreInProof_93]
      exact Finset.le_sup (f := fun i => w (existsFrameFlat a i)) (Finset.mem_univ 0)
  have hDerivativeIdentity_29 : derivativeInProof_2 D w δ (existsFrameFlat a) ≤ w 2 * X :=
    le_trans (Finset.le_sup (f := fun k => derivativeInProof_2 D w δ (equivPermLam k a)) (Finset.mem_univ 2)) algebraMapInProof_177
  rw [derivativeInProof_2, hNa, if_pos (show w (existsFrameFlat a 0) = maxCoordinateValuation w a from coreInProof_93)] at hDerivativeIdentity_29
  have hEquivPermIdentity : equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7 =
      scaledDifferentialMinor D δ a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1 := by
    have hAddEqValuation : coordinateWronskian D (existsFrameFlat a) 1 3 = coordinateWronskian D a 3 1 := rfl
    have epsInProof_12 : coordinateWronskian D (existsFrameFlat a) 2 3 = coordinateWronskian D a 0 1 := rfl
    have e0 : existsFrameFlat a 0 = a 2 := rfl
    have e1 : existsFrameFlat a 1 = a 3 := rfl
    have e2 : existsFrameFlat a 2 = a 0 := rfl
    rw [equivPerm_6, hAddEqValuation, epsInProof_12, e0, e1, e2, unfoldMatrixEq_14, div_mul_cancel₀ _ (pow_ne_zero 7 (aevalElim_16.ne 2))]
  have hPowBound_132 : w (scaledDifferentialMinor D δ a 2 ^ 2) ≤
      max (w (equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7)) (w (a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1)) := by
    rw [show scaledDifferentialMinor D δ a 2 ^ 2 = equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7 - a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1
      by rw [hEquivPermIdentity]; ring]
    exact Valuation.map_sub _ _ _
  have hE2Impl := xBound_30 (scaledMinorValuationRatio D w δ a 2 ^ 2) (w 2 * X) (firstPairValuationRatio w a * maxWronskianRatio D w a * firstWronskianRatio D w a) _ _ _
    (maxCoordinateValuation w a ^ 6) (pow_ne_zero 6 inlInr) hPowBound_132
    (by simp only [map_pow, hM]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
    (by
      calc w (equivPerm_6 D δ (existsFrameFlat a) * a 2 ^ 7) = maxCoordinateValuation w a * w (equivPerm_6 D δ (existsFrameFlat a)) * maxCoordinateValuation w a ^ 6 := by
            rw [map_mul, map_pow, coreInProof_93]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl
        _ ≤ w 2 * X * maxCoordinateValuation w a ^ 6 := mul_le_mul' hDerivativeIdentity_29 le_rfl)
    (by simp only [map_mul, hPowEqExp, hA, hQ, hP]; simp only [pow_succ, pow_zero, one_mul]; ac_rfl)
  have hr := xBound_30 (w (coordinateWronskian D a 2 3) / maxCoordinateValuation w a ^ 2) (firstPairValuationRatio w a ^ 6 * firstWronskianRatio D w a)
    (eighthPowerGapRatio w a * w (lam D a)) _ _ _ (maxCoordinateValuation w a ^ 2) (pow_ne_zero 2 inlInr) h23
    (div_mul_cancel₀ _ (pow_ne_zero 2 inlInr)).symm
    (by rw [hP, mul_assoc])
    rfl
  obtain ⟨g1, g2⟩ := mulLtMax (w 2) (firstPairValuationRatio w a) (maxWronskianRatio D w a) (firstWronskianRatio D w a) (scaledMinorValuationRatio D w δ a 2) (eighthPowerGapRatio w a)
    X (w (coordinateWronskian D a 2 3) / maxCoordinateValuation w a ^ 2) (w (lam D a)) h2 hem hEmNeZero hValueNeZero_27 hpn0 hX hnb hrad'.1 hDerivativeIdentity_3
    hE1 hE2Impl hr hlam
  refine ⟨g1, lt_of_le_of_lt (mul_le_mul' ?_ le_rfl) g2⟩
  rw [pairedWronskianRatio]
  rcases le_total (w (coordinateWronskian D a 0 1)) (w (coordinateWronskian D a 2 3)) with h | h
  · rw [max_eq_right h]; exact le_max_right _ _
  · rw [max_eq_left h, firstWronskianRatio]; exact le_max_left _ _

theorem powBoundInProof_1793 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (g : F) : w (δ (g ^ 2) - 2 * g * δ g) ≤ w 2 * w g ^ 2 := by
  have hm := hap.mul g g
  simp only [Nat.cast_ofNat] at hm
  have e : δ (g ^ 2) - 2 * g * δ g = δ (g * g) - g * δ g - g * δ g := by rw [sq]; ring
  rw [e, sq (w g)]
  exact hm

theorem powBoundInProof_1698 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (h2 : w 2 < 1) (h : F) : w (δ (h ^ 8) - 8 * h ^ 7 * δ h) ≤ w 2 * w h ^ 8 := by
  have t1 := powBoundInProof_1793 w δ hap (h ^ 4)
  have t2 := powBoundInProof_1793 w δ hap (h ^ 2)
  have t3Impl := powBoundInProof_1793 w δ hap h
  have e1 : (h ^ 4) ^ 2 = h ^ 8 := by ring
  have e2 : (h ^ 2) ^ 2 = h ^ 4 := by ring
  rw [e1] at t1
  rw [e2] at t2
  have e : δ (h ^ 8) - 8 * h ^ 7 * δ h = (δ (h ^ 8) - 2 * h ^ 4 * δ (h ^ 4)) +
      (2 * h ^ 4) * (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2)) +
      (4 * h ^ 6) * (δ (h ^ 2) - 2 * h * δ h) := by ring
  have hw2Impl : w 2 ≤ 1 := h2.le
  have hOneBound_37 : w (4 : F) = w 2 * w 2 := by
    rw [← map_mul]; norm_num
  rw [e]
  refine le_trans (w.map_add _ _) (max_le (le_trans (w.map_add _ _) (max_le ?_ ?_)) ?_)
  · calc _ ≤ _ := t1
      _ = w 2 * w h ^ 8 := by rw [map_pow, ← pow_mul]
  · rw [map_mul, map_mul, map_pow]
    calc w 2 * w h ^ 4 * w (δ (h ^ 4) - 2 * h ^ 2 * δ (h ^ 2))
        ≤ w 2 * w h ^ 4 * (w 2 * (w h ^ 2) ^ 2) := by
          rw [map_pow] at t2; exact mul_le_mul_right t2 _
      _ = w 2 * (w 2 * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := mul_le_mul_right (mul_le_mul_left hw2Impl _) _
      _ = w 2 * w h ^ 8 := by rw [one_mul]
  · rw [map_mul, map_mul, map_pow, hOneBound_37]
    calc w 2 * w 2 * w h ^ 6 * w (δ (h ^ 2) - 2 * h * δ h)
        ≤ w 2 * w 2 * w h ^ 6 * (w 2 * w h ^ 2) := mul_le_mul_right t3Impl _
      _ = w 2 * ((w 2 * w 2) * w h ^ 8) := by
          simp only [pow_succ, pow_zero, one_mul, mul_comm, mul_left_comm]
      _ ≤ w 2 * (1 * w h ^ 8) := by
          refine mul_le_mul_right (mul_le_mul_left ?_ _) _
          calc w 2 * w 2 ≤ 1 * 1 := mul_le_mul' hw2Impl hw2Impl
            _ = 1 := one_mul 1
      _ = w 2 * w h ^ 8 := by rw [one_mul]

theorem powIdentity_786 {F : Type} [Field F] (A h G dA detIsHomogeneous x y u v z : F) (hh : h ≠ 0)
    (hG : G ≠ 0) (hDenLeH : detIsHomogeneous ≠ 0) (h2 : (2 : F) ≠ 0) :
    h ^ 4 * G / 2 * (detIsHomogeneous / h) *
        ((u * detIsHomogeneous - y * (8 * h ^ 7 * detIsHomogeneous * G + h ^ 8 * (8 * A ^ 7 * dA))) / (h ^ 8 * G * h)) -
      h ^ 4 * (detIsHomogeneous / h) ^ 2 * (A ^ 8 * (4 * ((x * detIsHomogeneous - y * dA) / (A * h)) / (detIsHomogeneous / h)) + A ^ 4 - 1) =
    h ^ 4 * (detIsHomogeneous / h) ^ 2 * ((z / 2 - 4 * A ^ 7 * x - (A ^ 4 - 1)) +
      ((u - h ^ 8 * z - G * v) + G * (v - 8 * h ^ 7 * y)) / (2 * h ^ 8)) := by
  field_simp
  ring

theorem lamBound_57 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (aevalElim_16 : SubMatrixRelEqCases D a) (hA : w (a 0 / a 1 - 1) < 1) :
    w (equivPermLam_2 D δ a - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) ≤
      w ((a 1 / a 3) ^ 4 * lam D a ^ 2) *
        max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) := by
  obtain ⟨-, hNeInProof, hoff, algebraMapInProof_147⟩ := aevalElim_16
  have ha0 := hNeInProof 0
  have ha1Impl := hNeInProof 1
  have ha3Impl := hNeInProof 3
  have ofMulPow_2 : (2 : F) ≠ 0 := two_ne_zero
  have hR' := hR (a 0 / a 1) hA
  set A := a 0 / a 1 with hAEqAdd
  set h := a 1 / a 3 with isLocalInProof
  have hh : h ≠ 0 := div_ne_zero ha1Impl ha3Impl
  have hG : A ^ 8 - 1 ≠ 0 := by
    rw [hAEqAdd, div_pow, sub_ne_zero, Ne, div_eq_one_iff_eq (pow_ne_zero _ ha1Impl)]
    exact hoff.1
  have e1 : a 1 = h * a 3 := by rw [isLocalInProof]; field_simp
  have hD1 : D (a 1) = h * D (a 3) + a 3 * D h := by
    conv_lhs => rw [e1]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hl : lam D a = D h / h := by
    simp only [lam, coordinateWronskian]
    rw [hD1, e1]
    field_simp
    ring
  have hAlgebraMapNeZero : lam D a ≠ 0 := by
    simp only [lam]
    exact div_ne_zero (algebraMapInProof_147 3 1 (by decide)) (mul_ne_zero ha1Impl ha3Impl)
  have hDenLeH : D h ≠ 0 := by
    intro h0
    rw [hl, h0, zero_div] at hAlgebraMapNeZero
    exact hAlgebraMapNeZero rfl
  have hbe : eighthPowerDifference a / a 3 ^ 8 = h ^ 8 * (A ^ 8 - 1) := by
    simp only [eighthPowerDifference, hAEqAdd, isLocalInProof]
    field_simp
  have hPowEqLtOfLeOfNe : eighthPowerDifference a / (2 * a 1 ^ 4 * a 3 ^ 4) = h ^ 4 * (A ^ 8 - 1) / 2 := by
    simp only [eighthPowerDifference, hAEqAdd, isLocalInProof]
    field_simp
  have symbolInProof_6 : equivPermLam_2 D δ a = eighthPowerDifference a / (2 * a 1 ^ 4 * a 3 ^ 4) * lam D a *
      symbol D δ (h ^ 8 * (A ^ 8 - 1)) h := by
    simp only [equivPermLam_2]
    rw [hbe]
    ring
  have hcompG : D (h ^ 8 * (A ^ 8 - 1)) =
      8 * h ^ 7 * D h * (A ^ 8 - 1) + h ^ 8 * (8 * A ^ 7 * D A) := by
    simp only [Derivation.leibniz, Derivation.leibniz_pow, map_sub, Derivation.map_one_eq_zero,
      smul_eq_mul, nsmul_eq_mul]
    norm_num
    ring
  have key : equivPermLam_2 D δ a - h ^ 4 * lam D a ^ 2 *
      (A ^ 8 * (4 * symbol D δ A h / lam D a) + A ^ 4 - 1) =
      h ^ 4 * lam D a ^ 2 * ((δ (A ^ 8 - 1) / 2 - 4 * A ^ 7 * δ A - (A ^ 4 - 1)) +
        ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
          (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) / (2 * h ^ 8)) := by
    rw [symbolInProof_6, hPowEqLtOfLeOfNe, hl]
    simp only [symbol]
    rw [hcompG]
    exact powIdentity_786 A h (A ^ 8 - 1) (D A) (D h) (δ A) (δ h) (δ (h ^ 8 * (A ^ 8 - 1)))
      (δ (h ^ 8)) (δ (A ^ 8 - 1)) hh hG hDenLeH ofMulPow_2
  rw [key, map_mul (w) (h ^ 4 * lam D a ^ 2)]
  refine mul_le_mul_right ?_ _
  refine le_trans (w.map_add _ _) (max_le hR' ?_)
  have hP := hap.mul (h ^ 8) (A ^ 8 - 1)
  simp only [Nat.cast_ofNat] at hP
  have hQ := powBoundInProof_1698 w δ hap h2 h
  have hN : w ((δ (h ^ 8 * (A ^ 8 - 1)) - h ^ 8 * δ (A ^ 8 - 1) - (A ^ 8 - 1) * δ (h ^ 8)) +
      (A ^ 8 - 1) * (δ (h ^ 8) - 8 * h ^ 7 * δ h)) ≤ w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
    refine le_trans (w.map_add _ _) (max_le ?_ ?_)
    · calc _ ≤ _ := hP
        _ = w (A ^ 8 - 1) * (w 2 * w (h ^ 8)) := by
          simp only [mul_comm, mul_left_comm]
    · rw [map_mul, map_pow (w) h 8]
      exact mul_le_mul_right hQ _
  have hpos : (0 : Γ) < w (2 * h ^ 8) :=
    (Valuation.pos_iff w).2 (mul_ne_zero ofMulPow_2 (pow_ne_zero _ hh))
  rw [map_div₀, div_le_iff₀ hpos]
  calc _ ≤ _ := hN
    _ = w (A ^ 8 - 1) * w (2 * h ^ 8) := by rw [map_mul (w) 2]
    _ ≤ max (w (2 * (A ^ 2 - 1))) (max (w 4) (w (A ^ 8 - 1))) * w (2 * h ^ 8) :=
      mul_le_mul_left (le_max_of_le_right (le_max_right _ _)) _

theorem subBound_70 {F : Type} [Field F] (w : Valuation F Γ) (δ : F → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) :
    w (δ (x / y) / (x / y) - (δ x / x - δ y / y)) ≤ w 2 := by
  have hq : x / y ≠ 0 := div_ne_zero hx hy
  have h := hap.mul (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  simp only [Nat.cast_ofNat] at h
  have he : δ (x / y) / (x / y) - (δ x / x - δ y / y) =
      -(δ x - x / y * δ y - y * δ (x / y)) * x⁻¹ := by
    field_simp
    ring
  have hwx : w x ≠ 0 := (Valuation.ne_zero_iff w).mpr hx
  rw [he, map_mul, Valuation.map_neg, map_inv₀]
  calc w (δ x - x / y * δ y - y * δ (x / y)) * (w x)⁻¹ ≤ w 2 * (w (x / y) * w y) * (w x)⁻¹ :=
        mul_le_mul_of_nonneg_right h zero_le
    _ = w 2 := by rw [← map_mul, div_mul_cancel₀ x hy, mul_assoc, mul_inv_cancel₀ hwx, mul_one]

theorem symbolEqLam {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (a : Fin 4 → F) (h0 : a 0 ≠ 0) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    scaledDifferentialMinor D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) =
      4 * (a 0 * a 1 * a 3) * (D (a 0 / a 1) / (a 0 / a 1) *
        -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) := by
  have e0 : (2 : Fin 4).succAbove 0 = 0 := rfl
  have e1 : (2 : Fin 4).succAbove 1 = 1 := rfl
  have e2 : (2 : Fin 4).succAbove 2 = 3 := rfl
  simp only [scaledDifferentialMinor, deletedCoordinateMinor, symbol, lam, coordinateWronskian, Matrix.det_fin_three, Matrix.of_apply, e0, e1, e2,
    Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_succ,
    Derivation.leibniz_div, smul_eq_mul]
  field_simp
  ring

theorem symbolLeMax (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (hap : IsHomogeneousSubalgebraCondition 2 w δ) (aevalElim_16 : SubMatrixRelEqCases D a) :
    w (scaledDifferentialMinor D δ a 2 + 4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) ≤
      w 8 * (w (a 0 * a 1 * a 3) * max (w (D (a 0 / a 1) / (a 0 / a 1))) (w (lam D a))) := by
  have h0 := aevalElim_16.ne 0
  have h1 := aevalElim_16.ne 1
  have h3 := aevalElim_16.ne 3
  rw [symbolEqLam D δ a h0 h1 h3]
  have hp := subBound_70 w δ hap (a 0) (a 1) h0 h1
  have hq := subBound_70 w δ hap (a 1) (a 3) h1 h3
  have h8Impl : w 8 = w 4 * w 2 := by rw [← map_mul]; norm_num
  set U := D (a 0 / a 1) / (a 0 / a 1)
  set M := max (w U) (w (lam D a))
  have hS : w (U * -(δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3)) +
      lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))) ≤ w 2 * M := by
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, Valuation.map_neg]
      calc w U * w (δ (a 1 / a 3) / (a 1 / a 3) - (δ (a 1) / a 1 - δ (a 3) / a 3))
          ≤ w U * w 2 := mul_le_mul_of_nonneg_left hq zero_le
        _ = w 2 * w U := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
    · rw [map_mul]
      calc w (lam D a) * w (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1))
          ≤ w (lam D a) * w 2 := mul_le_mul_of_nonneg_left hp zero_le
        _ = w 2 * w (lam D a) := mul_comm _ _
        _ ≤ w 2 * M := mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le
  rw [map_mul, map_mul]
  calc w 4 * w (a 0 * a 1 * a 3) * w (U * -(δ (a 1 / a 3) / (a 1 / a 3) -
        (δ (a 1) / a 1 - δ (a 3) / a 3)) +
        lam D a * (δ (a 0 / a 1) / (a 0 / a 1) - (δ (a 0) / a 0 - δ (a 1) / a 1)))
      ≤ w 4 * w (a 0 * a 1 * a 3) * (w 2 * M) := mul_le_mul_of_nonneg_left hS zero_le
    _ = w 8 * (w (a 0 * a 1 * a 3) * M) := by rw [h8Impl]; ac_rfl

theorem mulEqX_4 (K F : Type) [Field K] [Field F] [CharZero F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (X : Γ) (h2 : w 2 < 1) (hap : IsHomogeneousSubalgebraCondition 2 w δ)
    (hR : ∀ B : F, w (B - 1) < 1 → w (δ (B ^ 8 - 1) / 2 - 4 * B ^ 7 * δ B - (B ^ 4 - 1)) ≤
      max (w (2 * (B ^ 2 - 1))) (max (w 4) (w (B ^ 8 - 1))))
    (aevalElim_16 : SubMatrixRelEqCases D a) (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hn : CondSuccCondition w a)
    (hz : maxNonnegative_3 D w δ a = X ^ 2) (algebraMapInProof_156 : ¬ maxNonnegative_3 D w δ a ≤ (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2)
    (intermediateFieldAdjoin_53 : pairedWronskianRatio D w a * maxWronskianRatio D w a < X) :
    scaledMinorValuationRatio D w δ a 2 * firstPairValuationRatio w a * maxWronskianRatio D w a = X := by
  have hNeInProof := aevalElim_16.ne
  have hvImpl : ∀ x : F, x ≠ 0 → 0 < w x := fun x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hx)
  have hn1 := hNeInProof 1
  have hn3 := hNeInProof 3
  have hn0Impl := hNeInProof 0
  have hlam : lam D a ≠ 0 :=
    div_ne_zero (aevalElim_16.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (hNeInProof 1) (hNeInProof 3))
  have hle : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
    Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
  have inlInr : 0 < maxCoordinateValuation w a := lt_of_lt_of_le (hvImpl _ (hNeInProof 0)) (hle 0)
  have hMN : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    have h := hem
    unfold firstPairValuationRatio at h
    rwa [div_lt_iff₀ inlInr, one_mul] at h
  have hEquivEqBy_3 : max (w (a 2)) (w (a 3)) = maxCoordinateValuation w a := by
    apply le_antisymm (max_le (hle 2) (hle 3))
    have h : maxCoordinateValuation w a ≤ max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
      apply Finset.sup_le
      intro i _
      fin_cases i <;> simp [le_max_iff]
    rcases le_or_gt (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h' | h'
    · exact h.trans (max_le h' le_rfl)
    · exact absurd (h.trans (max_le le_rfl h'.le)) (not_le.2 hMN)
  have hscImpl : smallerPairValuationRatio w a = firstPairValuationRatio w a := by
    unfold smallerPairValuationRatio firstPairValuationRatio
    rw [hEquivEqBy_3, min_eq_left (le_of_lt hMN)]
  have argumentInProof_6 : eighthPowerGapRatio w a < w 4 * firstPairValuationRatio w a ^ 8 := by
    have h := hn
    unfold CondSuccCondition at h
    rwa [hscImpl] at h
  have h4 : w 4 = w 2 ^ 2 := by rw [← map_pow]; norm_num
  have h42 : w 4 ≤ w 2 := by rw [h4, sq]; exact mul_le_of_le_one_left zero_le h2.le
  have idealInProof_67 : w 4 < 1 := lt_of_le_of_lt h42 h2
  have h8Impl : w 8 ≤ w 2 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_of_le_one_right zero_le idealInProof_67.le
  have hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8 :=
    lt_of_lt_of_le argumentInProof_6 (mul_le_mul_of_nonneg_right h42 zero_le)
  obtain ⟨h01Impl, -, h3, hl, -⟩ := lamIdentity_66 K F D w δ a h2 aevalElim_16 hem hradImpl hb
  have hM : max (w (a 0)) (w (a 1)) = w (a 1) := by rw [h01Impl, max_self]
  have symbolInProof_4 : firstPairValuationRatio w a = w (a 1 / a 3) := by unfold firstPairValuationRatio; rw [hM, map_div₀, h3]
  have hP : maxWronskianRatio D w a = w (lam D a * (a 1 / a 3)) := by rw [← hl, symbolInProof_4, map_mul]
  have hr0 : 0 < w (a 1 / a 3) := hvImpl _ (div_ne_zero hn1 hn3)
  have hEmNeZero : 0 < firstPairValuationRatio w a := by rw [symbolInProof_4]; exact hr0
  have maxNonnegative_10 : (w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2) ^ 2 < X ^ 2 := by
    rw [← hz]; exact not_le.1 algebraMapInProof_156
  have hPowEqLtOfPowLtPowLeft : w 2 * (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 < X := lt_of_pow_lt_pow_left₀ 2 zero_le maxNonnegative_10
  have hPowIdentity_173 : eighthPowerGapRatio w a < firstPairValuationRatio w a ^ 8 :=
    lt_of_lt_of_le argumentInProof_6 (mul_le_of_le_one_left zero_le idealInProof_67.le)
  have hExpIdentity_7 : weightedWronskianRatio D w a < X ^ 2 := by
    refine lt_of_le_of_lt ?_ maxNonnegative_10
    unfold weightedWronskianRatio
    rw [max_eq_right argumentInProof_6.le, div_le_iff₀ (mul_pos (pow_pos hEmNeZero 4)
      (mul_pos (hvImpl 4 (by norm_num)) (pow_pos hEmNeZero 8)))]
    calc maxWronskianRatio D w a ^ 4 * eighthPowerGapRatio w a ^ 2 ≤ maxWronskianRatio D w a ^ 4 * (w 4 * firstPairValuationRatio w a ^ 8) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le argumentInProof_6.le 2) zero_le
      _ = _ := by
          rw [symbolInProof_4, hP]
          simp only [← map_pow, ← map_mul]
          congr 1
          ring
  have hNonnegativeEqPowLtPowLeft : (pairedWronskianRatio D w a * maxWronskianRatio D w a) ^ 2 < X ^ 2 := pow_lt_pow_left₀ intermediateFieldAdjoin_53 zero_le two_ne_zero
  have symbolInProof_6 : w (equivPermLam_2 D δ a) = X := by
    have hz' := hz
    unfold maxNonnegative_3 at hz'
    simp only [hPowIdentity_173, ↓reduceIte] at hz'
    have hsq : w (equivPermLam_2 D δ a) ^ 2 = X ^ 2 := by
      rcases lt_trichotomy (w (equivPermLam_2 D δ a) ^ 2) (X ^ 2) with h | h | h
      · exact absurd hz' (ne_of_lt (max_lt (max_lt hNonnegativeEqPowLtPowLeft hExpIdentity_7) h))
      · exact h
      · exact absurd hz' (ne_of_gt (lt_of_lt_of_le h (le_max_right _ _)))
    exact le_antisymm (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.le)
      (le_of_pow_le_pow_left₀ two_ne_zero zero_le hsq.ge)
  have hA1 : w (a 0 / a 1) = 1 := by
    rw [map_div₀, h01Impl, div_self ((Valuation.ne_zero_iff w).2 hn1)]
  have hG : w ((a 0 / a 1) ^ 8 - 1) < w 4 := by
    have he : (a 0 / a 1) ^ 8 - 1 = (eighthPowerDifference a / a 3 ^ 8) / (a 1 / a 3) ^ 8 := by
      unfold eighthPowerDifference
      field_simp
    have hnb : eighthPowerGapRatio w a = w (eighthPowerDifference a / a 3 ^ 8) := by unfold eighthPowerGapRatio; rw [map_div₀, map_pow, h3]
    rw [he, map_div₀, map_pow, div_lt_iff₀ (pow_pos hr0 8)]
    rw [hnb, symbolInProof_4] at argumentInProof_6
    exact argumentInProof_6
  have hsq : ∀ x : F, w 2 < w (x - 1) → w (x ^ 2 - 1) = w (x - 1) ^ 2 := by
    intro x hx
    rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul,
      Valuation.map_add_eq_of_lt_left _ hx, sq]
  have hupImpl : ∀ x : F, w (x ^ 2 - 1) < 1 → w (x - 1) < 1 := by
    intro x hx
    by_contra hc
    rw [not_lt] at hc
    rw [hsq x (lt_of_lt_of_le h2 hc)] at hx
    exact absurd hx (not_lt.2 (one_le_pow₀ hc))
  have hA : w (a 0 / a 1 - 1) < 1 := by
    apply hupImpl; apply hupImpl; apply hupImpl
    rw [show (((a 0 / a 1) ^ 2) ^ 2) ^ 2 = (a 0 / a 1) ^ 8 by ring]
    exact lt_trans hG idealInProof_67
  have frameInProof_4 : w ((a 0 / a 1) ^ 4 - 1) ≤ w 2 := by
    by_contra hc
    rw [not_le] at hc
    have h := hsq _ hc
    rw [show ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8 by ring] at h
    rw [h, h4] at hG
    exact absurd hG (not_lt.2 (pow_le_pow_left₀ zero_le hc.le 2))
  have hF := lamBound_57 K F D w δ a h2 hap hR aevalElim_16 hA
  have hWl : w ((a 1 / a 3) ^ 4 * lam D a ^ 2) = (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 := by
    rw [symbolInProof_4, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    ring
  have hA2 : w ((a 0 / a 1) ^ 2 - 1) ≤ 1 := by
    refine le_trans (Valuation.map_sub _ _ _) (max_le ?_ (le_of_eq w.map_one))
    rw [map_pow, hA1, one_pow]
  have hE : max (w (2 * ((a 0 / a 1) ^ 2 - 1))) (max (w 4) (w ((a 0 / a 1) ^ 8 - 1))) ≤ w 2 := by
    refine max_le ?_ (max_le h42 (le_trans hG.le h42))
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le hA2
  have finsuppSingle_53 : (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 * w 2 < X := by rw [mul_comm]; exact hPowEqLtOfPowLtPowLeft
  have hT : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1)) = X := by
    rw [← symbolInProof_6]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, symbolInProof_6]
    refine lt_of_le_of_lt hF (lt_of_le_of_lt ?_ finsuppSingle_53)
    rw [hWl]
    exact mul_le_mul_of_nonneg_left hE zero_le
  have hU : w ((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a))) = X := by
    rw [← hT]
    apply Valuation.map_eq_of_sub_lt
    rw [hT, show (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
        (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) - (a 1 / a 3) ^ 4 * lam D a ^ 2 *
        ((a 0 / a 1) ^ 8 * (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) = -((a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 4 - 1)) by ring,
      Valuation.map_neg, map_mul, hWl]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left frameInProof_4 zero_le) finsuppSingle_53
  have hrad' := hradImpl
  unfold ToMultisetCondition at hrad'
  simp only [hem, ↓reduceIte] at hrad'
  obtain ⟨hpn, -⟩ := hrad'
  have hid1 : firstPairValuationRatio w a * maxWronskianRatio D w a * maxCoordinateValuation w a ^ 2 = w (lam D a * (a 0 * a 1)) := by
    rw [map_mul w (lam D a), map_mul w (a 0), h01Impl, symbolInProof_4, hP, ← h3]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hplImpl : w (coordinateWronskian D a 0 1) < w (lam D a * (a 0 * a 1)) := by
    unfold firstWronskianRatio at hpn
    rw [div_lt_iff₀ (pow_pos inlInr 2)] at hpn
    rw [← hid1]
    exact hpn
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -coordinateWronskian D a 0 1 / (a 0 * a 1) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
    ring
  have hLamEqBy_22 : w (D (a 0 / a 1) / (a 0 / a 1)) ≤ w (lam D a) := by
    rw [hDA, map_div₀, Valuation.map_neg, div_le_iff₀ (hvImpl _ (mul_ne_zero hn0Impl hn1)), ← map_mul]
    exact hplImpl.le
  have hG' := symbolLeMax K F D w δ a hap aevalElim_16
  rw [max_eq_right hLamEqBy_22] at hG'
  have hZ0 : 0 < w (lam D a * a 1 ^ 2 / a 3 ^ 5) :=
    hvImpl _ (div_ne_zero (mul_ne_zero hlam (pow_ne_zero _ hn1)) (pow_ne_zero _ hn3))
  have hRenameIdentity_4 : (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
      (4 * symbol D δ (a 0 / a 1) (a 1 / a 3) / lam D a)) =
      4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3) *
        (lam D a * a 1 ^ 2 / a 3 ^ 5) * (a 0 / a 1) ^ 7 := by
    field_simp
  rw [hRenameIdentity_4, map_mul, map_pow, hA1, one_pow, mul_one, map_mul] at hU
  have hid2 : w (a 0 * a 1 * a 3) * w (lam D a) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) =
      (firstPairValuationRatio w a * maxWronskianRatio D w a) ^ 2 := by
    rw [map_mul w (a 0 * a 1), map_mul w (a 0), h01Impl, symbolInProof_4, hP]
    simp only [← map_pow, ← map_mul]
    congr 1
    field_simp
  have hErrBound : w 8 * (w (a 0 * a 1 * a 3) * w (lam D a)) <
      w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← mul_lt_mul_iff_of_pos_right hZ0, hU, mul_assoc, hid2]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h8Impl zero_le) hPowEqLtOfPowLtPowLeft
  have hmi : w (scaledDifferentialMinor D δ a 2) = w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3)) := by
    rw [← Valuation.map_neg w (4 * (a 0 * a 1 * a 3) * symbol D δ (a 0 / a 1) (a 1 / a 3))]
    apply Valuation.map_eq_of_sub_lt
    rw [sub_neg_eq_add, Valuation.map_neg]
    exact lt_of_le_of_lt hG' hErrBound
  have hgoal : scaledMinorValuationRatio D w δ a 2 * firstPairValuationRatio w a * maxWronskianRatio D w a =
      w (scaledDifferentialMinor D δ a 2) * w (lam D a * a 1 ^ 2 / a 3 ^ 5) := by
    unfold scaledMinorValuationRatio
    rw [symbolInProof_4, hP, ← h3]
    simp only [← map_pow, ← map_mul, ← map_div₀]
    congr 1
    field_simp
  rw [hgoal, hmi, hU]

theorem subLtOne_35 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x ^ 8 - 1) < 1) : w (x - 1) < 1 := by
  refine not_le.1 fun hc => ?_
  have e1 : w (x + 1) = w (x - 1) := by
    rw [show x + 1 = (x - 1) + 2 by ring]
    exact Valuation.map_add_eq_of_lt_left w (lt_of_lt_of_le h2 hc)
  have e2 : w ((x - 1) * (x + 1)) = w (x - 1) ^ 2 := by rw [map_mul, e1, sq]
  have e3Impl : w ((x ^ 2 + 1) * ((x - 1) * (x + 1))) = w (x - 1) ^ 4 := by
    have : w (x ^ 2 + 1) = w (x - 1) ^ 2 := by
      rw [show x ^ 2 + 1 = (x - 1) * (x + 1) + 2 by ring, Valuation.map_add_eq_of_lt_left w
        (by rw [e2]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e2]
    rw [map_mul, this, e2, ← pow_add]
  have e4 : w (x ^ 4 + 1) = w (x - 1) ^ 4 := by
    rw [show x ^ 4 + 1 = (x ^ 2 + 1) * ((x - 1) * (x + 1)) + 2 by ring,
      Valuation.map_add_eq_of_lt_left w (by rw [e3Impl]; exact lt_of_lt_of_le h2 (one_le_pow₀ hc)), e3Impl]
  have e5 : x ^ 8 - 1 = (x ^ 4 + 1) * ((x ^ 2 + 1) * ((x - 1) * (x + 1))) := by ring
  rw [e5, map_mul, e4, e3Impl] at hx
  exact absurd hx (not_lt.2 (one_le_mul (one_le_pow₀ hc) (one_le_pow₀ hc)))

theorem powLtOne_25 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (x : F)
    (hx : w (x - 1) < 1) : w (x ^ 2 - 1) < 1 := by
  rw [show x ^ 2 - 1 = (x - 1) * ((x - 1) + 2) by ring, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (Valuation.map_add_lt w hx h2).le) hx

theorem mapMulMulLtOfLtOneRightLt {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hy : y ≠ 0) (hz : w z < 1) : w x < w y := by
  rw [h, map_mul]
  exact mul_lt_of_lt_one_right (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy)) hz

theorem mapMulMulLeOfLeOneRightLe_2 {F : Type} [Field F] (w : Valuation F Γ) {x y z : F} (h : x = y * z)
    (hz : w z ≤ 1) : w x ≤ w y := by
  rw [h, map_mul]
  exact mul_le_of_le_one_right' hz

theorem oneBound_319 {F : Type} [Field F] (w : Valuation F Γ) {y z : F} (hy : y ≠ 0)
    (h : w (y * z) ≤ w y) : w z ≤ 1 := by
  rw [map_mul] at h
  exact le_of_mul_le_mul_left (by rwa [mul_one]) (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 hy))

theorem oneStrictBound_58 {F : Type} [Field F] (w : Valuation F Γ) {y z : F}
    (h : w (y * z) < w y) : w z < 1 := by
  rw [map_mul] at h
  exact lt_of_mul_lt_mul_left' (by rwa [mul_one])

theorem mulBoundInProof_429 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * x) ≤ w (c * y) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl h

theorem mulBoundInProof_460 {F : Type} [Field F] (w : Valuation F Γ) (c : F) {x y : F}
    (h : w x ≤ w y) : w (c * (x * x)) ≤ w (c * (y * y)) := by
  simp only [map_mul]
  exact mul_le_mul' le_rfl (mul_le_mul' h h)

theorem xBound_18 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h1 : X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : ¬ maxNonnegative_3 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (firstPairValuationRatio (S.w d) a * maxWronskianRatio D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have ha0 : a 0 ≠ 0 := aevalElim_16.ne 0
  have ha1Impl : a 1 ≠ 0 := aevalElim_16.ne 1
  have ha2Impl : a 2 ≠ 0 := aevalElim_16.ne 2
  have ha3Impl : a 3 ≠ 0 := aevalElim_16.ne 3
  have hSymbol_15 : coordinateWronskian D a 3 1 ≠ 0 := aevalElim_16.atTopAlgebraMap 3 1 (by decide)
  have hlam : lam D a ≠ 0 := div_ne_zero hSymbol_15 (mul_ne_zero ha1Impl ha3Impl)
  have hA : a 0 / a 1 ≠ 0 := div_ne_zero ha0 ha1Impl
  have hh : a 1 / a 3 ≠ 0 := div_ne_zero ha1Impl ha3Impl
  have lamInProof_78 : submoduleInProof_19 D a ≠ 0 := by
    rw [submoduleInProof_19]; exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hh)) (pow_ne_zero _ hlam)
  have hvImpl : ∀ (v : Valuation F Γ) {x : F}, x ≠ 0 → v x ≠ 0 := fun v x hx =>
    (Valuation.ne_zero_iff v).2 hx
  obtain ⟨hdir, -, hSymbol_77, hSymbol_64, hSymbol_68, hSymbol_79, hSymbol_85⟩ :=
    powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  obtain ⟨h2InProof_3, hLeAntisymmIdentity_6, hSymbol_70, hSymbol_59, hSymbol_81, hPowEqSqLe⟩ := hdir d
  obtain ⟨-, hcmp, htrImpl, -, hsym⟩ := symbolLeMul_2 K F D S
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have hOrderBound : S.finsuppStrictBound 4 < S.finsuppStrictBound 2 := by
    rw [show (4 : F) = 2 * 2 by norm_num, map_mul]
    exact mul_lt_of_lt_one_right (zero_lt_iff.2 (hvImpl _ two_ne_zero)) memComplSingletonIff
  have h4 : S.finsuppStrictBound 4 < 1 := hOrderBound.trans memComplSingletonIff
  have h8Impl : S.finsuppStrictBound 8 < 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h4.le) memComplSingletonIff
  have expInProof_148 : S.finsuppStrictBound 16 < 1 := by
    rw [show (16 : F) = 2 * 8 by norm_num, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' h8Impl.le) memComplSingletonIff
  have hnA : ∀ v : Valuation F Γ, v (a 0) ≤ maxCoordinateValuation v a := fun v =>
    Finset.le_sup (f := fun i => v (a i)) (Finset.mem_univ 0)
  have hDivNeZeroDistinct_9 : ∀ v : Valuation F Γ, firstPairValuationRatio v a ≠ 0 := fun v => div_ne_zero
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl v ha0)) (le_max_left _ _)))
    (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl v ha0)) (hnA v)))
  have hb0Impl : eighthPowerGapRatio S.finsuppStrictBound a < S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 := by
    rw [hSymbol_77]; exact mul_lt_mul_of_pos_right hOrderBound (zero_lt_iff.2 (pow_ne_zero _ (hDivNeZeroDistinct_9 _)))
  obtain ⟨hLamIdentity_78, hLamIdentity_75, hLamIdentity_77, hLamIdentity_74, -⟩ := lamIdentity_66 K F D S.finsuppStrictBound S.δ0 a memComplSingletonIff aevalElim_16 hem hSymbol_64 hb0Impl
  have hValuation_4 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = maxCoordinateValuation v a →
      firstPairValuationRatio v a = v (a 1 / a 3) := by
    intro v h01Impl h3; rw [firstPairValuationRatio, h01Impl, max_self, ← h3, map_div₀]
  have hEquivIdentity_6 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = maxCoordinateValuation v a →
      v (lam D a) * firstPairValuationRatio v a = maxWronskianRatio D v a → maxWronskianRatio D v a = v (lam D a * (a 1 / a 3)) := by
    intro v h01Impl h3 hl; rw [← hl, hValuation_4 v h01Impl h3, map_mul]
  have hValuation_12 : ∀ v : Valuation F Γ, v (a 0) = v (a 1) → v (a 3) = maxCoordinateValuation v a →
      v (lam D a) * firstPairValuationRatio v a = maxWronskianRatio D v a → v 2 * (firstPairValuationRatio v a * maxWronskianRatio D v a) ^ 2 = v (submoduleInProof_19 D a) := by
    intro v h01Impl h3 hl
    rw [hEquivIdentity_6 v h01Impl h3 hl, hValuation_4 v h01Impl h3]
    simp only [← map_pow, ← map_mul]
    congr 1; rw [submoduleInProof_19]; ring
  have hEmNeZero := hValuation_4 _ hLamIdentity_78 hLamIdentity_77
  have hValueNeZero_27 := hEquivIdentity_6 _ hLamIdentity_78 hLamIdentity_77 hLamIdentity_74
  have listHeightLog : S.finsuppStrictBound (a 1 / a 3) < 1 := by rw [← hEmNeZero]; exact hem
  have hScNeZero : smallerPairValuationRatio S.finsuppStrictBound a = firstPairValuationRatio S.finsuppStrictBound a := by
    rw [smallerPairValuationRatio, firstPairValuationRatio, hLamIdentity_78, max_self, hLamIdentity_75, hLamIdentity_77, max_self, min_eq_left (hLamIdentity_78.symm.le.trans (hnA _))]
  have hL : L = S.finsuppStrictBound (lam D a) := by
    rw [← hst.1, inlIdentityInr, hScNeZero, hValueNeZero_27, hEmNeZero, ← map_div₀, mul_div_cancel_right₀ _ hh]
  have hX : X = S.finsuppStrictBound (submoduleInProof_19 D a) := by
    rw [h1, hEmNeZero, hL, submoduleInProof_19]; simp only [map_mul, map_pow]
  have hA0Impl : S.finsuppStrictBound (a 0 / a 1) = 1 := by rw [map_div₀, hLamIdentity_78, div_self (hvImpl _ ha1Impl)]
  have hu0 : S.finsuppStrictBound ((a 0 / a 1) ^ 8 - 1) = S.finsuppStrictBound 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = eighthPowerDifference a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [eighthPowerDifference]; field_simp
    have h' := hSymbol_77
    rw [eighthPowerGapRatio, hEmNeZero, ← hLamIdentity_77] at h'
    simp only [← map_pow, ← map_div₀, ← map_mul] at h'
    rw [e, map_div₀ S.finsuppStrictBound (eighthPowerDifference a / a 3 ^ 8), h', map_mul, mul_div_assoc,
      div_self (hvImpl _ (pow_ne_zero _ hh)), mul_one]
  have hSubIdentity_54 : S.finsuppStrictBound (a 0 / a 1 - 1) < 1 := subLtOne_35 S.finsuppStrictBound memComplSingletonIff _ (by rw [hu0]; exact h4)
  have hPowIdentity_582 : S.finsuppStrictBound ((a 0 / a 1) ^ 2 - 1) < 1 := powLtOne_25 S.finsuppStrictBound memComplSingletonIff _ hSubIdentity_54
  have ht0Impl : S.finsuppStrictBound ((a 0 / a 1) ^ 4 - 1) ≤ S.finsuppStrictBound 2 := by
    refine not_lt.1 fun hc => ?_
    have e := Valuation.map_add_eq_of_lt_left S.finsuppStrictBound hc
    have : S.finsuppStrictBound ((a 0 / a 1) ^ 8 - 1) =
        S.finsuppStrictBound ((a 0 / a 1) ^ 4 - 1) * S.finsuppStrictBound ((a 0 / a 1) ^ 4 - 1) := by
      rw [show (a 0 / a 1) ^ 8 - 1 = ((a 0 / a 1) ^ 4 - 1) * ((a 0 / a 1) ^ 4 - 1 + 2) by ring,
        map_mul, e]
    rw [hu0, show (4 : F) = 2 * 2 by norm_num, map_mul] at this
    exact absurd this (ne_of_lt (lt_of_lt_of_le
      (mul_lt_mul_of_pos_right hc (zero_lt_iff.2 (hvImpl _ two_ne_zero))) (mul_le_mul' le_rfl hc.le)))
  have hMaxNonnegativeEqBy : maxNonnegative_3 D S.finsuppStrictBound S.δ0 a ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 := by
    rw [hSymbol_68, hValuation_12 _ hLamIdentity_78 hLamIdentity_77 hLamIdentity_74, ← hX]
  have hNonnegativeEqBy_11 : pairedWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a ≤ S.finsuppStrictBound 2 * X := by
    have := hSymbol_79; simpa only [maxNonnegativeNonnegative, hMaxNonnegativeEqBy, ↓reduceIte] using this
  have hNonnegativeNeDivNeZero : S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) ≤ pairedWronskianRatio D S.finsuppStrictBound a := by
    rw [pairedWronskianRatio, ← hLamIdentity_77, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul' (le_max_left _ _) le_rfl
  have hValuationDistinct_9 : S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3))) ≤ S.finsuppStrictBound (2 * submoduleInProof_19 D a) := by
    rw [map_mul, map_mul S.finsuppStrictBound 2, ← hValueNeZero_27, ← hX]; exact (mul_le_mul' hNonnegativeNeDivNeZero le_rfl).trans hNonnegativeEqBy_11
  have hLogEqLogLeSelf : S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) ≤ S.finsuppStrictBound (4 * lam D a * (a 1 / a 3)) := by
    have hSubmoduleNeMulNeZero_2 : 2 * submoduleInProof_19 D a ≠ 0 := mul_ne_zero two_ne_zero lamInProof_78
    have hz : S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * submoduleInProof_19 D a)) ≤ 1 :=
      oneBound_319 S.finsuppStrictBound hSubmoduleNeMulNeZero_2 (by rw [mul_div_cancel₀ _ hSubmoduleNeMulNeZero_2]; exact hValuationDistinct_9)
    refine mapMulMulLeOfLeOneRightLe_2 S.finsuppStrictBound
      (z := coordinateWronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) / (2 * submoduleInProof_19 D a) * (a 1 / a 0)) ?_ ?_
    · rw [submoduleInProof_19]; field_simp; ring
    · rw [map_mul, map_div₀ S.finsuppStrictBound (a 1), ← hLamIdentity_78, div_self (hvImpl _ ha0), mul_one]; exact hz
  have hLamEqBy_36 : S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) ≤ S.finsuppStrictBound (lam D a) := by
    refine hLogEqLogLeSelf.trans (mapMulMulLeOfLeOneRightLe_2 S.finsuppStrictBound (z := 4 * (a 1 / a 3)) (by ring) ?_)
    rw [map_mul]; exact mul_le_one' h4.le listHeightLog.le
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(coordinateWronskian D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]; simp only [coordinateWronskian, smul_eq_mul]; field_simp; ring
  have isHomogeneousTotalDegree_4 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]; simp only [lam, coordinateWronskian, smul_eq_mul]; field_simp
  have hLamEqBy_37 : S.finsuppStrictBound (D (a 0 / a 1) / (a 0 / a 1)) ≤ S.finsuppStrictBound (lam D a) := by
    rw [hDA, Valuation.map_neg]; exact hLamEqBy_36
  have hAevalIdentityEqBy_3 : S.finsuppStrictBound (aevalIdentity_46 D a / 2) < X := by
    rw [hX]
    have hNeInProof : 4 * lam D a * (a 1 / a 3) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hlam) hh
    refine mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := coordinateWronskian D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3)) *
      (a 1 / a 3) * (a 0 / a 1) ^ 8) ?_ lamInProof_78 ?_
    · rw [aevalIdentity_46, submoduleInProof_19]; field_simp; ring
    · have hq : S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1) / (4 * lam D a * (a 1 / a 3))) ≤ 1 :=
        oneBound_319 S.finsuppStrictBound hNeInProof (by rw [mul_div_cancel₀ _ hNeInProof]; exact hLogEqLogLeSelf)
      rw [map_mul, map_mul, map_pow, hA0Impl, one_pow, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' hq) listHeightLog
  have hR0Impl := (arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 memComplSingletonIff S.subgroupEquivIdentity).2
  have hF0 := lamBound_57 K F D S.finsuppStrictBound S.δ0 a memComplSingletonIff S.subgroupEquivIdentity hR0Impl aevalElim_16 hSubIdentity_54
  have hsdImpl := hsym d (a 0 / a 1) (a 1 / a 3) hA hh
  have hT : ∀ g, S.finsuppStrictBound g < X → S.w d g < X := fun g hg => (htrImpl d g X hflatImpl.2.1).1 hg
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := by simpa using S.hPrimrecSuccEqZero 1
  have coefficientNormInProof : ∀ g, S.finsuppStrictBound g < 1 → S.w d g < 1 := fun g hg => (htrImpl d g 1 hPrimrecSuccIdentity_4).1 hg
  have hGamEqPow : S.w d (a 0 / a 1 - 1) < 1 := coefficientNormInProof _ hSubIdentity_54
  have gam_3 : S.w d (a 0 / a 1) = 1 := by
    have := Valuation.map_one_add_of_lt (S.w d) hGamEqPow; rwa [add_sub_cancel] at this
  have hSymbol_10 : S.w d 2 = S.finsuppStrictBound 2 := by
    have hl := S.size d 2
    have ho : primrecSucc (S.w d 2) = 0 := by have := S.const d 2; rwa [map_ofNat] at this
    have hONonneg_2 := S.hPrimrecSuccEqZero 2
    refine le_antisymm (not_lt.1 fun h => ?_) (not_lt.1 fun h => ?_)
    · rcases (hcmp _ _ (hvImpl _ two_ne_zero) (hvImpl _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, hONonneg_2] at h'; exact lt_irrefl _ h'
    · rcases (hcmp _ _ (hvImpl _ two_ne_zero) (hvImpl _ two_ne_zero)).1 h with h' | ⟨-, h'⟩
      · rw [hl] at h'; exact lt_irrefl _ h'
      · rw [ho, hONonneg_2] at h'; exact lt_irrefl _ h'
  have hud : S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d 2 := by
    rw [hSymbol_10]; exact (htrImpl d _ (S.finsuppStrictBound 2) (S.hPrimrecSuccEqZero 2)).1 (by rw [hu0]; exact hOrderBound)
  have hbdImpl : eighthPowerGapRatio (S.w d) a < S.w d 2 * firstPairValuationRatio (S.w d) a ^ 8 := by
    have hNeInProof : maxCoordinateValuation (S.w d) a ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hvImpl _ ha0)) (hnA _))
    rw [eighthPowerGapRatio, firstPairValuationRatio, div_pow, ← mul_div_assoc, div_eq_mul_inv, div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (zero_lt_iff.2 (inv_ne_zero (pow_ne_zero _ hNeInProof)))
    rw [show eighthPowerDifference a = a 1 ^ 8 * ((a 0 / a 1) ^ 8 - 1) by rw [eighthPowerDifference]; field_simp, map_mul, map_pow,
      mul_comm (S.w d 2)]
    calc S.w d (a 1) ^ 8 * S.w d ((a 0 / a 1) ^ 8 - 1) < S.w d (a 1) ^ 8 * S.w d 2 :=
          mul_lt_mul_of_pos_left hud (zero_lt_iff.2 (pow_ne_zero _ (hvImpl _ ha1Impl)))
      _ ≤ max (S.w d (a 0)) (S.w d (a 1)) ^ 8 * S.w d 2 :=
          mul_le_mul' (pow_le_pow_left' (le_max_right _ _) 8) le_rfl
  obtain ⟨symbolInProof_5, hd2Impl, hD3EqAdd, hLamIdentity_76, -⟩ := lamIdentity_66 K F D (S.w d) (S.δ d) a h2InProof_3 aevalElim_16 hLeAntisymmIdentity_6 hSymbol_70 hbdImpl
  have hSymbol_33 := hValuation_4 _ symbolInProof_5 hD3EqAdd
  have hSymbol := hEquivIdentity_6 _ symbolInProof_5 hD3EqAdd hLamIdentity_76
  have psumInProof : S.w d (submoduleInProof_19 D a) < X := by
    have h := hd
    rw [hSymbol_59, hValuation_12 _ symbolInProof_5 hD3EqAdd hLamIdentity_76] at h
    exact lt_of_pow_lt_pow_left' 2 (not_le.1 h)
  have hInsertNotMem := (arithmeticAllDegreesForm K F (S.w d) (S.δ d) h2InProof_3 (S.ap d)).2
  have finiteDimensionalInProof_43 := lamBound_57 K F D (S.w d) (S.δ d) a h2InProof_3 (S.ap d) hInsertNotMem aevalElim_16 hGamEqPow
  have hG := symbolLeMax K F D (S.w d) (S.δ d) a (S.ap d) aevalElim_16
  set s0 := symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) with evalIff_76
  set s := symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) with hsdef
  set P := (a 1 / a 3) ^ 4 * lam D a ^ 2 with hPdef
  have hSubmoduleIdentity_84 : submoduleInProof_19 D a = 2 * P := by rw [submoduleInProof_19, hPdef]; ring
  have hX2 : S.finsuppStrictBound P * S.finsuppStrictBound 2 = X := by rw [hX, hSubmoduleIdentity_84, map_mul S.finsuppStrictBound 2 P]; exact mul_comm _ _
  have hMaxEqDivNonneg : max (S.finsuppStrictBound (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.finsuppStrictBound 4) (S.finsuppStrictBound ((a 0 / a 1) ^ 8 - 1))) ≤ S.finsuppStrictBound 2 := by
    refine max_le ?_ (max_le hOrderBound.le (by rw [hu0]; exact hOrderBound.le))
    rw [map_mul]; exact mul_le_of_le_one_right' hPowIdentity_582.le
  have hUnfoldIdentity_2 : S.finsuppStrictBound (equivPermLam_2 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2]; exact hF0.trans (mul_le_mul' le_rfl hMaxEqDivNonneg)
  have hGt_29 : S.finsuppStrictBound (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rw [← hX2, map_mul]; exact mul_le_mul' le_rfl ht0Impl
  have hs0 : S.finsuppStrictBound (2 * s0) ≤ S.finsuppStrictBound (lam D a) := by
    have hk : S.finsuppStrictBound (P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a))) ≤ X := by
      rw [show P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) = equivPermLam_2 D S.δ0 a -
        P * ((a 0 / a 1) ^ 4 - 1) - (equivPermLam_2 D S.δ0 a - P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a) +
        (a 0 / a 1) ^ 4 - 1)) by ring]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hSymbol_85.le hGt_29) hUnfoldIdentity_2
    have hu : S.finsuppStrictBound ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) ≤ 1 := by
      refine oneBound_319 S.finsuppStrictBound lamInProof_78 ?_
      rw [show submoduleInProof_19 D a * ((a 0 / a 1) ^ 8 * (2 * s0 / lam D a)) =
        P * ((a 0 / a 1) ^ 8 * (4 * s0 / lam D a)) by rw [hSubmoduleIdentity_84]; ring, ← hX]
      exact hk
    refine mapMulMulLeOfLeOneRightLe_2 S.finsuppStrictBound (z := (a 0 / a 1) ^ 8 * (2 * s0 / lam D a) / (a 0 / a 1) ^ 8)
      (by field_simp) ?_
    rw [map_div₀, map_pow, hA0Impl, one_pow, div_one]; exact hu
  have hLamEqBy_14 : S.finsuppStrictBound (s - s0) ≤ S.finsuppStrictBound (2 * lam D a) := by
    rw [isHomogeneousTotalDegree_4, max_eq_right hLamEqBy_37, ← map_mul] at hsdImpl; exact hsdImpl
  have hs : S.finsuppStrictBound (2 * s) ≤ S.finsuppStrictBound (lam D a) := by
    rw [show 2 * s = 2 * s0 + 2 * (s - s0) by ring]
    refine Valuation.map_add_le _ hs0 ?_
    refine (mapMulMulLeOfLeOneRightLe_2 S.finsuppStrictBound (z := 2) (by ring) memComplSingletonIff.le).trans (hLamEqBy_14.trans ?_)
    exact mapMulMulLeOfLeOneRightLe_2 S.finsuppStrictBound (z := 2) (by ring) memComplSingletonIff.le
  have hLamEqBy_38 : S.finsuppStrictBound (2 * (s0 - s)) ≤ S.finsuppStrictBound (4 * lam D a) := by
    rw [map_mul, Valuation.map_sub_swap, show (4 : F) * lam D a = 2 * (2 * lam D a) by ring,
      map_mul S.finsuppStrictBound 2 (2 * lam D a)]
    exact mul_le_mul' le_rfl hLamEqBy_14
  have hLamEqBy_26 : S.finsuppStrictBound (2 * (s0 + s)) ≤ S.finsuppStrictBound (lam D a) := by
    rw [mul_add]; exact Valuation.map_add_le _ hs0 hs
  have hLamIdentity_38 : S.finsuppStrictBound (4 * lam D a) < S.finsuppStrictBound (lam D a) :=
    mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 4) (by ring) hlam h4
  have hSymbol_9 : maxCoordinateValuation (S.w d) (existsFrameFlat a) = maxCoordinateValuation (S.w d) a := by
    unfold maxCoordinateValuation
    apply le_antisymm
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 1)
    · refine Finset.sup_le fun i _ => ?_
      fin_cases i
      · exact Finset.le_sup (f := fun i => S.w d (existsFrameFlat a i)) (Finset.mem_univ 2)
      · exact Finset.le_sup (f := fun i => S.w d (existsFrameFlat a i)) (Finset.mem_univ 3)
      · exact Finset.le_sup (f := fun i => S.w d (existsFrameFlat a i)) (Finset.mem_univ 0)
      · exact Finset.le_sup (f := fun i => S.w d (existsFrameFlat a i)) (Finset.mem_univ 1)
  have hmi : scaledDifferentialMinor D (S.δ d) (existsFrameFlat a) 0 = scaledDifferentialMinor D (S.δ d) a 2 := by
    unfold scaledDifferentialMinor; congr 1; simp [deletedCoordinateMinor, existsFrameFlat, Matrix.det_fin_three, Fin.succAbove]; ring
  have hnuImpl : S.w d (a 2) * S.w d (equivPerm_6 D (S.δ d) (existsFrameFlat a)) ≤ S.w d 2 * X := by
    have h1Impl : derivativeInProof_2 D (S.w d) (S.δ d) (existsFrameFlat a) ≤ univSup_4 D (S.w d) (S.δ d) a :=
      Finset.le_sup (f := fun k => derivativeInProof_2 D (S.w d) (S.δ d) (equivPermLam k a)) (Finset.mem_univ 2)
    have h2' : univSup_4 D (S.w d) (S.δ d) a ≤ S.w d 2 * X := by
      have := hSymbol_81; simpa only [maxNonnegativeNonnegative, hd, ↓reduceIte] using this
    have e : S.w d (existsFrameFlat a 0) = maxCoordinateValuation (S.w d) (existsFrameFlat a) := by rw [hSymbol_9]; exact hd2Impl
    have h3Impl : derivativeInProof_2 D (S.w d) (S.δ d) (existsFrameFlat a) =
        S.w d (a 2) * S.w d (equivPerm_6 D (S.δ d) (existsFrameFlat a)) := by
      rw [derivativeInProof_2, ite_cond_eq_true _ _ (eq_true e), hSymbol_9, ← hd2Impl]
    rw [← h3Impl]; exact h1Impl.trans h2'
  have hE : S.w d ((scaledDifferentialMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ X := by
    have e : 2 * ((scaledDifferentialMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) =
        a 2 * equivPerm_6 D (S.δ d) (existsFrameFlat a) * (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) := by
      have hEquivPermIdentity : equivPerm_6 D (S.δ d) (existsFrameFlat a) =
          (scaledDifferentialMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) / a 2 ^ 7 := by
        rw [equivPerm_6, hmi]; rfl
      rw [hEquivPermIdentity]; field_simp
    have hu : S.w d (a 2 ^ 6 / (a 3 ^ 6 * (a 0 / a 1) ^ 2)) = 1 := by
      rw [map_div₀, map_mul, map_pow, map_pow, map_pow, gam_3, hd2Impl, ← hD3EqAdd, one_pow, mul_one,
        div_self (pow_ne_zero _ (hvImpl _ ha3Impl))]
    have h' : S.w d 2 * S.w d ((scaledDifferentialMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) ≤ S.w d 2 * X := by
      rw [← map_mul, e, map_mul, hu, mul_one, map_mul]; exact hnuImpl
    exact le_of_mul_le_mul_left h' (zero_lt_iff.2 (hvImpl _ two_ne_zero))
  have hPowEqBy_557 : S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ≤ X := by
    rcases le_or_gt (S.w d ((a 0 / a 1) ^ 4 - 1)) (S.w d 2) with ht | ht
    · refine le_of_lt (lt_of_le_of_lt ?_ psumInProof)
      rw [hSubmoduleIdentity_84, map_mul (S.w d) 2 P, map_mul (S.w d) P, mul_comm (S.w d 2)]
      exact mul_le_mul' le_rfl ht
    · have htne : (a 0 / a 1) ^ 4 - 1 ≠ 0 := by
        intro h; rw [h, map_zero] at ht; exact absurd ht (not_lt.2 zero_le)
      have e := Valuation.map_add_eq_of_lt_left (S.w d) ht
      have hnb : eighthPowerGapRatio (S.w d) a = S.w d ((a 1 / a 3) ^ 8 * ((a 0 / a 1) ^ 4 - 1) ^ 2) := by
        rw [eighthPowerGapRatio, ← hD3EqAdd, show eighthPowerDifference a = a 3 ^ 8 * ((a 1 / a 3) ^ 8 * (((a 0 / a 1) ^ 4 - 1) *
          ((a 0 / a 1) ^ 4 - 1 + 2))) by rw [eighthPowerDifference]; field_simp; ring, map_mul (S.w d) (a 3 ^ 8),
          map_pow (S.w d) (a 3) 8, mul_div_cancel_left₀ _ (pow_ne_zero _ (hvImpl _ ha3Impl))]
        simp only [map_mul, map_pow, e, sq]
      have hle : S.w d 4 * firstPairValuationRatio (S.w d) a ^ 8 ≤ eighthPowerGapRatio (S.w d) a := by
        rw [hnb, hSymbol_33, show (4 : F) = 2 * 2 by norm_num]
        simp only [map_mul, map_pow, sq]
        rw [mul_comm (S.w d 2 * S.w d 2)]
        exact mul_le_mul' le_rfl (mul_le_mul' ht.le ht.le)
      have hpos : weightedWronskianRatio D (S.w d) a = S.w d (P * ((a 0 / a 1) ^ 4 - 1)) ^ 2 := by
        rw [weightedWronskianRatio, max_eq_left hle, hnb, hSymbol, hSymbol_33]
        simp only [← map_pow, ← map_mul, ← map_div₀]
        congr 1; rw [hPdef]; field_simp
      have hz : weightedWronskianRatio D (S.w d) a ≤ X ^ 2 := by
        rw [← hSymbol_59, maxNonnegative_3]; exact le_trans (le_max_right _ _) (le_max_left _ _)
      rw [hpos] at hz
      exact (pow_le_pow_iff_left₀ zero_le zero_le two_ne_zero).1 hz
  have hLam_18 : S.w d (equivPermLam_2 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) +
      (a 0 / a 1) ^ 4 - 1)) < X := by
    refine lt_of_le_of_lt finiteDimensionalInProof_43 ?_
    have k1Impl : S.w d P * S.w d (2 * ((a 0 / a 1) ^ 2 - 1)) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := (a 0 / a 1) ^ 2 - 1) (by rw [hSubmoduleIdentity_84]; ring) lamInProof_78 hPowIdentity_582
    have k2Impl : S.w d P * S.w d 4 < X := by
      rw [← map_mul]; apply hT; rw [hX]
      exact mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 2) (by rw [hSubmoduleIdentity_84]; ring) lamInProof_78 memComplSingletonIff
    have k3 : S.w d P * S.w d ((a 0 / a 1) ^ 8 - 1) < X := by
      rw [← map_mul]; apply hT; rw [hX]
      refine mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := ((a 0 / a 1) ^ 8 - 1) / 2) (by rw [hSubmoduleIdentity_84]; ring) lamInProof_78 ?_
      rw [map_div₀, hu0, show (4 : F) = 2 * 2 by norm_num, map_mul,
        mul_div_cancel_right₀ _ (hvImpl _ two_ne_zero)]
      exact memComplSingletonIff
    rcases max_cases (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact k1Impl
    · rcases max_cases (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h']
      · exact k2Impl
      · exact k3
  generalize hg : scaledDifferentialMinor D (S.δ d) a 2 + 4 * (a 0 * a 1 * a 3) * s = g at hG
  have hc : 2 * a 3 ^ 6 * (a 0 / a 1) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ ha3Impl)) (pow_ne_zero _ hA)
  have hq : S.finsuppStrictBound (2 * s / lam D a) ≤ 1 :=
    oneBound_319 S.finsuppStrictBound hlam (by rw [mul_div_cancel₀ _ hlam]; exact hs)
  have hSymbol_53 : S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) /
      (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
    have key : ∀ z : F, S.finsuppStrictBound z ≤ S.finsuppStrictBound (lam D a) →
        S.w d g ≤ S.w d (8 * (a 0 * a 1 * a 3) * z) →
        S.w d ((g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)) < X := by
      intro z hz hgzImpl
      have hY0Impl : S.finsuppStrictBound (8 * (a 0 * a 1 * a 3) * z) ≤ S.finsuppStrictBound (8 * (a 0 * a 1 * a 3) * lam D a) :=
        mulBoundInProof_429 S.finsuppStrictBound (8 * (a 0 * a 1 * a 3)) hz
      rw [show (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) =
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (g * g) +
          -((2 * a 3 ^ 6 * (a 0 / a 1) ^ 2)⁻¹ * (8 * (a 0 * a 1 * a 3) * s) * g) by ring]
      refine Valuation.map_add_lt _ ?_ ?_
      · refine lt_of_le_of_lt (mulBoundInProof_460 (S.w d) _ hgzImpl) (hT _ ?_)
        refine lt_of_le_of_lt (mulBoundInProof_460 S.finsuppStrictBound _ hY0Impl) ?_
        rw [hX]
        exact mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 16) (by rw [submoduleInProof_19]; field_simp; ring) lamInProof_78 expInProof_148
      · rw [Valuation.map_neg]
        refine lt_of_le_of_lt (mulBoundInProof_429 (S.w d) _ hgzImpl) (hT _ ?_)
        refine lt_of_le_of_lt (mulBoundInProof_429 S.finsuppStrictBound _ hY0Impl) ?_
        rw [hX]
        refine mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 8 * (2 * s / lam D a)) (by rw [submoduleInProof_19]; field_simp; ring) lamInProof_78 ?_
        rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) h8Impl
    rcases le_total (S.w d (D (a 0 / a 1) / (a 0 / a 1))) (S.w d (lam D a)) with hm | hm
    · rw [max_eq_right hm] at hG
      exact key (lam D a) le_rfl (by simpa only [map_mul, mul_assoc] using hG)
    · rw [max_eq_left hm] at hG
      exact key _ hLamEqBy_37 (by simpa only [map_mul, mul_assoc] using hG)
  have hMulBound_26 : S.finsuppStrictBound (8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2)) < X := by
    rw [hX]
    refine mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2)
      (by rw [submoduleInProof_19]; field_simp; ring) lamInProof_78 ?_
    refine oneStrictBound_58 S.finsuppStrictBound (y := lam D a ^ 2) ?_
    rw [show lam D a ^ 2 * (4 * (s0 ^ 2 - s ^ 2) / lam D a ^ 2) =
      2 * (s0 - s) * (2 * (s0 + s)) by field_simp; ring]
    calc S.finsuppStrictBound (2 * (s0 - s) * (2 * (s0 + s))) ≤ S.finsuppStrictBound (4 * lam D a) * S.finsuppStrictBound (lam D a) := by
          rw [map_mul]; exact mul_le_mul' hLamEqBy_38 hLamEqBy_26
      _ < S.finsuppStrictBound (lam D a ^ 2) := by
          rw [← map_mul]
          exact mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 4) (by ring) (pow_ne_zero _ hlam) h4
  have hT2Impl : S.finsuppStrictBound (aevalIdentity_46 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8)) < X := by
    refine lt_of_le_of_lt (mapMulMulLeOfLeOneRightLe_2 S.finsuppStrictBound rfl ?_) hAevalIdentityEqBy_3
    refine le_trans (Valuation.map_sub _ _ _) (max_le (by rw [map_one]) ?_)
    rw [map_div₀, map_one, map_pow, hA0Impl, one_pow, div_one]
  have coefficientNormMvPolynomial : S.finsuppStrictBound (4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s)) < X := by
    rw [hX]
    refine mapMulMulLtOfLtOneRightLt S.finsuppStrictBound (z := 2 * (s0 - s) / lam D a) (by rw [submoduleInProof_19]; field_simp; ring) lamInProof_78 ?_
    refine oneStrictBound_58 S.finsuppStrictBound (y := lam D a) ?_
    rw [mul_div_cancel₀ _ hlam]
    exact lt_of_le_of_lt hLamEqBy_38 hLamIdentity_38
  have hM : S.w d ((equivPermLam_2 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
      (equivPermLam_2 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
      (a 0 / a 1) ^ 8) ≤ X := by
    rw [map_div₀, map_pow, gam_3, one_pow, div_one]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ hPowEqSqLe.le hPowEqBy_557) hLam_18.le
  have hplImpl : coordinateWronskian D a 3 1 = lam D a * (a 1 * a 3) := by rw [lam]; field_simp
  have hmainImpl : Q D S.δ0 a =
      (scaledDifferentialMinor D (S.δ d) a 2 ^ 2 + a 3 * a 0 * coordinateWronskian D a 3 1 * coordinateWronskian D a 0 1) /
        (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      8 * (a 1 / a 3) ^ 4 * (s0 ^ 2 - s ^ 2) + aevalIdentity_46 D a / 2 * (1 - 1 / (a 0 / a 1) ^ 8) -
      (g ^ 2 - 8 * (a 0 * a 1 * a 3) * s * g) / (2 * a 3 ^ 6 * (a 0 / a 1) ^ 2) +
      (equivPermLam_2 D (S.δ d) a - P * ((a 0 / a 1) ^ 4 - 1) -
        (equivPermLam_2 D (S.δ d) a - P * ((a 0 / a 1) ^ 8 * (4 * s / lam D a) + (a 0 / a 1) ^ 4 - 1))) /
        (a 0 / a 1) ^ 8 +
      4 * (a 1 / a 3) ^ 4 * lam D a * (s0 - s) := by
    rw [Q, coeffGt, ← evalIff_76, aevalIdentity_46, submoduleInProof_19, ← hg, hplImpl, hPdef]
    field_simp
    ring
  rw [hmainImpl]
  refine Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_sub_le _
    (Valuation.map_add_le _ (Valuation.map_add_le _ hE (hT _ hMulBound_26).le) (hT _ hT2Impl).le)
    hSymbol_53.le) hM) (hT _ coefficientNormMvPolynomial).le

theorem mapZeroNotLtZeroLt_3 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (x y : F) (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : S.w d x < S.w d y := by
  obtain ⟨-, h2, -, -, -⟩ := symbolLeMul_2 K F D S
  have hy : y ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt_zero' h
  by_cases hx : x = 0
  · subst hx
    rw [map_zero]
    exact zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)
  have hx0 : S.finsuppStrictBound x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hy0 : S.finsuppStrictBound y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hxd : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have distInProof_13 : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have hl : logLeNatAbs (S.finsuppStrictBound x) < logLeNatAbs (S.finsuppStrictBound y) := by
    rcases (h2 _ _ hx0 hy0).1 h with h' | ⟨-, h'⟩
    · exact h'
    · rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero] at h'
      exact absurd h' (lt_irrefl _)
  exact (h2 _ _ hxd distInProof_13).2 (Or.inl (by rw [S.size, S.size]; exact hl))

theorem notLtLe (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (x y : F) (h : S.w d x ≤ S.w d y) : S.finsuppStrictBound x ≤ S.finsuppStrictBound y :=
  not_lt.1 fun h' => not_lt.2 h (mapZeroNotLtZeroLt_3 K F D S d y x h')

theorem xIdentity_218 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) (X : Γ) (hX : X ≠ 0) (subgroupZMod_3 : primrecSucc X = 0)
    (h : S.w d g = X) : S.finsuppStrictBound g = X := by
  obtain ⟨-, h2, -, -, -⟩ := symbolLeMul_2 K F D S
  have hg : g ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact hX h.symm
  have hg0 : S.finsuppStrictBound g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  have hs := S.size d g
  rw [h] at hs
  rcases lt_trichotomy (S.finsuppStrictBound g) X with hlt | heq | hgt
  · exfalso
    rcases (h2 _ _ hg0 hX).1 hlt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.hPrimrecSuccEqZero, subgroupZMod_3] at h'
      exact lt_irrefl _ h'
  · exact heq
  · exfalso
    rcases (h2 _ _ hX hg0).1 hgt with h' | ⟨-, h'⟩
    · rw [← hs] at h'
      exact lt_irrefl _ h'
    · rw [S.hPrimrecSuccEqZero, subgroupZMod_3] at h'
      exact lt_irrefl _ h'

theorem subLtT_2 {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 < t)
    (h : w (y ^ 2 - 1) < t ^ 2) : w (y - 1) < t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_lt_of_le h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 (pow_le_pow_left₀ zero_le' H 2) h

theorem subLeT {F : Type} [Field F] (w : Valuation F Γ) (y : F) (t : Γ) (h2 : w 2 ≤ t)
    (h : w (y ^ 2 - 1) ≤ t ^ 2) : w (y - 1) ≤ t := by
  by_contra H
  push_neg at H
  have h1 : w 2 < w (y - 1) := lt_of_le_of_lt h2 H
  have h3 : w (y + 1) = w (y - 1) := by
    have e : y + 1 = (y - 1) + 2 := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ h1]
  have e2 : y ^ 2 - 1 = (y - 1) * (y + 1) := by ring
  rw [e2, map_mul, h3, ← pow_two] at h
  exact not_lt.2 h (pow_lt_pow_left₀ H zero_le' two_ne_zero)

theorem valuePos_174 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F)
    (ha : ∀ i, a i ≠ 0) : 0 < firstPairValuationRatio w a := by
  have h0 : 0 < w (a 0) := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (ha 0))
  have hA : 0 < maxCoordinateValuation w a :=
    lt_of_lt_of_le h0 (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
  exact div_pos (lt_of_lt_of_le h0 (le_max_left _ _)) hA

theorem lamIdentity_143 (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (a : Fin 4 → F) (L : Γ) (h2 : w 2 < 1) (aevalElim_16 : SubMatrixRelEqCases D a)
    (hem : firstPairValuationRatio w a < 1) (hradImpl : ToMultisetCondition D w δ a) (hb : eighthPowerGapRatio w a < w 2 * firstPairValuationRatio w a ^ 8)
    (hspImpl : inlIdentityInr D w a = L) :
    w (a 0) = w (a 1) ∧ maxCoordinateValuation w a = w (a 3) ∧ firstPairValuationRatio w a = w (a 1 / a 3) ∧ w (lam D a) = L ∧
      maxWronskianRatio D w a = L * w (a 1 / a 3) ∧ eighthPowerGapRatio w a = w (eighthPowerDifference a / a 3 ^ 8) := by
  obtain ⟨h01Impl, hExpIdentity_9, hLtOfLeOfLtIdentity_5, hl, -⟩ := lamIdentity_66 K F D w δ a h2 aevalElim_16 hem hradImpl hb
  have hle : max (w (a 0)) (w (a 1)) ≤ maxCoordinateValuation w a :=
    max_le (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 0))
      (Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ 1))
  have h23 : max (w (a 2)) (w (a 3)) = maxCoordinateValuation w a := by rw [hExpIdentity_9, hLtOfLeOfLtIdentity_5, max_self]
  have hscImpl : smallerPairValuationRatio w a = firstPairValuationRatio w a := by
    rw [smallerPairValuationRatio, firstPairValuationRatio, h23, min_eq_left hle]
  have symbolInProof_4 : firstPairValuationRatio w a = w (a 1 / a 3) := by
    rw [firstPairValuationRatio, h01Impl, max_self, ← hLtOfLeOfLtIdentity_5, map_div₀]
  have hNeInProof : firstPairValuationRatio w a ≠ 0 := (valuePos_174 w a aevalElim_16.ne).ne'
  have hep : maxWronskianRatio D w a = L * firstPairValuationRatio w a := by
    rw [inlIdentityInr, hscImpl] at hspImpl
    rw [← hspImpl, div_mul_cancel₀ _ hNeInProof]
  refine ⟨h01Impl, hLtOfLeOfLtIdentity_5.symm, symbolInProof_4, ?_, by rw [hep, symbolInProof_4], ?_⟩
  · rw [hep] at hl
    exact mul_right_cancel₀ hNeInProof hl
  · rw [eighthPowerGapRatio, ← hLtOfLeOfLtIdentity_5, map_div₀, map_pow]

theorem submoduleLtX {F : Type} [Field F] (w : Valuation F Γ) (X : Γ) (submoduleInProof_19 N u v α A E : F)
    (lamInProof_78 : w submoduleInProof_19 = X) (hN : w N = X) (hX : X ≠ 0) (hA : w A = 1) (tailInProof_5 : w (A ^ 8 - 1) < 1)
    (h2 : w 2 < 1) (hα : w α ≤ 1) (hE : E = N - submoduleInProof_19 * (A ^ 8 * v + α)) (hEX : w E < X)
    (huv : w (u - v) < 1) :
    w (submoduleInProof_19 * (u ^ 2 + u) - submoduleInProof_19 * (α ^ 2 + α) - N ^ 2 / submoduleInProof_19 - N) < X := by
  have hL0Impl : submoduleInProof_19 ≠ 0 := by
    intro h
    rw [h, map_zero] at lamInProof_78
    exact hX lamInProof_78.symm
  have hA0Impl : A ≠ 0 := by
    intro h
    rw [h, map_zero] at hA
    exact zero_ne_one hA
  have hUnderIdentity : 0 < X := zero_lt_iff.2 hX
  have hNlt : w (N / submoduleInProof_19) = 1 := by rw [map_div₀, hN, lamInProof_78, div_self hX]
  have hy1 : w (N / submoduleInProof_19 - α) ≤ 1 := Valuation.map_sub_le _ hNlt.le hα
  have liminfInProof : w (E / submoduleInProof_19) < 1 := by rw [map_div₀, lamInProof_78, div_lt_one₀ hUnderIdentity]; exact hEX
  have hvy : w (v - (N / submoduleInProof_19 - α)) < 1 := by
    have e : v - (N / submoduleInProof_19 - α) = ((N / submoduleInProof_19 - α) * (1 - A ^ 8) - E / submoduleInProof_19) / A ^ 8 := by
      rw [hE]; field_simp; try ring
    rw [e, map_div₀, map_pow, hA, one_pow, div_one]
    refine Valuation.map_sub_lt _ ?_ liminfInProof
    rw [map_mul, Valuation.map_sub_swap _ 1 (A ^ 8)]
    exact (mul_le_mul_left hy1 _).trans_lt (by rw [one_mul]; exact tailInProof_5)
  have huy : w (u - (N / submoduleInProof_19 - α)) < 1 := by
    have e : u - (N / submoduleInProof_19 - α) = (u - v) + (v - (N / submoduleInProof_19 - α)) := by ring
    rw [e]
    exact Valuation.map_add_lt _ huv hvy
  have hu1 : w (u + (N / submoduleInProof_19 - α) + 1) ≤ 1 := by
    have e : u + (N / submoduleInProof_19 - α) + 1 = (u - (N / submoduleInProof_19 - α)) + 2 * (N / submoduleInProof_19 - α) + 1 := by ring
    rw [e]
    refine Valuation.map_add_le _ (Valuation.map_add_le _ huy.le ?_) (by rw [map_one])
    rw [map_mul]
    exact mul_le_one' h2.le hy1
  have e : submoduleInProof_19 * (u ^ 2 + u) - submoduleInProof_19 * (α ^ 2 + α) - N ^ 2 / submoduleInProof_19 - N =
      submoduleInProof_19 * (u - (N / submoduleInProof_19 - α)) * (u + (N / submoduleInProof_19 - α) + 1) - 2 * α * (N + submoduleInProof_19) := by
    field_simp; try ring
  rw [e]
  refine Valuation.map_sub_lt _ ?_ ?_
  · rw [map_mul, map_mul, lamInProof_78]
    exact (mul_le_mul_right hu1 _).trans_lt
      (by rw [mul_one]; exact mul_lt_of_lt_one_right hUnderIdentity huy)
  · rw [map_mul, map_mul]
    have hSubmoduleEqValuation : w (N + submoduleInProof_19) ≤ X := Valuation.map_add_le _ hN.le lamInProof_78.le
    calc w 2 * w α * w (N + submoduleInProof_19) ≤ w 2 * 1 * X := mul_le_mul' (mul_le_mul_right hα _) hSubmoduleEqValuation
      _ < X := by rw [mul_one]; exact mul_lt_of_lt_one_left hUnderIdentity h2

theorem xBound_21 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h1 : X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) (d : S.Dir)
    (hd : maxNonnegative_3 D (S.w d) (S.δ d) a ≤ (S.w d 2 * (firstPairValuationRatio (S.w d) a * maxWronskianRatio D (S.w d) a) ^ 2) ^ 2) :
    S.w d (Q D S.δ0 a) ≤ X := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -, hnbc, hSymbol_62, hSymbol_86, hSymbol_75, -⟩ :=
    powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  obtain ⟨h2InProof_3, hLeAntisymmIdentity_6, hSymbol_70, hSymbol_59, -, hPowEqSqLe⟩ := hdir d
  obtain ⟨hClosedBallMembership, hPrimrecSuccEqHflat, -⟩ := hflatImpl
  obtain ⟨hSumNonnegIdentity_8, hPlace_19, -⟩ := hst
  have hUnderIdentity : 0 < X := zero_lt_iff.2 hClosedBallMembership
  have memComplSingletonIff : S.finsuppStrictBound 2 < 1 := S.small
  have hNeInProof := aevalElim_16.ne
  have ha0 := hNeInProof 0
  have ha1Impl := hNeInProof 1
  have ha3Impl := hNeInProof 3
  have hRootNeValuation : (2 : F) ≠ 0 := two_ne_zero
  have hlam : lam D a ≠ 0 := div_ne_zero (aevalElim_16.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero ha1Impl ha3Impl)
  have complexInProof_10 : eighthPowerDifference a / a 3 ^ 8 ≠ 0 := div_ne_zero (sub_ne_zero.2 aevalElim_16.off.1) (pow_ne_zero _ ha3Impl)
  have hpos : ∀ (v : Valuation F Γ) (x : F), x ≠ 0 → 0 < v x :=
    fun v x hx => zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hx)
  have hw2Impl : 0 < S.finsuppStrictBound 2 := hpos _ _ hRootNeValuation
  have h4 : ∀ v : Valuation F Γ, v 4 = v 2 * v 2 := fun v => by
    rw [← map_mul]; norm_num
  have h42 : ∀ v : Valuation F Γ, v 2 < 1 → v 4 < v 2 := fun v hvImpl => by
    rw [h4]
    exact mul_lt_of_lt_one_left (hpos _ _ hRootNeValuation) hvImpl
  have hT : ∀ x y : F, S.finsuppStrictBound x < S.finsuppStrictBound y → S.w d x < S.w d y := mapZeroNotLtZeroLt_3 K F D S d
  have inlInr : S.finsuppStrictBound (equivPermLam_2 D (S.δ d) a) = X := xIdentity_218 K F D S d _ X hClosedBallMembership hPrimrecSuccEqHflat hPowEqSqLe
  have isometryInProof_8 : ∀ x : F, S.finsuppStrictBound x < X → S.w d x < X := fun x hx => by
    rw [← hPowEqSqLe]; exact hT _ _ (by rwa [inlInr])
  have hb0Impl : eighthPowerGapRatio S.finsuppStrictBound a < S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 := by
    rw [hnbc]
    exact mul_lt_mul_of_pos_right (h42 _ memComplSingletonIff) (pow_pos (valuePos_174 _ a hNeInProof) 8)
  obtain ⟨hPermIdentity, hLtOfLtOfLeDistinct_2, hEmNeZero, hAlgebraMapNeZero, hValueNeZero_27, hNbNonneg⟩ :=
    lamIdentity_143 K F D S.finsuppStrictBound S.δ0 a L memComplSingletonIff aevalElim_16 hem hSymbol_62 hb0Impl hSumNonnegIdentity_8
  have hA1 : S.finsuppStrictBound (a 0 / a 1) = 1 := by
    rw [map_div₀, hPermIdentity, div_self ((Valuation.ne_zero_iff _).2 ha1Impl)]
  have hLp : 0 < L := by rw [← hAlgebraMapNeZero]; exact hpos _ _ hlam
  have hbe : S.finsuppStrictBound (eighthPowerDifference a / a 3 ^ 8) < S.finsuppStrictBound (2 * (a 1 / a 3) ^ 8) := by
    rw [← hNbNonneg, hnbc, hEmNeZero, map_mul, map_pow]
    exact mul_lt_mul_of_pos_right (h42 _ memComplSingletonIff)
      (pow_pos (hpos _ _ (div_ne_zero ha1Impl ha3Impl)) 8)
  have hbdImpl : eighthPowerGapRatio (S.w d) a < S.w d 2 * firstPairValuationRatio (S.w d) a ^ 8 := by
    have h1Impl := hT _ _ hbe
    have h3 : 0 < S.w d (a 3 ^ 8) := hpos _ _ (pow_ne_zero _ ha3Impl)
    have e : 2 * (a 1 / a 3) ^ 8 = 2 * a 1 ^ 8 / a 3 ^ 8 := by ring
    rw [e, map_div₀, map_div₀, div_lt_div_iff_of_pos_right h3] at h1Impl
    have hA : 0 < maxCoordinateValuation (S.w d) a ^ 8 := pow_pos (lt_of_lt_of_le (hpos _ _ ha0)
      (Finset.le_sup (f := fun i => S.w d (a i)) (Finset.mem_univ 0))) 8
    calc eighthPowerGapRatio (S.w d) a = S.w d (eighthPowerDifference a) / maxCoordinateValuation (S.w d) a ^ 8 := rfl
      _ < S.w d (2 * a 1 ^ 8) / maxCoordinateValuation (S.w d) a ^ 8 := div_lt_div_of_pos_right h1Impl hA
      _ = S.w d 2 * (S.w d (a 1) / maxCoordinateValuation (S.w d) a) ^ 8 := by
        rw [map_mul, map_pow, div_pow, mul_div_assoc]
      _ ≤ S.w d 2 * firstPairValuationRatio (S.w d) a ^ 8 := mul_le_mul_right (pow_le_pow_left₀ zero_le'
          (div_le_div_of_nonneg_right (le_max_right _ _) zero_le') 8) _
  obtain ⟨-, -, hSymbol_33, hLdNonneg, hSymbol, hPowIdentity_156⟩ :=
    lamIdentity_143 K F D (S.w d) (S.δ d) a L h2InProof_3 aevalElim_16 hLeAntisymmIdentity_6 hSymbol_70 hbdImpl (hPlace_19 d)
  have hValuation_15 : ∀ v : Valuation F Γ,
      v (submoduleInProof_19 D a) = v 2 * v (a 1 / a 3) ^ 4 * v (lam D a) ^ 2 := fun v => by
    rw [submoduleInProof_19, map_mul, map_mul, map_pow, map_pow]
  have hG : ∀ c e l : Γ, c * (e * (l * e)) ^ 2 = c * e ^ 4 * l ^ 2 := fun c e l => by
    simp only [mul_pow, pow_succ, pow_zero, one_mul]; ac_rfl
  have hLamNeNegNeZero : S.finsuppStrictBound (submoduleInProof_19 D a) = X := by
    rw [hValuation_15, hAlgebraMapNeZero, ← hEmNeZero, h1]
  have psumInProof : X ≤ S.w d (submoduleInProof_19 D a) := by
    have e : S.w d 2 * (firstPairValuationRatio (S.w d) a * maxWronskianRatio D (S.w d) a) ^ 2 = S.w d (submoduleInProof_19 D a) := by
      rw [hValuation_15, hLdNonneg, hSymbol, hSymbol_33, hG]
    rw [hSymbol_59, e] at hd
    exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hd
  have hSubmoduleEqTransLe : 0 < S.w d (submoduleInProof_19 D a) := hUnderIdentity.trans_le psumInProof
  have hMaxNonnegativeEqBy : maxNonnegative_3 D S.finsuppStrictBound S.δ0 a ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 := by
    have e : S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2 = S.finsuppStrictBound (submoduleInProof_19 D a) := by
      rw [hValuation_15, hAlgebraMapNeZero, hValueNeZero_27, hEmNeZero, hG]
    rw [hSymbol_86, e, hLamNeNegNeZero]
  have hnn : pairedWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a ≤ S.finsuppStrictBound 2 * X := by
    rw [maxNonnegativeNonnegative, if_pos hMaxNonnegativeEqBy] at hSymbol_75
    exact hSymbol_75
  have hp : S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) ≤ pairedWronskianRatio D S.finsuppStrictBound a := by
    rw [pairedWronskianRatio, hLtOfLtOfLeDistinct_2, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le'
  have addBoundCls : S.finsuppStrictBound (aevalIdentity_46 D a / 2) < X := by
    have e : aevalIdentity_46 D a / 2 = coordinateWronskian D a 0 1 / a 3 ^ 2 * (lam D a * (a 1 / a 3)) * (a 1 / a 3) *
        (a 0 / a 1) ^ 7 / 2 := by
      rw [aevalIdentity_46]; field_simp; try ring
    have e2 : S.finsuppStrictBound (aevalIdentity_46 D a / 2) = S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) *
        (S.finsuppStrictBound (lam D a) * S.finsuppStrictBound (a 1 / a 3)) * S.finsuppStrictBound (a 1 / a 3) * S.finsuppStrictBound (a 0 / a 1) ^ 7 /
        S.finsuppStrictBound 2 := by
      rw [e]; simp only [map_mul, map_pow, map_div₀]
    rw [e2, hA1, one_pow, mul_one, hAlgebraMapNeZero, div_lt_iff₀ hw2Impl]
    have h5 : S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) * (L * S.finsuppStrictBound (a 1 / a 3)) ≤ S.finsuppStrictBound 2 * X := by
      rw [← hValueNeZero_27]; exact (mul_le_mul_left hp _).trans hnn
    have h6Impl : S.finsuppStrictBound (a 1 / a 3) < 1 := by rw [← hEmNeZero]; exact hem
    calc S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) * (L * S.finsuppStrictBound (a 1 / a 3)) * S.finsuppStrictBound (a 1 / a 3)
        ≤ S.finsuppStrictBound 2 * X * S.finsuppStrictBound (a 1 / a 3) := mul_le_mul_left h5 _
      _ < S.finsuppStrictBound 2 * X := mul_lt_of_lt_one_right (mul_pos hw2Impl hUnderIdentity) h6Impl
      _ = X * S.finsuppStrictBound 2 := mul_comm _ _
  have tailInProof_5 : S.finsuppStrictBound ((a 0 / a 1) ^ 8 - 1) = S.finsuppStrictBound 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = eighthPowerDifference a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      rw [eighthPowerDifference]; field_simp
    rw [e, map_div₀, map_pow, ← hNbNonneg, hnbc, ← hEmNeZero,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (valuePos_174 _ a hNeInProof).ne')]
  have frameInProof_4 : S.finsuppStrictBound ((a 0 / a 1) ^ 4 - 1) ≤ S.finsuppStrictBound 2 := by
    refine subLeT _ ((a 0 / a 1) ^ 4) (S.finsuppStrictBound 2) le_rfl ?_
    rw [(by ring : ((a 0 / a 1) ^ 4) ^ 2 = (a 0 / a 1) ^ 8), tailInProof_5, h4, pow_two]
  have hA2 : S.finsuppStrictBound ((a 0 / a 1) ^ 2 - 1) < 1 := by
    refine subLtT_2 _ _ 1 memComplSingletonIff ?_
    rw [one_pow, (by ring : ((a 0 / a 1) ^ 2) ^ 2 = (a 0 / a 1) ^ 4)]
    exact lt_of_le_of_lt frameInProof_4 memComplSingletonIff
  have isCoprimeAlgebraMap_2 : S.finsuppStrictBound (a 0 / a 1 - 1) < 1 :=
    subLtT_2 _ _ 1 memComplSingletonIff (by rw [one_pow]; exact hA2)
  have gam_3 : S.w d (a 0 / a 1 - 1) < 1 := by
    have := hT _ _ (by rwa [map_one] : S.finsuppStrictBound (a 0 / a 1 - 1) < S.finsuppStrictBound 1)
    rwa [map_one] at this
  have hR := (arithmeticAllDegreesForm K F (S.w d) (S.δ d) h2InProof_3 (S.ap d)).2
  have finiteDimensionalInProof_43 := lamBound_57 K F D (S.w d) (S.δ d) a h2InProof_3 (S.ap d) hR aevalElim_16 gam_3
  set E := equivPermLam_2 D (S.δ d) a - (a 1 / a 3) ^ 4 * lam D a ^ 2 * ((a 0 / a 1) ^ 8 *
    (4 * symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) / lam D a) + (a 0 / a 1) ^ 4 - 1) with hBallIdentity_2
  have hE0 : S.finsuppStrictBound E < X := by
    have hm : ∀ m : F, S.finsuppStrictBound m < S.finsuppStrictBound 2 →
        S.w d E ≤ S.w d ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.w d m → S.finsuppStrictBound E < X := by
      intro m hm hle
      rw [← map_mul] at hle
      have h7 := notLtLe K F D S d _ _ hle
      rw [map_mul] at h7
      refine h7.trans_lt ?_
      have hq : 0 < S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
        hpos _ _ (mul_ne_zero (pow_ne_zero _ (div_ne_zero ha1Impl ha3Impl)) (pow_ne_zero _ hlam))
      calc S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.finsuppStrictBound m
          < S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) * S.finsuppStrictBound 2 := mul_lt_mul_of_pos_left hm hq
        _ = X := by rw [← hLamNeNegNeZero, hValuation_15, map_mul, map_pow, map_pow]; ac_rfl
    rcases max_choice (S.w d (2 * ((a 0 / a 1) ^ 2 - 1)))
      (max (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1))) with hc | hc <;> rw [hc] at finiteDimensionalInProof_43
    · exact hm _ (by rw [map_mul]; exact mul_lt_of_lt_one_right hw2Impl hA2) finiteDimensionalInProof_43
    · rcases max_choice (S.w d 4) (S.w d ((a 0 / a 1) ^ 8 - 1)) with hc' | hc' <;>
        rw [hc'] at finiteDimensionalInProof_43
      · exact hm _ (h42 _ memComplSingletonIff) finiteDimensionalInProof_43
      · exact hm _ (by rw [tailInProof_5]; exact h42 _ memComplSingletonIff) finiteDimensionalInProof_43
  have isHomogeneousTotalDegree_4 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    rw [Derivation.leibniz_div]
    simp only [lam, coordinateWronskian, smul_eq_mul]
    field_simp
    try ring
  have hDA : D (a 0 / a 1) / (a 0 / a 1) = -(coordinateWronskian D a 0 1 / (a 0 * a 1)) := by
    rw [Derivation.leibniz_div]
    simp only [coordinateWronskian, smul_eq_mul]
    field_simp
    try ring
  have hrad' := hSymbol_62
  rw [ToMultisetCondition, if_pos hem] at hrad'
  have hpn : S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) <
      S.finsuppStrictBound (lam D a) * S.finsuppStrictBound (a 1 / a 3 * (a 1 / a 3)) := by
    have e1 : firstWronskianRatio D S.finsuppStrictBound a = S.finsuppStrictBound (coordinateWronskian D a 0 1 / a 3 ^ 2) := by
      rw [firstWronskianRatio, hLtOfLtOfLeDistinct_2, map_div₀, map_pow]
    have e2 : firstPairValuationRatio S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a = S.finsuppStrictBound (lam D a) * S.finsuppStrictBound (a 1 / a 3 * (a 1 / a 3)) := by
      rw [hValueNeZero_27, hEmNeZero, ← hAlgebraMapNeZero, map_mul]; ac_rfl
    rw [← e1, ← e2]; exact hrad'.1
  have hByIdentity_850 : S.finsuppStrictBound (D (a 0 / a 1) / (a 0 / a 1)) < L := by
    have e : D (a 0 / a 1) / (a 0 / a 1) =
        -(coordinateWronskian D a 0 1 / a 3 ^ 2 / (a 1 / a 3 * (a 1 / a 3)) / (a 0 / a 1)) := by
      rw [hDA]; field_simp; try ring
    have hEvalDistinct : 0 < S.finsuppStrictBound (a 1 / a 3 * (a 1 / a 3)) :=
      hpos _ _ (mul_ne_zero (div_ne_zero ha1Impl ha3Impl) (div_ne_zero ha1Impl ha3Impl))
    rw [e, Valuation.map_neg, map_div₀, hA1, div_one, map_div₀, div_lt_iff₀ hEvalDistinct, ← hAlgebraMapNeZero]
    exact hpn
  obtain ⟨-, -, -, -, hMap_10⟩ := symbolLeMul_2 K F D S
  have hsym := hMap_10 d (a 0 / a 1) (a 1 / a 3) (div_ne_zero ha0 ha1Impl) (div_ne_zero ha1Impl ha3Impl)
  rw [isHomogeneousTotalDegree_4, hAlgebraMapNeZero] at hsym
  have hIsSymmEqMatrix : S.finsuppStrictBound (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
      symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.finsuppStrictBound 2 * L :=
    hsym.trans (mul_le_mul_right (max_le hByIdentity_850.le le_rfl) _)
  have huv : S.finsuppStrictBound (coeffGt D S.δ0 a - coeffGt D (S.δ d) a) < 1 := by
    have e : coeffGt D S.δ0 a - coeffGt D (S.δ d) a = 2 * (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
        symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) / lam D a * (-1) := by
      simp only [coeffGt]; ring
    rw [e]
    simp only [map_mul, map_div₀, Valuation.map_neg, map_one, mul_one]
    rw [hAlgebraMapNeZero, div_lt_one₀ hLp]
    calc S.finsuppStrictBound 2 * S.finsuppStrictBound (symbol D (S.δ d) (a 0 / a 1) (a 1 / a 3) -
          symbol D S.δ0 (a 0 / a 1) (a 1 / a 3)) ≤ S.finsuppStrictBound 2 * (S.finsuppStrictBound 2 * L) :=
          mul_le_mul_right hIsSymmEqMatrix _
      _ < L := by
        rw [← mul_assoc]
        exact mul_lt_of_lt_one_left hLp (by rw [← h4]; exact (h42 _ memComplSingletonIff).trans memComplSingletonIff)
  have hα : S.finsuppStrictBound (((a 0 / a 1) ^ 4 - 1) / 2) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hw2Impl]; exact frameInProof_4
  have hErrBound := submoduleLtX S.finsuppStrictBound X (submoduleInProof_19 D a) (equivPermLam_2 D (S.δ d) a) (coeffGt D S.δ0 a) (coeffGt D (S.δ d) a)
    (((a 0 / a 1) ^ 4 - 1) / 2) (a 0 / a 1) E hLamNeNegNeZero inlInr hClosedBallMembership hA1
    (by rw [tailInProof_5]; exact (h42 _ memComplSingletonIff).trans memComplSingletonIff) memComplSingletonIff hα
    (by rw [hBallIdentity_2]; simp only [submoduleInProof_19, coeffGt]; ring) hE0 huv
  have hLamIdentity_50 : essFiniteTypeEqTrdeg D a = lam D a ^ 2 * (eighthPowerDifference a / a 3 ^ 8) / (2 * (a 1 / a 3) ^ 4) := by
    simp only [essFiniteTypeEqTrdeg]; field_simp; try ring
  have evalIdentity_27 : S.w d (essFiniteTypeEqTrdeg D a) ≤ X := by
    have hp2 : weightedWronskianRatio D (S.w d) a ≤ X ^ 2 := by
      rw [← hSymbol_59, maxNonnegative_3]; exact le_max_of_le_left (le_max_right _ _)
    rw [weightedWronskianRatio, hSymbol, hPowIdentity_156, hSymbol_33, ← hLdNonneg] at hp2
    rcases max_choice (S.w d (eighthPowerDifference a / a 3 ^ 8)) (S.w d 4 * S.w d (a 1 / a 3) ^ 8) with hc | hc <;>
      rw [hc] at hp2
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (eighthPowerDifference a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * S.w d (eighthPowerDifference a / a 3 ^ 8)) = S.w d ((lam D a * (a 1 / a 3)) ^ 4 *
          (eighthPowerDifference a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (eighthPowerDifference a / a 3 ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (eighthPowerDifference a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (eighthPowerDifference a / a 3 ^ 8)) = essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a := by
        rw [hLamIdentity_50, submoduleInProof_19]; field_simp; try ring
      rw [e1, e2, map_mul, pow_two] at hp2
      exact le_of_mul_le_mul_right (hp2.trans (mul_le_mul_right psumInProof X)) hSubmoduleEqTransLe
    · have e1 : (S.w d (lam D a) * S.w d (a 1 / a 3)) ^ 4 * S.w d (eighthPowerDifference a / a 3 ^ 8) ^ 2 /
          (S.w d (a 1 / a 3) ^ 4 * (S.w d 4 * S.w d (a 1 / a 3) ^ 8)) = S.w d ((lam D a *
          (a 1 / a 3)) ^ 4 * (eighthPowerDifference a / a 3 ^ 8) ^ 2 / ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8))) := by
        simp only [map_mul, map_pow, map_div₀]
      have e2 : (lam D a * (a 1 / a 3)) ^ 4 * (eighthPowerDifference a / a 3 ^ 8) ^ 2 /
          ((a 1 / a 3) ^ 4 * (4 * (a 1 / a 3) ^ 8)) = essFiniteTypeEqTrdeg D a ^ 2 := by
        rw [hLamIdentity_50]; field_simp; try ring
      rw [e1, e2, map_pow] at hp2
      exact le_of_pow_le_pow_left₀ two_ne_zero zero_le' hp2
  have hNN : S.w d (equivPermLam_2 D (S.δ d) a ^ 2 / submoduleInProof_19 D a) ≤ X := by
    rw [map_div₀, map_pow, hPowEqSqLe, div_le_iff₀ hSubmoduleEqTransLe, pow_two]
    exact mul_le_mul_right psumInProof X
  have hQ : Q D S.δ0 a = (submoduleInProof_19 D a * (coeffGt D S.δ0 a ^ 2 + coeffGt D S.δ0 a) -
      submoduleInProof_19 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) -
      equivPermLam_2 D (S.δ d) a ^ 2 / submoduleInProof_19 D a - equivPermLam_2 D (S.δ d) a) + essFiniteTypeEqTrdeg D a +
      equivPermLam_2 D (S.δ d) a ^ 2 / submoduleInProof_19 D a + equivPermLam_2 D (S.δ d) a + aevalIdentity_46 D a / 2 := by
    have e : essFiniteTypeEqTrdeg D a = submoduleInProof_19 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
      simp only [essFiniteTypeEqTrdeg, submoduleInProof_19, eighthPowerDifference]; field_simp; try ring
    rw [e, Q]; ring
  rw [hQ]
  exact Valuation.map_add_le _ (Valuation.map_add_le _ (Valuation.map_add_le _
    (Valuation.map_add_le _ (isometryInProof_8 _ hErrBound).le evalIdentity_27) hNN) hPowEqSqLe.le) (isometryInProof_8 _ addBoundCls).le

theorem oneStrictBound_38 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (t : F)
    (ht : w t ≤ 1) (hq : w (t ^ 2 + 2 * t) < 1) : w t < 1 := by
  by_contra h
  have h1 : w t = 1 := le_antisymm ht (not_lt.1 h)
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, h1, one_pow, mul_one]; exact h2
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow, h1, one_pow] at hq
  exact lt_irrefl _ hq

theorem notLeLtOfLeOfLtLe {F : Type} [Field F] (w : Valuation F Γ) (t : F)
    (hq : w (t ^ 2 + 2 * t) ≤ w 4) : w t ≤ w 2 := by
  by_contra h
  rw [not_le] at h
  have h0 : 0 < w t := lt_of_le_of_lt zero_le h
  have hlt : w (2 * t) < w (t ^ 2) := by
    rw [map_mul, map_pow, sq]; exact mul_lt_mul_of_pos_right h h0
  rw [Valuation.map_add_eq_of_lt_left _ hlt, map_pow,
    show (4 : F) = 2 ^ 2 by norm_num, map_pow] at hq
  exact absurd hq (not_le.2 (pow_lt_pow_left₀ h zero_le two_ne_zero))

theorem powBoundInProof_1838 {F : Type} [Field F] (w : Valuation F Γ) (h2 : w 2 < 1) (A : F)
    (hA : w A = 1) (h8Impl : w (A ^ 8 - 1) ≤ w 4) :
    w (A ^ 4 - 1) ≤ w 2 ∧ w (A ^ 2 - 1) < 1 ∧ w (A - 1) < 1 := by
  have h4 : w (A ^ 4 - 1) ≤ w 2 :=
    notLeLtOfLeOfLtLe w _ (by rw [show (A ^ 4 - 1) ^ 2 + 2 * (A ^ 4 - 1) = A ^ 8 - 1 by ring]; exact h8Impl)
  have hle : ∀ B : F, w B = 1 → w (B - 1) ≤ 1 := fun B hB =>
    (Valuation.map_sub _ _ _).trans (by rw [hB, map_one, max_self])
  have hA2 : w (A ^ 2 - 1) < 1 := oneStrictBound_38 w h2 _ (hle _ (by rw [map_pow, hA, one_pow]))
    (by rw [show (A ^ 2 - 1) ^ 2 + 2 * (A ^ 2 - 1) = A ^ 4 - 1 by ring]
        exact lt_of_le_of_lt h4 h2)
  exact ⟨h4, hA2, oneStrictBound_38 w h2 _ (hle _ hA)
    (by rw [show (A - 1) ^ 2 + 2 * (A - 1) = A ^ 2 - 1 by ring]; exact hA2)⟩

theorem equivPermEqLam_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) (hb : eighthPowerDifference a ≠ 0) :
    D (eighthPowerDifference a / a 3 ^ 8) / (eighthPowerDifference a / a 3 ^ 8) = 8 * lam D a -
      8 * (a 0 / a 1) ^ 8 * (coordinateWronskian D a 0 1 / (a 0 * a 1)) / ((a 0 / a 1) ^ 8 - 1) := by
  have hb' : a 0 ^ 8 - a 1 ^ 8 ≠ 0 := hb
  have hA : (a 0 / a 1) ^ 8 - 1 = (a 0 ^ 8 - a 1 ^ 8) / a 1 ^ 8 := by field_simp
  rw [hA, Derivation.leibniz_div]
  simp only [eighthPowerDifference, lam, coordinateWronskian, map_sub, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  field_simp
  ring

theorem submoduleIdentity_255 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a : Fin 4 → F) (h1 : a 1 ≠ 0) (h3 : a 3 ≠ 0) :
    essFiniteTypeEqTrdeg D a = submoduleInProof_19 D a * ((((a 0 / a 1) ^ 4 - 1) / 2) ^ 2 + ((a 0 / a 1) ^ 4 - 1) / 2) := by
  unfold essFiniteTypeEqTrdeg submoduleInProof_19 eighthPowerDifference; field_simp; ring

theorem algebraMapEqSubmodule_2 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a) (arithmeticAllDegreesForm : ValuationSubmonoidCondition) (h1 : X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2) :
    ∃ c c' : K, S.finsuppStrictBound (algebraMap K F c) = X ∧
      S.finsuppStrictBound (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a - algebraMap K F c' * submoduleInProof_19 D a + algebraMap K F c ^ 2) < X ^ 2 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, h01Impl, hnb, hradImpl, hz2, integerInProof_16, hN⟩ :=
    powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  obtain ⟨-, -, hA3, frameInProof_4, hMap_10⟩ := symbolLeMul_2 K F D S
  have hClosedBallMembership : X ≠ 0 := hflatImpl.1
  have hPrimrecSuccEqHflat : primrecSucc X = 0 := hflatImpl.2.1
  have hXPos : (0 : Γ) < X := zero_lt_iff.2 hClosedBallMembership
  have ha := aevalElim_16.ne
  have ha0 := ha 0
  have ha1Impl := ha 1
  have ha3Impl := ha 3
  have hw0 : ∀ {g : F}, g ≠ 0 → S.finsuppStrictBound g ≠ 0 := fun hg => (Valuation.ne_zero_iff _).2 hg
  have h2 : S.finsuppStrictBound 2 < 1 := S.small
  have memComplSingletonIff : (0 : Γ) < S.finsuppStrictBound 2 := zero_lt_iff.2 (hw0 two_ne_zero)
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 * S.finsuppStrictBound 2 := by rw [← map_mul]; norm_num
  have h42 : S.finsuppStrictBound 4 < S.finsuppStrictBound 2 := by rw [h4]; exact mul_lt_of_lt_one_left memComplSingletonIff h2
  have idealInProof_67 : S.finsuppStrictBound 4 < 1 := h42.trans h2
  have h8Impl : S.finsuppStrictBound 8 ≤ 1 := by
    rw [show (8 : F) = 2 * 4 by norm_num, map_mul]
    exact mul_le_one' h2.le idealInProof_67.le
  have hle0 : S.finsuppStrictBound (a 0) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 0)
  have hle1 : S.finsuppStrictBound (a 1) ≤ maxCoordinateValuation S.finsuppStrictBound a :=
    Finset.le_sup (f := fun i => S.finsuppStrictBound (a i)) (Finset.mem_univ 1)
  have hLtOfLtOfLeDistinct_2 : maxCoordinateValuation S.finsuppStrictBound a ≠ 0 := fun h => hw0 (ha 0) (le_antisymm (h ▸ hle0) zero_le)
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound a ≠ 0 := by
    unfold firstPairValuationRatio
    exact div_ne_zero (ne_of_gt (lt_of_lt_of_le (zero_lt_iff.2 (hw0 (ha 0)))
      (le_max_left _ _))) hLtOfLtOfLeDistinct_2
  have hSpanGtDerivation : eighthPowerGapRatio S.finsuppStrictBound a < S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 8 := by
    rw [hnb]; exact mul_lt_mul_of_pos_right h42 (pow_pos (zero_lt_iff.2 hEmNeZero) 8)
  obtain ⟨-, h2n, valuationIdentity_252, hlam, -⟩ := lamIdentity_66 K F D S.finsuppStrictBound S.δ0 a h2 aevalElim_16 hem hradImpl hSpanGtDerivation
  have hMaxIdentity_19 : firstPairValuationRatio S.finsuppStrictBound a = S.finsuppStrictBound (a 1 / a 3) := by
    unfold firstPairValuationRatio; rw [h01Impl, max_self, ← valuationIdentity_252, map_div₀]
  have hscImpl : smallerPairValuationRatio S.finsuppStrictBound a = firstPairValuationRatio S.finsuppStrictBound a := by
    unfold smallerPairValuationRatio firstPairValuationRatio; rw [h2n, valuationIdentity_252, max_self, min_eq_left (max_le hle0 hle1)]
  have hLamNonneg_2 : lam D a ≠ 0 :=
    div_ne_zero (aevalElim_16.atTopAlgebraMap 3 1 (by decide)) (mul_ne_zero (ha 1) (ha 3))
  have hAlgebraMapNeZero : S.finsuppStrictBound (lam D a) ≠ 0 := hw0 hLamNonneg_2
  have hL : L = S.finsuppStrictBound (lam D a) := by
    have := hst.1; unfold inlIdentityInr at this
    rw [hscImpl, ← hlam, mul_div_cancel_right₀ _ hEmNeZero] at this; exact this.symm
  have hXEqSubmodule : X = S.finsuppStrictBound (submoduleInProof_19 D a) := by
    rw [h1, hMaxIdentity_19, hL]; unfold submoduleInProof_19; simp only [map_mul, map_pow]
  have hM0Impl : S.finsuppStrictBound (a 1 / a 3) ≠ 0 := hw0 (div_ne_zero (ha 1) (ha 3))
  have hM1 : S.finsuppStrictBound (a 1 / a 3) < 1 := hMaxIdentity_19 ▸ hem
  have hMaxNonnegativeEqBy : maxNonnegativeNonnegative D S.finsuppStrictBound S.δ0 a = pairedWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a := by
    have hc : maxNonnegative_3 D S.finsuppStrictBound S.δ0 a ≤ (S.finsuppStrictBound 2 * (firstPairValuationRatio S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a) ^ 2) ^ 2 := by
      rw [hz2, ← hlam, hMaxIdentity_19, hXEqSubmodule]
      apply le_of_eq
      congr 1
      rw [show submoduleInProof_19 D a = 2 * (a 1 / a 3 * (lam D a * (a 1 / a 3))) ^ 2 by unfold submoduleInProof_19; ring]
      simp only [map_mul, map_pow]
    simp only [maxNonnegativeNonnegative, hc, ↓reduceIte]
  have hnn : pairedWronskianRatio D S.finsuppStrictBound a * maxWronskianRatio D S.finsuppStrictBound a ≤ S.finsuppStrictBound 2 * X := hMaxNonnegativeEqBy ▸ integerInProof_16
  have hMapDivIdentity_12 : S.finsuppStrictBound (a 0 / a 3) = S.finsuppStrictBound (a 1 / a 3) := by rw [map_div₀, map_div₀, h01Impl]
  have hq : S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) ≤ S.finsuppStrictBound (4 * (a 1 / a 3) * lam D a) := by
    have hpn : S.finsuppStrictBound (coordinateWronskian D a 0 1) / maxCoordinateValuation S.finsuppStrictBound a ^ 2 ≤ pairedWronskianRatio D S.finsuppStrictBound a := by
      unfold pairedWronskianRatio; exact div_le_div_of_nonneg_right (le_max_left _ _) zero_le
    have h := (mul_le_mul_of_nonneg_right hpn zero_le).trans hnn
    have e1 : S.finsuppStrictBound (coordinateWronskian D a 0 1) / maxCoordinateValuation S.finsuppStrictBound a ^ 2 * maxWronskianRatio D S.finsuppStrictBound a =
        S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) * S.finsuppStrictBound (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      have w1Impl := hw0 (ha 1)
      have submoduleExpSym := hw0 (ha 3)
      rw [← valuationIdentity_252, ← hlam, hMaxIdentity_19]
      simp only [map_mul, map_div₀, map_pow, h01Impl]
      field_simp
    have e2 : S.finsuppStrictBound 2 * X =
        S.finsuppStrictBound (4 * (a 1 / a 3) * lam D a) * S.finsuppStrictBound (a 1 / a 3 * ((a 1 / a 3) ^ 2 * lam D a)) := by
      rw [hXEqSubmodule, ← map_mul, ← map_mul]
      exact congrArg S.finsuppStrictBound (by unfold submoduleInProof_19; ring)
    rw [e1, e2] at h
    exact (mul_le_mul_iff_of_pos_right (zero_lt_iff.2 (hw0 (mul_ne_zero
      (div_ne_zero (ha 1) (ha 3)) (mul_ne_zero (pow_ne_zero 2 (div_ne_zero (ha 1) (ha 3)))
      hLamNonneg_2))))).1 h
  have hA1 : S.finsuppStrictBound (a 0 / a 1) = 1 := by rw [map_div₀, h01Impl, div_self (hw0 (ha 1))]
  have tailInProof_5 : S.finsuppStrictBound ((a 0 / a 1) ^ 8 - 1) = S.finsuppStrictBound 4 := by
    have e : (a 0 / a 1) ^ 8 - 1 = eighthPowerDifference a / a 3 ^ 8 / (a 1 / a 3) ^ 8 := by
      unfold eighthPowerDifference; field_simp
    have hEquivPermEqPow_4 : S.finsuppStrictBound (eighthPowerDifference a / a 3 ^ 8) = S.finsuppStrictBound 4 * S.finsuppStrictBound (a 1 / a 3) ^ 8 := by
      rw [← hMaxIdentity_19, ← hnb]; unfold eighthPowerGapRatio; rw [← valuationIdentity_252, map_div₀, map_pow]
    rw [e, map_div₀, hEquivPermEqPow_4, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero 8 hM0Impl)]
  obtain ⟨hPowIdentity_10, hPowEqPowDvdPow_2, hOneLePowIdentity_5⟩ := powBoundInProof_1838 S.finsuppStrictBound h2 (a 0 / a 1) hA1 tailInProof_5.le
  have hRpowPosOfPosIdentity : (0 : Γ) < S.finsuppStrictBound 4 := zero_lt_iff.2 (hw0 (by norm_num : (4 : F) ≠ 0))
  have hWpos : (0 : Γ) < S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) :=
    zero_lt_iff.2 (hw0 (mul_ne_zero (pow_ne_zero 4 (div_ne_zero ha1Impl ha3Impl)) (pow_ne_zero 2 hLamNonneg_2)))
  have hSubmoduleIdentity_68 : S.finsuppStrictBound (submoduleInProof_19 D a) = X := hXEqSubmodule.symm
  have hSubmoduleEqLam_2 : S.finsuppStrictBound (submoduleInProof_19 D a) = S.finsuppStrictBound 2 * S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
    rw [← map_mul]; exact congrArg S.finsuppStrictBound (by unfold submoduleInProof_19; ring)
  have hE := lamBound_57 K F D S.finsuppStrictBound S.δ0 a h2 S.subgroupEquivIdentity (arithmeticAllDegreesForm K F S.finsuppStrictBound S.δ0 h2 S.subgroupEquivIdentity).2 aevalElim_16 hOneLePowIdentity_5
  obtain ⟨R, hSubmoduleConditionEqMaxSubmodule⟩ : ∃ R : F, R = (a 1 / a 3) ^ 4 * lam D a ^ 2 *
      ((a 0 / a 1) ^ 8 * (4 * symbol D S.δ0 (a 0 / a 1) (a 1 / a 3) / lam D a) +
        (a 0 / a 1) ^ 4 - 1) := ⟨_, rfl⟩
  rw [← hSubmoduleConditionEqMaxSubmodule] at hE
  have realInProof_33 : S.finsuppStrictBound (equivPermLam_2 D S.δ0 a - R) < X := by
    refine hE.trans_lt ?_
    rw [hXEqSubmodule, hSubmoduleEqLam_2, mul_comm (S.finsuppStrictBound 2)]
    refine mul_lt_mul_of_pos_left (max_lt ?_ (max_lt h42 (tailInProof_5 ▸ h42))) hWpos
    rw [map_mul]; exact mul_lt_of_lt_one_right memComplSingletonIff hPowEqPowDvdPow_2
  have hAevalAevalIdentity_4 : R = submoduleInProof_19 D a * ((a 0 / a 1) ^ 8 * coeffGt D S.δ0 a + ((a 0 / a 1) ^ 4 - 1) / 2) := by
    rw [hSubmoduleConditionEqMaxSubmodule]; unfold submoduleInProof_19 coeffGt; field_simp; ring
  have hbe : eighthPowerDifference a ≠ 0 := fun h => aevalElim_16.off.1 (sub_eq_zero.1 h)
  have hg0 : eighthPowerDifference a / a 3 ^ 8 ≠ 0 := div_ne_zero hbe (pow_ne_zero 8 ha3Impl)
  have listHeightLog : a 1 / a 3 ≠ 0 := div_ne_zero ha1Impl ha3Impl
  have hLogLeS_3 : D (a 1 / a 3) / (a 1 / a 3) = lam D a := by
    unfold lam coordinateWronskian; rw [Derivation.leibniz_div]; simp only [smul_eq_mul]; field_simp
  have hq4 : S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) ≤ S.finsuppStrictBound 4 * S.finsuppStrictBound (lam D a) := by
    refine hq.trans ?_
    rw [map_mul, map_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le hM1.le) zero_le
  have hlg : S.finsuppStrictBound (D (eighthPowerDifference a / a 3 ^ 8) / (eighthPowerDifference a / a 3 ^ 8)) ≤ S.finsuppStrictBound (lam D a) := by
    rw [equivPermEqLam_2 D a ha1Impl ha3Impl hbe]
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul]; exact mul_le_of_le_one_left zero_le h8Impl
    · rw [map_div₀, tailInProof_5, div_le_iff₀ hRpowPosOfPosIdentity, map_mul, map_mul, map_pow, hA1, one_pow, mul_one]
      calc S.finsuppStrictBound 8 * S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) ≤ 1 * (S.finsuppStrictBound 4 * S.finsuppStrictBound (lam D a)) :=
            mul_le_mul' h8Impl hq4
        _ = S.finsuppStrictBound (lam D a) * S.finsuppStrictBound 4 := by rw [one_mul, mul_comm]
  have hNdImpl : ∀ d, S.w d (equivPermLam_2 D S.δ0 a) ≤ S.finsuppStrictBound (equivPermLam_2 D S.δ0 a) := by
    intro d
    obtain ⟨-, -, -, -, -, hNdImpl⟩ := hdir d
    have e : equivPermLam_2 D S.δ0 a - equivPermLam_2 D (S.δ d) a = eighthPowerDifference a * lam D a / (a 1 ^ 4 * a 3 ^ 4) *
        ((symbol D S.δ0 (eighthPowerDifference a / a 3 ^ 8) (a 1 / a 3) -
          symbol D (S.δ d) (eighthPowerDifference a / a 3 ^ 8) (a 1 / a 3)) / 2) := by
      unfold equivPermLam_2; ring
    have hs : S.finsuppStrictBound ((symbol D S.δ0 (eighthPowerDifference a / a 3 ^ 8) (a 1 / a 3) -
        symbol D (S.δ d) (eighthPowerDifference a / a 3 ^ 8) (a 1 / a 3)) / 2) ≤ S.finsuppStrictBound (lam D a) := by
      rw [map_div₀, div_le_iff₀ memComplSingletonIff, Valuation.map_sub_swap, mul_comm]
      exact (hMap_10 d _ _ hg0 listHeightLog).trans (mul_le_mul_of_nonneg_left
        (max_le hlg (le_of_eq (congrArg S.finsuppStrictBound hLogLeS_3))) zero_le)
    have eCImpl : eighthPowerDifference a * lam D a / (a 1 ^ 4 * a 3 ^ 4) * lam D a =
        ((a 0 / a 1) ^ 8 - 1) * ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
      unfold eighthPowerDifference; field_simp
    have hdiff : S.finsuppStrictBound (equivPermLam_2 D S.δ0 a - equivPermLam_2 D (S.δ d) a) < X := by
      rw [e, map_mul]
      calc _ ≤ S.finsuppStrictBound (eighthPowerDifference a * lam D a / (a 1 ^ 4 * a 3 ^ 4)) * S.finsuppStrictBound (lam D a) :=
            mul_le_mul_of_nonneg_left hs zero_le
        _ = S.finsuppStrictBound 4 * S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) := by
            rw [← map_mul, eCImpl, map_mul, tailInProof_5]
        _ < S.finsuppStrictBound 2 * S.finsuppStrictBound ((a 1 / a 3) ^ 4 * lam D a ^ 2) := mul_lt_mul_of_pos_right h42 hWpos
        _ = X := by rw [hXEqSubmodule, hSubmoduleEqLam_2]
    have h' := (hA3 d _ X hPrimrecSuccEqHflat).1 hdiff
    rw [hN, ← sub_add_cancel (equivPermLam_2 D S.δ0 a) (equivPermLam_2 D (S.δ d) a)]
    exact Valuation.map_add_le _ h'.le hNdImpl.le
  have inlInr : equivPermLam_2 D S.δ0 a ≠ 0 := fun h => hClosedBallMembership (by rw [← hN, h, map_zero])
  obtain ⟨k, hk, integerInProof_15⟩ := frameInProof_4 _ inlInr hNdImpl
  rw [hN] at hk integerInProof_15
  have hNatDegreeLeN_2 : ∀ d, S.w d (Q D S.δ0 a) ≤ X := fun d => by
    by_cases hd : maxNonnegative_3 D (S.w d) (S.δ d) a ≤
        (S.w d 2 * (firstPairValuationRatio (S.w d) a * maxWronskianRatio D (S.w d) a) ^ 2) ^ 2
    · exact xBound_21 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn arithmeticAllDegreesForm h1 d hd
    · exact xBound_18 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn arithmeticAllDegreesForm h1 d hd
  obtain ⟨isAdicCompleteIdeal, hcqImpl⟩ : ∃ isAdicCompleteIdeal : K, S.finsuppStrictBound (Q D S.δ0 a - algebraMap K F isAdicCompleteIdeal) < X := by
    rcases lt_trichotomy (S.finsuppStrictBound (Q D S.δ0 a)) X with hlt | heq | hgt
    · exact ⟨0, by rwa [map_zero, sub_zero]⟩
    · have hAevalGtElim : Q D S.δ0 a ≠ 0 := fun h => hClosedBallMembership (by rw [← heq, h, map_zero])
      obtain ⟨c, -, hc⟩ := frameInProof_4 _ hAevalGtElim (fun d => (hNatDegreeLeN_2 d).trans heq.ge)
      exact ⟨c, hc.trans_eq heq⟩
    · exact absurd (hNatDegreeLeN_2 d0) (not_le.2 ((hA3 d0 _ X hPrimrecSuccEqHflat).2 hgt))
  refine ⟨k, k - isAdicCompleteIdeal, hk, ?_⟩
  obtain ⟨u, hu⟩ : ∃ u : F, u = ((a 0 / a 1) ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : F, b = coeffGt D S.δ0 a := ⟨_, rfl⟩
  have hu1 : S.finsuppStrictBound u ≤ 1 := by rw [hu, map_div₀, div_le_one₀ memComplSingletonIff]; exact hPowIdentity_10
  have hR : S.finsuppStrictBound R ≤ X := by
    rw [show R = equivPermLam_2 D S.δ0 a - (equivPermLam_2 D S.δ0 a - R) by ring]
    exact (Valuation.map_sub _ _ _).trans (max_le hN.le realInProof_33.le)
  have hLbImpl : S.finsuppStrictBound (submoduleInProof_19 D a * b) ≤ X := by
    have e : submoduleInProof_19 D a * b * (a 0 / a 1) ^ 8 = R - submoduleInProof_19 D a * u := by rw [hAevalAevalIdentity_4, hu, hb]; ring
    have h := congrArg S.finsuppStrictBound e
    rw [map_mul (S.finsuppStrictBound) (submoduleInProof_19 D a * b), map_pow, hA1, one_pow, mul_one] at h
    rw [h]
    refine (Valuation.map_sub _ _ _).trans (max_le hR ?_)
    rw [map_mul, hSubmoduleIdentity_68]; exact mul_le_of_le_one_right zero_le hu1
  have hIndepIdentity : S.finsuppStrictBound (R - submoduleInProof_19 D a * (b + u)) < X := by
    rw [show R - submoduleInProof_19 D a * (b + u) = submoduleInProof_19 D a * b * ((a 0 / a 1) ^ 8 - 1) by rw [hAevalAevalIdentity_4, hu, hb]; ring,
      map_mul, tailInProof_5]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hLbImpl zero_le) (mul_lt_of_lt_one_right hXPos idealInProof_67)
  have hValuationEqBy_4 : S.finsuppStrictBound (submoduleInProof_19 D a * (b + u) - algebraMap K F k) < X := by
    rw [show submoduleInProof_19 D a * (b + u) - algebraMap K F k = (equivPermLam_2 D S.δ0 a - algebraMap K F k) -
      (equivPermLam_2 D S.δ0 a - R) - (R - submoduleInProof_19 D a * (b + u)) by ring]
    exact Valuation.map_sub_lt _ (Valuation.map_sub_lt _ integerInProof_15 realInProof_33) hIndepIdentity
  have hSubmoduleEqBy_74 : S.finsuppStrictBound (submoduleInProof_19 D a * (b + u) + algebraMap K F k) ≤ X := by
    rw [show submoduleInProof_19 D a * (b + u) + algebraMap K F k =
      (submoduleInProof_19 D a * (b + u) - algebraMap K F k) + 2 * algebraMap K F k by ring]
    refine Valuation.map_add_le _ hValuationEqBy_4.le ?_
    rw [map_mul, hk]; exact mul_le_of_le_one_left zero_le h2.le
  have addBoundCls : S.finsuppStrictBound (aevalIdentity_46 D a / 2) < X := by
    have e3Impl : S.finsuppStrictBound (aevalIdentity_46 D a) ≤ S.finsuppStrictBound (2 * submoduleInProof_19 D a) * S.finsuppStrictBound (a 1 / a 3) := by
      have e : S.finsuppStrictBound (aevalIdentity_46 D a) = S.finsuppStrictBound (lam D a) * S.finsuppStrictBound (coordinateWronskian D a 0 1 / (a 0 * a 1)) *
          S.finsuppStrictBound ((a 1 / a 3) ^ 4) := by
        unfold aevalIdentity_46; rw [map_mul, map_mul, map_mul, map_pow (S.finsuppStrictBound) (a 0 / a 1), hA1, one_pow,
          mul_one]
      have e' : S.finsuppStrictBound (2 * submoduleInProof_19 D a) * S.finsuppStrictBound (a 1 / a 3) = S.finsuppStrictBound (lam D a) *
          S.finsuppStrictBound (4 * (a 1 / a 3) * lam D a) * S.finsuppStrictBound ((a 1 / a 3) ^ 4) := by
        rw [← map_mul, ← map_mul, ← map_mul]
        exact congrArg S.finsuppStrictBound (by unfold submoduleInProof_19; ring)
      rw [e, e']
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq zero_le) zero_le
    have h : S.finsuppStrictBound (aevalIdentity_46 D a / 2) * S.finsuppStrictBound 2 < X * S.finsuppStrictBound 2 := by
      rw [← map_mul, div_mul_cancel₀ _ two_ne_zero, hXEqSubmodule, mul_comm, ← map_mul]
      exact lt_of_le_of_lt e3Impl (mul_lt_of_lt_one_right
        (zero_lt_iff.2 (hw0 (mul_ne_zero two_ne_zero (fun h => hClosedBallMembership (by rw [hXEqSubmodule, h, map_zero])))))
        hM1)
    exact (mul_lt_mul_iff_of_pos_right memComplSingletonIff).1 h
  have evalIdentity_27 := submoduleIdentity_255 D a ha1Impl ha3Impl
  rw [← hu] at evalIdentity_27
  have hQ : Q D S.δ0 a = submoduleInProof_19 D a * (b ^ 2 + b) + aevalIdentity_46 D a / 2 := by rw [hb]; rfl
  rw [map_sub, show essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a - (algebraMap K F k - algebraMap K F isAdicCompleteIdeal) * submoduleInProof_19 D a +
      algebraMap K F k ^ 2 =
      (submoduleInProof_19 D a * (b + u) - algebraMap K F k) * (submoduleInProof_19 D a * (b + u) + algebraMap K F k) +
        2 * algebraMap K F k ^ 2 + submoduleInProof_19 D a * (submoduleInProof_19 D a * (b + u) - algebraMap K F k) -
        submoduleInProof_19 D a * (Q D S.δ0 a - algebraMap K F isAdicCompleteIdeal) + submoduleInProof_19 D a * (aevalIdentity_46 D a / 2) -
        2 * submoduleInProof_19 D a * (submoduleInProof_19 D a * b) * u by rw [evalIdentity_27, hQ]; ring]
  have ecInProof_2 : (0 : Γ) < X * X := mul_pos hXPos hXPos
  rw [sq X]
  refine Valuation.map_sub_lt _ (Valuation.map_add_lt _ (Valuation.map_sub_lt _
    (Valuation.map_add_lt _ (Valuation.map_add_lt _ ?_ ?_) ?_) ?_) ?_) ?_
  · rw [map_mul]; exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hValuationEqBy_4 hSubmoduleEqBy_74 zero_le hXPos
  · rw [map_mul, map_pow, hk, sq]; exact mul_lt_of_lt_one_left ecInProof_2 h2
  · rw [map_mul, hSubmoduleIdentity_68]; exact mul_lt_mul_of_pos_left hValuationEqBy_4 hXPos
  · rw [map_mul, hSubmoduleIdentity_68]; exact mul_lt_mul_of_pos_left hcqImpl hXPos
  · rw [map_mul, hSubmoduleIdentity_68]; exact mul_lt_mul_of_pos_left addBoundCls hXPos
  · rw [map_mul, map_mul, map_mul, hSubmoduleIdentity_68]
    calc S.finsuppStrictBound 2 * X * S.finsuppStrictBound (submoduleInProof_19 D a * b) * S.finsuppStrictBound u ≤ S.finsuppStrictBound 2 * X * X * 1 :=
          mul_le_mul' (mul_le_mul_of_nonneg_left hLbImpl zero_le) hu1
      _ < X * X := by rw [mul_one, mul_assoc]; exact mul_lt_of_lt_one_left ecInProof_2 h2

theorem xEqY_93 (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 →
      (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (hl : logLeNatAbs x = logLeNatAbs y) (ho : primrecSucc x = primrecSucc y) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · rcases (hlt x y hx hy).1 h with h' | h'
    · exact absurd hl (ne_of_lt h')
    · exact absurd ho (ne_of_gt h'.2)
  · exact h
  · rcases (hlt y x hy hx).1 h with h' | h'
    · exact absurd hl.symm (ne_of_lt h')
    · exact absurd ho (ne_of_lt h'.2)

theorem algebraMapIdentity_604 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D)
    (hlt : ∀ x y : Γ, x ≠ 0 → y ≠ 0 → (x < y ↔ logLeNatAbs x < logLeNatAbs y ∨ (logLeNatAbs x = logLeNatAbs y ∧ primrecSucc y < primrecSucc x)))
    (d : S.Dir) (c : K) : S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) := by
  by_cases hc : c = 0
  · simp [hc]
  have hNeInProof : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
  exact xEqY_93 hlt ((Valuation.ne_zero_iff _).2 hNeInProof) ((Valuation.ne_zero_iff _).2 hNeInProof)
    (S.size d _) (by rw [S.const d c, S.hPrimrecSuccEqZero])

theorem xEqY_107 {x y : Γ} {n : ℕ} (hn : n ≠ 0) (h : x ^ n = y ^ n) : x = y := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (ne_of_lt (pow_lt_pow_left₀ hxy zero_le hn))
  · exact hxy
  · exact absurd h (ne_of_gt (pow_lt_pow_left₀ hxy zero_le hn))

theorem oneIdentity_343 {F : Type} [Field F] (w : Valuation F Γ) (x : F) (h : w (x ^ 8 - 1) < 1) :
    w x = 1 := by
  have h1 : w (x ^ 8 - 1) < w 1 := by rwa [Valuation.map_one]
  have h8Impl : w (x ^ 8) = 1 := by
    rw [← sub_add_cancel (x ^ 8) 1, Valuation.map_add_eq_of_lt_right _ h1, Valuation.map_one]
  have hPowEqOnePow : w x ^ 8 = 1 ^ 8 := by rw [one_pow, ← Valuation.map_pow, h8Impl]
  exact xEqY_107 (by norm_num) hPowEqOnePow

theorem ltTrichotomyExfalsoEq {F : Type} [Field F] (w : Valuation F Γ) (x y : F) (hxy : y - x = 2)
    (hp : w x * w y = w 2 ^ 2) : w x = w 2 ∧ w y = w 2 := by
  rcases lt_trichotomy (w x) (w y) with h | h | h
  · exfalso
    have hy : w y = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_left _ h]
    have h1 : w x * w y < w y * w y := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [hp, hy, ← sq] at h1
    exact lt_irrefl _ h1
  · rw [← h, ← sq] at hp
    have hx := xEqY_107 two_ne_zero hp
    exact ⟨hx, h ▸ hx⟩
  · exfalso
    have hx : w x = w 2 := by rw [← hxy, Valuation.map_sub_eq_of_lt_right _ h]
    have h1 : w y * w x < w x * w x := mul_lt_mul_of_pos_right h (lt_of_le_of_lt zero_le h)
    rw [mul_comm, hp, hx, ← sq] at h1
    exact lt_irrefl _ h1

theorem maxIdentity_162 {F : Type} [Field F] (w : Valuation F Γ) (a : Fin 4 → F) :
    maxCoordinateValuation w a = max (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) := by
  unfold maxCoordinateValuation
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    fin_cases i <;> simp
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
      exact Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ _)

theorem maxIdentity_263 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (a : Fin 4 → F) (aevalElim_16 : SubMatrixRelEqCases D a) (hem : firstPairValuationRatio w a < 1) :
    max (w (a 0)) (w (a 1)) < w (a 3) ∧ w (a 2) = w (a 3) ∧ maxCoordinateValuation w a = w (a 3) := by
  have hnA := maxIdentity_162 w a
  have hpos : 0 < maxCoordinateValuation w a := by
    rw [hnA]
    exact lt_of_lt_of_le (zero_lt_iff.2 ((Valuation.ne_zero_iff w).2 (aevalElim_16.ne 0)))
      (le_trans (le_max_left _ _) (le_max_left _ _))
  have hm : max (w (a 0)) (w (a 1)) < maxCoordinateValuation w a := by
    have e : max (w (a 0)) (w (a 1)) = firstPairValuationRatio w a * maxCoordinateValuation w a := by
      rw [firstPairValuationRatio, div_mul_cancel₀ _ hpos.ne']
    rw [e]
    exact mul_lt_of_lt_one_left hpos hem
  have h23 : maxCoordinateValuation w a = max (w (a 2)) (w (a 3)) := by
    rcases le_total (max (w (a 0)) (w (a 1))) (max (w (a 2)) (w (a 3))) with h | h
    · rw [hnA, max_eq_right h]
    · rw [hnA, max_eq_left h] at hm
      exact absurd hm (lt_irrefl _)
  rw [h23] at hm
  have hbe : w (a 2 ^ 8 - a 3 ^ 8) < max (w (a 2)) (w (a 3)) ^ 8 := by
    have e : a 2 ^ 8 - a 3 ^ 8 = a 0 ^ 8 - a 1 ^ 8 := by linear_combination (-1 : F) * aevalElim_16.eq
    rw [e]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt ?_ ?_) <;> rw [Valuation.map_pow] <;>
      exact pow_lt_pow_left₀ (lt_of_le_of_lt (by simp) hm) zero_le (by norm_num)
  rcases lt_trichotomy (w (a 2)) (w (a 3)) with h | h | h
  · exfalso
    have h8Impl : w (a 2 ^ 8) < w (a 3 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_right _ h8Impl, Valuation.map_pow, max_eq_right h.le] at hbe
    exact lt_irrefl _ hbe
  · refine ⟨?_, h, ?_⟩
    · rw [h, max_self] at hm
      exact hm
    · rw [h23, h, max_self]
  · exfalso
    have h8Impl : w (a 3 ^ 8) < w (a 2 ^ 8) := by
      rw [Valuation.map_pow, Valuation.map_pow]
      exact pow_lt_pow_left₀ h zero_le (by norm_num)
    rw [Valuation.map_sub_eq_of_lt_left _ h8Impl, Valuation.map_pow, max_eq_left h.le] at hbe
    exact lt_irrefl _ hbe

theorem xStrictBound_3 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (X : Γ) (hX : X ≠ 0) (hPrimrecSuccEqZero_7 : primrecSucc X = 0) (y M : F) (c : K)
    (hc : S.finsuppStrictBound (algebraMap K F c) = X) (hy : S.finsuppStrictBound y = X)
    (hs : ∀ d, S.w d (y * y + y * M + algebraMap K F c ^ 2) < X * X)
    (hp : ∃ d, X < S.w d M) : ∃ d, X < S.w d M ∧ X < S.w d y := by
  obtain ⟨-, hlt, hdir, hres, -⟩ := symbolLeMul_2 K F D S
  have hClosedBallMembership : 0 < X := zero_lt_iff.2 hX
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X * X := fun d => by
    rw [Valuation.map_pow, algebraMapIdentity_604 S hlt, hc, sq]
  by_contra hno
  push Not at hno
  have hle : ∀ d, S.w d y ≤ X := by
    intro d
    by_cases hpd : X < S.w d M
    · exact hno d hpd
    push Not at hpd
    by_contra hgt
    push Not at hgt
    have hyyImpl : X * X < S.w d (y * y) := by
      rw [Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hgt hClosedBallMembership) (mul_lt_mul_of_pos_left hgt (hClosedBallMembership.trans hgt))
    have toExtInProof_19 : S.w d (y * M) < S.w d (y * y) := by
      rw [Valuation.map_mul, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hpd zero_le)
        (mul_lt_mul_of_pos_left hgt (hClosedBallMembership.trans hgt))
    have h1 : S.w d (y * y + y * M) = S.w d (y * y) := Valuation.map_add_eq_of_lt_left _ toExtInProof_19
    have hc2Impl : S.w d (algebraMap K F c ^ 2) < S.w d (y * y + y * M) := by
      rw [hcd, h1]
      exact hyyImpl
    have h2 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * y) := by
      rw [Valuation.map_add_eq_of_lt_left _ hc2Impl, h1]
    exact absurd (hs d) (not_lt.2 (by rw [h2]; exact hyyImpl.le))
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, Valuation.map_zero] at hy
    exact hX hy.symm
  obtain ⟨k, hk, hyk⟩ := hres y hy0 (fun d => by rw [hy]; exact hle d)
  have distInProof_13 : ∀ d, S.w d y = X := by
    intro d
    have h1 : S.w d (y - algebraMap K F k) < X := (hdir d _ X hPrimrecSuccEqZero_7).1 (by rw [← hy]; exact hyk)
    have h2 : S.w d (algebraMap K F k) = X := by rw [algebraMapIdentity_604 S hlt, hk, hy]
    have h3 : S.w d (y - algebraMap K F k) < S.w d (algebraMap K F k) := by
      rw [h2]
      exact h1
    rw [← sub_add_cancel y (algebraMap K F k), Valuation.map_add_eq_of_lt_right _ h3, h2]
  obtain ⟨d, hd⟩ := hp
  have toExtInProof_19 : X * X < S.w d (y * M) := by
    rw [Valuation.map_mul, distInProof_13 d]
    exact mul_lt_mul_of_pos_left hd hClosedBallMembership
  have hyyImpl : S.w d (y * y + algebraMap K F c ^ 2) ≤ X * X := by
    refine le_trans (Valuation.map_add _ _ _) (max_le (le_of_eq ?_) (hcd d).le)
    rw [Valuation.map_mul, distInProof_13 d]
  have coeffInProof_52 : S.w d (y * y + y * M + algebraMap K F c ^ 2) = S.w d (y * M) := by
    have e : y * y + y * M + algebraMap K F c ^ 2 = y * M + (y * y + algebraMap K F c ^ 2) := by
      ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (lt_of_le_of_lt hyyImpl toExtInProof_19)]
  exact absurd (hs d) (not_lt.2 (by rw [coeffInProof_52]; exact toExtInProof_19.le))

theorem primrecSuccEqZero_168 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (S : DualNumberInProof 2 K F D) (a : Fin 4 → F) (X L : Γ) (d0 : S.Dir)
    (aevalElim_16 : SubMatrixRelEqCases D a) (hflatImpl : Flat S a X) (hst : EtaleCoordinatesCondition_4 S a L) (hem : firstPairValuationRatio S.finsuppStrictBound a < 1)
    (hn0Impl : ¬ CondSuccCondition S.finsuppStrictBound a) (hn : CondSuccCondition (S.w d0) a) (h1 : X = S.finsuppStrictBound 2 * firstPairValuationRatio S.finsuppStrictBound a ^ 4 * L ^ 2)
    (hc : ∃ c c' : K, S.finsuppStrictBound (algebraMap K F c) = X ∧
      S.finsuppStrictBound (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a - algebraMap K F c' * submoduleInProof_19 D a + algebraMap K F c ^ 2) < X ^ 2) :
    (∃ d, PrimrecSuccPlaceCondition S a d ∧ S.w d (essFiniteTypeEqTrdeg D a) = X) ∨
      (∃ d d', d ≠ d' ∧ PrimrecSuccPlaceCondition S a d ∧ PrimrecSuccPlaceCondition S a d') ∧ ∀ d, primrecSucc (eighthPowerGapRatio (S.w d) a) = 0 := by
  have hF : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hmul, hlt, hdir, hres, -⟩ := symbolLeMul_2 K F D S
  obtain ⟨hBd, h01Impl, hNbNonneg, hLogEqLogNatCastNonneg_4, -⟩ := powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  have hX : X ≠ 0 := hflatImpl.1
  have hPrimrecSuccEqZero_7 : primrecSucc X = 0 := hflatImpl.2.1
  have hClosedBallMembership : 0 < X := zero_lt_iff.2 hX
  have hNeInProof : ∀ i, a i ≠ 0 := aevalElim_16.ne
  have ha1Impl : a 1 ≠ 0 := hNeInProof 1
  have ha3Impl : a 3 ≠ 0 := hNeInProof 3
  have hvImpl : ∀ (w : Valuation F Γ) (g : F), g ≠ 0 → w g ≠ 0 :=
    fun w g hg => (Valuation.ne_zero_iff w).2 hg
  have hE : a 1 / a 3 ≠ 0 := div_ne_zero ha1Impl ha3Impl
  have hAevalDistinct_2 : ∀ w : Valuation F Γ, w (a 1 / a 3) ≠ 0 := fun w => hvImpl w _ hE
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  have memComplSingletonIff : S.finsuppStrictBound 2 ≠ 0 := hvImpl _ _ two_ne_zero
  have hcon : ∀ d (c : K), S.w d (algebraMap K F c) = S.finsuppStrictBound (algebraMap K F c) :=
    algebraMapIdentity_604 S hlt
  have hc2Impl : ∀ d, S.w d 2 = S.finsuppStrictBound 2 := fun d => by
    have h := hcon d 2
    rwa [map_ofNat] at h
  have hc4Impl : ∀ d, S.w d 4 = S.finsuppStrictBound 4 := fun d => by
    have h := hcon d 4
    rwa [map_ofNat] at h
  have h4 : S.finsuppStrictBound 4 = S.finsuppStrictBound 2 ^ 2 := by rw [← Valuation.map_pow]; norm_num
  have idealInProof_67 : S.finsuppStrictBound 4 < 1 := by rw [h4]; exact pow_lt_one₀ zero_le h2 two_ne_zero
  have hOrderBound : S.finsuppStrictBound 4 ≠ 0 := hvImpl _ _ (by norm_num)
  obtain ⟨A, hA⟩ : ∃ A : F, A = a 0 / a 1 := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : F, G = A ^ 8 - 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : F, P = (A ^ 4 - 1) / 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : F, Q = (A ^ 4 + 1) / 2 := ⟨_, rfl⟩
  have hbe : eighthPowerDifference a = a 1 ^ 8 * G := by
    rw [hG, hA, eighthPowerDifference]
    field_simp
    try ring
  have hQP : Q = P + 1 := by rw [hQ, hP]; ring
  have hPQ : P * Q = G / 4 := by rw [hP, hQ, hG]; ring
  have evalIdentity_27 : essFiniteTypeEqTrdeg D a = submoduleInProof_19 D a * (G / 4) := by
    rw [essFiniteTypeEqTrdeg, submoduleInProof_19, hbe]
    field_simp
    try ring
  have hSubmoduleEqLam : essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a = (a 1 / a 3) ^ 8 * G * lam D a ^ 4 := by
    rw [evalIdentity_27, submoduleInProof_19]; ring
  have hSubmoduleIdentity_100 : essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a = P * submoduleInProof_19 D a * (Q * submoduleInProof_19 D a) := by
    rw [evalIdentity_27, ← hPQ]; ring
  have hvalImpl : ∀ w : Valuation F Γ, firstPairValuationRatio w a < 1 → w (a 0) = w (a 1) →
      firstPairValuationRatio w a = w (a 1 / a 3) ∧ smallerPairValuationRatio w a = w (a 1 / a 3) ∧
        eighthPowerGapRatio w a = w (a 1 / a 3) ^ 8 * w G ∧ w (a 2) = w (a 3) := by
    intro w hw hw01
    obtain ⟨hm, h23, hnA⟩ := maxIdentity_263 D w a aevalElim_16 hw
    refine ⟨?_, ?_, ?_, h23⟩
    · rw [firstPairValuationRatio, hnA, hw01, max_self, Valuation.map_div]
    · rw [smallerPairValuationRatio, hnA, h23, max_self, min_eq_left hm.le, hw01, max_self, Valuation.map_div]
    · rw [eighthPowerGapRatio, hnA, hbe, Valuation.map_mul, Valuation.map_pow, Valuation.map_div, div_pow,
        mul_div_right_comm]
  have hw0 := hvalImpl S.finsuppStrictBound hem h01Impl
  have hEmNeZero : firstPairValuationRatio S.finsuppStrictBound a ≠ 0 := by rw [hw0.1]; exact hAevalDistinct_2 _
  have hG0Impl : S.finsuppStrictBound G = S.finsuppStrictBound 4 := by
    have h := hNbNonneg
    rw [hw0.2.2.1, hw0.1] at h
    exact mul_left_cancel₀ (pow_ne_zero 8 (hAevalDistinct_2 _)) (h.trans (mul_comm _ _))
  have hD := lamIdentity_66 K F D S.finsuppStrictBound S.δ0 a h2 aevalElim_16 hem hLogEqLogNatCastNonneg_4 (by
    rw [hNbNonneg, h4, sq, mul_assoc]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 (mul_ne_zero memComplSingletonIff (pow_ne_zero 8 hEmNeZero))) h2)
  have hLamNonneg_2 : S.finsuppStrictBound (lam D a) = L := by
    have hs := hst.1
    rw [inlIdentityInr, hw0.2.1, ← hw0.1, ← hD.2.2.2.1, mul_div_cancel_right₀ _ hEmNeZero] at hs
    exact hs
  have hLamNeNegNeZero : S.finsuppStrictBound (submoduleInProof_19 D a) = X := by
    rw [h1, submoduleInProof_19, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hLamNonneg_2,
      ← hw0.1]
  have hSubmoduleNeValuation : submoduleInProof_19 D a ≠ 0 := fun h => hX (by rw [← hLamNeNegNeZero, h, Valuation.map_zero])
  have hL0Impl : L ≠ 0 := by
    rintro rfl
    apply hX
    rw [h1]
    simp
  have hSymbol_30 : ∀ d, S.w d (a 0) = S.w d (a 1) := by
    intro d
    have hG1Impl : S.finsuppStrictBound G < 1 := by rw [hG0Impl]; exact idealInProof_67
    have differentiableAtInProof_33 : S.w d (A ^ 8 - 1) < 1 := by
      rw [← hG]
      exact (hdir d G 1 (by simpa using S.hPrimrecSuccEqZero 1)).1 hG1Impl
    have gam_3 := oneIdentity_343 (S.w d) A differentiableAtInProof_33
    rw [hA, Valuation.map_div, div_eq_one_iff_eq (hvImpl _ _ ha1Impl)] at gam_3
    exact gam_3
  have hWLeD : ∀ d, firstPairValuationRatio (S.w d) a = S.w d (a 1 / a 3) ∧ smallerPairValuationRatio (S.w d) a = S.w d (a 1 / a 3) ∧
      eighthPowerGapRatio (S.w d) a = S.w d (a 1 / a 3) ^ 8 * S.w d G ∧ S.w d (a 2) = S.w d (a 3) :=
    fun d => hvalImpl (S.w d) (hBd d).2.1 (hSymbol_30 d)
  have hLamIdentity_17 : ∀ d, S.w d (lam D a) = L := by
    intro d
    obtain ⟨κ, hκ⟩ := hst.2.2 h01Impl hw0.2.2.2
    have hAlgebraMapNeZero : S.finsuppStrictBound (lam D a) = S.finsuppStrictBound (algebraMap K F κ) := by
      rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hκ]
    have hd1Impl : S.w d (lam D a - algebraMap K F κ) < S.w d (algebraMap K F κ) := by
      rw [hcon]
      exact (hdir d _ _ (S.hPrimrecSuccEqZero _)).1 hκ
    rw [← sub_add_cancel (lam D a) (algebraMap K F κ), Valuation.map_add_eq_of_lt_right _ hd1Impl,
      hcon, ← hAlgebraMapNeZero, hLamNonneg_2]
  have psumInProof : ∀ d, S.w d (submoduleInProof_19 D a) = S.finsuppStrictBound 2 * S.w d (a 1 / a 3) ^ 4 * L ^ 2 := by
    intro d
    rw [submoduleInProof_19, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow, hc2Impl,
      hLamIdentity_17]
  have hXEqPow : X = S.finsuppStrictBound 2 * S.finsuppStrictBound (a 1 / a 3) ^ 4 * L ^ 2 := by
    rw [← hLamNeNegNeZero, submoduleInProof_19, Valuation.map_mul, Valuation.map_mul, Valuation.map_pow, Valuation.map_pow,
      hLamNonneg_2]
  have hFinrankEqBy : ∀ d, X < S.w d (submoduleInProof_19 D a) → S.finsuppStrictBound (a 1 / a 3) < S.w d (a 1 / a 3) := by
    intro d hd
    by_contra hle
    push Not at hle
    have h' : S.w d (submoduleInProof_19 D a) ≤ X := by
      rw [psumInProof, hXEqPow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ zero_le hle 4) zero_le) zero_le
    exact absurd hd (not_lt.2 h')
  have hPrimrecSuccEqBy_4 : ∀ d, X < S.w d (submoduleInProof_19 D a) → primrecSucc (firstPairValuationRatio (S.w d) a) < 0 := by
    intro d hd
    have h := hFinrankEqBy d hd
    rw [(hWLeD d).1]
    rcases (hlt _ _ (hAevalDistinct_2 _) (hAevalDistinct_2 _)).1 h with h' | h'
    · rw [S.size] at h'
      exact absurd h' (lt_irrefl _)
    · rw [S.hPrimrecSuccEqZero] at h'
      exact h'.2
  obtain ⟨c, c', hcXImpl, hcnImpl⟩ := hc
  obtain ⟨addSubgroupLam, shortInProof_3⟩ : ∃ addSubgroupLam : F, addSubgroupLam = essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a - algebraMap K F c' * submoduleInProof_19 D a +
      algebraMap K F c ^ 2 := ⟨_, rfl⟩
  rw [← shortInProof_3] at hcnImpl
  have hPrimrecSuccIdentity_22 : primrecSucc (X ^ 2) = 0 := by simp [sq, (hmul X X hX hX).2, hPrimrecSuccEqZero_7]
  have carrierInProof_16 : ∀ d, S.w d addSubgroupLam < X ^ 2 := fun d => (hdir d addSubgroupLam _ hPrimrecSuccIdentity_22).1 hcnImpl
  have hcd : ∀ d, S.w d (algebraMap K F c ^ 2) = X ^ 2 := fun d => by
    rw [Valuation.map_pow, hcon, hcXImpl]
  have hAlgebraMapEqValuation : S.finsuppStrictBound (algebraMap K F c ^ 2) = X ^ 2 := by rw [Valuation.map_pow, hcXImpl]
  have hSubmoduleEqPow_2 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) = X ^ 2 := by
    rw [evalIdentity_27, Valuation.map_mul, Valuation.map_mul, Valuation.map_div, hG0Impl, div_self hOrderBound,
      mul_one, hLamNeNegNeZero, sq]
  have hAlgebraMapEqBy_8 : S.finsuppStrictBound (algebraMap K F c') ≤ X := by
    by_contra hgt
    push Not at hgt
    have e1 : algebraMap K F c' * submoduleInProof_19 D a = essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a + algebraMap K F c ^ 2 - addSubgroupLam := by
      rw [shortInProof_3]; ring
    have e2 : X ^ 2 < S.finsuppStrictBound (algebraMap K F c' * submoduleInProof_19 D a) := by
      rw [Valuation.map_mul, hLamNeNegNeZero, sq]
      exact mul_lt_mul_of_pos_right hgt hClosedBallMembership
    have e3Impl : S.finsuppStrictBound (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a + algebraMap K F c ^ 2 - addSubgroupLam) ≤ X ^ 2 :=
      le_trans (Valuation.map_sub _ _ _) (max_le (le_trans (Valuation.map_add _ _ _)
        (max_le hSubmoduleEqPow_2.le hAlgebraMapEqValuation.le)) hcnImpl.le)
    rw [e1] at e2
    exact absurd e2 (not_lt.2 e3Impl)
  have valuationWithZero_4 : ∃ d, X < S.w d (submoduleInProof_19 D a) := by
    by_contra hno
    push Not at hno
    obtain ⟨ℓ, hℓ, hAlgOfSizeIdentity_22⟩ := hres (submoduleInProof_19 D a) hSubmoduleNeValuation (fun d => by rw [hLamNeNegNeZero]; exact hno d)
    rw [hLamNeNegNeZero] at hℓ hAlgOfSizeIdentity_22
    have hProdNeZeroIffDistinct : S.w d0 (a 1 / a 3) ^ 8 * S.w d0 G < S.finsuppStrictBound 4 * S.w d0 (a 1 / a 3) ^ 8 := by
      have h := hn
      unfold CondSuccCondition at h
      rwa [(hWLeD d0).2.2.1, (hWLeD d0).2.1, hc4Impl] at h
    have hDifferentiableAtIdentity_3 : S.w d0 (G / 4) < 1 := by
      rw [Valuation.map_div, hc4Impl]
      by_contra hgeImpl
      push Not at hgeImpl
      rw [le_div_iff₀ (zero_lt_iff.2 hOrderBound), one_mul] at hgeImpl
      exact absurd hProdNeZeroIffDistinct (not_lt.2 ((mul_comm _ _).trans_le
        (mul_le_mul_of_nonneg_left hgeImpl zero_le)))
    have h1Impl : S.w d0 (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) < X ^ 2 := by
      rw [evalIdentity_27, Valuation.map_mul, Valuation.map_mul, sq]
      calc S.w d0 (submoduleInProof_19 D a) * S.w d0 (G / 4) * S.w d0 (submoduleInProof_19 D a)
          ≤ X * S.w d0 (G / 4) * X := mul_le_mul' (mul_le_mul' (hno d0) le_rfl) (hno d0)
        _ < X * 1 * X := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hDifferentiableAtIdentity_3 hClosedBallMembership) hClosedBallMembership
        _ = X * X := by rw [mul_one]
    have hT : S.w d0 (algebraMap K F c' * submoduleInProof_19 D a - algebraMap K F c ^ 2) < X ^ 2 := by
      have e : algebraMap K F c' * submoduleInProof_19 D a - algebraMap K F c ^ 2 = essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a - addSubgroupLam := by
        rw [shortInProof_3]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h1Impl (carrierInProof_16 d0))
    have hL1Impl : S.w d0 (algebraMap K F c' * (submoduleInProof_19 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, hcon, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAlgebraMapEqBy_8 zero_le)
        (mul_lt_mul_of_pos_left ((hdir d0 _ X hPrimrecSuccEqZero_7).1 hAlgOfSizeIdentity_22) hClosedBallMembership)
    have hm : S.finsuppStrictBound (algebraMap K F (c' * ℓ - c ^ 2)) < X ^ 2 := by
      rw [← hcon d0]
      have e : algebraMap K F (c' * ℓ - c ^ 2) = (algebraMap K F c' * submoduleInProof_19 D a -
          algebraMap K F c ^ 2) - algebraMap K F c' * (submoduleInProof_19 D a - algebraMap K F ℓ) := by
        simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hT hL1Impl)
    have hAlgebraMapEqBy_45 : S.finsuppStrictBound (algebraMap K F c' * (submoduleInProof_19 D a - algebraMap K F ℓ)) < X ^ 2 := by
      rw [Valuation.map_mul, sq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hAlgebraMapEqBy_8 zero_le)
        (mul_lt_mul_of_pos_left hAlgOfSizeIdentity_22 hClosedBallMembership)
    have hcen : S.finsuppStrictBound (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) < X ^ 2 := by
      have e : essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a = algebraMap K F c' * (submoduleInProof_19 D a - algebraMap K F ℓ) +
          algebraMap K F (c' * ℓ - c ^ 2) + addSubgroupLam := by
        rw [shortInProof_3]; simp only [map_sub, map_mul, map_pow]; ring
      rw [e]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _)
        (max_lt (lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt hAlgebraMapEqBy_45 hm)) hcnImpl)
    rw [hSubmoduleEqPow_2] at hcen
    exact lt_irrefl _ hcen
  rcases eq_or_lt_of_le hAlgebraMapEqBy_8 with hA' | hB'
  · left
    obtain ⟨d, hd⟩ := valuationWithZero_4
    have hAlgebraMapEqSubmodule : S.w d (algebraMap K F c' * submoduleInProof_19 D a) = X * S.w d (submoduleInProof_19 D a) := by
      rw [Valuation.map_mul, hcon, hA']
    have hlt1 : S.w d (algebraMap K F c ^ 2) < S.w d (algebraMap K F c' * submoduleInProof_19 D a) := by
      rw [hcd, hAlgebraMapEqSubmodule, sq]
      exact mul_lt_mul_of_pos_left hd hClosedBallMembership
    have hlt2 : S.w d addSubgroupLam < S.w d (algebraMap K F c' * submoduleInProof_19 D a - algebraMap K F c ^ 2) := by
      rw [Valuation.map_sub_eq_of_lt_left _ hlt1, hAlgebraMapEqSubmodule]
      exact lt_trans (carrierInProof_16 d) (by rw [sq]; exact mul_lt_mul_of_pos_left hd hClosedBallMembership)
    have hSubmoduleIdentity_104 : S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) = X * S.w d (submoduleInProof_19 D a) := by
      have e : essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a = addSubgroupLam + (algebraMap K F c' * submoduleInProof_19 D a - algebraMap K F c ^ 2) := by
        rw [shortInProof_3]; ring
      rw [e, Valuation.map_add_eq_of_lt_right _ hlt2, Valuation.map_sub_eq_of_lt_left _ hlt1,
        hAlgebraMapEqSubmodule]
    have hSubmoduleDistinct_13 : S.w d (submoduleInProof_19 D a) ≠ 0 := ne_of_gt (hClosedBallMembership.trans hd)
    have hSymbol_36 : S.w d (essFiniteTypeEqTrdeg D a) = X := by
      rw [Valuation.map_mul] at hSubmoduleIdentity_104
      exact mul_right_cancel₀ hSubmoduleDistinct_13 hSubmoduleIdentity_104
    refine ⟨d, ⟨?_, hPrimrecSuccEqBy_4 d hd⟩, hSymbol_36⟩
    unfold CondSuccCondition
    rw [(hWLeD d).2.2.1, (hWLeD d).2.1, hc4Impl]
    have hq : S.w d (G / 4) < 1 := by
      by_contra hgeImpl
      push Not at hgeImpl
      have h' := le_mul_of_one_le_right (zero_le : (0 : Γ) ≤ S.w d (submoduleInProof_19 D a)) hgeImpl
      rw [← Valuation.map_mul, ← evalIdentity_27, hSymbol_36] at h'
      exact absurd hd (not_lt.2 h')
    have differentiableAtInProof_33 : S.w d G < S.finsuppStrictBound 4 := by
      rw [← div_mul_cancel₀ G (show (4 : F) ≠ 0 by norm_num), Valuation.map_mul, hc4Impl]
      exact mul_lt_of_lt_one_left (zero_lt_iff.2 hOrderBound) hq
    rw [mul_comm (S.finsuppStrictBound 4)]
    exact mul_lt_mul_of_pos_left differentiableAtInProof_33 (zero_lt_iff.2 (pow_ne_zero 8 (hAevalDistinct_2 _)))
  · right
    have finsuppSingle_53 : ∀ d, S.w d (algebraMap K F c' * submoduleInProof_19 D a) < X ^ 2 := by
      intro d
      by_cases hc0 : c' = 0
      · rw [hc0, map_zero, zero_mul, Valuation.map_zero]
        exact zero_lt_iff.2 (pow_ne_zero 2 hX)
      have hne' : S.finsuppStrictBound (algebraMap K F c') ≠ 0 := hvImpl _ _ ((map_ne_zero _).2 hc0)
      have hIndexNeSubgroup : S.w d (submoduleInProof_19 D a) ≠ 0 := hvImpl _ _ hSubmoduleNeValuation
      have hlg : logLeNatAbs (S.finsuppStrictBound (algebraMap K F c')) < logLeNatAbs X := by
        rcases (hlt _ _ hne' hX).1 hB' with h | h
        · exact h
        · rw [S.hPrimrecSuccEqZero, hPrimrecSuccEqZero_7] at h
          exact absurd h.2 (lt_irrefl _)
      rw [Valuation.map_mul, hcon, sq]
      refine (hlt _ _ (mul_ne_zero hne' hIndexNeSubgroup) (mul_ne_zero hX hX)).2 (Or.inl ?_)
      rw [(hmul _ _ hne' hIndexNeSubgroup).1, (hmul _ _ hX hX).1, S.size, hLamNeNegNeZero]
      linarith
    have hsB : ∀ d, S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a + algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a + algebraMap K F c ^ 2 = addSubgroupLam + algebraMap K F c' * submoduleInProof_19 D a := by
        rw [shortInProof_3]; ring
      rw [e, ← sq]
      exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (carrierInProof_16 d) (finsuppSingle_53 d))
    have hDerivBound : ∀ d, S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) = X ^ 2 := by
      intro d
      have hs := hsB d
      rw [← sq] at hs
      rcases lt_trichotomy (S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a)) (X ^ 2) with h | h | h
      · have h' : S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) < S.w d (algebraMap K F c ^ 2) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_right _ h', hcd] at hs
        exact absurd hs (lt_irrefl _)
      · exact h
      · have h' : S.w d (algebraMap K F c ^ 2) < S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) := by
          rw [hcd]; exact h
        rw [Valuation.map_add_eq_of_lt_left _ h'] at hs
        exact absurd (hs.trans h) (lt_irrefl _)
    have hPowIdentity_661 : ∀ d, S.w d ((a 1 / a 3) ^ 8 * G) = S.finsuppStrictBound ((a 1 / a 3) ^ 8 * G) := by
      intro d
      have e1 : S.w d (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) = S.w d ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [hSubmoduleEqLam, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, hLamIdentity_17]
      have e0 : S.finsuppStrictBound (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) = S.finsuppStrictBound ((a 1 / a 3) ^ 8 * G) * L ^ 4 := by
        rw [hSubmoduleEqLam, Valuation.map_mul _ ((a 1 / a 3) ^ 8 * G), Valuation.map_pow, hLamNonneg_2]
      exact mul_right_cancel₀ (pow_ne_zero 4 hL0Impl) (by rw [← e1, ← e0, hDerivBound d, hSubmoduleEqPow_2])
    have hPowIdentity_156 : ∀ d, eighthPowerGapRatio (S.w d) a = S.finsuppStrictBound ((a 1 / a 3) ^ 8 * G) := by
      intro d
      rw [(hWLeD d).2.2.1, ← Valuation.map_pow (S.w d), ← Valuation.map_mul (S.w d), hPowIdentity_661]
    have hByIdentity_738 : ∀ d, X < S.w d (submoduleInProof_19 D a) → PrimrecSuccPlaceCondition S a d := by
      intro d hd
      refine ⟨?_, hPrimrecSuccEqBy_4 d hd⟩
      unfold CondSuccCondition
      rw [hPowIdentity_156, Valuation.map_mul S.finsuppStrictBound, Valuation.map_pow S.finsuppStrictBound, hG0Impl, (hWLeD d).2.1, hc4Impl,
        mul_comm (S.finsuppStrictBound 4)]
      exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ (hFinrankEqBy d hd) zero_le (by norm_num))
        (zero_lt_iff.2 hOrderBound)
    have hSymbol_3 : S.finsuppStrictBound P = 1 ∧ S.finsuppStrictBound Q = 1 := by
      have hh := ltTrichotomyExfalsoEq S.finsuppStrictBound (A ^ 4 - 1) (A ^ 4 + 1) (by ring) (by
        rw [← Valuation.map_mul, ← h4, ← hG0Impl, hG]
        congr 1
        ring)
      refine ⟨?_, ?_⟩
      · rw [hP, Valuation.map_div, hh.1, div_self memComplSingletonIff]
      · rw [hQ, Valuation.map_div, hh.2, div_self memComplSingletonIff]
    have hyP : ∀ d, S.w d (P * submoduleInProof_19 D a * (P * submoduleInProof_19 D a) + P * submoduleInProof_19 D a * submoduleInProof_19 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : P * submoduleInProof_19 D a * (P * submoduleInProof_19 D a) + P * submoduleInProof_19 D a * submoduleInProof_19 D a + algebraMap K F c ^ 2 =
          essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a + algebraMap K F c ^ 2 := by
        rw [evalIdentity_27, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    have hyQ : ∀ d, S.w d (Q * submoduleInProof_19 D a * (Q * submoduleInProof_19 D a) + Q * submoduleInProof_19 D a * -submoduleInProof_19 D a +
        algebraMap K F c ^ 2) < X * X := by
      intro d
      have e : Q * submoduleInProof_19 D a * (Q * submoduleInProof_19 D a) + Q * submoduleInProof_19 D a * -submoduleInProof_19 D a + algebraMap K F c ^ 2 =
          essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a + algebraMap K F c ^ 2 := by
        rw [evalIdentity_27, ← hPQ, hQP]; ring
      rw [e]
      exact hsB d
    obtain ⟨d1, hSubmodule_42, hSubmodule_24⟩ := xStrictBound_3 S X hX hPrimrecSuccEqZero_7 (P * submoduleInProof_19 D a) (submoduleInProof_19 D a) c hcXImpl
      (by rw [Valuation.map_mul, hSymbol_3.1, one_mul, hLamNeNegNeZero]) hyP valuationWithZero_4
    obtain ⟨d2, hSubmodule_32, hMulEqPow_3⟩ := xStrictBound_3 S X hX hPrimrecSuccEqZero_7 (Q * submoduleInProof_19 D a) (-submoduleInProof_19 D a) c hcXImpl
      (by rw [Valuation.map_mul, hSymbol_3.2, one_mul, hLamNeNegNeZero]) hyQ
      (by
        obtain ⟨d, hd⟩ := valuationWithZero_4
        exact ⟨d, by rw [Valuation.map_neg]; exact hd⟩)
    rw [Valuation.map_neg] at hSubmodule_32
    refine ⟨⟨d1, d2, ?_, hByIdentity_738 d1 hSubmodule_42, hByIdentity_738 d2 hSubmodule_32⟩, fun d => by rw [hPowIdentity_156]; exact S.hPrimrecSuccEqZero _⟩
    intro h
    subst h
    have h' : X * X < S.w d1 (essFiniteTypeEqTrdeg D a * submoduleInProof_19 D a) := by
      rw [hSubmoduleIdentity_100, Valuation.map_mul]
      exact lt_trans (mul_lt_mul_of_pos_right hSubmodule_24 hClosedBallMembership)
        (mul_lt_mul_of_pos_left hMulEqPow_3 (hClosedBallMembership.trans hSubmodule_24))
    rw [hDerivBound d1, sq] at h'
    exact lt_irrefl _ h'

end ofRealEqZero

theorem submoduleInProof_434 : submoduleInProof_22 IsAlgClosedCharZeroCondition_11 := by
  intro arithmeticAllDegreesForm _ _ K F _ _ _ _ _ D S a z X _ aevalElim_16 L d0 hflatImpl hst hem hn0Impl hn
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨hdir, -⟩ := ofRealEqZero.powIdentity_827 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn
  obtain ⟨h2, symbolInProof_4, hradImpl, hz2, integerInProof_16, -⟩ := hdir d0
  have hR := (arithmeticAllDegreesForm K F (S.w d0) (S.δ d0) h2 (S.ap d0)).2
  have hb : maxNonnegative_3 D (S.w d0) (S.δ d0) a ≤
      (S.w d0 2 * (firstPairValuationRatio (S.w d0) a * maxWronskianRatio D (S.w d0) a) ^ 2) ^ 2 := by
    by_contra algebraMapInProof_156
    have algebraMapInProof_177 : univSup_4 D (S.w d0) (S.δ d0) a ≤ S.w d0 2 * X := by
      simpa only [maxNonnegativeNonnegative, algebraMapInProof_156, ↓reduceIte] using integerInProof_16
    obtain ⟨hlt, intermediateFieldAdjoin_53⟩ := ofRealEqZero.mulLtNonnegative_2 K F D (S.w d0) (S.δ d0) a X h2 aevalElim_16 symbolInProof_4 hradImpl hn hflatImpl.1
      hz2 algebraMapInProof_156 algebraMapInProof_177
    exact (ne_of_lt hlt) (ofRealEqZero.mulEqX_4 K F D (S.w d0) (S.δ d0) a X h2 (S.ap d0) hR aevalElim_16 symbolInProof_4 hradImpl hn
      hz2 algebraMapInProof_156 intermediateFieldAdjoin_53)
  have h1 := ofRealEqZero.xEqPow_8 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn hb
  exact ⟨h1, ofRealEqZero.primrecSuccEqZero_168 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn h1
    (ofRealEqZero.algebraMapEqSubmodule_2 K F D S a X L d0 aevalElim_16 hflatImpl hst hem hn0Impl hn arithmeticAllDegreesForm h1)⟩

end Arithmetic.FourTermEighthPowers
