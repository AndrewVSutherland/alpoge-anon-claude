import P.DiophantineApplications.FourTermFunctionFields.ArithmeticCondition

noncomputable section

namespace Arithmetic.FourTermFunctionFields

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv

namespace arithmeticInProof_248

def logHeightLeFinrank_2 (γ : Γ) : ℝ := if γ = 0 then 0 else Real.exp (logLeNatAbs γ)

def normLeBoundedContinuousFunction {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (δ : F → F)
    (U g : F) : F :=
  δ g - δ U / U * D g / subringIdentity D U

def MaxCondition_41 {F : Type} [Field F] (N : F → ℝ) (δ : F → F) : Prop :=
  (∀ g h, N (δ (g + h) - δ g - δ h) ≤ N 2 * max (N g) (N h)) ∧
  (∀ g h, N (δ (g * h) - g * δ h - h * δ g) ≤ N 2 * (N g * N h)) ∧ N (δ 2 - 2) ≤ N 2 * N 2

def wt {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) : ℝ :=
  (logHeightLeFinrank_2 (w (b 0)) * logHeightLeFinrank_2 (w (b 1))) ^ (1 / 4 : ℝ) / logHeightLeFinrank_2 (maxCoordinateValuation w b) ^ (1 / 2 : ℝ)

def zilberPinkHeightsIdentity (t θ : ℝ) : ℝ := max (max (t * θ ^ (1 / 7 : ℝ)) θ) t

def arithmeticInProof_306 {F : Type} [Field F] (N : F → ℝ) (b : Fin 4 → F) : F :=
  if N (b 0) < N (b 1) then 1 / 7 else 0

def SubgroupEquivSubmoduleCondition {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ : ℝ) : ℝ :=
  max (t * θ) (max (ω * N (pointSubmodule_2 D δ b (arithmeticInProof_306 N b))) (ω' * N (pointSubmodule_2 D δ (existsFrameFlat b) (arithmeticInProof_306 N (existsFrameFlat b)))))

def PairFilterLogUpdateCommData {K F : Type} [Field K] [Field F] [Algebra K F] (N : F → ℝ) (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (ω ω' t θ κ : ℝ) : Prop :=
  lam D b ≠ 0 ∧ ω * N (tA D b) ≤ κ * θ ∧
  ω * N (adjoinEqA D b (if N (b 0) < N (b 1) then 1 / 7 else 1)) ≤ κ * θ ∧
  (N (b 0) = N (b 1) → N (tA D b) < 1 ∧ N (2 * mvPolynomialInProof_56 D δ b) ≤ t) ∧
  (N (b 2) = N (b 3) → N (normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t ∧
    ω * N (tA D b) ≤ κ * ω')

theorem multiplicativeIdentity_9 {γ : Γ} (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ n : ℤ,
      γ = ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  refine ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, ?_⟩
  conv_lhs => rw [← WithZero.coe_unzero h]
  rfl

theorem multiplicativeEqR_4 (r : ℝ) (n : ℤ) :
    logLeNatAbs ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [logLeNatAbs]

theorem primrecSuccIdentity_170 (r : ℝ) (n : ℤ) :
    primrecSucc ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -n := by
  simp [primrecSucc]

theorem multiplicativeIdentity_31 (r r' : ℝ) (n n' : ℤ) :
    ((Multiplicative.ofAdd (toLex (r, n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) *
      ((Multiplicative.ofAdd (toLex (r', n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) =
      ((Multiplicative.ofAdd (toLex (r + r', n + n')) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mulEqAdd_169 {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) : logLeNatAbs (γ * η) = logLeNatAbs γ + logLeNatAbs η := by
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_9 hγ
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_9 hη
  rw [multiplicativeIdentity_31, multiplicativeEqR_4, multiplicativeEqR_4, multiplicativeEqR_4]

theorem mulIdentity_1487 (a b : Γ) : logHeightLeFinrank_2 (a * b) = logHeightLeFinrank_2 a * logHeightLeFinrank_2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp [logHeightLeFinrank_2]
  rcases eq_or_ne b 0 with rfl | hb
  · simp [logHeightLeFinrank_2]
  rw [logHeightLeFinrank_2, logHeightLeFinrank_2, logHeightLeFinrank_2, if_neg (mul_ne_zero ha hb), if_neg ha, if_neg hb, mulEqAdd_169 ha hb,
    Real.exp_add]

theorem oneIdentity_207 : logHeightLeFinrank_2 (1 : Γ) = 1 := by
  have h := mulIdentity_1487 1 1
  rw [one_mul] at h
  have hp : logHeightLeFinrank_2 (1 : Γ) ≠ 0 := by
    rw [logHeightLeFinrank_2, if_neg one_ne_zero]
    exact Real.exp_ne_zero _
  exact mul_left_cancel₀ hp (h.symm.trans (mul_one _).symm)

theorem eqOrNeMulIdentityEq (a b : Γ) : logHeightLeFinrank_2 (a / b) = logHeightLeFinrank_2 a / logHeightLeFinrank_2 b := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp [logHeightLeFinrank_2]
  have hi : logHeightLeFinrank_2 b⁻¹ * logHeightLeFinrank_2 b = 1 := by
    rw [← mulIdentity_1487, inv_mul_cancel₀ hb, oneIdentity_207]
  rw [div_eq_mul_inv, mulIdentity_1487, div_eq_mul_inv, eq_inv_of_mul_eq_one_left hi]

theorem powIdentity_965 (a : Γ) (n : ℕ) : logHeightLeFinrank_2 (a ^ n) = logHeightLeFinrank_2 a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, oneIdentity_207]
  | succ n ih => rw [pow_succ, pow_succ, mulIdentity_1487, ih]

theorem valueNonneg_398 (a : Γ) : 0 ≤ logHeightLeFinrank_2 a := by
  unfold logHeightLeFinrank_2
  split_ifs
  · exact le_refl 0
  · exact (Real.exp_pos _).le

theorem iffUnfoldAbsurd (a : Γ) : logHeightLeFinrank_2 a = 0 ↔ a = 0 := by
  unfold logHeightLeFinrank_2
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun e => absurd e (Real.exp_ne_zero _), fun e => absurd e h⟩

theorem withZeroCoeLeCoeLe {γ η : Γ} (hγ : γ ≠ 0) (hη : η ≠ 0) (h : γ ≤ η) : logLeNatAbs γ ≤ logLeNatAbs η := by
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_9 hγ
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_9 hη
  rw [multiplicativeEqR_4, multiplicativeEqR_4]
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex] at h
  rcases h with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem eqOrNeValueNonnegLe {a b : Γ} (h : a ≤ b) : logHeightLeFinrank_2 a ≤ logHeightLeFinrank_2 b := by
  rcases eq_or_ne a 0 with rfl | ha
  · rw [(iffUnfoldAbsurd 0).2 rfl]
    exact valueNonneg_398 b
  have hb : b ≠ 0 := by
    rintro rfl
    exact ha (le_antisymm h zero_le)
  rw [logHeightLeFinrank_2, logHeightLeFinrank_2, if_neg ha, if_neg hb]
  exact Real.exp_le_exp.2 (withZeroCoeLeCoeLe ha hb h)

theorem aLtB_12 {a b : Γ} (h : logHeightLeFinrank_2 a < logHeightLeFinrank_2 b) : a < b :=
  not_le.1 fun h' => absurd h (not_lt.2 (eqOrNeValueNonnegLe h'))

theorem maxIdentity_83 (a b : Γ) : logHeightLeFinrank_2 (max a b) = max (logHeightLeFinrank_2 a) (logHeightLeFinrank_2 b) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (eqOrNeValueNonnegLe h)]
  · rw [max_eq_left h, max_eq_left (eqOrNeValueNonnegLe h)]

theorem iffIfNegExpEqExp {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) : logLeNatAbs a = logLeNatAbs b ↔ logHeightLeFinrank_2 a = logHeightLeFinrank_2 b := by
  rw [logHeightLeFinrank_2, logHeightLeFinrank_2, if_neg ha, if_neg hb]
  exact Real.exp_eq_exp.symm

theorem aLeB_40 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) (ho : primrecSucc a = primrecSucc b)
    (hs : logHeightLeFinrank_2 a ≤ logHeightLeFinrank_2 b) : a ≤ b := by
  rw [logHeightLeFinrank_2, logHeightLeFinrank_2, if_neg ha, if_neg hb, Real.exp_le_exp] at hs
  obtain ⟨r, n, rfl⟩ := multiplicativeIdentity_9 ha
  obtain ⟨r', n', rfl⟩ := multiplicativeIdentity_9 hb
  rw [multiplicativeEqR_4, multiplicativeEqR_4] at hs
  rw [primrecSuccIdentity_170, primrecSuccIdentity_170] at ho
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases hs.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem aNePrimrecSucc (r : ℝ) (hr : 0 < r) : ∃ a : Γ, a ≠ 0 ∧ primrecSucc a = 0 ∧ logHeightLeFinrank_2 a = r := by
  refine ⟨((Multiplicative.ofAdd (toLex (Real.log r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ),
    WithZero.coe_ne_zero, ?_, ?_⟩
  · rw [primrecSuccIdentity_170, neg_zero]
  · rw [logHeightLeFinrank_2, if_neg WithZero.coe_ne_zero, multiplicativeEqR_4, Real.exp_log hr]

theorem addLeMax_23 {F : Type} [Field F] (w : Valuation F Γ) (g h : F) :
    logHeightLeFinrank_2 (w (g + h)) ≤ max (logHeightLeFinrank_2 (w g)) (logHeightLeFinrank_2 (w h)) := by
  rw [← maxIdentity_83]
  exact eqOrNeValueNonnegLe (w.map_add g h)

theorem isNonarchimedeanIdentity_6 (F : Type) [Field F] (w : Valuation F Γ) :
    ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = logHeightLeFinrank_2 (w g) := by
  refine ⟨{ toFun := fun g => logHeightLeFinrank_2 (w g)
            map_mul' := fun g h => by
              show logHeightLeFinrank_2 (w (g * h)) = logHeightLeFinrank_2 (w g) * logHeightLeFinrank_2 (w h)
              rw [w.map_mul, mulIdentity_1487]
            nonneg' := fun g => valueNonneg_398 _
            eq_zero' := fun g => by
              show logHeightLeFinrank_2 (w g) = 0 ↔ g = 0
              rw [iffUnfoldAbsurd, Valuation.zero_iff]
            add_le' := fun g h => by
              show logHeightLeFinrank_2 (w (g + h)) ≤ logHeightLeFinrank_2 (w g) + logHeightLeFinrank_2 (w h)
              exact (addLeMax_23 w g h).trans
                (max_le_add_of_nonneg (valueNonneg_398 _) (valueNonneg_398 _)) },
    fun g h => addLeMax_23 w g h, fun g => rfl⟩

theorem maxConditionGt (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F)
    (hA : IsHomogeneousSubalgebraCondition 2 w δ) : MaxCondition_41 (fun g => logHeightLeFinrank_2 (w g)) δ := by
  refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
  · have := eqOrNeValueNonnegLe (hA.add g h)
    simp only [Nat.cast_ofNat] at this
    rwa [mulIdentity_1487, maxIdentity_83] at this
  · have := eqOrNeValueNonnegLe (hA.mul g h)
    simp only [Nat.cast_ofNat] at this
    rwa [mulIdentity_1487, mulIdentity_1487] at this
  · have := eqOrNeValueNonnegLe hA.prime
    simp only [Nat.cast_ofNat] at this
    rwa [mulIdentity_1487] at this

theorem existsMemEqSupUnivLe (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    (∃ i, maxCoordinateValuation w b = w (b i)) ∧ ∀ j, w (b j) ≤ maxCoordinateValuation w b := by
  refine ⟨?_, fun j => ?_⟩
  · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun i => w (b i))
    exact ⟨i, hi⟩
  · exact Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ j)

theorem eqOrNeIfNegEq (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (d : S.Dir) (g : F) : logHeightLeFinrank_2 (S.w d g) = logHeightLeFinrank_2 (S.finsuppStrictBound g) := by
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rw [logHeightLeFinrank_2, logHeightLeFinrank_2, if_neg ((Valuation.ne_zero_iff _).2 hg), if_neg ((Valuation.ne_zero_iff _).2 hg),
    S.size d g]

theorem aNeZero_9 :
    (∀ a b : Γ, logHeightLeFinrank_2 (a * b) = logHeightLeFinrank_2 a * logHeightLeFinrank_2 b) ∧ (∀ a b : Γ, logHeightLeFinrank_2 (a / b) = logHeightLeFinrank_2 a / logHeightLeFinrank_2 b) ∧
    (∀ (a : Γ) (n : ℕ), logHeightLeFinrank_2 (a ^ n) = logHeightLeFinrank_2 a ^ n) ∧ (∀ a : Γ, 0 ≤ logHeightLeFinrank_2 a) ∧
    (∀ a : Γ, logHeightLeFinrank_2 a = 0 ↔ a = 0) ∧ (∀ a b : Γ, a ≤ b → logHeightLeFinrank_2 a ≤ logHeightLeFinrank_2 b) ∧
    (∀ a b : Γ, logHeightLeFinrank_2 a < logHeightLeFinrank_2 b → a < b) ∧ (∀ a b : Γ, logHeightLeFinrank_2 (max a b) = max (logHeightLeFinrank_2 a) (logHeightLeFinrank_2 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → (logLeNatAbs a = logLeNatAbs b ↔ logHeightLeFinrank_2 a = logHeightLeFinrank_2 b)) ∧
    (∀ a b : Γ, a ≠ 0 → b ≠ 0 → primrecSucc a = primrecSucc b → logHeightLeFinrank_2 a ≤ logHeightLeFinrank_2 b → a ≤ b) ∧
    (∀ r : ℝ, 0 < r → ∃ a : Γ, a ≠ 0 ∧ primrecSucc a = 0 ∧ logHeightLeFinrank_2 a = r) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ),
      ∃ N : AbsoluteValue F ℝ, IsNonarchimedean N ∧ ∀ g, N g = logHeightLeFinrank_2 (w g)) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (δ : F → F),
      IsHomogeneousSubalgebraCondition 2 w δ → MaxCondition_41 (fun g => logHeightLeFinrank_2 (w g)) δ) ∧
    (∀ (F : Type) [Field F] (w : Valuation F Γ) (b : Fin 4 → F),
      (∃ i, maxCoordinateValuation w b = w (b i)) ∧ ∀ j, w (b j) ≤ maxCoordinateValuation w b) ∧
    (∀ (K F : Type) [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
      (S : DualNumberInProof 2 K F D) d g, logHeightLeFinrank_2 (S.w d g) = logHeightLeFinrank_2 (S.finsuppStrictBound g)) := by
  exact ⟨mulIdentity_1487, eqOrNeMulIdentityEq, powIdentity_965, valueNonneg_398,
    iffUnfoldAbsurd, fun _ _ h => eqOrNeValueNonnegLe h, fun _ _ h => aLtB_12 h,
    maxIdentity_83, fun _ _ ha hb => iffIfNegExpEqExp ha hb,
    fun _ _ ha hb ho hs => aLeB_40 ha hb ho hs, aNePrimrecSucc,
    fun F _ w => isNonarchimedeanIdentity_6 F w, fun F _ w δ hA => maxConditionGt F w δ hA,
    fun F _ w b => existsMemEqSupUnivLe F w b, fun K F _ _ _ D S d g => eqOrNeIfNegEq K F D S d g⟩

theorem subLeMax_13 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) : N (a - b) ≤ max (N a) (N b) := by
  rw [sub_eq_add_neg, ← AbsoluteValue.map_neg N b]
  exact hN a (-b)

theorem addIdentity_659 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (δ : F → F)
    (hδ : MaxCondition_41 N δ) : δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.2.1 0 0
    simp only [mul_zero, zero_mul, sub_zero, map_zero] at h
    exact N.eq_zero.1 (le_antisymm h (N.nonneg _))
  refine ⟨h0, ?_, ?_⟩
  · have h := hδ.2.1 1 1
    have e : δ (1 * 1) - 1 * δ 1 - 1 * δ 1 = -δ 1 := by rw [mul_one]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_one, mul_one, mul_one] at h
    exact h
  · intro g
    have h := hδ.1 g (-g)
    have e : δ (g + -g) - δ g - δ (-g) = -(δ (-g) + δ g) := by rw [add_neg_cancel, h0]; ring
    rw [e, AbsoluteValue.map_neg, AbsoluteValue.map_neg, max_self] at h
    exact h

theorem addBound_609 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : MaxCondition_41 N δ) (U : F) (hU : U ≠ 0) : N (U * δ U⁻¹ + δ U / U) ≤ N 2 := by
  have h := hδ.2.1 U U⁻¹
  rw [mul_inv_cancel₀ hU, ← map_mul N, mul_inv_cancel₀ hU, AbsoluteValue.map_one,
    mul_one] at h
  have e : U * δ U⁻¹ + δ U / U = δ 1 - (δ 1 - U * δ U⁻¹ - U⁻¹ * δ U) := by
    rw [div_eq_inv_mul]; ring
  rw [e]
  exact (subLeMax_13 N hN _ _).trans (max_le (addIdentity_659 N δ hδ).2.1 h)

theorem subringIdentityIdentity_53 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (U : F) (hU : U ≠ 0) : subringIdentity D U⁻¹ = -subringIdentity D U := by
  unfold subringIdentity
  rw [D.leibniz_inv, smul_eq_mul]
  field_simp

theorem pointSubmoduleEqLam_3 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    pointSubmodule_2 D δ b c = δ (tA D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (tA D b) / lam D b +
      c * tA D b * (δ (b 0 / b 1) / (b 0 / b 1) - tA D b * (δ (b 1 / b 3) / (b 1 / b 3))) := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hDx : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam subringIdentity; field_simp
  have hDa : D (b 0 / b 1) = tA D b * lam D b * (b 0 / b 1) := by
    unfold tA subringIdentity; field_simp
  unfold pointSubmodule_2 mvPolynomialInProof_56 jjImpl symbol
  rw [hDx, hDa]
  field_simp

theorem pointSubmoduleEqMul_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F) (h2 : (2 : F) ≠ 0) (hb : ∀ i, b i ≠ 0)
    (hl : lam D b ≠ 0) :
    pointSubmodule_2 D δ' b c - pointSubmodule_2 D δ b c =
      (δ' (tA D b) - δ (tA D b) - φ * D (tA D b)) +
      c * tA D b * ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) / (b 0 / b 1)) -
      (δ' (b 1 / b 3) - δ (b 1 / b 3) - φ * D (b 1 / b 3)) / (b 1 / b 3) *
        (adjoinEqA D b c - tA D b) := by
  rw [pointSubmoduleEqLam_3 D δ' b c h2 hb hl, pointSubmoduleEqLam_3 D δ b c h2 hb hl]
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hDx : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
    unfold lam subringIdentity; field_simp
  have hDa : D (b 0 / b 1) = tA D b * lam D b * (b 0 / b 1) := by
    unfold tA subringIdentity; field_simp
  unfold adjoinEqA
  rw [hDx, hDa]
  field_simp
  ring

theorem maxSubringIdentity {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ) :
    (δ 0 = 0 ∧ N (δ 1) ≤ N 2 ∧ ∀ g, N (δ (-g) + δ g) ≤ N 2 * N g) ∧
    (∀ U g h, N (normLeBoundedContinuousFunction D δ U (g * h) - g * normLeBoundedContinuousFunction D δ U h - h * normLeBoundedContinuousFunction D δ U g) ≤ N 2 * (N g * N h)) ∧
    (∀ U g h, N (normLeBoundedContinuousFunction D δ U (g + h) - normLeBoundedContinuousFunction D δ U g - normLeBoundedContinuousFunction D δ U h) ≤ N 2 * max (N g) (N h)) ∧
    (∀ U, U ≠ 0 → subringIdentity D U ≠ 0 → normLeBoundedContinuousFunction D δ U U = 0) ∧
    (∀ U g, U ≠ 0 → subringIdentity D U ≠ 0 → N (normLeBoundedContinuousFunction D δ U⁻¹ g - normLeBoundedContinuousFunction D δ U g) ≤ N 2 * N (D g / subringIdentity D U)) ∧
    (∀ (δ' : F → F) (φ : F) (b : Fin 4 → F) (c : F), (∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g) →
      (∀ i, b i ≠ 0) → lam D b ≠ 0 → N c ≤ 1 →
      N (pointSubmodule_2 D δ' b c - pointSubmodule_2 D δ b c) ≤ N 2 * max (N (tA D b)) (N (adjoinEqA D b c))) ∧
    (∀ b : Fin 4 → F, (∀ i, b i ≠ 0) → lam D b ≠ 0 →
      N (normLeBoundedContinuousFunction D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b) + pointSubmodule_2 D δ (existsFrameFlat b) 0) ≤
        N 2 * max (N (subringIdentity D (b 2 / b 3) / lam D b))
          (N (D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b))) := by
  obtain ⟨h0, h1, hneg⟩ := addIdentity_659 N δ hδ
  refine ⟨⟨h0, h1, hneg⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U g h
    have e : normLeBoundedContinuousFunction D δ U (g * h) - g * normLeBoundedContinuousFunction D δ U h - h * normLeBoundedContinuousFunction D δ U g =
        δ (g * h) - g * δ h - h * δ g := by
      unfold normLeBoundedContinuousFunction; rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
    rw [e]; exact hδ.2.1 g h
  · intro U g h
    have e : normLeBoundedContinuousFunction D δ U (g + h) - normLeBoundedContinuousFunction D δ U g - normLeBoundedContinuousFunction D δ U h = δ (g + h) - δ g - δ h := by
      unfold normLeBoundedContinuousFunction; rw [map_add]; ring
    rw [e]; exact hδ.1 g h
  · intro U hU hom
    have hD : D U ≠ 0 := by intro h; apply hom; unfold subringIdentity; rw [h, zero_div]
    unfold normLeBoundedContinuousFunction subringIdentity
    field_simp
    ring
  · intro U g hU hom
    have e : normLeBoundedContinuousFunction D δ U⁻¹ g - normLeBoundedContinuousFunction D δ U g = (U * δ U⁻¹ + δ U / U) * (D g / subringIdentity D U) := by
      unfold normLeBoundedContinuousFunction; rw [subringIdentityIdentity_53 D U hU, div_inv_eq_mul]; ring
    rw [e, map_mul]
    exact mul_le_mul_of_nonneg_right (addBound_609 N hN δ hδ U hU) (N.nonneg _)
  · intro δ' φ b c hφ hb hl hc
    have hr : ∀ g, g ≠ 0 → N ((δ' g - δ g - φ * D g) / g) ≤ N 2 := by
      intro g hg
      rw [map_div₀, div_le_iff₀ (N.pos hg)]
      exact hφ g
    have coreInProof_93 : 0 ≤ N 2 := N.nonneg 2
    by_cases h2 : (2 : F) = 0
    · have hN2 : N 2 = 0 := by rw [h2, map_zero]
      have hLe_2 : ∀ g, δ' g = δ g + φ * D g := by
        intro g
        have h := hφ g
        rw [hN2, zero_mul] at h
        have h' := N.eq_zero.1 (le_antisymm h (N.nonneg _))
        linear_combination h'
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have hb1 := hb 1
      have coeffInProof_53 := hb 3
      have hDx : D (b 1 / b 3) = lam D b * (b 1 / b 3) := by
        unfold lam subringIdentity; field_simp
      have e : pointSubmodule_2 D δ' b c - pointSubmodule_2 D δ b c = 0 := by
        unfold pointSubmodule_2
        simp only [hLe_2, h2, mul_zero, zero_mul, add_zero]
        rw [hDx]
        field_simp
        ring
      rw [e, map_zero, hN2, zero_mul]
    · rw [pointSubmoduleEqMul_4 D δ δ' φ b c h2 hb hl]
      have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
      have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
      have hA := hφ (tA D b)
      have hB := hr _ ha
      have hC := hr _ hx
      have hZImpl := subLeMax_13 N hN (adjoinEqA D b c) (tA D b)
      refine (subLeMax_13 N hN _ _).trans (max_le ((hN _ _).trans (max_le ?_ ?_)) ?_)
      · exact hA.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) coreInProof_93)
      · rw [map_mul, map_mul]
        calc N c * N (tA D b) * N ((δ' (b 0 / b 1) - δ (b 0 / b 1) - φ * D (b 0 / b 1)) /
              (b 0 / b 1)) ≤ 1 * N (tA D b) * N 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right hc (N.nonneg _)) hB (N.nonneg _)
                (mul_nonneg zero_le_one (N.nonneg _))
          _ = N 2 * N (tA D b) := by ring
          _ ≤ N 2 * max (N (tA D b)) (N (adjoinEqA D b c)) :=
              mul_le_mul_of_nonneg_left (le_max_left _ _) coreInProof_93
      · rw [map_mul]
        calc _ ≤ N 2 * max (N (adjoinEqA D b c)) (N (tA D b)) := mul_le_mul hC hZImpl (N.nonneg _) coreInProof_93
          _ = _ := by rw [max_comm]
  · intro b hb hl
    have hx : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
    have hx' : existsFrameFlat b 1 / existsFrameFlat b 3 = (b 1 / b 3)⁻¹ := by simp [existsFrameFlat]
    have ha' : existsFrameFlat b 0 / existsFrameFlat b 1 = b 2 / b 3 := by simp [existsFrameFlat]
    have expInProof_154 : lam D (existsFrameFlat b) = -lam D b := by
      unfold lam; rw [hx', subringIdentityIdentity_53 D _ hx]
    have hEquivEqMul : tA D (existsFrameFlat b) = -(subringIdentity D (b 2 / b 3) / lam D b) := by
      unfold tA; rw [ha', expInProof_154, div_neg]
    have e : normLeBoundedContinuousFunction D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b) + pointSubmodule_2 D δ (existsFrameFlat b) 0 =
        (δ (-(subringIdentity D (b 2 / b 3) / lam D b)) + δ (subringIdentity D (b 2 / b 3) / lam D b)) -
        ((b 1 / b 3) * δ (b 1 / b 3)⁻¹ + δ (b 1 / b 3) / (b 1 / b 3)) *
          (D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b) := by
      unfold normLeBoundedContinuousFunction pointSubmodule_2
      rw [hEquivEqMul, hx', expInProof_154, map_neg, div_inv_eq_mul, show subringIdentity D (b 1 / b 3) = lam D b from rfl]
      ring
    rw [e]
    refine (subLeMax_13 N hN _ _).trans (max_le ?_ ?_)
    · exact (hneg _).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
    · rw [map_mul]
      exact mul_le_mul (addBound_609 N hN δ hδ _ hx) (le_max_right _ _) (N.nonneg _)
        (N.nonneg _)

theorem powIdentity_891 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hh : h ≠ 0) : D (g / h) = (D g * h - g * D h) / h ^ 2 := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp

theorem lamEqPow_4 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) :
    lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) ∧
    tA D b = (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ∧
    D (tA D b) = (((D (D (b 0)) * b 1 - b 0 * D (D (b 1))) * b 3 +
        (D (b 0) * b 1 - b 0 * D (b 1)) * D (b 3)) * (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) -
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 * (D (b 0) * (D (b 1) * b 3 - b 1 * D (b 3)) +
        b 0 * (D (D (b 1)) * b 3 - b 1 * D (D (b 3))))) /
      (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) ^ 2 := by
  have h0 := hb 0
  have h1 := hb 1
  have h3 := hb 3
  have hl : lam D b = (D (b 1) * b 3 - b 1 * D (b 3)) / (b 1 * b 3) := by
    unfold lam subringIdentity
    rw [powIdentity_891 D _ _ h3]
    field_simp
  have ht : tA D b =
      (D (b 0) * b 1 - b 0 * D (b 1)) * b 3 / (b 0 * (D (b 1) * b 3 - b 1 * D (b 3))) := by
    unfold tA
    rw [hl]
    unfold subringIdentity
    rw [powIdentity_891 D _ _ h1]
    by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
    · rw [hQ]; simp
    · field_simp
  refine ⟨hl, ht, ?_⟩
  rw [ht]
  by_cases hQ : D (b 1) * b 3 - b 1 * D (b 3) = 0
  · rw [hQ]; simp
  · have hM : b 0 * (D (b 1) * b 3 - b 1 * D (b 3)) ≠ 0 := mul_ne_zero h0 hQ
    rw [powIdentity_891 D _ _ hM]
    simp only [Derivation.leibniz, map_sub, smul_eq_mul]
    ring

theorem equivIdentity_56 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (c : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) :
    (∑ i, b i = 0 → tA D (existsFrameFlat b) = (b 0 * tA D b + (b 0 + b 1)) / b 2 ∧
      adjoinEqA D (existsFrameFlat b) 1 = -(b 0 / b 2) * adjoinEqA D b 1) ∧
    (1 + tA D b ≠ 0 → tA D (b ∘ Equiv.swap (0 : Fin 4) 1) = -(tA D b / (1 + tA D b)) ∧
      adjoinEqA D (b ∘ Equiv.swap (0 : Fin 4) 1) c =
        -(adjoinEqA D b 1 / (1 + tA D b) ^ 3) + (c - 1) * (tA D b / (1 + tA D b)) ^ 2) ∧
    (1 - subringIdentity D (b 2 / b 3) / lam D b ≠ 0 →
      tA D (b ∘ Equiv.swap (2 : Fin 4) 3) = tA D b / (1 - subringIdentity D (b 2 / b 3) / lam D b) ∧
      adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c =
        (adjoinEqA D b c - tA D b * (subringIdentity D (b 2 / b 3) / lam D b) +
          tA D b * (D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
          (1 - subringIdentity D (b 2 / b 3) / lam D b) ^ 2) ∧
    (b 0 + b 1 ≠ 0 →
      b 1 * nonnegativeMaxNonnegative D δ b / lam D b = -(normLeBoundedContinuousFunction D δ (b 1 / b 3) ((b 0 + b 1) / b 3)) / 2) := by
  have h0 := hb 0
  have h1 := hb 1
  have h2 := hb 2
  have h3 := hb 3
  obtain ⟨analyticAtInProof, t0, d0⟩ := lamEqPow_4 D b hb
  have ha : ∀ i, existsFrameFlat b i ≠ 0 := by
    intro i; fin_cases i <;> simp [existsFrameFlat, hb]
  obtain ⟨l1, t1, d1⟩ := lamEqPow_4 D (existsFrameFlat b) ha
  have hSwapApplyDef_14 : existsFrameFlat b 0 = b 2 := rfl
  have hSwapApplyDef_2 : existsFrameFlat b 1 = b 3 := rfl
  have hSwapApplyDef_27 : existsFrameFlat b 3 = b 1 := rfl
  rw [hSwapApplyDef_14, hSwapApplyDef_2, hSwapApplyDef_27] at t1 d1
  rw [hSwapApplyDef_2, hSwapApplyDef_27] at l1
  obtain ⟨q, hNatDegreeStrictBound⟩ : ∃ q, q = D (b 1) * b 3 - b 1 * D (b 3) := ⟨_, rfl⟩
  have hqa : D (b 3) * b 1 - b 3 * D (b 1) = -q := by rw [hNatDegreeStrictBound]; ring
  rw [← hNatDegreeStrictBound] at analyticAtInProof t0 d0
  rw [hqa] at l1 t1 d1
  have hq : q ≠ 0 := by
    intro h; apply hl; rw [analyticAtInProof, h, zero_div]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rw [Fin.sum_univ_four] at hs
    have hd : D (b 0) + D (b 1) + D (b 2) + D (b 3) = 0 := by
      have := congrArg D hs
      simpa [map_add] using this
    have he : D (D (b 0)) + D (D (b 1)) + D (D (b 2)) + D (D (b 3)) = 0 := by
      have := congrArg D hd
      simpa [map_add] using this
    have hx2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination hs
    have hd2Impl : D (b 2) = -(D (b 0) + D (b 1) + D (b 3)) := by linear_combination hd
    have he2Impl : D (D (b 2)) = -(D (D (b 0)) + D (D (b 1)) + D (D (b 3))) := by
      linear_combination he
    unfold adjoinEqA
    rw [d1, d0, t1, t0, l1, analyticAtInProof]
    constructor
    · field_simp
      rw [hNatDegreeStrictBound, hd2Impl, hx2]
      ring
    · field_simp
      rw [hNatDegreeStrictBound, he2Impl, hd2Impl, hx2]
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 := fun i => hb _
    obtain ⟨l2Impl, t2, d2⟩ := lamEqPow_4 D (b ∘ Equiv.swap (0 : Fin 4) 1) hs'
    have hEquivIdentity_18 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
    have padEtaleLam_2 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
    have padEtaleLam_3 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    rw [hEquivIdentity_18, padEtaleLam_2, padEtaleLam_3] at t2 d2
    rw [padEtaleLam_2, padEtaleLam_3] at l2Impl
    obtain ⟨r, hrd⟩ : ∃ r, r = D (b 0) * b 3 - b 0 * D (b 3) := ⟨_, rfl⟩
    rw [← hrd] at t2 d2 l2Impl
    have lamInProof_79 : 1 + tA D b = b 1 * r / (b 0 * q) := by
      rw [t0]
      field_simp
      rw [hrd, hNatDegreeStrictBound]
      ring
    have hr : r ≠ 0 := by
      intro h; apply h1t; rw [lamInProof_79, h, mul_zero, zero_div]
    unfold adjoinEqA
    rw [lamInProof_79, d2, d0, t2, t0, l2Impl, analyticAtInProof]
    constructor
    · field_simp
      subst hNatDegreeStrictBound hrd
      ring
    · field_simp
      subst hNatDegreeStrictBound hrd
      ring
  · intro h1t
    have hs' : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
    obtain ⟨expLeNorm, t3Impl, d3⟩ := lamEqPow_4 D (b ∘ Equiv.swap (2 : Fin 4) 3) hs'
    have hEquivIdentity_18 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have padEtaleLam_2 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    have padEtaleLam_3 : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
    rw [hEquivIdentity_18, padEtaleLam_2, padEtaleLam_3] at t3Impl d3
    rw [padEtaleLam_2, padEtaleLam_3] at expLeNorm
    obtain ⟨s, hsdImpl⟩ : ∃ s, s = D (b 1) * b 2 - b 1 * D (b 2) := ⟨_, rfl⟩
    rw [← hsdImpl] at t3Impl d3 expLeNorm
    have htBImpl : subringIdentity D (b 2 / b 3) / lam D b = -tA D (existsFrameFlat b) := by
      rw [t1, analyticAtInProof]
      unfold subringIdentity
      rw [powIdentity_891 D _ _ h3]
      field_simp
    have h1B : 1 - subringIdentity D (b 2 / b 3) / lam D b = b 3 * s / (b 2 * q) := by
      rw [htBImpl, t1]
      field_simp
      rw [hsdImpl, hNatDegreeStrictBound]
      ring
    have hs0 : s ≠ 0 := by
      intro h; apply h1t; rw [h1B, h, mul_zero, zero_div]
    unfold adjoinEqA
    rw [h1B, htBImpl, map_neg, d3, d1, d0, t3Impl, t1, t0, expLeNorm, analyticAtInProof]
    constructor
    · field_simp
    · field_simp
      subst hNatDegreeStrictBound hsdImpl
      ring
  · intro h01Impl
    have hU : D (b 1 / b 3) ≠ 0 := by
      intro h; apply hl; unfold lam subringIdentity; rw [h, zero_div]
    unfold nonnegativeMaxNonnegative jjImpl symbol normLeBoundedContinuousFunction lam subringIdentity
    field_simp
    ring

theorem addLeSub_5 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B ∧ N (x - y) ≤ B :=
  ⟨(hN x y).trans (max_le hx hy), by
    rw [sub_eq_add_neg]; exact (hN x (-y)).trans (max_le hx (by rwa [AbsoluteValue.map_neg]))⟩

theorem addIdentity_1180 {F : Type} [Field F] (m : F → F) (U s v0 v2 tA hLimValuation Y Y' : F)
    (hv0Impl : v0 = s - U) (hv2Impl : v2 = -(1 + s)) (hU : m U = 0) (hY : Y = m tA) (h0 : m 0 = 0)
    (hG : v2 * hLimValuation = v0 * tA + s) :
    U * Y - Y' - (1 + tA + hLimValuation) * m s - s * (Y + Y') =
      (1 + s) * (m hLimValuation - Y') +
        hLimValuation * (m 1 + (m (v2 + (1 + s)) - m v2 - m (1 + s)) + (m (1 + s) - m 1 - m s)) -
        (m (v2 * hLimValuation) - v2 * m hLimValuation - hLimValuation * m v2) - tA * (m (v0 + U) - m v0 - m U) +
        (m (v0 * tA) - v0 * m tA - tA * m v0) + (m (v0 * tA + s) - m (v0 * tA) - m s) := by
  have e1 : m (v2 * hLimValuation) = m (v0 * tA + s) := by rw [hG]
  have e2 : m (v0 + U) = m s := by rw [hv0Impl, sub_add_cancel]
  have e3Impl : m (v2 + (1 + s)) = 0 := by rw [hv2Impl, neg_add_cancel, h0]
  rw [e1, e2, e3Impl, hU, hY]
  subst hv0Impl hv2Impl
  ring

theorem pointSubmoduleLeMax_10 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ)
    (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0) (hn : ∀ i, N (u i) = N (u 3))
    (hl : lam D u ≠ 0) :
    N (u 1 / u 3 * pointSubmodule_2 D δ u 0 - pointSubmodule_2 D δ (existsFrameFlat u) 0 -
        (1 + tA D u + tA D (existsFrameFlat u)) * normLeBoundedContinuousFunction D δ (u 1 / u 3) ((u 0 + u 1) / u 3) -
        (u 0 + u 1) / u 3 * (pointSubmodule_2 D δ u 0 + pointSubmodule_2 D δ (existsFrameFlat u) 0)) ≤
      N 2 * max (max (N (tA D u)) (N (tA D (existsFrameFlat u))))
        (max (N ((u 0 + u 1) / u 3)) (N (D (tA D (existsFrameFlat u)) / lam D u))) := by
  obtain ⟨⟨hValueNonneg, hδ1, -⟩, hmul, haddImpl, hAddGt, hinv, -, -⟩ := maxSubringIdentity D N hN δ hδ
  obtain ⟨hC, -, -, -⟩ := equivIdentity_56 D δ u 0 hu hl
  have hPowBound_4 : 0 < N (u 3) := N.pos (hu 3)
  have hq : ∀ i, N (u i / u 3) = 1 := fun i => by
    rw [map_div₀, hn i, div_self hPowBound_4.ne']
  have hs1 : N ((u 0 + u 1) / u 3) ≤ 1 := by
    rw [map_div₀, div_le_one hPowBound_4]
    exact (hN _ _).trans (max_le (hn 0).le (hn 1).le)
  have h1s : N (1 + (u 0 + u 1) / u 3) ≤ 1 :=
    (hN _ _).trans (max_le (by rw [map_one]) hs1)
  have hU0Impl : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hsum : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hY' : pointSubmodule_2 D δ (existsFrameFlat u) 0 = normLeBoundedContinuousFunction D δ (u 1 / u 3)⁻¹ (tA D (existsFrameFlat u)) := by
    have a1 : existsFrameFlat u 1 = u 3 := rfl
    have a3 : existsFrameFlat u 3 = u 1 := rfl
    simp only [pointSubmodule_2, normLeBoundedContinuousFunction, lam, a1, a3, inv_div, zero_mul, add_zero]
  have key := addIdentity_1180 (normLeBoundedContinuousFunction D δ (u 1 / u 3)) (u 1 / u 3) ((u 0 + u 1) / u 3) (u 0 / u 3)
    (u 2 / u 3) (tA D u) (tA D (existsFrameFlat u)) (pointSubmodule_2 D δ u 0) (pointSubmodule_2 D δ (existsFrameFlat u) 0)
    (by rw [add_div]; ring)
    (by field_simp [hu 3]; linear_combination hsum)
    (hAddGt _ hU0Impl hl)
    (by simp only [pointSubmodule_2, normLeBoundedContinuousFunction, lam, zero_mul, add_zero])
    (by simp only [normLeBoundedContinuousFunction, hValueNonneg, map_zero, zero_div, mul_zero, sub_zero])
    (by rw [(hC hs).1]; field_simp [hu 2, hu 3])
  rw [key]
  set M := max (max (N (tA D u)) (N (tA D (existsFrameFlat u))))
    (max (N ((u 0 + u 1) / u 3)) (N (D (tA D (existsFrameFlat u)) / lam D u))) with hM
  have t0 : 0 ≤ N 2 := N.nonneg 2
  have hA : N (tA D u) ≤ M := le_max_left _ _ |>.trans (le_max_left _ _)
  have hA' : N (tA D (existsFrameFlat u)) ≤ M := le_max_right _ _ |>.trans (le_max_left _ _)
  have hS : N ((u 0 + u 1) / u 3) ≤ M := le_max_left _ _ |>.trans (le_max_right _ _)
  have hDD : N (D (tA D (existsFrameFlat u)) / lam D u) ≤ M := le_max_right _ _ |>.trans (le_max_right _ _)
  have hM0Impl : 0 ≤ M := (N.nonneg _).trans hA
  have T1 : N ((1 + (u 0 + u 1) / u 3) *
      (normLeBoundedContinuousFunction D δ (u 1 / u 3) (tA D (existsFrameFlat u)) - pointSubmodule_2 D δ (existsFrameFlat u) 0)) ≤ N 2 * M := by
    rw [map_mul, hY', AbsoluteValue.map_sub]
    have := hinv (u 1 / u 3) (tA D (existsFrameFlat u)) hU0Impl hl
    calc _ ≤ 1 * (N 2 * M) := by
          apply mul_le_mul h1s (this.trans (mul_le_mul_of_nonneg_left hDD t0))
            (N.nonneg _) zero_le_one
      _ = _ := one_mul _
  have hm1 : N (normLeBoundedContinuousFunction D δ (u 1 / u 3) 1) ≤ N 2 := by
    simp only [normLeBoundedContinuousFunction, Derivation.map_one_eq_zero, mul_zero, zero_div, sub_zero]
    exact hδ1
  have T2Impl : N (tA D (existsFrameFlat u) * (normLeBoundedContinuousFunction D δ (u 1 / u 3) 1 +
      (normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 2 / u 3 + (1 + (u 0 + u 1) / u 3)) -
        normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 2 / u 3) -
        normLeBoundedContinuousFunction D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3)) +
      (normLeBoundedContinuousFunction D δ (u 1 / u 3) (1 + (u 0 + u 1) / u 3) - normLeBoundedContinuousFunction D δ (u 1 / u 3) 1 -
        normLeBoundedContinuousFunction D δ (u 1 / u 3) ((u 0 + u 1) / u 3)))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA' ?_ (N.nonneg _) hM0Impl
    have e5 := (haddImpl (u 1 / u 3) (u 2 / u 3) (1 + (u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (hq 2).le h1s))
    have e6 := (haddImpl (u 1 / u 3) 1 ((u 0 + u 1) / u 3)).trans
      (mul_le_of_le_one_right t0 (max_le (map_one N).le hs1))
    exact (addLeSub_5 N hN (addLeSub_5 N hN hm1 e5).1 e6).1
  have SpanBoundArithmeticActionCondition : N (normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 2 / u 3 * tA D (existsFrameFlat u)) -
      u 2 / u 3 * normLeBoundedContinuousFunction D δ (u 1 / u 3) (tA D (existsFrameFlat u)) -
      tA D (existsFrameFlat u) * normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 2 / u 3)) ≤ N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 2, one_mul]; exact hA'
  have ArithmeticActionSpanBoundCondition : N (tA D u * (normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 0 / u 3 + u 1 / u 3) -
      normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 0 / u 3) - normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 1 / u 3))) ≤ N 2 * M := by
    rw [map_mul, mul_comm (N 2)]
    refine mul_le_mul hA ?_ (N.nonneg _) hM0Impl
    exact (haddImpl _ _ _).trans (mul_le_of_le_one_right t0 (max_le (hq 0).le (hq 1).le))
  have T5 : N (normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 0 / u 3 * tA D u) -
      u 0 / u 3 * normLeBoundedContinuousFunction D δ (u 1 / u 3) (tA D u) - tA D u * normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 0 / u 3)) ≤
      N 2 * M := by
    refine (hmul _ _ _).trans (mul_le_mul_of_nonneg_left ?_ t0)
    rw [hq 0, one_mul]; exact hA
  have PrimesSubCondition : N (normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 0 / u 3 * tA D u + (u 0 + u 1) / u 3) -
      normLeBoundedContinuousFunction D δ (u 1 / u 3) (u 0 / u 3 * tA D u) - normLeBoundedContinuousFunction D δ (u 1 / u 3) ((u 0 + u 1) / u 3)) ≤
      N 2 * M := by
    refine (haddImpl _ _ _).trans (mul_le_mul_of_nonneg_left (max_le ?_ hS) t0)
    rw [map_mul, hq 0, one_mul]; exact hA
  exact (addLeSub_5 N hN (addLeSub_5 N hN (addLeSub_5 N hN (addLeSub_5 N hN
    (addLeSub_5 N hN T1 T2Impl).1 SpanBoundArithmeticActionCondition).2 ArithmeticActionSpanBoundCondition).2 T5).1 PrimesSubCondition).1

theorem addLeB_4 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x + y) ≤ B :=
  (hN x y).trans (sup_le hx hy)

theorem subLeB_2 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {x y : F} {B : ℝ} (hx : N x ≤ B) (hy : N y ≤ B) : N (x - y) ≤ B := by
  rw [sub_eq_add_neg]
  exact addLeB_4 hN hx (by rwa [AbsoluteValue.map_neg])

theorem addEqOne_26 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {t : F} (ht : N t < 1) : N (1 + t) = 1 := by
  apply le_antisymm
  · exact (hN 1 t).trans (sup_le (by simp) ht.le)
  · by_contra h0
    have h := not_le.mp h0
    have h1 := hN (1 + t) (-t)
    simp only [add_neg_cancel_right, AbsoluteValue.map_neg, AbsoluteValue.map_one] at h1
    exact absurd h1 (not_le.mpr (max_lt h ht))

theorem subringIdentityIdentity_70 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) (isHomogeneousTotalDegree_4 : D h ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * (jjImpl D δ g h / subringIdentity D h) = δ g / g - δ h / h * (subringIdentity D g / subringIdentity D h) := by
  unfold jjImpl symbol subringIdentity
  field_simp

theorem oneMulAbsoluteValueLe {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : MaxCondition_41 N δ) : N (δ 1) ≤ N 2 := by
  have h := hδ.2.1 1 1
  simp only [one_mul, AbsoluteValue.map_one, mul_one] at h
  rwa [sub_self, zero_sub, AbsoluteValue.map_neg] at h

theorem addLeMul_54 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : MaxCondition_41 N δ) (g : F) : N (δ (-g) + δ g) ≤ N 2 * N g := by
  have h0 : δ 0 = 0 := by
    have h := hδ.1 0 0
    simp only [add_zero, AbsoluteValue.map_zero, max_self, mul_zero] at h
    have h' : δ 0 - δ 0 - δ 0 = 0 := (AbsoluteValue.nonpos_iff N).mp h
    linear_combination -h'
  have h := hδ.1 g (-g)
  rw [add_neg_cancel, h0, AbsoluteValue.map_neg, max_self] at h
  calc N (δ (-g) + δ g) = N (0 - δ g - δ (-g)) := by
        rw [← AbsoluteValue.map_neg]; congr 1; ring
    _ ≤ N 2 * N g := h

theorem mulBoundInProof_501 {F : Type} [Field F] {N : AbsoluteValue F ℝ} {δ : F → F}
    (hδ : MaxCondition_41 N δ) {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) :
    N (δ (g * h) / (g * h) - δ g / g - δ h / h) ≤ N 2 := by
  have e : δ (g * h) / (g * h) - δ g / g - δ h / h =
      (δ (g * h) - g * δ h - h * δ g) / (g * h) := by
    field_simp
    ring
  rw [e, map_div₀, map_mul, div_le_iff₀ (mul_pos (N.pos hg) (N.pos hh))]
  exact hδ.2.1 g h

theorem addBound_640 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : MaxCondition_41 N δ) {g : F} (hg : g ≠ 0) :
    N (δ g⁻¹ / g⁻¹ + δ g / g) ≤ N 2 := by
  have h := hδ.2.1 g g⁻¹
  rw [mul_inv_cancel₀ hg, map_inv₀, mul_inv_cancel₀ ((N.pos hg).ne'), mul_one] at h
  have e : δ g⁻¹ / g⁻¹ + δ g / g = δ 1 - (δ 1 - g * δ g⁻¹ - g⁻¹ * δ g) := by
    field_simp
    ring
  rw [e]
  exact subLeB_2 hN (oneMulAbsoluteValueLe hδ) h

theorem powLeMul_73 {F : Type} [Field F] {N : AbsoluteValue F ℝ} (hN : IsNonarchimedean N)
    {δ : F → F} (hδ : MaxCondition_41 N δ) {t : F} (ht : N t < 1) :
    N (δ (-t / (1 + t)) + δ t / (1 + t) ^ 2) ≤ N 2 * N t := by
  have hs := addEqOne_26 hN ht
  have hs0 : (1 + t) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have hi : N (1 + t)⁻¹ = 1 := by rw [map_inv₀, hs, inv_one]
  have ht0Impl : 0 ≤ N t := N.nonneg t
  have ht1Impl : N t ≤ 1 := ht.le
  have E1Impl := hδ.2.1 (-t) (1 + t)⁻¹
  rw [AbsoluteValue.map_neg, hi, mul_one] at E1Impl
  have E2 := addLeMul_54 hδ t
  have E3 := addBound_640 hN hδ hs0
  have SubPairwiseCondition := hδ.1 1 t
  rw [AbsoluteValue.map_one, max_eq_left ht1Impl, mul_one] at SubPairwiseCondition
  have FullCondition := oneMulAbsoluteValueLe hδ
  have key : δ (-t / (1 + t)) + δ t / (1 + t) ^ 2 =
      (δ (-t * (1 + t)⁻¹) - -t * δ (1 + t)⁻¹ - (1 + t)⁻¹ * δ (-t)) +
      (1 + t)⁻¹ * (δ (-t) + δ t) -
      t * (1 + t)⁻¹ * (δ (1 + t)⁻¹ / (1 + t)⁻¹ + δ (1 + t) / (1 + t)) +
      t * (1 + t)⁻¹ ^ 2 * ((δ (1 + t) - δ 1 - δ t) + δ 1) := by
    rw [div_eq_mul_inv (-t)]
    generalize δ (-t * (1 + t)⁻¹) = A
    generalize δ (1 + t)⁻¹ = C
    generalize δ (-t) = B
    generalize δ (1 + t) = S
    generalize δ t = T
    generalize δ 1 = O
    field_simp
    ring
  rw [key]
  refine addLeB_4 hN (subLeB_2 hN (addLeB_4 hN E1Impl ?_) ?_) ?_
  · rw [map_mul, hi, one_mul]
    exact E2
  · rw [map_mul, map_mul, hi, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left E3 ht0Impl
  · rw [map_mul, map_mul, map_pow, hi, one_pow, mul_one, mul_comm (N 2)]
    exact mul_le_mul_of_nonneg_left (addLeB_4 hN SubPairwiseCondition FullCondition) ht0Impl

theorem pointSubmoduleLeMax_8 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ)
    (b : Fin 4 → F) (c c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (ht : N (tA D b) < 1)
    (hc : N c' ≤ 1) (h2 : 0 < N 2) :
    N (pointSubmodule_2 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' +
        (pointSubmodule_2 D δ b c - 2 * mvPolynomialInProof_56 D δ b * (D (tA D b) / (lam D b * (1 + tA D b)) + (c + c') * tA D b)) /
          (1 + tA D b) ^ 2) ≤
      N 2 * max (N (tA D b)) (N (adjoinEqA D (b ∘ Equiv.swap (0 : Fin 4) 1) c')) := by
  have h2' : (2 : F) ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at h2
    exact lt_irrefl _ h2
  have hb0Impl := hb 0
  have hb1 := hb 1
  have coeffInProof_53 := hb 3
  have hs := addEqOne_26 hN ht
  have hs0 : 1 + tA D b ≠ 0 := by
    intro h
    rw [h, AbsoluteValue.map_zero] at hs
    exact zero_ne_one hs
  have algebraMapInProof_146 : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 = b 1 := by simp
  have hσ1 : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 := by simp
  have hEqInProof_48 : (b ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 3 := by
    simp [Equiv.swap_apply_of_ne_of_ne (show (3 : Fin 4) ≠ 0 by decide)
      (show (3 : Fin 4) ≠ 1 by decide)]
  have ha0 : b 0 / b 1 ≠ 0 := div_ne_zero hb0Impl hb1
  have hU0Impl : b 1 / b 3 ≠ 0 := div_ne_zero hb1 coeffInProof_53
  have hA : (b ∘ Equiv.swap (0 : Fin 4) 1) 0 / (b ∘ Equiv.swap (0 : Fin 4) 1) 1 =
      (b 0 / b 1)⁻¹ := by rw [algebraMapInProof_146, hσ1, inv_div]
  have hU : (b ∘ Equiv.swap (0 : Fin 4) 1) 1 / (b ∘ Equiv.swap (0 : Fin 4) 1) 3 =
      b 0 / b 1 * (b 1 / b 3) := by
    rw [hσ1, hEqInProof_48]
    field_simp
  have hDU : D (b 1 / b 3) ≠ 0 := by
    intro h
    apply hl
    show D (b 1 / b 3) / (b 1 / b 3) = 0
    rw [h, zero_div]
  have hlam : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = lam D b * (1 + tA D b) := by
    show subringIdentity D (_ / _) = subringIdentity D (b 1 / b 3) * (1 + subringIdentity D (b 0 / b 1) / subringIdentity D (b 1 / b 3))
    rw [hU]
    unfold subringIdentity
    rw [Derivation.leibniz]
    simp only [smul_eq_mul]
    field_simp
  have hl' : lam D (b ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
    rw [hlam]
    exact mul_ne_zero hl hs0
  have hMulDistinct_16 : D (b 0 / b 1 * (b 1 / b 3)) ≠ 0 := by
    intro h
    apply hl'
    show D (_ / _) / (_ / _) = 0
    rw [hU, h, zero_div]
  have hSubringIdentityIdentity_4 : subringIdentity D (b 0 / b 1)⁻¹ = -subringIdentity D (b 0 / b 1) := by
    unfold subringIdentity
    rw [Derivation.leibniz_inv, smul_eq_mul]
    field_simp
  have htA : tA D (b ∘ Equiv.swap (0 : Fin 4) 1) = -tA D b / (1 + tA D b) := by
    show subringIdentity D (_ / _) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = _
    rw [hA, hSubringIdentityIdentity_4, hlam]
    show -subringIdentity D (b 0 / b 1) / (lam D b * (1 + tA D b)) =
      -(subringIdentity D (b 0 / b 1) / lam D b) / (1 + tA D b)
    rw [neg_div, neg_div, div_div]
  have hEquivEqPow : D (tA D (b ∘ Equiv.swap (0 : Fin 4) 1)) = -D (tA D b) / (1 + tA D b) ^ 2 := by
    rw [htA, Derivation.leibniz_div]
    simp only [smul_eq_mul, map_neg, map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp
    ring
  have hMvPolynomialEqMul_2 : 2 * mvPolynomialInProof_56 D δ b = δ (b 0 / b 1) / (b 0 / b 1) - δ (b 1 / b 3) / (b 1 / b 3) * tA D b :=
    subringIdentityIdentity_70 D δ _ _ ha0 hU0Impl hDU h2'
  have hMvPolynomialIdentity_129 : 2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) = δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ -
      δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
        tA D (b ∘ Equiv.swap (0 : Fin 4) 1) := by
    show 2 * (jjImpl D δ (_ / _) (_ / _) / subringIdentity D (_ / _)) = _ - _ * (subringIdentity D (_ / _) / subringIdentity D (_ / _))
    rw [hA, hU]
    exact subringIdentityIdentity_70 D δ _ _ (inv_ne_zero ha0) (mul_ne_zero ha0 hU0Impl) hMulDistinct_16 h2'
  have hyc : pointSubmodule_2 D δ b c = δ (tA D b) - δ (b 1 / b 3) / (b 1 / b 3) * D (tA D b) / lam D b +
      c * tA D b * (2 * mvPolynomialInProof_56 D δ b) := by
    unfold pointSubmodule_2
    ring
  have hPointSubmoduleIdentity : pointSubmodule_2 D δ (b ∘ Equiv.swap (0 : Fin 4) 1) c' =
      δ (tA D (b ∘ Equiv.swap (0 : Fin 4) 1)) -
        δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) *
          (D (tA D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1)) +
      c' * tA D (b ∘ Equiv.swap (0 : Fin 4) 1) * (2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (0 : Fin 4) 1)) := by
    unfold pointSubmodule_2
    rw [hU]
    ring
  have hzcImpl : adjoinEqA D (b ∘ Equiv.swap (0 : Fin 4) 1) c' = tA D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      D (tA D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) +
      c' * tA D (b ∘ Equiv.swap (0 : Fin 4) 1) ^ 2 := rfl
  have hX : D (tA D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) =
      -D (tA D b) / (1 + tA D b) ^ 2 / (lam D b * (1 + tA D b)) := by rw [hEquivEqPow, hlam]
  have e1 := powLeMul_73 hN hδ ht
  have e2 := mulBoundInProof_501 hδ ha0 hU0Impl
  have e3Impl := addBound_640 hN hδ ha0
  rw [hPointSubmoduleIdentity, hyc, hMvPolynomialIdentity_129, hMvPolynomialEqMul_2, hzcImpl]
  generalize D (tA D (b ∘ Equiv.swap (0 : Fin 4) 1)) / lam D (b ∘ Equiv.swap (0 : Fin 4) 1) = X
    at hX ⊢
  rw [htA]
  generalize δ (-tA D b / (1 + tA D b)) = hApplyIteIdentity at e1 ⊢
  generalize δ (b 0 / b 1 * (b 1 / b 3)) / (b 0 / b 1 * (b 1 / b 3)) = P at e2 ⊢
  generalize δ (b 0 / b 1)⁻¹ / (b 0 / b 1)⁻¹ = Q at e3Impl ⊢
  generalize δ (b 0 / b 1) / (b 0 / b 1) = α at e2 e3Impl ⊢
  generalize δ (b 1 / b 3) / (b 1 / b 3) = β at e2 ⊢
  generalize δ (tA D b) = dt at e1 ⊢
  generalize D (tA D b) = d at hX ⊢
  generalize lam D b = l at hl hX ⊢
  generalize tA D b = t at ht hs hs0 hX e1 ⊢
  subst hX
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have ht0Impl : 0 ≤ N t := N.nonneg t
  have hc0 : 0 ≤ N c' := N.nonneg c'
  have hT : N (-t / (1 + t)) = N t := by rw [map_div₀, AbsoluteValue.map_neg, hs, div_one]
  have key : -t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2 -
      (-t / (1 + t)) - c' * (-t / (1 + t)) ^ 2 = -d / (1 + t) ^ 2 / (l * (1 + t)) := by ring
  have eqnsInProof_3 : N (-d / (1 + t) ^ 2 / (l * (1 + t))) ≤
      max (N t)
        (N (-t / (1 + t) + -d / (1 + t) ^ 2 / (l * (1 + t)) + c' * (-t / (1 + t)) ^ 2)) := by
    conv_lhs => rw [← key]
    refine subLeB_2 hN (subLeB_2 hN (le_max_right _ _) ?_) ?_
    · rw [hT]
      exact le_max_left _ _
    · rw [map_mul, map_pow, hT]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith [mul_le_mul hc ((pow_le_one₀ ht0Impl ht.le : N t ^ 2 ≤ 1)) (sq_nonneg (N t))
          zero_le_one,
        mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) ht0Impl]
  calc _ = N ((hApplyIteIdentity + dt / (1 + t) ^ 2) - (P - α - β) * (-d / (1 + t) ^ 2 / (l * (1 + t))) +
        c' * (-t / (1 + t)) * ((Q + α) - (P - α - β) * (-t / (1 + t)))) := by
        congr 1
        field_simp
        ring
    _ ≤ _ := by
      refine addLeB_4 hN (subLeB_2 hN ?_ ?_) ?_
      · exact e1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hN2)
      · rw [map_mul]
        exact mul_le_mul e2 eqnsInProof_3 (N.nonneg _) hN2
      · rw [map_mul, map_mul, hT]
        have h3 : N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ N 2 := by
          refine subLeB_2 hN e3Impl ?_
          rw [map_mul, hT]
          nlinarith [mul_le_mul_of_nonneg_left (ht.le : N t ≤ 1) (N.nonneg (P - α - β))]
        calc N c' * N t * N (Q + α - (P - α - β) * (-t / (1 + t))) ≤ 1 * N t * N 2 := by
              apply mul_le_mul (mul_le_mul_of_nonneg_right hc ht0Impl) h3 (N.nonneg _)
              positivity
          _ ≤ _ := by
              rw [one_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left (le_max_left _ _) hN2

theorem subLeMax_46 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x y : F) : N (x - y) ≤ max (N x) (N y) := by
  have h := hN x (-y)
  rwa [← sub_eq_add_neg, N.map_neg] at h

theorem subEqPow_11 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : MaxCondition_41 N δ) (s : F) (hs : N s < 1) :
    N (1 - s) = 1 ∧ N (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) ≤ N 2 := by
  obtain ⟨haddImpl, hmul, -⟩ := hδ
  have h1 : N (1 : F) = 1 := N.map_one
  have hr : N (1 - s) = 1 := by
    have := IsNonarchimedean.add_eq_left_of_lt (f := N) (a := -s) (b := 1)
      (fun a => N.map_neg a) (by rw [N.map_neg, h1]; exact hs) hN
    rwa [← sub_eq_add_neg, h1] at this
  refine ⟨hr, ?_⟩
  have hr0 : (1 - s : F) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr; exact zero_ne_one hr
  have hN2 : 0 ≤ N 2 := N.nonneg 2
  have hd0Impl : δ 0 = 0 := by
    have := haddImpl 0 0
    simp only [add_zero, sub_self, zero_sub, N.map_neg, N.map_zero, max_self, mul_zero] at this
    exact (N.eq_zero).1 (le_antisymm this (N.nonneg _))
  have hd1Impl : N (δ 1) ≤ N 2 := by
    have := hmul 1 1
    simp only [one_mul, mul_one, h1, sub_self, zero_sub, N.map_neg] at this
    exact this
  have hneg : N (δ (-s) + δ s) ≤ N 2 := by
    have := haddImpl s (-s)
    rw [add_neg_cancel, hd0Impl, N.map_neg, max_self] at this
    have e : δ (-s) + δ s = -(0 - δ s - δ (-s)) := by ring
    rw [e, N.map_neg]
    exact this.trans (mul_le_of_le_one_right hN2 hs.le)
  have hsub : N (δ (1 - s) + δ s) ≤ N 2 := by
    have := haddImpl 1 (-s)
    rw [← sub_eq_add_neg, N.map_neg, h1, max_eq_left hs.le, mul_one] at this
    have e : δ (1 - s) + δ s = (δ (1 - s) - δ 1 - δ (-s)) + δ 1 + (δ (-s) + δ s) := by ring
    rw [e]
    exact (hN _ _).trans (max_le ((hN _ _).trans (max_le this hd1Impl)) hneg)
  have algebraMapInProof_148 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hρr : (1 - s)⁻¹ * (1 - s) = 1 := inv_mul_cancel₀ hr0
  have hExpIdentity_2 := hmul (1 - s)⁻¹ (1 - s)
  rw [hρr, algebraMapInProof_148, hr, mul_one, mul_one] at hExpIdentity_2
  have e : δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s = (1 - s)⁻¹ * (δ 1 -
      (δ 1 - (1 - s)⁻¹ * δ (1 - s) - (1 - s) * δ (1 - s)⁻¹) - (1 - s)⁻¹ * (δ (1 - s) + δ s)) := by
    linear_combination (-δ (1 - s)⁻¹) * hρr
  rw [e, N.map_mul, algebraMapInProof_148, one_mul]
  refine (subLeMax_46 N hN _ _).trans (max_le ((subLeMax_46 N hN _ _).trans
    (max_le hd1Impl hExpIdentity_2)) ?_)
  rw [N.map_mul, algebraMapInProof_148, one_mul]; exact hsub

theorem powLeMul_61 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (δ : F → F) (hδ : MaxCondition_41 N δ) (T s : F) (hs : N s < 1) :
    N (δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2) ≤ N 2 * N T := by
  obtain ⟨hr, hρ⟩ := subEqPow_11 N hN δ hδ s hs
  have algebraMapInProof_148 : N (1 - s)⁻¹ = 1 := by rw [map_inv₀, hr, inv_one]
  have hm := hδ.2.1 T (1 - s)⁻¹
  rw [algebraMapInProof_148, mul_one] at hm
  have e : δ (T / (1 - s)) - δ T / (1 - s) - T * δ s / (1 - s) ^ 2 =
      (δ (T * (1 - s)⁻¹) - T * δ (1 - s)⁻¹ - (1 - s)⁻¹ * δ T) +
        T * (δ (1 - s)⁻¹ - ((1 - s)⁻¹) ^ 2 * δ s) := by
    rw [div_eq_mul_inv T]
    generalize 1 - s = r
    ring
  rw [e]
  refine (hN _ _).trans (max_le hm ?_)
  rw [N.map_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right hρ (N.nonneg _)

theorem pointSubmoduleEqMul_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (c : F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    pointSubmodule_2 D δ u c = δ (tA D u) - δ (u 1 / u 3) / (u 1 / u 3) * (adjoinEqA D u c - tA D u) +
      c * tA D u * (δ (u 0 / u 1) / (u 0 / u 1)) := by
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hA : u 0 / u 1 ≠ 0 := div_ne_zero (hu 0) (hu 1)
  have hU : u 1 / u 3 ≠ 0 := div_ne_zero (hu 1) (hu 3)
  have hL : D (u 1 / u 3) / (u 1 / u 3) ≠ 0 := hl
  have hDU : D (u 1 / u 3) ≠ 0 := fun h => hL (by rw [h, zero_div])
  have hj : c * tA D u * 2 * mvPolynomialInProof_56 D δ u = c * tA D u * (δ (u 0 / u 1) / (u 0 / u 1)) -
      δ (u 1 / u 3) / (u 1 / u 3) * (c * tA D u ^ 2) := by
    simp only [mvPolynomialInProof_56, jjImpl, symbol, tA, lam, subringIdentity]
    field_simp
  simp only [pointSubmodule_2, adjoinEqA]
  rw [hj]
  ring

theorem pointSubmoduleLeMax_5 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ)
    (b : Fin 4 → F) (c' : F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0)
    (ht : N (subringIdentity D (b 2 / b 3) / lam D b) < 1) (hc : N c' ≤ 1) (h2 : (2 : F) ≠ 0) :
    N (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' - pointSubmodule_2 D δ b c' / (1 - subringIdentity D (b 2 / b 3) / lam D b) -
        tA D b * normLeBoundedContinuousFunction D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b) /
          (1 - subringIdentity D (b 2 / b 3) / lam D b) ^ 2 -
        normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      N 2 * max (N (tA D b)) (N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
  have hB0 := hb 0; have hB1 := hb 1; have hB2 := hb 2; have frameInProof_3 := hb 3
  have s0 : (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 := by simp [Equiv.swap_apply_def]
  have s1 : (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 := by simp [Equiv.swap_apply_def]
  have s3Impl : (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by simp
  obtain ⟨hr1, -⟩ := subEqPow_11 N hN δ hδ _ ht
  have hr0 : (1 - subringIdentity D (b 2 / b 3) / lam D b) ≠ 0 := by
    intro h; rw [h, N.map_zero] at hr1; exact zero_ne_one hr1
  obtain ⟨hT2Impl, hZ2⟩ := (equivIdentity_56 D δ b c' hb hl).2.2.1 hr0
  have hbs : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have hSizeNonneg : b 1 / b 3 = b 1 / b 2 * (b 2 / b 3) := by field_simp
  have hLamIdentity_33 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - subringIdentity D (b 2 / b 3) / lam D b) := by
    have hDU : D (b 1 / b 3) = b 1 / b 2 * D (b 2 / b 3) + b 2 / b 3 * D (b 1 / b 2) := by
      rw [hSizeNonneg, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [show lam D b * (1 - subringIdentity D (b 2 / b 3) / lam D b) = lam D b - subringIdentity D (b 2 / b 3) by
      field_simp]
    simp only [lam, subringIdentity, s1, s3Impl]
    rw [hDU, hSizeNonneg]
    field_simp
    ring
  have hLogBound_44 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by
    rw [hLamIdentity_33]; exact mul_ne_zero hl hr0
  have hSwapApplyDef_11 := pointSubmoduleEqMul_2 D δ _ c' hbs hLogBound_44 h2
  rw [s0, s1, s3Impl] at hSwapApplyDef_11
  have hyc := pointSubmoduleEqMul_2 D δ b c' hb hl h2
  have hε : N (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
      δ (b 2 / b 3) / (b 2 / b 3)) ≤ N 2 := by
    have hU2Impl : b 1 / b 2 ≠ 0 := div_ne_zero hB1 hB2
    have hvImpl : b 2 / b 3 ≠ 0 := div_ne_zero hB2 frameInProof_3
    have hU : b 1 / b 3 ≠ 0 := div_ne_zero hB1 frameInProof_3
    have hm := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
    rw [← hSizeNonneg, ← N.map_mul, ← hSizeNonneg] at hm
    have e : δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3) = -((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) -
          b 2 / b 3 * δ (b 1 / b 2)) / (b 1 / b 3)) := by
      rw [hSizeNonneg]; field_simp; ring
    rw [e, N.map_neg, map_div₀, div_le_iff₀ (N.pos hU)]
    exact hm
  have hE := powLeMul_61 N hN δ hδ (tA D b) _ ht
  have hZT : N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      tA D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) ≤
      max (N (tA D b)) (N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
    refine (subLeMax_46 N hN _ _).trans ?_
    rw [map_div₀, hr1, div_one]; exact le_of_eq (max_comm _ _)
  have hDv : D (b 2 / b 3) = subringIdentity D (b 2 / b 3) / lam D b * lam D b * (b 2 / b 3) := by
    simp only [subringIdentity]; field_simp
  have key : pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c' -
      pointSubmodule_2 D δ b c' / (1 - subringIdentity D (b 2 / b 3) / lam D b) -
      tA D b * normLeBoundedContinuousFunction D δ (b 1 / b 3) (subringIdentity D (b 2 / b 3) / lam D b) /
        (1 - subringIdentity D (b 2 / b 3) / lam D b) ^ 2 -
      normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
        (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) =
      (δ (tA D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) -
        δ (tA D b) / (1 - subringIdentity D (b 2 / b 3) / lam D b) -
        tA D b * δ (subringIdentity D (b 2 / b 3) / lam D b) / (1 - subringIdentity D (b 2 / b 3) / lam D b) ^ 2) -
      (δ (b 1 / b 2) / (b 1 / b 2) - δ (b 1 / b 3) / (b 1 / b 3) +
        δ (b 2 / b 3) / (b 2 / b 3)) *
        (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c' - tA D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) := by
    rw [hSwapApplyDef_11, hyc, hT2Impl, hZ2]
    simp only [normLeBoundedContinuousFunction]
    rw [show subringIdentity D (b 1 / b 3) = lam D b from rfl, hDv]
    generalize δ (tA D b / (1 - subringIdentity D (b 2 / b 3) / lam D b)) = subringIdentityLam
    generalize δ (subringIdentity D (b 2 / b 3) / lam D b) = subringIdentityLam_2
    generalize D (subringIdentity D (b 2 / b 3) / lam D b) = subringIdentityLam_3
    generalize δ (b 1 / b 2) = derivationMatrixGt
    generalize δ (b 1 / b 3) = hWittVectorEqBy
    generalize δ (b 2 / b 3) = hWittVectorEqBy_2
    generalize δ (b 0 / b 1) = hMvPolynomialNeZero
    generalize δ (tA D b) = natDegreeLeIffCoeffEqZeroCoeffEq
    generalize adjoinEqA D b c' = ZcImpl at *
    generalize tA D b = T at *
    generalize subringIdentity D (b 2 / b 3) / lam D b = tB at *
    generalize lam D b = L at *
    field_simp
    ring
  rw [key]
  calc _ ≤ max (N _) (N _) := subLeMax_46 N hN _ _
    _ ≤ N 2 * max (N (tA D b)) (N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c')) := by
      rw [N.map_mul]; apply max_le
      · exact hE.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (N.nonneg _))
      · exact mul_le_mul hε hZT (N.nonneg _) (N.nonneg _)

theorem xLeMul_11 (x t θ : ℝ) (ht : 0 ≤ t) (hθ : 0 ≤ θ)
    (h : x ^ 7 ≤ max (t ^ 7 * (θ ^ 2) ^ 4) ((θ ^ 2) ^ 7)) : x ≤ zilberPinkHeightsIdentity t θ * θ := by
  have hr : (θ ^ (1 / 7 : ℝ)) ^ 7 = θ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hθ]; norm_num
  have hr0 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ _
  have hk1Impl : t * θ ^ (1 / 7 : ℝ) ≤ zilberPinkHeightsIdentity t θ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk2Impl : θ ≤ zilberPinkHeightsIdentity t θ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk0Impl : 0 ≤ zilberPinkHeightsIdentity t θ := le_trans hθ hk2Impl
  refine le_of_pow_le_pow_left₀ (n := 7) (by norm_num) (mul_nonneg hk0Impl hθ) (le_trans h ?_)
  refine max_le ?_ ?_
  · calc t ^ 7 * (θ ^ 2) ^ 4 = (t * θ ^ (1 / 7 : ℝ) * θ) ^ 7 := by
          rw [mul_pow, mul_pow, hr]; ring
      _ ≤ (zilberPinkHeightsIdentity t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht hr0) hθ)
          (mul_le_mul_of_nonneg_right hk1Impl hθ) 7
  · calc (θ ^ 2) ^ 7 = (θ * θ) ^ 7 := by ring
      _ ≤ (zilberPinkHeightsIdentity t θ * θ) ^ 7 := pow_le_pow_left₀ (mul_nonneg hθ hθ)
          (mul_le_mul_of_nonneg_right hk2Impl hθ) 7

theorem powLeMax_29 (a m T P Q : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1) (hm0 : 0 < m) (hm : m ≤ 1)
    (hT : 0 ≤ T) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h : a * T ^ 7 ≤ max (P / m ^ 3) Q) :
    (a * m ^ 2) ^ 7 * T ^ 28 ≤ max P Q ^ 4 := by
  have hCastNeZeroDistinct : 0 ≤ m := hm0.le
  have haTImpl : 0 ≤ a * T ^ 7 := mul_nonneg ha0 (pow_nonneg hT 7)
  have h1 : ∀ k : ℕ, a ^ 3 * m ^ k ≤ 1 := fun k =>
    (mul_le_mul (pow_le_one₀ ha0 ha) (pow_le_one₀ hCastNeZeroDistinct hm) (pow_nonneg hCastNeZeroDistinct _)
      zero_le_one).trans_eq (one_mul 1)
  rcases le_total (P / m ^ 3) Q with hc | hc
  · rw [max_eq_right hc] at h
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7) ^ 4 * (a ^ 3 * m ^ 14) := by ring
      _ ≤ Q ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ haTImpl h 4) (h1 14) (by positivity)
          (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hQ (le_max_right _ _) 4
  · rw [max_eq_left hc] at h
    have h' : a * T ^ 7 * m ^ 3 ≤ P := by
      have := mul_le_mul_of_nonneg_right h (pow_nonneg hCastNeZeroDistinct 3)
      rwa [div_mul_cancel₀ _ (pow_ne_zero 3 hm0.ne')] at this
    calc (a * m ^ 2) ^ 7 * T ^ 28 = (a * T ^ 7 * m ^ 3) ^ 4 * (a ^ 3 * m ^ 2) := by ring
      _ ≤ P ^ 4 * 1 := mul_le_mul (pow_le_pow_left₀ (by positivity) h' 4) (h1 2)
          (by positivity) (by positivity)
      _ ≤ max P Q ^ 4 := by rw [mul_one]; exact pow_le_pow_left₀ hP (le_max_left _ _) 4

theorem addStrictBound_31 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (b : Fin 4 → F) (Θ : Γ) (hb : ∀ i, b i ≠ 0)
    (hb01 : b 0 + b 1 ≠ 0) (hl : lam D b ≠ 0) (h2 : w 2 < 1) (hΘ : Θ ≠ 0) (hTBound_3 : Θ < 1)
    (memComplSingletonIff : (2 : F) ≠ 0) (hs : w (b 0) ≤ w (b 1)) (h3 : w (b 3) = maxCoordinateValuation w b) (hH : SubDegLowFlagData D w δ b Θ)
    (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0) :
    Real.sqrt (logHeightLeFinrank_2 Θ) ^ 2 ≤ logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3)) ∧
    logHeightLeFinrank_2 (w ((b 0 + b 1) / b 3)) ≤ zilberPinkHeightsIdentity (logHeightLeFinrank_2 (w 2)) (Real.sqrt (logHeightLeFinrank_2 Θ)) * Real.sqrt (logHeightLeFinrank_2 Θ) ∧
    wt w b * logHeightLeFinrank_2 (w (tA D b)) ≤ zilberPinkHeightsIdentity (logHeightLeFinrank_2 (w 2)) (Real.sqrt (logHeightLeFinrank_2 Θ)) * Real.sqrt (logHeightLeFinrank_2 Θ) ∧
    logHeightLeFinrank_2 (w (b 0 / b 1)) ^ 2 * logHeightLeFinrank_2 (w (mvPolynomialInProof_56 D δ b)) ^ 14 ≤ max (logHeightLeFinrank_2 (w 2) ^ 7) (logHeightLeFinrank_2 (w (b 0 / b 1)) ^ 2) ∧
    (logHeightLeFinrank_2 (w (b 0)) = logHeightLeFinrank_2 (w (b 1)) → logHeightLeFinrank_2 (w (tA D b)) < 1) ∧
    (logHeightLeFinrank_2 (w (b 0 + b 1)) < logHeightLeFinrank_2 (w (b 1)) →
      logHeightLeFinrank_2 (w (normLeBoundedContinuousFunction D δ (b 1 / b 3) ((b 0 + b 1) / b 3))) =
        logHeightLeFinrank_2 (w 2) * Real.sqrt (logHeightLeFinrank_2 Θ) * Real.sqrt (logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3)))) := by
  obtain ⟨hmul, hdivImpl, hpowImpl, hnn, hz, hmono, hlt, hmax, -, subgroupZMod_3, -, -, -, hnA, -⟩ := aNeZero_9
  obtain ⟨H1, H2, H3Impl, CharZeroIsAlgClosedCondition_2, PolynomialIsAlgebraicCondition⟩ := hH h3
  have hw : ∀ x : F, x ≠ 0 → 0 < logHeightLeFinrank_2 (w x) := fun x hx =>
    lt_of_le_of_ne (hnn _) (fun h => ((Valuation.ne_zero_iff w).2 hx) ((hz _).1 h.symm))
  have hOneLeSz : logHeightLeFinrank_2 1 = 1 := by simpa using hpowImpl 1 0
  have hPowEqHc : 0 < logHeightLeFinrank_2 Θ := lt_of_le_of_ne (hnn _) (fun h => hΘ ((hz _).1 h.symm))
  have hIsNonarchimedeanBound : Real.sqrt (logHeightLeFinrank_2 Θ) ^ 2 = logHeightLeFinrank_2 Θ := Real.sq_sqrt (hnn _)
  have hValuePos_26 : 0 ≤ Real.sqrt (logHeightLeFinrank_2 Θ) := Real.sqrt_nonneg _
  have ht0Impl : 0 ≤ logHeightLeFinrank_2 (w 2) := hnn _
  have ht1Impl : logHeightLeFinrank_2 (w 2) ≤ 1 := hOneLeSz ▸ hmono _ _ h2.le
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := by simp [primrecSucc]; rfl
  have hOneStrictBound_2 : logHeightLeFinrank_2 Θ < 1 := by
    by_contra hc
    have h1 : (1 : Γ) ≤ Θ :=
      subgroupZMod_3 1 Θ one_ne_zero hΘ (by rw [hPrimrecSuccEqZero_11, hPrimrecSuccIdentity_4]) (by rw [hOneLeSz]; exact not_lt.1 hc)
    exact absurd (lt_of_le_of_lt h1 hTBound_3) (lt_irrefl _)
  have hA := hw _ (hb 0)
  have hB := hw _ (hb 1)
  have hC := hw _ (hb 3)
  have hAB : logHeightLeFinrank_2 (w (b 0)) ≤ logHeightLeFinrank_2 (w (b 1)) := hmono _ _ hs
  have hBC : logHeightLeFinrank_2 (w (b 1)) ≤ logHeightLeFinrank_2 (w (b 3)) := hmono _ _ (h3 ▸ (hnA F w b).2 1)
  have hm : logHeightLeFinrank_2 (w (b 1 / b 3)) = logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3)) := by rw [map_div₀, hdivImpl]
  have hG1Impl : logHeightLeFinrank_2 Θ ≤ logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3)) := by rw [← hm]; exact hmono _ _ H1
  have hm0 : 0 < logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3)) := div_pos hB hC
  have hm1 : logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3)) ≤ 1 := (div_le_one hC).2 hBC
  have ha0 : 0 ≤ logHeightLeFinrank_2 (w (b 0)) / logHeightLeFinrank_2 (w (b 1)) := (div_pos hA hB).le
  have ha1Impl : logHeightLeFinrank_2 (w (b 0)) / logHeightLeFinrank_2 (w (b 1)) ≤ 1 := (div_le_one hB).2 hAB
  have hHmonoIdentity_15 := hmono _ _ H3Impl
  simp only [map_mul, map_div₀, map_pow, hmul, hdivImpl, hpowImpl, hmax] at hHmonoIdentity_15
  have hT0Impl : 0 ≤ logHeightLeFinrank_2 (w (tA D b)) := hnn _
  refine ⟨by rw [hIsNonarchimedeanBound]; exact hG1Impl, ?_, ?_, ?_, ?_, ?_⟩
  · have hHmonoIdentity_12 := hmono _ _ H2
    simp only [hmul, hpowImpl, hmax] at hHmonoIdentity_12
    rw [← hIsNonarchimedeanBound] at hHmonoIdentity_12
    exact xLeMul_11 _ _ _ ht0Impl hValuePos_26 hHmonoIdentity_12
  · have hValueNonneg_64 : 0 ≤ wt w b :=
      div_nonneg (Real.rpow_nonneg (mul_nonneg (hnn _) (hnn _)) _)
        (Real.rpow_nonneg (hnn _) _)
    have hPowIdentity_675 : wt w b ^ 4 =
        logHeightLeFinrank_2 (w (b 0)) / logHeightLeFinrank_2 (w (b 1)) * (logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3))) ^ 2 := by
      have e1 : ((logHeightLeFinrank_2 (w (b 0)) * logHeightLeFinrank_2 (w (b 1))) ^ (1 / 4 : ℝ)) ^ 4 =
          logHeightLeFinrank_2 (w (b 0)) * logHeightLeFinrank_2 (w (b 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg (hnn _) (hnn _))]; norm_num
      have e2 : (logHeightLeFinrank_2 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2 = logHeightLeFinrank_2 (w (b 3)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hnn _)]; norm_num
      have e3Impl : (logHeightLeFinrank_2 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 4 = logHeightLeFinrank_2 (w (b 3)) ^ 2 := by
        calc _ = ((logHeightLeFinrank_2 (w (b 3)) ^ (1 / 2 : ℝ)) ^ 2) ^ 2 := by ring
          _ = _ := by rw [e2]
      unfold wt
      rw [← h3, div_pow, e1, e3Impl]
      field_simp
    have key := powLeMax_29 _ _ _ (logHeightLeFinrank_2 (w 2) ^ 7 * (Real.sqrt (logHeightLeFinrank_2 Θ) ^ 2) ^ 4)
      ((Real.sqrt (logHeightLeFinrank_2 Θ) ^ 2) ^ 7) ha0 ha1Impl hm0 hm1 hT0Impl (by positivity) (by positivity)
      (by rw [hIsNonarchimedeanBound]; exact hHmonoIdentity_15)
    rw [← hPowIdentity_675] at key
    apply xLeMul_11 _ _ _ ht0Impl hValuePos_26
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num)
      (le_trans (by positivity) (le_max_right _ _)) ?_
    calc ((wt w b * logHeightLeFinrank_2 (w (tA D b))) ^ 7) ^ 4 = (wt w b ^ 4) ^ 7 * logHeightLeFinrank_2 (w (tA D b)) ^ 28 := by
          ring
      _ ≤ _ := key
  · have hHmonoIdentity_14 := hmono _ _ CharZeroIsAlgClosedCondition_2
    simp only [map_mul, map_pow, hmul, hpowImpl, hmax] at hHmonoIdentity_14
    exact hHmonoIdentity_14
  · intro hAB'
    rw [hAB', div_self hB.ne', one_mul] at hHmonoIdentity_15
    by_contra hc
    have h1 : 1 ≤ logHeightLeFinrank_2 (w (tA D b)) ^ 7 := one_le_pow₀ (not_lt.1 hc)
    have hEquivIdentity : logHeightLeFinrank_2 Θ ^ 3 ≤ (logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3))) ^ 3 := pow_le_pow_left₀ hPowEqHc.le hG1Impl 3
    have hP : logHeightLeFinrank_2 (w 2) ^ 7 * logHeightLeFinrank_2 Θ ^ 4 / (logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3))) ^ 3 < 1 := by
      calc logHeightLeFinrank_2 (w 2) ^ 7 * logHeightLeFinrank_2 Θ ^ 4 / (logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3))) ^ 3
          ≤ logHeightLeFinrank_2 (w 2) ^ 7 * logHeightLeFinrank_2 Θ ^ 4 / logHeightLeFinrank_2 Θ ^ 3 :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hEquivIdentity
        _ = logHeightLeFinrank_2 (w 2) ^ 7 * logHeightLeFinrank_2 Θ := by field_simp
        _ ≤ 1 * logHeightLeFinrank_2 Θ := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0Impl ht1Impl) hPowEqHc.le
        _ < 1 := by rw [one_mul]; exact hOneStrictBound_2
    have hQ : logHeightLeFinrank_2 Θ ^ 7 < 1 := pow_lt_one₀ hPowEqHc.le hOneStrictBound_2 (by norm_num)
    exact absurd (h1.trans hHmonoIdentity_15) (not_le.2 (max_lt hP hQ))
  · intro h01Impl
    have hw01 := hlt _ _ h01Impl
    simp only [hw01, ↓reduceIte] at PolynomialIsAlgebraicCondition
    have hC' := (equivIdentity_56 D δ b 0 hb hl).2.2.2 hb01
    have hMatrixGt_2 : normLeBoundedContinuousFunction D δ (b 1 / b 3) ((b 0 + b 1) / b 3) =
        -(2 * (b 1 * nonnegativeMaxNonnegative D δ b / lam D b)) := by
      rw [hC']; field_simp
    have hX : logHeightLeFinrank_2 (w (b 1 * nonnegativeMaxNonnegative D δ b / lam D b)) =
        Real.sqrt (logHeightLeFinrank_2 Θ) * Real.sqrt (logHeightLeFinrank_2 (w (b 1)) / logHeightLeFinrank_2 (w (b 3))) := by
      rw [← Real.sqrt_mul (hnn _), ← hm, ← hmul, ← PolynomialIsAlgebraicCondition, hpowImpl, Real.sqrt_sq (hnn _)]
    rw [hMatrixGt_2, Valuation.map_neg, map_mul, hmul, hX, mul_assoc]

theorem rBound_32 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N (b - a) ≤ r) : N b ≤ r := by
  have h := hN (b - a) a
  rw [sub_add_cancel] at h
  exact h.trans (max_le hb ha)

theorem addLeR {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (r : ℝ) (ha : N a ≤ r) (hb : N b ≤ r) : N (a + b) ≤ r :=
  (hN a b).trans (max_le ha hb)

theorem mulLeOne_22 (a b : ℝ) (ha : a ≤ 1) (hb0Impl : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_mul ha hb hb0Impl zero_le_one).trans_eq (one_mul 1)

theorem powPos_27 (t θ : ℝ) (ht1Impl : t < 1) (hθ : 0 < θ) (hOneLeExp : θ < 1) (ht0Impl : 0 ≤ t) :
    0 < zilberPinkHeightsIdentity t θ ∧ zilberPinkHeightsIdentity t θ < 1 ∧ t ^ 2 ≤ zilberPinkHeightsIdentity t θ ∧ θ ≤ zilberPinkHeightsIdentity t θ ∧ θ < 1 ∧ 0 ≤ t := by
  have h7 : θ ^ (1 / 7 : ℝ) ≤ 1 := Real.rpow_le_one hθ.le hOneLeExp.le (by norm_num)
  have hPowEqLeTrans_26 : 0 ≤ θ ^ (1 / 7 : ℝ) := Real.rpow_nonneg hθ.le _
  refine ⟨lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _)), ?_,
    le_trans (by nlinarith) (le_max_right _ _), le_trans (le_max_right _ _) (le_max_left _ _), hOneLeExp,
    ht0Impl⟩
  unfold zilberPinkHeightsIdentity
  refine max_lt (max_lt ?_ hOneLeExp) ht1Impl
  nlinarith [mul_le_mul_of_nonneg_left h7 ht0Impl]

theorem mvPolynomialIdentity_511 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (hl : lam D b ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * mvPolynomialInProof_56 D δ b = normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 0 / b 1) / (b 0 / b 1) := by
  have hU : b 1 / b 3 ≠ 0 := div_ne_zero (hb 1) (hb 3)
  have ha : b 0 / b 1 ≠ 0 := div_ne_zero (hb 0) (hb 1)
  have hD : D (b 1 / b 3) ≠ 0 := by
    intro h; apply hl; simp [lam, subringIdentity, h]
  unfold mvPolynomialInProof_56 jjImpl symbol lam normLeBoundedContinuousFunction subringIdentity
  generalize b 0 / b 1 = a at *
  generalize b 1 / b 3 = U at *
  field_simp

theorem subringIdentityIdentity_204 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g : F) (hg : g ≠ 0) : subringIdentity D g⁻¹ = -subringIdentity D g := by
  unfold subringIdentity
  rw [Derivation.leibniz_inv, smul_eq_mul]
  field_simp

theorem bIdentity_47 {F : Type} (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext i; fin_cases i <;> rfl

theorem arithmeticEq_30 {F : Type} (b : Fin 4 → F) :
    existsFrameFlat b 0 = b 2 ∧ existsFrameFlat b 1 = b 3 ∧ existsFrameFlat b 2 = b 0 ∧ existsFrameFlat b 3 = b 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem lamIdentity_81 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) : lam D (existsFrameFlat b) = -lam D b := by
  have : existsFrameFlat b 1 / existsFrameFlat b 3 = (b 1 / b 3)⁻¹ := by
    simp only [arithmeticEq_30, inv_div]
  unfold lam
  rw [this, subringIdentityIdentity_204 D _ (div_ne_zero (hb 1) (hb 3))]

theorem maxIdentity_113 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    maxCoordinateValuation w b = max (w (b 0)) (max (w (b 1)) (max (w (b 2)) (w (b 3)))) := by
  rw [maxCoordinateValuation, show (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} from rfl]
  simp [Finset.sup_insert]

theorem addIdentity_1116 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U g : F) : normLeBoundedContinuousFunction D δ U (-g) + normLeBoundedContinuousFunction D δ U g = δ (-g) + δ g := by
  unfold normLeBoundedContinuousFunction; rw [map_neg]; ring

theorem unfoldEqInProof_55 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (U : F) : normLeBoundedContinuousFunction D δ U (-1) = δ (-1) := by
  unfold normLeBoundedContinuousFunction; simp

theorem powPosPos {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ)
    (B : Fin 4 → F) (hs : ∑ i, B i = 0) (hB : ∀ i, B i ≠ 0) (hl : lam D B ≠ 0)
    (h2 : (2 : F) ≠ 0) (θ ω : ℝ) (ht1Impl : N 2 < 1) (hθ : 0 < θ) (hValueNeZero_35 : θ < 1)
    (h01Impl : N (B 0) ≤ N (B 1)) (h13 : N (B 1) ≤ N (B 3)) (h23 : N (B 2) = N (B 3))
    (hValueNeZero_18 : 0 ≤ ω) (hω : ω ^ 4 = N (B 0) / N (B 3) * (N (B 1) / N (B 3)))
    (g1 : θ ^ 2 ≤ N (B 1) / N (B 3))
    (g2 : N ((B 0 + B 1) / B 3) ≤ zilberPinkHeightsIdentity (N 2) θ * θ)
    (continuousLinearMapInProof : ω * N (tA D B) ≤ zilberPinkHeightsIdentity (N 2) θ * θ)
    (subgroupInProof_2 : N (B 0 / B 1) ^ 2 * N (mvPolynomialInProof_56 D δ B) ^ 14 ≤ max (N 2 ^ 7) (N (B 0 / B 1) ^ 2))
    (decayLog : N (B 0) = N (B 1) → N (tA D B) < 1)
    (hz : ω * N (adjoinEqA D B (if N (B 0) < N (B 1) then 1 / 7 else 1)) ≤ zilberPinkHeightsIdentity (N 2) θ * θ) :
    PairFilterLogUpdateCommData N D δ B ω 1 (N 2) θ (zilberPinkHeightsIdentity (N 2) θ) ∧ PairFilterLogUpdateCommData N D δ (existsFrameFlat B) 1 ω (N 2) θ (zilberPinkHeightsIdentity (N 2) θ) := by
  obtain ⟨hk0Impl, hk1Impl, zeroLeCardDistinct, hAlgebraMapEqBy_15, hOneLeExp, ht0Impl⟩ := powPos_27 (N 2) θ ht1Impl hθ hValueNeZero_35 (N.nonneg 2)
  set t := N 2 with ht
  set κ := zilberPinkHeightsIdentity t θ with hκ
  obtain ⟨⟨hValueNonneg, hδ1, hSwapApplyDef_37⟩, hmul, haddImpl, hAddGt, hinv, -, -⟩ := maxSubringIdentity D N hN δ hδ
  have n0 : 0 < N (B 3) := N.pos (hB 3)
  have hB0 := hB 0
  have hB1 := hB 1
  have hB2 := hB 2
  have frameInProof_3 := hB 3
  have hMulEqMulLtMul : κ * θ < 1 := (mul_lt_mul'' hk1Impl hOneLeExp hk0Impl.le hθ.le).trans_eq (one_mul 1)
  have hMulIdentity_396 : κ * θ ≤ 1 := hMulEqMulLtMul.le
  have hMulIdentity_421 : 0 ≤ κ * θ := by positivity
  set x0 := N (B 0) / N (B 3) with swapApplyDef_2
  set x1 := N (B 1) / N (B 3) with hDepIdentity_7
  have hx0 : 0 ≤ x0 := by positivity
  have hMulNeZeroIffIdentity : x0 ≤ x1 := div_le_div_of_nonneg_right h01Impl n0.le
  have hx1 : x1 ≤ 1 := (div_le_one n0).2 h13
  have hNameInProof_2 : x0 ≤ ω := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hValueNeZero_18 ?_
    rw [hω]
    have h3 : x0 ^ 3 ≤ x1 := (pow_le_of_le_one hx0 (hMulNeZeroIffIdentity.trans hx1) (by norm_num)).trans hMulNeZeroIffIdentity
    calc x0 ^ 4 = x0 * x0 ^ 3 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left h3 hx0
  have hPowEqBy_525 : x0 ≤ ω ^ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (sq_nonneg ω) ?_
    rw [← pow_mul, hω]
    calc x0 ^ 2 = x0 * x0 := by ring
      _ ≤ x0 * x1 := mul_le_mul_of_nonneg_left hMulNeZeroIffIdentity hx0
  have hα1 : N (B 0 / B 1) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ h01Impl (N.nonneg _)
  have hAEStronglyMeasurableIdentity : N (B 0 / B 1) * N (mvPolynomialInProof_56 D δ B) ≤ 1 := by
    have depCondition_6 : (N (B 0 / B 1) * N (mvPolynomialInProof_56 D δ B)) ^ 14 ≤ 1 := by
      rw [mul_pow]
      calc N (B 0 / B 1) ^ 14 * N (mvPolynomialInProof_56 D δ B) ^ 14
          ≤ N (B 0 / B 1) ^ 2 * N (mvPolynomialInProof_56 D δ B) ^ 14 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (N.nonneg _) hα1 (by norm_num))
              (by positivity)
        _ ≤ _ := subgroupInProof_2
        _ ≤ 1 := max_le (pow_le_one₀ ht0Impl ht1Impl.le) (pow_le_one₀ (N.nonneg _) hα1)
    exact (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 depCondition_6
  have hU : B 1 / B 3 ≠ 0 := div_ne_zero (hB 1) (hB 3)
  have ha : B 0 / B 1 ≠ 0 := div_ne_zero (hB 0) (hB 1)
  have hvImpl : B 2 / B 3 ≠ 0 := div_ne_zero (hB 2) (hB 3)
  have hSubringIdentityEqLam : subringIdentity D (B 1 / B 3) = lam D B := rfl
  have hDU : D (B 1 / B 3) ≠ 0 := by intro h; apply hl; rw [← hSubringIdentityEqLam]; simp [subringIdentity, h]
  have hSwapApplyDef_10 : normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 1 / B 3) = 0 := hAddGt _ hU (by rwa [hSubringIdentityEqLam])
  have hMvPolynomialIdentity_86 : normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1) = B 0 / B 1 * (2 * mvPolynomialInProof_56 D δ B) := by
    rw [mvPolynomialIdentity_511 D δ B hB hl h2]; field_simp
  have aevalInProof_81 : N (B 2 / B 3) = 1 := by rw [map_div₀, h23, div_self n0.ne']
  have hNUImpl : N (B 1 / B 3) = x1 := map_div₀ _ _ _
  have hNormNeNormNeZeroIff : N (B 0 / B 3) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (h01Impl.trans h13) n0.le
  have hNsImpl : N ((B 0 + B 1) / B 3) ≤ 1 := g2.trans hMulIdentity_396
  have hsum : B 0 + B 1 + B 2 + B 3 = 0 := by rw [← hs, Fin.sum_univ_four]
  have hms : N (normLeBoundedContinuousFunction D δ (B 1 / B 3) ((B 0 + B 1) / B 3)) ≤ t := by
    have hsU : (B 0 + B 1) / B 3 = B 0 / B 1 * (B 1 / B 3) + B 1 / B 3 := by
      field_simp
    have e1 := haddImpl (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) (B 1 / B 3)
    have e2 := hmul (B 1 / B 3) (B 0 / B 1) (B 1 / B 3)
    have key : normLeBoundedContinuousFunction D δ (B 1 / B 3) ((B 0 + B 1) / B 3) =
        (normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3) + B 1 / B 3) -
          normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) - normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 1 / B 3)) +
        (normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1 * (B 1 / B 3)) -
          B 0 / B 1 * normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 1 / B 3) -
          B 1 / B 3 * normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1)) +
        B 1 / B 3 * normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1) := by
      rw [hsU]; linear_combination (1 + B 0 / B 1) * hSwapApplyDef_10
    rw [key]
    have hLtOfLeOfLtIdentity_8 : N (B 0 / B 1) * N (B 1 / B 3) ≤ 1 :=
      mulLeOne_22 _ _ hα1 (N.nonneg _) (hNUImpl ▸ hx1)
    refine addLeR N hN _ _ t (addLeR N hN _ _ t ?_ ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right ht0Impl (max_le ?_ (hNUImpl ▸ hx1)))
      rw [map_mul]; exact hLtOfLeOfLtIdentity_8
    · exact e2.trans (mul_le_of_le_one_right ht0Impl hLtOfLeOfLtIdentity_8)
    · rw [hMvPolynomialIdentity_86, map_mul, map_mul, map_mul]
      calc N (B 1 / B 3) * (N (B 0 / B 1) * (N 2 * N (mvPolynomialInProof_56 D δ B)))
          = t * (N (B 1 / B 3) * (N (B 0 / B 1) * N (mvPolynomialInProof_56 D δ B))) := by rw [← ht]; ring
        _ ≤ t * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ ht0Impl
          exact mulLeOne_22 _ _ (hNUImpl ▸ hx1) (by positivity) hAEStronglyMeasurableIdentity
        _ = t := mul_one t
  have algebraMapInProof_147 : N (normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 2 / B 3)) ≤ t := by
    have hvs : B 2 / B 3 = -1 + -((B 0 + B 1) / B 3) := by
      have : B 2 = -(B 0 + B 1) - B 3 := by linear_combination hsum
      rw [this]; field_simp; ring
    rw [hvs]
    have e1 := haddImpl (B 1 / B 3) (-1) (-((B 0 + B 1) / B 3))
    have e2 := hSwapApplyDef_37 ((B 0 + B 1) / B 3)
    have e3Impl := hSwapApplyDef_37 1
    have hm1 : N (δ (-1)) ≤ t := by
      refine rBound_32 N hN (δ (-1) + δ 1) _ t ?_ ?_
      · simpa using e3Impl
      · rw [show δ (-1) - (δ (-1) + δ 1) = -δ 1 by ring, AbsoluteValue.map_neg]; exact hδ1
    have key : normLeBoundedContinuousFunction D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) =
        (normLeBoundedContinuousFunction D δ (B 1 / B 3) (-1 + -((B 0 + B 1) / B 3)) - normLeBoundedContinuousFunction D δ (B 1 / B 3) (-1) -
          normLeBoundedContinuousFunction D δ (B 1 / B 3) (-((B 0 + B 1) / B 3))) + δ (-1) +
        (δ (-((B 0 + B 1) / B 3)) + δ ((B 0 + B 1) / B 3)) -
        normLeBoundedContinuousFunction D δ (B 1 / B 3) ((B 0 + B 1) / B 3) := by
      rw [← addIdentity_1116 D δ (B 1 / B 3), unfoldEqInProof_55]; ring
    rw [key, sub_eq_add_neg]
    refine addLeR N hN _ _ t
      (addLeR N hN _ _ t (addLeR N hN _ _ t ?_ hm1) ?_) ?_
    · refine e1.trans (mul_le_of_le_one_right ht0Impl (max_le (by simp) ?_))
      rw [AbsoluteValue.map_neg]; exact hNsImpl
    · exact e2.trans (mul_le_of_le_one_right ht0Impl hNsImpl)
    · rw [AbsoluteValue.map_neg]; exact hms
  have h3 : N (3 : F) ≤ 1 := by
    have h := hN 1 2
    rw [show (1 : F) + 2 = 3 by norm_num, map_one] at h
    exact h.trans (max_le le_rfl ht1Impl.le)
  have h6Impl : N (6 : F) ≤ t := by
    rw [show (6 : F) = 2 * 3 by norm_num, map_mul]
    exact mul_le_of_le_one_right ht0Impl h3
  have h7 : 1 ≤ N (7 : F) := by
    have h := hN 7 (-6)
    rw [show (7 : F) + -6 = 1 by norm_num, map_one, AbsoluteValue.map_neg] at h
    rcases le_max_iff.1 h with h | h
    · exact h
    · linarith
  have hLe_77 : N (6 / 7 : F) ≤ 1 := by
    rw [map_div₀]; exact div_le_one_of_le₀ (by linarith) (N.nonneg _)
  obtain ⟨hcomapImpl, -, -, -⟩ := equivIdentity_56 D δ B 1 hB hl
  obtain ⟨hHcomap_3, hMulEqBy_263⟩ := hcomapImpl hs
  have sumCondition_5 : ∀ r, x0 * N (tA D B) ≤ r → N ((B 0 + B 1) / B 3) ≤ r →
      N (tA D (existsFrameFlat B)) ≤ r := by
    intro r h1 h2'
    rw [hHcomap_3, add_div]
    refine addLeR N hN _ _ r ?_ ?_
    · rw [mul_div_right_comm, map_mul, map_div₀, h23]; exact h1
    · calc N ((B 0 + B 1) / B 2) = N ((B 0 + B 1) / B 3) := by rw [map_div₀, map_div₀, h23]
        _ ≤ r := h2'
  have hMulIdentity_340 : N (tA D (existsFrameFlat B)) ≤ κ * θ :=
    sumCondition_5 _ ((mul_le_mul_of_nonneg_right hNameInProof_2 (N.nonneg _)).trans continuousLinearMapInProof) g2
  have hLeOfLtIdentity : N (tA D (existsFrameFlat B)) < 1 := lt_of_le_of_lt hMulIdentity_340 hMulEqMulLtMul
  have hLamIdentity_10 : lam D (existsFrameFlat B) ≠ 0 := by
    rw [lamIdentity_81 D B hB]; exact neg_ne_zero.2 hl
  have hBc : ∀ i, existsFrameFlat B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hB 2, hB 3, hB 0, hB 1]
  refine ⟨⟨hl, continuousLinearMapInProof, hz, ?_, ?_⟩, ⟨hLamIdentity_10, ?_, ?_, ?_, ?_⟩⟩
  · intro heq
    refine ⟨decayLog heq, ?_⟩
    have hNa : N (B 0 / B 1) = 1 := by rw [map_div₀, heq, div_self (N.pos hB1).ne']
    rw [hNa, one_mul] at hAEStronglyMeasurableIdentity
    rw [map_mul]; exact mul_le_of_le_one_right ht0Impl hAEStronglyMeasurableIdentity
  · intro _
    refine ⟨?_, ?_⟩
    · rw [map_div₀, aevalInProof_81, div_one]; exact algebraMapInProof_147
    · exact continuousLinearMapInProof.trans (mul_le_mul_of_nonneg_left hOneLeExp.le hk0Impl.le)
  · rw [one_mul]; exact hMulIdentity_340
  · have hif : (if N (existsFrameFlat B 0) < N (existsFrameFlat B 1) then (1 / 7 : F) else 1) = 1 :=
      (ite_eq_right_of_eq_false _ _
        (eq_false (by show ¬ N (B 2) < N (B 3); rw [h23]; exact lt_irrefl _)))
    rw [hif, hMulEqBy_263, one_mul, map_mul, AbsoluteValue.map_neg, map_div₀, h23]
    by_cases hlt : N (B 0) < N (B 1)
    · rw [(ite_eq_left_of_eq_true _ _ (eq_true hlt))] at hz
      have hMulLeMulOfNonnegLeftIdentity : (7 : F) ≠ 0 := fun h => by rw [h, map_zero] at h7; linarith
      have depInProof_132 : (1 / 7 : F) + 6 / 7 = 1 := by
        rw [← add_div, div_eq_one_iff_eq hMulLeMulOfNonnegLeftIdentity]; norm_num
      have hz1Impl : adjoinEqA D B 1 = adjoinEqA D B (1 / 7) + 6 / 7 * tA D B ^ 2 := by
        unfold adjoinEqA; linear_combination (-(tA D B ^ 2)) * depInProof_132
      rw [hz1Impl]
      calc x0 * N (adjoinEqA D B (1 / 7) + 6 / 7 * tA D B ^ 2)
          ≤ x0 * max (N (adjoinEqA D B (1 / 7))) (N (6 / 7 * tA D B ^ 2)) :=
            mul_le_mul_of_nonneg_left (hN _ _) hx0
        _ = max (x0 * N (adjoinEqA D B (1 / 7))) (x0 * N (6 / 7 * tA D B ^ 2)) :=
            mul_max_of_nonneg _ _ hx0
        _ ≤ κ * θ := by
          refine max_le ((mul_le_mul_of_nonneg_right hNameInProof_2 (N.nonneg _)).trans hz) ?_
          rw [map_mul, map_pow]
          calc x0 * (N (6 / 7 : F) * N (tA D B) ^ 2) ≤ ω ^ 2 * (1 * N (tA D B) ^ 2) :=
                mul_le_mul hPowEqBy_525 (mul_le_mul_of_nonneg_right hLe_77 (by positivity))
                  (by positivity) (by positivity)
            _ = (ω * N (tA D B)) ^ 2 := by ring
            _ ≤ (κ * θ) ^ 2 := pow_le_pow_left₀ (by positivity) continuousLinearMapInProof 2
            _ ≤ κ * θ := pow_le_of_le_one hMulIdentity_421 hMulIdentity_396 two_ne_zero
    · rw [(ite_eq_right_of_eq_false _ _ (eq_false hlt))] at hz
      exact (mul_le_mul_of_nonneg_right hNameInProof_2 (N.nonneg _)).trans hz
  · intro _
    refine ⟨hLeOfLtIdentity, ?_⟩
    have hj := mvPolynomialIdentity_511 D δ (existsFrameFlat B) hBc hLamIdentity_10 h2
    simp only [arithmeticEq_30] at hj
    rw [hj, map_div₀, aevalInProof_81, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
    have e := hinv (B 1 / B 3) (B 2 / B 3) hU (by rwa [hSubringIdentityEqLam])
    have hDv : D (B 2 / B 3) / subringIdentity D (B 1 / B 3) = -(B 2 / B 3 * tA D (existsFrameFlat B)) := by
      simp only [tA, arithmeticEq_30, lamIdentity_81 D B hB]
      rw [hSubringIdentityEqLam]; unfold subringIdentity; field_simp
    rw [hDv, AbsoluteValue.map_neg, map_mul, aevalInProof_81, one_mul] at e
    exact rBound_32 N hN _ _ t algebraMapInProof_147 (e.trans (mul_le_of_le_one_right ht0Impl hLeOfLtIdentity.le))
  · intro heq
    have heq' : N (B 0) = N (B 1) := heq
    have hNa : N (B 0 / B 1) = 1 := by rw [map_div₀, heq', div_self (N.pos hB1).ne']
    simp only [arithmeticEq_30]
    refine ⟨?_, ?_⟩
    · rw [map_div₀, hNa, div_one, show B 3 / B 1 = (B 1 / B 3)⁻¹ from (inv_div _ _).symm]
      have e := hinv (B 1 / B 3) (B 0 / B 1) hU (by rwa [hSubringIdentityEqLam])
      have hDa : D (B 0 / B 1) / subringIdentity D (B 1 / B 3) = B 0 / B 1 * tA D B := by
        rw [hSubringIdentityEqLam]; simp only [tA]; unfold subringIdentity; field_simp
      rw [hDa, map_mul, hNa, one_mul] at e
      have hm : N (normLeBoundedContinuousFunction D δ (B 1 / B 3) (B 0 / B 1)) ≤ t := by
        rw [hMvPolynomialIdentity_86, map_mul, map_mul, hNa, one_mul]
        rw [hNa, one_mul] at hAEStronglyMeasurableIdentity
        exact mul_le_of_le_one_right ht0Impl hAEStronglyMeasurableIdentity
      exact rBound_32 N hN _ _ t hm (e.trans (mul_le_of_le_one_right ht0Impl (decayLog heq').le))
    · rw [one_mul]
      have hx : x0 = x1 := by rw [swapApplyDef_2, hDepIdentity_7, heq']
      have hPowEqMul_2 : ω ^ 2 = x1 := by
        have h4 : (ω ^ 2) ^ 2 = x1 ^ 2 := by rw [← pow_mul, hω, hx]; ring
        exact (pow_left_inj₀ (sq_nonneg ω) (by positivity) two_ne_zero).1 h4
      have hLeOfPowLePowLeftIdentity : θ ≤ ω := le_of_pow_le_pow_left₀ two_ne_zero hValueNeZero_18 (by rw [hPowEqMul_2]; exact g1)
      refine sumCondition_5 _ ?_ (g2.trans (mul_le_mul_of_nonneg_left hLeOfPowLePowLeftIdentity hk0Impl.le))
      calc x0 * N (tA D B) ≤ ω ^ 2 * N (tA D B) := mul_le_mul_of_nonneg_right hPowEqBy_525 (N.nonneg _)
        _ = ω * (ω * N (tA D B)) := by ring
        _ ≤ ω * (κ * θ) := mul_le_mul_of_nonneg_left continuousLinearMapInProof hValueNeZero_18
        _ ≤ κ * ω := by
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hValueNeZero_18 hOneLeExp.le) hk0Impl.le

theorem isNonarchimedeanAddEqMaxOfNeEq {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (m : ℝ) (hab : N a ≤ N b) (hs : N (a + b) < m) (hb : N b = m) : N a = N b := by
  by_contra h
  have h' := IsNonarchimedean.add_eq_max_of_ne (fun x => AbsoluteValue.map_neg N x) hN h
  rw [max_eq_right hab, hb] at h'
  linarith

theorem unfoldEquivLe_3 {F : Type} [Field F] (w : Valuation F Γ) (u : Fin 4 → F) :
    ((sumIdentityUnfoldEq w u 0 = u 0 ∧ sumIdentityUnfoldEq w u 1 = u 1) ∨ (sumIdentityUnfoldEq w u 0 = u 1 ∧ sumIdentityUnfoldEq w u 1 = u 0)) ∧
    ((sumIdentityUnfoldEq w u 2 = u 2 ∧ sumIdentityUnfoldEq w u 3 = u 3) ∨ (sumIdentityUnfoldEq w u 2 = u 3 ∧ sumIdentityUnfoldEq w u 3 = u 2)) ∧
    w (sumIdentityUnfoldEq w u 0) ≤ w (sumIdentityUnfoldEq w u 1) ∧ w (sumIdentityUnfoldEq w u 2) ≤ w (sumIdentityUnfoldEq w u 3) := by
  unfold sumIdentityUnfoldEq
  split_ifs <;> simp [Equiv.swap_apply_def] <;> simp_all [le_of_lt]

theorem powEqMul_69 {F : Type} [Field F] (w : Valuation F Γ) (N : AbsoluteValue F ℝ)
    (complexInProof_7 : ∀ g, N g = logHeightLeFinrank_2 (w g)) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0)
    (hn : logHeightLeFinrank_2 (maxCoordinateValuation w T) = N (T 3)) (hn' : logHeightLeFinrank_2 (maxCoordinateValuation w (existsFrameFlat T)) = N (T 3))
    (h23 : N (T 2) = N (T 3)) :
    0 ≤ wt w T ∧ wt w T ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3)) ∧
      wt w (existsFrameFlat T) = 1 := by
  have n0 : 0 < N (T 3) := N.pos (hT 3)
  unfold wt
  rw [hn, hn']
  simp only [← complexInProof_7, arithmeticEq_30, h23]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (N (T 3) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul n0.le]
    norm_num
    field_simp
  · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul n0.le,
      div_eq_one_iff_eq (Real.rpow_pos_of_pos n0 _).ne']
    norm_num

theorem mulBoundInProof_465 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (T : Fin 4 → F) (hT : ∀ i, T i ≠ 0) (t θ κ ω : ℝ) (ht0Impl : 0 ≤ t)
    (hθ : 0 ≤ θ) (hTBound_9 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3)) (c : F)
    (hz : N (T 0 * T 1 * T 3 * adjoinEqA D T c ^ 4 / T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (adjoinEqA D T c) ≤ κ * θ := by
  have n0 : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  have h4 : (ω * N (adjoinEqA D T c)) ^ 4 ≤ (t * θ) ^ 4 := by
    have e : (ω * N (adjoinEqA D T c)) ^ 4 = N (T 0 * T 1 * T 3 * adjoinEqA D T c ^ 4 / T 2 ^ 3) := by
      rw [mul_pow, hω]
      simp only [map_div₀, map_mul, map_pow, h23]
      field_simp
    rw [e]
    calc _ ≤ t ^ 4 * θ ^ 4 := hz
      _ = _ := by ring
  have h := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) h4
  exact h.trans (mul_le_mul_of_nonneg_right hTBound_9 hθ)

theorem mulBoundInProof_357 {K F : Type} [Field K] [Field F] [Algebra K F]
    (D : Derivation K F F) (δ : F → F) (N : AbsoluteValue F ℝ) (T : Fin 4 → F)
    (hT : ∀ i, T i ≠ 0) (hs : ∑ i, T i = 0) (hl : lam D T ≠ 0) (t θ κ ω : ℝ) (ht0Impl : 0 ≤ t)
    (hθ : 0 ≤ θ) (hTBound_9 : t ≤ κ)
    (hω : ω ^ 4 = N (T 0) / N (T 3) * (N (T 1) / N (T 3))) (h23 : N (T 2) = N (T 3))
    (valuationInProof_93 : N (T 0) = N (T 1))
    (hz : N (existsFrameFlat T 0 * existsFrameFlat T 1 * existsFrameFlat T 3 *
      adjoinEqA D (existsFrameFlat T) (if N (existsFrameFlat T 0) < N (existsFrameFlat T 1) then 1 / 7 else 1) ^ 4 /
        existsFrameFlat T 2 ^ 3) ≤ t ^ 4 * θ ^ 4) :
    ω * N (adjoinEqA D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤ κ * θ := by
  have hT0Impl : N (T 0) ≠ 0 := (N.pos (hT 0)).ne'
  have coefficientNormMvPolynomial : N (T 3) ≠ 0 := (N.pos (hT 3)).ne'
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [valuationInProof_93]; exact lt_irrefl _)))]
  simp only [arithmeticEq_30] at hz
  rw [(ite_eq_right_of_eq_false _ _ (eq_false (by rw [h23]; exact lt_irrefl _)))] at hz
  obtain ⟨hcomapImpl, -, -, -⟩ := equivIdentity_56 D δ T 1 hT hl
  rw [(hcomapImpl hs).2] at hz
  refine mulBoundInProof_465 D N T hT t θ κ ω ht0Impl hθ hTBound_9 hω h23 1 (le_of_eq_of_le ?_ hz)
  simp only [map_div₀, map_mul, map_pow, AbsoluteValue.map_neg, h23, ← valuationInProof_93]
  field_simp

theorem valueNeZero_586 (K F : Type) [Field K] [CharZero K] [Field F] [Algebra K F] :
    (2 : F) ≠ 0 := by
  have h := (map_ne_zero (algebraMap K F)).2 (two_ne_zero : (2 : K) ≠ 0)
  rwa [map_ofNat] at h

theorem oneStrictBound_79 (Θ : Γ) (hΘ : Θ ≠ 0) (hPrimrecSuccEqZero_11 : primrecSucc Θ = 0) (h1 : Θ < 1) : logHeightLeFinrank_2 Θ < 1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, subgroupZMod_3, -, -, -, -, -⟩ := aNeZero_9
  have hPrimrecSuccIdentity_4 : primrecSucc (1 : Γ) = 0 := by simp [primrecSucc]; rfl
  by_contra hc
  have h1Impl : (1 : Γ) ≤ Θ :=
    subgroupZMod_3 1 Θ one_ne_zero hΘ (by rw [hPrimrecSuccEqZero_11, hPrimrecSuccIdentity_4]) (by rw [oneIdentity_207]; exact not_lt.1 hc)
  exact absurd (lt_of_le_of_lt h1Impl h1) (lt_irrefl _)

theorem sqrtStrictBound_3 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (L Θ : Γ)
    (hN : Arithmetic.FourTermFunctionFields.PrimrecSuccOneCondition u S L Θ) (hZImpl : Arithmetic.FourTermFunctionFields.DirPrimrecSuccCondition u S Θ) :
    logHeightLeFinrank_2 (S.finsuppStrictBound 2) < 1 ∧ 0 < Real.sqrt (logHeightLeFinrank_2 Θ) ∧ (Real.sqrt (logHeightLeFinrank_2 Θ) < 1 ∧ 0 < logHeightLeFinrank_2 (S.finsuppStrictBound 2)) ∧
    zilberPinkHeightsIdentity (logHeightLeFinrank_2 (S.finsuppStrictBound 2)) (Real.sqrt (logHeightLeFinrank_2 Θ)) < 1 ∧
    ∀ b ∈ [sumIdentityUnfoldEq S.finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)],
      logHeightLeFinrank_2 (S.finsuppStrictBound (b 0)) ≤ logHeightLeFinrank_2 (S.finsuppStrictBound (b 1)) ∧ logHeightLeFinrank_2 (S.finsuppStrictBound (b 2)) ≤ logHeightLeFinrank_2 (S.finsuppStrictBound (b 3)) ∧
      PairFilterLogUpdateCommData (fun g => logHeightLeFinrank_2 (S.finsuppStrictBound g)) D S.δ0 b (wt S.finsuppStrictBound b) (wt S.finsuppStrictBound (existsFrameFlat b)) (logHeightLeFinrank_2 (S.finsuppStrictBound 2))
        (Real.sqrt (logHeightLeFinrank_2 Θ)) (zilberPinkHeightsIdentity (logHeightLeFinrank_2 (S.finsuppStrictBound 2)) (Real.sqrt (logHeightLeFinrank_2 Θ))) := by
  obtain ⟨hHmono_25, -, hHmono_20, hUnfoldIdentity_4, hHmono_18, hmono, -, hHmono_19, -, hHmono_21, -, hHmono_29, hScInProof_6, hHmono_26, -⟩ :=
    aNeZero_9
  obtain ⟨N, hNa, complexInProof_7⟩ := hHmono_29 F S.finsuppStrictBound
  have hfunImpl : (fun g => logHeightLeFinrank_2 (S.finsuppStrictBound g)) = ⇑N := funext fun g => (complexInProof_7 g).symm
  have hδ : MaxCondition_41 N S.δ0 := by have h := hScInProof_6 F S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity; rwa [hfunImpl] at h
  have hle : ∀ g h : F, S.finsuppStrictBound g ≤ S.finsuppStrictBound h ↔ N g ≤ N h := by
    intro g h
    refine ⟨fun hgh => by rw [complexInProof_7, complexInProof_7]; exact hmono _ _ hgh, fun hgh => ?_⟩
    by_cases hg : g = 0
    · rw [hg, map_zero]; simp
    by_cases hh : h = 0
    · rw [hh, map_zero] at hgh; exact absurd (N.pos hg) (not_lt.2 hgh)
    exact hHmono_21 _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hh)
      (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) (by rw [← complexInProof_7, ← complexInProof_7]; exact hgh)
  have hlt : ∀ g h : F, S.finsuppStrictBound g < S.finsuppStrictBound h ↔ N g < N h := by
    intro g h; rw [← not_le, ← not_le, hle]
  have heqv : ∀ g h : F, S.finsuppStrictBound g = S.finsuppStrictBound h ↔ N g = N h := by
    intro g h; rw [le_antisymm_iff, le_antisymm_iff, hle, hle]
  have finsuppSingle_53 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨hL0Impl, -, hFrameIdentity_4, hEdge_9, hTBound_3, hOne, -⟩ := hN
  obtain ⟨hlam, hSwapApplyDef_39, argumentInProof_16, hSwapApplyDef_36⟩ := hOne
  have ht1Impl : N 2 < 1 := by
    by_contra h
    have h' := (hle 1 2).2 (by rw [map_one]; exact not_lt.1 h)
    rw [map_one] at h'
    exact absurd finsuppSingle_53 (not_lt.2 h')
  have hLtOfLeOfNeIdentity_7 : 0 < logHeightLeFinrank_2 Θ := lt_of_le_of_ne (hUnfoldIdentity_4 Θ) (fun h => hFrameIdentity_4 ((hHmono_18 Θ).1 h.symm))
  have hθ : 0 < Real.sqrt (logHeightLeFinrank_2 Θ) := Real.sqrt_pos.2 hLtOfLeOfNeIdentity_7
  have hSqrtEqSqSqrt_3 : Real.sqrt (logHeightLeFinrank_2 Θ) ^ 2 = logHeightLeFinrank_2 Θ := Real.sq_sqrt (hUnfoldIdentity_4 Θ)
  have hValueNeZero_35 : Real.sqrt (logHeightLeFinrank_2 Θ) < 1 :=
    (Real.sqrt_lt_sqrt (hUnfoldIdentity_4 Θ) (oneStrictBound_79 Θ hFrameIdentity_4 hEdge_9 hTBound_3)).trans_eq Real.sqrt_one
  set θ := Real.sqrt (logHeightLeFinrank_2 Θ) with hDifferentiableAtEqDifferentiable
  obtain ⟨hk0Impl, hk1Impl, zeroLeCardDistinct, hAlgebraMapEqBy_15, hOneLeExp, ht0Impl⟩ := powPos_27 (N 2) θ ht1Impl hθ hValueNeZero_35 (N.nonneg 2)
  have hTBound_9 : N 2 ≤ zilberPinkHeightsIdentity (N 2) θ := le_max_right _ _
  have ofMulPow_2 : (2 : F) ≠ 0 := valueNeZero_586 K F
  simp only [← complexInProof_7]
  refine ⟨ht1Impl, hθ, ⟨hValueNeZero_35, N.pos ofMulPow_2⟩, hk1Impl, ?_⟩
  obtain ⟨hLeTransIdentity_44, hLeTransIdentity_57, hSwapApplyDef_40, hSwapApplyDef_33⟩ := unfoldEquivLe_3 S.finsuppStrictBound u
  set B := sumIdentityUnfoldEq S.finsuppStrictBound u with hBd
  have hAddEqSumUnivFour : u 0 + u 1 + u 2 + u 3 = 0 := by rw [← hu.eq, Fin.sum_univ_four]
  have hBDistinct : ∀ i, B i ≠ 0 := fun i => hu.ne _
  have hAddIdentity_258 : B 0 + B 1 = u 0 + u 1 := by
    rcases hLeTransIdentity_44 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have hAddIdentity_388 : B 2 + B 3 = u 2 + u 3 := by
    rcases hLeTransIdentity_57 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1]
    · rw [h0, h1, add_comm]
  have hBEqDep : ∑ i, B i = 0 := by
    rw [Fin.sum_univ_four]; linear_combination hAddIdentity_258 + hAddIdentity_388 + hAddEqSumUnivFour
  have hAddNeOff_3 : B 0 + B 1 ≠ 0 := hAddIdentity_258 ▸ hu.off 0 1 (by decide)
  have hAddNeOff_5 : B 2 + B 3 ≠ 0 := hAddIdentity_388 ▸ hu.off 2 3 (by decide)
  have hSwapApplyDef_7 : maxCoordinateValuation S.finsuppStrictBound B = maxCoordinateValuation S.finsuppStrictBound u := by
    rw [maxIdentity_113, maxIdentity_113]
    rcases hLeTransIdentity_44 with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hLeTransIdentity_57 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
      rw [h0, h1, h2, h3] <;> ac_rfl
  have hSymbol_9 : maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat B) = maxCoordinateValuation S.finsuppStrictBound B := by
    rw [maxIdentity_113, maxIdentity_113]; simp only [arithmeticEq_30]; ac_rfl
  obtain ⟨⟨k, hk⟩, -⟩ := hHmono_26 F S.finsuppStrictBound u
  have hSwapApplyDef_18 : logHeightLeFinrank_2 (maxCoordinateValuation S.finsuppStrictBound u) = N (u k) := by rw [hk, ← complexInProof_7]
  have hMatrixBound_2 : ∀ j, N (B j) ≤ N (u k) := fun j =>
    (hle _ _).1 (by rw [← hk, ← hSwapApplyDef_7]; exact (hHmono_26 F S.finsuppStrictBound B).2 j)
  have hSubNeSubNeZero : N (B 0 + B 1) < N (u k) := by
    rw [hAddIdentity_258]; exact (hlt _ _).1 (hk ▸ hSwapApplyDef_39)
  have hAddEqValuation_3 : N (B 2 + B 3) < N (u k) := by
    rw [hAddIdentity_388, show u 2 + u 3 = -(u 0 + u 1) by linear_combination hAddEqSumUnivFour,
      AbsoluteValue.map_neg, ← hAddIdentity_258]
    exact hSubNeSubNeZero
  have hSwapApplyDef : N (B 0) ≤ N (B 1) := (hle _ _).1 hSwapApplyDef_40
  have hEquivEqBy_3 : N (B 2) ≤ N (B 3) := (hle _ _).1 hSwapApplyDef_33
  have hlB : lam D B ≠ 0 := fun h => hL0Impl (by rw [← hlam, h, map_zero])
  obtain ⟨hZ0, -⟩ := hZImpl
  have hInrEqElim : logHeightLeFinrank_2 (zzImpl D S.finsuppStrictBound u) ≤ N 2 ^ 4 * θ ^ 4 := by
    have h := hmono _ _ hZ0
    rw [hHmono_25, hHmono_20, hHmono_20, ← complexInProof_7, ← hSqrtEqSqSqrt_3] at h
    refine h.trans (le_of_eq ?_)
    ring
  unfold zzImpl at hInrEqElim
  have hmBImpl : N (u k) = max (N (B 0)) (max (N (B 1)) (max (N (B 2)) (N (B 3)))) := by
    rw [← hSwapApplyDef_18, ← hSwapApplyDef_7, maxIdentity_113, hHmono_19, hHmono_19, hHmono_19, ← complexInProof_7, ← complexInProof_7, ← complexInProof_7, ← complexInProof_7]
  have hLamDistinct_2 : lam D (existsFrameFlat B) ≠ 0 := by
    rw [lamIdentity_81 D B hBDistinct]; exact neg_ne_zero.2 hlB
  have hSwapApplyDef_15 : ∀ i, existsFrameFlat B i ≠ 0 := by
    intro i; fin_cases i
    exacts [hBDistinct 2, hBDistinct 3, hBDistinct 0, hBDistinct 1]
  have hSumIdentity_64 : ∑ i, existsFrameFlat B i = 0 := by
    rw [Fin.sum_univ_four] at hBEqDep ⊢
    simp only [arithmeticEq_30]
    linear_combination hBEqDep
  have hmem : ∀ b, b ∈ [B, existsFrameFlat B] → b = B ∨ b = existsFrameFlat B := by
    intro b hb; simpa using hb
  by_cases hc : N (B 3) = N (u k)
  ·
    have h23 : N (B 2) = N (B 3) := isNonarchimedeanAddEqMaxOfNeEq N hNa (B 2) (B 3) _ hEquivEqBy_3 hAddEqValuation_3 hc
    have hMapDivIdentity_3 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3) := by
      rw [heqv]
      rcases hLeTransIdentity_57 with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · rw [← h2, ← h3]; exact h23
      · rw [← h2, ← h3]; exact h23.symm
    rw [(ite_eq_left_of_eq_true _ _ (eq_true hMapDivIdentity_3))] at hInrEqElim
    have hn : logHeightLeFinrank_2 (maxCoordinateValuation S.finsuppStrictBound B) = N (B 3) := by rw [hSwapApplyDef_7, hSwapApplyDef_18, hc]
    have hn' : logHeightLeFinrank_2 (maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat B)) = N (B 3) := by rw [hSymbol_9, hn]
    obtain ⟨hValueNeZero_18, hω, hwc⟩ := powEqMul_69 S.finsuppStrictBound N complexInProof_7 B hBDistinct hn hn' h23
    have hz := mulBoundInProof_465 D N B hBDistinct (N 2) θ _ _ ht0Impl hθ.le hTBound_9 hω h23 _
      (by unfold finCasesExacts at hInrEqElim; simp only [← complexInProof_7, hlt] at hInrEqElim; exact hInrEqElim)
    have h3 : S.finsuppStrictBound (B 3) = maxCoordinateValuation S.finsuppStrictBound B :=
      le_antisymm ((hHmono_26 F S.finsuppStrictBound B).2 3) (by rw [hSwapApplyDef_7, hk]; exact (hle _ _).2 hc.ge)
    obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, -⟩ :=
      addStrictBound_31 D S.finsuppStrictBound S.δ0 B Θ hBDistinct hAddNeOff_3 hlB finsuppSingle_53 hFrameIdentity_4 hTBound_3 ofMulPow_2 hSwapApplyDef_40 h3 argumentInProof_16 hEdge_9
    simp only [← complexInProof_7] at g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog
    have polynomialPadicAlgCl_2 := powPosPos D N hNa S.δ0 hδ B hBEqDep hBDistinct hlB ofMulPow_2 θ (wt S.finsuppStrictBound B) ht1Impl hθ hValueNeZero_35
      hSwapApplyDef (hc ▸ hMatrixBound_2 1) h23 hValueNeZero_18 hω g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog hz
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨hSwapApplyDef, hEquivEqBy_3, by rw [hwc]; exact polynomialPadicAlgCl_2.1⟩
    · exact ⟨hEquivEqBy_3, hSwapApplyDef, by rw [bIdentity_47, hwc]; exact polynomialPadicAlgCl_2.2⟩
  ·
    have hSwapApplyDef_23 : N (B 1) = N (u k) := by
      have hm2Impl : N (u k) = max (N (B 1)) (N (B 3)) := by
        rw [hmBImpl, max_eq_right hEquivEqBy_3, max_eq_right (le_max_of_le_left hSwapApplyDef)]
      rcases max_choice (N (B 1)) (N (B 3)) with h | h
      · rw [hm2Impl, h]
      · exact absurd (hm2Impl.trans h).symm hc
    have h01Impl : N (B 0) = N (B 1) := isNonarchimedeanAddEqMaxOfNeEq N hNa (B 0) (B 1) _ hSwapApplyDef hSubNeSubNeZero hSwapApplyDef_23
    set T := existsFrameFlat B with argumentInProof
    have hSwapApplyDef_22 : N (T 2) = N (T 3) := h01Impl
    have hn : logHeightLeFinrank_2 (maxCoordinateValuation S.finsuppStrictBound T) = N (T 3) := by rw [hSymbol_9, hSwapApplyDef_7, hSwapApplyDef_18]; exact hSwapApplyDef_23.symm
    have hn' : logHeightLeFinrank_2 (maxCoordinateValuation S.finsuppStrictBound (existsFrameFlat T)) = N (T 3) := by
      rw [bIdentity_47, hSwapApplyDef_7, hSwapApplyDef_18]; exact hSwapApplyDef_23.symm
    obtain ⟨hValueNeZero_18, hω, hwc⟩ := powEqMul_69 S.finsuppStrictBound N complexInProof_7 T hSwapApplyDef_15 hn hn' hSwapApplyDef_22
    rw [bIdentity_47] at hwc
    have hz : wt S.finsuppStrictBound T * N (adjoinEqA D T (if N (T 0) < N (T 1) then 1 / 7 else 1)) ≤
        zilberPinkHeightsIdentity (N 2) θ * θ := by
      by_cases hMapDivIdentity_3 : S.finsuppStrictBound (u 2) = S.finsuppStrictBound (u 3)
      · rw [(ite_eq_left_of_eq_true _ _ (eq_true hMapDivIdentity_3))] at hInrEqElim
        have valuationInProof_93 : N (T 0) = N (T 1) := by
          show N (B 2) = N (B 3)
          rw [heqv] at hMapDivIdentity_3
          rcases hLeTransIdentity_57 with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [h2, h3]; exact hMapDivIdentity_3
          · rw [h2, h3]; exact hMapDivIdentity_3.symm
        have e : sumIdentityUnfoldEq S.finsuppStrictBound u = existsFrameFlat T := (bIdentity_47 B).symm
        rw [e] at hInrEqElim
        unfold finCasesExacts at hInrEqElim
        simp only [← complexInProof_7, hlt] at hInrEqElim
        exact mulBoundInProof_357 D S.δ0 N T hSwapApplyDef_15 hSumIdentity_64 hLamDistinct_2 (N 2) θ _ _ ht0Impl hθ.le hTBound_9 hω
          hSwapApplyDef_22 valuationInProof_93 hInrEqElim
      · rw [(ite_eq_right_of_eq_false _ _ (eq_false hMapDivIdentity_3))] at hInrEqElim
        unfold finCasesExacts at hInrEqElim
        simp only [← complexInProof_7, hlt] at hInrEqElim
        exact mulBoundInProof_465 D N T hSwapApplyDef_15 (N 2) θ _ _ ht0Impl hθ.le hTBound_9 hω hSwapApplyDef_22 _ hInrEqElim
    have h3 : S.finsuppStrictBound (T 3) = maxCoordinateValuation S.finsuppStrictBound T :=
      le_antisymm ((hHmono_26 F S.finsuppStrictBound T).2 3)
        (by rw [hSymbol_9, hSwapApplyDef_7, hk]; exact (hle _ _).2 hSwapApplyDef_23.ge)
    obtain ⟨g1, g2, continuousLinearMapInProof, subgroupInProof_2, decayLog, -⟩ :=
      addStrictBound_31 D S.finsuppStrictBound S.δ0 T Θ hSwapApplyDef_15 hAddNeOff_5 hLamDistinct_2 finsuppSingle_53 hFrameIdentity_4 hTBound_3 ofMulPow_2 hSwapApplyDef_33 h3 hSwapApplyDef_36 hEdge_9
    simp only [← complexInProof_7] at g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog
    have polynomialPadicAlgCl_2 := powPosPos D N hNa S.δ0 hδ T hSumIdentity_64 hSwapApplyDef_15 hLamDistinct_2 ofMulPow_2 θ (wt S.finsuppStrictBound T) ht1Impl hθ
      hValueNeZero_35 hEquivEqBy_3 ((hMatrixBound_2 3).trans hSwapApplyDef_23.ge) hSwapApplyDef_22 hValueNeZero_18 hω g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog hz
    rw [bIdentity_47] at polynomialPadicAlgCl_2
    intro b hb
    rcases hmem b hb with rfl | rfl
    · exact ⟨hSwapApplyDef, hEquivEqBy_3, by rw [hwc]; exact polynomialPadicAlgCl_2.2⟩
    · exact ⟨hEquivEqBy_3, hSwapApplyDef, by rw [bIdentity_47, hwc]; exact polynomialPadicAlgCl_2.1⟩

theorem primrecSuccIdentity_132 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) : primrecSucc (a * b) = primrecSucc a + primrecSucc b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp [primrecSucc, ← WithZero.coe_mul]
  ring

theorem ltOfLeOfLtZeroLeLt_2 {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (x y : F) (h : S.finsuppStrictBound x < S.finsuppStrictBound y) : logHeightLeFinrank_2 (S.finsuppStrictBound x) < logHeightLeFinrank_2 (S.finsuppStrictBound y) := by
  obtain ⟨-, -, -, hnn, hz, -, -, -, -, hle, -⟩ := aNeZero_9
  have hy : S.finsuppStrictBound y ≠ 0 := ne_of_gt (lt_of_le_of_lt zero_le h)
  by_contra hc
  push Not at hc
  by_cases hx : S.finsuppStrictBound x = 0
  · rw [hx, (hz 0).2 rfl] at hc
    exact hy ((hz _).1 (le_antisymm hc (hnn _)))
  · exact absurd (hle _ _ hy hx (by rw [S.hPrimrecSuccEqZero, S.hPrimrecSuccEqZero]) hc) (not_le.2 h)

theorem mIdentity_43 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hb : ∀ i, w (b i) = m) : maxCoordinateValuation w b = m :=
  le_antisymm (Finset.sup_le fun i _ => (hb i).le)
    ((hb 0).symm.le.trans (Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 0)))

theorem oneIdentity_411 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) (m : Γ)
    (hm : m ≠ 0) (hb : ∀ i, w (b i) = m) : wt w b = 1 := by
  obtain ⟨-, -, -, hnn, hz, -⟩ := aNeZero_9
  have hpos : 0 < logHeightLeFinrank_2 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  rw [wt, hb, hb, mIdentity_43 w b m hb, Real.mul_rpow hpos.le hpos.le, ← Real.rpow_add hpos,
    show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num]
  exact div_self (Real.rpow_pos_of_pos hpos _).ne'

theorem lamIdentity_78 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F) (h1 : u 1 ≠ 0) (h3 : u 3 ≠ 0) : lam D (existsFrameFlat u) = -lam D u := by
  have h := D.leibniz (u 1 / u 3) (u 3 / u 1)
  rw [show u 1 / u 3 * (u 3 / u 1) = 1 by field_simp, Derivation.map_one_eq_zero, smul_eq_mul,
    smul_eq_mul] at h
  have e1 : existsFrameFlat u 1 = u 3 := rfl
  have e3Impl : existsFrameFlat u 3 = u 1 := rfl
  simp only [lam, subringIdentity]
  rw [e1, e3Impl]
  rw [div_eq_mul_inv, div_eq_mul_inv (D (u 1 / u 3)), inv_div, inv_div]
  linear_combination -h

theorem sumUnivFourLinearCombinationEq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DualNumberInProof 2 K F D) (u : Fin 4 → F) (hs : ∑ i, u i = 0) (hu : ∀ i, u i ≠ 0)
    (h01Impl : S.finsuppStrictBound (u 0 + u 1) < maxCoordinateValuation S.finsuppStrictBound u) (hM : MatrixAlgCondition u S) : ∀ i, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u := by
  have h23 : S.finsuppStrictBound (u 2 + u 3) < maxCoordinateValuation S.finsuppStrictBound u := by
    have e : u 2 + u 3 = -(u 0 + u 1) := by
      rw [Fin.sum_univ_four] at hs
      linear_combination hs
    rw [e, Valuation.map_neg]
    exact h01Impl
  have pair : ∀ a b : F, S.finsuppStrictBound (a + b) < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound a = maxCoordinateValuation S.finsuppStrictBound u →
      S.finsuppStrictBound b = maxCoordinateValuation S.finsuppStrictBound u := by
    intro a b hab ha
    have e : b = (a + b) + -a := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_neg, ha]),
      Valuation.map_neg, ha]
  by_contra hNeInProof
  push Not at hNeInProof
  obtain ⟨k, hk⟩ := hNeInProof
  have key : (S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u) →
      (S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u ∨ S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u) → False := by
    intro h1 h2
    have a0 : S.finsuppStrictBound (u 0) = maxCoordinateValuation S.finsuppStrictBound u := h1.elim id (pair _ _ (by rwa [add_comm]))
    have a1 : S.finsuppStrictBound (u 1) = maxCoordinateValuation S.finsuppStrictBound u := pair _ _ h01Impl a0
    have a2 : S.finsuppStrictBound (u 2) = maxCoordinateValuation S.finsuppStrictBound u := h2.elim id (pair _ _ (by rwa [add_comm]))
    have a3 : S.finsuppStrictBound (u 3) = maxCoordinateValuation S.finsuppStrictBound u := pair _ _ h23 a2
    fin_cases k
    all_goals first | exact hk a0 | exact hk a1 | exact hk a2 | exact hk a3
  obtain ⟨i, j, hi, hj⟩ := hM
  suffices hc : ∃ c : K, S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1 by
    obtain ⟨c, hc⟩ := hc
    exact hj c hc
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hi]
    exact (Valuation.ne_zero_iff _).2 (hu i)
  have hlt : ∀ x : F, S.finsuppStrictBound x < maxCoordinateValuation S.finsuppStrictBound u → S.finsuppStrictBound (x / u i) < 1 := by
    intro x hx
    rw [Valuation.map_div, hi, div_lt_one₀ (lt_of_le_of_ne zero_le (Ne.symm hn0Impl))]
    exact hx
  by_cases hjn : S.finsuppStrictBound (u j) = maxCoordinateValuation S.finsuppStrictBound u
  · by_cases hij : j = i
    · subst hij
      refine ⟨1, ?_⟩
      rw [div_self (hu j), map_one, sub_self, Valuation.map_zero]
      exact zero_lt_one
    · refine ⟨-1, ?_⟩
      have hsum : S.finsuppStrictBound (u j + u i) < maxCoordinateValuation S.finsuppStrictBound u := by
        fin_cases i <;> fin_cases j
        all_goals first
          | exact absurd rfl hij
          | exact h01Impl
          | exact h23
          | (rw [add_comm]; exact h01Impl)
          | (rw [add_comm]; exact h23)
          | exact (key (Or.inl hi) (Or.inl hjn)).elim
          | exact (key (Or.inl hi) (Or.inr hjn)).elim
          | exact (key (Or.inr hi) (Or.inl hjn)).elim
          | exact (key (Or.inr hi) (Or.inr hjn)).elim
          | exact (key (Or.inl hjn) (Or.inl hi)).elim
          | exact (key (Or.inl hjn) (Or.inr hi)).elim
          | exact (key (Or.inr hjn) (Or.inl hi)).elim
          | exact (key (Or.inr hjn) (Or.inr hi)).elim
      have e : u j / u i - algebraMap K F (-1) = (u j + u i) / u i := by
        rw [map_neg, map_one]
        field_simp [hu i]
        ring
      rw [e]
      exact hlt _ hsum
  · refine ⟨0, ?_⟩
    rw [map_zero, sub_zero]
    exact hlt _ (lt_of_le_of_ne (Finset.le_sup (f := fun i => S.finsuppStrictBound (u i)) (Finset.mem_univ j))
      hjn)

theorem primrecSuccEqMax_2 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (S : DualNumberInProof 2 K F D) (δ : F → F) (b : Fin 4 → F) (m : Γ) (hm : m ≠ 0)
    (hb : ∀ i, S.finsuppStrictBound (b i) = m) :
    primrecSucc (maxInProof D S.finsuppStrictBound δ b) = 0 ∧ logHeightLeFinrank_2 (maxInProof D S.finsuppStrictBound δ b) = logHeightLeFinrank_2 (S.finsuppStrictBound (pointSubmodule_2 D δ b 0)) ^ 4 := by
  obtain ⟨hmul, hdivImpl, hpowImpl, hnn, hz, -⟩ := aNeZero_9
  have hpos : 0 < logHeightLeFinrank_2 m := lt_of_le_of_ne (hnn m) (fun h => hm ((hz m).1 h.symm))
  have hc : ¬ S.finsuppStrictBound (b 0) < S.finsuppStrictBound (b 1) := by rw [hb, hb]; exact lt_irrefl _
  have hnA := mIdentity_43 S.finsuppStrictBound b m hb
  refine ⟨?_, ?_⟩
  · unfold maxInProof
    rw [hnA, ← hb 0, ← map_pow, ← Valuation.map_div]
    exact S.hPrimrecSuccEqZero _
  · unfold maxInProof
    rw [if_neg hc, hnA, hdivImpl, hpowImpl, map_mul, map_mul, map_pow, hmul, hmul, hpowImpl, hb 0, hb 1]
    field_simp

theorem powLeMatrix_35 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (L Θ : Γ)
    (hN : Arithmetic.FourTermFunctionFields.PrimrecSuccOneCondition u S L Θ) (hZImpl : Arithmetic.FourTermFunctionFields.DirPrimrecSuccCondition u S Θ) :
    MatrixAlgCondition u S → S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ matrixInProof_43 D S.finsuppStrictBound S.δ0 u := by
  intro hM
  have inlInr := hN
  obtain ⟨-, -, hFrameIdentity_4, hEdge_9, hTBound_3, ⟨-, h01Impl, argumentInProof_16, -⟩, -⟩ := inlInr
  obtain ⟨hmul, -, hpowImpl, hnn, hz, -, -, hmax, -, hle, -, habs, hap, -⟩ := aNeZero_9
  obtain ⟨ValuationSubringRelativeInequality, hna, aevalInProof_81⟩ := habs F S.finsuppStrictBound
  have hallImpl := sumUnivFourLinearCombinationEq S u hu.eq hu.ne h01Impl hM
  have hAlgebraMapEqBy_5 : ∀ i, S.finsuppStrictBound (existsFrameFlat u i) = maxCoordinateValuation S.finsuppStrictBound u := by
    intro i
    fin_cases i <;> simp [existsFrameFlat, hallImpl]
  have hLtIrreflStrictBound : sumIdentityUnfoldEq S.finsuppStrictBound u = u := by simp [sumIdentityUnfoldEq, hallImpl]
  have hSwapApplyDef_6 : sumIdentityUnfoldEq S.finsuppStrictBound (existsFrameFlat u) = existsFrameFlat u := by simp [sumIdentityUnfoldEq, hAlgebraMapEqBy_5]
  have hn0Impl : maxCoordinateValuation S.finsuppStrictBound u ≠ 0 := by
    rw [← hallImpl 0]
    exact (Valuation.ne_zero_iff _).2 (hu.ne 0)
  obtain ⟨ht1Impl, hValuePos_26, hValueNeZero_35, hOneStrictBound_3, hb⟩ := sqrtStrictBound_3 K F D u hu S L Θ hN hZImpl
  rw [hLtIrreflStrictBound] at hb argumentInProof_16
  obtain ⟨-, -, factInProof_2⟩ := hb u (by simp)
  obtain ⟨-, -, hIsRatBound⟩ := hb (existsFrameFlat u) (by simp)
  rw [oneIdentity_411 S.finsuppStrictBound u _ hn0Impl hallImpl] at factInProof_2
  rw [oneIdentity_411 S.finsuppStrictBound (existsFrameFlat u) _ hn0Impl hAlgebraMapEqBy_5] at hIsRatBound
  obtain ⟨hlam, htA, -, -, -⟩ := factInProof_2
  obtain ⟨-, hEquivEqMul, hZModEqSpan, -, -⟩ := hIsRatBound
  have hc' : ¬ logHeightLeFinrank_2 (S.finsuppStrictBound (existsFrameFlat u 0)) < logHeightLeFinrank_2 (S.finsuppStrictBound (existsFrameFlat u 1)) := by
    rw [hAlgebraMapEqBy_5, hAlgebraMapEqBy_5]
    exact lt_irrefl _
  simp only [one_mul] at htA hEquivEqMul hZModEqSpan
  rw [if_neg hc'] at hZModEqSpan
  have h2 : S.finsuppStrictBound 2 < 1 := by simpa using S.small
  obtain ⟨-, hsG, -, -, -, hMatrixGt_2⟩ := addStrictBound_31 D S.finsuppStrictBound S.δ0 u Θ hu.ne (hu.off 0 1 (by decide))
    hlam h2 hFrameIdentity_4 hTBound_3 (valueNeZero_586 K F) (by rw [hallImpl, hallImpl]) (hallImpl 3) argumentInProof_16 hEdge_9
  have hSwapApplyDef_18 : logHeightLeFinrank_2 (maxCoordinateValuation S.finsuppStrictBound u) ≠ 0 := fun h => hn0Impl ((hz _).1 h)
  have hSwapApplyDef_26 := hMatrixGt_2 (ltOfLeOfLtZeroLeLt_2 S _ _ (by rw [hallImpl 1]; exact h01Impl))
  rw [hallImpl 1, hallImpl 3, div_self hSwapApplyDef_18, Real.sqrt_one, mul_one] at hSwapApplyDef_26
  have hPowBound_86 : MaxCondition_41 ValuationSubringRelativeInequality S.δ0 := by
    have h := hap F S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity
    rwa [show (fun g => logHeightLeFinrank_2 (S.finsuppStrictBound g)) = ⇑ValuationSubringRelativeInequality from funext fun g => (aevalInProof_81 g).symm] at h
  have hD := pointSubmoduleLeMax_10 D ValuationSubringRelativeInequality hna S.δ0 hPowBound_86 u hu.eq hu.ne (fun i => by rw [aevalInProof_81, aevalInProof_81, hallImpl, hallImpl])
    hlam
  simp only [← aevalInProof_81] at htA hEquivEqMul hZModEqSpan hsG hSwapApplyDef_26 hValueNeZero_35 hOneStrictBound_3 ht1Impl
  set θ := Real.sqrt (logHeightLeFinrank_2 Θ) with eNNRealOfReal_14
  set κ := zilberPinkHeightsIdentity (ValuationSubringRelativeInequality 2) θ with hLogIdentity_6
  have hValueNonneg_22 : 0 ≤ κ := le_trans hValuePos_26.le (le_trans (le_max_right _ _) (le_max_left _ _))
  have ht0Impl : 0 < ValuationSubringRelativeInequality 2 := hValueNeZero_35.2
  have hOneLeExp : θ < 1 := hValueNeZero_35.1
  have sinInProof_6 : κ * θ < 1 := by nlinarith
  have hMulIdentity_410 : κ * θ < θ := by nlinarith
  have hneg : ∀ x, ValuationSubringRelativeInequality (-x) = ValuationSubringRelativeInequality x := fun x => AbsoluteValue.map_neg ValuationSubringRelativeInequality x
  have hsub : ∀ x y r, ValuationSubringRelativeInequality x ≤ r → ValuationSubringRelativeInequality y ≤ r → ValuationSubringRelativeInequality (x - y) ≤ r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans (max_le hx (by rwa [hneg]))
  have hInrEqRename : ∀ x y r, ValuationSubringRelativeInequality x < r → ValuationSubringRelativeInequality y < r → ValuationSubringRelativeInequality (x - y) < r := fun x y r hx hy => by
    rw [sub_eq_add_neg]
    exact (hna _ _).trans_lt (max_lt hx (by rwa [hneg]))
  have hdd : ValuationSubringRelativeInequality (D (tA D (existsFrameFlat u)) / lam D u) ≤ κ * θ := by
    have e : D (tA D (existsFrameFlat u)) / lam D u =
        -(adjoinEqA D (existsFrameFlat u) 1 - tA D (existsFrameFlat u) - tA D (existsFrameFlat u) ^ 2) := by
      rw [adjoinEqA, lamIdentity_78 D u (hu.ne 1) (hu.ne 3), div_neg]
      ring
    rw [e, hneg]
    refine hsub _ _ _ (hsub _ _ _ hZModEqSpan hEquivEqMul) ?_
    rw [AbsoluteValue.map_pow]
    nlinarith [ValuationSubringRelativeInequality.nonneg (tA D (existsFrameFlat u))]
  have hU : ValuationSubringRelativeInequality (u 1 / u 3) = 1 := by
    rw [map_div₀, aevalInProof_81, aevalInProof_81, hallImpl, hallImpl, div_self hSwapApplyDef_18]
  have hc1 : ValuationSubringRelativeInequality (1 + tA D u + tA D (existsFrameFlat u)) = 1 := by
    have hlt1 : ValuationSubringRelativeInequality (tA D u + tA D (existsFrameFlat u)) < ValuationSubringRelativeInequality 1 := by
      rw [AbsoluteValue.map_one]
      exact lt_of_le_of_lt ((hna _ _).trans (max_le htA hEquivEqMul)) sinInProof_6
    rw [add_assoc, IsNonarchimedean.add_eq_left_of_lt hneg hlt1 hna, AbsoluteValue.map_one]
  set Y := pointSubmodule_2 D S.δ0 u 0 with hAlgebraMapEqAeval
  set Y' := pointSubmodule_2 D S.δ0 (existsFrameFlat u) 0 with updateLimUnder
  set M := normLeBoundedContinuousFunction D S.δ0 (u 1 / u 3) ((u 0 + u 1) / u 3) with hMdefImpl
  have hY : ValuationSubringRelativeInequality 2 * θ ≤ max (ValuationSubringRelativeInequality Y) (ValuationSubringRelativeInequality Y') := by
    by_contra hcon
    push Not at hcon
    have hHahnSeriesIdentity := lt_of_le_of_lt (le_max_left _ _) hcon
    have hOneIdentity_12 := lt_of_le_of_lt (le_max_right _ _) hcon
    have e : (1 + tA D u + tA D (existsFrameFlat u)) * M =
        u 1 / u 3 * Y - Y' - (u 0 + u 1) / u 3 * (Y + Y') -
          (u 1 / u 3 * Y - Y' - (1 + tA D u + tA D (existsFrameFlat u)) * M -
            (u 0 + u 1) / u 3 * (Y + Y')) := by ring
    have hlt : ValuationSubringRelativeInequality ((1 + tA D u + tA D (existsFrameFlat u)) * M) < ValuationSubringRelativeInequality 2 * θ := by
      rw [e]
      refine hInrEqRename _ _ _ (hInrEqRename _ _ _ (hInrEqRename _ _ _ ?_ hOneIdentity_12) ?_) ?_
      · rw [AbsoluteValue.map_mul, hU, one_mul]
        exact hHahnSeriesIdentity
      · rw [AbsoluteValue.map_mul]
        have h3 : ValuationSubringRelativeInequality (Y + Y') < ValuationSubringRelativeInequality 2 * θ := (hna _ _).trans_lt (max_lt hHahnSeriesIdentity hOneIdentity_12)
        have hs1 : ValuationSubringRelativeInequality ((u 0 + u 1) / u 3) ≤ 1 := hsG.trans sinInProof_6.le
        calc _ ≤ 1 * ValuationSubringRelativeInequality (Y + Y') := mul_le_mul_of_nonneg_right hs1 (ValuationSubringRelativeInequality.nonneg _)
          _ < _ := by rw [one_mul]; exact h3
      · refine hD.trans_lt (mul_lt_mul_of_pos_left ?_ ht0Impl)
        exact (max_le (max_le htA hEquivEqMul) (max_le hsG hdd)).trans_lt hMulIdentity_410
    rw [AbsoluteValue.map_mul, hc1, one_mul, hSwapApplyDef_26] at hlt
    exact lt_irrefl _ hlt
  have hyuImpl := primrecSuccEqMax_2 D S S.δ0 u _ hn0Impl hallImpl
  have hya := primrecSuccEqMax_2 D S S.δ0 (existsFrameFlat u) _ hn0Impl hAlgebraMapEqBy_5
  have hyyImpl : matrixInProof_43 D S.finsuppStrictBound S.δ0 u = max (maxInProof D S.finsuppStrictBound S.δ0 u) (maxInProof D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) := by
    simp only [matrixInProof_43, maxMatrix, hLtIrreflStrictBound, hSwapApplyDef_6]
  have hT0Impl : 0 ≤ ValuationSubringRelativeInequality 2 * θ := mul_nonneg ht0Impl.le hValuePos_26.le
  have hMatrixEqBy_41 : (ValuationSubringRelativeInequality 2 * θ) ^ 4 ≤ logHeightLeFinrank_2 (matrixInProof_43 D S.finsuppStrictBound S.δ0 u) := by
    rw [hyyImpl, hmax, hyuImpl.2, hya.2, ← aevalInProof_81, ← aevalInProof_81]
    rcases le_max_iff.1 hY with h | h
    · exact (pow_le_pow_left₀ hT0Impl h 4).trans (le_max_left _ _)
    · exact (pow_le_pow_left₀ hT0Impl h 4).trans (le_max_right _ _)
  have hAlgOfSizeEqBy_8 : logHeightLeFinrank_2 (S.finsuppStrictBound 2 ^ 4 * Θ ^ 2) = (ValuationSubringRelativeInequality 2 * θ) ^ 4 := by
    rw [hmul, hpowImpl, hpowImpl, ← aevalInProof_81, mul_pow, show θ ^ 4 = (θ ^ 2) ^ 2 by ring, eNNRealOfReal_14,
      Real.sq_sqrt (hnn Θ)]
  have hPowEqPowPos_34 : 0 < (ValuationSubringRelativeInequality 2 * θ) ^ 4 := pow_pos (mul_pos ht0Impl hValuePos_26) 4
  have hL0Impl : S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at hAlgOfSizeEqBy_8
    linarith
  have hR0Impl : matrixInProof_43 D S.finsuppStrictBound S.δ0 u ≠ 0 := by
    intro h
    rw [h, (hz 0).2 rfl] at hMatrixEqBy_41
    linarith
  have hPrimrecSuccEqDivOne : primrecSucc (S.finsuppStrictBound 2 ^ 4 * Θ ^ 2) = 0 := by
    have memComplSingletonIff : S.finsuppStrictBound 2 ^ 4 ≠ 0 := left_ne_zero_of_mul hL0Impl
    rw [primrecSuccIdentity_132 _ _ memComplSingletonIff (pow_ne_zero _ hFrameIdentity_4), ← map_pow, S.hPrimrecSuccEqZero, pow_two,
      primrecSuccIdentity_132 _ _ hFrameIdentity_4 hFrameIdentity_4, hEdge_9]
    rfl
  have hPrimrecSuccIdentity_36 : primrecSucc (matrixInProof_43 D S.finsuppStrictBound S.δ0 u) = 0 := by
    rw [hyyImpl]
    rcases max_choice (maxInProof D S.finsuppStrictBound S.δ0 u) (maxInProof D S.finsuppStrictBound S.δ0 (existsFrameFlat u)) with h | h <;> rw [h]
    · exact hyuImpl.1
    · exact hya.1
  exact hle _ _ hL0Impl hR0Impl (by rw [hPrimrecSuccEqDivOne, hPrimrecSuccIdentity_36]) (hAlgOfSizeEqBy_8 ▸ hMatrixEqBy_41)

theorem maxIdentity_168 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x x0 ε : F) (ω M : ℝ) (hω : 0 ≤ ω) (hε : N ε = 1) (h : ω * N (x - ε * x0) ≤ M) :
    max (ω * N x) M = max (ω * N x0) M := by
  have h0 : N (ε * x0) = N x0 := by rw [N.map_mul, hε, one_mul]
  have h1 : N x ≤ max (N (x - ε * x0)) (N x0) := by
    have := hN (x - ε * x0) (ε * x0)
    rwa [sub_add_cancel, h0] at this
  have h2 : N x0 ≤ max (N (x - ε * x0)) (N x) := by
    have := hN (ε * x0 - x) x
    rwa [sub_add_cancel, h0, N.map_sub] at this
  apply le_antisymm
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h1 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)
  · apply max_le _ (le_max_right _ _)
    rcases le_max_iff.mp h2 with h3 | h3
    · exact le_max_of_le_right ((mul_le_mul_of_nonneg_left h3 hω).trans h)
    · exact le_max_of_le_left (mul_le_mul_of_nonneg_left h3 hω)

theorem oneIdentity_324 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N 7 = 1 := by
  have h8Impl : N 8 < 1 := by
    have e : (8 : F) = 2 ^ 3 := by norm_num
    rw [e, map_pow]
    exact pow_lt_one₀ (N.nonneg 2) h2 (by norm_num)
  have ha := hN 7 (-8)
  have hb := hN 8 (-1)
  have e1 : (7 : F) + -8 = -1 := by norm_num
  have e2 : (8 : F) + -1 = 7 := by norm_num
  rw [e1] at ha
  rw [e2] at hb
  simp only [AbsoluteValue.map_neg, AbsoluteValue.map_one] at ha hb
  apply le_antisymm (hb.trans (max_le h8Impl.le le_rfl))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem addEqOne_18 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (x : F) (hx : N x < 1) : N (1 + x) = 1 := by
  have ha := hN (1 + x) (-x)
  have hb := hN 1 x
  rw [add_neg_cancel_right, N.map_neg, N.map_one] at ha
  rw [N.map_one] at hb
  apply le_antisymm (hb.trans (max_le le_rfl hx.le))
  rcases le_max_iff.mp ha with h | h
  · exact h
  · linarith

theorem mulBoundInProof_483 (e X t θ κ ω M : ℝ) (hω : 0 ≤ ω) (ht : 0 ≤ t) (hκ : 0 ≤ κ)
    (he : e ≤ t * X) (hX : ω * X ≤ κ * θ) (hM : t * θ ≤ M) : ω * e ≤ κ * M := by
  calc ω * e ≤ ω * (t * X) := mul_le_mul_of_nonneg_left he hω
    _ = t * (ω * X) := by ring
    _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left hX ht
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hκ

theorem addLeM_3 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (a b : F) (ω M : ℝ) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M := by
  rcases le_max_iff.mp (hN a b) with h | h
  · exact (mul_le_mul_of_nonneg_left h hω).trans ha
  · exact (mul_le_mul_of_nonneg_left h hω).trans hb

theorem subringIdentityIdentity_183 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : subringIdentity D (g * h) = subringIdentity D g + subringIdentity D h := by
  unfold subringIdentity
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring


theorem maxIdentity_109 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : MaxCondition_41 N δ)
    (hLe_2 : MaxCondition_41 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (h01Impl : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (ht1Impl : t < 1) (hθ : 0 < θ)
    (hValueNeZero_35 : θ < 1 ∧ 0 < t) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (hScIdentity_4 : 0 ≤ ω')
    (hS : PairFilterLogUpdateCommData N D δ b ω ω' t θ κ) (hS' : PairFilterLogUpdateCommData N D δ (existsFrameFlat b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4)) (hπ : π = 1 ∨ (π = Equiv.swap 0 1 ∧ N (b 0) = N (b 1))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) :
    max (ω * N (pointSubmodule_2 D δ' (b ∘ π) c)) (κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ) =
      max (ω * N (pointSubmodule_2 D δ b (arithmeticInProof_306 N b))) (κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ) := by
  obtain ⟨hl, htA, hzcImpl, hSwapApplyDef_34, -⟩ := hS
  obtain ⟨φ, hφ⟩ := hφ
  have hBd := (maxSubringIdentity D N hN δ hδ).2.2.2.2.2.1 δ' φ
  have ht0Impl : 0 ≤ t := by rw [← ht]; exact N.nonneg 2
  have h7 : N 7 = 1 := oneIdentity_324 N hN (by rw [ht]; exact ht1Impl)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · rw [map_div₀, N.map_one, h7]; norm_num
    · rw [N.map_zero]; norm_num
  have flipCondition_12 : t * θ ≤ SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := le_max_left _ _
  have hErrBound : ∀ e X : ℝ, e ≤ t * X → ω * X ≤ κ * θ → ω * e ≤ κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ :=
    fun e X he hX => mulBoundInProof_483 e X t θ κ ω _ hω ht0Impl hValueNonneg_22 he hX flipCondition_12
  have hmax : ∀ A B : ℝ, ω * A ≤ κ * θ → ω * B ≤ κ * θ → ω * max A B ≤ κ * θ := by
    intro A B hA hB
    rw [mul_max_of_nonneg _ _ hω]
    exact max_le hA hB
  rcases lt_or_eq_of_le h01Impl with hlt | heq
  · have primrecSuccPolynomial : π = 1 := by
      rcases hπ with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    have hc7 : c = 1 / 7 := by
      rcases hc with h | ⟨-, h⟩
      · exact h
      · exact absurd h (ne_of_lt hlt)
    subst primrecSuccPolynomial hc7
    rw [if_pos hlt] at hzcImpl
    have hcyImpl : arithmeticInProof_306 N b = 1 / 7 := by unfold arithmeticInProof_306; rw [if_pos hlt]
    rw [Equiv.Perm.coe_one, Function.comp_id, hcyImpl]
    apply maxIdentity_168 N hN _ _ 1 ω _ hω N.map_one
    rw [one_mul]
    have hB := hBd b (1 / 7) hφ hb hl hc1
    rw [ht] at hB
    exact hErrBound _ _ hB (hmax _ _ htA hzcImpl)
  obtain ⟨hLeOfLtIdentity, hPowEqPowLePowRight_44⟩ := hSwapApplyDef_34 heq
  rw [if_neg (not_lt.mpr heq.ge)] at hzcImpl
  have hcyImpl : arithmeticInProof_306 N b = 0 := by unfold arithmeticInProof_306; rw [if_neg (not_lt.mpr heq.ge)]
  have hPowEqBy_492 : N (tA D b ^ 2) ≤ N (tA D b) := by
    rw [map_pow]; nlinarith [N.nonneg (tA D b)]
  have hComapIdentity_3 : ∀ c : F, N c ≤ 1 → N (c - 1) ≤ 1 := by
    intro c hc
    have := hN c (-1)
    rw [← sub_eq_add_neg, N.map_neg, N.map_one] at this
    exact this.trans (max_le hc le_rfl)
  have hMulEqBy_263 : ∀ c : F, N c ≤ 1 → ω * N (adjoinEqA D b c) ≤ κ * θ := by
    intro c hc
    have e : adjoinEqA D b c = adjoinEqA D b 1 + (c - 1) * tA D b ^ 2 := by unfold adjoinEqA; ring
    rw [e]
    have h1 : N ((c - 1) * tA D b ^ 2) ≤ N (tA D b) := by
      rw [N.map_mul]
      calc N (c - 1) * N (tA D b ^ 2) ≤ 1 * N (tA D b ^ 2) :=
            mul_le_mul_of_nonneg_right (hComapIdentity_3 c hc) (N.nonneg _)
        _ ≤ N (tA D b) := by rw [one_mul]; exact hPowEqBy_492
    calc ω * N (adjoinEqA D b 1 + (c - 1) * tA D b ^ 2)
        ≤ ω * max (N (adjoinEqA D b 1)) (N (tA D b)) :=
          mul_le_mul_of_nonneg_left ((hN _ _).trans (max_le_max le_rfl h1)) hω
      _ ≤ κ * θ := hmax _ _ hzcImpl htA
  rw [hcyImpl]
  rcases hπ with primrecSuccPolynomial | ⟨hSurjectiveEqIdeal, -⟩
  · subst primrecSuccPolynomial
    rw [Equiv.Perm.coe_one, Function.comp_id]
    apply maxIdentity_168 N hN _ _ 1 ω _ hω N.map_one
    have e : pointSubmodule_2 D δ' b c - 1 * pointSubmodule_2 D δ b 0 =
        (pointSubmodule_2 D δ' b c - pointSubmodule_2 D δ b c) + c * tA D b * (2 * mvPolynomialInProof_56 D δ b) := by unfold pointSubmodule_2; ring
    rw [e]
    apply addLeM_3 N hN _ _ ω _ hω
    · have hB := hBd b c hφ hb hl hc1
      rw [ht] at hB
      exact hErrBound _ _ hB (hmax _ _ htA (hMulEqBy_263 c hc1))
    · apply hErrBound _ (N (tA D b)) _ htA
      rw [N.map_mul (c * tA D b), N.map_mul c]
      have := mul_le_mul (mul_le_mul_of_nonneg_right hc1 (N.nonneg (tA D b))) hPowEqPowLePowRight_44
        (N.nonneg _) (mul_nonneg zero_le_one (N.nonneg _))
      calc N c * N (tA D b) * N (2 * mvPolynomialInProof_56 D δ b) ≤ 1 * N (tA D b) * t := this
        _ = t * N (tA D b) := by ring
  · subst hSurjectiveEqIdeal
    have hu1 : N (1 + tA D b) = 1 := addEqOne_18 N hN _ hLeOfLtIdentity
    have h1t : 1 + tA D b ≠ 0 := by
      intro h; rw [h, N.map_zero] at hu1; norm_num at hu1
    obtain ⟨hCt, hCz⟩ := (equivIdentity_56 D δ b c hb hl).2.1 h1t
    have hb' : ∀ i, (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) i ≠ 0 := fun i => hb _
    have hl' : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) ≠ 0 := by
      have e1 : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 1 = b 0 := by simp
      have e3Impl : (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) 3 = b 3 := by
        simp [Equiv.swap_apply_of_ne_of_ne]
      have hlam : lam D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) = subringIdentity D (b 0 / b 3) := by
        unfold lam; rw [e1, e3Impl]
      have hq : b 0 / b 3 = b 0 / b 1 * (b 1 / b 3) := by
        field_simp [hb 1, hb 3]
      have htlImpl : subringIdentity D (b 0 / b 1) = tA D b * lam D b := by
        unfold tA; rw [div_mul_cancel₀ _ hl]
      rw [hlam, hq, subringIdentityIdentity_183 D _ _ (div_ne_zero (hb 0) (hb 1)) (div_ne_zero (hb 1) (hb 3)),
        htlImpl]
      change tA D b * lam D b + lam D b ≠ 0
      have e : tA D b * lam D b + lam D b = lam D b * (1 + tA D b) := by ring
      rw [e]
      exact mul_ne_zero hl h1t
    have hEquivEqMul : ω * N (tA D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1))) ≤ κ * θ := by
      rw [hCt, N.map_neg, map_div₀, hu1, div_one]; exact htA
    have hZModEqSpan : ω * N (adjoinEqA D (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) ≤ κ * θ := by
      rw [hCz]
      have h1 : N (-(adjoinEqA D b 1 / (1 + tA D b) ^ 3)) = N (adjoinEqA D b 1) := by
        rw [N.map_neg, map_div₀, map_pow, hu1, one_pow, div_one]
      have h2 : N ((c - 1) * (tA D b / (1 + tA D b)) ^ 2) ≤ N (tA D b) := by
        rw [div_pow, N.map_mul, map_div₀, map_pow N (1 + tA D b) 2, hu1, one_pow, div_one]
        calc N (c - 1) * N (tA D b ^ 2) ≤ 1 * N (tA D b ^ 2) :=
              mul_le_mul_of_nonneg_right (hComapIdentity_3 c hc1) (N.nonneg _)
          _ ≤ N (tA D b) := by rw [one_mul]; exact hPowEqBy_492
      calc ω * N (-(adjoinEqA D b 1 / (1 + tA D b) ^ 3) + (c - 1) * (tA D b / (1 + tA D b)) ^ 2)
          ≤ ω * max (N (adjoinEqA D b 1)) (N (tA D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [h1]; exact max_le_max le_rfl h2)) hω
        _ ≤ κ * θ := hmax _ _ hzcImpl htA
    have hDt : ω * N (D (tA D b) / lam D b) ≤ κ * θ := by
      have e : D (tA D b) / lam D b = adjoinEqA D b 0 + -tA D b := by unfold adjoinEqA; ring
      rw [e]
      calc ω * N (adjoinEqA D b 0 + -tA D b) ≤ ω * max (N (adjoinEqA D b 0)) (N (tA D b)) :=
            mul_le_mul_of_nonneg_left ((hN _ _).trans (by rw [N.map_neg])) hω
        _ ≤ κ * θ := hmax _ _ (hMulEqBy_263 0 (by rw [N.map_zero]; norm_num)) htA
    have hε : N (-1 / (1 + tA D b) ^ 2) = 1 := by
      rw [map_div₀, N.map_neg, N.map_one, map_pow, hu1]; norm_num
    have hE := pointSubmoduleLeMax_8 D N hN δ hδ b 0 c hb hl hLeOfLtIdentity hc1 (by nlinarith)
    have hB := hBd _ c hφ hb' hl' hc1
    rw [ht] at hE hB
    apply maxIdentity_168 N hN _ _ (-1 / (1 + tA D b) ^ 2) ω _ hω hε
    have e : pointSubmodule_2 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - -1 / (1 + tA D b) ^ 2 * pointSubmodule_2 D δ b 0 =
        (pointSubmodule_2 D δ' (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c - pointSubmodule_2 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c) +
        (pointSubmodule_2 D δ (b ∘ ⇑(Equiv.swap (0 : Fin 4) 1)) c +
          (pointSubmodule_2 D δ b 0 - 2 * mvPolynomialInProof_56 D δ b * (D (tA D b) / (lam D b * (1 + tA D b)) + (0 + c) * tA D b)) /
            (1 + tA D b) ^ 2) +
        2 * mvPolynomialInProof_56 D δ b * (D (tA D b) / (lam D b * (1 + tA D b)) + (0 + c) * tA D b) /
          (1 + tA D b) ^ 2 := by
      ring
    rw [e]
    apply addLeM_3 N hN _ _ ω _ hω
    apply addLeM_3 N hN _ _ ω _ hω
    · exact hErrBound _ _ hB (hmax _ _ hEquivEqMul hZModEqSpan)
    · exact hErrBound _ _ hE (hmax _ _ htA hZModEqSpan)
    · apply hErrBound _ (max (N (D (tA D b) / lam D b)) (N (tA D b))) _ (hmax _ _ hDt htA)
      rw [map_div₀, map_pow, hu1, one_pow, div_one, N.map_mul]
      have hX : N (D (tA D b) / (lam D b * (1 + tA D b)) + (0 + c) * tA D b) ≤
          max (N (D (tA D b) / lam D b)) (N (tA D b)) := by
        refine (hN _ _).trans (max_le_max ?_ ?_)
        · rw [← div_div, map_div₀, hu1, div_one]
        · rw [zero_add, N.map_mul]
          calc N c * N (tA D b) ≤ 1 * N (tA D b) :=
                mul_le_mul_of_nonneg_right hc1 (N.nonneg _)
            _ = N (tA D b) := one_mul _
      exact mul_le_mul hPowEqPowLePowRight_44 hX (N.nonneg _) ht0Impl

theorem maxIdentity_124 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (x y : F) (hω : 0 ≤ ω) (h : ω * N (x - y) ≤ M) :
    max (ω * N x) M = max (ω * N y) M := by
  have h1 : N x ≤ max (N y) (N (x - y)) := by
    have := hN y (x - y); rwa [add_sub_cancel] at this
  have h2 : N y ≤ max (N x) (N (x - y)) := by
    have := hN x (-(x - y)); rwa [neg_sub, add_sub_cancel, AbsoluteValue.map_sub] at this
  have k1Impl : ω * N x ≤ max (ω * N y) M :=
    (mul_le_mul_of_nonneg_left h1 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  have k2Impl : ω * N y ≤ max (ω * N x) M :=
    (mul_le_mul_of_nonneg_left h2 hω).trans (by
      rw [mul_max_of_nonneg _ _ hω]; exact max_le_max le_rfl h)
  apply le_antisymm
  · exact max_le k1Impl (le_max_right _ _)
  · exact max_le k2Impl (le_max_right _ _)

theorem addLeM_10 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a + b) ≤ M :=
  (mul_le_mul_of_nonneg_left (hN a b) hω).trans (by
    rw [mul_max_of_nonneg _ _ hω]; exact max_le ha hb)

theorem mulLeM_11 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (ω M : ℝ) (a b : F) (hω : 0 ≤ ω) (ha : ω * N a ≤ M) (hb : ω * N b ≤ M) :
    ω * N (a - b) ≤ M := by
  rw [sub_eq_add_neg]
  exact addLeM_10 N hN ω M a (-b) hω ha (by rwa [AbsoluteValue.map_neg])

theorem subEqAdd_15 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (s : F) (hs : N s < 1) : N (1 - s) = 1 ∧ N (1 + s) = 1 := by
  have key : ∀ r : F, N r < 1 → N (1 + r) = 1 := by
    intro r hr
    have a1 : N (1 + r) ≤ 1 := (hN 1 r).trans (by rw [map_one]; exact max_le le_rfl hr.le)
    have a2 : (1 : ℝ) ≤ max (N (1 + r)) (N r) := by
      have := hN (1 + r) (-r)
      rwa [add_neg_cancel_right, map_one, AbsoluteValue.map_neg] at this
    rcases le_max_iff.mp a2 with h | h
    · exact le_antisymm a1 h
    · exact absurd h (not_le.mpr hr)
  refine ⟨?_, key s hs⟩
  rw [sub_eq_add_neg]; exact key (-s) (by rwa [AbsoluteValue.map_neg])

theorem oneIdentity_406 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N)
    (h2 : N 2 < 1) : N (1 / 7) = 1 := by
  have h8Impl : N (2 * 2 * 2) < 1 := by
    rw [map_mul, map_mul]
    have := N.nonneg 2
    nlinarith [mul_le_mul_of_nonneg_left h2.le this]
  have h7 : N 7 = 1 := by
    have e : (7 : F) = -(1 - 2 * 2 * 2) := by norm_num
    rw [e, AbsoluteValue.map_neg]; exact (subEqAdd_15 N hN _ h8Impl).1
  rw [map_div₀, map_one, h7, div_one]

theorem subringIdentityIdentity_61 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (x y : F) (hx : x ≠ 0) (hy : y ≠ 0) : subringIdentity D (x / y) = subringIdentity D x - subringIdentity D y := by
  have h : D x = x / y * D y + y * D (x / y) := by
    have := D.leibniz (x / y) y
    rwa [div_mul_cancel₀ x hy, smul_eq_mul, smul_eq_mul] at this
  unfold subringIdentity
  rw [h]
  field_simp
  ring

theorem mulBoundInProof_333 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω κ θ t M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (hValueNonneg_22 : 0 ≤ κ) (hθ : 0 < θ) (he : ω * N e ≤ κ * θ) (hf : N f ≤ t)
    (hM : t * θ ≤ M) : ω * N (e * f) ≤ κ * M := by
  rw [map_mul, ← mul_assoc]
  have h0 : 0 ≤ ω * N e := mul_nonneg hω (N.nonneg _)
  calc ω * N e * N f ≤ κ * θ * t := mul_le_mul he hf (N.nonneg _) (by positivity)
    _ = κ * (t * θ) := by ring
    _ ≤ κ * M := mul_le_mul_of_nonneg_left hM hValueNonneg_22

theorem mulLeM_12 {F : Type} [Field F] (N : AbsoluteValue F ℝ) (ω M : ℝ) (e f : F)
    (hω : 0 ≤ ω) (he : ω * N e ≤ M) (hf : N f ≤ 1) : ω * N (e * f) ≤ M := by
  rw [map_mul, ← mul_assoc]
  calc ω * N e * N f ≤ ω * N e * 1 :=
        mul_le_mul_of_nonneg_left hf (mul_nonneg hω (N.nonneg _))
    _ = ω * N e := mul_one _
    _ ≤ M := he

theorem equivIdentity_25 {F : Type} (b : Fin 4 → F) :
    (b ∘ Equiv.swap (2 : Fin 4) 3) 0 = b 0 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 1 = b 1 ∧
    (b ∘ Equiv.swap (2 : Fin 4) 3) 2 = b 3 ∧ (b ∘ Equiv.swap (2 : Fin 4) 3) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem arithmeticEq_33 {F : Type} (b : Fin 4 → F) :
    existsFrameFlat b 0 = b 2 ∧ existsFrameFlat b 1 = b 3 ∧ existsFrameFlat b 2 = b 0 ∧ existsFrameFlat b 3 = b 1 := by
  simp [existsFrameFlat]

theorem mvPolynomialEqMul_30 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (δ : F → F) (u : Fin 4 → F) (hu : ∀ i, u i ≠ 0) (hl : lam D u ≠ 0) (h2 : (2 : F) ≠ 0) :
    2 * mvPolynomialInProof_56 D δ u = δ (u 0 / u 1) / (u 0 / u 1) - δ (u 1 / u 3) / (u 1 / u 3) * tA D u := by
  have hl' := hl
  unfold lam subringIdentity at hl'
  unfold mvPolynomialInProof_56 jjImpl symbol tA lam subringIdentity
  have h0 := hu 0; have h1 := hu 1; have h3 := hu 3
  have hD : D (u 1 / u 3) ≠ 0 := by
    intro h; apply hl'; rw [h, zero_div]
  field_simp

theorem lamIdentity_118 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (h01Impl : N (b 0) ≤ N (b 1)) (t θ κ ω ω' : ℝ)
    (ht : N 2 = t) (ht1Impl : t < 1) (hθ : 0 < θ) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω)
    (hScIdentity_4 : 0 ≤ ω') (hS : PairFilterLogUpdateCommData N D δ b ω ω' t θ κ) (hS' : PairFilterLogUpdateCommData N D δ (existsFrameFlat b) ω' ω t θ κ)
    (h23 : N (b 2) = N (b 3)) (c : F) (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1)))
    (h2 : (2 : F) ≠ 0) :
    lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = lam D b * (1 - subringIdentity D (b 2 / b 3) / lam D b) ∧
    N (subringIdentity D (b 2 / b 3) / lam D b) < 1 ∧
    tA D (b ∘ Equiv.swap (2 : Fin 4) 3) = tA D b / (1 - subringIdentity D (b 2 / b 3) / lam D b) ∧
    (∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ) ∧
    ω * N (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
      pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) ≤ κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
  obtain ⟨hl, hSt, hLogLeZ, hByIdentity_113, hAddEqLinearCombination_2⟩ := hS
  obtain ⟨-, hCells_3, hEvalDistinct_2, hHS_6, -⟩ := hS'
  obtain ⟨hSwapApplyDef_30, hSwapApplyDef_32⟩ := hAddEqLinearCombination_2 h23
  have ac := arithmeticEq_33 b
  have equivPerm := equivIdentity_25 b
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have hSwapApplyDef_17 : N (existsFrameFlat b 0) = N (existsFrameFlat b 1) := by rw [ac.1, ac.2.1, h23]
  have hSwapApplyDef_5 := (hHS_6 hSwapApplyDef_17).1
  have hL' : lam D (existsFrameFlat b) = -lam D b := by
    unfold lam
    rw [ac.2.1, ac.2.2.2, subringIdentityIdentity_61 D _ _ (hb 3) (hb 1), subringIdentityIdentity_61 D _ _ (hb 1) (hb 3)]
    ring
  have hEquivEqMul : tA D (existsFrameFlat b) = -(subringIdentity D (b 2 / b 3) / lam D b) := by
    unfold tA; rw [hL', ac.1, ac.2.1, div_neg]
  have hSubringIdentityIdentity_5 : D (subringIdentity D (b 2 / b 3) / lam D b) / lam D b =
      adjoinEqA D (existsFrameFlat b) 1 + subringIdentity D (b 2 / b 3) / lam D b - (subringIdentity D (b 2 / b 3) / lam D b) ^ 2 := by
    unfold adjoinEqA; rw [hEquivEqMul, hL', map_neg, neg_div_neg_eq]; ring
  have hLamIdentity_25 : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
      lam D b * (1 - subringIdentity D (b 2 / b 3) / lam D b) := by
    have e : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = subringIdentity D (b 1 / b 2) := by
      unfold lam; rw [equivPerm.2.1, equivPerm.2.2.2]
    rw [e, mul_sub, mul_one, mul_div_cancel₀ _ hl, subringIdentityIdentity_61 D _ _ (hb 1) (hb 2)]
    unfold lam
    rw [subringIdentityIdentity_61 D _ _ (hb 1) (hb 3), subringIdentityIdentity_61 D _ _ (hb 2) (hb 3)]
    ring
  have hZInProof : t * θ ≤ SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := le_max_left _ _
  have hAddEqCeilLtAddOne_4 : arithmeticInProof_306 N (existsFrameFlat b) = 0 := by
    unfold arithmeticInProof_306; simp only [hSwapApplyDef_17, lt_self_iff_false, ↓reduceIte]
  have hElimSubmoduleIdentity : ω' * N (pointSubmodule_2 D δ (existsFrameFlat b) 0) ≤ SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
    unfold SubgroupEquivSubmoduleCondition; rw [hAddEqCeilLtAddOne_4]; exact (le_max_right _ _).trans (le_max_right _ _)
  generalize hL : lam D b = L at *
  generalize htBImpl : subringIdentity D (b 2 / b 3) / L = tB at *
  generalize hT : tA D b = T at *
  have hAbsoluteValueIdentity_3 : N tB < 1 := by rw [hEquivEqMul, AbsoluteValue.map_neg] at hSwapApplyDef_5; exact hSwapApplyDef_5
  obtain ⟨hu1, -⟩ := subEqAdd_15 N hN tB hAbsoluteValueIdentity_3
  have hNeInProof : 1 - tB ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hu2 : N ((1 - tB) ^ 2) = 1 := by rw [map_pow, hu1, one_pow]
  have h7 := oneIdentity_406 N hN (ht ▸ ht1Impl)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have hNeZeroIffExists_2 : ω' * N tB ≤ κ * θ := by
    have := hCells_3; rwa [hEquivEqMul, AbsoluteValue.map_neg] at this
  have hPowEqBy_454 : ω' * N (tB ^ 2) ≤ κ * θ := by
    rw [pow_two]; exact mulLeM_12 N _ _ _ _ hScIdentity_4 hNeZeroIffExists_2 hAbsoluteValueIdentity_3.le
  have hz' : ω' * N (adjoinEqA D (existsFrameFlat b) 1) ≤ κ * θ := by
    have := hEvalDistinct_2; simp only [hSwapApplyDef_17, lt_self_iff_false, ↓reduceIte] at this; exact this
  have hDerivativeEqPos : ω' * N (D tB / L) ≤ κ * θ := by
    rw [hSubringIdentityIdentity_5]
    exact mulLeM_11 N hN _ _ _ _ hScIdentity_4 (addLeM_10 N hN _ _ _ _ hScIdentity_4 hz' hNeZeroIffExists_2) hPowEqBy_454
  have hC3 : ∀ x, tA D (b ∘ Equiv.swap (2 : Fin 4) 3) = T / (1 - tB) ∧
      adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) x =
        (adjoinEqA D b x - T * tB + T * (D tB / L) / (1 - tB)) / (1 - tB) ^ 2 := by
    intro x
    have := (equivIdentity_56 D δ b x hb (by rw [hL]; exact hl)).2.2.1
    rw [hL, htBImpl, hT] at this
    exact this hNeInProof
  have hEquivEqBy_4 : ω * N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
    rw [(hC3 0).1, map_div₀, hu1, div_one]; exact hSt
  have hzb : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) → ω * N (adjoinEqA D b x) ≤ κ * θ := by
    intro x hx
    by_cases he : N (b 0) = N (b 1)
    · have hx1 : N x ≤ 1 := by
        rcases hx with rfl | ⟨-, h⟩
        · exact hc1
        · exact h
      have hz1Impl := hLogLeZ
      simp only [he, lt_self_iff_false, ↓reduceIte] at hz1Impl
      have coefficientNormInProof := (hByIdentity_113 he).1
      have e : adjoinEqA D b x = adjoinEqA D b 1 + T * ((x - 1) * T) := by unfold adjoinEqA; rw [hT]; ring
      rw [e]
      refine addLeM_10 N hN _ _ _ _ hω hz1Impl (mulLeM_12 N _ _ _ _ hω hSt ?_)
      rw [map_mul]
      have : N (x - 1) ≤ 1 := by
        rw [sub_eq_add_neg]
        exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hx1 le_rfl)
      nlinarith [N.nonneg (x - 1), N.nonneg T]
    · have hx' : x = c := hx.resolve_right (fun h => he h.1)
      have hc' : c = 1 / 7 := hc.resolve_right (fun h => he h.2)
      have hlt : N (b 0) < N (b 1) := lt_of_le_of_ne h01Impl he
      have hz1Impl := hLogLeZ
      simp only [hlt, ↓reduceIte] at hz1Impl
      rw [hx', hc']; exact hz1Impl
  have hzzImpl : ∀ x, (x = c ∨ (N (b 0) = N (b 1) ∧ N x ≤ 1)) →
      ω * N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) x) ≤ κ * θ := by
    intro x hx
    rw [(hC3 x).2, map_div₀, hu2, div_one]
    refine addLeM_10 N hN _ _ _ _ hω (mulLeM_11 N hN _ _ _ _ hω (hzb x hx)
      (mulLeM_12 N _ _ _ _ hω hSt hAbsoluteValueIdentity_3.le)) ?_
    rw [mul_div_assoc, map_mul, map_div₀, hu1, div_one, ← mul_assoc]
    calc ω * N T * N (D tB / L) ≤ κ * ω' * N (D tB / L) :=
          mul_le_mul_of_nonneg_right hSwapApplyDef_32 (N.nonneg _)
      _ = κ * (ω' * N (D tB / L)) := by ring
      _ ≤ κ * (κ * θ) := mul_le_mul_of_nonneg_left hDerivativeEqPos hValueNonneg_22
      _ ≤ 1 * (κ * θ) := mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hValueNonneg_22 hθ.le)
      _ = κ * θ := one_mul _
  have hF := pointSubmoduleLeMax_5 D N hN δ hδ b c hb (by rw [hL]; exact hl) (by rw [hL, htBImpl]; exact hAbsoluteValueIdentity_3)
    hc1 h2
  rw [hL, htBImpl, hT] at hF
  have sumFinsuppEquivProdFinsuppInProof_2 := (maxSubringIdentity D N hN δ hδ).2.2.2.2.2.2 b hb (by rw [hL]; exact hl)
  rw [hL, htBImpl] at sumFinsuppEquivProdFinsuppInProof_2
  have hMatrixGt_2 : ω' * N (normLeBoundedContinuousFunction D δ (b 1 / b 3) tB) ≤ SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
    have e : normLeBoundedContinuousFunction D δ (b 1 / b 3) tB =
        (normLeBoundedContinuousFunction D δ (b 1 / b 3) tB + pointSubmodule_2 D δ (existsFrameFlat b) 0) - pointSubmodule_2 D δ (existsFrameFlat b) 0 := by ring
    rw [e]
    refine mulLeM_11 N hN _ _ _ _ hScIdentity_4 ?_ hElimSubmoduleIdentity
    calc ω' * N (normLeBoundedContinuousFunction D δ (b 1 / b 3) tB + pointSubmodule_2 D δ (existsFrameFlat b) 0)
        ≤ ω' * (t * max (N tB) (N (D tB / L))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left sumFinsuppEquivProdFinsuppInProof_2 hScIdentity_4
      _ = t * max (ω' * N tB) (ω' * N (D tB / L)) := by
          rw [← mul_max_of_nonneg _ _ hScIdentity_4]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hNeZeroIffExists_2 hDerivativeEqPos) t0
      _ ≤ t * θ := mul_le_mul_of_nonneg_left (by nlinarith) t0
      _ ≤ _ := hZInProof
  have hPowIdentity_9 : ω * N (T * normLeBoundedContinuousFunction D δ (b 1 / b 3) tB / (1 - tB) ^ 2) ≤
      κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
    rw [map_div₀, hu2, div_one, map_mul, ← mul_assoc]
    calc ω * N T * N (normLeBoundedContinuousFunction D δ (b 1 / b 3) tB) ≤ κ * ω' * N (normLeBoundedContinuousFunction D δ (b 1 / b 3) tB) :=
          mul_le_mul_of_nonneg_right hSwapApplyDef_32 (N.nonneg _)
      _ = κ * (ω' * N (normLeBoundedContinuousFunction D δ (b 1 / b 3) tB)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hMatrixGt_2 hValueNonneg_22
  have hSubIdentity_3 : ω * N (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - pointSubmodule_2 D δ b c / (1 - tB) -
        T * normLeBoundedContinuousFunction D δ (b 1 / b 3) tB / (1 - tB) ^ 2 -
        normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c - tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
    calc _ ≤ ω * (t * max (N T) (N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
          rw [← ht]; exact mul_le_mul_of_nonneg_left hF hω
      _ = t * max (ω * N T) (ω * N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
          rw [← mul_max_of_nonneg _ _ hω]; ring
      _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hSt (hzzImpl c (Or.inl rfl))) t0
      _ = κ * (t * θ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hZInProof hValueNonneg_22
  have hlast : ω * N (normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
      (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c - tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤
      κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
    rw [mul_comm (normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
    exact mulBoundInProof_333 N ω κ θ t _ _ _ hω hValueNonneg_22 hθ
      (mulLeM_11 N hN _ _ _ _ hω (hzzImpl c (Or.inl rfl)) hEquivEqBy_4) hSwapApplyDef_30 hZInProof
  have hcc : ω * N ((pointSubmodule_2 D δ b c - pointSubmodule_2 D δ b (arithmeticInProof_306 N b)) / (1 - tB)) ≤
      κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
    rw [map_div₀, hu1, div_one]
    unfold arithmeticInProof_306
    by_cases hlt : N (b 0) < N (b 1)
    · have hc' : c = 1 / 7 := hc.resolve_right (fun h => (ne_of_lt hlt) h.2)
      simp only [hlt, ↓reduceIte, hc', sub_self, map_zero, mul_zero]
      exact mul_nonneg hValueNonneg_22 (le_trans (mul_nonneg t0 hθ.le) hZInProof)
    · have he : N (b 0) = N (b 1) := le_antisymm h01Impl (not_lt.mp hlt)
      simp only [hlt, ↓reduceIte]
      have e : pointSubmodule_2 D δ b c - pointSubmodule_2 D δ b 0 = T * (c * (2 * mvPolynomialInProof_56 D δ b)) := by
        unfold pointSubmodule_2; rw [hT]; ring
      rw [e]
      refine mulBoundInProof_333 N ω κ θ t _ _ _ hω hValueNonneg_22 hθ hSt ?_ hZInProof
      rw [map_mul]
      calc N c * N (2 * mvPolynomialInProof_56 D δ b) ≤ 1 * t := mul_le_mul hc1 (hByIdentity_113 he).2 (N.nonneg _) zero_le_one
        _ = t := one_mul t
  refine ⟨hLamIdentity_25, hAbsoluteValueIdentity_3, (hC3 0).1, hzzImpl, ?_⟩
  have e : pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - tB) =
      (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - pointSubmodule_2 D δ b c / (1 - tB) -
        T * normLeBoundedContinuousFunction D δ (b 1 / b 3) tB / (1 - tB) ^ 2 -
        normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
          (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c - tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
      (pointSubmodule_2 D δ b c - pointSubmodule_2 D δ b (arithmeticInProof_306 N b)) / (1 - tB) +
      T * normLeBoundedContinuousFunction D δ (b 1 / b 3) tB / (1 - tB) ^ 2 +
      normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) *
              (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c - tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
    ring
  rw [e]
  exact addLeM_10 N hN _ _ _ _ hω (addLeM_10 N hN _ _ _ _ hω
    (addLeM_10 N hN _ _ _ _ hω hSubIdentity_3 hcc) hPowIdentity_9) hlast

theorem equivIdentity_48 {F : Type} (b : Fin 4 → F) :
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 1 = b 0 ∧
    ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) 3 = b 2 := by
  simp [Equiv.swap_apply_def]

theorem mvPolynomialLeT {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ : F → F) (hδ : MaxCondition_41 N δ)
    (b : Fin 4 → F) (hb : ∀ i, b i ≠ 0) (t : ℝ) (ht : N 2 = t) (hl : lam D b ≠ 0)
    (hl2Impl : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0)
    (hT : tA D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 - subringIdentity D (b 2 / b 3) / lam D b) = tA D b)
    (coefficientNormInProof : N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ 1) (hj : N (2 * mvPolynomialInProof_56 D δ b) ≤ t)
    (hm : N (normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) ≤ t) :
    N (2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t := by
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  by_cases h2 : (2 : F) = 0
  · rw [h2, zero_mul, map_zero]; exact t0
  have equivPerm := equivIdentity_25 b
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have e1 := mvPolynomialEqMul_30 D δ b hb hl h2
  have e2 := mvPolynomialEqMul_30 D δ _ hb2 hl2Impl h2
  rw [equivPerm.1, equivPerm.2.1, equivPerm.2.2.2] at e2
  have h0 := hb 0; have h1 := hb 1; have h2' := hb 2; have h3 := hb 3
  have hl' := hl
  unfold lam subringIdentity at hl'
  have hD : D (b 1 / b 3) ≠ 0 := fun h => hl' (by rw [h, zero_div])
  have hMatrixGt_2 : normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3) =
      δ (b 2 / b 3) / (b 2 / b 3) -
        δ (b 1 / b 3) / (b 1 / b 3) * (subringIdentity D (b 2 / b 3) / lam D b) := by
    unfold normLeBoundedContinuousFunction lam subringIdentity
    field_simp
    try ring
  have hE : δ (b 1 / b 3) / (b 1 / b 3) - δ (b 1 / b 2) / (b 1 / b 2) -
      δ (b 2 / b 3) / (b 2 / b 3) =
      (δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)) := by
    field_simp
    try ring
  have key : 2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) = 2 * mvPolynomialInProof_56 D δ b +
      tA D (b ∘ Equiv.swap (2 : Fin 4) 3) * (normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3)) +
      tA D (b ∘ Equiv.swap (2 : Fin 4) 3) *
        ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
          (b 1 / b 2 * (b 2 / b 3))) := by
    rw [e1, e2, hMatrixGt_2, ← hT]
    linear_combination tA D (b ∘ Equiv.swap (2 : Fin 4) 3) * hE
  have hd := hδ.2.1 (b 1 / b 2) (b 2 / b 3)
  rw [show b 1 / b 2 * (b 2 / b 3) = b 1 / b 3 by field_simp, ht] at hd
  have hEb : N ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
      (b 1 / b 2 * (b 2 / b 3))) ≤ t := by
    rw [map_div₀, div_le_iff₀ (N.pos (mul_ne_zero (div_ne_zero h1 h2') (div_ne_zero h2' h3))),
      map_mul]
    exact hd
  rw [key]
  refine (hN _ _).trans (max_le ((hN _ _).trans (max_le hj ?_)) ?_)
  · rw [map_mul]
    nlinarith [N.nonneg (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg (normLeBoundedContinuousFunction D δ (b 1 / b 3) (b 2 / b 3) / (b 2 / b 3))]
  · rw [map_mul]
    nlinarith [N.nonneg (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)),
      N.nonneg ((δ (b 1 / b 3) - b 1 / b 2 * δ (b 2 / b 3) - b 2 / b 3 * δ (b 1 / b 2)) /
        (b 1 / b 2 * (b 2 / b 3)))]

theorem maxIdentity_96 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (N : AbsoluteValue F ℝ) (hN : IsNonarchimedean N) (δ δ' : F → F) (hδ : MaxCondition_41 N δ)
    (hLe_2 : MaxCondition_41 N δ') (hφ : ∃ φ : F, ∀ g, N (δ' g - δ g - φ * D g) ≤ N 2 * N g)
    (b : Fin 4 → F) (hs : ∑ i, b i = 0) (hb : ∀ i, b i ≠ 0) (h01Impl : N (b 0) ≤ N (b 1))
    (h23 : N (b 2) ≤ N (b 3)) (t θ κ ω ω' : ℝ) (ht : N 2 = t) (ht1Impl : t < 1) (hθ : 0 < θ)
    (hValueNeZero_35 : θ < 1 ∧ 0 < t) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ < 1) (hω : 0 ≤ ω) (hScIdentity_4 : 0 ≤ ω')
    (hS : PairFilterLogUpdateCommData N D δ b ω ω' t θ κ) (hS' : PairFilterLogUpdateCommData N D δ (existsFrameFlat b) ω' ω t θ κ)
    (π : Equiv.Perm (Fin 4))
    (hπ : (π = Equiv.swap 2 3 ∧ N (b 2) = N (b 3)) ∨
      (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ N (b 0) = N (b 1) ∧ N (b 2) = N (b 3))) (c : F)
    (hc : c = 1 / 7 ∨ (c = 0 ∧ N (b 0) = N (b 1))) (h2 : (2 : F) ≠ 0) :
    max (ω * N (pointSubmodule_2 D δ' (b ∘ π) c)) (κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ) =
      max (ω * N (pointSubmodule_2 D δ b (arithmeticInProof_306 N b))) (κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ) := by
  obtain ⟨φ, hφ⟩ := hφ
  have t0 : 0 ≤ t := ht ▸ N.nonneg 2
  have h7 := oneIdentity_406 N hN (ht ▸ ht1Impl)
  have hc1 : N c ≤ 1 := by
    rcases hc with rfl | ⟨rfl, -⟩
    · exact h7.le
    · simp
  have hZInProof : t * θ ≤ SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := le_max_left _ _
  have h23 : N (b 2) = N (b 3) := by rcases hπ with ⟨-, h⟩ | ⟨-, -, h⟩ <;> exact h
  obtain ⟨hLamIdentity_25, hAbsoluteValueIdentity_3, hSwapApplyDef_35, hzzImpl, polynomialPadicAlgCl_2⟩ :=
    lamIdentity_118 D N hN δ hδ b hb h01Impl t θ κ ω ω' ht ht1Impl hθ hValueNonneg_22 hκ hω hScIdentity_4 hS hS' h23 c hc h2
  have hl := hS.1
  obtain ⟨hu1, -⟩ := subEqAdd_15 N hN _ hAbsoluteValueIdentity_3
  have hNeInProof : 1 - subringIdentity D (b 2 / b 3) / lam D b ≠ 0 := fun h => by
    rw [h, map_zero] at hu1; exact zero_ne_one hu1
  have hl2Impl : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := by rw [hLamIdentity_25]; exact mul_ne_zero hl hNeInProof
  have hb2 : ∀ i, (b ∘ Equiv.swap (2 : Fin 4) 3) i ≠ 0 := fun i => hb _
  have hEquivIdentity_21 : N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) = N (tA D b) := by
    rw [hSwapApplyDef_35, map_div₀, hu1, div_one]
  have hEquivIdentity_25 : ω * N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by rw [hEquivIdentity_21]; exact hS.2.1
  have integerInProof_24 := (maxSubringIdentity D N hN δ hδ).2.2.2.2.2.1 δ' φ
  rcases hπ with ⟨rfl, -⟩ | ⟨rfl, hSwapApplyDef_31, -⟩
  · have hErrBound : ω * N (pointSubmodule_2 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
        pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) ≤ κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
      have e : pointSubmodule_2 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c -
          pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b) =
          (pointSubmodule_2 D δ' (b ∘ Equiv.swap (2 : Fin 4) 3) c - pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c) +
          (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) := by ring
      rw [e]
      refine addLeM_10 N hN _ _ _ _ hω ?_ polynomialPadicAlgCl_2
      calc _ ≤ ω * (t * max (N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c))) := by
            rw [← ht]; exact mul_le_mul_of_nonneg_left (integerInProof_24 _ c hφ hb2 hl2Impl hc1) hω
        _ = t * max (ω * N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)))
              (ω * N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) c)) := by
            rw [← mul_max_of_nonneg _ _ hω]; ring
        _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le hEquivIdentity_25 (hzzImpl c (Or.inl rfl))) t0
        _ = κ * (t * θ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hZInProof hValueNonneg_22
    rw [maxIdentity_124 N hN ω _ _ _ hω hErrBound, map_div₀, hu1, div_one]
  · have hcomp : b ∘ ⇑(Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)) =
        (b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1 := by
      funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
    rw [hcomp]
    have equivPerm := equivIdentity_25 b
    have hEquivIdentity_15 := equivIdentity_48 b
    have hT2Impl : N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) < 1 := hEquivIdentity_21 ▸ (hS.2.2.2.1 hSwapApplyDef_31).1
    obtain ⟨-, hv1⟩ := subEqAdd_15 N hN _ hT2Impl
    have hne1 : 1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3) ≠ 0 := fun h => by
      rw [h, map_zero] at hv1; exact zero_ne_one hv1
    have hv2Impl : N ((1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) = 1 := by
      rw [map_pow, hv1, one_pow]
    have submoduleMatrix_8 := (equivIdentity_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c hb2 hl2Impl).2.1 hne1
    have hEquivIdentity_19 : ω * N (adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) 1) ≤ κ * θ :=
      hzzImpl 1 (Or.inr ⟨hSwapApplyDef_31, by simp⟩)
    have hq : ω * N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ κ * θ := by
      rw [map_div₀, hv1, div_one]; exact hEquivIdentity_25
    have hqnImpl : N (tA D (b ∘ Equiv.swap (2 : Fin 4) 3) /
        (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) ≤ 1 := by
      rw [map_div₀, hv1, div_one]; exact hT2Impl.le
    have hcmImpl : N (c - 1) ≤ 1 := by
      rw [sub_eq_add_neg]
      exact (hN _ _).trans (by rw [AbsoluteValue.map_neg, map_one]; exact max_le hc1 le_rfl)
    have hEquivBound_2 : ω * N (adjoinEqA D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) ≤
        κ * θ := by
      rw [submoduleMatrix_8.2]
      refine addLeM_10 N hN _ _ _ _ hω ?_ ?_
      · rw [AbsoluteValue.map_neg, map_div₀, map_pow, hv1, one_pow, div_one]; exact hEquivIdentity_19
      · rw [show (c - 1) * (tA D (b ∘ Equiv.swap (2 : Fin 4) 3) /
            (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) ^ 2 =
            tA D (b ∘ Equiv.swap (2 : Fin 4) 3) / (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) *
            ((c - 1) * (tA D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)))) by ring]
        refine mulLeM_12 N _ _ _ _ hω hq ?_
        rw [map_mul]; nlinarith [N.nonneg (c - 1), N.nonneg (tA D (b ∘ Equiv.swap (2 : Fin 4) 3) /
              (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)))]
    have hEquivBound : ω * N (tA D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1)) ≤
        κ * θ := by
      rw [submoduleMatrix_8.1, AbsoluteValue.map_neg]; exact hq
    have realInProof_36 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
        lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) := by
      have e1 : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) =
          subringIdentity D (b 0 / b 2) := by unfold lam; rw [hEquivIdentity_15.1, hEquivIdentity_15.2]
      have e2 : tA D (b ∘ Equiv.swap (2 : Fin 4) 3) =
          subringIdentity D (b 0 / b 1) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
        unfold tA; rw [equivPerm.1, equivPerm.2.1]
      have e3Impl : lam D (b ∘ Equiv.swap (2 : Fin 4) 3) = subringIdentity D (b 1 / b 2) := by
        unfold lam; rw [equivPerm.2.1, equivPerm.2.2.2]
      rw [e1, e2, mul_add, mul_one, mul_div_cancel₀ _ hl2Impl, e3Impl, subringIdentityIdentity_61 D _ _ (hb 0) (hb 2),
        subringIdentityIdentity_61 D _ _ (hb 1) (hb 2), subringIdentityIdentity_61 D _ _ (hb 0) (hb 1)]
      ring
    have hLamDistinct : lam D ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) ≠ 0 := by
      rw [realInProof_36]; exact mul_ne_zero hl2Impl hne1
    have coeffInProof_53 : ∀ i, ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) i ≠ 0 :=
      fun i => hb _
    have hj2 : N (2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ t :=
      mvPolynomialLeT D N hN δ hδ b hb t ht hl hl2Impl (by rw [hSwapApplyDef_35, div_mul_cancel₀ _ hNeInProof])
        hT2Impl.le (hS.2.2.2.1 hSwapApplyDef_31).2 (hS.2.2.2.2 h23).1
    have hE := pointSubmoduleLeMax_8 D N hN δ hδ (b ∘ Equiv.swap (2 : Fin 4) 3) c c hb2 hl2Impl hT2Impl hc1
      (N.pos h2)
    have hbrImpl : ω * N (D (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
        (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) * (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
        (c + c) * tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ≤ κ * θ := by
      refine addLeM_10 N hN _ _ _ _ hω ?_ ?_
      · rw [← div_div, map_div₀, hv1, div_one]
        have e : D (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) / lam D (b ∘ Equiv.swap (2 : Fin 4) 3) =
            adjoinEqA D (b ∘ Equiv.swap (2 : Fin 4) 3) 1 - tA D (b ∘ Equiv.swap (2 : Fin 4) 3) -
              tA D (b ∘ Equiv.swap (2 : Fin 4) 3) * tA D (b ∘ Equiv.swap (2 : Fin 4) 3) := by
          unfold adjoinEqA; ring
        rw [e]
        exact mulLeM_11 N hN _ _ _ _ hω (mulLeM_11 N hN _ _ _ _ hω hEquivIdentity_19 hEquivIdentity_25)
          (mulLeM_12 N _ _ _ _ hω hEquivIdentity_25 hT2Impl.le)
      · rw [mul_comm (c + c)]
        refine mulLeM_12 N _ _ _ _ hω hEquivIdentity_25 ((hN _ _).trans (max_le hc1 hc1))
    have hErrBound : ω * N (pointSubmodule_2 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
        -(pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
          (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) ≤ κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
      have e : pointSubmodule_2 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
          -(pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
            (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 =
          (pointSubmodule_2 D δ' ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c -
            pointSubmodule_2 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c) +
          (pointSubmodule_2 D δ ((b ∘ Equiv.swap (2 : Fin 4) 3) ∘ Equiv.swap (0 : Fin 4) 1) c +
            (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c - 2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) /
              (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2) +
          2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) *
              (D (tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
                (lam D (b ∘ Equiv.swap (2 : Fin 4) 3) *
                  (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3))) +
                (c + c) * tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) /
              (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 -
          (pointSubmodule_2 D δ (b ∘ Equiv.swap (2 : Fin 4) 3) c -
            pointSubmodule_2 D δ b (arithmeticInProof_306 N b) / (1 - subringIdentity D (b 2 / b 3) / lam D b)) /
              (1 + tA D (b ∘ Equiv.swap (2 : Fin 4) 3)) ^ 2 := by ring
      rw [e]
      have hsmImpl : ∀ z a a' : F, N z ≤ N 2 * max (N a) (N a') →
          ω * N a ≤ κ * θ → ω * N a' ≤ κ * θ → ω * N z ≤ κ * SubgroupEquivSubmoduleCondition N D δ b ω ω' t θ := by
        intro z a a' h ha ha'
        calc ω * N z ≤ ω * (t * max (N a) (N a')) := by
              rw [← ht]; exact mul_le_mul_of_nonneg_left h hω
          _ = t * max (ω * N a) (ω * N a') := by rw [← mul_max_of_nonneg _ _ hω]; ring
          _ ≤ t * (κ * θ) := mul_le_mul_of_nonneg_left (max_le ha ha') t0
          _ = κ * (t * θ) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hZInProof hValueNonneg_22
      refine mulLeM_11 N hN _ _ _ _ hω (addLeM_10 N hN _ _ _ _ hω
        (addLeM_10 N hN _ _ _ _ hω ?_ ?_) ?_) ?_
      · exact hsmImpl _ _ _ (integerInProof_24 _ c hφ coeffInProof_53 hLamDistinct hc1) hEquivBound hEquivBound_2
      · exact hsmImpl _ _ _ hE hEquivIdentity_25 hEquivBound_2
      · rw [map_div₀, hv2Impl, div_one, mul_comm (2 * mvPolynomialInProof_56 D δ (b ∘ Equiv.swap (2 : Fin 4) 3))]
        exact mulBoundInProof_333 N ω κ θ t _ _ _ hω hValueNonneg_22 hθ hbrImpl hj2 hZInProof
      · rw [map_div₀, hv2Impl, div_one]; exact polynomialPadicAlgCl_2
    rw [maxIdentity_124 N hN ω _ _ _ hω hErrBound, map_div₀, hv2Impl, div_one, AbsoluteValue.map_neg,
      map_div₀, hu1, div_one]


theorem bIdentity_43 {F : Type} (b : Fin 4 → F) : existsFrameFlat (existsFrameFlat b) = b := by
  funext i; fin_cases i <;> rfl

theorem finCasesEquivEq_6 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    sumIdentityUnfoldEq w (existsFrameFlat b) = existsFrameFlat (sumIdentityUnfoldEq w b) := by
  funext i
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    fin_cases i <;> simp [sumIdentityUnfoldEq, existsFrameFlat, h1, h3, Equiv.swap_apply_def]

theorem permIdentity_3 {F : Type} [Field F] (w : Valuation F Γ) (v : Fin 4 → F) :
    (∃ σ : Perm (Fin 4), sumIdentityUnfoldEq w v = v ∘ σ) ∧ ∃ σ : Perm (Fin 4), existsFrameFlat (sumIdentityUnfoldEq w v) = v ∘ σ := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), sumIdentityUnfoldEq w v = v ∘ σ := ⟨_ * _, rfl⟩
  refine ⟨⟨σ, hσ⟩, σ * (Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3), ?_⟩
  have e : existsFrameFlat (sumIdentityUnfoldEq w v) =
      sumIdentityUnfoldEq w v ∘ ⇑(Equiv.swap (0 : Fin 4) 2 * Equiv.swap (1 : Fin 4) 3 : Perm (Fin 4)) := by
    funext i; fin_cases i <;> simp [existsFrameFlat, Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  rw [e, hσ]; rfl

theorem iffPushNegLtOfLeOfLt {F : Type} [Field F] (w : Valuation F Γ) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (a b : F) : w a < w b ↔ logHeightLeFinrank_2 (w a) < logHeightLeFinrank_2 (w b) := by
  obtain ⟨-, -, -, h0, hz, -, hlt, -, -, hHmono_21, -⟩ := aNeZero_9
  refine ⟨fun hab => ?_, hlt _ _⟩
  by_contra hc
  push_neg at hc
  have hb : w b ≠ 0 := (lt_of_le_of_lt zero_le hab).ne'
  by_cases ha : w a = 0
  · rw [ha, (hz 0).mpr rfl] at hc
    exact hb ((hz _).mp (le_antisymm hc (h0 _)))
  · exact absurd (hHmono_21 _ _ hb ha (by rw [subgroupZMod_3, subgroupZMod_3]) hc) (not_le.mpr hab)

theorem equivSwapApplyDefLe {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    w (sumIdentityUnfoldEq w b 0) ≤ w (sumIdentityUnfoldEq w b 1) ∧ w (sumIdentityUnfoldEq w b 2) ≤ w (sumIdentityUnfoldEq w b 3) := by
  by_cases h1 : w (b 1) < w (b 0) <;> by_cases h3 : w (b 3) < w (b 2) <;>
    simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def] <;>
    exact ⟨by first | exact h1.le | exact not_lt.mp h1, by first | exact h3.le | exact not_lt.mp h3⟩

theorem maxIdentity_155 (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max (a ^ 4) (b ^ 4) = max a b ^ 4 := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ ha h 4)]
  · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hb h 4)]

theorem valueNonneg_440 {F : Type} [Field F] (w : Valuation F Γ) (b : Fin 4 → F) :
    0 ≤ wt w b := by
  obtain ⟨-, -, -, h0, -⟩ := aNeZero_9
  exact div_nonneg (Real.rpow_nonneg (mul_nonneg (h0 _) (h0 _)) _) (Real.rpow_nonneg (h0 _) _)

theorem maxEqPointSubmodule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w : Valuation F Γ) (δ : F → F) (v : Fin 4 → F) :
    logHeightLeFinrank_2 (maxInProof D w δ v) =
      (wt w v * logHeightLeFinrank_2 (w (pointSubmodule_2 D δ v (if w (v 0) < w (v 1) then 1 / 7 else 0)))) ^ 4 := by
  obtain ⟨hmul, hdivImpl, hpowImpl, h0, -⟩ := aNeZero_9
  have hx := mul_nonneg (h0 (w (v 0))) (h0 (w (v 1)))
  have hy := h0 (maxCoordinateValuation w v)
  have e1 : ((logHeightLeFinrank_2 (w (v 0)) * logHeightLeFinrank_2 (w (v 1))) ^ (1 / 4 : ℝ)) ^ 4 = logHeightLeFinrank_2 (w (v 0)) * logHeightLeFinrank_2 (w (v 1)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  have e2 : (logHeightLeFinrank_2 (maxCoordinateValuation w v) ^ (1 / 2 : ℝ)) ^ 4 = logHeightLeFinrank_2 (maxCoordinateValuation w v) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]; norm_num
  unfold maxInProof wt
  rw [hdivImpl, map_mul, map_mul, map_pow, hmul, hmul, hpowImpl, hpowImpl, mul_pow, div_pow, e1, e2]
  ring

theorem equivIdentity_27 {F : Type} [Field F] (w w' : Valuation F Γ)
    (heightLeFinrank : ∀ g, logHeightLeFinrank_2 (w' g) = logHeightLeFinrank_2 (w g)) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), sumIdentityUnfoldEq w' b = sumIdentityUnfoldEq w b ∘ π ∧
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 0)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 2)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 0)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 1)) ∧
          logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 2)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 3))))) := by
  obtain ⟨-, -, -, -, -, hmono, hlt, -⟩ := aNeZero_9
  have hA : ∀ i j, w (b i) < w (b j) → w' (b i) < w' (b j) := fun i j h =>
    hlt _ _ (by rw [heightLeFinrank, heightLeFinrank]; exact (iffPushNegLtOfLeOfLt w subgroupZMod_3 _ _).mp h)
  have hB : ∀ i j, w' (b i) < w' (b j) → ¬ w (b i) < w (b j) →
      logHeightLeFinrank_2 (w (b i)) = logHeightLeFinrank_2 (w (b j)) := fun i j h h' => by
    have e1 := hmono _ _ h.le
    rw [heightLeFinrank, heightLeFinrank] at e1
    exact le_antisymm e1 (hmono _ _ (not_lt.mp h'))
  by_cases h1 : w (b 1) < w (b 0)
  · have h1Impl := hA _ _ h1
    by_cases h3 : w (b 3) < w (b 2)
    · have h3Impl := hA _ _ h3
      exact ⟨1, by funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl], Or.inl (Or.inl rfl)⟩
    · by_cases h3Impl : w' (b 3) < w' (b 2)
      · have e := hB _ _ h3Impl h3
        exact ⟨Equiv.swap 2 3, by
          funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl, Equiv.swap_apply_def],
          Or.inr (Or.inl ⟨rfl, by simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
      · exact ⟨1, by funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl], Or.inl (Or.inl rfl)⟩
  · by_cases h1Impl : w' (b 1) < w' (b 0)
    · have e1 := hB _ _ h1Impl h1
      by_cases h3 : w (b 3) < w (b 2)
      · have h3Impl := hA _ _ h3
        exact ⟨Equiv.swap 0 1, by
          funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl, Equiv.swap_apply_def],
          Or.inl (Or.inr ⟨rfl, by simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
      · by_cases h3Impl : w' (b 3) < w' (b 2)
        · have e := hB _ _ h3Impl h3
          exact ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl, Equiv.swap_apply_def],
            Or.inr (Or.inr ⟨rfl, by simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def, e1],
              by simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨Equiv.swap 0 1, by
            funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl, Equiv.swap_apply_def],
            Or.inl (Or.inr ⟨rfl, by simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def, e1]⟩)⟩
    · by_cases h3 : w (b 3) < w (b 2)
      · have h3Impl := hA _ _ h3
        exact ⟨1, by funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl], Or.inl (Or.inl rfl)⟩
      · by_cases h3Impl : w' (b 3) < w' (b 2)
        · have e := hB _ _ h3Impl h3
          exact ⟨Equiv.swap 2 3, by
            funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl, Equiv.swap_apply_def],
            Or.inr (Or.inl ⟨rfl, by simp [sumIdentityUnfoldEq, h1, h3, Equiv.swap_apply_def, e]⟩)⟩
        · exact ⟨1, by funext i; fin_cases i <;> simp [sumIdentityUnfoldEq, h1, h1Impl, h3, h3Impl],
            Or.inl (Or.inl rfl)⟩

theorem equivEqPointSubmodule {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (w w' : Valuation F Γ) (heightLeFinrank : ∀ g, logHeightLeFinrank_2 (w' g) = logHeightLeFinrank_2 (w g)) (subgroupZMod_3 : ∀ g, primrecSucc (w g) = 0)
    (δ' : F → F) (b : Fin 4 → F) :
    ∃ π : Perm (Fin 4), ∃ c : F,
      ((π = 1 ∨ (π = Equiv.swap 0 1 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 0)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 1)))) ∨
       ((π = Equiv.swap 2 3 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 2)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 3))) ∨
        (π = Equiv.swap 0 1 * Equiv.swap 2 3 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 0)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 1)) ∧
          logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 2)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 3))))) ∧
      (c = 1 / 7 ∨ (c = 0 ∧ logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 0)) = logHeightLeFinrank_2 (w (sumIdentityUnfoldEq w b 1)))) ∧
      logHeightLeFinrank_2 (maxInProof D w' δ' (sumIdentityUnfoldEq w' b)) = (wt w (sumIdentityUnfoldEq w b) * logHeightLeFinrank_2 (w (pointSubmodule_2 D δ' (sumIdentityUnfoldEq w b ∘ π) c))) ^ 4 := by
  obtain ⟨-, -, -, -, -, hmono, -, -, -, -, -, -, -, hnA, -⟩ := aNeZero_9
  obtain ⟨π, hNormEqPadicAlgCl, hπ⟩ := equivIdentity_27 w w' heightLeFinrank subgroupZMod_3 b
  have hs' := (equivSwapApplyDefLe w' b).1
  rw [hNormEqPadicAlgCl] at hs'
  set B := sumIdentityUnfoldEq w b with hBdefImpl
  have hMulMemAdjoin : logHeightLeFinrank_2 (w' (B (π 0))) * logHeightLeFinrank_2 (w' (B (π 1))) = logHeightLeFinrank_2 (w (B 0)) * logHeightLeFinrank_2 (w (B 1)) := by
    rw [heightLeFinrank, heightLeFinrank]
    rcases hπ with (rfl | ⟨rfl, -⟩) | (⟨rfl, -⟩ | ⟨rfl, -⟩) <;>
      simp [Equiv.swap_apply_def, mul_comm]
  have hSwapApplyDef_25 : logHeightLeFinrank_2 (maxCoordinateValuation w' (B ∘ π)) = logHeightLeFinrank_2 (maxCoordinateValuation w B) := by
    obtain ⟨⟨i, hi⟩, hle⟩ := hnA F w B
    obtain ⟨⟨j, hj⟩, hle'⟩ := hnA F w' (B ∘ π)
    apply le_antisymm
    · rw [hj, heightLeFinrank]; exact hmono _ _ (hle _)
    · rw [hi, show B i = (B ∘ π) (π.symm i) by simp, ← heightLeFinrank]; exact hmono _ _ (hle' _)
  have hwt : wt w' (B ∘ π) = wt w B := by
    unfold wt; rw [hSwapApplyDef_25]; simp only [Function.comp_apply]; rw [hMulMemAdjoin]
  refine ⟨π, if w' ((B ∘ π) 0) < w' ((B ∘ π) 1) then 1 / 7 else 0, hπ, ?_, ?_⟩
  · by_cases hc : w' ((B ∘ π) 0) < w' ((B ∘ π) 1)
    · left; rw [if_pos hc]
    · right
      refine ⟨by rw [if_neg hc], ?_⟩
      have heq : w' ((B ∘ π) 0) = w' ((B ∘ π) 1) := le_antisymm hs' (not_lt.mp hc)
      have e := congrArg logHeightLeFinrank_2 heq
      rw [heightLeFinrank, heightLeFinrank] at e
      rcases hπ with (rfl | ⟨rfl, h⟩) | (⟨rfl, -⟩ | ⟨rfl, h, -⟩)
      · simpa using e
      · exact h
      · simpa [Equiv.swap_apply_def] using e
      · exact h
  · rw [hNormEqPadicAlgCl, maxEqPointSubmodule, hwt, heightLeFinrank]


theorem yNePrimrecSucc_3 (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
    (D : Derivation K F F) (u : Fin 4 → F) (hu : LevelSeven.SubMatrixRelEqCases D u) (S : DualNumberInProof 2 K F D) (L Θ : Γ)
    (hN : Arithmetic.FourTermFunctionFields.PrimrecSuccOneCondition u S L Θ) (hZImpl : Arithmetic.FourTermFunctionFields.DirPrimrecSuccCondition u S Θ) :
    ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ Y < max (matrixInProof_43 D S.finsuppStrictBound S.δ0 u) (S.finsuppStrictBound 2 ^ 4 * Θ ^ 2) ∧
      ∀ d, ∀ b ∈ [u, existsFrameFlat u],
        logLeNatAbs (max (maxMatrix D (S.w d) (S.δ d) b) Y) = logLeNatAbs (max (maxMatrix D S.finsuppStrictBound S.δ0 b) Y) := by
  obtain ⟨hmul, -, hpowImpl, h0, -, -, hlt, hmax, hlg, -, hex, habs, happ, -, hstar⟩ := aNeZero_9
  obtain ⟨ht1Impl, hθ, hValueNeZero_35, hκ, hH⟩ := sqrtStrictBound_3 K F D u hu S L Θ hN hZImpl
  obtain ⟨N, hSwapApplyDef_38, complexInProof_7⟩ := habs F S.finsuppStrictBound
  set t := logHeightLeFinrank_2 (S.finsuppStrictBound 2) with adicAbvAddLeMax_2
  set θ := Real.sqrt (logHeightLeFinrank_2 Θ) with hpqInProof
  set κ := zilberPinkHeightsIdentity t θ with algebraMapIntermediateField_7
  have hEvalEqNorm : (⇑N : F → ℝ) = fun g => logHeightLeFinrank_2 (S.finsuppStrictBound g) := funext complexInProof_7
  have ht : N 2 = t := complexInProof_7 2
  have htposImpl : 0 < t := hValueNeZero_35.2
  have hLtOfLtOfLeIdentity_5 : 0 < κ := lt_of_lt_of_le hθ (le_trans (le_max_right _ _) (le_max_left _ _))
  have hValueNonneg : MaxCondition_41 N S.δ0 := by rw [hEvalEqNorm]; exact happ F S.finsuppStrictBound S.δ0 S.subgroupEquivIdentity
  have hMulEqLeMulOfOneLeRight : ∀ d, MaxCondition_41 N (S.δ d) := fun d => by
    have e : (fun g => logHeightLeFinrank_2 (S.w d g)) = (⇑N : F → ℝ) :=
      funext fun g => (hstar K F D S d g).trans (complexInProof_7 g).symm
    rw [← e]; exact happ F (S.w d) (S.δ d) (S.ap d)
  have hHasDerivAtEqDifferentiableAt : ∀ d, ∃ φ : F, ∀ g, N (S.δ d g - S.δ0 g - φ * D g) ≤ N 2 * N g := fun d => by
    obtain ⟨φ, hφ⟩ := S.compat d
    refine ⟨φ, fun g => ?_⟩
    have e := aNeZero_9.2.2.2.2.2.1 _ _ (hφ g)
    rw [hmul] at e
    simpa only [complexInProof_7, Nat.cast_ofNat] using e
  have hcyImpl : ∀ B : Fin 4 → F,
      arithmeticInProof_306 (⇑N) B = if S.finsuppStrictBound (B 0) < S.finsuppStrictBound (B 1) then (1 / 7 : F) else 0 := fun B => by
    unfold arithmeticInProof_306; rw [complexInProof_7, complexInProof_7]; exact if_congr (iffPushNegLtOfLeOfLt S.finsuppStrictBound S.hPrimrecSuccEqZero _ _).symm rfl rfl
  have hRangeInclusion : ∀ b, logHeightLeFinrank_2 (maxMatrix D S.finsuppStrictBound S.δ0 b) = (wt S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound b) *
      N (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b) (arithmeticInProof_306 (⇑N) (sumIdentityUnfoldEq S.finsuppStrictBound b)))) ^ 4 := fun b => by
    rw [hcyImpl, complexInProof_7]; exact maxEqPointSubmodule D S.finsuppStrictBound S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound b)
  simp only [← complexInProof_7] at hH
  have valuationAeval := hH (sumIdentityUnfoldEq S.finsuppStrictBound u) (by simp)
  have hAnalyticOnNhdEqIsOpenBall := hH (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) (by simp)
  have hPowIdentity_9 := bIdentity_43 (sumIdentityUnfoldEq S.finsuppStrictBound u)
  rw [hPowIdentity_9] at hAnalyticOnNhdEqIsOpenBall
  obtain ⟨coreInProof_2, hMc⟩ : ∃ M, M = SubgroupEquivSubmoduleCondition N D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound u) (wt S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u))
      (wt S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u))) t θ := ⟨_, rfl⟩
  have hMPos : 0 < coreInProof_2 := by
    rw [hMc]; simp only [SubgroupEquivSubmoduleCondition]; exact lt_of_lt_of_le (mul_pos htposImpl hθ) (le_max_left _ _)
  have hMulEqMulPos_13 : 0 ≤ κ * coreInProof_2 := (mul_pos hLtOfLtOfLeIdentity_5 hMPos).le
  have key : ∀ B ∈ [sumIdentityUnfoldEq S.finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)], ∀ b, sumIdentityUnfoldEq S.finsuppStrictBound b = B → ∀ d,
      ∃ X : ℝ, 0 ≤ X ∧ logHeightLeFinrank_2 (maxMatrix D (S.w d) (S.δ d) b) = (wt S.finsuppStrictBound B * X) ^ 4 ∧
        max (wt S.finsuppStrictBound B * X) (κ * coreInProof_2) =
          max (wt S.finsuppStrictBound B * N (pointSubmodule_2 D S.δ0 B (arithmeticInProof_306 (⇑N) B))) (κ * coreInProof_2) := by
    intro B hB b hStepEqLeISup d
    obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin 4), B = u ∘ σ := by
      obtain ⟨⟨σ, hσ⟩, ⟨σ', hσ'⟩⟩ := permIdentity_3 S.finsuppStrictBound u
      rcases List.mem_pair.mp hB with rfl | rfl
      exacts [⟨σ, hσ⟩, ⟨σ', hσ'⟩]
    have hs : ∑ i, B i = 0 := by
      rw [hσ]; simp only [Function.comp_apply]; rw [Equiv.sum_comp σ u]; exact hu.eq
    have complexInProof_10 : ∀ i, B i ≠ 0 := fun i => by rw [hσ]; exact hu.ne (σ i)
    have hfacts : N (B 0) ≤ N (B 1) ∧ N (B 2) ≤ N (B 3) ∧
        PairFilterLogUpdateCommData N D S.δ0 B (wt S.finsuppStrictBound B) (wt S.finsuppStrictBound (existsFrameFlat B)) t θ κ ∧
        PairFilterLogUpdateCommData N D S.δ0 (existsFrameFlat B) (wt S.finsuppStrictBound (existsFrameFlat B)) (wt S.finsuppStrictBound B) t θ κ ∧
        SubgroupEquivSubmoduleCondition N D S.δ0 B (wt S.finsuppStrictBound B) (wt S.finsuppStrictBound (existsFrameFlat B)) t θ = coreInProof_2 := by
      rcases List.mem_pair.mp hB with rfl | rfl
      · exact ⟨valuationAeval.1, valuationAeval.2.1, valuationAeval.2.2, hAnalyticOnNhdEqIsOpenBall.2.2, hMc.symm⟩
      · rw [hPowIdentity_9]
        refine ⟨hAnalyticOnNhdEqIsOpenBall.1, hAnalyticOnNhdEqIsOpenBall.2.1, hAnalyticOnNhdEqIsOpenBall.2.2, valuationAeval.2.2, ?_⟩
        rw [hMc]; simp only [SubgroupEquivSubmoduleCondition, hPowIdentity_9]; congr 1; exact max_comm _ _
    obtain ⟨h01Impl, h23, hS, hS', hZInProof⟩ := hfacts
    obtain ⟨π, c, hπ, hc, hy⟩ :=
      equivEqPointSubmodule D S.finsuppStrictBound (S.w d) (hstar K F D S d) S.hPrimrecSuccEqZero (S.δ d) b
    rw [hStepEqLeISup] at hπ hc hy
    refine ⟨N (pointSubmodule_2 D (S.δ d) (B ∘ π) c), N.nonneg _, ?_, ?_⟩
    · rw [← complexInProof_7] at hy; exact hy
    · rw [← hZInProof]
      simp only [← complexInProof_7] at hπ hc
      rcases hπ with hπ | hπ
      · exact maxIdentity_109 D N hSwapApplyDef_38 S.δ0 (S.δ d) hValueNonneg (hMulEqLeMulOfOneLeRight d) (hHasDerivAtEqDifferentiableAt d) B hs complexInProof_10 h01Impl h23 t θ κ _ _
          ht ht1Impl hθ hValueNeZero_35 hLtOfLtOfLeIdentity_5.le hκ
          (valueNonneg_440 _ _) (valueNonneg_440 _ _) hS hS' π hπ c hc
      · exact maxIdentity_96 D N hSwapApplyDef_38 S.δ0 (S.δ d) hValueNonneg (hMulEqLeMulOfOneLeRight d) (hHasDerivAtEqDifferentiableAt d) B hs complexInProof_10 h01Impl h23 t θ κ _ _
          ht ht1Impl hθ hValueNeZero_35 hLtOfLtOfLeIdentity_5.le hκ (valueNonneg_440 _ _) (valueNonneg_440 _ _) hS hS' π hπ c hc
          (N.pos_iff.mp (by rw [ht]; exact htposImpl))
  obtain ⟨Y, hY0Impl, hEdge_8, hSizeBoundIdentity⟩ := hex ((κ * coreInProof_2) ^ 4) (pow_pos (mul_pos hLtOfLtOfLeIdentity_5 hMPos) 4)
  have hNeInProof : ∀ a : Γ, max a Y ≠ 0 := fun a h => by
    have e := le_max_right a Y
    rw [h] at e
    exact hY0Impl (le_antisymm e zero_le)
  refine ⟨Y, hY0Impl, hEdge_8, ?_, ?_⟩
  · apply hlt
    have hΘ : logHeightLeFinrank_2 Θ = θ ^ 2 := (Real.sq_sqrt (h0 Θ)).symm
    simp only [matrixInProof_43]
    rw [hSizeBoundIdentity, hmax, hmax, hRangeInclusion, hRangeInclusion, finCasesEquivEq_6,
      hmul, hpowImpl, hpowImpl, hΘ, maxIdentity_155 _ _ (mul_nonneg (valueNonneg_440 _ _) (N.nonneg _))
        (mul_nonneg (valueNonneg_440 _ _) (N.nonneg _)),
      show t ^ 4 * (θ ^ 2) ^ 2 = (t * θ) ^ 4 by ring,
      maxIdentity_155 _ _ (le_max_of_le_left (mul_nonneg (valueNonneg_440 _ _) (N.nonneg _)))
        (mul_pos htposImpl hθ).le, max_comm (max _ _) (t * θ)]
    have e : max (t * θ) (max (wt S.finsuppStrictBound (sumIdentityUnfoldEq S.finsuppStrictBound u) *
        N (pointSubmodule_2 D S.δ0 (sumIdentityUnfoldEq S.finsuppStrictBound u) (arithmeticInProof_306 (⇑N) (sumIdentityUnfoldEq S.finsuppStrictBound u))))
        (wt S.finsuppStrictBound (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) *
          N (pointSubmodule_2 D S.δ0 (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)) (arithmeticInProof_306 (⇑N) (existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)))))) = coreInProof_2 := by
      rw [hMc]; rfl
    rw [e, mul_pow]
    exact mul_lt_of_lt_one_left (pow_pos hMPos 4) (pow_lt_one₀ hLtOfLtOfLeIdentity_5.le hκ (by norm_num))
  · intro d b hb
    apply (hlg _ _ (hNeInProof _) (hNeInProof _)).mpr
    have hb' : sumIdentityUnfoldEq S.finsuppStrictBound b ∈ [sumIdentityUnfoldEq S.finsuppStrictBound u, existsFrameFlat (sumIdentityUnfoldEq S.finsuppStrictBound u)] := by
      rcases List.mem_pair.mp hb with rfl | rfl
      · simp
      · rw [finCasesEquivEq_6]; simp
    obtain ⟨X, hClosedBallMembership, hKeyHb, hIsMaximalEqIdeal_3⟩ := key _ hb' b rfl d
    rw [hmax, hmax, hSizeBoundIdentity, hKeyHb, hRangeInclusion b,
      maxIdentity_155 _ _ (mul_nonneg (valueNonneg_440 _ _) hClosedBallMembership) hMulEqMulPos_13,
      maxIdentity_155 _ _ (mul_nonneg (valueNonneg_440 _ _) (N.nonneg _)) hMulEqMulPos_13, hIsMaximalEqIdeal_3]

end arithmeticInProof_248

theorem arithmeticInProof_248 : MatrixPrimrecSuccCondition := by
  intro K F _ _ _ _ _ D u hu S L Θ hN hZImpl
  exact ⟨Arithmetic.FourTermFunctionFields.arithmeticInProof_248.powLeMatrix_35 K F D u hu S L Θ hN hZImpl,
    Arithmetic.FourTermFunctionFields.arithmeticInProof_248.yNePrimrecSucc_3 K F D u hu S L Θ hN hZImpl⟩

end Arithmetic.FourTermFunctionFields
