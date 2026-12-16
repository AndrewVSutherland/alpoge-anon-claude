import P.DiophantineApplications.DirectionalValuations.Local

noncomputable section

namespace Arithmetic.FourTermEighthPowers

open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField

namespace genSubmodule

variable {F : Type} [Field F] {w : Valuation F Γ} {δ : F → F}

structure submoduleInProof_66 (w : Valuation F Γ) (δ : F → F) : Prop where
  add : ∀ g h, w (δ (g + h) - δ g - δ h) ≤ w 2 * max (w g) (w h)
  mul : ∀ g h, w (δ (g * h) - g * δ h - h * δ g) ≤ w 2 * (w g * w h)
  prime : w (δ 2 - 2) ≤ w 2 * w 2

theorem submoduleRange_2 (h : IsHomogeneousSubalgebraCondition 2 w δ) : submoduleInProof_66 w δ where
  add g k := by simpa using h.add g k
  mul g k := by simpa using h.mul g k
  prime := by simpa using h.prime

theorem valueEqZero_326 (h : submoduleInProof_66 w δ) : δ 0 = 0 := by
  have h1 := h.add 0 0
  rw [add_zero, Valuation.map_zero, max_self, mul_zero,
    show δ 0 - δ 0 - δ 0 = -δ 0 by ring, Valuation.map_neg] at h1
  exact (Valuation.zero_iff w).1 (le_antisymm h1 zero_le)

theorem mulOneValuationLe (h : submoduleInProof_66 w δ) : w (δ 1) ≤ w 2 := by
  have h1 := h.mul 1 1
  rw [mul_one, Valuation.map_one, mul_one, mul_one, one_mul,
    show δ 1 - δ 1 - δ 1 = -δ 1 by ring, Valuation.map_neg] at h1
  exact h1

theorem valuationMapNegLe (h : submoduleInProof_66 w δ) : w (δ (-1)) ≤ w 2 := by
  have h1 := h.add 1 (-1)
  rw [Valuation.map_neg, Valuation.map_one, max_self, mul_one, add_neg_cancel, valueEqZero_326 h] at h1
  have e : δ (-1) = -(0 - δ 1 - δ (-1)) - δ 1 := by ring
  rw [e]
  exact w.map_sub_le (by rw [Valuation.map_neg]; exact h1) (mulOneValuationLe h)

theorem addLeMax_29 (h : submoduleInProof_66 w δ) (g k : F) :
    w (δ (g - k) - δ g + δ k) ≤ w 2 * max (w g) (w k) := by
  have h1 := h.add g (-k)
  have h2 := h.mul (-1) k
  rw [Valuation.map_neg] at h1
  rw [Valuation.map_neg, Valuation.map_one, one_mul, neg_one_mul] at h2
  have e : δ (g - k) - δ g + δ k = (δ (g + -k) - δ g - δ (-k)) +
      (δ (-k) - -1 * δ k - k * δ (-1)) + k * δ (-1) := by
    rw [← sub_eq_add_neg]; ring
  rw [e]
  refine w.map_add_le (w.map_add_le h1 (h2.trans ?_)) ?_
  · exact mul_le_mul' le_rfl (le_max_right _ _)
  · rw [Valuation.map_mul, mul_comm]
    exact mul_le_mul' (valuationMapNegLe h) (le_max_right _ _)

theorem polynomialIdentity_2 (h : submoduleInProof_66 w δ) (X : F) :
    w (δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X) ≤ w 2 * (w X * max (w X) (w 2)) := by
  have e1 := h.add X 2
  have e0 := h.prime
  have e2 := h.mul X (X + 2)
  have e : δ (X * (X + 2)) - 2 * (X + 1) * δ X - 2 * X = (δ (X * (X + 2)) - X * δ (X + 2) -
      (X + 2) * δ X) + X * (δ (X + 2) - δ X - δ 2) + X * (δ 2 - 2) := by ring
  rw [e]
  refine w.map_add_le (w.map_add_le (e2.trans ?_) ?_) ?_
  · exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (w.map_add X 2))
  · rw [Valuation.map_mul]
    calc w X * w (δ (X + 2) - δ X - δ 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl e1
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]
  · rw [Valuation.map_mul]
    calc w X * w (δ 2 - 2) ≤ w X * (w 2 * max (w X) (w 2)) :=
          mul_le_mul' le_rfl (e0.trans (mul_le_mul' le_rfl (le_max_right _ _)))
      _ = w 2 * (w X * max (w X) (w 2)) := by rw [mul_left_comm]

theorem sMemEval (h : submoduleInProof_66 w δ) (hc : w 2 ≤ 1) (x0 x1 x2Impl powBoundInProof_2 : F) (M : Γ)
    (h0 : w x0 ≤ M) (h1 : w x1 ≤ M) (h2 : w x2Impl ≤ M) (h3 : w powBoundInProof_2 ≤ M)
    (hr : x0 ^ 2 + powBoundInProof_2 ^ 2 = x1 ^ 2 + x2Impl ^ 2) :
    w (2 * (x0 * δ x0 + powBoundInProof_2 * δ powBoundInProof_2 - x1 * δ x1 - x2Impl * δ x2Impl) + (x0 + powBoundInProof_2 - x1 - x2Impl) ^ 2) ≤
      w 2 * w 2 * (M * M) := by
  obtain ⟨P, hP⟩ : ∃ P, P = x0 + powBoundInProof_2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = x1 + x2Impl := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = P - V := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = x0 * powBoundInProof_2 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = x1 * x2Impl := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = y - z := ⟨_, rfl⟩
  obtain ⟨Vright, hV2⟩ : ∃ Vright, Vright = 2 * V := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = T + Vright := ⟨_, rfl⟩
  have hTU : T * U = 2 * W := by subst_vars; linear_combination hr
  set c := w 2 with hCEqAdd
  have e1 := h.mul T U
  rw [hTU] at e1
  have e2 := h.mul 2 W
  have e3Impl := h.prime
  have e4 := h.add T Vright
  rw [← hU] at e4
  have e5 := h.mul 2 V
  rw [← hV2] at e5
  have e6 := addLeMax_29 h P V
  rw [← hT] at e6
  have e7Impl := h.add x0 powBoundInProof_2
  rw [← hP] at e7Impl
  have e8 := h.add x1 x2Impl
  rw [← hV] at e8
  have intermediateFieldIndepConditionMap := addLeMax_29 h y z
  rw [← hW] at intermediateFieldIndepConditionMap
  have subNeZero := h.mul x0 powBoundInProof_2
  rw [← hy] at subNeZero
  have e11 := h.mul x1 x2Impl
  rw [← hz] at e11
  have key : 2 * (x0 * δ x0 + powBoundInProof_2 * δ powBoundInProof_2 - x1 * δ x1 - x2Impl * δ x2Impl) + (x0 + powBoundInProof_2 - x1 - x2Impl) ^ 2 =
      2 * T ^ 2 - T * V * (δ 2 - 2) - T * (δ U - δ T - δ Vright) - T * (δ Vright - 2 * δ V - V * δ 2)
      - (δ (2 * W) - T * δ U - U * δ T) + W * (δ 2 - 2) + (δ (2 * W) - 2 * δ W - W * δ 2)
      - 2 * P * ((δ T - δ P + δ V) + (δ P - δ x0 - δ powBoundInProof_2) - (δ V - δ x1 - δ x2Impl))
      - 2 * T * (δ V - δ x1 - δ x2Impl)
      + 2 * ((δ W - δ y + δ z) + (δ y - x0 * δ powBoundInProof_2 - powBoundInProof_2 * δ x0)
        - (δ z - x1 * δ x2Impl - x2Impl * δ x1)) := by
    subst_vars; linear_combination (-1 : F) * hr
  have hM : ∀ {a b : F}, w a ≤ M → w b ≤ M → w (a + b) ≤ M := fun ha hb => w.map_add_le ha hb
  have hPb : w P ≤ M := hP ▸ hM h0 h3
  have hVbImpl : w V ≤ M := hV ▸ hM h1 h2
  have hEqInProof_35 : w T ≤ M := hT ▸ w.map_sub_le hPb hVbImpl
  have hyb : w y ≤ M * M := by rw [hy, Valuation.map_mul]; exact mul_le_mul' h0 h3
  have hzb : w z ≤ M * M := by rw [hz, Valuation.map_mul]; exact mul_le_mul' h1 h2
  have hsizeInProof_2 : w W ≤ M * M := hW ▸ w.map_sub_le hyb hzb
  have hVrightEqValuation : w Vright = c * w V := by rw [hV2, Valuation.map_mul]
  have hMulEqValuation_2 : w T * w U = c * w W := by rw [← Valuation.map_mul, hTU, Valuation.map_mul]
  have hcM : c * w V ≤ M := (mul_le_of_le_one_left' hc).trans hVbImpl
  have hMaxEqBy_46 : w T * max (w T) (w Vright) ≤ c * (M * M) := by
    by_cases hlt : w Vright < w T
    · have hUT : w U = w T := by rw [hU]; exact w.map_add_eq_of_lt_left hlt
      rw [max_eq_left hlt.le]
      calc w T * w T = w T * w U := by rw [hUT]
        _ = c * w W := hMulEqValuation_2
        _ ≤ c * (M * M) := mul_le_mul' le_rfl hsizeInProof_2
    · have hle : w T ≤ w Vright := le_of_not_gt hlt
      rw [max_eq_right hle]
      calc w T * w Vright ≤ w Vright * w Vright := mul_le_mul' hle le_rfl
        _ = (c * w V) * (c * w V) := by rw [hVrightEqValuation]
        _ ≤ (c * M) * M := mul_le_mul' (mul_le_mul' le_rfl hVbImpl) hcM
        _ = c * (M * M) := mul_assoc _ _ _
  have hTT : w T * w T ≤ c * (M * M) := (mul_le_mul' le_rfl (le_max_left _ _)).trans hMaxEqBy_46
  rw [key]
  generalize δ (2 * W) - T * δ U - U * δ T = E1Impl at e1 ⊢
  generalize δ (2 * W) - 2 * δ W - W * δ 2 = E2 at e2 ⊢
  generalize δ 2 - 2 = E3 at e3Impl ⊢
  generalize δ U - δ T - δ Vright = SubPairwiseCondition at e4 ⊢
  generalize δ Vright - 2 * δ V - V * δ 2 = FullCondition at e5 ⊢
  generalize δ T - δ P + δ V = E6 at e6 ⊢
  generalize δ P - δ x0 - δ powBoundInProof_2 = E7 at e7Impl ⊢
  generalize δ V - δ x1 - δ x2Impl = E8 at e8 ⊢
  generalize δ W - δ y + δ z = NumberFieldIndepConditionCondition_4 at intermediateFieldIndepConditionMap ⊢
  generalize δ y - x0 * δ powBoundInProof_2 - powBoundInProof_2 * δ x0 = hAdjugate at subNeZero ⊢
  generalize δ z - x1 * δ x2Impl - x2Impl * δ x1 = mulLeMul at e11 ⊢
  have countableMvPolynomial : c * max (w x0) (w powBoundInProof_2) ≤ c * M := mul_le_mul' le_rfl (max_le h0 h3)
  have cM' : c * max (w x1) (w x2Impl) ≤ c * M := mul_le_mul' le_rfl (max_le h1 h2)
  have phiInProof : w E6 ≤ c * M := e6.trans (mul_le_mul' le_rfl (max_le hPb hVbImpl))
  have phiInProof_2 : w E7 ≤ c * M := e7Impl.trans countableMvPolynomial
  have aclInProof : w E8 ≤ c * M := e8.trans cM'
  have reindexFromBlocks : w NumberFieldIndepConditionCondition_4 ≤ c * (M * M) := intermediateFieldIndepConditionMap.trans (mul_le_mul' le_rfl (max_le hyb hzb))
  have hMulEqMulLeMul_2 : w hAdjugate ≤ c * (M * M) := subNeZero.trans (mul_le_mul' le_rfl (mul_le_mul' h0 h3))
  have artinLSeriesFilter_4 : w mulLeMul ≤ c * (M * M) := e11.trans (mul_le_mul' le_rfl (mul_le_mul' h1 h2))
  refine w.map_add_le (w.map_sub_le (w.map_sub_le (w.map_add_le (w.map_add_le (w.map_sub_le
    (w.map_sub_le (w.map_sub_le (w.map_sub_le ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [Valuation.map_mul, Valuation.map_pow, pow_two]
    calc c * (w T * w T) ≤ c * (c * (M * M)) := mul_le_mul' le_rfl hTT
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc w T * w V * w E3 ≤ M * M * (c * c) := mul_le_mul' (mul_le_mul' hEqInProof_35 hVbImpl) e3Impl
      _ = c * c * (M * M) := mul_comm _ _
  · rw [Valuation.map_mul]
    calc w T * w SubPairwiseCondition ≤ w T * (c * max (w T) (w Vright)) := mul_le_mul' le_rfl e4
      _ = c * (w T * max (w T) (w Vright)) := mul_left_comm _ _ _
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl hMaxEqBy_46
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w T * w FullCondition ≤ M * (c * (c * M)) := mul_le_mul' hEqInProof_35 (e5.trans (mul_le_mul' le_rfl
          (mul_le_mul' le_rfl hVbImpl)))
      _ = c * c * (M * M) := by ac_rfl
  · calc w E1Impl ≤ c * (w T * w U) := e1
      _ = c * (c * w W) := by rw [hMulEqValuation_2]
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hsizeInProof_2)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul]
    calc w W * w E3 ≤ M * M * (c * c) := mul_le_mul' hsizeInProof_2 e3Impl
      _ = c * c * (M * M) := mul_comm _ _
  · calc w E2 ≤ c * (c * w W) := e2
      _ ≤ c * (c * (M * M)) := mul_le_mul' le_rfl (mul_le_mul' le_rfl hsizeInProof_2)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w P * w (E6 + E7 - E8) ≤ c * M * (c * M) :=
          mul_le_mul' (mul_le_mul' le_rfl hPb) (w.map_sub_le (w.map_add_le phiInProof phiInProof_2) aclInProof)
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul, Valuation.map_mul]
    calc c * w T * w E8 ≤ c * M * (c * M) := mul_le_mul' (mul_le_mul' le_rfl hEqInProof_35) aclInProof
      _ = c * c * (M * M) := by ac_rfl
  · rw [Valuation.map_mul]
    calc c * w (NumberFieldIndepConditionCondition_4 + hAdjugate - mulLeMul) ≤ c * (c * (M * M)) :=
          mul_le_mul' le_rfl (w.map_sub_le (w.map_add_le reindexFromBlocks hMulEqMulLeMul_2) artinLSeriesFilter_4)
      _ = c * c * (M * M) := (mul_assoc _ _ _).symm

theorem cardInProof_30 (h : submoduleInProof_66 w δ) (hc : w 2 ≤ 1) (a : F) :
    w (a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a) ≤ w 2 * w a ^ 8 := by
  have f1 := h.mul (a ^ 2) (a ^ 2)
  rw [show a ^ 2 * a ^ 2 = a ^ 4 by ring] at f1
  have f2 := h.mul a a
  rw [show a * a = a ^ 2 by ring] at f2
  have e : a ^ 4 * δ (a ^ 4) - 4 * a ^ 7 * δ a = a ^ 4 * (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) -
      a ^ 2 * δ (a ^ 2)) + 2 * a ^ 6 * (δ (a ^ 2) - a * δ a - a * δ a) := by ring
  rw [e]
  refine w.map_add_le ?_ ?_
  · rw [Valuation.map_mul, Valuation.map_pow]
    calc w a ^ 4 * w (δ (a ^ 4) - a ^ 2 * δ (a ^ 2) - a ^ 2 * δ (a ^ 2))
        ≤ w a ^ 4 * (w 2 * (w (a ^ 2) * w (a ^ 2))) := mul_le_mul' le_rfl f1
      _ = w 2 * w a ^ 8 := by
        rw [Valuation.map_pow, mul_left_comm, ← pow_add, ← pow_add]
  · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
    calc w 2 * w a ^ 6 * w (δ (a ^ 2) - a * δ a - a * δ a) ≤ w 2 * w a ^ 6 * (w a * w a) :=
          mul_le_mul' le_rfl (f2.trans (mul_le_of_le_one_left' hc))
      _ = w 2 * w a ^ 8 := by rw [mul_assoc, ← pow_two, ← pow_add]

end genSubmodule

theorem genSubmodule : ValuationSubmonoidCondition := by
  intro K F _ _ _ _ _ w δ hw hap
  have h := genSubmodule.submoduleRange_2 hap
  have hc : w 2 ≤ 1 := hw.le
  have hRootNeValuation : (2 : F) ≠ 0 := by
    rw [← map_ofNat (algebraMap K F) 2]
    exact (map_ne_zero _).2 two_ne_zero
  have hc0 : (0 : Γ) < w 2 := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hRootNeValuation)
  have h4 : w (4 : F) = w 2 * w 2 := by rw [← Valuation.map_mul]; norm_num
  refine ⟨fun a ha => ?_, fun B hB => ?_⟩
  · have hN : ∀ i, w (a i) ≤ maxCoordinateValuation w a := fun i =>
      Finset.le_sup (f := fun i => w (a i)) (Finset.mem_univ i)
    have hx : ∀ i, w (a i ^ 4) ≤ maxCoordinateValuation w a ^ 4 := fun i => by
      rw [Valuation.map_pow]; exact pow_le_pow_left' (hN i) 4
    have polynomialPadicAlgCl_2 := genSubmodule.sMemEval h hc (a 0 ^ 4) (a 1 ^ 4) (a 2 ^ 4) (a 3 ^ 4) (maxCoordinateValuation w a ^ 4)
      (hx 0) (hx 1) (hx 2) (hx 3) (by linear_combination ha)
    have hq : ∀ i, w (2 * (a i ^ 4 * δ (a i ^ 4) - 4 * a i ^ 7 * δ (a i))) ≤
        w 2 * w 2 * (maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4) := fun i => by
      rw [Valuation.map_mul]
      calc _ ≤ w 2 * (w 2 * maxCoordinateValuation w a ^ 8) := mul_le_mul' le_rfl ((genSubmodule.cardInProof_30 h hc (a i)).trans
            (mul_le_mul' le_rfl (pow_le_pow_left' (hN i) 8)))
        _ = w 2 * w 2 * (maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4) := by rw [← pow_add, mul_assoc]
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul]
    have e : 2 * (4 * (a 0 ^ 7 * δ (a 0) + a 3 ^ 7 * δ (a 3) - a 1 ^ 7 * δ (a 1) -
        a 2 ^ 7 * δ (a 2)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2 / 2) =
        (2 * (a 0 ^ 4 * δ (a 0 ^ 4) + a 3 ^ 4 * δ (a 3 ^ 4) - a 1 ^ 4 * δ (a 1 ^ 4) -
          a 2 ^ 4 * δ (a 2 ^ 4)) + (a 0 ^ 4 + a 3 ^ 4 - a 1 ^ 4 - a 2 ^ 4) ^ 2)
        - 2 * (a 0 ^ 4 * δ (a 0 ^ 4) - 4 * a 0 ^ 7 * δ (a 0))
        - 2 * (a 3 ^ 4 * δ (a 3 ^ 4) - 4 * a 3 ^ 7 * δ (a 3))
        + 2 * (a 1 ^ 4 * δ (a 1 ^ 4) - 4 * a 1 ^ 7 * δ (a 1))
        + 2 * (a 2 ^ 4 * δ (a 2 ^ 4) - 4 * a 2 ^ 7 * δ (a 2)) := by
      field_simp; ring
    rw [e]
    calc _ ≤ w 2 * w 2 * (maxCoordinateValuation w a ^ 4 * maxCoordinateValuation w a ^ 4) := w.map_add_le (w.map_add_le (w.map_sub_le
            (w.map_sub_le polynomialPadicAlgCl_2 (hq 0)) (hq 3)) (hq 1)) (hq 2)
      _ = w 2 * (w 2 * maxCoordinateValuation w a ^ 8) := by rw [mul_assoc, ← pow_add]
  · have hB1 : w B ≤ 1 := by
      rw [show B = (B - 1) + 1 by ring]
      exact w.map_add_le hB.le (by rw [Valuation.map_one])
    obtain ⟨s, hs⟩ : ∃ s, s = B - 1 := ⟨_, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q, q = s * (s + 2) := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = q * (q + 2) := ⟨_, rfl⟩
    have hq' : q = B ^ 2 - 1 := by subst_vars; ring
    have hQ' : Q = B ^ 4 - 1 := by subst_vars; ring
    have hbe : B ^ 8 - 1 = Q * (Q + 2) := by subst_vars; ring
    have hs1 : w s ≤ 1 := hs ▸ hB.le
    have hadd1 : ∀ X : F, w X ≤ 1 → w (X * (X + 2)) ≤ 1 := fun X hX => by
      rw [Valuation.map_mul]
      exact mul_le_one' hX (w.map_add_le hX hc)
    have hq1Impl : w q ≤ 1 := hq ▸ hadd1 s hs1
    have hQ1Impl : w Q ≤ 1 := hQ ▸ hadd1 q hq1Impl
    have submonoidInProof := genSubmodule.polynomialIdentity_2 h s
    rw [← hq] at submonoidInProof
    have G2 := genSubmodule.polynomialIdentity_2 h q
    rw [← hQ] at G2
    have MvPolynomialIdealCondition := genSubmodule.polynomialIdentity_2 h Q
    have subalgebraInProof_4 := genSubmodule.addLeMax_29 h B 1
    rw [← hs, Valuation.map_one, max_eq_right hB1, mul_one] at subalgebraInProof_4
    have d1 := genSubmodule.mulOneValuationLe h
    rw [← mul_le_mul_iff_right₀ hc0, ← Valuation.map_mul, hbe, ← hq', ← hQ']
    have e : 2 * (δ (Q * (Q + 2)) / 2 - 4 * B ^ 7 * δ B - Q) =
        2 * (4 * B ^ 7 * (δ s - δ B + δ 1)) - 2 * (4 * B ^ 7 * δ 1) + 2 * (4 * B ^ 6 * s)
        + 2 * (2 * B ^ 6 * (δ q - 2 * (s + 1) * δ s - 2 * s)) + 2 * (2 * B ^ 4 * q)
        + 2 * (B ^ 4 * (δ Q - 2 * (q + 1) * δ q - 2 * q))
        + (δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q) := by
      field_simp
      subst hQ hq hs
      ring
    rw [e]
    set c := w 2 with hCEqAdd
    generalize δ s - δ B + δ 1 = A0Impl at subalgebraInProof_4 ⊢
    generalize δ q - 2 * (s + 1) * δ s - 2 * s = A1 at submonoidInProof ⊢
    generalize δ Q - 2 * (q + 1) * δ q - 2 * q = A2 at G2 ⊢
    generalize δ (Q * (Q + 2)) - 2 * (Q + 1) * δ Q - 2 * Q = BallEncardCondition at MvPolynomialIdealCondition ⊢
    have hOneBound_37 : w (4 * B ^ 7) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 7)
    have hPowEqBy_151 : w (4 * B ^ 6) ≤ c * c := by
      rw [Valuation.map_mul, h4, Valuation.map_pow]
      exact mul_le_of_le_one_right' (pow_le_one' hB1 6)
    have hc1 : c * c ≤ c := mul_le_of_le_one_right' hc
    set Bd := max (w (2 * q)) (max (w 4) (w (Q * (Q + 2)))) with hBd
    have hMulEqLeMaxOfLeRight : c * c ≤ Bd := h4 ▸ le_max_of_le_right (le_max_left _ _)
    have hMulEqValuation : c * w q ≤ Bd := by rw [← Valuation.map_mul]; exact le_max_left _ _
    have mapDomainEqDegree : ∀ Y : F, w Y ≤ Bd → w (2 * Y) ≤ c * Bd := fun Y hY => by
      rw [Valuation.map_mul]; exact mul_le_mul' le_rfl hY
    refine w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_add_le (w.map_sub_le
      (mapDomainEqDegree _ ?_) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) (mapDomainEqDegree _ ?_)) ?_
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (subalgebraInProof_4.trans hc)).trans (hOneBound_37.trans hMulEqLeMaxOfLeRight)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (d1.trans hc)).trans (hOneBound_37.trans hMulEqLeMaxOfLeRight)
    · rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right' (hs1)).trans (hPowEqBy_151.trans hMulEqLeMaxOfLeRight)
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      refine le_trans ?_ hMulEqLeMaxOfLeRight
      calc c * w B ^ 6 * w A1 ≤ c * 1 * (c * 1) := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 6)) (submonoidInProof.trans (mul_le_mul' le_rfl (mul_le_one' hs1 (max_le hs1 hc))))
        _ = c * c := by simp only [mul_one]
    · rw [Valuation.map_mul, Valuation.map_mul, Valuation.map_pow]
      calc c * w B ^ 4 * w q ≤ c * 1 * w q := mul_le_mul' (mul_le_mul' le_rfl
            (pow_le_one' hB1 4)) le_rfl
        _ ≤ Bd := by rw [mul_one]; exact hMulEqValuation
    · rw [Valuation.map_mul, Valuation.map_pow]
      calc w B ^ 4 * w A2 ≤ 1 * (c * (w q * 1)) := mul_le_mul' (pow_le_one' hB1 4)
            (G2.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl (max_le hq1Impl hc))))
        _ ≤ Bd := by rw [one_mul, mul_one]; exact hMulEqValuation
    · refine MvPolynomialIdealCondition.trans (mul_le_mul' le_rfl ?_)
      by_cases hlt : c < w Q
      · rw [max_eq_left hlt.le]
        have : w (Q + 2) = w Q := w.map_add_eq_of_lt_left hlt
        calc w Q * w Q = w Q * w (Q + 2) := by rw [this]
          _ = w (Q * (Q + 2)) := (Valuation.map_mul _ _ _).symm
          _ ≤ Bd := le_max_of_le_right (le_max_right _ _)
      · rw [max_eq_right (le_of_not_gt hlt)]
        exact (mul_le_mul' (le_of_not_gt hlt) le_rfl).trans hMulEqLeMaxOfLeRight


end Arithmetic.FourTermEighthPowers
