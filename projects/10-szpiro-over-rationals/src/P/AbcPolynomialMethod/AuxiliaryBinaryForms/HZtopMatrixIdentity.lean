import P.AbcPolynomialMethod.AuxiliaryBinaryForms.DisjointUnion

open scoped ENNReal BigOperators

namespace Arithmetic.ChartVanishingPolynomial

private lemma sumEqMul_20 (r : ℕ → Prop) [DecidablePred r] (n : ℕ) (a : ℝ≥0∞)
    (h : ∀ c, r c ↔ c < n) : ∑' c, (if r c then a else 0) = n * a := by
  have hf : (fun c => if r c then a else 0) = fun c => if c < n then a else 0 := by
    funext c
    simp only [h c]
  rw [hf, tsum_eq_sum (s := Finset.range n) (fun c hc => by simp_all)]
  rw [Finset.sum_ite_of_true fun c hc => Finset.mem_range.mp hc]
  simp [nsmul_eq_mul]

private lemma sumIdentity_509 {γ : Type*} (r : γ → Prop) [DecidablePred r] (F : γ → ℝ≥0∞) :
    ∑' x : {x // r x}, F x.1 = ∑' x, if r x then F x else 0 :=
  (tsum_subtype {x | r x} F).trans (tsum_congr fun x => by simp [Set.indicator_apply])

private lemma sumIdentity_720 {ι β : Type*} (g : ι × β → ℝ≥0∞) (h : β → ℝ≥0∞) :
    ∑' x : ι × β × β, g (x.1, x.2.1) * h x.2.2 = (∑' x : ι × β, g x) * ∑' b, h b := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]
  exact ((Equiv.prodAssoc ι β β).tsum_eq fun x => g (x.1, x.2.1) * h x.2.2).symm

private lemma sumIdentity_674 {ι β : Type*} (r : ι × β → Prop) [DecidablePred r] (w : β → ℝ≥0∞) :
    ∑' x : {x : ι × β × β // r (x.1, x.2.1)}, w x.1.2.1 * w x.1.2.2 =
      (∑' z : ι × β, if r z then w z.2 else 0) * ∑' b, w b := by
  rw [sumIdentity_509 (fun x : ι × β × β => r (x.1, x.2.1)) fun x => w x.2.1 * w x.2.2]
  rw [← sumIdentity_720 (fun z : ι × β => if r z then w z.2 else 0) w]
  refine tsum_congr fun x => ?_
  split_ifs <;> simp

private lemma sumIdentity_586 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' z : ℕ × β, (if z.1 + u z.2 < X then w z.2 else 0) = ∑' a, ((X - u a : ℕ) : ℝ≥0∞) * w a := by
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun a => sumEqMul_20 _ (X - u a) (w a) fun c => by dsimp only; omega

private lemma sumIdentity_525 {β : Type*} (f g : β → ℝ≥0∞) :
    (∑' a, f a) * ∑' b, g b = ∑' differentiableOnIdentity : β × β, f differentiableOnIdentity.1 * g differentiableOnIdentity.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [← ENNReal.tsum_prod]

private lemma sumIdentity_749 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (X : ℕ) :
    ∑' x : {x : ℕ × β × β // x.1 + u x.2.1 + u x.2.2 ≤ X}, w x.1.2.1 * w x.1.2.2 =
      ∑' differentiableOnIdentity : β × β, ((X + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) * (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) := by
  rw [sumIdentity_509 (fun x : ℕ × β × β => x.1 + u x.2.1 + u x.2.2 ≤ X)
    fun x => w x.2.1 * w x.2.2]
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  exact tsum_congr fun differentiableOnIdentity =>
    sumEqMul_20 _ (X + 1 - (u differentiableOnIdentity.1 + u differentiableOnIdentity.2)) (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) fun c => by
      dsimp only; omega

private lemma sumIdentity_480 {β : Type*} (u : β → ℕ) (w : β → ℝ≥0∞) (Y V : ℕ) :
    ∑' x : ℕ × ℕ × β, (if Y + (x.1 + 1) * (V + x.2.1) < u x.2.2 then w x.2.2 else 0) =
      ∑' a, ((u a - (Y + V) : ℕ) : ℝ≥0∞) * w a +
        ∑' z : (ℕ × ℕ) × β, (if Y + (z.1.1 + 2) * (V + z.1.2) < u z.2 then w z.2 else 0) := by
  rw [ENNReal.tsum_prod', tsum_eq_zero_add' ENNReal.summable]
  congr 1
  · rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    exact tsum_congr fun a => sumEqMul_20 _ (u a - (Y + V)) (w a) fun s => by
      dsimp only; omega
  · rw [ENNReal.tsum_prod', ENNReal.tsum_prod']
    refine tsum_congr fun e => ?_
    rw [ENNReal.tsum_prod']

private lemma valueNonneg_205 (m D i : ℕ) {T : ℝ} (hT : 0 < T) : 0 ≤ expLog_2 m D i T := by
  unfold expLog_2
  have he : Real.exp (-(i : ℝ) / T) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) hT.le)
  have hl : Real.log (1 - Real.exp (-(i : ℝ) / T)) ≤ 0 :=
    Real.log_nonpos (by linarith) (by linarith [Real.exp_pos (-(i : ℝ) / T)])
  have differentiableOnEqExp : 0 ≤ -T * Real.log (1 - Real.exp (-(i : ℝ) / T)) :=
    mul_nonneg_of_nonpos_of_nonpos (by linarith) hl
  exact mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
    (add_nonneg differentiableOnEqExp (by positivity))

theorem hZtopMatrixIdentity : ArithmeticCardConditionCondition := by
  intro spanUniv_33 valuationWithZero_4 q p m D i N T hq hp hT hm hi hAddLeFoldl
  obtain ⟨hZ0, hZtop, μ, hμ0, hμ, hK⟩ := spanUniv_33 p m T hp hT
  have hPowBound_76 := valuationWithZero_4 p m D i T hp hT hm hi
  set y := matrixIdentity_3 p m T with hy
  set w : (Fin m → ℕ) → ℝ≥0∞ := fun a => y ^ valuationIdentity_5 p a with hw
  set Z := disjointUnionImpl p m T with hZImpl
  have hPointIdentity : Z = ∑' a, w a := rfl
  set K := ∑' a, (logHeightLeFinrank_3 p a : ℝ≥0∞) * w a with hLogIdentity_4
  have hK' : K = ENNReal.ofReal μ * Z := hK
  set X := (D + i) * p ^ m with hX
  set A := ∑' a, ((X - logHeightLeFinrank_3 p a : ℕ) : ℝ≥0∞) * w a with hA
  set Bp := ∑' z : (ℕ × ℕ) × (Fin m → ℕ),
    (if D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < logHeightLeFinrank_3 p z.2 then w z.2 else 0) with hBLtP
  set R := ENNReal.ofReal ((p : ℝ) ^ m * expLog_2 m D i T) with hR
  have finrankLog_3 : ∑' x : SubmoduleCondition p m D i, y ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) = A * Z := by
    simp only [pow_add]
    exact (sumIdentity_674 (fun z : ℕ × (Fin m → ℕ) => z.1 + logHeightLeFinrank_3 p z.2 < X) w).trans
      (by rw [sumIdentity_586]; rfl)
  have argumentInProof_10 : ∑' x : ArithmeticCardConditionCarrier p m D i, y ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) = Bp * Z := by
    simp only [pow_add]
    exact sumIdentity_674 (fun z : (ℕ × ℕ) × (Fin m → ℕ) =>
      D * p ^ m + (z.1.1 + 2) * (i * p ^ m + z.1.2) < logHeightLeFinrank_3 p z.2) w
  have hPlaceCarrierIdentity : ∑' x : PlaceCarrier p m N, y ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) =
      ∑' differentiableOnIdentity : (Fin m → ℕ) × (Fin m → ℕ),
        ((N * p ^ m + 1 - (logHeightLeFinrank_3 p differentiableOnIdentity.1 + logHeightLeFinrank_3 p differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) * (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) := by
    simp only [pow_add]
    exact sumIdentity_749 (logHeightLeFinrank_3 p) w (N * p ^ m)
  have hAddEqBy_224 : A + K + Bp ≤ (X + R) * Z := by
    have h1 : A + K = X * Z + ∑' a, ((logHeightLeFinrank_3 p a - X : ℕ) : ℝ≥0∞) * w a := by
      rw [hPointIdentity, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
      refine tsum_congr fun a => ?_
      rw [← add_mul, ← add_mul]
      congr 1
      exact_mod_cast (show X - logHeightLeFinrank_3 p a + logHeightLeFinrank_3 p a = X + (logHeightLeFinrank_3 p a - X) by omega)
    have hsplit := sumIdentity_480 (logHeightLeFinrank_3 p) w (D * p ^ m) (i * p ^ m)
    rw [show D * p ^ m + i * p ^ m = X by rw [hX]; ring] at hsplit
    calc A + K + Bp = X * Z + (∑' a, ((logHeightLeFinrank_3 p a - X : ℕ) : ℝ≥0∞) * w a + Bp) := by
          rw [h1, add_assoc]
      _ ≤ X * Z + R * Z := by
          gcongr
          rw [hBLtP, ← hsplit]
          exact hPowBound_76
      _ = (X + R) * Z := by rw [add_mul]
  have hRealEqTrue : (q : ℝ≥0∞) * (X + R) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal μ := by
    have hpc := valueNonneg_205 m D i hT
    have hp0 : (0 : ℝ) ≤ (p : ℝ) ^ m := by positivity
    have hq2Impl : (2 : ℝ) ≤ q := by exact_mod_cast hq
    have key : (q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * expLog_2 m D i T) ≤
        ((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ := by
      rw [hX]
      push_cast [Nat.cast_sub hq]
      unfold ParWidthFactorialBoundTestData at hAddLeFoldl
      have h1 := mul_le_mul_of_nonneg_right hAddLeFoldl hp0
      have h2 := mul_le_mul_of_nonneg_left hμ (show (0 : ℝ) ≤ q - 2 by linarith)
      linarith
    calc (q : ℝ≥0∞) * (X + R) = ENNReal.ofReal ((q : ℝ) * ((X : ℝ) + (p : ℝ) ^ m * expLog_2 m D i T)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (((N * p ^ m : ℕ) : ℝ) + ((q - 2 : ℕ) : ℝ) * μ) := ENNReal.ofReal_le_ofReal key
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hU : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) ≤
      ∑' x : PlaceCarrier p m N, y ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) + (K * Z + Z * K) := by
    rw [hPlaceCarrierIdentity, hLogIdentity_4, hPointIdentity, sumIdentity_525 w w, sumIdentity_525, sumIdentity_525,
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun differentiableOnIdentity => ?_
    have hc : ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) ≤
        ((N * p ^ m + 1 - (logHeightLeFinrank_3 p differentiableOnIdentity.1 + logHeightLeFinrank_3 p differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) + logHeightLeFinrank_3 p differentiableOnIdentity.1 + logHeightLeFinrank_3 p differentiableOnIdentity.2 := by
      exact_mod_cast (le_tsub_add.trans (add_assoc _ _ _).symm.le)
    calc _ ≤ (((N * p ^ m + 1 - (logHeightLeFinrank_3 p differentiableOnIdentity.1 + logHeightLeFinrank_3 p differentiableOnIdentity.2) : ℕ) : ℝ≥0∞) + logHeightLeFinrank_3 p differentiableOnIdentity.1 + logHeightLeFinrank_3 p differentiableOnIdentity.2) *
          (w differentiableOnIdentity.1 * w differentiableOnIdentity.2) := by gcongr
      _ = _ := by ring
  have hSubgroupBound : K * Z ≠ ⊤ := by
    rw [hK']
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hZtop) hZtop
  rw [finrankLog_3, argumentInProof_10]
  have h1 : q * (A * Z + Bp * Z) + q * (K * Z) ≤
      ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) :=
    calc q * (A * Z + Bp * Z) + q * (K * Z) = q * ((A + K + Bp) * Z) := by ring
      _ ≤ q * ((X + R) * Z * Z) := by gcongr
      _ = (q * (X + R)) * (Z * Z) := by ring
      _ ≤ (((N * p ^ m : ℕ) : ℝ≥0∞) + ((q - 2 : ℕ) : ℝ≥0∞) * ENNReal.ofReal           μ) * (Z * Z) :=
          by gcongr
      _ = _ := by rw [hK']; ring
  have hq2Impl : (q : ℝ≥0∞) = 2 + ((q - 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show q = 2 + (q - 2) by omega)
  have h2 : q * (A * Z + Bp * Z) + 2 * (K * Z) ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := by
    have hNeInProof : ((q - 2 : ℕ) : ℝ≥0∞) * (K * Z) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hSubgroupBound
    refine (ENNReal.add_le_add_iff_right hNeInProof).mp ?_
    calc _ = q * (A * Z + Bp * Z) + q * (K * Z) := by rw [hq2Impl]; ring
      _ ≤ _ := h1
  have hNZ : ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.mul_ne_top hZtop hZtop)
  have h3 : q * (A * Z + Bp * Z) + 2 * (K * Z) <
      ∑' x : PlaceCarrier p m N, y ^ (valuationIdentity_5 p x.1.2.1 + valuationIdentity_5 p x.1.2.2) + 2 * (K * Z) :=
    calc _ ≤ ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) := h2
      _ < ((N * p ^ m : ℕ) : ℝ≥0∞) * (Z * Z) + Z * Z := ENNReal.lt_add_right hNZ (mul_ne_zero hZ0 hZ0)
      _ = ((N * p ^ m + 1 : ℕ) : ℝ≥0∞) * (Z * Z) := by push_cast; ring
      _ ≤ _ := hU
      _ = _ := by ring
  exact lt_of_add_lt_add_right h3

end Arithmetic.ChartVanishingPolynomial
