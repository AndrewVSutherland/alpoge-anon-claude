module
public import P.VarietiesOverNumberFields.SpecialisationAtPlaces.LiftCondition

@[expose] public section

noncomputable section
namespace Arithmetic.CompleteVarieties.LiftCondition_4
open AbcStatement NumberField Height Module Arithmetic.V Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveLogDerivatives Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl Arithmetic.V.SchemeSetting Variety

variable {G : ℕ → ℕ}

def arithmeticLiftCondition_2 (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[3] (g + 1)

def arithmeticLiftCondition_3 (G : ℕ → ℕ) (g : ℕ) : ℕ := (g + 1) * G (arithmeticLiftCondition_2 G g)

def arithmeticLiftCondition_4 (G : ℕ → ℕ) (e : ℕ → ℕ → ℕ) (g d : ℕ) : ℕ := e (arithmeticLiftCondition_3 G g) d + G (arithmeticLiftCondition_3 G g)

private theorem addBound_28 (hG : ValuationCondition G) (c : ℕ) : c + 2 ≤ G c :=
  (Nat.le_self_pow (by omega) (c + 2)).trans (hG.2 c)

private theorem powBoundInProof_49 (hG : ValuationCondition G) (c : ℕ) : (c + 2) * (c + 2) ≤ G c := by
  calc (c + 2) * (c + 2) = (c + 2) ^ 2 := (sq _).symm
    _ ≤ (c + 2) ^ (c + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G c := hG.2 c

private theorem powBoundInProof_6 (hG : ValuationCondition G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) :
    G^[i] b ≤ G^[j] b :=
  hG.1.monotone_iterate_of_le_map (by have := addBound_28 hG b; omega) hij

private theorem powBoundInProof_753 (hG : ValuationCondition G) {x b k : ℕ} (hx : x ≤ G^[k] b) :
    G x ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

private theorem addLePow_100 (hG : ValuationCondition G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x + y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := powBoundInProof_49 hG (G^[k] b)
  nlinarith

private theorem mulLePow_36 (hG : ValuationCondition G) {x y b k : ℕ} (hx : x ≤ G^[k] b)
    (hy : y ≤ G^[k] b) :
    x * y ≤ G^[k + 1] b := by
  rw [Function.iterate_succ_apply']
  have := powBoundInProof_49 hG (G^[k] b)
  have := Nat.mul_le_mul hx hy
  nlinarith

private theorem factorialBound_41 (hG : ValuationCondition G) (n : ℕ) : n.factorial ≤ G n :=
  calc n.factorial ≤ n ^ n := Nat.factorial_le_pow n
    _ ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
    _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G n := hG.2 n

private theorem addLePow_107 (hG : ValuationCondition G) {g b : ℕ} (hg : g ≤ b) :
    g + 1 ≤ G^[1] b ∧ G (arithmeticLiftCondition_2 G g) ≤ G^[5] b ∧ arithmeticLiftCondition_3 G g ≤ G^[6] b := by
  have h1 : g + 1 ≤ G^[1] b := by
    have := addBound_28 hG g
    have := hG.1 hg
    simp only [Function.iterate_one]
    omega
  have h4 : arithmeticLiftCondition_2 G g ≤ G^[4] b := by
    unfold arithmeticLiftCondition_2
    rw [show 4 = 3 + 1 from rfl, Function.iterate_add_apply]
    exact hG.1.iterate 3 h1
  have h5 : G (arithmeticLiftCondition_2 G g) ≤ G^[5] b := powBoundInProof_753 hG h4
  refine ⟨h1, h5, ?_⟩
  exact mulLePow_36 hG (h1.trans (powBoundInProof_6 hG b (by omega))) h5

private theorem factorialLePow_16 (hG : ValuationCondition G) {g d b : ℕ} (hg : g ≤ b) (hd : d ≤ b) :
    G (arithmeticLiftCondition_3 G g + d) + (d * G (arithmeticLiftCondition_2 G g) + 2 * d * (G (arithmeticLiftCondition_2 G g)).factorial) ≤
      G^[9] b := by
  obtain ⟨-, h5, h6Impl⟩ := addLePow_107 hG hg
  have hPowEqHiter : d ≤ G^[5] b := hd.trans (powBoundInProof_6 hG b (Nat.zero_le 5))
  have hPowEqPowBound_3 : d ≤ G^[6] b := hd.trans (powBoundInProof_6 hG b (Nat.zero_le 6))
  have hf : (G (arithmeticLiftCondition_2 G g)).factorial ≤ G^[6] b :=
    (factorialBound_41 hG _).trans (powBoundInProof_753 hG h5)
  have h2InProof_3 : 2 * d ≤ G^[6] b := by
    rw [two_mul]
    exact addLePow_100 hG hPowEqHiter hPowEqHiter
  have hdn : d * G (arithmeticLiftCondition_2 G g) ≤ G^[7] b :=
    (mulLePow_36 hG hPowEqHiter h5).trans (powBoundInProof_6 hG b (by omega))
  have hdfImpl : 2 * d * (G (arithmeticLiftCondition_2 G g)).factorial ≤ G^[7] b := mulLePow_36 hG h2InProof_3 hf
  have hsum : d * G (arithmeticLiftCondition_2 G g) + 2 * d * (G (arithmeticLiftCondition_2 G g)).factorial ≤ G^[8] b :=
    addLePow_100 hG hdn hdfImpl
  have hs : G (arithmeticLiftCondition_3 G g + d) ≤ G^[8] b :=
    powBoundInProof_753 hG (addLePow_100 hG h6Impl hPowEqPowBound_3)
  exact addLePow_100 hG hs hsum

private theorem logLeFactorial_5 (d N : ℕ) :
    (d : ℝ) * N + 2 * d * Real.log (N.factorial : ℝ) ≤ (d : ℝ) * N + 2 * d * (N.factorial : ℝ) := by
  have hpos : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have differentiableOnEqExp := Real.log_le_sub_one_of_pos hpos
  have hd : (0 : ℝ) ≤ 2 * d := by positivity
  nlinarith

theorem powLeLog (hG : ValuationCondition G) (e : ℕ → ℕ → ℕ) (g d : ℕ) :
    g + 1 ≤ arithmeticLiftCondition_2 G g ∧ G (G (G g)) ≤ arithmeticLiftCondition_2 G g ∧ 0 < G (arithmeticLiftCondition_2 G g) ∧ G (arithmeticLiftCondition_2 G g) ≤ arithmeticLiftCondition_3 G g ∧
      (g + 1) * G (arithmeticLiftCondition_2 G g) ≤ arithmeticLiftCondition_3 G g + 1 ∧ e (arithmeticLiftCondition_3 G g) d ≤ arithmeticLiftCondition_4 G e g d ∧
      G (arithmeticLiftCondition_2 G g) ≤ arithmeticLiftCondition_4 G e g d := by
  have hc : ∀ c, c + 2 ≤ G c := addBound_28 hG
  have hi : g + 1 ≤ arithmeticLiftCondition_2 G g := by
    have := powBoundInProof_6 hG (g + 1) (Nat.zero_le 3)
    simpa [arithmeticLiftCondition_2] using this
  have h3 : G (G (G g)) ≤ arithmeticLiftCondition_2 G g := by
    have : G^[3] g ≤ G^[3] (g + 1) := hG.1.iterate 3 (Nat.le_succ g)
    simpa [arithmeticLiftCondition_2] using this
  have hp : 0 < G (arithmeticLiftCondition_2 G g) := by have := hc (arithmeticLiftCondition_2 G g); omega
  have h12 : G (arithmeticLiftCondition_2 G g) ≤ arithmeticLiftCondition_3 G g := by
    unfold arithmeticLiftCondition_3
    exact Nat.le_mul_of_pos_left _ (Nat.succ_pos g)
  refine ⟨hi, h3, hp, h12, ?_, Nat.le_add_right _ _, ?_⟩
  · unfold arithmeticLiftCondition_3; omega
  · unfold arithmeticLiftCondition_4
    have : arithmeticLiftCondition_2 G g ≤ arithmeticLiftCondition_3 G g := by have := hc (arithmeticLiftCondition_2 G g); omega
    have := hG.1 this
    omega

theorem sLeAdd_2 {H X S E₀ : ℝ} {g a b d : ℕ} (hH : 0 ≤ H) (ha : 0 < a) (hab : (g + 1) * a ≤ b + 1)
    (hHLeAdd : H ≤ a * (X + d * a)) (hS : S ≤ 1 / (b + 1) * H + E₀) : S ≤ 1 / (g + 1) * X + (E₀ + d * a) := by
  have hb : (0 : ℝ) < (g + 1) * a := by positivity
  have hab' : ((g + 1 : ℕ) : ℝ) * a ≤ (b + 1 : ℕ) := by exact_mod_cast hab
  push_cast at hab'
  have hb1 : (0 : ℝ) < b + 1 := by linarith
  have hda : (0 : ℝ) ≤ d * a := by positivity
  have h1 : 1 / (b + 1) * H ≤ 1 / ((g + 1) * a) * H := by
    apply mul_le_mul_of_nonneg_right _ hH
    exact one_div_le_one_div_of_le hb hab'
  have h2 : 1 / ((g + 1) * a) * H ≤ 1 / (g + 1) * X + d * a / (g + 1) := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hb]
    have : (1 / (g + 1 : ℝ) * X + d * a / (g + 1)) * ((g + 1) * a) = a * (X + d * a) := by
      field_simp
    rw [this]; exact hHLeAdd
  have h3 : d * a / (g + 1 : ℝ) ≤ d * a := div_le_self hda (by linarith)
  linarith

theorem powLeLog_3 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (arithmeticLiftCondition_4 G (atSum G) g d) ≤ atSum G' g d ∧ ∀ L : ℝ, 0 ≤ L →
      L + G (arithmeticLiftCondition_3 G g + d) + (d * G (arithmeticLiftCondition_2 G g) + 2 * d * Real.log (G (arithmeticLiftCondition_2 G g)).factorial) ≤
        L + G' (g + d) := by
  have hG := h.1
  have hb : G^[9] (g + d) ≤ G' (g + d) := (powBoundInProof_6 hG _ (by omega)).trans (h.2 _)
  refine ⟨?_, fun L _ => ?_⟩
  · obtain ⟨-, -, h6Impl⟩ := addLePow_107 hG (Nat.le_add_right g d)
    have hPowEqPowBound_3 : d ≤ G^[6] (g + d) :=
      (Nat.le_add_left d g).trans (powBoundInProof_6 hG _ (Nat.zero_le 6))
    have h8Impl : G (arithmeticLiftCondition_3 G g + d) ≤ G^[8] (g + d) :=
      powBoundInProof_753 hG (addLePow_100 hG h6Impl hPowEqPowBound_3)
    have hPowEqOnePow : G (arithmeticLiftCondition_3 G g) ≤ G^[8] (g + d) :=
      (powBoundInProof_753 hG h6Impl).trans (powBoundInProof_6 hG _ (by omega))
    have h10Impl := powBoundInProof_753 hG (addLePow_100 hG h8Impl hPowEqOnePow)
    unfold arithmeticLiftCondition_4 atSum
    exact h10Impl.trans ((powBoundInProof_6 hG _ (by omega)).trans (h.2 _))
  · have hn := (factorialLePow_16 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := logLeFactorial_5 d (G (arithmeticLiftCondition_2 G g))
    push_cast at hn'
    linarith

theorem powLeLog_2 {G' : ℕ → ℕ} (h : Lift G G') (g d : ℕ) :
    G (arithmeticLiftCondition_4 G (fun g _ => G g) g d) ≤ G' g ∧ ∀ L : ℝ, 0 ≤ L →
      G (arithmeticLiftCondition_3 G g + d) * (1 + L) + (d * G (arithmeticLiftCondition_2 G g) + 2 * d * Real.log (G (arithmeticLiftCondition_2 G g)).factorial) ≤
        G' (g + d) * (1 + L) := by
  have hG := h.1
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨-, -, h6Impl⟩ := addLePow_107 hG (le_refl g)
    have h7 : G (arithmeticLiftCondition_3 G g) ≤ G^[7] g := powBoundInProof_753 hG h6Impl
    have h9Impl := powBoundInProof_753 hG (addLePow_100 hG h7 h7)
    unfold arithmeticLiftCondition_4
    exact h9Impl.trans ((powBoundInProof_6 hG _ (by omega)).trans (h.2 _))
  · have hb : G^[9] (g + d) ≤ G' (g + d) := (powBoundInProof_6 hG _ (by omega)).trans (h.2 _)
    have hn := (factorialLePow_16 hG (Nat.le_add_right g d) (Nat.le_add_left d g)).trans hb
    have hn' := (Nat.cast_le (α := ℝ)).2 hn
    have hE := logLeFactorial_5 d (G (arithmeticLiftCondition_2 G g))
    have differentiableOnEqExp : 0 ≤ Real.log ((G (arithmeticLiftCondition_2 G g)).factorial : ℝ) := Real.log_natCast_nonneg _
    push_cast at hn'
    have hE0 : (0 : ℝ) ≤
        d * G (arithmeticLiftCondition_2 G g) + 2 * d * Real.log ((G (arithmeticLiftCondition_2 G g)).factorial : ℝ) := by
      positivity
    nlinarith

end Arithmetic.CompleteVarieties.LiftCondition_4
