import P.NumberFieldAbc.RelativeForm.Height
import P.NumberFieldAbc.RelativeForm.ValueNonnegUnfold

noncomputable section
namespace Arithmetic.RelativeForm
open MvPolynomial NumberField Module Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.V.EffectiveForm Arithmetic.One Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.UniformVojtaSteps
open AbcStatement (ht logarithmicRadical)

theorem lStrictBound (d n L : ℕ) : L < factorialInProof_18 d n L :=
  Nat.lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem lLePow (d n : ℕ) : ∀ s L, L ≤ (fun L => factorialInProof_18 d n L + d + 3)^[s] L
  | 0, _ => le_rfl
  | s + 1, L => by
    rw [Function.iterate_succ_apply]
    exact (by have := lStrictBound d n L; omega : L ≤ factorialInProof_18 d n L + d + 3).trans
        (lLePow d n s _)

theorem powBoundInProof_551 (m d : ℕ) : (2 ^ 2 ^ m + 2) ^ (d + 3) ≤ 2 ^ 2 ^ (m + d + 3) := by
  have h0 : 2 ≤ 2 ^ 2 ^ m := Nat.le_self_pow (by positivity) 2
  have h1 : 2 ^ 2 ^ m + 2 ≤ 2 ^ (2 ^ m + 1) := by rw [pow_succ]; omega
  have h2 : (2 ^ m + 1) * (d + 3) ≤ 2 ^ (m + d + 3) := by
    have a : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by rw [pow_succ]; have := Nat.one_le_two_pow (n := m); omega
    have b : d + 3 ≤ 2 ^ (d + 2) := Nat.lt_two_pow_self
    calc _ ≤ 2 ^ (m + 1) * 2 ^ (d + 2) := Nat.mul_le_mul a b
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc _ ≤ (2 ^ (2 ^ m + 1)) ^ (d + 3) := Nat.pow_le_pow_left h1 _
    _ = 2 ^ ((2 ^ m + 1) * (d + 3)) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos h2

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hg : g ≤ g') (hP : Bounded g P) :
    Bounded g' P :=
  ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem boundedDegree_42 {σ : Type} {r g g' : ℕ} {𝓛 : IsAlgClosedCharZeroCondition_2 σ r} (hg : g ≤ g') (h : 𝓛.CardNatAbsCondition g) :
    𝓛.CardNatAbsCondition g' :=
  ⟨h.1.trans hg, fun i => boundedDegree hg (h.2.1 i), fun i => boundedDegree hg (h.2.2 i)⟩

def emptyElim_2 (d : ℕ) : IsAlgClosedCharZeroCondition_2 (Fin d) 0 where
  γ := Empty
  c := Empty.elim
  s := d
  e := Function.Embedding.refl _
  R := fun _ => 0
  ρ := Fin.elim0

theorem emptyElim_5 (d g : ℕ) : (emptyElim_2 d).CardNatAbsCondition g :=
  ⟨by
    have : IsEmpty (emptyElim_2 d).γ := (inferInstance : IsEmpty Empty)
    rw [Fintype.card_eq_zero]; exact Nat.zero_le g,
    fun _ => ⟨by simp [emptyElim_2], by simp [emptyElim_2]⟩, fun i => i.elim0⟩

theorem emptyElim_6 {k : Type} [Field k] (d : ℕ) (c : (emptyElim_2 d).γ → k) (a : Fin d → k) :
    LamAevalCondition (emptyElim_2 d) c a :=
  ⟨fun i hi => (hi (Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩)).elim,
    fun _ hvImpl _ => funext fun l => hvImpl l (Finset.mem_map.2 ⟨l, Finset.mem_univ _, rfl⟩)⟩

theorem heightEqOne_2 {k : Type} [Field k] [NumberField k] (d : ℕ) (c : (emptyElim_2 d).γ → k) :
    heightImpl c = 1 := by
  have : IsEmpty (emptyElim_2 d).γ := (inferInstance : IsEmpty Empty)
  simp [heightImpl]

theorem valueNonneg_123 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem mulLePow_85 (T g d : ℕ) (hg : 1 ≤ g) : 2 * T ≤ (2 * (g + 1) ^ d * T + 2) ^ g := by
  have h1 : 1 ≤ (g + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  have h2 : 2 * T ≤ 2 * (g + 1) ^ d * T := by nlinarith
  calc 2 * T ≤ 2 * (g + 1) ^ d * T + 2 := by omega
    _ ≤ _ := Nat.le_self_pow (by omega) _

theorem hcLeH {T g d : ℕ} {hc hc' sl H : ℝ} (H0 : 0 ≤ H)
    (h' : hc' ≤ hc + ((g : ℝ) + 1) ^ d * (H / (((2 * (g + 1) ^ d * T : ℕ) : ℝ) + 1)))
    (hJImpl : 2 * ((T : ℝ) * (hc + sl)) ≤ H) : (T : ℝ) * (hc' + sl) ≤ H := by
  push_cast at h'
  have a0 : (0 : ℝ) ≤ ((g : ℝ) + 1) ^ d := by positivity
  have powerSeries : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have key : (T : ℝ) * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) ≤ H / 2 := by
    have D0Impl : (0 : ℝ) < 2 * ((g : ℝ) + 1) ^ d * T + 1 := by positivity
    have q : ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ D0Impl]; linarith
    calc _ = ((g : ℝ) + 1) ^ d * T / (2 * ((g : ℝ) + 1) ^ d * T + 1) * H := by ring
      _ ≤ 1 / 2 * H := mul_le_mul_of_nonneg_right q H0
      _ = H / 2 := by ring
  calc (T : ℝ) * (hc' + sl)
      ≤ T * (hc + ((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1)) + sl) :=
        mul_le_mul_of_nonneg_left (by linarith) powerSeries
    _ = T * (hc + sl) + T * (((g : ℝ) + 1) ^ d * (H / (2 * ((g : ℝ) + 1) ^ d * T + 1))) := by ring
    _ ≤ H := by linarith

theorem dualContractionCoordinateCompare : AbcRelativeFixedDegreeCondition := by
  intro hL hN hZImpl hC hS d n k F _ _ _ _ _ hd x₀ h0 h1
  by_contra hlt
  rw [not_le] at hlt
  have updateEqArithmeticAction : ∀ B : ℕ, 1 ≤ logFinrank B k := fun B => ((hL k).2 B).1
  have submoduleInProof_269 : ∀ B B' : ℕ, B ≤ B' → logFinrank B k ≤ logFinrank B' k :=
      fun B B' h => ((hL k).2 B).2.2 B' h
  have H0 : 0 ≤ ht x₀ := valueNonneg_123 x₀
  have ContainsSpecialLinearPtsCondition : 0 ≤ logarithmicRadical x₀ + cfInProof F := add_nonneg (abcStatementNonneg x₀) (valueNonneg_11 F)
  have P0 : 0 ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + cfInProof F) := mul_nonneg (by positivity) ContainsSpecialLinearPtsCondition
  have S0 : 0 ≤ (arithmeticRelativeForm_2 d n : ℝ) * logFinrank (arithmeticRelativeForm_3 d n) k :=
    mul_nonneg (Nat.cast_nonneg _) (by linarith [updateEqArithmeticAction (arithmeticRelativeForm_3 d n)])
  have hlt' : (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical x₀ + cfInProof F) +
      arithmeticRelativeForm_2 d n * logFinrank (arithmeticRelativeForm_3 d n) k < ht x₀ := by
    simp only [logFinrank, cfInProof]; linarith
  have hX : ht x₀ / (n + 2) ≤ integralIdentityCoeffIdentity x₀ := by
    have e : (1 + 1 / ((n : ℝ) + 1)) = (n + 2) / (n + 1) := by field_simp; ring
    have : ((n : ℝ) + 2) / (n + 1) * (logarithmicRadical x₀ + cfInProof F) ≤ ht x₀ := by rw [← e]; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at this
    rw [integralIdentityCoeffIdentity, div_le_iff₀ (by positivity)]
    linarith
  have binaryPolynomialLam : ∀ (s L : ℕ) (𝓛 : IsAlgClosedCharZeroCondition_2 (Fin d) 0) (c : 𝓛.γ → k), 𝓛.s = s → d + n + 2 ≤ L →
      𝓛.CardNatAbsCondition (2 ^ 2 ^ L) → LamAevalCondition 𝓛 c (lmulCharpoly k d x₀) →
      2 ^ 2 ^ (fun L => factorialInProof_18 d n L + d + 3)^[s] L ≤ arithmeticRelativeForm_3 d n →
      (valuationEqAlgebraMap d n s L : ℝ) * (heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k) ≤ ht x₀ → False := by
    intro s
    induction s with
    | zero =>
      intro L 𝓛 c hs _ heightLeFinrank hst _ hJImpl
      have z := hZImpl d k d (2 ^ 2 ^ L) 𝓛 c (lmulCharpoly k d x₀) le_rfl heightLeFinrank hst hs
      have ch := (hC k F d x₀ hd).1
      have hc0 : 0 ≤ heightImpl c := by
        unfold heightImpl; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            valueNonneg_123 (c i); linarith
      have : (existsLogCard d 3 (2 ^ 2 ^ L) : ℝ) * heightImpl c ≤
          (valuationEqAlgebraMap d n 0 L : ℝ) * (heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k) := by
        rw [valuationEqAlgebraMap]; exact mul_le_mul_of_nonneg_left (by linarith [updateEqArithmeticAction (arithmeticRelativeForm_3 d n)])
            (Nat.cast_nonneg _)
      linarith
    | succ s ih =>
      intro L 𝓛 c hs hL heightLeFinrank hst hE hJImpl
      have hl := lStrictBound d n L
      have hitImpl : (fun L => factorialInProof_18 d n L + d + 3)^[s + 1] L =
          (fun L => factorialInProof_18 d n L + d + 3)^[s] (factorialInProof_18 d n L + d + 3) :=
              Function.iterate_succ_apply _ s L
      have hFactorialEqBy_6 : 2 ^ 2 ^ factorialInProof_18 d n L ≤ arithmeticRelativeForm_3 d n := by
        refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos ?_)) hE
        have := lLePow d n s (factorialInProof_18 d n L + d + 3)
        rw [hitImpl]; omega
      have hc0 : 0 ≤ heightImpl c := by
        unfold heightImpl; have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            valueNonneg_123 (c i); linarith
      have A0Impl : 0 ≤ heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k := by linarith [updateEqArithmeticAction (arithmeticRelativeForm_3 d n)]
      rw [valuationEqAlgebraMap] at hJImpl
      have LamAlgebraicNumbersCondition : (((2 * (2 ^ 2 ^ factorialInProof_18 d n L + 1) ^ d * valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3) + 2) ^
          2 ^ 2 ^ factorialInProof_18 d n L : ℕ) : ℝ) * (heightImpl c + logFinrank (2 ^ 2 ^ factorialInProof_18 d n L) k) ≤
              ht x₀ :=
        le_trans (mul_le_mul_of_nonneg_left (by linarith [submoduleInProof_269 _ _ hFactorialEqBy_6]) (Nat.cast_nonneg _)) hJImpl
      have rel := hS k F d n L (2 * (2 ^ 2 ^ factorialInProof_18 d n L + 1) ^ d * valuationEqAlgebraMap d n s
          (factorialInProof_18 d n L + d + 3)) x₀ 𝓛 c
        hd h0 h1 heightLeFinrank hst (by omega) hL hX LamAlgebraicNumbersCondition
      have hFactorialIdentity_6 : 2 ^ 2 ^ L ≤ 2 ^ 2 ^ factorialInProof_18 d n L :=
        Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hl.le)
      obtain ⟨renameInProof_8, c', sz', st', hs', hh'⟩ := hN k d (2 ^ 2 ^ factorialInProof_18 d n L) 𝓛 c (lmulCharpoly k d x₀) _
        (boundedDegree_42 hFactorialIdentity_6 heightLeFinrank) hst rel
      have T2Impl := mulLePow_85 (valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3))
          (2 ^ 2 ^ factorialInProof_18 d n L) d
        Nat.one_le_two_pow
      have hJ2 : 2 * ((valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3) : ℝ) *
          (heightImpl c + logFinrank (arithmeticRelativeForm_3 d n) k)) ≤
          ht x₀ := by
        rw [← mul_assoc]
        refine le_trans (mul_le_mul_of_nonneg_right ?_ A0Impl) hJImpl
        exact_mod_cast T2Impl
      refine ih (factorialInProof_18 d n L + d + 3) renameInProof_8 c' (by omega) (by omega)
        (boundedDegree_42 (powBoundInProof_551 _ _) sz') st' (hitImpl ▸ hE) (hcLeH H0 hh' hJ2)
  refine binaryPolynomialLam d (d + n + 2) (emptyElim_2 d) (fun i => Empty.elim i) rfl le_rfl (emptyElim_5 _ _)
      (emptyElim_6 _ _ _)
    le_rfl ?_
  rw [heightEqOne_2]
  have hF : (arithmeticRelativeForm_2 d n : ℝ) = 2 * valuationEqAlgebraMap d n d (d + n + 2) := by
    rw [arithmeticRelativeForm_2]; push_cast; ring
  have pairIdentity : (0 : ℝ) ≤ valuationEqAlgebraMap d n d (d + n + 2) := Nat.cast_nonneg _
  have := updateEqArithmeticAction (arithmeticRelativeForm_3 d n)
  calc (valuationEqAlgebraMap d n d (d + n + 2) : ℝ) * (1 + logFinrank (arithmeticRelativeForm_3 d n) k)
      ≤ valuationEqAlgebraMap d n d (d + n + 2) * (2 * logFinrank (arithmeticRelativeForm_3 d n) k) :=
          mul_le_mul_of_nonneg_left (by linarith) pairIdentity
    _ = arithmeticRelativeForm_2 d n * logFinrank (arithmeticRelativeForm_3 d n) k := by rw [hF]; ring
    _ ≤ ht x₀ := by linarith

end Arithmetic.RelativeForm

end

namespace Arithmetic.RelativeForm
open Arithmetic.One Arithmetic.V.GrowthSteps
open AbcStatement (tower)

theorem addLeFactorial_3 {d n L : ℕ} (hL : d + 2 ≤ L) :
    factorialInProof_18 d n L + d + 3 ≤ (d + 3).factorial ^ 76 * (n + 2) * L := by
  have pairIdentity_2 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
  have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
  rw [factorialInProof_18, arithmeticOne_2, factorialInProof_3]
  generalize (d + 3).factorial = f at pairIdentity_2 fd
  have h1 : (f ^ 6) ^ 3 + 1 ≤ f ^ 19 := by
    have : 0 < f ^ 18 := by positivity
    rw [show (f ^ 6) ^ 3 = f ^ 18 by ring, pow_succ f 18]
    nlinarith [Nat.mul_le_mul_left (f ^ 18) pairIdentity_2]
  have h2 : 10 ^ 12 * 2 * 15 ≤ f ^ 18 := le_trans (by norm_num) (Nat.pow_le_pow_left pairIdentity_2 18)
  have h3 : 1 ≤ (f ^ 19) ^ 3 * (n + 2) * L :=
      Nat.mul_pos (Nat.mul_pos (by positivity) (by omega)) (by omega)
  have h4 : f ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) := by
    have : f ≤ f ^ 18 := Nat.le_self_pow (by norm_num) f
    nlinarith [Nat.mul_le_mul_left (f ^ 18) h3]
  have hk : 10 ^ 12 * ((f ^ 6) ^ 3 + 1) ^ 3 * (2 * (n + 2)) * (L + 8 * (d + 3) + 1) ≤
      10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) := by gcongr; omega
  calc _ ≤ 10 ^ 12 * (f ^ 19) ^ 3 * (2 * (n + 2)) * (14 * L) + f := by omega
    _ ≤ 10 ^ 12 * 2 * 15 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by nlinarith
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) + f := by gcongr
    _ ≤ f ^ 18 * ((f ^ 19) ^ 3 * (n + 2) * L) * f := by nlinarith
    _ = _ := by ring

theorem lStrictBound_2 (d n L : ℕ) : L < factorialInProof_18 d n L :=
  le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))

theorem lLePow_2 (d n s : ℕ) : ∀ L, L ≤ (fun L => factorialInProof_18 d n L + d + 3)^[s] L := by
  induction s with
  | zero => exact fun L => le_rfl
  | succ s ih =>
    intro L
    rw [Function.iterate_succ_apply]
    exact le_trans (by have := lStrictBound_2 d n L; omega) (ih _)

theorem addLeFactorial_7 (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    (fun L => factorialInProof_18 d n L + d + 3)^[s] L ≤ ((d + 3).factorial ^ 76 * (n + 2)) ^ s * L := by
  induction s with
  | zero => intro L _; simp
  | succ s ih =>
    intro L hL
    rw [Function.iterate_succ_apply, pow_succ, mul_assoc]
    exact (ih _ (by omega)).trans (Nat.mul_le_mul_left _ (addLeFactorial_3 hL))

theorem powBoundInProof_583 (bGt : MonotoneConditionCondition) {d L : ℕ} (hL : d + 2 ≤ L) :
    existsLogCard d 3 (2 ^ 2 ^ L) ≤ 2 ^ 2 ^ 2 ^ (L + 13) := by
  have h0 : existsLogCard d 3 (2 ^ 2 ^ L) ≤ (d + 2 ^ 2 ^ L + 2) ^ (d + 11) ^ (2 * 9 ^ 3) :=
      (bGt d).2.1 (9 ^ 3) _
  have hL1Impl : L + 1 ≤ 2 ^ L := Nat.lt_two_pow_self
  have hb : 2 ^ L ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le
  have hd : d + 11 ≤ 2 ^ (d + 4) := by
    have : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    rw [pow_add]
    omega
  have hbase : d + 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    rw [pow_succ]
    omega
  have hexpImpl : (2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) ≤ 2 ^ 2 ^ (L + 13) := by
    have h13 : 2 ^ (L + 13) = 2 ^ L * 8192 := by rw [pow_add]; norm_num
    calc _ ≤ 2 ^ (L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3)) := by
          gcongr
          rw [pow_succ]
          have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
          omega
      _ = 2 ^ (L + 1 + (d + 4) * (2 * 9 ^ 3)) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [h13]; norm_num; omega)
  refine h0.trans ?_
  calc _ ≤ (2 ^ (2 ^ L + 1)) ^ (d + 11) ^ (2 * 9 ^ 3) := Nat.pow_le_pow_left hbase _
    _ ≤ (2 ^ (2 ^ L + 1)) ^ (2 ^ (d + 4)) ^ (2 * 9 ^ 3) :=
        Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_left hd _)
    _ = 2 ^ ((2 ^ L + 1) * 2 ^ ((d + 4) * (2 * 9 ^ 3))) := by rw [← pow_mul, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right two_pos hexpImpl

theorem sizeLeTower (bGt : MonotoneConditionCondition) (d n s : ℕ) : ∀ L, d + 2 ≤ L →
    valuationEqAlgebraMap d n s L ≤ 2 ^ 2 ^ 2 ^ ((fun L => factorialInProof_18 d n L + d + 3)^[s] L + s + 13) := by
  induction s with
  | zero =>
    intro L hL
    rw [valuationEqAlgebraMap, Function.iterate_zero_apply, add_zero]
    exact powBoundInProof_583 bGt hL
  | succ s ih =>
    intro L hL
    have h₁ := ih (factorialInProof_18 d n L + d + 3) (by omega)
    have h₂ := lLePow_2 d n s (factorialInProof_18 d n L + d + 3)
    rw [valuationEqAlgebraMap, Function.iterate_succ_apply, show ∀ X, X + (s + 1) + 13 =
        X + s + 13 + 1 from fun X => by ring]
    generalize (fun L => factorialInProof_18 d n L + d + 3)^[s] (factorialInProof_18 d n L + d + 3) = X at h₁ h₂ ⊢
    generalize valuationEqAlgebraMap d n s (factorialInProof_18 d n L + d + 3) = F at h₁
    generalize factorialInProof_18 d n L = S at h₂ ⊢
    have hE : S + d + 16 ≤ X + s + 13 := by omega
    generalize X + s + 13 = E at h₁ hE ⊢
    have hS : 2 ^ S < 2 ^ E := Nat.pow_lt_pow_right one_lt_two (by omega)
    have hd : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
    have hS1 : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hP : (2 ^ S + 1) * d + 2 ≤ 2 ^ E := by
      have h : 2 ^ (S + 1 + d) ≤ 2 ^ E := Nat.pow_le_pow_right two_pos (by omega)
      rw [pow_add, pow_succ] at h
      nlinarith [Nat.mul_le_mul_left (2 ^ S) hd]
    have arithmeticEffectiveForm_61 : E < 2 ^ E := Nat.lt_two_pow_self
    rw [pow_succ 2 E]
    generalize 2 ^ E = G at h₁ hS hP arithmeticEffectiveForm_61 ⊢
    have hb : (2 ^ 2 ^ S + 1) ^ d ≤ 2 ^ ((2 ^ S + 1) * d) := by
      rw [pow_mul]
      refine Nat.pow_le_pow_left ?_ d
      have : 1 ≤ 2 ^ 2 ^ S := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have errInProof_16 : (2 ^ S + 1) * d + 2 ≤ 2 ^ G := hP.trans Nat.lt_two_pow_self.le
    have hinImpl : 2 * (2 ^ 2 ^ S + 1) ^ d * F + 2 ≤ 2 ^ 2 ^ (G + 1) := by
      have hpos : 1 ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G := Nat.one_le_iff_ne_zero.2 (by positivity)
      calc _ ≤ 2 * 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G + 2 := by gcongr
        _ ≤ 2 ^ ((2 ^ S + 1) * d) * 2 ^ 2 ^ G * 2 ^ 2 := by nlinarith
        _ = 2 ^ ((2 ^ S + 1) * d + 2 + 2 ^ G) := by rw [pow_add, pow_add]; ring
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by rw [pow_succ]; omega)
    calc _ ≤ (2 ^ 2 ^ (G + 1)) ^ 2 ^ 2 ^ S := Nat.pow_le_pow_left hinImpl _
      _ = 2 ^ 2 ^ (G + 1 + 2 ^ S) := by rw [← pow_mul, ← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

theorem bGtFactorial : TowerFactorialCondition := fun bGt d n => by
  have hF := sizeLeTower bGt d n d (d + n + 2) (by omega)
  have hI := addLeFactorial_7 d n d (d + n + 2) (by omega)
  have hB : ((d + 3).factorial ^ 76 * (n + 2)) ^ d * (d + n + 2) + d + 13 <
      (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) := by
    have pairIdentity_2 : 6 ≤ (d + 3).factorial := Nat.factorial_le (by omega : 3 ≤ d + 3)
    have fd : d + 3 ≤ (d + 3).factorial := Nat.self_le_factorial _
    generalize (d + 3).factorial = g at pairIdentity_2 fd
    have g0Impl : 0 < g := by omega
    have A0Impl : 0 < (g ^ 76 * (n + 2)) ^ d := pow_pos (Nat.mul_pos (pow_pos g0Impl _) (by omega)) _
    have gg : 6 * g ≤ g * g := Nat.mul_le_mul_right g pairIdentity_2
    have genIdentity : n ≤ g * g * n := Nat.le_mul_of_pos_left n (Nat.mul_pos g0Impl g0Impl)
    calc _ ≤ (g ^ 76 * (n + 2)) ^ d * (d + n + 2 + d + 13) := by nlinarith
      _ < (g ^ 76 * (n + 2)) ^ d * (g * g * (n + 2)) := Nat.mul_lt_mul_of_pos_left (by nlinarith) A0Impl
      _ = g ^ (76 * d + 2) * (n + 2) ^ (d + 1) := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right g0Impl (by omega))
  generalize (d + 3).factorial ^ (80 * (d + 1)) * (n + 2) ^ (d + 1) = B at hB
  refine ⟨?_, ?_⟩
  · show 2 * valuationEqAlgebraMap d n d (d + n + 2) ≤ 2 ^ 2 ^ 2 ^ B
    generalize (fun L => factorialInProof_18 d n L + d + 3)^[d] (d + n + 2) = X at hF hI
    have h : 2 ^ 2 ^ (X + d + 13) < 2 ^ 2 ^ B :=
      Nat.pow_lt_pow_right one_lt_two (Nat.pow_lt_pow_right one_lt_two (by omega))
    calc _ ≤ 2 * 2 ^ 2 ^ 2 ^ (X + d + 13) := by gcongr
      _ = 2 ^ (2 ^ 2 ^ (X + d + 13) + 1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos h
  · show 2 ^ 2 ^ ((fun L => factorialInProof_18 d n L + d + 3)^[d] (d + n + 2)) ≤ 2 ^ 2 ^ B
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))

end Arithmetic.RelativeForm
