import P.MilnorWoodMethod.GoodReductionHeights.Target

noncomputable section

open Set

namespace Arithmetic.HeightTransfer

open MilnorWood MilnorWood.Cone MilnorWood.CoversAndRothBounds
open Hyperbolic (detIdentity DominatesImpl)

theorem valueNonneg_9 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ detIdentity v := Finset.sum_nonneg fun _ _ => by positivity

theorem normLeSum_5 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ detIdentity v :=
  Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ i)

theorem detIdentityLeCard {ι : Type} [Fintype ι] (v : ι → ℂ) {b : ℝ} (h : ∀ i, ‖v i‖ ^ 2 ≤ b) : detIdentity v ≤ Fintype.card ι * b :=
  (Finset.sum_le_card_nsmul _ _ b fun i _ => h i).trans_eq (by simp)

theorem detIdentityLeCard_5 {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℂ) : ∃ i, detIdentity v ≤ Fintype.card ι * ‖v i‖ ^ 2 :=
  (Finite.exists_max fun i => ‖v i‖ ^ 2).imp fun _ h => detIdentityLeCard v h

variable {k K : Type} [Field k] [Field K] [Algebra k K] [Algebra k ℂ] {R : Subalgebra k K} {n : ℕ}

theorem algebraMapInProof_2 (φ : MvPolynomialAevalCondition R) {a b : K} (ha : a ∈ R) (hb : b ∈ R) : φ.val (a * b) = φ.val a * φ.val b := by
  simp only [MvPolynomialAevalCondition.val, R.mul_mem ha hb, ha, hb, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ ⟨b, hb⟩

theorem valuationEqUnder (φ : MvPolynomialAevalCondition R) {a : K} (ha : a ∈ R) (e : ℕ) : φ.val (a ^ e) = φ.val a ^ e := by
  simp only [MvPolynomialAevalCondition.val, R.pow_mem ha e, ha, ↓reduceDIte]
  exact map_pow (show R →ₐ[k] ℂ from φ) ⟨a, ha⟩ e

theorem valuationEqOne (φ : MvPolynomialAevalCondition R) : φ.val (1 : K) = 1 := by
  simp only [MvPolynomialAevalCondition.val, R.one_mem, ↓reduceDIte]
  exact map_one (show R →ₐ[k] ℂ from φ)

theorem valuationNeZero (φ : MvPolynomialAevalCondition R) {s : K} (hs : s ∈ R) (hs' : s⁻¹ ∈ R) (h₀ : s ≠ 0) : φ.val s ≠ 0 :=
  left_ne_zero_of_mul (by rw [← algebraMapInProof_2 φ hs hs', mul_inv_cancel₀ h₀, valuationEqOne]; exact one_ne_zero)

theorem arithmeticPos_2 {ι : Type} [Fintype ι] (φ : MvPolynomialAevalCondition R) {w : ι → K} (i : ι) (hs : w i ∈ R) (hs' : (w i)⁻¹ ∈ R)
    (h₀ : w i ≠ 0) : 0 < detIdentity (φ.inlIdentity w) :=
  (pow_pos (norm_pos_iff.2 (valuationNeZero φ hs hs' h₀)) 2).trans_le (normLeSum_5 (φ.inlIdentity w) i)

theorem existsEqOn (A : MvPolynomialLenData k K n) (P : FilterCondition_2 K) (a : Fin A.N → Fin n → ℕ) {U : SpaceMvPolynomialIsCoveringMapOnData (MvPolynomialAevalCondition R) n}
    (c M s r : ℕ) (real : DerivationDimKerIsClopenFormallyData U A.submonoidEndRes A.D) (hA : ∀ i, A.w i ∈ R) (hw : ∀ i l, P.w i l ∈ R ∧ (P.w i l)⁻¹ ∈ R)
    (hω : ∀ b, A.σ b ^ c * integralIdentity_3 A a b ∈ R) (b₀ : Fin A.N) (inv : (A.σ b₀ ^ c * integralIdentity_3 A a b₀)⁻¹ ∈ R)
    (dimInProof_29 : A.σ b₀ ^ c * integralIdentity_3 A a b₀ ≠ 0) {l₀ : Fin P.len} (w₀ : P.w 0 l₀ ≠ 0) (one : P.w 1 l₀ = 1) {q : K}
    (hq : q ∈ R) (hq' : q⁻¹ ∈ R) (q₀ : q ≠ 0)
    (dom : ∀ z : Fin P.len × Fin (n + 1), DominatesImpl k (fun y : Fin A.N × Fin P.len =>
      (A.σ y.1 ^ c * integralIdentity_3 A a y.1) ^ M * P.w 4 y.2 ^ r) (P.w 0 z.1 ^ s * q * A.w (A.o z.2) ^ (c * M))) :
    ∃ h ∈ U.isBoundedAtImInftyGtModularForm (target A P a U c M s 0 r), h ≠ 0 := by
  classical
  choose B hB using fun z : Fin P.len × Fin (n + 1) => real.normLeEval _ _ _
    (fun y => by exact R.mul_mem (R.pow_mem (hω y.1) M) (R.pow_mem (hw 4 y.2).1 r))
    (by exact R.mul_mem (R.mul_mem (R.pow_mem (hw 0 z.1).1 s) hq) (R.pow_mem (hA _) _)) (dom z)
  refine ⟨U.Ω.indicator (MvPolynomialAevalCondition.val q), ⟨fun O σ hσ => ((real.detIdentityZeroLeOne q hq).1 O σ hσ).congr fun ζ hζ => by
    simp [Function.comp, indicator_of_mem (hσ.2.2 ζ hζ).1], fun x hx => indicator_of_notMem hx _,
    (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((∑ z, |B z|) * (A.N * P.len)), fun φ hφ => ?_⟩, fun h => ?_⟩
  swap
  · obtain ⟨x, hx⟩ := real.dimKer.2.nonempty
    exact valuationNeZero x hq hq' q₀ ((indicator_of_mem hx _).symm.trans (congrFun h x))
  have : Nonempty (Fin P.len) := ⟨l₀⟩
  have N₀ := arithmeticPos_2 φ l₀ (hw 0 l₀).1 (hw 0 l₀).2 w₀
  have N₁ : 1 ≤ detIdentity (φ.inlIdentity (P.w 1)) := by simpa [MvPolynomialAevalCondition.inlIdentity, one, valuationEqOne] using normLeSum_5 (φ.inlIdentity (P.w 1)) l₀
  have hArithmeticPosIdentity := arithmeticPos_2 φ (w := fun b => A.σ b ^ c * integralIdentity_3 A a b) b₀ (hω b₀) inv dimInProof_29
  have N₄ := valueNonneg_9 (φ.inlIdentity (P.w 4))
  have hValueNonnegIdentity_10 := valueNonneg_9 (φ.inlIdentity A.submonoidEndRes)
  have sum : detIdentity (φ.inlIdentity (A.w ∘ A.o)) = 1 + detIdentity (φ.inlIdentity A.submonoidEndRes) := by
    simp only [detIdentity, MvPolynomialAevalCondition.inlIdentity, Fin.sum_univ_succ, Function.comp, A.one, valuationEqOne, norm_one, one_pow]
    rfl
  obtain ⟨l, hl⟩ := detIdentityLeCard_5 (φ.inlIdentity (P.w 0))
  obtain ⟨i, hi⟩ := detIdentityLeCard_5 (φ.inlIdentity (A.w ∘ A.o))
  rw [sum] at hi
  have evalEqZero_3 := detIdentityLeCard (φ.inlIdentity fun y : Fin A.N × Fin P.len => (A.σ y.1 ^ c * integralIdentity_3 A a y.1) ^ M * P.w 4 y.2 ^ r)
    (b := detIdentity (φ.inlIdentity fun b => A.σ b ^ c * integralIdentity_3 A a b) ^ M * (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r) fun y => by
      rw [MvPolynomialAevalCondition.inlIdentity, algebraMapInProof_2 φ (R.pow_mem (hω _) _) (R.pow_mem (hw 4 _).1 _), valuationEqUnder φ (hω _), valuationEqUnder φ (hw 4 _).1,
        norm_mul, norm_pow, norm_pow, mul_pow, pow_right_comm _ M, pow_right_comm _ r]
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (normLeSum_5 (φ.inlIdentity fun b => A.σ b ^ c * integralIdentity_3 A a b) y.1) M)
        (pow_le_pow_left₀ (by positivity) ((normLeSum_5 (φ.inlIdentity (P.w 4)) y.2).trans (by linarith)) r) (by positivity)
        (by positivity)
  have key := (hB (l, i) φ).trans (mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun z => |B z|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ _))) evalEqZero_3 (valueNonneg_9 _) (by positivity))
  rw [algebraMapInProof_2 φ (R.mul_mem (R.pow_mem (hw 0 _).1 _) hq) (R.pow_mem (hA _) _), algebraMapInProof_2 φ (R.pow_mem (hw 0 _).1 _) hq,
    valuationEqUnder φ (hw 0 _).1, valuationEqUnder φ (hA _), norm_mul, norm_mul, norm_pow, norm_pow, mul_pow, mul_pow,
    pow_right_comm _ s, pow_right_comm _ (c * M)] at key
  have value : Real.exp (target A P a U c M s 0 r φ) = detIdentity (φ.inlIdentity fun b => A.σ b ^ c * integralIdentity_3 A a b) ^ M *
      (1 + detIdentity (φ.inlIdentity (P.w 4))) ^ r * detIdentity (φ.inlIdentity (P.w 1)) ^ s /
        (detIdentity (φ.inlIdentity (P.w 0)) ^ s * (1 + detIdentity (φ.inlIdentity A.submonoidEndRes)) ^ (c * M)) := by
    refine (congrArg Real.exp ?_).trans (Real.exp_log (by positivity))
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, target, fieldEquivMatrixCondition, FilterCondition_2.vEqAlgebraicIndependent, FilterCondition_2.factorialBound, SpaceMvPolynomialIsCoveringMapOnData.α, real.proj, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [indicator_of_mem hφ, value, mul_div_assoc', le_div_iff₀ (by positivity)]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at key hl hi
  calc _ ≤ ‖φ.val q‖ ^ 2 * ((P.len * ‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ((n + 1) * ‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ N₀.le hl s) (pow_le_pow_left₀ (by positivity) hi _)
          (by positivity) (by positivity)) (by positivity)
    _ = (P.len : ℝ) ^ s * (n + 1) ^ (c * M) * ((‖φ.val (P.w 0 l)‖ ^ 2) ^ s * ‖φ.val q‖ ^ 2 *
          (‖φ.val (A.w (A.o i))‖ ^ 2) ^ (c * M)) * 1 := by rw [mul_pow, mul_pow]; ring
    _ ≤ _ := (mul_le_mul (mul_le_mul_of_nonneg_left key (by positivity)) (one_le_pow₀ (n := s) N₁) zero_le_one
          (by positivity)).trans_eq (by ring)

end Arithmetic.HeightTransfer
