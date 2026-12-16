import Mathlib.NumberTheory.Height.MvPolynomial
import P.ExplicitAbelianVarieties.ThetaFunctions.SurjectiveIff
import P.ExplicitAbelianVarieties.ThetaFunctions.Matrix
import P.ExplicitAbelianVarieties.ThetaFunctions.CardEqSum

section
open ExplicitBounds.GroundNumberFieldCondition
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : ExplicitBoundsCarrier n → k} {a a' b b' : ExplicitBoundsCarrier n}

theorem injectiveRingHom_3 {e : algebraicClosureInProof →+* ℂ} {Ω c} {E : ℚ →
    algebraicClosureInProof} {θ : ExplicitBoundsCarrier n → algebraicClosureInProof} (h : AlgebraicClosureMatrixExpConstrData e Ω c E θ) :
    MatrixCardRoundData E θ :=
  ⟨EvenSubmoduleCardAddSubgroupData.keyMvPolynomial e.injective (RingHom.id _) (cNeZero_4 h) (by
    simpa only [h.ex, ← h.polynomialMvPolynomial] using expGt_2 h.sg (r := 2) two_ne_zero),
      cardEqSum_9 h⟩

theorem MatrixCardRoundData.map {R k' : Type} [CommRing R] [Field k'] {f : R →+* k}
    (i : Function.Injective f)
    (φ : R →+* k') {E : ℚ → R} {θ : ExplicitBoundsCarrier n → R} {c : k} (c₀ : c ≠ 0)
    (h : MatrixCardRoundData (fun t => f (E t)) fun a => c * f (θ a)) :
      MatrixCardRoundData (fun t => φ (E t)) fun a => φ (θ a) := by
  refine ⟨EvenSubmoduleCardAddSubgroupData.keyMvPolynomial i φ c₀ h.matrixInProof_21, fun a => ?_⟩
  have : (2 : R) ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : FactorialCarrier n 2, E (explicitBounds_7 (explicitBounds_9 b) (∑ j, a j)) * ∏ i,
        θ (a i + explicitBounds_9 b) :=
    i (mul_left_cancel₀ (pow_ne_zero 4 c₀) (by
      have := h.prodLeSum a
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
      simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using this))
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum] using congrArg φ this

theorem mNePow_2 (h : EvenSubmoduleCardAddSubgroupData 2 E θ) (t : ℚ) :
    ∃ m : ℕ, m ≠ 0 ∧ E t ^ m = 1 := by
  refine ⟨2 * t.den, mul_ne_zero two_ne_zero t.den_nz, ?_⟩
  rw [← zpow_natCast, ← (mulEqPow_18 h _ t).1, ← mulEqOne_47 h t.num,
    ← t.mul_den_eq_num]
  congr 1
  push_cast
  ring

theorem oneIdentity_379 {K : Type} [Field K] (v : AbsoluteValue K ℝ) {w : K}
    (h : ∃ m : ℕ, m ≠ 0 ∧ w ^ m = 1) :
    v w = 1 := by
  obtain ⟨m, z, e⟩ := h
  have := congrArg v e
  rw [map_pow, map_one] at this
  exact (pow_eq_one_iff_of_nonneg (v.nonneg _) z).1 this

theorem mulIdentity_1122 (h : EvenSubmoduleCardAddSubgroupData 2 E θ) {m : ℕ} (z : m ≠ 0)
    (l : m • a ∈ submoduleInProof_55 n) :
    ∃ (c : FactorialCarrier n m) (t : ℚ), θ a = E t * θ (explicitBounds_9 c) := by
  obtain ⟨c, e⟩ := subMemSubmodule_3 z l
  exact ⟨c, _, (congrArg θ (add_sub_cancel (explicitBounds_9 c) a).symm).trans (h.mapsToIdentity _ _ e)⟩

theorem cardEqSum_15 (h : MatrixCardRoundData E θ) {m : ℕ} (z : m ≠ 0) (d : 2 ∣ m) :
    ∃ (s : FactorialCarrier n m → FactorialCarrier n 2 → FactorialCarrier n m) (w : FactorialCarrier n m → FactorialCarrier n 2 →
      ℚ), ∀ t,
      2 ^ Fintype.card n * θ (explicitBounds_9 t) ^ 4 = ∑ b,
        E (w t b) * (θ (explicitBounds_9 (s t b)) * θ (explicitBounds_9 b) ^ 3) := by
  choose s w e using fun (x : FactorialCarrier n m) (b : FactorialCarrier n 2) =>
    mulIdentity_1122 h.matrixInProof_21 z (a := 2 • explicitBounds_9 x + explicitBounds_9 b) (by
      rw [smul_add, smul_comm]
      exact add_mem (nsmul_mem (submoduleMembership_13 z x) 2)
        (submoduleMembership_61 d (submoduleMembership_13 two_ne_zero b)))
  refine ⟨s, fun t b => explicitBounds_7 (explicitBounds_9 b) (2 • explicitBounds_9 t) + w t b,
    fun t => ?_⟩
  have := h.prodLeSum ![2 • explicitBounds_9 t, 0, 0, 0]
  have s₁ : ∑ j, (![2 • explicitBounds_9 t, 0, 0, 0] : Fin 4 →
    ExplicitBoundsCarrier n) j = 2 • explicitBounds_9 t := by simp [Fin.sum_univ_four]
  have s₂ : (2 : ℚ)⁻¹ • 2 • explicitBounds_9 t = explicitBounds_9 t := by module
  simp only [s₁, s₂, Fin.prod_univ_four, Matrix.cons_val, zero_sub, zero_add, h.matrixInProof_21.even,
    show 2 • explicitBounds_9 t - explicitBounds_9 t = explicitBounds_9 t by abel, e] at this
  refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun b _ => ?_))
  rw [h.matrixInProof_21.add]
  ring

theorem mulBoundInProof_318 {K T B : Type} [Field K] [Fintype T] [Fintype B] [Nonempty B]
    {X : T → K} {a : B → K}
    {s : T → B → T} {w : T → B → K} {q : K}
    (h : ∀ t, q * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) {c : ℝ} (h₂ : v q ≤ c)
    (h₃ : ∀ (f : B → K) (M : ℝ), 0 ≤ M → (∀ σ, v (f σ) ≤ M) → v (∑ σ, f σ) ≤ c * M) (t : T) :
    ∃ b, v (q * X t) ≤ c * v (a b) := by
  have : Nonempty T := ⟨t⟩
  have c0 : 0 ≤ c := (v.nonneg _).trans h₂
  obtain ⟨t₀, hm⟩ := Finite.exists_max fun t => v (X t)
  obtain ⟨b₀, ha⟩ := Finite.exists_max fun b => v (a b)
  refine ⟨b₀, ?_⟩
  have k := h₃ (fun b => w t₀ b * (X (s t₀ b) * a b ^ 3)) (v (X t₀) * v (a b₀) ^ 3) (by positivity)
    fun b => by
      rw [map_mul, hw, one_mul, map_mul, map_pow]
      exact mul_le_mul (hm _) (pow_le_pow_left₀ (v.nonneg _) (ha b) 3) (by positivity) (v.nonneg _)
  rw [← h, map_mul, map_pow] at k
  rw [map_mul]
  refine (mul_le_mul_of_nonneg_left (hm t) (v.nonneg _)).trans ?_
  rcases (v.nonneg (X t₀)).eq_or_lt with z | m1
  · rw [← z, mul_zero]
    positivity
  refine le_of_pow_le_pow_left₀ three_ne_zero (by positivity) (le_of_mul_le_mul_right ?_ m1)
  calc _ = v q ^ 2 * (v q * v (X t₀) ^ 4) := by ring
    _ ≤ c ^ 2 * (c * (v (X t₀) * v (a b₀) ^ 3)) :=
      mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h₂ 2) k (by positivity) (by positivity)
    _ = _ := by ring

theorem cardBound_288 {K T : Type} [Field K] [Fintype T] {X : T →
    K} {a : FactorialCarrier n 2 → K}
    {s : T → FactorialCarrier n 2 → T} {w : T → FactorialCarrier n 2 → K}
    (h : ∀ t, 2 ^ Fintype.card n * X t ^ 4 = ∑ b, w t b * (X (s t b) * a b ^ 3))
    (v : AbsoluteValue K ℝ) (hw : ∀ t b, v (w t b) = 1) (t : T) :
    (∃ b, v (2 ^ Fintype.card n * X t) ≤ 8 ^ Fintype.card n * v (a b)) ∧
      (IsNonarchimedean v → ∃ b, v (2 ^ Fintype.card n * X t) ≤ v (a b)) := by
  refine ⟨mulBoundInProof_318 h v hw ?_ (fun f M M0 b => ?_) t, fun u => ?_⟩
  · rw [map_pow]
    refine pow_le_pow_left₀ (v.nonneg _) ?_ _
    have := v.add_le 1 1
    rw [one_add_one_eq_two, map_one] at this
    linarith
  · refine (v.sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ M fun t _ => b t).trans ?_)
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ M0
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
  · simpa only [one_mul] using mulBoundInProof_318 (c := 1) h v hw (by
      rw [map_pow]
      refine pow_le_one₀ (v.nonneg _) ?_
      have := u 1 1
      rwa [one_add_one_eq_two, map_one, max_self] at this) (fun f M M0 b =>
        u.apply_sum_univ_le.trans (by rw [one_mul]; exact Real.iSup_le b M0)) t

theorem nNeSubmodule_2 (a : ExplicitBoundsCarrier n) :
    ∃ N : ℕ, N ≠ 0 ∧ N • a ∈ submoduleInProof_55 n := by
  obtain ⟨N, e⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Sum.elim a.1 a.2)
  have inlInr_2 : (N : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero N
  choose z e using e
  have : (N : ℤ) • a ∈ submoduleInProof_55 n :=
    submoduleIff_20.2 ⟨(fun i => z (.inl i), fun i => z (.inr i)),
    Prod.ext (funext fun i => (e (.inl i)).symm) (funext fun i => (e (.inr i)).symm)⟩
  refine ⟨(N : ℤ).natAbs, Int.natAbs_ne_zero.2 inlInr_2, ?_⟩
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq (N : ℤ) with q | q
  · rwa [← q]
  · rwa [← neg_mem_iff, ← neg_zsmul, ← q]

theorem MatrixCardRoundData.cardBound_232 (h : MatrixCardRoundData E θ) (v : AbsoluteValue k ℝ)
    (a : ExplicitBoundsCarrier n) :
    (∃ b : FactorialCarrier n 2, v (2 ^ Fintype.card n * θ a) ≤ 8 ^ Fintype.card n * v
      (θ (explicitBounds_9 b))) ∧
      (IsNonarchimedean v → ∃ b : FactorialCarrier n 2,
        v (2 ^ Fintype.card n * θ a) ≤ v (θ (explicitBounds_9 b))) := by
  obtain ⟨N, z, l⟩ := nNeSubmodule_2 a
  have z' : 2 * N ≠ 0 := mul_ne_zero two_ne_zero z
  obtain ⟨s, w, e⟩ := cardEqSum_15 h z' (dvd_mul_right 2 N)
  obtain ⟨c, t, u⟩ :=
    mulIdentity_1122 h.matrixInProof_21 z' (submoduleMembership_61 (dvd_mul_left N 2) l)
  have := cardBound_288 (X := fun t => θ (explicitBounds_9 t)) (a := fun b =>
    θ (explicitBounds_9 b)) e v
    (fun t b => oneIdentity_379 v (mNePow_2 h.matrixInProof_21 _)) c
  rwa [u, mul_left_comm, map_mul,
    oneIdentity_379 v (mNePow_2 h.matrixInProof_21 _), one_mul]

theorem submoduleNeZero_9 (h : MatrixCardRoundData E θ) (t : (2 : k) ≠ 0) (c : Fin 4 →
    ExplicitBoundsCarrier n) (z : ∀ i, θ (c i) ≠ 0) (i : Fin 4) :
    ∃ b, 2 • b ∈ submoduleInProof_55 n ∧ θ (c i - (2 : ℚ)⁻¹ • ∑ j, c j + b) ≠ 0 := by
  have := h.prodLeSum fun i => c i - (2 : ℚ)⁻¹ • ∑ j, c j
  have e : ∀ i, c i - (2 : ℚ)⁻¹ • ∑ j, c j - (2 : ℚ)⁻¹ • ∑ l, (c l - (2 : ℚ)⁻¹ • ∑ j, c j) = c i :=
    fun i => by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      module
  simp only [e] at this
  have o := mul_ne_zero (pow_ne_zero (Fintype.card n) t) (Finset.prod_ne_zero_iff.2 fun i
    (_ : i ∈ Finset.univ) => z i)
  rw [this] at o
  obtain ⟨b, -, o⟩ := Finset.exists_ne_zero_of_sum_ne_zero o
  exact ⟨explicitBounds_9 b, submoduleMembership_13 two_ne_zero b,
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul o) i (Finset.mem_univ i)⟩

theorem MatrixCardRoundData.submoduleAddZero (h : MatrixCardRoundData E θ) (t : (2 : k) ≠ 0) (d : 8 ∣ r)
    (z : r ≠ 0)
    (s : SubmoduleCondition_32 fun b : FactorialCarrier n r => θ (explicitBounds_9 b) ≠ 0) :
      SubmoduleConditionSubmoduleCondition_5 θ := by
  let P : ExplicitBoundsCarrier n → Prop := fun a => ∃ b, 2 • b ∈ submoduleInProof_55 n ∧ θ (a + b) ≠ 0
  have p0 : ∀ {a}, θ a ≠ 0 → P a := fun o => ⟨0, by simp, by rwa [add_zero]⟩
  have constantCoeffEqAdd : ∀ {c e}, P c → P e → P (e - c) := by
    rintro c e ⟨x, x1, x2Impl⟩ ⟨y, y1Impl, y2⟩
    obtain ⟨b, b1Impl, b2Impl⟩ :=
      submoduleNeZero_9 h t ![c + x, c + x, e + y, -(e + y)] (fun i => by
      fin_cases i
      exacts [x2Impl, x2Impl, y2, (h.matrixInProof_21.even _).trans_ne y2]) 2
    refine ⟨y - x + b, ?_, ?_⟩
    · rw [smul_add, smul_sub]
      exact add_mem (sub_mem y1Impl x1) b1Impl
    · convert b2Impl using 2
      simp only [Fin.sum_univ_four, Matrix.cons_val]
      module
  have s' : ∀ a, 8 • a ∈ submoduleInProof_55 n → ∃ b, 4 • b ∈ submoduleInProof_55 n ∧ θ (a + b) ≠ 0 :=
    fun a l => by
    obtain ⟨c, e⟩ := subMemSubmodule_3 z (submoduleMembership_61 d l)
    obtain ⟨c', c1, c2⟩ := s c
    refine ⟨explicitBounds_9 c' - a, ?_, by rwa [add_sub_cancel]⟩
    convert sub_mem c1 (nsmul_mem e 4) using 1
    module
  obtain ⟨f, f1, f2⟩ : P 0 := by
    obtain ⟨b, -, o⟩ := s' 0 (by simp)
    exact sub_self (0 + b) ▸ constantCoeffEqAdd (p0 o) (p0 o)
  rw [zero_add] at f2
  have p2 : ∀ {b}, 2 • b ∈ submoduleInProof_55 n → P b := fun {b} l =>
    ⟨f - b, smul_sub 2 f b ▸ sub_mem f1 l, by rwa [add_sub_cancel]⟩
  have primrecGtPair : ∀ {b}, 4 • b ∈ submoduleInProof_55 n → P b := fun {b} l => by
    obtain ⟨x, x1, x2Impl⟩ := s' ((2 : ℚ)⁻¹ • b) (by convert l using 1; module)
    convert constantCoeffEqAdd (constantCoeffEqAdd (p0 x2Impl) (p2 (b := 2 • x) (by convert x1 using 1; module))) (p0 x2Impl) using 1
    module
  have hf : ∀ {a}, P (2 • a) → P a := by
    rintro a ⟨x, x1, x2Impl⟩
    have := submoduleNeZero_9 h t ![2 • a + x, f, -f, f] (fun i => by
      fin_cases i
      exacts [x2Impl, f2, (h.matrixInProof_21.even _).trans_ne f2, f2]) 0
    convert constantCoeffEqAdd (primrecGtPair (b := (2 : ℚ)⁻¹ • (x - f)) (by
      convert sub_mem x1 f1 using 1; module)) this using 1
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    module
  rintro a ⟨j, l⟩
  induction j generalizing a with
  | zero => exact p2 (nsmul_mem (by simpa using l) 2)
  | succ j ih => exact hf (ih _ (by rwa [← mul_smul, ← pow_succ]))

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition
open Module Matrix
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {n : Type} [Fintype n] [DecidableEq n] {g r p q : ℕ} [Fact p.Prime] {L : intermediateFieldAlgebraicClosure_2}
  {ε : algebraicClosureInProof →+* PadicAlgCl p} {E : ℚ → algebraicClosureInProof} {θ θ' : ExplicitBoundsCarrier n → algebraicClosureInProof}
  {τ : algebraicClosureInProof_2 L}

theorem mulIdentity_1338 {m : ℕ} (z : r ≠ 0) (d : m ∣ r) {a : ExplicitBoundsCarrier n}
    (h : m • a ∈ submoduleInProof_55 n) :
    ∃ (b : FactorialCarrier n r) (s : ℚ), ∀ {k : Type} [Field k] {E : ℚ → k} {θ : ExplicitBoundsCarrier n → k},
      MatrixCardRoundData E θ →
      θ a = E s * θ (explicitBounds_9 b) := by
  obtain ⟨c, rfl⟩ := d
  obtain ⟨w, e⟩ :=
    submoduleIff_20.1 (show (m * c) • a ∈ submoduleInProof_55 n by
      rw [mul_comm, mul_smul]; exact nsmul_mem h c)
  obtain ⟨b, l, -⟩ := submoduleIdentity_77 z e
  exact ⟨b, _, fun k =>
    (congrArg _ (add_sub_cancel _ _).symm).trans (k.matrixInProof_21.mapsToIdentity (explicitBounds_9 b) _ l)⟩

theorem normEqOne_7 (h : MatrixCardRoundData E θ) (s : ℚ) : ‖ε (E s)‖ = 1 := by
  have k : ∀ N : ℕ, E s ^ N = E (N * s) := fun N => by
    induction N with
    | zero => simp [oneIdentity_136 h.matrixInProof_21]
    | succ N ih => rw [pow_succ, ih, ← h.matrixInProof_21.add]; congr 1; push_cast; ring
  have := k (2 * s.den)
  rw [show ((2 * s.den : ℕ) : ℚ) * s = 2 * s.num by push_cast; rw [mul_assoc, Rat.den_mul_eq_num],
    mulEqOne_47 h.matrixInProof_21] at this
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (mul_ne_zero two_ne_zero s.den_nz)).1 ?_
  rw [← norm_pow, ← map_pow, this, map_one, norm_one]

section
variable {R : Subring algebraicClosureInProof} {F : Type} [Field F] [CharP F p] {ρ : R →+* F} (hR : ∀ x, x ∈ R ↔
    ‖ε x‖ ≤ 1)
  (hρ : ∀ x : R, ρ x = 0 ↔ ‖ε x‖ < 1) (t : p ≠ 2)
include t

theorem valueNeZero_321 : (2 : F) ≠ 0 :=
  fun e => t ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).1
  ((CharP.cast_eq_zero_iff F p 2).1 (by exact_mod_cast e)))

include hR hρ

theorem mulIdentity_1511 (h : MatrixCardRoundData E θ) (d : 8 ∣ r) (z : r ≠ 0) {m : algebraicClosureInProof}
    (m0 : m ≠ 0)
    (b : ∀ b : FactorialCarrier n r, ‖ε (θ (explicitBounds_9 b) / m)‖ ≤ 1) :
      ∃ ϑ : ExplicitBoundsCarrier n → R, ∀ a, θ a = m * ϑ a := by
  have two : ‖ε 2‖ = 1 := le_antisymm ((hR 2).1 (ofNat_mem R 2)) (not_lt.1 fun l =>
    valueNeZero_321 (F := F) t ((map_ofNat ρ 2).symm.trans ((hρ 2).2 l)))
  refine ⟨fun a => ⟨θ a / m, (hR _).2 ?_⟩, fun a => (mul_div_cancel₀ _ m0).symm⟩
  obtain ⟨c, e⟩ :=
    (h.cardBound_232 ((NormedField.toAbsoluteValue _).comp ε.injective) a).2 fun x y => by
    change ‖ε (x + y)‖ ≤ max ‖ε x‖ ‖ε y‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  change ‖ε _‖ ≤ ‖ε _‖ at e
  obtain ⟨c', s, k⟩ :=
    mulIdentity_1338 z ((by
      norm_num : 2 ∣ 8).trans d) (submoduleMembership_13 two_ne_zero c)
  rw [k h, map_mul, map_mul, norm_mul, norm_mul, map_pow, norm_pow, two, one_pow,
    normEqOne_7 h, one_mul,
    one_mul] at e
  refine le_trans ?_ (b c')
  rw [map_div₀, map_div₀, norm_div, norm_div]
  gcongr

omit t in
theorem powIdentity_620 (f : ExplicitBoundsCondition_4 ε q τ.1) (y : R) :
    ∃ y' : R, τ.1 y = y' ∧ ρ y' = ρ y ^ q := by
  have l := f y ((hR _).1 y.2)
  have m₁ := (hR _).2 l.le
  obtain ⟨w, e⟩ : ∃ w : R, (w : algebraicClosureInProof) = τ.1 y - y ^ q := ⟨⟨_, m₁⟩, rfl⟩
  rw [← e] at l
  refine ⟨w + y ^ q, ?_, ?_⟩
  · rw [AddMemClass.coe_add, e, SubmonoidClass.coe_pow, sub_add_cancel]
  · rw [map_add, (hρ w).2 l, zero_add, map_pow]

omit t in
theorem cNePow_3 {ι : Type} (hQNeZero : q ≠ 0) (f : ExplicitBoundsCondition_4 ε q τ.1)
    {x x' : ι →
    R} {κ : algebraicClosureInProof}
    (h : ∀ b, τ.1 (x b) = κ * x' b) (o : ∃ b, ρ (x b) ≠ 0) (o' : ∃ b, ρ (x' b) ≠ 0) :
    ∃ c, c ≠ 0 ∧ ∀ b, ρ (x b) ^ q = c * ρ (x' b) := by
  have realInProof_50 : κ ∈ R := by
    obtain ⟨b, o⟩ := o'
    obtain ⟨y, e₁, -⟩ := powIdentity_620 hR hρ f (x b)
    have := (hR _).1 y.2
    rw [← e₁, h, map_mul, norm_mul] at this
    exact (hR _).2 ((le_mul_of_one_le_right (norm_nonneg _) (not_lt.1 (mt (hρ _).2 o))).trans this)
  have key : ∀ b, ρ (x b) ^ q = ρ ⟨κ, realInProof_50⟩ * ρ (x' b) := fun b => by
    obtain ⟨y, e₁, e₂⟩ := powIdentity_620 hR hρ f (x b)
    rw [← e₂, ← map_mul]
    exact congrArg ρ (Subtype.ext (e₁.symm.trans (h b)))
  obtain ⟨b, o⟩ := o
  exact ⟨ρ ⟨κ, realInProof_50⟩, left_ne_zero_of_mul ((key b).symm.trans_ne (pow_ne_zero q o)), key⟩

theorem mulDistinct_13 (h : MatrixCardRoundData E θ) (d : 8 ∣ r) (z : r ≠ 0)
    (u : SubmoduleConditionCondition_29 ε fun b : FactorialCarrier n r => θ (explicitBounds_9 b)) :
    ∃ (m : algebraicClosureInProof) (ϑ : ExplicitBoundsCarrier n → R), m ≠ 0 ∧ (∀ a, θ a = m * ϑ a) ∧
      SubmoduleCondition_32 fun b : FactorialCarrier n r => ρ (ϑ (explicitBounds_9 b)) ≠ 0 := by
  have := NeZero.mk z
  obtain ⟨b₀, -, m0, valuationBound⟩ := u default
  have p0 := norm_pos_iff.2 ((_root_.map_ne_zero ε).2 m0)
  obtain ⟨ϑ, e⟩ := mulIdentity_1511 hR hρ t h d z m0 fun b => by
    rw [map_div₀, norm_div, div_le_one p0]
    exact valuationBound b
  refine ⟨_, ϑ, m0, e, fun b => (u b).imp fun b' k => ⟨k.1, mt (hρ _).1 (not_lt.2 ?_)⟩⟩
  have := k.2.2 b₀
  beta_reduce at this
  rwa [e (explicitBounds_9 b'), map_mul, norm_mul, le_mul_iff_one_le_right p0] at this

end

theorem subtypeSubtypeInjectiveGt_2 {R : Subring algebraicClosureInProof} {F : Type} [Field F] (ρ : R →+* F)
    (h : MatrixCardRoundData E θ) {e : ℚ → R} {ϑ : ExplicitBoundsCarrier n → R}
    {m : algebraicClosureInProof} (m0 : m ≠ 0) (he : ∀ s, E s = e s) (hθ : ∀ a, θ a = m * ϑ a) :
    MatrixCardRoundData (fun s => ρ (e s)) fun a => ρ (ϑ a) :=
  MatrixCardRoundData.map (f := R.subtype) R.subtype_injective ρ m0 (by
    rwa [funext he, funext hθ] at h)

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

section
open ExplicitBounds.GroundNumberFieldCondition
open Matrix Module

noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {e : algebraicClosureInProof →+* ℂ} {ε : ℚ → algebraicClosureInProof}

theorem succInProof_5 {L : intermediateFieldAlgebraicClosure_2} {p q : ℕ} [Fact p.Prime]
    {ι : algebraicClosureInProof →+* PadicAlgCl p} {γ : algebraicClosureInProof_2 L} (f : ExplicitBoundsCondition_4 ι q γ.1)
    (r : ℕ) : ExplicitBoundsCondition_4 ι (q ^ r) (γ ^ r).1 := fun z m => by
  obtain ⟨R, F, _, _, _, ρ, -, hR, hρ, -⟩ := surjectiveIff_2 ι
  obtain ⟨x, rfl⟩ : ∃ x : R, x = z := ⟨⟨z, (hR _).2 m⟩, rfl⟩
  obtain ⟨y', a, b⟩ : ∃ y' : R, (γ ^ r).1 x = y' ∧ ρ y' = ρ x ^ q ^ r := by
    induction r with
    | zero => exact ⟨x, by simp, by simp⟩
    | succ r k =>
      obtain ⟨y, a, b⟩ := k
      obtain ⟨y', a', b'⟩ := powIdentity_620 hR hρ f y
      exact ⟨y', by rw [pow_succ', Subgroup.coe_mul, RingAut.mul_apply, a, a'],
        by rw [b', b, ← pow_mul, pow_succ]⟩
  have := (hρ (y' - x ^ q ^ r)).1 (by rw [map_sub, map_pow, b, sub_self])
  rwa [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow, ← a] at this

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end

section
open Matrix Polynomial
noncomputable section
namespace ExplicitBounds.ThetaFunctions.CompletionCondition

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type}

theorem normEqOne_17 [NormedField k] [IsUltrametricDist k] {E : ℚ →
    k} {θ : ExplicitBoundsCarrier n → k} (h : MatrixCardRoundData E θ) (t : ‖(2 : k)‖ = 1)
    (u : ∀ s, ‖E s‖ = 1) (le : ∀ a, ‖θ a‖ ≤ 1) (s : ∀ a, SubmoduleCondition_61 a → ∃ b,
      2 • b ∈ submoduleInProof_55 n ∧ ‖θ (a + b)‖ = 1)
    (ne : ∀ a, ∃ b : FactorialCarrier n 4, θ (a + explicitBounds_9 b) ≠ 0) (a : ExplicitBoundsCarrier n) :
      ∃ b : FactorialCarrier n 4, ‖θ (a + explicitBounds_9 b)‖ = 1 := by
  choose ν hν using fun A => Finite.exists_max fun i : FactorialCarrier n 4 =>
    ‖θ (A + explicitBounds_9 i)‖
  have valuationBound (A β) (m : 4 • β ∈ submoduleInProof_55 n) :
    ‖θ (A + β)‖ ≤ ‖θ (A + explicitBounds_9 (ν A))‖ := by
    obtain ⟨i, w, e⟩ := mulIdentity_800 E m
    simpa [explicitBounds_56, u] using (congrArg norm (e θ h.matrixInProof_21 A)).trans_le (by
      simpa [explicitBounds_56, u] using hν A i)
  have m := fun i : FactorialCarrier n 4 => submoduleMembership_13 four_ne_zero i
  have up {A A'} (l : A - A' ∈ submoduleInProof_55 n) :
    ‖θ (A + explicitBounds_9 (ν A))‖ ≤ ‖θ (A' + explicitBounds_9 (ν A'))‖ := by
    convert valuationBound A' (A - A' + explicitBounds_9 (ν A)) (smul_add 4 (A - A') _ ▸ add_mem
      (nsmul_mem l 4) (m _)) using 3
    abel
  obtain ⟨N, z, o⟩ := nNeSubmodule_2 a
  have := NeZero.mk z
  obtain ⟨c, hc⟩ :=
    Finite.exists_min fun c : FactorialCarrier n N =>
    ‖θ (explicitBounds_9 c + explicitBounds_9 (ν (explicitBounds_9 c)))‖
  have lo (A) (o : N • A ∈ submoduleInProof_55 n) :
    ‖θ (explicitBounds_9 c + explicitBounds_9 (ν (explicitBounds_9 c)))‖ ≤ ‖θ
    (A + explicitBounds_9 (ν A))‖ :=
    (subMemSubmodule_3 z o).elim fun b l => (hc b).trans (up (neg_sub A _ ▸ neg_mem l))
  refine ⟨ν a, (le _).antisymm (le_trans ?_ (lo a o))⟩
  have l := lo (2 • explicitBounds_9 c) (smul_comm N 2 (explicitBounds_9 c) ▸ nsmul_mem
    (submoduleMembership_13 z c) 2)
  generalize explicitBounds_9 c = B at l ⊢
  obtain ⟨x, x₁, x₂⟩ := s 0 ⟨0, by simp⟩
  obtain ⟨y, y₁, y₂⟩ := s (-explicitBounds_9 (ν (2 • B))) (SubmoduleCondition_61.existsCharZeroIsAlgClosed ⟨2, m _⟩)
  have m₁ := m (ν (2 • B))
  generalize explicitBounds_9 (ν (2 • B)) = β at l y₂ m₁
  obtain ⟨δ, rfl⟩ : ∃ δ, y = 2 • δ := ⟨(2 : ℚ)⁻¹ • y, by module⟩
  replace y₁ : 4 • δ ∈ submoduleInProof_55 n := by rwa [smul_smul] at y₁
  have e := congrArg norm (h.prodLeSum ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ), -(B + δ)])
  rw [show ∑ j, ![B + (β - δ - x), -(B + (β - δ + x)), -(B + δ),
    -(B + δ)] j = (2 : ℚ) • -(B + δ + x) by
    simp only [Fin.sum_univ_four, cons_val]; module, inv_smul_smul₀ two_ne_zero] at e
  simp only [Fin.prod_univ_four, cons_val, norm_mul, norm_pow, t,
    show B + (β - δ - x) - -(B + δ + x) = 2 • B + β by module,
    show -(B + (β - δ + x)) - -(B + δ + x) = -β + 2 • δ by
      module, show -(B + δ) - -(B + δ + x) = 0 + x by module,
    x₂, y₂, one_pow, mul_one, one_mul] at e
  have p : 0 < ‖θ (B + explicitBounds_9 (ν B))‖ :=
    (ne B).elim fun b o => (norm_pos_iff.2 o).trans_le (hν B b)
  have : ‖θ (2 • B + β)‖ ≤ ‖θ (B + explicitBounds_9 (ν B))‖ ^ 4 := e.trans_le
    (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b _ => by
      have b₁ := submoduleMembership_106 (submoduleMembership_13 two_ne_zero b)
      have x₃ := submoduleMembership_106 x₁
      have valuationSubringInProof_2 (γ) (o : 4 • γ ∈ submoduleInProof_55 n) :
        ‖θ (-(B + γ) + explicitBounds_9 b)‖ ≤ ‖θ (B + explicitBounds_9 (ν B))‖ := by
        rw [← h.matrixInProof_21.even, show -(-(B + γ) + explicitBounds_9 b) = B + (γ - explicitBounds_9 b) by
          abel]
        exact valuationBound _ _ (smul_sub 4 γ _ ▸ sub_mem o b₁)
      have a₁ := valuationBound B (β - δ - x + explicitBounds_9 b) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem (sub_mem m₁ y₁) x₃) b₁)
      have a₂ := valuationSubringInProof_2 (β - δ + x) (by
        simpa only [smul_add, smul_sub] using add_mem (sub_mem m₁ y₁) x₃)
      have a₃ := valuationSubringInProof_2 δ y₁
      simp only [norm_mul, u, one_mul, add_assoc B, pow_succ, pow_zero]
      gcongr)
  by_contra! o
  exact (l.trans this).not_gt (pow_lt_self_of_lt_one₀ p o (by decide))

theorem fourNeZeroFinCases [Field k] {E : ℚ → k} {θ : ExplicitBoundsCarrier n → k} (h : MatrixCardRoundData E θ)
    (t : (2 : k) ≠ 0) (s : SubmoduleConditionSubmoduleCondition_5 θ)
    (ne : ∀ a, ∃ b : FactorialCarrier n 4, θ (a + explicitBounds_9 b) ≠ 0) : SubmoduleCondition_25 2 θ :=
      fun a => by
  obtain ⟨i, o⟩ := ne (-a)
  obtain ⟨x, x₁, x₂⟩ := s (explicitBounds_9 i) ⟨2, submoduleMembership_13 four_ne_zero i⟩
  obtain ⟨b, b₁, b₂⟩ :=
    submoduleNeZero_9 h t ![-a + explicitBounds_9 i, -a + explicitBounds_9 i,
    explicitBounds_9 i + x, -(explicitBounds_9 i + x)] (fun j => by
    fin_cases j
    exacts [o, o, x₂, (h.matrixInProof_21.even _).trans_ne x₂]) 2
  refine ⟨x + b, smul_add 2 x b ▸ add_mem x₁ b₁, ?_⟩
  convert b₂ using 2
  simp only [Fin.sum_univ_four, cons_val]
  module

end ExplicitBounds.ThetaFunctions.CompletionCondition

end

end
