import P.EffectiveAbelianVarieties.LangSilvermanBound.AvoidsCenters
import P.EffectiveAbelianVarieties.TraceHeightBounds.ExistsRelInfinitePlace

namespace ExplicitAbelianVarieties.RelativeFormImpl

open ThetaCharacteristics.K ChartsAndUniformization Matrix GaloisIsCommMonObjOfIsProperOfTheory NumberField Height Module SubgroupRingAutMatrixActionData ThetaHeights Arithmetic.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace DegreeCyclotomicPosMinusTheory

open ThetaCharacteristics.K.SpanBoundArithmeticActionCondition

open private intermediateFieldEqSym_2 addEqIntermediateField intermediateFieldNeZero_6 from P.EffectiveAbelianVarieties.TraceHeightBounds.ExistsRelInfinitePlace

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem isIntegralEqU {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem univEqSum_3 {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def addSubgroupInProof_8 (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (nNeValuation N) fun l l' => by rw [nNeValuation, addIdentity_8, smul_add, nNeValuation, nNeValuation]).range

theorem elimMemRange (b : toLexInProof (Fin g) N) : mvPolynomialEqAeval b ∈ addSubgroupInProof_8 g N := ⟨up b, (wittVectorIdentity b).symm⟩

theorem latticeIffDen (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : toLexInProof (Fin g) 2) : (2 : ℝ)⁻¹ • mvPolynomialEqAeval p ∈ addSubgroupInProof_8 g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, nNeValuation, symEq, wittVectorIdentity, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem addSubgroupMembership_6 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : toLexInProof (Fin g) 2) : mvPolynomialEqAeval p ∈ addSubgroupInProof_8 g N := by
  rw [show mvPolynomialEqAeval p = (2 : ℝ)⁻¹ • mvPolynomialEqAeval p + (2 : ℝ)⁻¹ • mvPolynomialEqAeval p by module]
  exact add_mem (latticeIffDen N₀ hN p) (latticeIffDen N₀ hN p)

theorem isOfFinOrderEqValuationIdentity (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ addSubgroupInProof_8 g N) :
    ∃ (u : ℂ) (r : toLexInProof (Fin g) N), IsOfFinOrder u ∧ ∀ a, algebraicIndependentEqZero 1 β (intermediateFieldInProof Ω) a = u * valuationIdentity_4 N Ω a r :=
  hβ.elim fun l e => e ▸ isOfFinOrderEqValuationIdentity_2 h N₀ l

theorem intermediateFieldEqSym_3 (h : subringMvPolynomial Ω) : ∃ c : toLexInProof (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (algebraicIndependentEqZero 1 i (intermediateFieldInProof Ω) x ^ 2 * algebraicIndependentEqZero 1 j (intermediateFieldInProof Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (mvPolynomialEqAeval b) i) * (algebraicIndependentEqZero 1 (i + j + mvPolynomialEqAeval b) (intermediateFieldInProof Ω) (x + y) *
        algebraicIndependentEqZero 1 (i - j + mvPolynomialEqAeval b) (intermediateFieldInProof Ω) (x - y) * algebraicIndependentEqZero 1 (mvPolynomialEqAeval b) (intermediateFieldInProof Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := intermediateFieldEqSym_2 h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, intermediateFieldIdentity_6, intermediateFieldIdentity_6] at e
  simp only [algebraicIndependentEqZero, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (mvPolynomialEqAeval b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (mvPolynomialEqAeval b) i) *
        (ex (sym (i + j + mvPolynomialEqAeval b) (x + y)) * ex (sym (i - j + mvPolynomialEqAeval b) (x - y)) * ex (sym (mvPolynomialEqAeval b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [symIdentity_4, symIdentity_10, ← symIdentity_4, symIdentity_4]
    simp only [symEqZero, Complex.ofReal_zero, oneIdentity, one_pow, mul_one, ← addEqMul]
    congr 1
    simp only [sub_eq_add_neg, symIdentity_8, symIdentity_7, symIdentity_10, minus, symIdentity_3]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem isOfFinOrderEqValuationIdentity_3 (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : toLexInProof (Fin g) N → toLexInProof (Fin g) N,
    (∀ b, valuationIdentity_4 N Ω 0 (w b) ≠ 0) ∧ ∀ b : toLexInProof (Fin g) N × toLexInProof (Fin g) N, ∃ (u : toLexInProof (Fin g) 2 → ℂ)
      (t : _ → (toLexInProof (Fin g) N × toLexInProof (Fin g) N) × toLexInProof (Fin g) N × toLexInProof (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (valuationIdentity_4 N Ω (x + y) b.1 * valuationIdentity_4 N Ω 0 (w b.1) * (valuationIdentity_4 N Ω (x - y) b.2 * valuationIdentity_4 N Ω 0 (w b.2))) =
        ∑ d, u d * (valuationIdentity_4 N Ω y (t d).1.1 * valuationIdentity_4 N Ω y (t d).1.2 *
          (valuationIdentity_4 N Ω x (t d).2.1 * valuationIdentity_4 N Ω x (t d).2.2)) := by
  have mem := elimMemRange (g := g) (N := N)
  have mulMemOfReal := latticeIffDen (g := g) N₀ hN
  have two := addSubgroupMembership_6 (g := g) N₀ hN
  choose p hp using fun b : toLexInProof (Fin g) N => intermediateFieldNeZero_6 h (mvPolynomialEqAeval b)
  choose v w hvImpl e using fun b => isOfFinOrderEqValuationIdentity h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : intermediateFieldInProof Ω (mvPolynomialEqAeval b + mvPolynomialEqAeval (p b)) = v b * valuationIdentity_4 N Ω 0 (w b) := by simpa [algebraicIndependentEqZero, sym, oneIdentity] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (hvImpl b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := addEqIntermediateField h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ addSubgroupInProof_8 g N, mvPolynomialEqAeval b₁ + mvPolynomialEqAeval b₂ + (mvPolynomialEqAeval b₁ + mvPolynomialEqAeval (p b₁)) + (mvPolynomialEqAeval b₂ + mvPolynomialEqAeval (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (mulMemOfReal (p b₁)) (mulMemOfReal (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ addSubgroupInProof_8 g N) (d : toLexInProof (Fin g) 2) : β - σ + mvPolynomialEqAeval d ∈ addSubgroupInProof_8 g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => isOfFinOrderEqValuationIdentity h N₀ (shift (mem b₁) d)
  choose lamSubmodule r₂ f₂ e₂ using fun d => isOfFinOrderEqValuationIdentity h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => isOfFinOrderEqValuationIdentity h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => isOfFinOrderEqValuationIdentity h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ addSubgroupInProof_8 g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (mvPolynomialEqAeval d) σ)) * (u₁ d * lamSubmodule d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((isOfFinOrderSym (c d)).mul (isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← valuationIdentityEqIntermediate h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem isOfFinOrderEqValuationIdentity_4 (h : subringMvPolynomial Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : toLexInProof (Fin g) N × toLexInProof (Fin g) N) :
    ∃ (v : toLexInProof (Fin g) 2 → ℂ) (r : toLexInProof (Fin g) 2 → (toLexInProof (Fin g) N × toLexInProof (Fin g) N) × toLexInProof (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (valuationIdentity_4 N Ω x t.1 ^ 2 * valuationIdentity_4 N Ω y t.2 ^ 2) =
        ∑ d, v d * (valuationIdentity_4 N Ω (x + y) (r d).1.1 * valuationIdentity_4 N Ω (x - y) (r d).1.2 * valuationIdentity_4 N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := intermediateFieldEqSym_3 h
  have two := addSubgroupMembership_6 (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => isOfFinOrderEqValuationIdentity h N₀ (add_mem (add_mem (elimMemRange t.1) (elimMemRange t.2)) (two d))
  choose lamSubmodule r₂ f₂ e₂ using fun d => isOfFinOrderEqValuationIdentity h N₀ (add_mem (sub_mem (elimMemRange t.1) (elimMemRange t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => isOfFinOrderEqValuationIdentity h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (mvPolynomialEqAeval d) (mvPolynomialEqAeval t.1)) * (u₁ d * lamSubmodule d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((isOfFinOrderSym (c d)).mul
      (isOfFinOrderSym_2 (finiteDimensionalNeIsIntegral_2 d) (finiteDimensionalNeIsIntegral_2 t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [valuationIdentityEqIntermediate h, valuationIdentityEqIntermediate h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end DegreeCyclotomicPosMinusTheory

open DegreeCyclotomicPosMinusTheory in
theorem fourNeZeroFwd : AlgebraicNumbersMatrixCondition := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := isOfFinOrderEqValuationIdentity_3 h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r hvImpl hVrEqExp using isOfFinOrderEqValuationIdentity_4 h N₀ dvd_rfl
  have val (b) : valuationIdentity_4 4 Ω 0 b = κ * algebraMap AlgebraicNumbers ℂ (o b) := congrFun hκ b
  choose o' ho' hoMapZero using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ algebraMapAlgebraicNumbers_6 using fun a d => isIntegralEqU (algebraMap AlgebraicNumbers ℂ) (hu a d)
  choose η hη hAckMembershipIdentity using fun s d => isIntegralEqU (algebraMap AlgebraicNumbers ℂ) (hvImpl s d)
  have inv (b) : algebraMap AlgebraicNumbers ℂ (o (w b)) * algebraMap AlgebraicNumbers ℂ (o' b) = m := by rw [← map_mul, hoMapZero, map_natCast]
  have submoduleEqMulVecLin (b : V (Fin G)) (i) : valuationIdentity_24 Ω b i = valuationIdentity_4 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap AlgebraicNumbers ℂ
  have smImpl (q : AlgebraicNumbers) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * valuationIdentity_24 Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [univEqSum_3]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [submoduleEqMulVecLin, smul_add, smul_sub, smImpl, map_mul, algebraMapAlgebraicNumbers_6, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (valuationIdentity_4 4 Ω X (t a d).2.1 *
        valuationIdentity_4 4 Ω X (t a d).2.2 * (valuationIdentity_4 4 Ω Y (t a d).1.1 * valuationIdentity_4 4 Ω Y (t a d).1.2)) = u a d *
          (valuationIdentity_4 4 Ω Y (t a d).1.1 * valuationIdentity_4 4 Ω Y (t a d).1.2 * (valuationIdentity_4 4 Ω X (t a d).2.1 * valuationIdentity_4 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * valuationIdentity_4 4 Ω (X + Y) a.1 * valuationIdentity_4 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * valuationIdentity_4 4 Ω (X + Y) a.1 * valuationIdentity_4 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [univEqSum_3]
    have e := hVrEqExp s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [submoduleEqMulVecLin, smul_add, smul_sub, smImpl, map_mul, map_pow, hAckMembershipIdentity]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (valuationIdentity_4 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * valuationIdentity_4 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (valuationIdentity_4 4 Ω (X + Y) (r s d).1.1 * valuationIdentity_4 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end ExplicitAbelianVarieties.RelativeFormImpl
