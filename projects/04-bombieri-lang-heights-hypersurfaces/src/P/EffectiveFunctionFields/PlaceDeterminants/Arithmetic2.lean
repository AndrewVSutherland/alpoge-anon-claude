module
public import P.EffectiveFunctionFields.PlaceDeterminants.Bound

@[expose] public section

noncomputable section
namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ComputableFactorialCondition
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem aevalIdentity_415 {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    aevalInProof_2 f g (v + h) = aevalInProof_2 f g v + aevalInProof_2 f g h := by
  simp only [aevalInProof_2, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem aevalIdentity_287 {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    aevalInProof_2 f g (a • v) = a * aevalInProof_2 f g v := by
  simp only [aevalInProof_2, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem aevalIdentity_233 {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    aevalInProof_2 f g (-v) = -aevalInProof_2 f g v := by
  simp only [aevalInProof_2, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem aevalIdentity_146 {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, aevalInProof_2 f g (b x) = aevalInProof_2 f' g' (b x)) {v : Derivation ℚ K K}
    (hvImpl : v ∈ Submodule.span K (Set.range b)) : aevalInProof_2 f g v = aevalInProof_2 f' g' v := by
  induction hvImpl using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [aevalInProof_2]
  | add x y _ _ hx hy => rw [aevalIdentity_415, aevalIdentity_415, hx, hy]
  | smul a x _ hx => rw [aevalIdentity_287, aevalIdentity_287, hx]

theorem aevalIdentity_734 {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    aevalInProof_2 f γ v = γ l * aevalInProof_2 f (fun k => γ k / γ l) v := by
  simp only [aevalInProof_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem aevalEqSum_8 (bracket : CharZeroDerivationCondition_3) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : aevalInProof_2 f γ x = 0) (hy : aevalInProof_2 f γ y = 0) :
    aevalInProof_2 f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : aevalInProof_2 f (fun k => γ k / γ l) x = 0 := by
    rw [aevalIdentity_734 f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : aevalInProof_2 f (fun k => γ k / γ l) y = 0 := by
    rw [aevalIdentity_734 f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [aevalIdentity_734 f γ hl, bracket K (Fin n) f _ x y hx' hy', submoduleDerivation, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def arithmeticAbelianHeights_107 {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def arithmeticInProof_199 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem mulIdentity_633 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = arithmeticAbelianHeights_107 g χ k * (D (arithmeticInProof_199 f g χ k) / arithmeticInProof_199 f g χ k) := by
  unfold arithmeticAbelianHeights_107 arithmeticInProof_199
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem arithmeticIdentity_5 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → arithmeticAbelianHeights_107 g χ k = 0 ∧ arithmeticInProof_199 f g χ k = f k) ∧
    (χ k = 1 → arithmeticAbelianHeights_107 g χ k = g k ∧ arithmeticInProof_199 f g χ k = g k) ∧
    (χ k = 2 → arithmeticAbelianHeights_107 g χ k = 1 + g k ∧ arithmeticInProof_199 f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [arithmeticAbelianHeights_107, arithmeticInProof_199, h]

end Algebra

section BoundCondition

theorem valueNonneg_171 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ addLeCard w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem addEqOne_12 {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem inrLeMul_4 {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < addLeCard w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * addLeCard w (fun α => A α ∘ .inl) ≤
        evalNeTop w N * addLeCard w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < addLeCard w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (hBBound_9 : w ρ ≤ B) (hkerImpl : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * addLeCard w (fun α => A α ∘ .inl) ≤ evalNeTop w N * B * addLeCard w A := by
  have hLe_83 : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one hLe_83]; exact hγ k)
    (fun _ a => by rw [hsum, hkerImpl a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := addLeCard w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := valueNonneg_171 w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ evalNeTop w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (evalNeTop w N * addLeCard w A) := mul_le_mul_of_nonneg_left h hLe_83.le
    _ ≤ B * (evalNeTop w N * addLeCard w A) := mul_le_mul_of_nonneg_right hBBound_9 (mul_nonneg hs hA.le)
    _ = evalNeTop w N * B * addLeCard w A := by ring

theorem matrixLeCard_11 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < addLeCard w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        addLeCard w (fun α => A α ∘ .inl) ^ 2 ≤ evalNeTop w N * addLeCard w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (natDegreeEqQ valuesInProof_5 : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < addLeCard w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (hBBound_9 : w ρ ≤ B)
    (hradImpl : ∀ a x, ∑ k, (C k * A (natDegreeEqQ k) (.inl a) * A (valuesInProof_5 k) x - C k * A (valuesInProof_5 k) (.inl a) * A (natDegreeEqQ k) x) = 0 ∧
      ∑ k, (C k * A (natDegreeEqQ k) x * A (valuesInProof_5 k) (.inl a) - C k * A (valuesInProof_5 k) x * A (natDegreeEqQ k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (natDegreeEqQ k) (.inr a) * A (valuesInProof_5 k) (.inr b) -
        C k * A (valuesInProof_5 k) (.inr a) * A (natDegreeEqQ k) (.inr b))).det * addLeCard w (fun α => A α ∘ .inl) ^ 2 ≤
      evalNeTop w N * B ^ Fintype.card μ * addLeCard w A ^ 2 := by
  have hLe_83 : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim natDegreeEqQ valuesInProof_5
  set r : Fin n ⊕ Fin n → ι := Sum.elim valuesInProof_5 natDegreeEqQ
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (natDegreeEqQ k) x * A (valuesInProof_5 k) y - C k * A (valuesInProof_5 k) x * A (natDegreeEqQ k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one hLe_83]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one hLe_83]; exact hC k)
    (fun a x => ⟨by rw [key, (hradImpl a x).1, zero_div], by rw [key, (hradImpl a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (natDegreeEqQ k) (.inr a) * A (valuesInProof_5 k) (.inr b) -
    C k * A (valuesInProof_5 k) (.inr a) * A (natDegreeEqQ k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := addLeCard w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos hLe_83 _
  have hs : 0 ≤ evalNeTop w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (evalNeTop w N * addLeCard w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (evalNeTop w N * addLeCard w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hLe_83.le hBBound_9 _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = evalNeTop w N * B ^ Fintype.card μ * addLeCard w A ^ 2 := by ring

end BoundCondition

section Values
variable (𝒮 : UltrafilterTendstoTendstoCharZero)

theorem sumIdentity_42 (values : DerivationValuationCondition) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem sumIdentity_279 (values : DerivationValuationCondition) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem unfoldIfPosEq_2 (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.CharZeroCondition_4 i w f) (a : κ) :
    mvPolynomialIffEval X Φ (arithmeticInProof_54 X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold mvPolynomialIffEval; exact if_pos h

theorem logEqENNReal_2 (X : FieldCharZeroCharZeroData 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X u) i w) ^ 2)) / 𝒮.J i =
      2 * (eNNReal_2 X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, eNNReal_2]
  rw [← mul_finsum]; push_cast; ring

end Values

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants.ComputableFactorialCondition

namespace Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
open Module AbcStatement Filter Arithmetic.V.UltrafilterLogDerivatives.ContinuousDifferentiableAtCondition ComputableFactorialCondition

theorem hbasisApplyHlength : LiftBoundConditionCondition_2 := by
  intro values maximalIdealEqLog liftCondition_4 liftCondition_22 formsImpl liftConditionBracket bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb hvImpl ht hspanImpl
    hinv hkerImpl hlast hradImpl hdetImpl degreeEqSum_2 finsuppSingle_53
  classical
  obtain ⟨hq, -, -, hNeInProof, -, -, -, hDetDistinct_3⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨hplImpl, hnon, -⟩ := maximalIdealEqLog
  have hb₁ : LeadInlCarrier X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : LeadInlCarrier X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, hFilterIdentity_12⟩ := liftCondition_4 𝒮 X Φ _ b r' v hΦ hb hvImpl hspanImpl
  obtain ⟨hV₁, hLiftConditionInl_2⟩ := liftCondition_4 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨locInl, hLiftConditionInl⟩ := liftCondition_4 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := formsImpl Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := liftConditionBracket Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have hagreeImpl : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), aevalInProof_2 p.1 p.2 z = aevalInProof_2 f₀ g₀ z :=
    fun p hp _ hz => aevalIdentity_146 (degreeEqSum_2 p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have hAevalIdentity_113 : ∀ p ∈ 𝒯, ∀ x, aevalInProof_2 p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((degreeEqSum_2 p hp).1 _).trans (hkerImpl x)
  have hlinImpl : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (aevalInProof_2 f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (degreeEqSum_2 p hp).1 z, aevalInProof_2, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * arithmeticAbelianHeights_107 (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => arithmeticInProof_199 p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have hLinearMapIdentity_4 : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (aevalInProof_2 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← hagreeImpl p hp _ (hmem x y), aevalEqSum_8 bracket p.1 p.2 _ _ hl
      (fun k D => mulIdentity_633 p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (hAevalIdentity_113 p hp x) (hAevalIdentity_113 p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨ExpSpanBoundCondition, hMatrix_49⟩ : ∃ ExpSpanBoundCondition : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      ExpSpanBoundCondition = Matrix.of fun a a' => t * X.ι (aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : ExpSpanBoundCondition.det =
      t ^ c * X.ι (Matrix.of fun a a' => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : ExpSpanBoundCondition = t • X.ι.mapMatrix (Matrix.of fun a a' => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [hMatrix_49]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have subalgebraInProof_4 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have hMulDistinct_17 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (hNeInProof _ h0).mono fun i hi _ => hi
  have continuousLinearMapProj_7 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => sumIdentity_42 𝒮 values _ _
  have hMulIdentity_135 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have hValues : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have hAddIdentity_359 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have hValues_4 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => sumIdentity_279 𝒮 values _ _ _ _ _
  have hDetIdentity_24 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i ExpSpanBoundCondition.det = (ExpSpanBoundCondition.map (𝒮.𝔸.val i)).det := hDetDistinct_3 (Fin c) ExpSpanBoundCondition
  have IsCompactSpanBoundCondition : ∀ᶠ i in 𝒮.U, ∀ w,
      elimPadicNorm w (𝒮.𝔸.val i (t * X.ι (aevalInProof_2 f₀ g₀ (b (.inr ()))))) *
          addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        evalNeTop (surjectiveIffValuation w) N₁ * bound 𝒮 μ i w ^ 1 * addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X b) i w) ∧
      elimPadicNorm w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        evalNeTop (surjectiveIffValuation w) N₂ * bound 𝒮 μ i w ^ c *
          addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [finsuppSingle_53, subalgebraInProof_4, hMulDistinct_17, continuousLinearMapProj_7, hMulIdentity_135, hValues, hAddIdentity_359, hValues_4, hDetIdentity_24, hV, hV₁] with
      i hs e0 valuesInProof_10 valuesInProof_8 hTailInProof_3 valuesInProof_6 hAddMembership valuesInProof_7 hMatrixIdentity_93 hviImpl valuesInProof_11
    intro w
    obtain ⟨p, hp, hAevalEqPow⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (degreeEqSum_2 p hp).1]; simp [aevalInProof_2, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => surjectiveIffValuation w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, surjectiveIffValuation w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ surjectiveIffValuation w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have hDominantModulusEqLtOfLeOfNe : 0 < surjectiveIffValuation w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((surjectiveIffValuation w).pos_iff.2 (valuesInProof_10 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (surjectiveIffValuation w).pos_iff.1 hDominantModulusEqLtOfLeOfNe
    have realInProof_103 : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have hBBound_9 : surjectiveIffValuation w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [hplImpl]; exact (hAevalEqPow l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * mvPolynomialIffEval X Φ (arithmeticInProof_54 X b) i w ⟨p.1 k, (hAevalEqPow k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (aevalInProof_2 f₀ g₀ (b z))) := fun z => by
      rw [← hlinImpl p hp z, valuesInProof_8 p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [unfoldIfPosEq_2 𝒮 X Φ b i w (hAevalEqPow k).1 (hAevalEqPow k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := inrLeMul_4 (surjectiveIffValuation w) N₁ (hN₁ ℚ (surjectiveIffValuation w)) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (hAevalEqPow k).1⟩) _ _ (hviImpl.1 w) hρ hle hBBound_9
        (fun a => (hA (.inl a)).trans (by rw [hkerImpl a, map_zero, mul_zero, e0]))
      rw [hA, hplImpl] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.CharZeroCondition_4 i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have hcaseImpl : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.CharZeroCondition_4 i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.CharZeroCondition_4 i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.CharZeroCondition_4 i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => arithmeticIdentity_5 p.1 (fun k => p.2 k / p.2 l) χ k
      have hFinrankEqBy_2 : ∀ k, C p l χ k = t * X.ι (p.2 l * arithmeticAbelianHeights_107 (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have hCommRingCatIdentity : ∀ k, φ p l χ k = arithmeticInProof_199 p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have hc2Impl : ∀ k, ¬ X.CharZeroCondition_4 i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.CharZeroCondition_4 i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [FieldCharZeroCharZeroData.CharZeroCondition_4, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := hTailInProof_3 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ realInProof_103] at hmul
        have hg1 : surjectiveIffValuation (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right hDominantModulusEqLtOfLeOfNe).1 h
        have hlt : surjectiveIffValuation (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [hplImpl]; exact hne1)
        have h1 : surjectiveIffValuation (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, valuesInProof_6 p hp k l]; exact addEqOne_12 (hnon q) hlt
        have hne0 : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((degreeEqSum_2 p hp).2 k l).2.resolve_left hne0, ?_, hne0⟩
        intro q' hq' _
        cases hq'
        rw [← hplImpl]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases hcaseImpl k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases hcaseImpl k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases hcaseImpl k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (hc2Impl k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.CharZeroCondition_4 i w (φ p l χ k) := by
        intro k; rw [hCommRingCatIdentity k]
        rcases hcaseImpl k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(hAevalEqPow k).1, (hAevalEqPow k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((degreeEqSum_2 p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(hc2Impl k hna).2.1, (hc2Impl k hna).2.2.1⟩
      have hCLeSetoidSmul : ∀ k, surjectiveIffValuation w (𝒮.𝔸.val i (C p l χ k)) ≤ surjectiveIffValuation w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [hFinrankEqBy_2 k]
        rcases hcaseImpl k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact hDominantModulusEqLtOfLeOfNe.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ realInProof_103]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := hc2Impl k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ realInProof_103, map_add, mul_add, hAddMembership p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAevalEqPow k).1⟩ x *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAevalEqPow k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (aevalInProof_2 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← hLinearMapIdentity_4 p hp l χ realInProof_103 h0 h1 h2 x y, valuesInProof_7 p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [unfoldIfPosEq_2 𝒮 X Φ _ i w (hAevalEqPow k).1 (hAevalEqPow k).2.1, unfoldIfPosEq_2 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := matrixLeCard_11 (surjectiveIffValuation w) N₂ (hN₂ ℚ (surjectiveIffValuation w))
        (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (hAevalEqPow k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (valuesInProof_11.1 w) hρ hCLeSetoidSmul hBBound_9
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [hradImpl a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, aevalIdentity_233, hradImpl a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have hMatrixIdentity_13 : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAevalEqPow k).1⟩ (.inr a) *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (hAevalEqPow k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, hMatrixIdentity_93]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), hMatrix_49]; rfl
      rw [hMatrixIdentity_13, hplImpl, Fintype.card_fin] at h
      exact h
  have lin := liftCondition_22 𝒮
    (fun i w => addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X b) i w)) _ _ μ N₁ 1
    (t * X.ι (aevalInProof_2 f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [IsCompactSpanBoundCondition, hV, hV₁] with i hL hvImpl hv₁
      exact ⟨hv₁.2, hvImpl.2, fun w => ⟨hv₁.1 w, hvImpl.1 w, (hL w).1⟩⟩) hLiftConditionInl_2 hFilterIdentity_12
  have singleIdentity_8 := liftCondition_22 𝒮
    (fun i w => addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => addLeCard (surjectiveIffValuation w) (mvPolynomialIffEval X Φ (arithmeticInProof_54 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => aevalInProof_2 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 hdetImpl))
    (by
      filter_upwards [IsCompactSpanBoundCondition, hV₁, locInl] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((hLiftConditionInl.const_mul 2).congr fun i => (logEqENNReal_2 𝒮 X Φ _ i).symm)
    ((hLiftConditionInl_2.const_mul 2).congr fun i => (logEqENNReal_2 𝒮 X Φ _ i).symm)
  push_cast at lin singleIdentity_8
  linarith

end Arithmetic.V.UltrafilterLogDerivatives.PlaceDeterminants
