module

public import P.Framework.GaussianModelRealization.PlanarTensorFamilies.AevalEqRange

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] (F : TensorValuation P)

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] in
private theorem valueNeZero_244 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hS : S ≠ 0) (hT : T ≠ 0) :
    tensorKroneckerProduct S T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hS
  obtain ⟨z, hz⟩ := Function.ne_iff.1 hT
  exact Function.ne_iff.2 ⟨fun v => (x v, z v), mul_ne_zero hx hz⟩

theorem sSupBound_11 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P) (hS : S ≠ 0)
    (hT : T ≠ 0) (ws : ∀ v, X v → ℝ) (wt : ∀ v, Y v → ℝ) :
    (polynomialGNonneg F y).sSupInProof_2 S ws + (polynomialGNonneg F y).sSupInProof_2 T wt ≤
      (polynomialGNonneg F y).sSupInProof_2 (tensorKroneckerProduct S T) (fun v a => ws v a.1 + wt v a.2) := by
  refine aLeB_5 (C := (polynomialGNonneg F y).G * ((∑ v, (Fintype.card (X v) : ℝ)) +
    ∑ v, (Fintype.card (Y v) : ℝ))) fun n => ?_
  obtain ⟨σ, hσ, hs⟩ := (polynomialGNonneg F y).coeffDistinct (fun _ a => a) ws hS n
  obtain ⟨τ, hτ, ht⟩ := (polynomialGNonneg F y).coeffDistinct (fun _ a => a) wt hT n
  have key := (polynomialGNonneg F y).addLeSSup_2 (valueNeZero_244 hS hT) (fun v a => ws v a.1 + wt v a.2)
    (valueNeZero_244 hσ hτ) (fun v a => IteNeRightIffCondition a.1 (σ v) ∧ IteNeRightIffCondition a.2 (τ v)) (fun v a i => (a.1 i, a.2 i))
    (fun z hz => by
      simp [tensorKroneckerProduct, unfoldGt, hz, tensorPower, prod_mul_distrib])
    (fun z hz v => ⟨(valueNeZero_40 (mul_ne_zero_iff.1 hz).1).1 v,
      (valueNeZero_40 (mul_ne_zero_iff.1 hz).2).1 v⟩) (w := gNonneg ws σ + gNonneg wt τ) fun z hz => by
      rw [← sumIdentity_133 (mul_ne_zero_iff.1 hz).1 ws, ← sumIdentity_133 (mul_ne_zero_iff.1 hz).2 wt,
        ← sum_add_distrib]
      simp only [← sum_add_distrib, le_refl]
  simp only [polynomialGNonnegEqPolynomial, F.mul _ _ y hσ hτ] at key hs ht
  linarith

omit [DecidableEq V] [∀ v, Fintype (X v)] in
theorem powIdentity_32 (c : ℚ) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, X v → ℕ) :
    zMemRange (fun _ a => a) (c • T) n τ = c ^ n • zMemRange (fun _ a => a) T n τ := by
  ext
  simp [zMemRange, tensorPower, prod_mul_distrib]

theorem sSupBound_18 {c : ℚ} (hc : c ≠ 0) {T : (∀ v, X v) → ℚ} (hT : T ≠ 0) (y : V → P)
    (wt : ∀ v, X v → ℝ) : (polynomialGNonneg F y).sSupInProof_2 T wt ≤ (polynomialGNonneg F y).sSupInProof_2 (c • T) wt := by
  refine (polynomialGNonneg F y).sSupLeB hT wt fun n τ hp => ?_
  have h := (polynomialGNonneg F y).addLeSSup (fun _ a => a) wt (c • T) n τ
    (by rw [powIdentity_32]; exact smul_ne_zero (pow_ne_zero _ hc) hp)
  simp only [polynomialGNonnegEqPolynomial, powIdentity_32, F.smul (pow_ne_zero _ hc)] at h ⊢
  exact h

theorem polynomialNeCastRingHom {ι : Type} [Fintype ι] (A : ι → Polynomial ℚ) :
    ∃ (q : ℚ) (B : ι → Polynomial ℤ),
      q ≠ 0 ∧ ∀ i, (B i).map (Int.castRingHom ℚ) = Polynomial.C q * A i := by
  classical
  choose b hb hB using fun i => IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) (A i)
  refine ⟨∏ i, (b i : ℚ), fun i => Polynomial.C (∏ j ∈ univ.erase i, b j) *
    IsLocalization.integerNormalization (nonZeroDivisors ℤ) (A i),
    prod_ne_zero_iff.2 fun i _ => by exact_mod_cast nonZeroDivisors.ne_zero (hb i), fun i => ?_⟩
  rw [Polynomial.map_mul, Polynomial.map_C, ← prod_erase_mul _ _ (mem_univ i)]
  erw [hB i]
  simp [Algebra.smul_def, mul_assoc]

theorem sSupBound_5 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (y : V → P)
    (A : ∀ v, X v → Y v → Polynomial ℚ) (e : ℕ) (h : PolynomialCoeffCondition A e S T) (h0 : S ≠ 0)
    {ws : ∀ v, X v → ℝ} {wt : ∀ v, Y v → ℝ}
    (hw : ∀ (x : ∀ v, X v) (z : ∀ v, Y v), T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) →
      ∑ v, ws v (x v) ≤ ∑ v, wt v (z v)) :
    (polynomialGNonneg F y).sSupInProof_2 S ws ≤ (polynomialGNonneg F y).sSupInProof_2 T wt := by
  obtain ⟨q, B, hq, hB⟩ := polynomialNeCastRingHom fun k : Σ v, X v × Y v => A k.1 k.2.1 k.2.2
  have hq' := pow_ne_zero (Fintype.card V) hq
  refine (sSupBound_18 F hq' h0 y ws).trans <| (polynomialGNonneg F y).sSupBound_4 (A := fun v a b => B ⟨v, a, b⟩)
    (e := e) ?_ (smul_ne_zero hq' h0) fun x z hz hA => hw x z hz fun v hvImpl => hA v ?_
  · simp only [CastRingHomCondition, PolynomialCoeffCondition] at h ⊢
    intro x i hi
    simp only [hB, prod_mul_distrib, prod_const, card_univ, ← Polynomial.C_pow, mul_assoc,
      ← mul_sum, Polynomial.coeff_C_mul, h x i hi, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  · exact Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective (by simp [hB, hvImpl])

section push
variable {V' : Type} [Fintype V'] [DecidableEq V'] (h : V → V') {T : (∀ v, X v) → ℚ}

omit [DecidableEq V] [∀ v, Fintype (X v)] [DecidableEq V'] [Fintype V] [Fintype V'] in
private theorem pushNeZero_2 (h0 : T ≠ 0) : push h T ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h0
  exact Function.ne_iff.2 ⟨fun _ v => x v, hx⟩

theorem sSupBound_13 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (polynomialGNonneg F (y ∘ h)).sSupInProof_2 T wt ≤
      (polynomialGNonneg F y).sSupInProof_2 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) := by
  refine (polynomialGNonneg F (y ∘ h)).sSupLeB h0 wt fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have key := (polynomialGNonneg F y).addLeSSup_2 (pushNeZero_2 h h0)
    (fun v' a => ∑ v with h v = v', wt v (a v)) (R := push h (zMemRange (fun _ a => a) T n τ))
    (Function.ne_iff.2 ⟨fun _ v => x v, hx⟩)
    (fun v' a => ∀ v, h v = v' → IteNeRightIffCondition (a v) (τ v)) (fun _ a i v => a v i)
    (fun z hz => by simp [push, unfoldGt, fun v => hz (h v) v rfl]; rfl)
    (fun z hz v' v hvImpl => by subst hvImpl; exact (valueNeZero_40 (z := fun v => z (h v) v) hz).1 v)
    (w := gNonneg wt τ) fun z hz => by
      rw [← sumIdentity_133 (z := fun v => z (h v) v) hz wt,
        ← sum_fiberwise univ h fun v => ∑ i, wt v (z (h v) v i)]
      refine (sum_congr rfl fun v' _ => ?_).le
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun u hu => by rw [(mem_filter.1 hu).2]
  simp only [polynomialGNonnegEqPolynomial, F.push'] at key ⊢
  exact key

theorem sSupBound_14 (h0 : T ≠ 0) (y : V' → P) (wt : ∀ v, X v → ℝ) :
    (polynomialGNonneg F y).sSupInProof_2 (push h T) (fun v' a => ∑ v with h v = v', wt v (a v)) ≤
      (polynomialGNonneg F (y ∘ h)).sSupInProof_2 T wt := by
  refine (polynomialGNonneg F y).sSupLeB (pushNeZero_2 h h0) _ fun n τ hp => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hp
  have h1 : ∀ x, (∀ v', IteNeRightIffCondition (x v') (τ v')) → zMemRange (fun _ a => a) (push h T) n τ x =
      push h (aevalEqRange T wt n fun v => ∑ a, wt v (a v) * τ (h v) a) fun v' v i => x v' i v := by
    intro x hx
    simp [unfoldGt, hx, push, aevalEqRange, fun v => (hx (h v)).supportEqHeight fun a => wt v (a v)]
    rfl
  have hc := (polynomialGNonneg F (y ∘ h)).sumLeSSup h0 wt
    (Function.ne_iff.2 ⟨_, (h1 x fun v' => (valueNeZero_40 hx).1 v') ▸ hx⟩)
  have hres := F.finrankBound (prodBooleOneMul (fun v' a => IteNeRightIffCondition a (τ v')) (fun _ a v i => a i v) h1
    fun x hx => (valueNeZero_40 hx).1) y
  have e : gNonneg (fun v' a => ∑ v with h v = v', wt v (a v)) τ =
      ∑ v, ∑ a, wt v (a v) * τ (h v) a := by
    rw [gNonneg, ← sum_fiberwise univ h]
    refine sum_congr rfl fun v' _ => ?_
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun v hvImpl => by rw [(mem_filter.1 hvImpl).2]
  simp only [polynomialGNonnegEqPolynomial, F.push'] at hc hres ⊢
  linarith

end push
end ArithmeticProofFramework.FlatRealization.SumFiberwiseProdNeZeroIffTheory
