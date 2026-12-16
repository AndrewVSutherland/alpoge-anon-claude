module
public import P.ThetaNullHeights.SymmetricForms.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.ThetaNullHeight
open MvPolynomial Arithmetic.V.EffectiveForm NumberField Height Module Fintype Matrix

namespace LiftCondition_11

variable {𝒞 : Cone} {g : ℕ} (𝓗 : ConeFintypeDecEqLabelData 𝒞 g)

theorem aevalEqConjIdentity_3 (hL : 𝓗.ModelCondition) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.AevalIsUnitCondition x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (hvImpl : ConeFintypeDecEqLabelData.EqnCondition 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.conjIdentity x a v e e' =
      ∑ i, ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e i * 𝓗.isOfFinOrderEqValuationIdentity x E₀ e' j * 𝓗.conjIdentity x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v hvImpl a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v hvImpl a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.conjIdentity x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.conjIdentity x a v e e') := by ring
    _ = ∑ i, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.conjIdentity x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.isOfFinOrderEqValuationIdentity x E₀ e i * 𝓗.isOfFinOrderEqValuationIdentity x E₀ e' j * 𝓗.conjIdentity x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem conjIdentityIdentity_4 {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.conjIdentity x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.conjIdentity x a (v t) e e' := by
  simp only [ConeFintypeDecEqLabelData.conjIdentity, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem algebraMapGt_2 {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (hvImpl : ∀ t, ConeFintypeDecEqLabelData.EqnCondition 𝒞 x (v t)) :
    ConeFintypeDecEqLabelData.EqnCondition 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, hvImpl t G hG, mul_zero]

theorem logLePow_2 {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.bLePow 1 s
  have hG1Impl : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.mulLeMax h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.add_memInProof (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.powBoundInProof_4 h3
  have hPowLeT_2 : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.mulLeMax hPowLeT_2 h4
  have idealMembershipAddBound : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have h5' : k * t ≤ G^[5] s := hg.mulLeMax hPowLeT_2 idealMembershipAddBound
  have h6Impl : k * t * s ≤ G^[6] s := hg.mulLeMax h5' (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.add_memInProof hG1Impl h1
  have hMulLeOne_2 : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.add_memInProof (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.add_memInProof hMulLeOne_2 h6Impl) (by norm_num)

end LiftCondition_11

open LiftCondition_11 in
public theorem traceAlgebraMap : LiftCondition_11 := by
  intro G G' hG hInfLeLeftIdentity hCLeH_2 s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL hgood hvImpl A hrank
  obtain ⟨-, hL2, hL3, frameInProof_5⟩ := hL L' x hgood.isOpen
  have hFactorialIdentity : aeval x (𝓗.D E₀) ≠ 0 := hgood.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [hgood.base, hgood.one, map_one]
  set H := 𝓗.isOfFinOrderEqValuationIdentity x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.conjIdentity x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have hNoetherian (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.conjIdentity x a₀ (v t) e e' := by
    have h2 := aevalEqConjIdentity_3 𝓗 hL hgood.isOpen (hvImpl t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 hFactorialIdentity), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hD2Impl : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 hFactorialIdentity
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => hNoetherian e q.1 q.2
  have hColEqHrank : MatrixGtColCondition (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have hKLeG : k ≤ g := by
    obtain ⟨row, mulLeAdd⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have hdetImpl : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := mulLeAdd
    rw [hfac] at hdetImpl
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdetImpl))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (frameInProof_5 (v t) (hvImpl t).1 a₀ (E₀ i) (E₀ j)).1]
  have hEqnCondition {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : ConeFintypeDecEqLabelData.EqnCondition 𝒞 x v')
      (h0 : ∀ i j, 𝓗.conjIdentity x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.conjIdentity x a₀ v' e e' = 0 := by
    have h2 := aevalEqConjIdentity_3 𝓗 hL hgood.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 hFactorialIdentity)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := algebraMapGt_2 c fun t => (hvImpl t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (hvImpl _).2.1]
    have h0 (i j : Fin g) : 𝓗.conjIdentity x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [conjIdentityIdentity_4]
      calc ∑ t, c t * 𝓗.conjIdentity x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.conjIdentity x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have hallImpl := hgood.injective _ htan ha₀ (hEqnCondition htan h0) (T t₀)
    simpa [Finset.sum_apply, (hvImpl _).2.2] using hallImpl
  have hspanImpl : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [ConeFintypeDecEqLabelData.isOfFinOrderEqValuationIdentity, hFactorialIdentity]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have ltAddIffPosRight : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.addLtCard
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have mulIdentity_8 : k ≤ s := hKLeG.trans hgs
  have tendstoAtTop_25 : card τ ≤ s * s := ltAddIffPosRight.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have hDle : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) hKLeG
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, hColHspan_2⟩ := hCLeH_2 s g k 𝓗.E τ L' H B col _ (by omega) hsym hind hspanImpl hColEqHrank
    (hgood.positive _ hDle)
  rw [heq] at hColHspan_2
  have hPolynomialIdentity_6 := hgood.crossProductInProof
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hInlIdentity_56 := hInfLeLeftIdentity (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => hL3 a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.conjIdentity x a (v t) e e'
      rw [hNoetherian, (frameInProof_5 (v t) (hvImpl t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := logLePow_2 hG mulIdentity_8 tendstoAtTop_25
  have hCr : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at hCr
  have hCardIdentity_183 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hCardIdentity_183] at hColHspan_2
  have h1 := mul_le_mul_of_nonneg_left hInlIdentity_56 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left hPolynomialIdentity_6 (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨hKLeG, ?_⟩
  linarith
