import P.AbcPolynomialMethod.SubspaceTheoremEstimates.Kappa38
import P.AbcPolynomialMethod.SubspaceTheoremHeights.HeightLogHeight
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

namespace MulHeightSumElimZeroEqNontrivialTheory

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem infinitePlaceNormEmbeddingEqEq (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem valueNonneg_70 (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem oneBound_52 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
theorem infiniteNormIdentity_4 {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infiniteNorm w (fun i => (x i : K)) = arithmeticRoth_4 x := by
  unfold infiniteNorm arithmeticRoth_4
  simp only [infinitePlaceNormEmbeddingEqEq]

theorem prodLeOne {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem relativeLogHeightLeFinrank {n : ℕ} (x : Fin n → ℤ) :
    relativeLogHeight (fun i => (x i : K)) ≤ arithmeticRoth_4 x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ arithmeticRoth_4 x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finiteNorm v (fun i => (x i : K)) ≤ 1 :=
    prodLeOne (fun v => Real.iSup_nonneg fun i => valueNonneg_70 v _)
      fun v => Real.iSup_le (fun i => oneBound_52 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infiniteNorm w (fun i => (x i : K)) ^ w.mult =
      arithmeticRoth_4 x ^ Module.finrank ℚ K := by
    simp only [infiniteNormIdentity_4]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold relativeLogHeight
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem relativeLogHeightEqHeight {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem heightIdentity_14 {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem existsInjectiveInjective (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem affineHeightDistinct_2 {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight y ≤ affineHeight x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, hMulLeAdd⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hMulLeAdd.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, hMulLeAdd]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne hMulLeAdd, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, hMulLeAdd] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := heightIdentity_14 hx
    unfold affineHeight
    rw [relativeLogHeightEqHeight hu0, relativeLogHeightEqHeight hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem mvPolynomialLeAdjoinMembership (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {mvPolynomialInProof_15 hy hL' hL DifferentiableAtMatrixCondition MatrixDetCondition_4 : ℝ} (hz : mvPolynomialInProof_15 ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + DifferentiableAtMatrixCondition)) (hHLBound : hL' ≤ hL) (hHLNonneg : 0 ≤ hL')
    (hValueNonneg_123 : 0 ≤ DifferentiableAtMatrixCondition) (hclosedInProof_2 : DifferentiableAtMatrixCondition ≤ C d * (1 + MatrixDetCondition_4)) (hDF : 0 ≤ MatrixDetCondition_4) :
    mvPolynomialInProof_15 ≤ adjoinMembership A C n R d t * (1 + hL + MatrixDetCondition_4) := by
  have hL0Impl : 0 ≤ hL := hHLNonneg.trans hHLBound
  have hC0Impl : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + MatrixDetCondition_4 := by linarith
  have hExpEqMulPos : 0 ≤ 1 + hL' + DifferentiableAtMatrixCondition := by linarith
  have hHLEqBy : 1 + hL' + DifferentiableAtMatrixCondition ≤ ((C d : ℝ) + 1) * (1 + hL + MatrixDetCondition_4) := by
    nlinarith [mul_nonneg hC0Impl hL0Impl]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have hAle : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have hRangeEqSumNonneg : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have hLogIdentity_29 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have hstepImpl : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + MatrixDetCondition_4))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + DifferentiableAtMatrixCondition)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul hAle hHLEqBy hExpEqMulPos hRangeEqSumNonneg)
          (mul_nonneg (by positivity) hExpEqMulPos) hLogIdentity_29
  have differentiableOnEqExp : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + MatrixDetCondition_4) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + MatrixDetCondition_4) := le_mul_of_one_le_right hLogIdentity_29 hB1
  have hq : ((adjoinMembership A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold adjoinMembership
    push_cast
    ring
  rw [hq]
  calc mvPolynomialInProof_15 ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + MatrixDetCondition_4))) + (d.factorial : ℝ) * (1 + hL + MatrixDetCondition_4) :=
        add_le_add hstepImpl differentiableOnEqExp
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + MatrixDetCondition_4))) + (d.factorial : ℝ) * (1 + hL + MatrixDetCondition_4) +
          (1 + hL + MatrixDetCondition_4) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end MulHeightSumElimZeroEqNontrivialTheory

open MulHeightSumElimZeroEqNontrivialTheory in
theorem hdiscFinrank : AdjoinMembershipCondition_2 := by
  intro A C hNF schemeInProof_20 baseInProof_25 mulHeightInProof_3 hTr n R d t hn F _ _ hF σ L f coeFinsetProd_2 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, hdegImpl, hdisc⟩ := schemeInProof_20 d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at hdegImpl
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have hOrderOfEqCard : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hOrderOfEqCard)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose subInProof_6 hEvalEqZero using fun w : InfinitePlace M => existsInjectiveInjective M w.embedding τ
  let infinitePlaceInProof_42 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, subInProof_6 w)
  let submoduleZMod_2 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have hAevalEqRange : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have posLogInProof_3 : Frames L' ∅ infinitePlaceInProof_42 submoduleZMod_2 := by
    refine ⟨fun w => ?_, fun v hvImpl => by simp at hvImpl⟩
    have mulLeAdd : (fun i => L' (infinitePlaceInProof_42 w i)) =
        (((subInProof_6 w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [infinitePlaceInProof_42, hL', Matrix.row]
    rw [mulLeAdd, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp coeFinsetProd_2
  have hvalImpl : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show infinitePlaceInProof_42 w i = P (f i, subInProof_6 w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, hEvalEqZero, hτ']
  have hnI : ∀ w : InfinitePlace M, infiniteNorm w xM = arithmeticRoth_4 x := fun w => infiniteNormIdentity_4 w x
  have hlhs : lhs L' ∅ infinitePlaceInProof_42 submoduleZMod_2 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / arithmeticRoth_4 x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [hvalImpl, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ arithmeticRoth_4 x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold arithmeticRoth_4; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have hSPos : 0 < arithmeticRoth_4 x := one_pos.trans_le hS1
  have hAevalGtElim : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / arithmeticRoth_4 x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) hSPos.le
  have hleInProof : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / arithmeticRoth_4 x ≤
      arithmeticRoth_4 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add hSPos, Real.rpow_neg hSPos.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg hSPos.le n)
  have hrel : relativeLogHeight xM ≤ arithmeticRoth_4 x ^ e := by
    have h := relativeLogHeightLeFinrank (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, hbasic, -⟩ := heightLogHeight_2
  have hRelativeLogHeightIdentity : 0 < relativeLogHeight xM := (hpos M n xM hAevalEqRange).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ infinitePlaceInProof_42 submoduleZMod_2 xM ≤ relativeLogHeight xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (arithmeticRoth_4 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ hAevalGtElim hleInProof e
      _ = (arithmeticRoth_4 x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast hSPos.le, ← Real.rpow_natCast_mul hSPos.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos hRelativeLogHeightIdentity hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      affineHeight y ≤ (A n (R * e) e t : ℝ) * prodMemF L' ∅ := by
    by_cases hcaseImpl : (A n (R * e) e t : ℝ) * prodMemF L' ∅ < affineHeight xM
    · exact hNF n (R * e) e t hn M he L' ∅ infinitePlaceInProof_42 submoduleZMod_2 posLogInProof_3 xM hAevalEqRange hineq hcaseImpl
    · push Not at hcaseImpl
      obtain ⟨u, hu0, tendstoAtTop_26, hUpperRightHomIdentity⟩ := affineHeightDistinct_2 hn hAevalEqRange
      exact ⟨u, hu0, tendstoAtTop_26, hUpperRightHomIdentity.trans hcaseImpl⟩
  obtain ⟨z, hz0Impl, hzx, hMatrixDetEqProd⟩ := hTr M n x y hy0 hyx
  refine ⟨z, hz0Impl, hzx, ?_⟩
  rw [he] at hMatrixDetEqProd
  have hFormHeightIdentity_3 : ∀ k, formHeight (L' k) = formHeight (L (P.symm k).1) := by
    intro k
    unfold formHeight
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (mulHeightInProof_3 M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (baseInProof_25 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have hHLBound : listHeight L' ≤ listHeight L := by
    have h0 := (hbasic F n R L ∅).2.2.1
    unfold listHeight at h0 ⊢
    exact Real.iSup_le (fun k => (hFormHeightIdentity_3 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have hHLNonneg : 0 ≤ listHeight L' := (hbasic M n (R * e) L' ∅).2.2.1
  have permInProof_12 : prodMemF L' ∅ = 1 + listHeight L' + Real.log |(discr M : ℝ)| := by
    unfold prodMemF idealAbsNorm
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [permInProof_12] at hyh
  exact mvPolynomialLeAdjoinMembership A C n R d t e hdegImpl hMatrixDetEqProd hyh hHLBound hHLNonneg (hbasic M n (R * e) L' ∅).1 hdisc
    (hbasic F n R L ∅).1

end ExplicitBounds.SubspaceTheorem
