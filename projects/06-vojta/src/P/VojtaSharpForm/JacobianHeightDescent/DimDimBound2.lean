module
public import P.VojtaSharpForm.JacobianHeightDescent.GermCondition

@[expose] public section

noncomputable section
namespace Arithmetic.V.SharpForm
open Matrix Height Arithmetic.V.EffectiveForm Arithmetic.V.UltrafilterLogDerivatives
open Arithmetic.WittVectorMethod.NumberFieldSide (MatrixDerivationCondition supportCoeff)
open Fintype (card)

private lemma sizeInProof_2 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (hP : MatrixDerivationCondition X b P) : MatrixDerivationCondition X b' P :=
  ⟨hP.1.trans hb, hP.2.trans (Nat.pow_le_pow_right hX hb)⟩

private lemma sizeBound_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma dimBound_8 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : dimInProof a k ≤ dimInProof a k' :=
  Nat.pow_le_pow_right (by omega) h

private lemma dimBound_42 (a : ℕ) : dimInProof a 3 + dimInProof a 2 ≤ dimInProof a 5 := by
  unfold dimInProof
  have h2 : 2 ≤ 1000 * (a + 1) := by omega
  generalize 1000 * (a + 1) = c at h2 ⊢
  have h1 : c ^ 2 ≤ c ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h3 : c ^ 3 + c ^ 3 ≤ c ^ 4 := by
    have e : c ^ 4 = c * c ^ 3 := by ring
    rw [e]; nlinarith
  have h4 : c ^ 4 ≤ c ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

private lemma sizeDim {F : Type} [Field F] {𝒢 : Germ F} {a X L k L' k' : ℕ}
    (h : 𝒢.IntermediateFieldValMaskMaskData a X L k) (ha : a ≤ L') (hle : L' + dimInProof a k' ≤ L + dimInProof a k) : 𝒢.IntermediateFieldValMaskMaskData a X L' k' :=
  ⟨h.1, ha, h.2.2.1, fun H hH hS => h.2.2.2 H hH
    (sizeInProof_2 (by have := h.2.2.1; omega) (sizeBound_2 hle) hS)⟩

private lemma valueEqZero_2 {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 0 = 0 := by
  rw [Arithmetic.V.PointImpl.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.zero_mem)]
  exact map_zero 𝒢.z.φ

private lemma valuationEqOne {F : Type} [Field F] (𝒢 : Germ F) : 𝒢.z.val 1 = 1 := by
  rw [Arithmetic.V.PointImpl.val, dite_eq_left_of_eq_true (eq_true 𝒢.z.A.one_mem)]
  exact map_one 𝒢.z.φ

private lemma valueEqZero_845 {R ι ν : Type} [CommRing R] [Fintype ν]
    {u : ι → ν → R} {x : ν → R} (hx : ∀ i, u i ⬝ᵥ x = 0) {w : ν → R}
    (hw : w ∈ Submodule.span R (Set.range u)) : w ⬝ᵥ x = 0 := by
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hx i
  | zero => simp
  | add w w' _ _ h1 h2 => rw [add_dotProduct, h1, h2, add_zero]
  | smul c w _ h1 => rw [smul_dotProduct, h1, smul_zero]

private def colInProof_4 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] (col : τ → ν)
    (x : τ → R) : ν → R :=
  fun l => ∑ t, if col t = l then x t else 0

private lemma colIdentity_20 {R τ ν : Type} [CommSemiring R] [Fintype τ] [Fintype ν]
    [DecidableEq ν] (col : τ → ν) (x : τ → R) (w : ν → R) :
    w ⬝ᵥ colInProof_4 col x = ∑ t, w (col t) * x t := by
  simp only [dotProduct, colInProof_4, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [mul_ite]

private lemma colIdentity_15 {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (x : τ → R) (t : τ) : colInProof_4 col x (col t) = x t := by
  unfold colInProof_4
  rw [Finset.sum_eq_single t (fun t' _ h => by simp [show col t' ≠ col t from fun e => h (hcol e)])
    (by simp)]
  simp

private lemma colEqZero {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν]
    (col : τ → ν) (x : τ → R) {l : ν} (hl : l ∉ Set.range col) : colInProof_4 col x l = 0 :=
  Finset.sum_eq_zero fun t _ => by
    simp only [ite_eq_right_iff]
    exact fun h => absurd ⟨t, h⟩ hl

private lemma colEqZ {R τ ν : Type} [Semiring R] [Fintype τ] [DecidableEq ν] {col : τ → ν}
    (hcol : Function.Injective col) (z : ν → R) (hz : ∀ l ∉ Set.range col, z l = 0) :
    colInProof_4 col (z ∘ col) = z := by
  funext l
  by_cases hl : l ∈ Set.range col
  · obtain ⟨t, rfl⟩ := hl
    exact colIdentity_15 hcol _ t
  · rw [colEqZero col _ hl, hz l hl]

private lemma exists_etaleChart {k ν : Type} [Field k] [Finite ν] {m : ℕ} (B : Matrix (Fin m) ν k)
    (hB : LinearIndependent k B.row) :
    ∃ I : Fin m → ν, Function.Injective I ∧ (B.submatrix id I).det ≠ 0 := by
  classical
  have := Fintype.ofFinite ν
  have hrank : B.rank = m := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hB, Fintype.card_fin]
  have htop : Submodule.span k (Set.range B.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  obtain ⟨κ, f, hf, hspanImpl, hli⟩ := exists_linearIndependent' (K := k) B.col
  have : Finite κ := Finite.of_injective f hf
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : card κ = m := by
    rw [← finrank_span_eq_card hli, hspanImpl, htop, finrank_top, Module.finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  let e : Fin m ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨f ∘ e, hf.comp e.injective, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent k (B.submatrix id (f ∘ e)).col := hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp linearIndependentInProof_54)).ne_zero

private lemma submatrixIdentity_38 {k ν : Type} [Field k] {m : ℕ} (B : Matrix (Fin m) ν k)
    (I : Fin m → ν) (l₀ : ν) (spanBoundSubmodule : Fin m → k)
    (hc : B.submatrix id I *ᵥ spanBoundSubmodule = -fun r => B r l₀) (hdetImpl : (B.submatrix id I).det ≠ 0)
    (i : Fin m) :
    spanBoundSubmodule i = -(B.submatrix id (Function.update I i l₀)).det / (B.submatrix id I).det := by
  have h1 : cramer (B.submatrix id I) (B.submatrix id I *ᵥ spanBoundSubmodule) = (B.submatrix id I).det • spanBoundSubmodule := by
    rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  have h2 : (B.submatrix id I).updateCol i (fun r => B r l₀) =
      B.submatrix id (Function.update I i l₀) := by
    ext r t
    by_cases ht : t = i
    · subst ht; simp
    · simp [ht]
  have h3 := congr_fun h1 i
  rw [hc, map_neg, Pi.neg_apply, cramer_apply, h2, Pi.smul_apply, smul_eq_mul] at h3
  field_simp
  linear_combination -h3

private lemma logHeightBound_98 {ν : Type} [Fintype ν] {m : ℕ} (B : Matrix (Fin m) ν ℚ)
    (J J' : Fin m → ν) :
    logHeight₁ (-(B.submatrix id J').det / (B.submatrix id J).det) ≤ logHeightSubmatrix B := by
  rw [neg_div, logHeight₁_neg, logHeight₁_div_eq_logHeight]
  have e : ![(B.submatrix id J').det, (B.submatrix id J).det] =
      (fun I : Fin m → ν => (B.submatrix id I).det) ∘ ![J', J] := by
    ext t; fin_cases t <;> rfl
  rw [e]
  exact logHeight_comp_le _ _

theorem dimDimBound : SubmoduleConditionCondition_40 := by
  intro updateInProof_19 hgateInProof hIB 𝒢 a X L j h κ ν _ _ v Ψ hR hν hj0 hjaImpl hF hΨ hH heq hNeInProof
  classical
  have hX : 2 ≤ X := hR.2.2.1
  have hALeL : a ≤ L := hR.2.1
  have hc : L + dimInProof a 3 + dimInProof a 2 ≤ L + dimInProof a 5 := by have := dimBound_42 a; omega
  have matroidInProof_2 : 𝒢.IntermediateFieldValMaskMaskData a X L 4 :=
    sizeDim hR hALeL (by have := dimBound_8 a (show 4 ≤ 5 by norm_num); omega)
  have hR₁ : 𝒢.IntermediateFieldValMaskMaskData a X (L + dimInProof a 3) 2 := sizeDim hR (by omega) hc
  obtain ⟨hCardBound_14, m, ℓ, hlen, hColEqBy, hind, hspanQ⟩ := hIB 𝒢 a X L j κ ν v Ψ matroidInProof_2 hν hjaImpl.le hF hΨ
  obtain ⟨hDim_19, hPowEqBy_147, -⟩ := hgateInProof ℚ 𝒢 a X (L + dimInProof a 3) hR₁
  have hmono : ∀ {L' L''} f, L' ≤ L'' → 𝒢.CoeffEvalCondition X L' f → 𝒢.CoeffEvalCondition X L'' f :=
    fun {L' L''} f h1 h2 => (updateInProof_19 ℚ 𝒢 a X L').1 X L'' f (by omega) le_rfl h1 h2
  have aevalEqEvalEval := (updateInProof_19 ℚ 𝒢 a X L).2.2.2.1 (Fin 0) (Fin.elim0 : Fin 0 → 𝒢.K)
  have hzeroImpl : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) 0 := by
    simpa using aevalEqEvalEval 0 hR.1 hALeL hX (by simp) (fun l => l.elim0) ⟨by simp, by simp [supportCoeff]⟩
  have honeImpl : 𝒢.CoeffEvalCondition X (L + dimInProof a 1) 1 := by
    simpa using aevalEqEvalEval 1 hR.1 hALeL hX (by simp) (fun l => l.elim0)
      ⟨by simp, by simpa [supportCoeff] using Nat.one_le_pow _ _ (show 0 < X by omega)⟩
  have h13 : L + dimInProof a 1 ≤ L + dimInProof a 3 := by have := dimBound_8 a (show 1 ≤ 3 by norm_num); omega
  have depInProof_131 : L + dimInProof a 1 ≤ L + dimInProof a 5 := by have := dimBound_8 a (show 1 ≤ 5 by norm_num); omega
  let R : Matrix (Fin m) ν 𝒢.K := Matrix.of fun i l => foldrInProof_4 v (ℓ i) (Ψ l)
  have hDimIdentity_8 : ∀ i l, 𝒢.CoeffEvalCondition X (L + dimInProof a 3) (R i l) := fun i l => hCardBound_14 (ℓ i) (hlen i).le l
  let ConstAlgebraMapMemCondition : Matrix (Fin m) ν ℚ := R.map 𝒢.z.val
  have hSubmoduleIdentity_106 : Submodule.span ℚ (Set.range ConstAlgebraMapMemCondition.row) = 𝒢.submoduleInProof_206 v Ψ j := hspanQ
  have hLinearIndependentEqHind : LinearIndependent ℚ ConstAlgebraMapMemCondition.row := hind
  have hFinrankIdentity_20 : Module.finrank ℚ (𝒢.submoduleInProof_206 v Ψ j) = m := by
    rw [← hSubmoduleIdentity_106, finrank_span_eq_card hLinearIndependentEqHind, Fintype.card_fin]
  have hSubmoduleIdentity_37 : Submodule.span 𝒢.K (Set.range R.row) = normStrictBound v Ψ j := hColEqBy
  obtain ⟨m', B, hAlgebraicIndependentMatroidIsBasis, hExistsLinearIndependentGen, coeffInProof_57⟩ := hH
  obtain rfl : m = m' := by rw [← hFinrankIdentity_20, ← hExistsLinearIndependentGen, finrank_span_eq_card hAlgebraicIndependentMatroidIsBasis, Fintype.card_fin]
  obtain ⟨I, hInjectiveEqBy_18, primesInProof_29⟩ := exists_etaleChart B hAlgebraicIndependentMatroidIsBasis
  have hmlt : m < card ν := by
    have := Submodule.finrank_lt hNeInProof
    rwa [hFinrankIdentity_20, Module.finrank_fintype_fun_eq_card] at this
  obtain ⟨l₀, hl₀⟩ : ∃ l₀, l₀ ∉ Set.range I := by
    by_contra hcon
    push Not at hcon
    have := Fintype.card_le_of_surjective I hcon
    simp at this
    omega
  let col : Option (Fin m) → ν := fun t => t.elim l₀ I
  have hcol : Function.Injective col := by
    rintro (_ | i) (_ | i') e
    · rfl
    · exact absurd ⟨i', e.symm⟩ hl₀
    · exact absurd ⟨i, e⟩ hl₀
    · exact congrArg some (hInjectiveEqBy_18 e)
  have hrange : ∀ l ∉ Set.range col, l ∉ Set.range I ∧ l ≠ l₀ := fun l hl =>
    ⟨fun ⟨i, e⟩ => hl ⟨some i, e⟩, fun e => hl ⟨none, e.symm⟩⟩
  let M : Matrix (Option (Fin m)) (Option (Fin m)) 𝒢.K :=
    Matrix.of fun r t => r.elim (if t = none then 1 else 0) fun k => R k (col t)
  have hColIdentity_3 : ∀ k t, M (some k) t = R k (col t) := fun _ _ => rfl
  have hCol_4 : ∀ t, M none t = if t = none then 1 else 0 := fun _ => rfl
  have hDimIdentity_2 : ∀ r t, 𝒢.CoeffEvalCondition X (L + dimInProof a 3) (M r t) := by
    rintro (_ | k) t
    · rw [hCol_4]
      split_ifs
      · exact hmono _ h13 honeImpl
      · exact hmono _ h13 hzeroImpl
    · exact hDimIdentity_8 k (col t)
  have hCardEqBy_19 : card (Option (Fin m)) ≤ a := by simp; omega
  obtain ⟨-, hCol_9, hCol_11⟩ := hPowEqBy_147 (Option (Fin m)) M hCardEqBy_19 hDimIdentity_2
  let N : Matrix (Option (Fin m)) (Option (Fin m)) ℚ := M.map 𝒢.z.val
  have hNsome : ∀ k t, N (some k) t = ConstAlgebraMapMemCondition k (col t) := fun _ _ => rfl
  have hCol_2 : ∀ t, N none t = if t = none then 1 else 0 := by
    intro t
    change 𝒢.z.val (M none t) = _
    rw [hCol_4]
    split_ifs
    · exact valuationEqOne 𝒢
    · exact valueEqZero_2 𝒢
  have hSpanIdentity_2 : ∀ x : ν → ℚ, (∀ k, ConstAlgebraMapMemCondition k ⬝ᵥ x = 0) → ∀ r, B r ⬝ᵥ x = 0 := by
    intro x hx r
    refine valueEqZero_845 (u := ConstAlgebraMapMemCondition.row) hx ?_
    rw [hSubmoduleIdentity_106, ← hExistsLinearIndependentGen]
    exact Submodule.subset_span ⟨r, rfl⟩
  have hBI : Function.Injective (B.submatrix id I).mulVec :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr primesInProof_29))
  have hN : IsUnit N := by
    rw [← mulVec_injective_iff_isUnit]
    have key : ∀ x, N *ᵥ x = 0 → x = 0 := by
      intro x hx
      have hnone : x none = 0 := by
        have := congr_fun hx none
        simpa [mulVec, dotProduct, hCol_2] using this
      have hsome : ∀ k, ∑ i, ConstAlgebraMapMemCondition k (I i) * x (some i) = 0 := by
        intro k
        have := congr_fun hx (some k)
        simpa [mulVec, dotProduct, hNsome, Fintype.sum_option, hnone, col] using this
      have hz : ∀ r, B r ⬝ᵥ colInProof_4 I (fun i => x (some i)) = 0 :=
        hSpanIdentity_2 _ fun k => by rw [colIdentity_20]; exact hsome k
      have hx' : (fun i => x (some i)) = 0 := hBI (by
        rw [mulVec_zero]
        funext r
        have := hz r
        rw [colIdentity_20] at this
        simpa [mulVec, dotProduct] using this)
      funext t
      rcases t with _ | i
      · exact hnone
      · exact congr_fun hx' i
    intro x x' e
    exact sub_eq_zero.mp (key (x - x') (by rw [mulVec_sub, e, sub_self]))
  have hNN : N * N⁻¹ = 1 := mul_nonsing_inv N ((isUnit_iff_isUnit_det N).mp hN)
  have hIsUnitEqIsUnitIffNeZero : IsUnit M.det := by
    by_contra hdetImpl
    have h0 : M⁻¹ = 0 := nonsing_inv_apply_not_isUnit M hdetImpl
    have h1 : N⁻¹ = 0 := by
      rw [← hCol_11, h0]
      ext r t
      simp [valueEqZero_2]
    have h2 := congr_fun (congr_fun hNN none) none
    rw [h1, mul_zero] at h2
    simp at h2
  have hMulEqOne_2 : M * M⁻¹ = 1 := mul_nonsing_inv M hIsUnitEqIsUnitIffNeZero
  let y : ν → 𝒢.K := colInProof_4 col fun t => M⁻¹ t none
  let c : ν → ℚ := colInProof_4 col fun t => N⁻¹ t none
  have hyc : ∀ l, 𝒢.z.val (y l) = c l := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      simp only [y, c, colIdentity_15 hcol]
      rw [← hCol_11]
      rfl
    · simp only [y, c, colEqZero col _ hl, valueEqZero_2]
  have natAddInProof_5 : ∀ k, R k ⬝ᵥ y = 0 := by
    intro k
    rw [colIdentity_20]
    have := congr_fun (congr_fun hMulEqOne_2 (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hy₀ : y l₀ = 1 := by
    have := congr_fun (congr_fun hMulEqOne_2 none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [hCol_4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (colIdentity_15 hcol _ none).trans this
  have hCol : ∀ k, ConstAlgebraMapMemCondition k ⬝ᵥ c = 0 := by
    intro k
    rw [colIdentity_20]
    have := congr_fun (congr_fun hNN (some k)) none
    rw [mul_apply, one_apply_ne (by simp)] at this
    exact this
  have hc₀ : c l₀ = 1 := by
    have := congr_fun (congr_fun hNN none) none
    rw [mul_apply, one_apply_eq] at this
    simp only [hCol_2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at this
    exact (colIdentity_15 hcol _ none).trans this
  have hIdealEqBy_18 : Ψ ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    rw [hSubmoduleIdentity_37]
    exact Submodule.subset_span ⟨[], hj0, rfl⟩
  have hrel : ∑ l, y l * Ψ l = 0 := by
    have := valueEqZero_845 (u := R.row) natAddInProof_5 hIdealEqBy_18
    rw [dotProduct_comm] at this
    exact this
  have hstab : ∀ (i : κ) k, (fun l => v i (R k l)) ∈ Submodule.span 𝒢.K (Set.range R.row) := by
    intro i k
    let S : Matrix (Option (Fin m)) ν 𝒢.K :=
      Matrix.of fun r l => r.elim (v i (R k l)) fun k' => R k' l
    have hDimEqBy_13 : ∀ r l, 𝒢.CoeffEvalCondition X (L + dimInProof a 3) (S r l) := by
      rintro (_ | k') l
      · exact hCardBound_14 (i :: ℓ k) (by simp only [List.length_cons]; have := hlen k; omega) l
      · exact hDimIdentity_8 k' l
    have hCNeAdd : Submodule.span ℚ (Set.range (S.map 𝒢.z.val).row) = 𝒢.submoduleInProof_206 v Ψ j := by
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨(_ | k'), rfl⟩
        · rw [heq]
          exact Submodule.subset_span
            ⟨i :: ℓ k, by simp only [List.length_cons]; have := hlen k; omega, rfl⟩
        · rw [← hSubmoduleIdentity_106]
          exact Submodule.subset_span ⟨k', rfl⟩
      · rw [← hSubmoduleIdentity_106]
        exact Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    have hrS : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range S.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← hDim_19 _ _ S hν hDimEqBy_13, rank_eq_finrank_span_row, hCNeAdd, hFinrankIdentity_20]
    have hrR : Module.finrank 𝒢.K (Submodule.span 𝒢.K (Set.range R.row)) = m := by
      rw [← rank_eq_finrank_span_row, ← hDim_19 _ _ R hν hDimIdentity_8, rank_eq_finrank_span_row]
      exact (finrank_span_eq_card hLinearIndependentEqHind).trans (Fintype.card_fin m)
    have hle : Submodule.span 𝒢.K (Set.range R.row) ≤ Submodule.span 𝒢.K (Set.range S.row) :=
      Submodule.span_mono (by rintro _ ⟨k', rfl⟩; exact ⟨some k', rfl⟩)
    rw [Submodule.eq_of_le_of_finrank_eq hle (hrR.trans hrS.symm)]
    exact Submodule.subset_span ⟨none, rfl⟩
  have hderImpl : ∀ (i : κ) l, v i (y l) = 0 := by
    intro i
    let z : ν → 𝒢.K := fun l => v i (y l)
    have hz0Impl : ∀ l ∉ Set.range col, z l = 0 := by
      intro l hl
      simp only [z, y, colEqZero col _ hl, map_zero]
    have hCol_5 : z l₀ = 0 := by
      simp only [z]
      rw [hy₀]
      exact (v i).map_one_eq_zero
    have toExtInProof_20 : ∀ k, R k ⬝ᵥ z = 0 := by
      intro k
      have h1 : (fun l => v i (R k l)) ⬝ᵥ y = 0 := valueEqZero_845 natAddInProof_5 (hstab i k)
      have h2 : v i (R k ⬝ᵥ y) = 0 := by rw [natAddInProof_5 k, map_zero]
      have h1Impl : ∑ l, y l * v i (R k l) = 0 := by
        rw [← h1]
        exact Finset.sum_congr rfl fun l _ => mul_comm _ _
      simp only [dotProduct, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib] at h2
      simp only [dotProduct, z]
      linear_combination h2 - h1Impl
    have hColIdentity_7 : z ∘ col = 0 := by
      apply mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det M).mpr hIsUnitEqIsUnitIffNeZero)
      rw [mulVec_zero]
      funext r
      rcases r with _ | k
      · simp only [mulVec, dotProduct, hCol_4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, Function.comp_apply, Pi.zero_apply]
        exact hCol_5
      · have := toExtInProof_20 k
        rw [← colEqZ hcol z hz0Impl, colIdentity_20] at this
        exact this
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      exact congr_fun hColIdentity_7 t
    · exact hz0Impl l hl
  have hHbasicIdentity : ∀ l, 𝒢.CoeffEvalCondition X (L + dimInProof a 5) (y l) := by
    intro l
    by_cases hl : l ∈ Set.range col
    · obtain ⟨t, rfl⟩ := hl
      rw [show y (col t) = M⁻¹ t none from colIdentity_15 hcol _ t]
      exact hmono _ hc (hCol_9 t none)
    · rw [show y l = 0 from colEqZero col _ hl]
      exact hmono _ depInProof_131 hzeroImpl
  have listHeightLog : 0 ≤ h := (logHeight_nonneg _).trans coeffInProof_57
  have hCIdentity_3 : B.submatrix id I *ᵥ (fun i => c (I i)) = -fun r => B r l₀ := by
    funext r
    have := hSpanIdentity_2 c hCol r
    rw [← colEqZ hcol c (fun l hl => colEqZero col _ hl), colIdentity_20,
      Fintype.sum_option] at this
    change B r l₀ * c l₀ + ∑ i, B r (I i) * c (I i) = 0 at this
    rw [hc₀, mul_one] at this
    simp only [mulVec, dotProduct, submatrix_apply, id, Pi.neg_apply]
    linear_combination this
  have hFinrankIdentity : ∀ l, logHeight₁ (𝒢.z.val (y l)) ≤ h := by
    intro l
    rw [hyc]
    by_cases hl : l ∈ Set.range col
    · obtain ⟨(_ | i), rfl⟩ := hl
      · change logHeight₁ (c l₀) ≤ h
        rw [hc₀, logHeight₁_one]
        exact listHeightLog
      · change logHeight₁ (c (I i)) ≤ h
        rw [submatrixIdentity_38 B I l₀ _ hCIdentity_3 primesInProof_29 i]
        exact (logHeightBound_98 B I _).trans coeffInProof_57
    · rw [show c l = 0 from colEqZero col _ hl, logHeight₁_zero]
      exact listHeightLog
  refine ⟨y, fun h0 => ?_, hrel, fun l => ⟨hHbasicIdentity l, hFinrankIdentity l, fun i => hderImpl i l⟩⟩
  have := congr_fun h0 l₀
  rw [hy₀] at this
  exact one_ne_zero this

end Arithmetic.V.SharpForm
