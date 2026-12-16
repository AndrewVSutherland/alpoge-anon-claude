module
public import P.SerreUniformityBounds.NonarchimedeanTorsion.CorollariesCondition5
import P.SerreUniformityBounds.NonarchimedeanTorsion.PiFinsetIcc

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix CongruenceSubgroup
open scoped MatrixGroups ModularForm Classical
open Corollaries.ReduceMulShiftTheory

variable {p : ℕ} [Fact p.Prime]

private def corollariesInProof_424 (k : ℕ) : ℕ := 2 ^ 2 ^ k

private lemma corollariesIdentity_5 : corollariesInProof_4 = corollariesInProof_424 160 := rfl

private lemma unfoldPowLePowRightLe_5 (k : ℕ) (hk : 3 ≤ k) : 100 ≤ corollariesInProof_424 k := by
  unfold corollariesInProof_424
  have h1 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ k := Nat.pow_le_pow_right (by norm_num) h1
  calc 100 ≤ 2 ^ 2 ^ 3 := by norm_num
    _ ≤ 2 ^ 2 ^ k := h2

omit [Fact p.Prime] in
private lemma pBound_9 (h : corollariesInProof_4 ≤ p) : 100 ≤ p := by
  rw [corollariesIdentity_5] at h
  have := unfoldPowLePowRightLe_5 160 (by norm_num)
  omega

private lemma jInvEqModularForm {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
    (φ : F →+* ℂ) (τ : ℍ) (μ : ℂ) (h : ModularFormCondition (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, h6Impl⟩ := h
  have hrel := congrArg φ W.c_relation
  simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
  rw [h4, h6Impl] at hrel
  have hD := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq τ
  have hd0Impl : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  have hNeZeroDistinct_3 : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    rw [hD]; linear_combination hrel / 1728
  unfold jInv
  rw [map_div₀, map_pow, hNeZeroDistinct_3, h4]
  field_simp

private def CorollariesCondition_500 (g : SL(2, ZMod p)) : Prop :=
  (g 1 0).val < (-g 1 0).val ∨ g 1 0 = 0 ∧ (g 0 0).val < (-g 0 0).val

private noncomputable def zMod_266 (J : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    Finset SL(2, ZMod p) :=
  (zMod_21 J).filter CorollariesCondition_500

private lemma iffNeZeroZMod {t : ZMod p} (hp : 3 ≤ p) (ht : t ≠ 0) :
    t.val < (-t).val ↔ ¬ (-t).val < t.val := by
  have : NeZero t := ⟨ht⟩
  have hvImpl : (-t).val = p - t.val := ZMod.val_neg_of_ne_zero t
  have hlt : t.val < p := ZMod.val_lt t
  have hpos : 0 < t.val := by
    rcases Nat.eq_zero_or_pos t.val with h | h
    · exact absurd ((ZMod.val_eq_zero t).mp h) ht
    · exact h
  have hodd : p % 2 = 1 := by
    rcases (Fact.out : p.Prime).eq_two_or_odd with h | h
    · omega
    · exact h
  rw [hvImpl]
  omega

private lemma iffSpecialLinearGroupCoeNeg (hp : 3 ≤ p) (g : SL(2, ZMod p)) :
    CorollariesCondition_500 (-g) ↔ ¬ CorollariesCondition_500 g := by
  have hneg : ∀ i j, (-g) i j = -(g i j) := fun i j => by
    simp [SpecialLinearGroup.coe_neg]
  unfold CorollariesCondition_500
  rw [hneg, hneg, neg_neg, neg_neg]
  by_cases h10Impl : g 1 0 = 0
  · have h00Impl : g 0 0 ≠ 0 := by
      intro h0
      have hd := g.2
      rw [Matrix.det_fin_two] at hd
      have : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 0 = 0 := h0
      have h' : (g : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 := h10Impl
      rw [this, h'] at hd
      simp at hd
    simp only [h10Impl, neg_zero, lt_self_iff_false, false_or, true_and]
    have := iffNeZeroZMod hp h00Impl
    tauto
  · have := iffNeZeroZMod hp h10Impl
    have hn : -g 1 0 ≠ 0 := neg_ne_zero.mpr h10Impl
    simp only [h10Impl, hn, false_and, or_false]
    tauto

private lemma zModMembership_7 {J : Matrix (Fin 2) (Fin 2) (ZMod p)} {g : SL(2, ZMod p)}
    (hg : g ∈ zMod_21 J) : -g ∈ zMod_21 J := by
  unfold zMod_21 at hg ⊢
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
  rw [SpecialLinearGroup.coe_neg]
  rcases hg with h | h
  · left
    rw [Matrix.neg_mul, Matrix.mul_neg, h]
  · right
    rw [Matrix.neg_mul, Matrix.mul_neg, h]

private lemma zModIdentity_266 (hp : 3 ≤ p) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (f : (Fin 3 → ZMod p) → ℂ)
    (hf : zMod_13 ρ (-1) f = f) :
    zMod_28 ρ J f = 2 • ∑ g ∈ zMod_266 J, zMod_13 ρ g f := by
  have hF : ∀ g : SL(2, ZMod p), zMod_13 ρ (-g) f = zMod_13 ρ g f := fun g => by
    rw [← mul_neg_one, zModIdentity_91, hf]
  unfold zMod_28 zMod_266
  rw [← Finset.sum_filter_add_sum_filter_not (zMod_21 J) CorollariesCondition_500, two_nsmul]
  congr 1
  refine Finset.sum_nbij' (fun g => -g) (fun g => -g) ?_ ?_ ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨zModMembership_7 hg.1, (iffSpecialLinearGroupCoeNeg hp g).mpr hg.2⟩
  · intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    refine ⟨zModMembership_7 hg.1, ?_⟩
    rw [iffSpecialLinearGroupCoeNeg hp]
    exact not_not.mpr hg.2
  · intro g _
    simp
  · intro g _
    simp
  · intro g _
    exact (hF g).symm

private lemma zModIdentity_133 (symplecticGroupInProof_18 : PrimeZModCondition_6) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (hp : 20 ≤ p) (hT : CorollariesCondition_3 p n s k)
    (hκ : ZMODIsCoprimeCondition n κ) (hρ : SubringZModCondition ρ) (τ : ℍ) :
    zMod_13 ρ (-1) (expInProof_4 κ τ) = expInProof_4 κ τ := by
  have hk : Even k := by
    rcases hT with ⟨_, _, ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩⟩ <;> decide
  have hmapImpl : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : ModularForm.eta (τ : ℂ) ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.im_pos)
  funext x
  have h := (symplecticGroupInProof_18 p n s k κ ρ hp hT hκ hρ).1 (-1) τ x
  rw [ModularForm.SL_slash_apply, hmapImpl, ModularGroup.SL_neg_smul, one_smul] at h
  have hden : UpperHalfPlane.denom (SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (-1 : SL(2, ℤ)))) (τ : ℂ) = -1 := by
    simp [UpperHalfPlane.denom]
  have hz : ((-1 : ℂ)) ^ (-(k : ℤ)) = 1 := Even.neg_one_zpow ((Int.even_coe_nat k).2 hk).neg
  rw [hden, hz, mul_one] at h
  simp only [dualInProof, zMod_13] at h ⊢
  have h' : (∑ y, (∏ i, ρ (-1) (x i) (y i)) * expInProof_4 κ τ y) * ModularForm.eta τ ^ s =
      expInProof_4 κ τ x * ModularForm.eta τ ^ s := by
    rw [Finset.sum_mul, h]
    exact Finset.sum_congr rfl fun y _ => by ring
  exact mul_right_cancel₀ he h'

private lemma valueNeZero_394 (hCV : PrimeAddCharCondition_4) {n s k : ℕ} {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {a b : Fin 2 → ZMod p} {c : ZMod p} (hp : corollariesInProof_4 ≤ p) (hT : CorollariesCondition_3 p n s k)
    (hκ : ZMODIsCoprimeCondition n κ) (hρ : SubringZModCondition ρ) (hc : c ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (haJ : a ᵥ* J = c • a) (hbJImpl : b ᵥ* J = -c • b) (γ : SL(2, ZMod p))
    (hγ : ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) 1 0 ≠ 0) (K : Type) [Field K]
    (χ : subringInProof_6 p →+* K) (u : (Fin 3 → ZMod p) → subringInProof_6 p) (hχ : χ p ≠ 0)
    (hu : ∀ z, (u z : ℂ) = p ^ 6 *
      ∑ g ∈ zMod_266 J, zMod_13 ρ (g * γ) (fun y => (zMod_42 n κ y : ℂ)) z) :
    ∃ z, χ (u z) ≠ 0 := by
  classical
  have hPBound_9 := pBound_9 hp
  have hn : n = 1 ∨ n = 7 ∨ n = 13 ∨ n = 19 := hT.1
  have hQParam : n ≤ 19 := by omega
  have zMod_269 : (48 : ZMod p) ≠ 0 := by
    exact_mod_cast zModNeZero_24 (p := p) (m := 48) (by omega) (by omega)
  have mulRingNorm : (p : K) ≠ 0 := by simpa using hχ
  obtain ⟨htrImpl, hdetImpl⟩ := traceEqDet (by omega) hc ha hb haJ hbJImpl
  have hMulEqMulLeOfLeOneLeft : γ.1 * (γ⁻¹ : SL(2, ZMod p)).1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hZModIdentity_53 : (γ⁻¹ : SL(2, ZMod p)).1 * γ.1 = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  set J' : Matrix (Fin 2) (Fin 2) (ZMod p) := (γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1 with hJ'
  have ringKrullDimInProof : J'.trace = 0 := by
    rw [hJ', Matrix.trace_mul_comm, ← Matrix.mul_assoc, hMulEqMulLeOfLeOneLeft, Matrix.one_mul, htrImpl]
  have hdet' : J'.det = -c ^ 2 := by
    rw [hJ', Matrix.det_mul, Matrix.det_mul, Matrix.SpecialLinearGroup.det_coe,
      Matrix.SpecialLinearGroup.det_coe, hdetImpl]
    ring
  have hsplit : TraceDetCondition J' :=
    ⟨ringKrullDimInProof, by rw [hdet']; exact neg_ne_zero.2 (pow_ne_zero 2 hc), c, by rw [hdet']; ring⟩
  have hZMod_13 : ∀ g ∈ zMod_21 J,
      (γ⁻¹ * g * γ : SL(2, ZMod p)) ∈ zMod_21 J' := fun g hg =>
    mulMemZMod γ hg
  set R' : Finset SL(2, ZMod p) := (zMod_266 J).image fun g => γ⁻¹ * g * γ with hR'
  have hAppendAssoc : R' ⊆ zMod_21 J' := fun g hg => by
    obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
    exact hZMod_13 g₀ (Finset.mem_filter.1 hg₀).1
  have hByIdentity_422 : ∀ g ∈ zMod_21 J', g ∈ R' ∨ -g ∈ R' := by
    intro g hg
    have h0 := mulMemZMod γ⁻¹ hg
    have hJJ : ((γ⁻¹ : SL(2, ZMod p))⁻¹ : SL(2, ZMod p)).1 * J' * (γ⁻¹ : SL(2, ZMod p)).1 = J := by
      rw [inv_inv, hJ']
      rw [show γ.1 * ((γ⁻¹ : SL(2, ZMod p)).1 * J * γ.1) * (γ⁻¹ : SL(2, ZMod p)).1 =
        (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) * J * (γ.1 * (γ⁻¹ : SL(2, ZMod p)).1) by
          simp only [Matrix.mul_assoc], hMulEqMulLeOfLeOneLeft, Matrix.one_mul, Matrix.mul_one]
    rw [hJJ, inv_inv] at h0
    by_cases hf : CorollariesCondition_500 (γ * g * γ⁻¹)
    · left
      refine Finset.mem_image.2 ⟨γ * g * γ⁻¹, Finset.mem_filter.2 ⟨h0, hf⟩, ?_⟩
      simp [mul_assoc]
    · right
      have hf' : CorollariesCondition_500 (-(γ * g * γ⁻¹)) := (iffSpecialLinearGroupCoeNeg (by omega) _).2 hf
      refine Finset.mem_image.2 ⟨-(γ * g * γ⁻¹),
        Finset.mem_filter.2 ⟨zModMembership_7 h0, hf'⟩, ?_⟩
      simp [mul_assoc]
  have hByIdentity_499 : ∀ g ∈ R', -g ∉ R' := by
    intro g hg hng
    obtain ⟨g₁, hg₁, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨g₂, hg₂, he₂⟩ := Finset.mem_image.1 hng
    have h12 : g₂ = -g₁ := by
      have h' : γ⁻¹ * g₂ * γ = γ⁻¹ * (-g₁) * γ := by rw [he₂]; simp
      exact mul_left_cancel (mul_right_cancel h')
    rw [h12] at hg₂
    exact ((iffSpecialLinearGroupCoeNeg (by omega) g₁).1 (Finset.mem_filter.1 hg₂).2)
      (Finset.mem_filter.1 hg₁).2
  set e : (Fin 3 → ZMod p) → ℂ := fun y => ((zMod_42 n κ y : ℤ) : ℂ) with he
  set V : Finset (Fin 3 → ZMod p) := (piFinsetIcc_4 n).image fun w i => (w i : ZMod p) with hV
  have hSubmoduleEqBy_4 : ∀ x, e x ∈ subringInProof_6 p := fun x => intCast_mem _ _
  have hReduce : ∀ x ∉ V, e x = 0 := fun x hx => by
    simp only [he, zModIdentity_145 hQParam hκ x, Int.cast_eq_zero]
    exact Finset.sum_eq_zero fun w hw =>
      ite_eq_right_iff.2 fun hwx => absurd (Finset.mem_image.2 ⟨w, hw, hwx⟩) hx
  have hReduce_2 : ∀ x ∈ V, huHcard χ (e x) ≠ 0 := fun x hx => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hx
    have hvalImpl : zMod_42 n κ (fun i => (w i : ZMod p)) = κ w := by
      rw [zModIdentity_145 hQParam hκ, Finset.sum_eq_single w]
      · simp
      · intro w' hw' hNeInProof
        exact ite_eq_right_iff.2 fun hc' => absurd (wIdentity_23 (by omega) hw' hw hc') hNeInProof
      · intro hw'
        exact absurd hw hw'
    simp only [he, hvalImpl, huHcardEqM]
    rcases addIffZMODEq hκ hw with h1 | h1 <;> simp [h1]
  have hCardEqCardImageLe : V.card ≤ 36 := Finset.card_image_le.trans (cardBound_114 hn).1
  have hVneImpl : V.Nonempty := (Finset.card_pos.1 (cardBound_114 hn).2).image _
  set ν : ZMod p := 2 * n with hMaxSqrtIdentity
  have hMem_45 : ∀ y ∈ V, y ⬝ᵥ y = ν := fun y hy => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
    have h1 := congrArg (Int.cast : ℤ → ZMod p) (addIff_14.1 hw).2.1
    push_cast at h1
    simp only [dotProduct, Fin.sum_univ_three]
    exact h1
  have hν : ν ≠ 0 := by
    have h1 := zModNeZero_24 (p := p) (m := 2 * n) (by omega) (by omega)
    push_cast at h1
    exact h1
  let ψ : AddChar (ZMod p) K :=
    { toFun := fun t => huHcard χ (zModStdAddChar_4 t)
      map_zero_eq_one' := by simp only [zModEqOne_8, huHcardEqOne_2]
      map_add_eq_mul' := fun a b => by
        simp only [addEqMul_12, huHcardIdentity_4 χ (subringMembership_24 a) (subringMembership_24 b)] }
  have hHuHcardIdentity_4 : ∀ t, ψ t = huHcard χ (zModStdAddChar_4 t) := fun t => rfl
  have hψ : ψ ≠ 1 := by
    intro h1
    have hallImpl : ∀ t : ZMod p, huHcard χ (zModStdAddChar_4 t) = 1 := fun t => by
      rw [← hHuHcardIdentity_4, h1, AddChar.one_apply]
    have hsum := congrArg (huHcard χ) (zModEqZero_10 zMod_269)
    rw [huHcardIdentity_7 χ _ _ fun t _ => subringMembership_24 t, huHcardEqZero] at hsum
    simp only [hallImpl, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at hsum
    exact mulRingNorm hsum
  have hHuHcardDistinct : ∀ t : ZMod p, huHcard χ (zModStdAddChar_4 t) ≠ 0 := fun t h0 => by
    have h : huHcard χ (zModStdAddChar_4 t * zModStdAddChar_4 (-t)) = huHcard χ 1 := by rw [mulEqOne_75]
    rw [huHcardIdentity_4 χ (subringMembership_24 t) (subringMembership_24 (-t)), h0, zero_mul, huHcardEqOne_2] at h
    exact zero_ne_one h
  have hE : ∀ g x y, (p : ℂ) ^ 2 * ρ g x y ∈ subringInProof_6 p := hρ.2.1
  have hEvalLeSingle : ∀ g : SL(2, ZMod p), g 1 0 ≠ 0 → huHcard χ ((p : ℂ) ^ 2 * ρ g 0 0) ≠ 0 :=
    fun g hg h0 => by
    have hc' := starRingEndEqOne hρ hg
    have hm : ((p : ℂ) ^ 2 * ρ g 0 0) * ((p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0)) =
        ((p ^ 3 : ℕ) : ℂ) := by
      push_cast
      linear_combination (p : ℂ) ^ 3 * hc'
    have hmem2Impl : (p : ℂ) ^ 2 * starRingEnd ℂ (ρ g 0 0) ∈ subringInProof_6 p := by
      have := starRingEndMemSubring (hE g 0 0)
      simpa using this
    have h := congrArg (huHcard χ) hm
    rw [huHcardIdentity_4 χ (hE g 0 0) hmem2Impl, h0, zero_mul, huHcardEqM_2] at h
    push_cast at h
    exact pow_ne_zero 3 mulRingNorm h.symm
  set s' := R'.filter fun g => g 1 0 ≠ 0 with hsdef
  set Z := ((R'.filter fun g => g 1 0 = 0) ×ˢ V).image fun q => (q.1 0 0)⁻¹ • q.2 with spaceInProof_38
  have hZImpl : Z.card ≤ 200 := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product]
    have h4 := filterBound_5 hγ hAppendAssoc
    nlinarith
  have hByIdentity_320 : s'.Nonempty := by
    obtain ⟨g, hg, hg10⟩ := valueNeZero_196 (by omega) ringKrullDimInProof hγ
    rcases hByIdentity_422 g hg with hMulBound_24 | hMulBound_24
    · exact ⟨g, Finset.mem_filter.2 ⟨hMulBound_24, hg10⟩⟩
    · refine ⟨-g, Finset.mem_filter.2 ⟨hMulBound_24, ?_⟩⟩
      simpa [Matrix.SpecialLinearGroup.coe_neg] using hg10
  have hReduce_3 : ∀ g ∈ s', g 1 0 ≠ 0 ∧ -g ∉ s' := fun g hg => by
    rw [Finset.mem_filter] at hg
    exact ⟨hg.2, fun hng => hByIdentity_499 g hg.1 (Finset.mem_filter.1 hng).1⟩
  have hA : ∀ g y, (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y ∈
      subringInProof_6 p := fun g y => by
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y := by ring
    rw [h]
    exact mul_mem (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (subringMembership_24 _)) (hSubmoduleEqBy_4 y)
  set cc : SL(2, ZMod p) → (Fin 3 → ZMod p) → K :=
    fun g y => huHcard χ ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y)
    with antidiagonalTupleInProof_7
  have hcc : ∀ g ∈ s', ∀ y ∈ V, cc g y ≠ 0 := fun g hg y hy => by
    have hg10 := (Finset.mem_filter.1 hg).2
    have h : (p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y =
        (p : ℂ) ^ 6 * ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y := by ring
    simp only [antidiagonalTupleInProof_7, h]
    rw [huHcardIdentity_4 χ (mul_mem (mul_mem (pow_mem (natCast_mem _ p) 6) (pow_mem (hE g 0 0) 3))
      (subringMembership_24 _)) (hSubmoduleEqBy_4 y), huHcardIdentity_4 χ (mul_mem (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)) (subringMembership_24 _), huHcardIdentity_4 χ (pow_mem (natCast_mem _ p) 6)
      (pow_mem (hE g 0 0) 3)]
    have h6Impl : huHcard χ ((p : ℂ) ^ 6) = (p : K) ^ 6 := by
      have := huHcardEqM_2 χ (p ^ 6)
      push_cast at this
      exact this
    have h3 : huHcard χ (((p : ℂ) ^ 2 * ρ g 0 0) ^ 3) =
        huHcard χ ((p : ℂ) ^ 2 * ρ g 0 0) ^ 3 := by
      rw [pow_succ, pow_succ, pow_one, huHcardIdentity_4 χ (mul_mem (hE g 0 0) (hE g 0 0)) (hE g 0 0),
        huHcardIdentity_4 χ (hE g 0 0) (hE g 0 0)]
      ring
    rw [h6Impl, h3]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 mulRingNorm)
      (pow_ne_zero 3 (hEvalLeSingle g hg10))) (hHuHcardDistinct _)) (hReduce_2 y hy)
  obtain ⟨x, hxZImpl, hx⟩ := hCV p K ψ J' s' V Z ν cc hψ hp hsplit hγ
    ((Finset.filter_subset _ _).trans hAppendAssoc) hByIdentity_320 hReduce_3 hVneImpl hCardEqCardImageLe hν hMem_45 hZImpl hcc
  have toIntegerInProof : ∀ g (φ : (Fin 3 → ZMod p) → ℂ), (∀ y, φ y ∈ subringInProof_6 p) →
      ∀ x, (p : ℂ) ^ 6 * zMod_13 ρ g φ x ∈ subringInProof_6 p := fun g φ hφ x => by
    unfold zMod_13
    rw [Finset.mul_sum]
    refine sum_mem fun y _ => ?_
    have h : (p : ℂ) ^ 6 * ((∏ i, ρ g (x i) (y i)) * φ y) =
        (∏ i, (p : ℂ) ^ 2 * ρ g (x i) (y i)) * φ y := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [h]
    exact mul_mem (prod_mem fun i _ => hE g _ _) (hφ y)
  set M : (Fin 3 → ZMod p) → ℂ := fun y => ∑ g ∈ R', zMod_13 ρ g e y with hMdefImpl
  have hAevalEqZero : huHcard χ ((p : ℂ) ^ 12 * M x) ≠ 0 := by
    have hLogIdentity_106 : M x = ∑ g ∈ s', zMod_13 ρ g e x := by
      rw [hMdefImpl, hsdef, Finset.sum_filter_of_ne]
      intro g hg hNeInProof hg10
      apply hNeInProof
      refine zModEqZero_9 hρ hg10 e x (hReduce _ fun hmem => hxZImpl ?_)
      have hDetIdentity_11 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
        have h1 := g.2
        rwa [Matrix.det_fin_two] at h1
      have h00Impl : g 0 0 ≠ 0 := by
        intro h0
        rw [h0, hg10] at hDetIdentity_11
        simp at hDetIdentity_11
      refine Finset.mem_image.2 ⟨(g, fun i => g 0 0 * x i),
        Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hg, hg10⟩, hmem⟩, ?_⟩
      funext i
      simp [← mul_assoc, inv_mul_cancel₀ h00Impl]
    have htermImpl : ∀ g ∈ s', (p : ℂ) ^ 12 * zMod_13 ρ g e x = ∑ y ∈ V,
        ((p : ℂ) ^ 12 * ρ g 0 0 ^ 3 * zModStdAddChar_4 (g 1 1 * ν / g 1 0) * e y) *
          zModStdAddChar_4 ((g 0 0 * (x ⬝ᵥ x) - 2 * (x ⬝ᵥ y)) / g 1 0) := fun g hg => by
      rw [zModEqSum hρ (Finset.mem_filter.1 hg).2 V ν e hReduce hMem_45 x, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      ring
    rw [hLogIdentity_106, Finset.mul_sum, Finset.sum_congr rfl htermImpl,
      huHcardIdentity_7 χ _ _ fun g _ => sum_mem fun y _ => mul_mem (hA g y) (subringMembership_24 _)]
    convert hx using 1
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [huHcardIdentity_7 χ _ _ fun y _ => mul_mem (hA g y) (subringMembership_24 _)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [huHcardIdentity_4 χ (hA g y) (subringMembership_24 _)]
    rfl
  have boundedDegree_139 : (p : ℂ) ^ 12 * M x =
      ∑ y, (∏ i, (p : ℂ) ^ 2 * ρ γ⁻¹ (x i) (y i)) * (u y : ℂ) := by
    have hinj : Set.InjOn (fun g : SL(2, ZMod p) => γ⁻¹ * g * γ) (zMod_266 J) :=
      fun g _ h _ e => by simpa using e
    set G : (Fin 3 → ZMod p) → ℂ :=
      fun y => ∑ g ∈ zMod_266 J, zMod_13 ρ (g * γ) e y with hG
    have hM' : M x = zMod_13 ρ γ⁻¹ G x := by
      rw [hG, zModIdentity_137, hMdefImpl]
      simp only [hR']
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [← zModIdentity_91, mul_assoc]
    have hW : zMod_13 ρ γ⁻¹ G x = ∑ y, (∏ i, ρ γ⁻¹ (x i) (y i)) * G y := rfl
    rw [hM', hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hu y, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  by_contra hno
  push Not at hno
  apply hAevalEqZero
  rw [boundedDegree_139, huHcardIdentity_7 χ _ _ fun y _ => mul_mem (prod_mem fun i _ => hE _ _ _) (u y).2]
  refine Finset.sum_eq_zero fun y _ => ?_
  rw [huHcardIdentity_4 χ (prod_mem fun i _ => hE _ _ _) (u y).2, huHcardIdentity_8 χ (u y).2]
  simp [hno y]

theorem hmarkedPBound : CorollariesCondition_276 := by
  intro hA hCV symplecticGroupInProof_18 p n s k _ κ ρ J a b c F _ _ W φ τ μ x y w hp hT hκ hρ _ hc ha hb haJ hbJImpl hmodImpl
    hx hy hj hwp hwx hwy
  have hmarkedImpl := pBound_9 hp
  have hExpBound_9 := hA p n s k κ ρ (zMod_266 J) J a b c F φ (jInv W) x y τ w (by omega) hT hκ hρ
    hc ha hb haJ hbJImpl
    (fun γ hγ K _ χ u hχ hu => valueNeZero_394 hCV hp hT hκ hρ hc ha hb haJ hbJImpl γ hγ K χ u hχ hu)
    (jInvEqModularForm W φ τ μ hmodImpl) hx hy hj hwp hwx hwy
  rw [zModIdentity_266 (by omega) ρ J _ (zModIdentity_133 symplecticGroupInProof_18 (by omega) hT hκ hρ τ)]
  intro h
  apply hExpBound_9
  funext z
  have := congrFun h z
  simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, Nat.cast_ofNat] at this
  simpa using this

end Corollaries
