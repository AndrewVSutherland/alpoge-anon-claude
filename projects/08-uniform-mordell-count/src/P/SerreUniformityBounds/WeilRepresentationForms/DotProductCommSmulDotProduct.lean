module
public import P.SerreUniformityBounds.WeilRepresentationForms.ArithmeticVariantsCondition4

@[expose] public section

namespace Arithmetic.Variants.ModularFormHeights

open Corollaries Matrix
open scoped MatrixGroups

namespace ArithmeticVariantsCondition_60

variable {p : ℕ} [Fact p.Prime]

private def discrInProof (m : ℕ) : ℕ := 2 ^ m

private theorem powStrictBound_151 (n m : ℕ) (hn : n ≠ 0) (hm : 8 * n ≤ m) : (144 + 1) ^ n < discrInProof m := by
  have h1 : (144 + 1) ^ n < (2 ^ 8) ^ n := Nat.pow_lt_pow_left (by norm_num) hn
  rw [← pow_mul] at h1
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) hm)

private theorem powStrictBound_95 (m : ℕ) (hm : 2 ^ 147 ≤ m) :
    2 < discrInProof m ∧ 10 ^ 4 ≤ discrInProof m ∧ (144 + 1) ^ 2 ^ 144 < discrInProof m := by
  have depCondition_6 : 14 ≤ m := le_trans (by norm_num) hm
  have hlowImpl : 2 ^ 14 ≤ discrInProof m := Nat.pow_le_pow_right (by norm_num) depCondition_6
  refine ⟨lt_of_lt_of_le (by norm_num) hlowImpl, le_trans (by norm_num) hlowImpl, ?_⟩
  exact powStrictBound_151 (2 ^ 144) m (pow_pos (by norm_num) _).ne' (le_trans (by norm_num) hm)

omit [Fact p.Prime] in
theorem powLeLog_13 (hp : corollariesInProof_4 ≤ p) :
    p ≠ 2 ∧ 10 ^ 4 ≤ p ∧ (144 + 1) ^ 2 ^ 144 < p := by
  have hT : corollariesInProof_4 = discrInProof (2 ^ 160) := rfl
  rw [hT] at hp
  obtain ⟨h2, h4, hR⟩ := powStrictBound_95 (2 ^ 160) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  exact ⟨(lt_of_lt_of_le h2 hp).ne', h4.trans hp, lt_of_lt_of_le hR hp⟩

theorem zModNeZero_23 (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  have hle := Nat.le_of_dvd (by norm_num) h'
  have hgeImpl := (Fact.out : p.Prime).two_le
  omega

theorem addEqPow_55 (x₀ u w : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w) =
      x₀ ⬝ᵥ x₀ + 2 * s * (x₀ ⬝ᵥ u) + 2 * t * (x₀ ⬝ᵥ w) + s ^ 2 * (u ⬝ᵥ u)
        + 2 * s * t * (u ⬝ᵥ w) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u x₀, dotProduct_comm w x₀, dotProduct_comm w u]
  ring

theorem addIdentity_1139 (x₀ u w v : Fin 3 → ZMod p) (s t : ZMod p) :
    (x₀ + s • u + t • w) ⬝ᵥ v = x₀ ⬝ᵥ v + s * (u ⬝ᵥ v) + t * (w ⬝ᵥ v) := by
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul]

theorem bDistinct_6 (hp : 10 ^ 4 ≤ p) (Z : Finset (Fin 3 → ZMod p)) (hZImpl : Z.card ≤ 200)
    (u : Fin 3 → ZMod p) : ∃ B : ZMod p, B ≠ 0 ∧ ∀ z ∈ Z, z ⬝ᵥ u ≠ B := by
  obtain ⟨B, hB⟩ : ∃ B : ZMod p, B ∉ insert 0 (Z.image fun z => z ⬝ᵥ u) := by
    by_contra h
    push Not at h
    have hsub : (Finset.univ : Finset (ZMod p)) ⊆ insert 0 (Z.image fun z => z ⬝ᵥ u) :=
      fun B _ => h B
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at hcard
    have hinsImpl := (Finset.card_insert_le (0 : ZMod p) (Z.image fun z => z ⬝ᵥ u)).trans
      (Nat.succ_le_succ (Finset.card_image_le.trans hZImpl))
    omega
  rw [Finset.mem_insert, Finset.mem_image, not_or] at hB
  refine ⟨B, hB.1, fun z hz hBBound_8 => hB.2 ⟨z, hz, hBBound_8⟩⟩

theorem zModEqB_5 (u : Fin 3 → ZMod p) (hu : u ≠ 0) (B : ZMod p) :
    ∃ x₀ : Fin 3 → ZMod p, x₀ ⬝ᵥ u = B := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu (funext h)
  refine ⟨(B / u i) • Pi.single i 1, ?_⟩
  rw [smul_dotProduct, single_one_dotProduct, smul_eq_mul, div_mul_cancel₀ _ hi]

def zMod_234 (B : ZMod p) (u : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) :
    ZMod p :=
  2 * B * (i.1 0 0 / i.1 1 0) - 2 * (i.1 1 0)⁻¹ * (u ⬝ᵥ i.2)

def zMod_263 (w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (w ⬝ᵥ w)

def zMod_212 (x₀ w : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  2 * (i.1 0 0 / i.1 1 0) * (x₀ ⬝ᵥ w) - 2 * (i.1 1 0)⁻¹ * (w ⬝ᵥ i.2)

def zMod_264 (x₀ : Fin 3 → ZMod p) (i : SL(2, ZMod p) × (Fin 3 → ZMod p)) : ZMod p :=
  i.1 0 0 / i.1 1 0 * (x₀ ⬝ᵥ x₀) - 2 * (i.1 1 0)⁻¹ * (x₀ ⬝ᵥ i.2)

theorem addEqZMod_4 (g : SL(2, ZMod p)) (x₀ u w v : Fin 3 → ZMod p) (B s t : ZMod p)
    (hIdealGtElim : u ⬝ᵥ u = 0) (huw : u ⬝ᵥ w = 0) (hB : x₀ ⬝ᵥ u = B) :
    (g 0 0 * ((x₀ + s • u + t • w) ⬝ᵥ (x₀ + s • u + t • w))
        - 2 * ((x₀ + s • u + t • w) ⬝ᵥ v)) / g 1 0 =
      zMod_264 x₀ (g, v) + (zMod_234 B u (g, v) * s + zMod_263 w (g, v) * t ^ 2
        + zMod_212 x₀ w (g, v) * t) := by
  rw [addEqPow_55, addIdentity_1139, hIdealGtElim, huw, hB]
  simp only [zMod_264, zMod_234, zMod_263, zMod_212]
  ring

theorem filterBound_13 (isWeightedHomogeneous_33 : PrimeMatrixCondition_17) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (htrImpl : J.trace = 0) (hdetImpl : J.det ≠ 0) (hJImpl : J 1 0 ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ zMod_21 J) (hValueNeZero_23 : ∀ g ∈ s, g 1 0 ≠ 0)
    (V : Finset (Fin 3 → ZMod p)) (hV : V.card ≤ 36) (B : ZMod p) (hB : B ≠ 0)
    (u : Fin 3 → ZMod p) (z : ZMod p) :
    ((s ×ˢ V).filter fun i => zMod_234 B u i = z).card ≤ 144 := by
  have hper : ∀ v ∈ V, (s.filter fun g => zMod_234 B u (g, v) = z).card ≤ 4 := by
    intro v _
    refine le_trans (Finset.card_le_card ?_)
      (isWeightedHomogeneous_33 p hp2 J htrImpl hdetImpl hJImpl (2 * B) (-(2 * (u ⬝ᵥ v))) z
        (Or.inl (mul_ne_zero (zModNeZero_23 hp2) hB)))
    intro g hg
    rw [Finset.mem_filter] at hg ⊢
    refine ⟨hs hg.1, ?_⟩
    have h10Impl := hValueNeZero_23 g hg.1
    rw [← hg.2]
    simp only [zMod_234]
    field_simp
    ring
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  calc ∑ v ∈ V, ∑ g ∈ s, (if zMod_234 B u (g, v) = z then 1 else 0)
      ≤ ∑ _v ∈ V, 4 := by
        refine Finset.sum_le_sum fun v hvImpl => ?_
        rw [← Finset.card_filter]
        exact hper v hvImpl
    _ ≤ 144 := by
        rw [Finset.sum_const, smul_eq_mul]
        omega

theorem iEqJ_14 (dotProductComm : PrimeMatrixCondition_21) (hp2 : p ≠ 2)
    (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (htrImpl : J.trace = 0) (hdetImpl : J.det ≠ 0)
    (s : Finset SL(2, ZMod p)) (hs : s ⊆ zMod_21 J)
    (hsg : ∀ g ∈ s, g 1 0 ≠ 0 ∧ -g ∉ s) (V : Finset (Fin 3 → ZMod p)) (ν : ZMod p) (hν : ν ≠ 0)
    (hV : ∀ v ∈ V, v ⬝ᵥ v = ν) (x₀ u w : Fin 3 → ZMod p) (B : ZMod p) (hww : w ⬝ᵥ w ≠ 0)
    (hYIdentity_2 : ∀ y : Fin 3 → ZMod p, y ⬝ᵥ u = 0 → y ⬝ᵥ w = 0 → ∃ l : ZMod p, y = l • u)
    (hspanImpl : ∀ v ∈ V, ∀ v' ∈ V, ∀ a b : ZMod p, u ≠ a • v + b • v') :
    ∀ i ∈ s ×ˢ V, ∀ j ∈ s ×ˢ V, zMod_234 B u i = zMod_234 B u j →
      zMod_263 w i = zMod_263 w j → zMod_212 x₀ w i = zMod_212 x₀ w j → i = j := by
  rintro ⟨g, v⟩ hi ⟨g', v'⟩ hj hf ha hb
  rw [Finset.mem_product] at hi hj
  simp only [zMod_234, zMod_263, zMod_212] at hf ha hb
  have h2 := zModNeZero_23 hp2
  have hα : g 0 0 / g 1 0 = g' 0 0 / g' 1 0 := mul_right_cancel₀ hww ha
  rw [hα] at hf hb
  have hfu : (g 1 0)⁻¹ * (u ⬝ᵥ v) = (g' 1 0)⁻¹ * (u ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (u ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (u ⬝ᵥ v')) := by
      linear_combination -hf
    exact mul_left_cancel₀ h2 this
  have hbw : (g 1 0)⁻¹ * (w ⬝ᵥ v) = (g' 1 0)⁻¹ * (w ⬝ᵥ v') := by
    have : 2 * ((g 1 0)⁻¹ * (w ⬝ᵥ v)) = 2 * ((g' 1 0)⁻¹ * (w ⬝ᵥ v')) := by
      linear_combination -hb
    exact mul_left_cancel₀ h2 this
  obtain ⟨l, hl⟩ := hYIdentity_2 ((g 1 0)⁻¹ • v - (g' 1 0)⁻¹ • v')
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hfu, sub_self])
    (by rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        dotProduct_comm v, dotProduct_comm v', hbw, sub_self])
  have hvv : (g 1 0)⁻¹ • v = (g' 1 0)⁻¹ • v' := by
    by_cases hAlgebraMapNeZero : l = 0
    · rw [hAlgebraMapNeZero, zero_smul, sub_eq_zero] at hl
      exact hl
    · exfalso
      refine hspanImpl v hi.2 v' hj.2 (l⁻¹ * (g 1 0)⁻¹) (-(l⁻¹ * (g' 1 0)⁻¹)) ?_
      funext k
      have hk := congrFun hl k
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hk ⊢
      field_simp
      linear_combination -hk
  have hDotProductComm : v ⬝ᵥ v ≠ 0 := by rw [hV v hi.2]; exact hν
  have hDotProductComm_2 : v' ⬝ᵥ v' = v ⬝ᵥ v := by rw [hV v hi.2, hV v' hj.2]
  rcases dotProductComm p hp2 J htrImpl hdetImpl g (hs hi.1) g' (hs hj.1) v v' hDotProductComm hDotProductComm_2 (hsg g hi.1).1
      (hsg g' hj.1).1 hα hvv with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
  · rfl
  · exact absurd hj.1 (hsg g hi.1).2

theorem valueNeZero_222 {K : Type} [Field K] (ψ : AddChar (ZMod p) K) (a : ZMod p) : ψ a ≠ 0 := by
  intro h
  have h' := ψ.map_add_eq_mul a (-a)
  rw [add_neg_cancel, AddChar.map_zero_eq_one, h, zero_mul] at h'
  exact one_ne_zero h'

end ArithmeticVariantsCondition_60

open ArithmeticVariantsCondition_60 in
theorem hspanBDistinct : ArithmeticVariantsCondition_60 := by
  intro isWeightedHomogeneous_33 hClosedBallCons dotProductComm argumentInProof_50 p _ K _ ψ J s V Z ν c hψ hp htrImpl hdetImpl hJImpl hs hsne hsg hVneImpl
    hCardEqCardImageLe hν hV hZImpl hc
  obtain ⟨hp2, hPowEqZeroLe, hValueEqZero_17⟩ := powLeLog_13 hp
  obtain ⟨u, w, hu0, hIdealGtElim, huw, hww, hYIdentity_2, hspanImpl⟩ := hClosedBallCons p hPowEqZeroLe V hCardEqCardImageLe
  obtain ⟨B, hB0, hBZ⟩ := bDistinct_6 hPowEqZeroLe Z hZImpl u
  obtain ⟨x₀, hx₀⟩ := zModEqB_5 u hu0 B
  by_contra hcon
  push Not at hcon
  have hzeroImpl := argumentInProof_50 p K ψ (SL(2, ZMod p) × (Fin 3 → ZMod p)) (s ×ˢ V) (zMod_234 B u)
    (zMod_263 w) (zMod_212 x₀ w) (fun i => c i.1 i.2 * ψ (zMod_264 x₀ i)) 144 hψ hValueEqZero_17
    (iEqJ_14 dotProductComm hp2 J htrImpl hdetImpl s hs hsg V ν hν hV x₀ u w B hww hYIdentity_2 hspanImpl)
    (filterBound_13 isWeightedHomogeneous_33 hp2 J htrImpl hdetImpl hJImpl s hs (fun g hg => (hsg g hg).1) V hCardEqCardImageLe B hB0 u)
    (by
      intro σ τ
      have hx : x₀ + σ • u + τ • w ∉ Z := by
        intro hxZImpl
        refine hBZ _ hxZImpl ?_
        rw [add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct, hx₀,
          dotProduct_comm w u, hIdealGtElim, huw, smul_zero, smul_zero, add_zero, add_zero]
      rw [← hcon _ hx, Finset.sum_product]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun v _ => ?_
      rw [addEqZMod_4 g x₀ u w v B σ τ hIdealGtElim huw hx₀, ψ.map_add_eq_mul (zMod_264 x₀ (g, v))]
      dsimp only
      ring)
  obtain ⟨g, hg⟩ := hsne
  obtain ⟨v, hvImpl⟩ := hVneImpl
  have h0 := hzeroImpl (g, v) (Finset.mem_product.mpr ⟨hg, hvImpl⟩)
  exact mul_ne_zero (hc g hg v hvImpl) (valueNeZero_222 ψ _) h0

end Arithmetic.Variants.ModularFormHeights
