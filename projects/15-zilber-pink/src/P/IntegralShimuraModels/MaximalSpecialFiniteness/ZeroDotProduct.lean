import Mathlib
import P.IntegralShimuraModels.MaximalSpecialFiniteness.MatCommute

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PureShimura.IntegralExpansions
open scoped Matrix


theorem matrixTransposeApplyEq_2 {R : Type} [CommRing R] {n : ℕ} (κ : FlipCondition n R) (hκ : κᵀ = κ) (v w : MatrixMvPolynomialCondition n R) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem zModNeZero_39 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem linearIndependentInProof_22 {K V : Type} [Field K] [AddCommGroup V] [Module K V] (a b c : V)
    (H : ∀ x y z : K, x • a + y • b + z • c = 0 → x = 0 ∧ y = 0 ∧ z = 0) :
    LinearIndependent K ![a, b, c] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hg
  obtain ⟨h0, h1, h2⟩ := H _ _ _ hg
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem addIdentity_905 {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (W : Submodule K V) (hW : Module.finrank K W ≤ 3) (a b c : V) (ha : a ∈ W) (hb : b ∈ W)
    (hc : c ∈ W) (hli : LinearIndependent K ![a, b, c]) :
    ∀ w ∈ W, ∃ x y z : K, w = x • a + y • b + z • c := by
  intro w hw
  have hle : Submodule.span K (Set.range ![a, b, c]) ≤ W := by
    rw [Submodule.span_le, Set.range_subset_iff]
    intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  have hr : Module.finrank K (Submodule.span K (Set.range ![a, b, c])) = 3 := by
    rw [finrank_span_eq_card hli]; simp
  have heq : Submodule.span K (Set.range ![a, b, c]) = W :=
    Submodule.eq_of_le_of_finrank_eq hle
      (le_antisymm (Submodule.finrank_mono hle) (hW.trans hr.ge))
  rw [← heq, Submodule.mem_span_range_iff_exists_fun] at hw
  obtain ⟨g, hg⟩ := hw
  refine ⟨g 0, g 1, g 2, ?_⟩
  rw [← hg, Fin.sum_univ_three]
  simp

theorem zModIdentity_330 {n p : ℕ} [Fact p.Prime] (κ : FlipCondition n (ZMod p)) (W : Submodule (ZMod p) (MatrixMvPolynomialCondition n (ZMod p)))
    (hκ : κᵀ = κ) (hW : Module.finrank (ZMod p) W ≤ 3)
    (hnd : ∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) :
    ∀ x ∈ W, ∀ y ∈ W, x ≠ 0 → x ⬝ᵥ κ *ᵥ x = 0 → x ⬝ᵥ κ *ᵥ y = 0 → y ⬝ᵥ κ *ᵥ y = 0 →
      ∃ c : ZMod p, y = c • x := by
  intro x hx y hy hx0 hQx hxy complexInProof_11
  have subIsSymm := matrixTransposeApplyEq_2 κ hκ
  by_contra hNeInProof
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ W, x ⬝ᵥ (κ *ᵥ z) ≠ 0 := by
    by_contra h; push_neg at h; exact hx0 (hnd x hx h)
  have hyx : y ⬝ᵥ (κ *ᵥ x) = 0 := by rw [subIsSymm]; exact hxy
  have hli : LinearIndependent (ZMod p) ![x, y, z] := linearIndependentInProof_22 x y z (fun a b c h => by
    have h1 : x ⬝ᵥ (κ *ᵥ (a • x + b • y + c • z)) = x ⬝ᵥ (κ *ᵥ 0) := by rw [h]
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct] at h1
    have hc0 : c * (x ⬝ᵥ (κ *ᵥ z)) = 0 := by linear_combination h1 - a * hQx - b * hxy
    have hc : c = 0 := (mul_eq_zero.mp hc0).resolve_right hxz
    subst hc
    simp only [zero_smul, add_zero] at h
    have hb : b = 0 := by
      by_contra hb
      apply hNeInProof
      refine ⟨-(b⁻¹ * a), ?_⟩
      have hby : b • y = -(a • x) := eq_neg_of_add_eq_zero_right h
      calc y = b⁻¹ • (b • y) := by rw [smul_smul, inv_mul_cancel₀ hb, one_smul]
        _ = -(b⁻¹ * a) • x := by rw [hby, smul_neg, smul_smul, neg_smul]
    subst hb
    simp only [zero_smul, add_zero] at h
    exact ⟨(smul_eq_zero.mp h).resolve_right hx0, rfl, rfl⟩)
  have hrep := addIdentity_905 W hW x y z hx hy hz hli
  have hvW : (y ⬝ᵥ (κ *ᵥ z)) • x - (x ⬝ᵥ (κ *ᵥ z)) • y ∈ W :=
    W.sub_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
  have hvImpl : (y ⬝ᵥ (κ *ᵥ z)) • x - (x ⬝ᵥ (κ *ᵥ z)) • y = 0 := hnd _ hvW (fun w hw => by
    obtain ⟨a, b, c, rfl⟩ := hrep w hw
    simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct]
    linear_combination (y ⬝ᵥ (κ *ᵥ z)) * a * hQx + (y ⬝ᵥ (κ *ᵥ z)) * b * hxy -
      (x ⬝ᵥ (κ *ᵥ z)) * a * hyx - (x ⬝ᵥ (κ *ᵥ z)) * b * complexInProof_11)
  apply hNeInProof
  refine ⟨(x ⬝ᵥ (κ *ᵥ z))⁻¹ * (y ⬝ᵥ (κ *ᵥ z)), ?_⟩
  have h3 : (x ⬝ᵥ (κ *ᵥ z)) • y = (y ⬝ᵥ (κ *ᵥ z)) • x := (sub_eq_zero.mp hvImpl).symm
  calc y = (x ⬝ᵥ (κ *ᵥ z))⁻¹ • ((x ⬝ᵥ (κ *ᵥ z)) • y) := by
        rw [smul_smul, inv_mul_cancel₀ hxz, one_smul]
    _ = _ := by rw [h3, smul_smul]

theorem zModIdentity_300 {n p : ℕ} [Fact p.Prime] (κ : FlipCondition n (ZMod p)) (W : Submodule (ZMod p) (MatrixMvPolynomialCondition n (ZMod p)))
    (hp2 : p ≠ 2) (hκ : κᵀ = κ) (hW : Module.finrank (ZMod p) W ≤ 3)
    (hnd : ∀ x ∈ W, (∀ y ∈ W, x ⬝ᵥ κ *ᵥ y = 0) → x = 0) :
    ∃ S : Finset (MatrixMvPolynomialCondition n (ZMod p)), S.card ≤ p + 1 ∧
      ∀ y ∈ W, y ⬝ᵥ κ *ᵥ y = 0 → y ≠ 0 → ∃ x ∈ S, ∃ c : ZMod p, y = c • x := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have subIsSymm := matrixTransposeApplyEq_2 κ hκ
  have h2 := zModNeZero_39 (p := p) hp2
  by_cases hiso : ∃ e ∈ W, e ≠ 0 ∧ e ⬝ᵥ (κ *ᵥ e) = 0
  swap
  · exact ⟨∅, by simp, fun y hy hQ hy0 => (hiso ⟨y, hy, hy0, hQ⟩).elim⟩
  obtain ⟨e, he, he0, hQe⟩ := hiso
  obtain ⟨z, hz, hValueEqZero_24⟩ : ∃ z ∈ W, e ⬝ᵥ (κ *ᵥ z) ≠ 0 := by
    by_contra h; push_neg at h; exact he0 (hnd e he h)
  obtain ⟨pairIdentity, hPairIdentity, hPairIdentity_7⟩ : ∃ pairIdentity ∈ W, e ⬝ᵥ (κ *ᵥ pairIdentity) = 1 :=
    ⟨_, W.smul_mem (e ⬝ᵥ (κ *ᵥ z))⁻¹ hz, by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, inv_mul_cancel₀ hValueEqZero_24]⟩
  have hByIdentity_261 : pairIdentity ⬝ᵥ (κ *ᵥ e) = 1 := by rw [subIsSymm]; exact hPairIdentity_7
  obtain ⟨f, hfW, hef, hQf⟩ : ∃ f ∈ W, e ⬝ᵥ (κ *ᵥ f) = 1 ∧ f ⬝ᵥ (κ *ᵥ f) = 0 := by
    refine ⟨pairIdentity - ((pairIdentity ⬝ᵥ (κ *ᵥ pairIdentity)) * 2⁻¹) • e, W.sub_mem hPairIdentity (W.smul_mem _ he), ?_, ?_⟩
    · simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct]
      linear_combination hPairIdentity_7 - ((pairIdentity ⬝ᵥ (κ *ᵥ pairIdentity)) * 2⁻¹) * hQe
    · simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct]
      have h2' : (2 : ZMod p) * 2⁻¹ = 1 := mul_inv_cancel₀ h2
      linear_combination (-((pairIdentity ⬝ᵥ (κ *ᵥ pairIdentity)) * 2⁻¹)) * hByIdentity_261 - ((pairIdentity ⬝ᵥ (κ *ᵥ pairIdentity)) * 2⁻¹) * hPairIdentity_7 +
        ((pairIdentity ⬝ᵥ (κ *ᵥ pairIdentity)) * 2⁻¹) ^ 2 * hQe - (pairIdentity ⬝ᵥ (κ *ᵥ pairIdentity)) * h2'
  have hfe : f ⬝ᵥ (κ *ᵥ e) = 1 := by rw [subIsSymm]; exact hef
  obtain ⟨g, hgW, equivFinInProof_5, hfg, hrep⟩ : ∃ g ∈ W, e ⬝ᵥ (κ *ᵥ g) = 0 ∧ f ⬝ᵥ (κ *ᵥ g) = 0 ∧
      ∀ w ∈ W, ∃ a b c : ZMod p, w = a • e + b • f + c • g := by
    by_cases hg : ∃ g ∈ W, g ≠ 0 ∧ e ⬝ᵥ (κ *ᵥ g) = 0 ∧ f ⬝ᵥ (κ *ᵥ g) = 0
    · obtain ⟨g, hgW, hg0, equivFinInProof_5, hfg⟩ := hg
      refine ⟨g, hgW, equivFinInProof_5, hfg, addIdentity_905 W hW e f g he hfW hgW (linearIndependentInProof_22 e f g fun a b c h => ?_)⟩
      have h1 : e ⬝ᵥ (κ *ᵥ (a • e + b • f + c • g)) = e ⬝ᵥ (κ *ᵥ 0) := by rw [h]
      have h3 : f ⬝ᵥ (κ *ᵥ (a • e + b • f + c • g)) = f ⬝ᵥ (κ *ᵥ 0) := by rw [h]
      simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct] at h1 h3
      have hb : b = 0 := by linear_combination h1 - a * hQe - b * hef - c * equivFinInProof_5
      have ha : a = 0 := by linear_combination h3 - a * hfe - b * hQf - c * hfg
      subst ha hb
      simp only [zero_smul, zero_add] at h
      exact ⟨rfl, rfl, (smul_eq_zero.mp h).resolve_right hg0⟩
    · push_neg at hg
      refine ⟨0, W.zero_mem, by simp, by simp, fun w hw =>
        ⟨w ⬝ᵥ (κ *ᵥ f), w ⬝ᵥ (κ *ᵥ e), 0, ?_⟩⟩
      have hmem : w - (w ⬝ᵥ (κ *ᵥ f)) • e - (w ⬝ᵥ (κ *ᵥ e)) • f ∈ W :=
        W.sub_mem (W.sub_mem hw (W.smul_mem _ he)) (W.smul_mem _ hfW)
      have hw' : w - (w ⬝ᵥ (κ *ᵥ f)) • e - (w ⬝ᵥ (κ *ᵥ e)) • f = 0 := by
        by_contra hNeInProof
        refine hg _ hmem hNeInProof ?_ ?_
        · simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct]
          linear_combination subIsSymm e w - (w ⬝ᵥ (κ *ᵥ f)) * hQe - (w ⬝ᵥ (κ *ᵥ e)) * hef
        · simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct]
          linear_combination subIsSymm f w - (w ⬝ᵥ (κ *ᵥ f)) * hfe - (w ⬝ᵥ (κ *ᵥ e)) * hQf
      rw [zero_smul, add_zero]
      rw [sub_sub, sub_eq_zero] at hw'
      exact hw'
  have hgeImpl : g ⬝ᵥ (κ *ᵥ e) = 0 := by rw [subIsSymm]; exact equivFinInProof_5
  have hgf : g ⬝ᵥ (κ *ᵥ f) = 0 := by rw [subIsSymm]; exact hfg
  have hcg : ∀ c : ZMod p, c * c * (g ⬝ᵥ (κ *ᵥ g)) = 0 → c • g = 0 := by
    intro c hc
    by_cases hd : g ⬝ᵥ (κ *ᵥ g) = 0
    · have hg0 : g = 0 := hnd g hgW (fun w hw => by
        obtain ⟨a, b, c', rfl⟩ := hrep w hw
        simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct]
        linear_combination a * hgeImpl + b * hgf + c' * hd)
      rw [hg0, smul_zero]
    · have hcc : c * c = 0 := (mul_eq_zero.mp hc).resolve_right hd
      rw [mul_self_eq_zero.mp hcc, zero_smul]
  obtain ⟨F, hFn, hFs⟩ : ∃ F : Option (ZMod p) → MatrixMvPolynomialCondition n (ZMod p), F none = e ∧
      ∀ t, F (some t) = (-(t * t * (g ⬝ᵥ (κ *ᵥ g)) / 2)) • e + f + t • g :=
    ⟨fun o => Option.elim o e fun t => (-(t * t * (g ⬝ᵥ (κ *ᵥ g)) / 2)) • e + f + t • g,
      rfl, fun _ => rfl⟩
  refine ⟨Finset.univ.image F, ?_, fun y hy complexInProof_11 _ => ?_⟩
  · calc (Finset.univ.image F).card ≤ (Finset.univ : Finset (Option (ZMod p))).card :=
          Finset.card_image_le
      _ = p + 1 := by simp [ZMod.card]
  obtain ⟨a, b, c, rfl⟩ := hrep y hy
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_zero, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_zero, zero_dotProduct] at complexInProof_11
  have key : 2 * a * b + c * c * (g ⬝ᵥ (κ *ᵥ g)) = 0 := by
    linear_combination complexInProof_11 - a * a * hQe - a * b * hef - a * c * equivFinInProof_5 - b * a * hfe -
      b * b * hQf - b * c * hfg - c * a * hgeImpl - c * b * hgf
  by_cases hb : b = 0
  · subst hb
    have hcc : c * c * (g ⬝ᵥ (κ *ᵥ g)) = 0 := by linear_combination key
    refine ⟨e, Finset.mem_image.mpr ⟨none, Finset.mem_univ _, hFn⟩, a, ?_⟩
    rw [hcg c hcc, zero_smul, add_zero, add_zero]
  · obtain ⟨t, ht⟩ : ∃ t, t * b = c := ⟨c / b, div_mul_cancel₀ c hb⟩
    refine ⟨F (some t), Finset.mem_image.mpr ⟨some t, Finset.mem_univ _, rfl⟩, b, ?_⟩
    have e1 : 2 * a * b = -(c * t * (g ⬝ᵥ (κ *ᵥ g))) * b := by
      linear_combination key + c * (g ⬝ᵥ (κ *ᵥ g)) * ht
    have e2 : 2 * a = -(c * t * (g ⬝ᵥ (κ *ᵥ g))) := mul_right_cancel₀ hb e1
    have ha : a = b * (-(t * t * (g ⬝ᵥ (κ *ᵥ g)) / 2)) := by
      have h5 : b * (-(t * t * (g ⬝ᵥ (κ *ᵥ g)) / 2)) = -(c * t * (g ⬝ᵥ (κ *ᵥ g))) / 2 := by
        rw [← ht]; ring
      rw [h5, eq_div_iff h2]; linear_combination e2
    rw [hFs, ha, ← ht]
    simp only [smul_add, smul_smul]
    rw [mul_comm t b]

theorem zeroDotProduct : PrimeZModCondition_9 := by
  intro n p _ κ W hp2 hκ hW hnd
  exact ⟨zModIdentity_330 κ W hκ hW hnd, zModIdentity_300 κ W hp2 hκ hW hnd⟩

end PureShimura.IntegralExpansions
