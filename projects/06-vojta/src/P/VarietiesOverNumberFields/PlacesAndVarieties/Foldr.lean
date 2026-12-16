module
public import P.VarietiesOverNumberFields.PlacesAndVarieties.Dominates

@[expose] public section

namespace Arithmetic.CompleteVarieties.LinearOrderedCommGroupWithZeroInProof_2
open Finset

variable {R Γ : Type} [CommRing R] [LinearOrderedCommGroupWithZero Γ] {v : Valuation R Γ} {r : ℕ}

theorem prodStrictBound {ι : Type} (s : Finset ι) {a b : ι → R} {γ : ι → Γ} (ha : ∀ i, v (a i) ≤ γ i)
    (hab : ∀ i, v (b i - a i) < γ i) : v (∏ i ∈ s, b i - ∏ i ∈ s, a i) < ∏ i ∈ s, γ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hγ : ∀ i, 0 < γ i := fun i => zero_le.trans_lt (hab i)
    have hb : v (b j) ≤ γ j := by simpa using v.map_add_le (hab j).le (ha j)
    have hp : v (∏ i ∈ s, a i) ≤ ∏ i ∈ s, γ i := by
      rw [map_prod]; exact prod_le_prod' fun i _ => ha i
    rw [prod_insert hj, prod_insert hj, prod_insert hj, show b j * ∏ i ∈ s, b i - a j * ∏ i ∈ s, a i =
      b j * (∏ i ∈ s, b i - ∏ i ∈ s, a i) + (b j - a j) * ∏ i ∈ s, a i by ring]
    refine v.map_add_lt ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_mul_left hb _).trans_lt (mul_lt_mul_of_pos_left ih (hγ j))
    · exact (mul_le_mul_right hp _).trans_lt (mul_lt_mul_of_pos_right (hab j) (zero_le.trans_lt ih))

theorem detLtProd (hvImpl : ∀ a, v a ≤ 1) {A B : Matrix (Fin r) (Fin r) R} {γ : Fin r → Γ} (hA : ∀ m i, v (A m i) ≤ γ m)
    (hAB : ∀ m i, v (B m i - A m i) < γ m) : v (B.det - A.det) < ∏ m, γ m := by
  rw [← Matrix.det_transpose A, ← Matrix.det_transpose B, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  have key := fun σ : Equiv.Perm (Fin r) => prodStrictBound univ (fun m => hA m (σ m)) fun m => hAB m (σ m)
  refine v.map_sum_lt (zero_le.trans_lt (key 1)).ne' fun σ _ => ?_
  rw [← mul_sub, map_mul]
  exact (mul_le_of_le_one_left' (hvImpl _)).trans_lt (key σ)

theorem existsIsUnitEval (hvImpl : ∀ a, v a ≤ 1) {S : Fin r → Set (Fin r → R)} {W : Matrix (Fin r) (Fin r) R}
    (hW : ∀ m, W m ∈ Submodule.span R (S m)) (h₀ : v W.det ≠ 0) :
    ∃ g : Matrix (Fin r) (Fin r) R, (∀ m, g m ∈ S m) ∧ v W.det ≤ v g.det := by
  choose n c g hg using fun m => Submodule.mem_span_set'.1 (hW m)
  by_contra! hlt
  have e : W.det = ∑ p : ∀ m, Fin (n m), (∏ m, c m (p m)) * Matrix.det (Matrix.of fun m => (g m (p m) : Fin r → R)) := by
    have f := (Matrix.detRowAlternating (n := Fin r) (R := R)).toMultilinearMap.map_sum fun m j => c m j • (g m j).1
    simp only [hg, MultilinearMap.map_smul_univ] at f
    exact f
  refine lt_irrefl (v W.det) (e ▸ v.map_sum_lt (e ▸ h₀) fun p _ => ?_)
  rw [map_mul, ← e]
  exact (mul_le_of_le_one_left' (hvImpl _)).trans_lt (hlt _ fun m => (g m (p m)).2)

theorem prodEqErase_2 (d : Derivation ℤ R R) (z : Fin r → R) (A : Finset (Fin r)) :
    d (∏ i ∈ A, z i) = ∑ i ∈ A, (∏ a ∈ A.erase i, z a) * d (z i) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert j A hj ih =>
    rw [prod_insert hj, sum_insert hj, erase_insert hj, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul, add_comm,
      mul_sum]
    refine congrArg _ (sum_congr rfl fun i hi => ?_)
    rw [erase_insert_of_ne (by rintro rfl; exact hj hi), prod_insert fun h => hj (mem_of_mem_erase h), mul_assoc]

variable (z : Fin r → R)

def idealInProof_16 (m : ℕ) : Ideal R := Ideal.span {x | ∃ A : Finset (Fin r), m ≤ A.card ∧ x = ∏ i ∈ A, z i}

def univFilter_51 (m : ℕ) : R := ∏ i ∈ univ.filter fun i : Fin r => i.val < m, z i

variable {z}

theorem univFilterIdentity_6 (m : Fin r) : univFilter_51 z (m + 1) = z m * univFilter_51 z m := by
  rw [univFilter_51, univFilter_51, ← prod_insert (by simp)]
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
  omega

theorem idealMembership_26 (d : Derivation ℤ R R) {m : ℕ} {a : R} (ha : a ∈ idealInProof_16 z (m + 1)) :
    d a ∈ idealInProof_16 z m := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    rw [prodEqErase_2]
    refine Ideal.sum_mem _ fun i hi => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨A.erase i, ?_, rfl⟩)
    rw [card_erase_of_mem hi]
    omega
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a ha ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _
      (Ideal.span_mono (by rintro _ ⟨A, hA, e⟩; exact ⟨A, by omega, e⟩) ha))

theorem univFilterBound_2 (hvImpl : ∀ a, v a ≤ 1) (anti : Antitone fun i => v (z i)) {m : ℕ} {a : R} (ha : a ∈ idealInProof_16 z m) :
    v a ≤ v (univFilter_51 z m) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    induction m generalizing A with
    | zero => simpa [univFilter_51, -map_prod] using hvImpl _
    | succ m ih =>
      obtain ⟨i, hi, hm⟩ : ∃ i ∈ A, m ≤ i.val := by
        by_contra! hlt
        have := card_le_card_of_injOn (s := A) (t := range m) Fin.val (fun i hi => by simpa using hlt i hi)
          Fin.val_injective.injOn
        rw [card_range] at this
        omega
      rw [univFilterIdentity_6 ⟨m, hm.trans_lt i.2⟩, ← mul_prod_erase _ _ hi, map_mul, map_mul]
      exact mul_le_mul' (anti hm) (ih _ (by rw [card_erase_of_mem hi]; omega))
  | zero => simp
  | add _ _ _ _ ha hb => exact v.map_add_le ha hb
  | smul c a _ ih => rw [smul_eq_mul, map_mul]; exact (mul_le_of_le_one_left' (hvImpl _)).trans ih

theorem prodIdentity_183 {D : Derivation ℤ R R} {i : Fin r} (hD : ∀ a, D (z a) = if a = i then 1 else 0)
    (A : Finset (Fin r)) : z i * D (∏ a ∈ A, z a) = if i ∈ A then ∏ a ∈ A, z a else 0 := by
  rw [prodEqErase_2]
  simp only [hD, mul_ite, mul_one, mul_zero, sum_ite_eq']
  split_ifs with hi
  · exact mul_prod_erase _ _ hi
  · rfl

variable (δ : Fin r → Derivation ℤ R R) (h : R)

def foldrInProof_3 (e : ℕ) : Set R := {g | ∃ L : List (Fin r), L.length ≤ e ∧ g = foldrInProof_2 δ L h}

variable {δ h}

theorem idealMembership_20 (hh : Associated h (∏ i, z i)) (L : List (Fin r)) {m : ℕ} (hm : m + L.length ≤ r) :
    foldrInProof_2 δ L h ∈ idealInProof_16 z m := by
  induction L generalizing m with
  | nil =>
    obtain ⟨u, rfl⟩ := hh.symm
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨univ, by simpa using hm, rfl⟩)
  | cons l L ih => exact idealMembership_26 (δ l) (ih (by rw [List.length_cons] at hm; omega))

theorem derivMemSubmodule (l : Fin r) {e : ℕ} {a : R} (ha : a ∈ Ideal.span (foldrInProof_3 δ h e)) :
    δ l a ∈ Ideal.span (foldrInProof_3 δ h (e + 1)) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨L, hL, rfl⟩ := hx
    exact Ideal.subset_span ⟨l :: L, by simpa using hL, rfl⟩
  | zero => simp
  | add _ _ _ _ ha hb => rw [map_add]; exact Ideal.add_mem _ ha hb
  | smul c a ha ih =>
    rw [smul_eq_mul, Derivation.leibniz]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (Ideal.mul_mem_right _ _
      (Ideal.span_mono (by rintro _ ⟨L, hL, e⟩; exact ⟨L, by omega, e⟩) ha))

theorem prodDistinct_5 (hvImpl : ∀ a, v a ≤ 1) (hz : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1) (anti : Antitone fun i => v (z i))
    (hM : IsUnit (arithmeticEqMvPolynomial δ z)) (hh : Associated h (∏ i, z i)) : ∃ L : Fin r → List (Fin r), (∀ m, (L m).length < r) ∧
    v (arithmeticEqMvPolynomial δ fun m => foldrInProof_2 δ (L m) h) ≠ 0 ∧
      ∏ m, v (foldrInProof_2 δ (L m) h) ≤ v h * v (arithmeticEqMvPolynomial δ fun m => foldrInProof_2 δ (L m) h) := by
  obtain ⟨N, hN⟩ : ∃ N, (Matrix.of fun i l => δ l (z i)) * N = 1 := ⟨_, Matrix.mul_nonsing_inv _ hM⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin r → Derivation ℤ R R, ∀ i a, D i a = ∑ l, δ l a * N l i :=
    ⟨fun i => ∑ l, N l i • δ l, fun i a => by
      simpa [mul_comm] using congrFun (map_sum Derivation.coeFnAddMonoidHom (fun l => N l i • δ l) univ) a⟩
  have dual : ∀ i a, D i (z a) = if a = i then 1 else 0 := fun i a => by
    rw [hD]; exact (congrFun₂ hN a i).trans Matrix.one_apply
  have pos : ∀ m, 0 < v (univFilter_51 z m) := fun m => by
    rw [univFilter_51, map_prod]; exact zero_lt_iff.2 (prod_ne_zero_iff.2 fun i _ => (hz i).1)
  have gen : ∀ e m, m + e = r → univFilter_51 z m ∈ Ideal.span (foldrInProof_3 δ h e) := fun e => by
    induction e with
    | zero =>
      rintro m rfl
      obtain ⟨u, hu⟩ := hh
      rw [univFilter_51, filter_true_of_mem fun i _ => i.2, ← hu]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨[], le_rfl, rfl⟩)
    | succ e ih =>
      intro m hm
      have hm' : m < r := by omega
      have : D ⟨m, hm'⟩ (univFilter_51 z (m + 1)) = univFilter_51 z m := by
        rw [univFilterIdentity_6 ⟨m, hm'⟩, Derivation.leibniz, dual, smul_eq_mul, univFilter_51, prodIdentity_183 (dual _)]
        simp
      rw [← this, hD]
      exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (derivMemSubmodule l (ih _ (by omega)))
  have mvPolynomialIffEval : ∀ e m, m + e = r → ∀ a ∈ Ideal.span (foldrInProof_3 δ h e),
      ∃ w ∈ Submodule.span R ((fun g i => z i * D i g) '' foldrInProof_3 δ h e), ∀ i, v (w i - z i * D i a) < v (univFilter_51 z m) := by
    intro e m hm a ha
    induction ha using Submodule.span_induction with
    | mem x hx => exact ⟨_, Submodule.subset_span ⟨x, hx, rfl⟩, fun i => by simpa using pos m⟩
    | zero => exact ⟨0, zero_mem _, fun i => by simpa using pos m⟩
    | add a b _ _ ha hb =>
      obtain ⟨⟨w, hw, ha⟩, w', hw', hb⟩ := And.intro ha hb
      refine ⟨w + w', add_mem hw hw', fun i => ?_⟩
      rw [show (w + w') i - z i * D i (a + b) = (w i - z i * D i a) + (w' i - z i * D i b) by simp; ring]
      exact v.map_add_lt (ha i) (hb i)
    | smul c a ha ih =>
      obtain ⟨w, hw, ih⟩ := ih
      have small : v a ≤ v (univFilter_51 z m) := univFilterBound_2 hvImpl anti
        (Ideal.span_le.2 (by rintro _ ⟨L, hL, rfl⟩; exact idealMembership_20 hh L (by omega)) ha)
      refine ⟨c • w, Submodule.smul_mem _ _ hw, fun i => ?_⟩
      rw [show (c • w) i - z i * D i (c • a) = c * (w i - z i * D i a) + -D i c * (a * z i) by simp; ring]
      refine v.map_add_lt ?_ ?_ <;> rw [map_mul] <;> refine (mul_le_of_le_one_left' (hvImpl _)).trans_lt ?_
      · exact ih i
      · rw [map_mul]
        exact (mul_le_mul_left small _).trans_lt (mul_lt_of_lt_one_right (pos m) (hz i).2)
  choose W hW close using fun m : Fin r => mvPolynomialIffEval (r - (m + 1)) (m + 1) (by omega) _ (gen _ (m + 1) (by omega))
  let T : Matrix (Fin r) (Fin r) R := Matrix.of fun m i => z i * D i (univFilter_51 z (m + 1))
  have hT : ∀ m i, T m i = if i ≤ m then univFilter_51 z (m + 1) else 0 := fun m i => by
    simp [T, univFilter_51, prodIdentity_183 (dual i), Nat.lt_succ_iff]
  have hDetEqUnivFilter : v T.det = ∏ m : Fin r, v (univFilter_51 z (m + 1)) := by
    rw [Matrix.det_of_lowerTriangular T fun m i hi => by rw [hT, if_neg (by simpa using hi)], map_prod]
    simp [hT]
  have elimEqCard_5 : v (Matrix.of W).det = ∏ m : Fin r, v (univFilter_51 z (m + 1)) := by
    rw [← hDetEqUnivFilter]
    refine v.map_eq_of_sub_lt (hDetEqUnivFilter ▸ detLtProd hvImpl (fun m i => ?_) close)
    rw [hT]
    split_ifs <;> simp
  have ne : v (Matrix.of W).det ≠ 0 := elimEqCard_5 ▸ prod_ne_zero_iff.2 fun m _ => (pos _).ne'
  obtain ⟨g, hg, le⟩ := existsIsUnitEval hvImpl (W := Matrix.of W) hW ne
  choose a ha hg using hg
  choose L hL ha using ha
  have e : g = (Matrix.of fun m l => δ l (foldrInProof_2 δ (L m) h)) * N * Matrix.diagonal z := by
    ext m i
    rw [Matrix.mul_diagonal, Matrix.mul_apply, ← hg m, ha m, mul_comm]
    simp only [hD, Matrix.of_apply]
  have top : v g.det ≤ v h * v (arithmeticEqMvPolynomial δ fun m => foldrInProof_2 δ (L m) h) := by
    obtain ⟨u, hu⟩ := hh
    rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, ← hu, map_mul, map_mul, map_mul, mul_comm]
    exact mul_le_mul' (mul_le_of_le_one_right' (hvImpl _)) (mul_le_of_le_one_right' (hvImpl _))
  refine ⟨L, fun m => by have := hL m; omega, fun h₀ => ne (le_zero_iff.1 (by simpa [h₀] using le.trans top)), ?_⟩
  refine le_trans ?_ (le.trans top)
  rw [elimEqCard_5]
  exact prod_le_prod' fun m _ => univFilterBound_2 hvImpl anti (idealMembership_20 hh _ (by have := hL m; omega))

end Arithmetic.CompleteVarieties.LinearOrderedCommGroupWithZeroInProof_2

namespace Arithmetic.CompleteVarieties

theorem tupleSort : LinearOrderedCommGroupWithZeroInProof_2 := by
  intro R Γ _ _ v r δ z h hvImpl hz hM hh
  let σ := Tuple.sort fun i => OrderDual.toDual (v (z i))
  refine LinearOrderedCommGroupWithZeroInProof_2.prodDistinct_5 (z := z ∘ σ) hvImpl (fun i => hz _)
    (fun i j hij => Tuple.monotone_sort (fun i => OrderDual.toDual (v (z i))) hij) ?_ ?_
  · rw [arithmeticEqMvPolynomial, show (Matrix.of fun i j => δ j ((z ∘ σ) i)) = (Matrix.of fun i j => δ j (z i)).submatrix σ id from rfl,
      Matrix.det_permute]
    exact ((Equiv.Perm.sign σ).isUnit.map (Int.castRingHom R)).mul hM
  · rwa [show ∏ i, (z ∘ σ) i = ∏ i, z i from Equiv.prod_comp σ z]

end Arithmetic.CompleteVarieties
