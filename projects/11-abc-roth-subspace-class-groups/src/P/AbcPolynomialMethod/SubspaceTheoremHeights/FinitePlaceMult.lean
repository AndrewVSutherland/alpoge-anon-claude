import P.AbcPolynomialMethod.SubspaceTheoremHeights.ProjectiveVarietiesGeneralTypeCase
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open Arithmetic Arithmetic.Roth.Subspace
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem idealAbsNormLe (v : FinitePlace K) : (2 : ℝ) ≤ idealAbsNorm_2 v := by
  have h0 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.maximalIdeal.ne_bot
  have h1 : Ideal.absNorm v.maximalIdeal.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact v.maximalIdeal.isPrime.ne_top
  have h2 : 2 ≤ Ideal.absNorm v.maximalIdeal.asIdeal := by omega
  unfold idealAbsNorm_2
  exact_mod_cast h2

theorem oneBound_89 (v : FinitePlace K) {y : K} (hy : IsIntegral ℤ y) :
    v y ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
  rw [FinitePlace.norm_embedding_eq] at h
  exact h

omit [NumberField K] in
theorem isIntegralInProof_40 {l z : Fin n → K} (hl : ∀ j, IsIntegral ℤ (l j))
    (hz : ∀ j, IsIntegral ℤ (z j)) : IsIntegral ℤ (l ⬝ᵥ z) := by
  unfold dotProduct
  exact IsIntegral.sum _ fun j _ => (hl j).mul (hz j)

theorem expBound_18 (w : InfinitePlace K) {l : Fin n → K} {h₁ : ℝ}
    (hl : ∀ j, house (l j) ≤ Real.exp h₁) (z : Fin n → K) :
    w (l ⬝ᵥ z) ≤ n * Real.exp h₁ * infiniteNorm w z := by
  have key : ∀ j, ‖w.embedding (l j * z j)‖ ≤ Real.exp h₁ * infiniteNorm w z := by
    intro j
    rw [map_mul, norm_mul, InfinitePlace.norm_embedding_eq w (z j)]
    exact mul_le_mul ((norm_embedding_le_house _ _).trans (hl j))
      (le_ciSup (Finite.bddAbove_range fun i => w (z i)) j) (apply_nonneg w _)
      (Real.exp_pos _).le
  rw [← InfinitePlace.norm_embedding_eq]
  unfold dotProduct
  rw [map_sum]
  calc ‖∑ j, w.embedding (l j * z j)‖ ≤ ∑ j, ‖w.embedding (l j * z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, Real.exp h₁ * infiniteNorm w z := Finset.sum_le_sum fun j _ => key j
    _ = n * Real.exp h₁ * infiniteNorm w z := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

def logInProof_38 (v : FinitePlace K) (y : K) : ℕ := ⌊-Real.log (v y) / Real.log (idealAbsNorm_2 v)⌋₊

theorem logBound_271 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    (logInProof_38 v y : ℝ) * Real.log (idealAbsNorm_2 v) ≤ -Real.log (v y) := by
  have hN : 0 < Real.log (idealAbsNorm_2 v) := Real.log_pos (by linarith [idealAbsNormLe v])
  have hr : 0 ≤ -Real.log (v y) / Real.log (idealAbsNorm_2 v) :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (apply_nonneg v y) hy1)) hN.le
  have h := Nat.floor_le hr
  unfold logInProof_38
  calc (⌊-Real.log (v y) / Real.log (idealAbsNorm_2 v)⌋₊ : ℝ) * Real.log (idealAbsNorm_2 v)
      ≤ -Real.log (v y) / Real.log (idealAbsNorm_2 v) * Real.log (idealAbsNorm_2 v) :=
        mul_le_mul_of_nonneg_right h hN.le
    _ = -Real.log (v y) := div_mul_cancel₀ _ hN.ne'

theorem logBound_440 (v : FinitePlace K) (y : K) :
    -Real.log (v y) - Real.log (idealAbsNorm_2 v) ≤ (logInProof_38 v y : ℝ) * Real.log (idealAbsNorm_2 v) := by
  have hN : 0 < Real.log (idealAbsNorm_2 v) := Real.log_pos (by linarith [idealAbsNormLe v])
  have h := Nat.lt_floor_add_one (-Real.log (v y) / Real.log (idealAbsNorm_2 v))
  unfold logInProof_38
  have h2 : (-Real.log (v y) / Real.log (idealAbsNorm_2 v) - 1) * Real.log (idealAbsNorm_2 v) ≤
      (⌊-Real.log (v y) / Real.log (idealAbsNorm_2 v)⌋₊ : ℝ) * Real.log (idealAbsNorm_2 v) :=
    mul_le_mul_of_nonneg_right (by linarith) hN.le
  rw [sub_mul, div_mul_cancel₀ _ hN.ne', one_mul] at h2
  exact h2

theorem logBound_263 (v : FinitePlace K) {y : K} (hy : y ≠ 0) (hy1 : v y ≤ 1) :
    v y ≤ idealAbsNorm_2 v ^ (-(logInProof_38 v y : ℤ)) := by
  have inlInr : 0 < idealAbsNorm_2 v := by linarith [idealAbsNormLe v]
  have hvImpl : 0 < v y := FinitePlace.pos_iff.mpr hy
  rw [← Real.log_le_log_iff hvImpl (zpow_pos inlInr _), Real.log_zpow]
  have := logBound_271 v hy hy1
  push_cast
  linarith

theorem infMatrixIdentity {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w *ᵥ z) i = L (infinitePlaceInProof_42 w i) ⬝ᵥ z := by
  simp [EvenAevalIdentityValuationData.infMatrix, Matrix.mulVec, dotProduct]

theorem infMatrixIdentity_2 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (v : FinitePlace K) (z : Fin n → K) (i : Fin n) :
    ((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).fin v *ᵥ z) i = L (submoduleZMod_2 v i) ⬝ᵥ z := by
  simp [EvenAevalIdentityValuationData.infMatrix, Matrix.mulVec, dotProduct]

theorem xMemInfMatrix {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (isIntegralInProof_182 : ∀ r j, IsIntegral ℤ (L r j)) (hxi : ∀ j, IsIntegral ℤ (x j))
    (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    x ∈ weierstrassPIdentity (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) (fun v i => logInProof_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x)) := by
  refine ⟨hxi, fun v hvImpl i => ?_⟩
  rw [infMatrixIdentity_2]
  exact logBound_263 v (hT v hvImpl i)
    (oneBound_89 v (isIntegralInProof_40 (isIntegralInProof_182 _) hxi))

theorem infMatrixEqOne {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hn : 0 < n) (hI : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0) :
    infinitePlaceExp (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2)
      (fun (w : InfinitePlace K) i => Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) x = 1 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have key : ∀ (w : InfinitePlace K) i, Real.exp (-Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) *
      w (((EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2).inf w *ᵥ x) i) = 1 := by
    intro w i
    have hp : 0 < w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x) := InfinitePlace.pos_iff.mpr (hI w i)
    rw [infMatrixIdentity, Real.exp_neg, Real.exp_log hp]
    exact inv_mul_cancel₀ hp.ne'
  unfold infinitePlaceExp
  simp only [key, ciSup_const]

theorem sumIdentity_378 {R : ℕ} (f : Fin n → Fin R) (hf : Function.Injective f)
    (g : Fin R → ℝ) : ∑ i, g (f i) = ∑ r, if ∃ i, f i = r then g r else 0 := by
  classical
  rw [← Finset.sum_filter]
  have e : Finset.univ.filter (fun r => ∃ i, f i = r) = Finset.univ.image f := by
    ext r
    simp
  rw [e, Finset.sum_image fun i _ j _ h => hf h]

theorem infinitePlaceLeFinrank_7 {y : K} (hy : y ≠ 0) (hyi : IsIntegral ℤ y) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ w : InfinitePlace K, Real.log (w y) ≤ B) (P : InfinitePlace K → Prop)
    [DecidablePred P] (Q : Finset (FinitePlace K)) :
    (∑ w : InfinitePlace K, if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      ∑ v ∈ Q, -Real.log (v y) ≤
      (Module.finrank ℚ K : ℝ) * B := by
  classical
  have hwp : ∀ w : InfinitePlace K, 0 < w y := fun w => InfinitePlace.pos_iff.mpr hy
  have hvp : ∀ v : FinitePlace K, 0 < v y := fun v => FinitePlace.pos_iff.mpr hy
  have hsupp : (Function.mulSupport fun v : FinitePlace K => v y).Finite :=
    FinitePlace.hasFiniteMulSupport hy
  have hfin : ∏ᶠ v : FinitePlace K, v y ≤ ∏ v ∈ Q, v y := by
    have hsub : Function.mulSupport (fun v : FinitePlace K => v y) ⊆ ↑(hsupp.toFinset ∪ Q) :=
      fun v hvImpl => Finset.mem_coe.mpr (Finset.mem_union_left _ (hsupp.mem_toFinset.mpr hvImpl))
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub,
      ← Finset.prod_sdiff (Finset.subset_union_right (s₁ := hsupp.toFinset))]
    have hle : ∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y ≤ 1 :=
      Finset.prod_le_one₀ (fun v _ => (hvp v).le) fun v _ => oneBound_89 v hyi
    calc (∏ v ∈ (hsupp.toFinset ∪ Q) \ Q, v y) * ∏ v ∈ Q, v y ≤ 1 * ∏ v ∈ Q, v y :=
          mul_le_mul_of_nonneg_right hle (Finset.prod_nonneg fun v _ => (hvp v).le)
      _ = ∏ v ∈ Q, v y := one_mul _
  have hI0 : 0 < ∏ w : InfinitePlace K, w y ^ w.mult :=
    Finset.prod_pos fun w _ => pow_pos (hwp w) _
  have hAevalGtElim : 0 < ∏ v ∈ Q, v y := Finset.prod_pos fun v _ => hvp v
  have h1 : 1 ≤ (∏ w : InfinitePlace K, w y ^ w.mult) * ∏ v ∈ Q, v y := by
    rw [← prod_abs_eq_one hy]
    exact mul_le_mul_of_nonneg_left hfin hI0.le
  have h2 : 0 ≤ (∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (w y)) +
      ∑ v ∈ Q, Real.log (v y) := by
    have h3 := Real.log_nonneg h1
    rw [Real.log_mul hI0.ne' hAevalGtElim.ne', Real.log_prod (fun w _ => (pow_pos (hwp w) _).ne'),
      Real.log_prod (fun v _ => (hvp v).ne')] at h3
    simpa only [Real.log_pow] using h3
  have h4 : ∀ w : InfinitePlace K, (if P w then (w.mult : ℝ) * -Real.log (w y) else 0) +
      (w.mult : ℝ) * Real.log (w y) ≤ (w.mult : ℝ) * B := by
    intro w
    have hm : (0 : ℝ) ≤ w.mult := Nat.cast_nonneg _
    split_ifs
    · nlinarith
    · simpa using mul_le_mul_of_nonneg_left (hB w) hm
  have h5 : ∑ w : InfinitePlace K, (w.mult : ℝ) * B = (Module.finrank ℚ K : ℝ) * B := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have h6Impl := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => h4 w
  rw [Finset.sum_add_distrib, h5] at h6Impl
  have h7 : ∑ v ∈ Q, -Real.log (v y) = -∑ v ∈ Q, Real.log (v y) :=
    Finset.sum_neg_distrib _
  linarith

theorem infMatrixLeFinrank {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R)
    (hF : Frames L T infinitePlaceInProof_42 submoduleZMod_2) {x : Fin n → K} (isIntegralInProof_182 : ∀ r j, IsIntegral ℤ (L r j))
    (hxi : ∀ j, IsIntegral ℤ (x j)) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ r (w : InfinitePlace K), Real.log (w (L r ⬝ᵥ x)) ≤ B) :
    -infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) (fun v i => logInProof_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) ≤
        R * (Module.finrank ℚ K) * B := by
  classical
  have hInjectiveIdentity_28 : ∀ w, Function.Injective (infinitePlaceInProof_42 w) := fun w =>
    Function.Injective.of_comp (f := L) (g := infinitePlaceInProof_42 w) (hF.1 w).injective
  have hInjectiveEqAlgebraMap_3 : ∀ v ∈ T, Function.Injective (submoduleZMod_2 v) := fun v hvImpl =>
    Function.Injective.of_comp (f := L) (g := submoduleZMod_2 v) (hF.2 v hvImpl).injective
  have ha : ∀ v ∈ T, ∀ i, (logInProof_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
      -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) := fun v hvImpl i =>
    logBound_271 v (hT v hvImpl i)
      (oneBound_89 v (isIntegralInProof_40 (isIntegralInProof_182 _) hxi))
  have step1Impl : -infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L T infinitePlaceInProof_42 submoduleZMod_2) (fun v i => logInProof_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x))
      (fun (w : InfinitePlace K) i => Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) ≤
      (∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x))) +
        ∑ v ∈ T, ∑ i, -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) := by
    have h1 : ∑ v ∈ T, ∑ i, (logInProof_38 v (L (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
        ∑ v ∈ T, ∑ i, -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) :=
      Finset.sum_le_sum fun v hvImpl => Finset.sum_le_sum fun i _ => ha v hvImpl i
    have h2 : ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) =
        -∑ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) := by
      simp only [Finset.mul_sum, mul_neg, Finset.sum_neg_distrib, neg_neg]
    simp only [infinitePlaceMult_3, EvenAevalIdentityValuationData.infMatrix]
    linarith
  have infinitePlaceInProof_43 : ∀ w : InfinitePlace K, ∑ i, (w.mult : ℝ) * -Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, infinitePlaceInProof_42 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0 := fun w =>
    sumIdentity_378 (infinitePlaceInProof_42 w) (hInjectiveIdentity_28 w) fun r => (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x))
  have equivFinInProof : ∀ v ∈ T, ∑ i, -Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) =
      ∑ r, if ∃ i, submoduleZMod_2 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0 := fun v hvImpl =>
    sumIdentity_378 (submoduleZMod_2 v) (hInjectiveEqAlgebraMap_3 v hvImpl) fun r => -Real.log (v (L r ⬝ᵥ x))
  rw [Finset.sum_congr rfl fun w _ => infinitePlaceInProof_43 w, Finset.sum_congr rfl equivFinInProof, Finset.sum_comm,
    Finset.sum_comm (s := T), ← Finset.sum_add_distrib] at step1Impl
  have mapsToIdentity : ∀ r, (∑ w : InfinitePlace K,
      if ∃ i, infinitePlaceInProof_42 w i = r then (w.mult : ℝ) * -Real.log (w (L r ⬝ᵥ x)) else 0) +
      ∑ v ∈ T, (if ∃ i, submoduleZMod_2 v i = r then -Real.log (v (L r ⬝ᵥ x)) else 0) ≤
      (Module.finrank ℚ K : ℝ) * B := by
    intro r
    by_cases h0 : L r ⬝ᵥ x = 0
    · simp only [h0, map_zero, Real.log_zero, neg_zero, mul_zero, ite_self,
        Finset.sum_const_zero, add_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hB0
    · rw [← Finset.sum_filter (s := T)]
      exact infinitePlaceLeFinrank_7 h0 (isIntegralInProof_40 (isIntegralInProof_182 r) hxi) hB0
        (fun w => hB r w) (fun w => ∃ i, infinitePlaceInProof_42 w i = r) _
  have h3 := Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) => mapsToIdentity r
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith

omit [NumberField K] in
theorem infiniteNormPos (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm w x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => w (x i)) (Finite.bddAbove_range _) j)

theorem finiteNormPos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finiteNorm v x := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hx
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hj)
    (le_ciSup (f := fun i => v (x i)) (Finite.bddAbove_range _) j)

theorem lhsPosInProof {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    0 < lhs L T infinitePlaceInProof_42 submoduleZMod_2 x := by
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  unfold lhs
  exact mul_pos (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ =>
      pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (infiniteNormPos w hx)) _)
    (Finset.prod_pos fun v hvImpl => Finset.prod_pos fun i _ =>
      div_pos (FinitePlace.pos_iff.mpr (hT v hvImpl i)) (hAddBound_16 v))

theorem logEqInfinitePlace {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hI : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0) (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    Real.log (lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) =
      (∑ w : InfinitePlace K,
        (w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x))) +
        ∑ v ∈ T, ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => infiniteNormPos w hx
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  have idealValuationSubring : ∀ w i, 0 < (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x) / infiniteNorm w x) ^ w.mult := fun w i =>
    pow_pos (div_pos (InfinitePlace.pos_iff.mpr (hI w i)) (hnI w)) _
  have morGt_2 : ∀ v ∈ T, ∀ i, 0 < v (L (submoduleZMod_2 v i) ⬝ᵥ x) / finiteNorm v x := fun v hvImpl i =>
    div_pos (FinitePlace.pos_iff.mpr (hT v hvImpl i)) (hAddBound_16 v)
  unfold lhs
  rw [Real.log_mul (Finset.prod_pos fun w _ => Finset.prod_pos fun i _ => idealValuationSubring w i).ne'
      (Finset.prod_pos fun v hvImpl => Finset.prod_pos fun i _ => morGt_2 v hvImpl i).ne',
    Real.log_prod (fun w _ => (Finset.prod_pos fun i _ => idealValuationSubring w i).ne'),
    Real.log_prod (fun v hvImpl => (Finset.prod_pos fun i _ => morGt_2 v hvImpl i).ne')]
  congr 1
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [Real.log_prod (fun i _ => (idealValuationSubring w i).ne'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_pow, Real.log_div (InfinitePlace.pos_iff.mpr (hI w i)).ne' (hnI w).ne']
  · refine Finset.sum_congr rfl fun v hvImpl => ?_
    rw [Real.log_prod (fun i _ => (morGt_2 v hvImpl i).ne')]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.log_div (FinitePlace.pos_iff.mpr (hT v hvImpl i)).ne' (hAddBound_16 v).ne']

omit [NumberField K] in
theorem mIdentity_4 (w : InfinitePlace K) (m : ℕ) : w (m : K) = m := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

omit [NumberField K] in
theorem isIntegralInProof_35 (m : ℕ) : IsIntegral ℤ (m : K) := by
  simpa using (isIntegral_algebraMap : IsIntegral ℤ (algebraMap ℤ K (m : ℤ)))

theorem infMatrixLeLog {R : ℕ} (L L' : Fin R → Fin n → K) (m : Fin R → ℕ)
    (hL' : ∀ r j, L' r j = (m r : K) * L r j) (T : Finset (FinitePlace K))
    (infinitePlaceInProof_42 : InfinitePlace K → Fin n → Fin R) (submoduleZMod_2 : FinitePlace K → Fin n → Fin R) {x : Fin n → K}
    (hx : x ≠ 0) (hxi : ∀ j, IsIntegral ℤ (x j)) (hm : ∀ r, 0 < m r) {c : ℝ}
    (hc : ∀ r, Real.log (m r) ≤ c) (hI : ∀ w i, L (infinitePlaceInProof_42 w i) ⬝ᵥ x ≠ 0)
    (hT : ∀ v ∈ T, ∀ i, L (submoduleZMod_2 v i) ⬝ᵥ x ≠ 0) :
    infinitePlaceMult_3 (EvenAevalIdentityValuationData.infMatrix L' T infinitePlaceInProof_42 submoduleZMod_2) (fun v i => logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x))
        (fun (w : InfinitePlace K) i => Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x))) ≤
      Real.log (lhs L T infinitePlaceInProof_42 submoduleZMod_2 x) + n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Real.log (idealAbsNorm T) + n * Module.finrank ℚ K * c := by
  have hnI : ∀ w : InfinitePlace K, 0 < infiniteNorm w x := fun w => infiniteNormPos w hx
  have hAddBound_16 : ∀ v : FinitePlace K, 0 < finiteNorm v x := fun v => finiteNormPos v hx
  have hFiniteNormIdentity : ∀ v : FinitePlace K, finiteNorm v x ≤ 1 := fun v =>
    Real.iSup_le (fun j => oneBound_89 v (hxi j)) zero_le_one
  have hElim : ∀ r, L' r ⬝ᵥ x = (m r : K) * (L r ⬝ᵥ x) := by
    intro r
    simp only [dotProduct, hL', Finset.mul_sum, mul_assoc]
  have hMinpolyIdentity : ∀ r, (m r : K) ≠ 0 := fun r => by exact_mod_cast (hm r).ne'
  have finrankEqSubmodule : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x)) ≤
      (w.mult : ℝ) * ∑ i, (Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
        (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) := by
    intro w
    have h1 : ∑ i, Real.log (w (L' (infinitePlaceInProof_42 w i) ⬝ᵥ x)) ≤
        ∑ i, ((Real.log (w (L (infinitePlaceInProof_42 w i) ⬝ᵥ x)) - Real.log (infiniteNorm w x)) +
          (Real.log (infiniteNorm w x) + c)) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hm0 : (0 : ℝ) < m (infinitePlaceInProof_42 w i) := by exact_mod_cast hm _
      rw [hElim, map_mul, mIdentity_4,
        Real.log_mul hm0.ne' (InfinitePlace.pos_iff.mpr (hI w i)).ne']
      linarith [hc (infinitePlaceInProof_42 w i)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h1
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have idealSpan : ∀ v ∈ T, -∑ i, (logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v) ≤
      ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (idealAbsNorm_2 v) := by
    intro v hvImpl
    have h1 : ∀ i, -((logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v)) ≤
        (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (idealAbsNorm_2 v) := by
      intro i
      have hy : 0 < v (L (submoduleZMod_2 v i) ⬝ᵥ x) := FinitePlace.pos_iff.mpr (hT v hvImpl i)
      have hy' : 0 < v (L' (submoduleZMod_2 v i) ⬝ᵥ x) := by
        rw [hElim]
        exact FinitePlace.pos_iff.mpr (mul_ne_zero (hMinpolyIdentity _) (hT v hvImpl i))
      have hle : v (L' (submoduleZMod_2 v i) ⬝ᵥ x) ≤ v (L (submoduleZMod_2 v i) ⬝ᵥ x) := by
        rw [hElim, map_mul]
        exact mul_le_of_le_one_left (apply_nonneg v _)
          (oneBound_89 v (isIntegralInProof_35 _))
      have h2 := logBound_440 v (L' (submoduleZMod_2 v i) ⬝ᵥ x)
      have h3 := Real.log_le_log hy' hle
      have h4 := Real.log_nonpos (hAddBound_16 v).le (hFiniteNormIdentity v)
      linarith
    calc -∑ i, (logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v)
        = ∑ i, -((logInProof_38 v (L' (submoduleZMod_2 v i) ⬝ᵥ x) : ℝ) * Real.log (idealAbsNorm_2 v)) :=
          (Finset.sum_neg_distrib _).symm
      _ ≤ ∑ i, ((Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + Real.log (idealAbsNorm_2 v)) :=
          Finset.sum_le_sum fun i _ => h1 i
      _ = ∑ i, (Real.log (v (L (submoduleZMod_2 v i) ⬝ᵥ x)) - Real.log (finiteNorm v x)) + n * Real.log (idealAbsNorm_2 v) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
  have equivPerm := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) => finrankEqSubmodule w
  have mvPolynomialInProof_9 := Finset.sum_le_sum idealSpan
  rw [Finset.sum_add_distrib] at equivPerm mvPolynomialInProof_9
  rw [Finset.sum_neg_distrib] at mvPolynomialInProof_9
  have e1 : ∑ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
      n * ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (infiniteNorm w x) +
        n * Module.finrank ℚ K * c := by
    have e2 : ∀ w : InfinitePlace K, (w.mult : ℝ) * (n * (Real.log (infiniteNorm w x) + c)) =
        n * ((w.mult : ℝ) * Real.log (infiniteNorm w x)) + n * c * (w.mult : ℝ) := fun w => by ring
    rw [Finset.sum_congr rfl fun w _ => e2 w, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
    ring
  have e3Impl : ∑ v ∈ T, (n : ℝ) * Real.log (idealAbsNorm_2 v) = n * Real.log (idealAbsNorm T) := by
    have e5 : idealAbsNorm T = ∏ v ∈ T, idealAbsNorm_2 v := rfl
    rw [← Finset.mul_sum, e5,
      Real.log_prod fun v _ => (lt_of_lt_of_le two_pos (idealAbsNormLe v)).ne']
  have e4 := logEqInfinitePlace L T infinitePlaceInProof_42 submoduleZMod_2 hx hI hT
  simp only [infinitePlaceMult_3, EvenAevalIdentityValuationData.infMatrix]
  rw [e1] at equivPerm
  rw [e3Impl] at mvPolynomialInProof_9
  linarith

end ExplicitBounds.SubspaceTheorem
