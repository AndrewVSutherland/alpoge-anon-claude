import Mathlib
import P.EllipticTranscendence.MultiplicityEstimates.GeneralPosition
import P.EllipticTranscendence.IsogenyEstimates.Trunc

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

open Finset IsogenyEstimates.TranscendenceMethod.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def mulPosIffOfPosLeft_2 (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem powEqToLinearMap (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem addIdentity_1075 (D : Derivation ℂ B B) (k : ℕ) (a b : B) : mulPosIffOfPosLeft_2 D k (a + b) = mulPosIffOfPosLeft_2 D k a + mulPosIffOfPosLeft_2 D k b := by
  simp [mulPosIffOfPosLeft_2, map_add, smul_add]

theorem sumIdentity_503 {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    mulPosIffOfPosLeft_2 D k (∑ i ∈ s, f i) = ∑ i ∈ s, mulPosIffOfPosLeft_2 D k (f i) := by
  simp [mulPosIffOfPosLeft_2, map_sum, smul_sum]

theorem mapSmulSmulCommEq (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : mulPosIffOfPosLeft_2 D k (c • b) = c • mulPosIffOfPosLeft_2 D k b := by
  simp [mulPosIffOfPosLeft_2, map_smul, smul_comm c]

theorem factorialIdentity_34 (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := IsogenyEstimates.G.MaxSynthPendingDepthMapTheory.factorialIdentity_12 (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem mulEqAntidiagonal_2 (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    mulPosIffOfPosLeft_2 D k (a * b) = ∑ ijImpl ∈ antidiagonal k, mulPosIffOfPosLeft_2 D ijImpl.1 a * mulPosIffOfPosLeft_2 D ijImpl.2 b := by
  unfold mulPosIffOfPosLeft_2
  rw [← powEqToLinearMap, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    IsogenyEstimates.G.MaxSynthPendingDepthMapTheory.powEqAntidiagonal_2, smul_sum]
  refine sum_congr rfl fun ijImpl hij => ?_
  obtain ⟨i, j⟩ := ijImpl
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← powEqToLinearMap, ← powEqToLinearMap, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    factorialIdentity_34]
  rfl

def factorialInProof_153 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • finRangeFoldr δ μ b

theorem bIdentity_37 (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : finRangeFoldr δ μ b = b := rfl

theorem succIdentity_8 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    finRangeFoldr δ μ b = (⇑(δ 0))^[μ 0] (finRangeFoldr (fun j => δ j.succ) μ.tail b) := by
  unfold finRangeFoldr
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem factorialIdentity_27 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    factorialInProof_153 δ μ b = mulPosIffOfPosLeft_2 (δ 0) (μ 0) (factorialInProof_153 (fun j => δ j.succ) μ.tail b) := by
  unfold factorialInProof_153 mulPosIffOfPosLeft_2
  rw [succIdentity_8, powEqToLinearMap, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem factorialIdentity_18 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    factorialInProof_153 δ μ (a + b) = factorialInProof_153 δ μ a + factorialInProof_153 δ μ b := by
  induction n with
  | zero => simp [factorialInProof_153, bIdentity_37, smul_add]
  | succ n ih => rw [factorialIdentity_27, factorialIdentity_27, factorialIdentity_27, ih, addIdentity_1075]

theorem factorialIdentity_6 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    factorialInProof_153 δ μ (c • b) = c • factorialInProof_153 δ μ b := by
  induction n with
  | zero => simp [factorialInProof_153, bIdentity_37]
  | succ n ih => rw [factorialIdentity_27, factorialIdentity_27, ih, mapSmulSmulCommEq]

theorem factorialIdentity_19 {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : factorialInProof_153 δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, factorialInProof_153 δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := factorialIdentity_18 δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, factorialIdentity_18, ih]

theorem valueEqZero_1192 (D : Derivation ℂ B B) (k : ℕ) : mulPosIffOfPosLeft_2 D k (0 : B) = 0 := by
  simp [mulPosIffOfPosLeft_2]

theorem iterateSuccApplyDerivationEq (D : Derivation ℂ B B) (k : ℕ) : mulPosIffOfPosLeft_2 D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [mulPosIffOfPosLeft_2]
  · simp only [mulPosIffOfPosLeft_2, ← powEqToLinearMap, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [powEqToLinearMap, map_zero, smul_zero]
    simp

theorem factorialIdentity_17 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    factorialInProof_153 δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [factorialInProof_153, bIdentity_37, this]
  | succ n ih =>
    rw [factorialIdentity_27, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, iterateSuccApplyDerivationEq]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, valueEqZero_1192, if_neg this]

theorem finsuppIdentity_75 {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem tailIdentity_4 {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem factorialEqAntidiagonal {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    factorialInProof_153 δ μ (a * b) = ∑ p ∈ antidiagonal μ, factorialInProof_153 δ p.1 a * factorialInProof_153 δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [factorialInProof_153, bIdentity_37]
  | succ n ih =>
    rw [factorialIdentity_27, ih, sumIdentity_503]
    simp only [mulEqAntidiagonal_2]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← tailIdentity_4, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, finsuppIdentity_75, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [factorialIdentity_27, factorialIdentity_27]

theorem mulIdentity_1403 (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem factorialIdentity_8 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    mvPowerSeries_17 δ α b μ = α (factorialInProof_153 δ μ b) := by
  unfold mvPowerSeries_17 factorialInProof_153
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := mulIdentity_1403 α _ hP (finRangeFoldr δ μ b)
  push_cast at this
  rw [this]

theorem mvPowerSeriesEqFactorial {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (mvPowerSeries_17 δ α b) = α (factorialInProof_153 δ μ b) :=
  factorialIdentity_8 δ α b μ

def mvPowerSeries_20 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := mvPowerSeries_17 δ α
  map_one' := by
    ext μ
    rw [mvPowerSeriesEqFactorial, factorialIdentity_17, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [mvPowerSeriesEqFactorial, factorialEqAntidiagonal, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, mvPowerSeriesEqFactorial, mvPowerSeriesEqFactorial]
  map_zero' := by
    ext μ
    have h := factorialIdentity_18 δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [mvPowerSeriesEqFactorial, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, mvPowerSeriesEqFactorial, mvPowerSeriesEqFactorial, mvPowerSeriesEqFactorial, factorialIdentity_18, map_add]

end

end IsogenyEstimates.TranscendenceMethod.MaxSynthPendingDepthCodisjointIffTheory

namespace IsogenyEstimates.TranscendenceMethod.Z

theorem consTail : DerivationMvPowerSeriesCondition := by
  intro B _ _ n δ _ α
  exact ⟨MaxSynthPendingDepthCodisjointIffTheory.mvPowerSeries_20 δ α, fun _ => rfl⟩

end IsogenyEstimates.TranscendenceMethod.Z
