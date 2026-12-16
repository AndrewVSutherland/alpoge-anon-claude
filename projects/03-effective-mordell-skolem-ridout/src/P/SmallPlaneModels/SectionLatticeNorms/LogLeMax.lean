module
public import P.SmallPlaneModels.SectionLatticeNorms.ModularFormIdentity2
public import P.SmallPlaneModels.SectionLatticeNorms.RangeLagrangeLePow
public import P.SmallPlaneModels.SectionLatticeNorms.FrameLeLog
import all P.SmallPlaneModels.SectionLatticeNorms.FrameLeLog

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement
open Arithmetic.V.EffectiveForm
open scoped Polynomial.Bivariate

namespace Arithmetic.CurveReduction

private theorem powBoundInProof_1687 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b m n D B : ℕ} (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hnDImpl : n * D ≤ B) : factorialRangeLagrange m n D B ≤ G^[i + 25] b := by
  unfold factorialRangeLagrange
  have hn1 : n + 1 ≤ G^[i + 1] b := hG.succLeCastSucc hn
  have h2 : n.factorial ^ (n + 1) ≤ G^[i + 2] b := hG.derivIdealSheafIterate_pow_le (hG.factorialLeExp hn) hn1
  have hc : ⌈rangeLagrange B⌉₊ + 1 ≤ G^[i + 11] b := hG.succLeCastSucc (hG.lamBound_12 (rangeLagrangeLePow hG hB))
  have h3 : (m + 1) * (⌈rangeLagrange B⌉₊ + 1) * (n + 1) ≤ G^[i + 13] b :=
    hG.mulLeMax (hG.mulLeMax (hG.up (hG.succLeCastSucc hm) (by omega)) hc) (hG.up hn1 (by omega))
  have hsq : n ^ 2 ≤ G^[i + 1] b := by rw [sq]; exact hG.mulLeMax hn hn
  have h4 : n ^ 2 * 2 ^ n * (n * D + 1) + 1 ≤ G^[i + 4] b :=
    hG.succLeCastSucc (hG.mulLeMax (hG.mulLeMax hsq (hG.powLeExp hn)) (hG.up (hG.succLeCastSucc (hnDImpl.trans hB)) (by omega)))
  have h5 : (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1) ≤ G^[i + 5] b := hG.derivIdealSheafIterate_pow_le h4 (hG.up hn1 (by omega))
  exact hG.up (hG.mulLeMax (hG.up h2 (by omega)) (hG.mulLeMax h3 (hG.up h5 (by omega)))) (by omega)

theorem FrameFrameHeightOneSpectrumTrivData.logLeMax_4 {G : ℕ → ℕ} (hG : ValuationCondition G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {Φ : Type} [Finite Φ] {J : ℝ} {S : FrameFrameHeightOneSpectrumTrivData F K Φ} {E : Submodule F K}
    {k m n D B : ℕ} {u : Fin m → K} (hΦ : Nat.card Φ ≤ G^[i] b) (hm : m ≤ G^[i] b) (hn : n ≤ G^[i] b)
    (hB : B ≤ G^[i] b) (hd : finrank ℚ F ≤ G^[i] b) (hnDImpl : n * D ≤ B) (hE : S.SubmoduleDegreeLeFrameTrivData E k n D)
    (hu : LinearIndependent F u) (hspanImpl : Submodule.span F (Set.range u) = E)
    (htrImpl : ∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ j, (sizeMax F J).size
      (((S.frame c).aevalIdentityTrace (∏ a, (S.frame c).triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ M : ℕ, Real.log M ≤ (G^[i + 40] b : ℕ) * max 1 J ∧ SubmoduleInfinitePlacePosHPPData E (S.iffLinearIndependentSubmodule E k) (S.norm B k) M u := by
  classical
  have := Fintype.ofFinite Φ
  have hEMembership : ∀ a, u a ∈ E := fun a => hspanImpl ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, (sizeMax F J).size (P a r) ≤ G^[i + 5] b) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).modularFormInProof_2 k u (γ r) (I r) (∑ e, x e • u e) :=
    fun c => Frame.modularFormIdentity_6 hG hm (hE.degree_le c) hu (fun a => hE.isBounded c _ (hEMembership a)) (htrImpl c)
  choose γ I P hγ hP hx using hex
  have hpowImpl : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (u a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (u a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have hzeroImpl : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).aevalIdentityTrace ((S.frame c).triv k (u a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (hEMembership a)).pow (j + 1)).natDegreeLeD_2).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  have cardExpIdentity : Nat.card (Φ × Fin m × Fin n × Fin (n * D + 1)) ≤ G^[i + 4] b :=
    hG.cardBound_20 (hG.up hΦ (by omega)) (hG.cardBound_20 (hG.up (hG.cardLePow_4 hm) (by omega))
      (hG.cardBound_20 (hG.up (hG.cardLePow_4 hn) (by omega)) (hG.cardLePow_4 (hG.succLeCastSucc (hnDImpl.trans hB)))))
  have hCardEqBy_43 : Nat.card (Φ × Fin m × Fin m) ≤ G^[i + 5] b :=
    hG.up (hG.cardBound_20 (hG.up hΦ (by omega)) (hG.cardBound_20 (hG.cardLePow_4 hm) (hG.cardLePow_4 hm))) (by omega)
  obtain ⟨N₁, hN₁, hLogIdentity_24, hval₁, hLogPos_3⟩ := logPos_29 (i := i + 4) hG
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).aevalIdentityTrace ((S.frame q.1).triv k (u q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2)
    (hG.up hd (by omega)) cardExpIdentity fun q => by
    have := htrImpl q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rw [hpowImpl] at this
    exact hG.up this (by omega)
  obtain ⟨N₂, hN₂, hLogLePow_20, hval₂, hLogPos_2⟩ := logPos_29 (i := i + 5) hG
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (hG.up hd (by omega)) hCardEqBy_43 fun q => hP q.1 q.2.1 q.2.2
  refine ⟨factorialRangeLagrange m n D B * N₁ ^ (n + 1) * N₂, ?_, normInProof hnDImpl hE hu hspanImpl hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => hLogPos_2 v (c, a, r)⟩
  · have hT : G^[i + 25] b + (n + 1) * G^[i + 4 + 5] b + G^[i + 5 + 5] b ≤ G^[i + 40] b :=
      hG.up (hG.add_memInProof (hG.add_memInProof le_rfl (hG.up (hG.mulLeMax (hG.up (hG.succLeCastSucc hn) (by omega)) le_rfl) (by omega)))
        (hG.up le_rfl (by omega))) (by omega)
    have hT' : ((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ) ≤
        (G^[i + 40] b : ℕ) := by exact_mod_cast hT
    have hL : (1 : ℝ) ≤ max 1 J := le_max_left _ _
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < factorialRangeLagrange m n D B := by
      exact_mod_cast (show 0 < factorialRangeLagrange m n D B by unfold factorialRangeLagrange; positivity)
    have hsfImpl : Real.log (factorialRangeLagrange m n D B) ≤ (G^[i + 25] b : ℕ) * max 1 J :=
      ((Real.log_le_self hs.le).trans (by exact_mod_cast powBoundInProof_1687 hG hm hn hB hnDImpl)).trans
        (le_mul_of_one_le_right (by positivity) hL)
    have h1 := mul_le_mul_of_nonneg_left hLogIdentity_24 (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    calc _ ≤ (G^[i + 25] b : ℕ) * max 1 J + (n + 1) * ((G^[i + 4 + 5] b : ℕ) * max 1 J) +
          (G^[i + 5 + 5] b : ℕ) * max 1 J := add_le_add (add_le_add hsfImpl h1) hLogLePow_20
      _ = (((G^[i + 25] b : ℕ) : ℝ) + (n + 1) * (G^[i + 4 + 5] b : ℕ) + (G^[i + 5 + 5] b : ℕ)) * max 1 J := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hT' (by linarith)
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [hzeroImpl c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact hLogPos_3 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [hzeroImpl c a j i hj (by omega), map_zero]; positivity

end Arithmetic.CurveReduction
