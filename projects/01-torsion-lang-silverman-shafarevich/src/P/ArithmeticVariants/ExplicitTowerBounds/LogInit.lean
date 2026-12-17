import P.ArithmeticVariants.ExplicitTowerBounds.TowerConditionTowerCondition

noncomputable section
namespace Arithmetic.PointsImpl
open Arithmetic.V Arithmetic.V.GrowthSteps Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.UniformVojtaSteps
open MvPolynomial AbcStatement Height Arithmetic.V.EffectiveForm Arithmetic.V.GrowthSteps
open Fintype (card)
open Arithmetic.RelativeForm (EtalePointTangentFrames DerivationPderivCondition heightImpl)
variable {F : Type} [Field F]

namespace VariantsCondition

theorem exceptionalInProof {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : Exceptional e t)
    (he : e ≤ e') : Exceptional e' t := by
  obtain ⟨P, hP, ⟨hdegImpl, hsum⟩, logHeightLeFinrank⟩ := h
  exact ⟨P, hP, ⟨hdegImpl.trans he, hsum.trans (Nat.pow_le_pow_right (by norm_num) he)⟩, logHeightLeFinrank⟩

theorem oneLeHeight [NumberField F] {γ : Type} [Fintype γ] (c₀ : γ → F) : 1 ≤ heightImpl c₀ := by
  have : 0 ≤ ∑ k, ht (c₀ k) :=
    Finset.sum_nonneg fun k _ => div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  simp only [heightImpl]
  linarith

theorem addBound_585 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : a + b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by positivity) _) (hG.2 b)

theorem monotoneGtPow {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (g : ℕ) {i j : ℕ} (h : i ≤ j) :
    G^[i] g ≤ G^[j] g := by
  refine (monotone_nat_of_le_succ (f := fun n => G^[n] g) fun n => ?_) h
  have := addBound_585 hG (G^[n] g)
  simp only [Function.iterate_succ_apply']
  omega

end VariantsCondition

open VariantsCondition in
theorem logInit : VariantsCondition := by
  intro logInProof init insertDistinct_2 a G hcastInProof step hiso F _ _ σ _ _ r K k δ l y g ρ x v hr hk hK hρ hy hl ha hx
    hvImpl hH hSphereMembership
  set H := ∑ i, ht (x i)
  set M := G^[3 * K + 3] g
  set η := logFinrank M F
  have hOneBound_26 : 1 ≤ η := ((logInProof F).2 M).1
  have hKLeL : K + 1 ≤ l := by
    have h1 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : 1 ≤ 100 * k := by omega
    have h3 : 1 ≤ y + K + 1 := by omega
    calc K + 1 ≤ (K + 1) ^ 2 := h1
      _ = 1 * (K + 1) ^ 2 * 1 := by ring
      _ ≤ 100 * k * (K + 1) ^ 2 * (y + K + 1) := by gcongr
      _ ≤ l := hl
  have hla : l + 1 < a := lt_of_lt_of_le (Nat.lt_two_pow_self) ha
  have haK : card σ + r ≤ a := by omega
  have hcard : card σ < K := by omega
  have hPowEqPowLePowLeft_9 : 10 ≤ M := by
    have h1 := addBound_585 hcastInProof g
    have h2 : G^[1] g ≤ M := monotoneGtPow hcastInProof g (by omega)
    simp only [Function.iterate_one] at h2
    have h8Impl : 2 ^ 3 ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨B, Q, hB0, hMBound_8, logHeightLeNum⟩ := insertDistinct_2 M K hPowEqPowLePowLeft_9
  have hM0Impl : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hToRealEqENNReal_2 : ∀ j ≤ K, 0 < B j := fun j hj => hM0Impl.trans (hMBound_8 j hj)
  have hAddEqMulLeMulOfNonnegRight_6 : B 0 * (1 + η) ≤ H := (mul_le_mul_of_nonneg_right hB0 (by linarith)).trans (by exact_mod_cast hH)
  have hH0 : 0 ≤ H := (mul_pos (hToRealEqENNReal_2 0 (Nat.zero_le _)) (by linarith)).le.trans hAddEqMulLeMulOfNonnegRight_6
  have hnone : ∀ j ≤ K, ∀ (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F) A, 𝓛.CardNatAbsCondition (G^[3 * j] g) →
      EtalePointTangentFrames 𝓛 c₀ x (Matrix.of v) A → 𝓛.s = 0 →
      heightImpl c₀ ≤ H / B j → False := by
    intro j hj 𝓛 c₀ A hS hA hs hFinrankIdentity
    have h1 := hiso F σ r _ 𝓛 c₀ x _ A haK hS hA hs
    have hDetEqBy : (G (G^[3 * j] g) : ℝ) ≤ M := by
      have : G (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_succ_apply' G]
        exact monotoneGtPow hcastInProof g (by omega)
      exact_mod_cast this
    have hBj := hToRealEqENNReal_2 j hj
    have h2 : heightImpl c₀ * B j ≤ H := (le_div_iff₀ hBj).1 hFinrankIdentity
    have h3 := oneLeHeight c₀
    have h4 : (M : ℝ) * heightImpl c₀ < B j * heightImpl c₀ := mul_lt_mul_of_pos_right (hMBound_8 j hj) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hDetEqBy (by linarith : (0 : ℝ) ≤ heightImpl c₀)]
  have hmainImpl : ∀ j ≤ card σ, Exceptional (2 ^ M) (x ∘ .inl) ∨ ∃ (𝓛 : IsAlgClosedCharZeroCondition_2 σ r) (c₀ : 𝓛.γ → F)
      (A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F), 𝓛.CardNatAbsCondition (G^[3 * j] g) ∧ EtalePointTangentFrames 𝓛 c₀ x (Matrix.of v) A ∧
      𝓛.s + j ≤ card σ ∧ (∀ i, 𝓛.ρ i = rename .inr (ρ i)) ∧ heightImpl c₀ + η ≤ H / B j := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨𝓛, c₀, A, hS, hA, hs, hh, hLamBound_4⟩ := init F σ r g ρ x v (fun i => (hρ i).2) hx hvImpl
      refine Or.inr ⟨𝓛, c₀, A, by simpa using hS, hA, by omega, hLamBound_4, ?_⟩
      rw [hh, le_div_iff₀ (hToRealEqENNReal_2 0 (Nat.zero_le _)), mul_comm]
      exact hAddEqMulLeMulOfNonnegRight_6
    | succ j ih =>
      intro hj
      rcases ih (by omega) with hE | ⟨𝓛, c₀, A, hS, hA, hs, hLamBound_4, hFinrankIdentity⟩
      · exact Or.inl hE
      have hJLeK : j < K := by omega
      rcases Nat.eq_zero_or_pos 𝓛.s with hs0 | hs0
      · exact (hnone j hJLeK.le 𝓛 c₀ A hS hA hs0 (by linarith)).elim
      have liftInProof_38 : G (G (G^[3 * j] g)) ≤ M := by
        have e : G^[3 * j + 1 + 1] g = G (G (G^[3 * j] g)) := by
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        rw [← e]
        exact monotoneGtPow hcastInProof g (by omega)
      have hG1Impl : G (G^[3 * j] g) ≤ M := le_trans (by have := addBound_585 hcastInProof (G (G^[3 * j] g)); omega) liftInProof_38
      have hG3 : G^[3] (G^[3 * j] g) ≤ M := by
        rw [← Function.iterate_add_apply]
        exact monotoneGtPow hcastInProof g (by omega)
      have hh1Impl := oneLeHeight c₀
      have hBj := hToRealEqENNReal_2 j hJLeK.le
      have hQ : (0 : ℝ) < (Q j : ℝ) + 1 := by positivity
      have hbase : ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (heightImpl c₀ + η) ≤ H := by
        calc ((Q j : ℝ) + 2) ^ G (G (G^[3 * j] g)) * (1 + 2 ^ G (G^[3 * j] g)) * (heightImpl c₀ + η)
            ≤ ((Q j : ℝ) + 2) ^ M * (1 + 2 ^ M) * (heightImpl c₀ + η) := by
              gcongr
              · linarith [(Nat.cast_nonneg (Q j) : (0 : ℝ) ≤ Q j)]
              · norm_num
          _ ≤ B j * (heightImpl c₀ + η) := mul_le_mul_of_nonneg_right (logHeightLeNum j hJLeK).1 (by linarith)
          _ ≤ H := by rw [mul_comm]; exact (le_div_iff₀ hBj).1 hFinrankIdentity
      rcases step F σ r K k δ l y (G^[3 * j] g) (Q j) 𝓛 c₀ x (Matrix.of v) A H η hr hs0
          hk hK (fun i => ⟨ρ i, hLamBound_4 i, (hρ i).1⟩) hy hl ha hS hA rfl hSphereMembership (((logInProof F).2 _).2.2 _ liftInProof_38) hbase with
        hE | ⟨renameInProof_8, c', A', hS', hA', hs', hSHA, hAbsNormEqZeroIff⟩
      · exact Or.inl (exceptionalInProof hE (Nat.pow_le_pow_right (by norm_num) hG1Impl))
      refine Or.inr ⟨renameInProof_8, c', A', ?_, hA', by omega, fun i => hSHA i _ (hLamBound_4 i), ?_⟩
      · rw [show 3 * (j + 1) = 3 + 3 * j by ring, Function.iterate_add_apply]
        exact hS'
      have hN : ((G^[3] (G^[3 * j] g) : ℕ) : ℝ) ≤ M := by exact_mod_cast hG3
      have hOneBound_24 : (2 : ℝ) ^ G (G^[3 * j] g) * (heightImpl c₀ + η) ≤ 2 ^ M * (H / B j) :=
        mul_le_mul (pow_le_pow_right₀ one_le_two hG1Impl) hFinrankIdentity (by linarith) (by positivity)
      have hmax : max ((2 : ℝ) ^ G (G^[3 * j] g) * (heightImpl c₀ + η)) (H / ((Q j : ℝ) + 1)) ≤
          2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1) :=
        max_le (le_add_of_le_of_nonneg hOneBound_24 (div_nonneg hH0 hQ.le))
          (le_add_of_nonneg_left (by positivity))
      have hMaxEqDivNonneg : 0 ≤ max ((2 : ℝ) ^ G (G^[3 * j] g) * (heightImpl c₀ + η)) (H / ((Q j : ℝ) + 1)) :=
        le_max_of_le_right (div_nonneg hH0 hQ.le)
      calc heightImpl c' + η ≤ heightImpl c₀ + η + (G^[3] (G^[3 * j] g) : ℕ) *
            max (2 ^ G (G^[3 * j] g) * (heightImpl c₀ + η)) (H / ((Q j : ℝ) + 1)) := by linarith
        _ ≤ H / B j + (M : ℝ) * (2 ^ M * (H / B j) + H / ((Q j : ℝ) + 1)) :=
          add_le_add hFinrankIdentity (mul_le_mul hN hmax hMaxEqDivNonneg hM0Impl.le)
        _ = H * ((1 + M * 2 ^ M) / B j + M / ((Q j : ℝ) + 1)) := by ring
        _ ≤ H * (1 / B (j + 1)) := mul_le_mul_of_nonneg_left (logHeightLeNum j hJLeK).2 hH0
        _ = H / B (j + 1) := by ring
  rcases hmainImpl (card σ) le_rfl with hE | ⟨𝓛, c₀, A, hS, hA, hs, -, hFinrankIdentity⟩
  · exact hE
  · exact (hnone (card σ) hcard.le 𝓛 c₀ A hS hA (by omega) (by linarith)).elim

end Arithmetic.PointsImpl
