module

public import P.ResidueConePoints.TransvectionCones.FinRangeReverse
public import P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.GaloisConjugateShifts.LtDefZModTheory

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction

def mulEqSubring (m q₁ : ℕ) (f : ZMod m) (q : Fin (q₁ / m)) : ZMod q₁ := ((f.val + m * (q : ℕ) : ℕ) : ZMod q₁)

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁]

theorem logBound_35 {S : ℝ} (X : Fin (r + 1) × ν → MixedSampleSpace → D → ZMod q₁) {T : MixedSampleSpace → Θ}
    (hU : IsUniformLocal (pairVariables (fun o x => X x o) T)) (hH : H (pairVariables (fun o x => X x o) T) ≤ S ^ 2) :
    Real.log (Fintype.card ((Fin (r + 1) × ν → D → ZMod q₁) × Θ)) ≤ S ^ 2 := by
  rw [← hU.H]
  exact hH

theorem zModLePow_12 {S : ℝ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (hpq : p ^ n ≤ q₁)
    (X : Fin (r + 1) × ν → MixedSampleSpace → D → ZMod q₁) {T : MixedSampleSpace → Θ}
    (hU : IsUniformLocal (pairVariables (fun o x => X x o) T)) (hH : H (pairVariables (fun o x => X x o) T) ≤ S ^ 2)
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    Real.log (Fintype.card ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n))) ≤ S ^ 2 := by
  have hX : IsUniformLocal fun o x => X x o := IsUniformLocal.computableGt hU
  have hHLeAdd : H (fun o x => X x o) ≤ S ^ 2 :=
    (logIdentityCardBoundLe hU.1 fun ω ω' h => congrArg Prod.fst h).trans hH
  rw [hX.H] at hHLeAdd
  refine le_trans (Real.log_le_log (by exact_mod_cast Fintype.card_pos) ?_) hHLeAdd
  have hR : Fintype.card (Λ → ZMod (p ^ n)) = Fintype.card (D → ZMod (p ^ n)) := (Fintype.card_congr R).symm
  have e1 : Fintype.card ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) =
      Fintype.card (Λ → ZMod (p ^ n)) ^ Fintype.card (Fin (r + 1) × ν) := by
    simp only [Fintype.card_fun, Fintype.card_prod]
    ring
  have e2 : Fintype.card (Fin (r + 1) × ν → D → ZMod q₁) =
      Fintype.card (D → ZMod q₁) ^ Fintype.card (Fin (r + 1) × ν) := by rw [Fintype.card_fun]
  have hle : Fintype.card (D → ZMod (p ^ n)) ≤ Fintype.card (D → ZMod q₁) := by
    simp only [Fintype.card_fun, ZMod.card]
    exact Nat.pow_le_pow_left hpq _
  rw [e1, e2, hR]
  exact_mod_cast Nat.pow_le_pow_left hle _

theorem powBoundInProof_540 {S : ℝ} (hS : 100 ≤ S) (hq₁ : (p : ℝ) ^ n * S ^ 80 ≤ q₁)
    (X : Fin (r + 1) × ν → MixedSampleSpace → D → ZMod q₁) {T : MixedSampleSpace → Θ} (hU : IsUniformLocal (pairVariables (fun o x => X x o) T))
    (hH : H (pairVariables (fun o x => X x o) T) ≤ S ^ 2) (F₀ : Fin (r + 1) × ν → MixedSampleSpace → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → MixedSampleSpace → D → Fin (q₁ / p ^ n))
    (hAevalEqDerivation : IsUniformLocal (pairVariables (pairVariables (fun o x => F₀ x o) fun o x => Q x o) T))
    (hX : ∀ x j, eventProbability (fun o => (((X x o j).val : ℕ) : ℤ) ≠
      (((F₀ x o j).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q x o j : ℕ) : ℤ)) ≤ ((p ^ n : ℕ) : ℝ) / q₁) :
    eventProbability (fun o => ∃ x j, X x o j ≠ mulEqSubring (p ^ n) q₁ (F₀ x o j) (Q x o j)) ≤ S ^ (-78 : ℝ) := by
  classical
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have hS0 : (0 : ℝ) < S := by linarith
  set P : (Fin (r + 1) × ν) × D → MixedSampleSpace → Prop := fun y o => (((X y.1 o y.2).val : ℕ) : ℤ) ≠
    (((F₀ y.1 o y.2).val : ℕ) : ℤ) + ((p ^ n : ℕ) : ℤ) * ((Q y.1 o y.2 : ℕ) : ℤ) with hP
  have hq0Impl : (0 : ℝ) < q₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q₁)
  set c : ℝ := ((p ^ n : ℕ) : ℝ) / q₁ with hc
  have hunion : ∀ s : Finset ((Fin (r + 1) × ν) × D), eventProbability (fun o => ∃ y ∈ s, P y o) ≤ s.card * c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [ENNRealIsDenseTheory.valueEqZero_28]
    | insert a s ha ih =>
      have h1 := ENNRealIsDenseTheory.addBound_10 (hX a.1 a.2) ih
      refine le_trans (ENNRealIsDenseTheory.measureRealMonoSubmoduleLe fun o ho => ?_) (h1.trans (le_of_eq ?_))
      · obtain ⟨y, hy, hAlgebraicNumbersDivisibility⟩ := ho
        rcases Finset.mem_insert.1 hy with rfl | hy'
        · exact Or.inl hAlgebraicNumbersDivisibility
        · exact Or.inr ⟨y, hy', hAlgebraicNumbersDivisibility⟩
      · rw [Finset.card_insert_of_notMem ha]
        push_cast
        ring
  have hsub := ENNRealIsDenseTheory.measureRealMonoSubmoduleLe (A := fun o => ∃ x j, X x o j ≠ mulEqSubring (p ^ n) q₁ (F₀ x o j) (Q x o j))
    (B := fun o => ∃ y ∈ (Finset.univ : Finset ((Fin (r + 1) × ν) × D)), P y o) fun o ho => by
      obtain ⟨x, j, h⟩ := ho
      refine ⟨(x, j), Finset.mem_univ _, fun he => h ?_⟩
      have hn : (X x o j).val = (F₀ x o j).val + p ^ n * (Q x o j : ℕ) := by exact_mod_cast he
      rw [mulEqSubring, ← hn, ZMod.natCast_zmod_val]
  refine (hsub.trans (hunion _)).trans ?_
  have hX' : IsUniformLocal fun o x => X x o := IsUniformLocal.computableGt hU
  have hHLeAdd : H (fun o x => X x o) ≤ S ^ 2 :=
    (logIdentityCardBoundLe hU.1 fun ω ω' h => congrArg Prod.fst h).trans hH
  rw [hX'.H] at hHLeAdd
  have hFilterIdentity_3 : (Fintype.card (Fin (r + 1) × ν → D → ZMod q₁) : ℝ) =
      (q₁ : ℝ) ^ (Fintype.card (Fin (r + 1) × ν) * Fintype.card D) := by
    rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, ← pow_mul]
    push_cast
    ring_nf
  rw [hFilterIdentity_3, Real.log_pow] at hHLeAdd
  have hExpIdentity_33 : S ^ 80 ≤ (q₁ : ℝ) := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
    have : (0 : ℝ) ≤ S ^ 80 := by positivity
    nlinarith
  have logInProof_150 : (1 : ℝ) ≤ Real.log q₁ := by
    rw [Real.le_log_iff_exp_le hq0Impl]
    have he : Real.exp 1 ≤ 3 := by
      have := Real.exp_one_lt_d9
      linarith
    have : (3 : ℝ) ≤ S ^ 80 := by
      have : S ≤ S ^ 80 := by
        calc S = S ^ 1 := (pow_one S).symm
          _ ≤ S ^ 80 := pow_le_pow_right₀ hS1 (by norm_num)
      linarith
    linarith
  have hK : ((Fintype.card ((Fin (r + 1) × ν) × D) : ℕ) : ℝ) ≤ S ^ 2 := by
    rw [Fintype.card_prod]
    push_cast
    have h0 : (0 : ℝ) ≤ (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by positivity
    push_cast at hHLeAdd
    nlinarith
  have hcSImpl : c ≤ (S ^ 80)⁻¹ := by
    rw [hc, div_le_iff₀ hq0Impl]
    have h80 : (0 : ℝ) < S ^ 80 := by positivity
    rw [← div_eq_inv_mul, le_div_iff₀ h80]
    push_cast
    nlinarith
  have hDivPosIdentity_4 : S ^ (-78 : ℝ) = S ^ 2 * (S ^ 80)⁻¹ := by
    rw [show (-78 : ℝ) = 2 + (-80) by norm_num, Real.rpow_add hS0, Real.rpow_neg hS0.le]
    norm_num
  rw [Finset.card_univ, hDivPosIdentity_4]
  have hc0 : 0 ≤ c := by positivity
  exact mul_le_mul hK hcSImpl hc0 (by positivity)

end ArtinLSeries.GaloisConjugateShifts.LtDefZModTheory
