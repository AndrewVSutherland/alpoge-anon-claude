module
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.IntegerStep
public import P.Framework.SubmoduleSystems.FiniteMassSystems.LowStepFtopData
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt

@[expose] public section

open Filter Topology
open scoped BigOperators NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
open BinaryForms FiniteMassSubmoduleSystem RadialMetricAction
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem distIdentity_152 (x : M.F) : dist (x.shift 1) x = √M.mass := by
  have h := integrableOnEqIoi (x.shift 1) x
  rw [← matrixEqPow, ← matrixEqPow, L2Filtration.matrixIdentity_33, L2Filtration.matrixIdentity_26, L2Filtration.matrixIdentity_33,
      L2Filtration.natAbsEqAdd] at h
  rw [← Real.sqrt_sq dist_nonneg, h, FiniteMassSubmoduleSystem.matrixEqRange]
  congr 1
  ring

theorem distLeAdd_19 (z : M.F) : ∀ᶠ R : ℕ in atTop, dist (roundedTruncation R z) z ≤ √M.mass + 1 := by
  filter_upwards [(L2Filtration.tendstoGtDist_2 z).eventually (gt_mem_nhds one_pos)] with R hR
  have h₁ : dist (roundedTruncation R z) (z.truncate R) ≤ √M.mass := by
    rw [roundedTruncation, dist_comm]
    exact (L2Filtration.distLeMul one_pos (z.truncate R)).trans_eq (one_mul _)
  linarith [dist_triangle (roundedTruncation R z) (z.truncate R) z, dist_comm z (z.truncate R)]

theorem powLeAdd_17 {x y z : M.F} {c : ℝ} (hx : dist x z ≤ c) (hy : dist y z ≤ 3 * c) :
    (radius x ^ 2 - radius y ^ 2) / 2 ≤ 4 * c * (radius z + 2 * c) := by
  have hc : 0 ≤ c := dist_nonneg.trans hx
  have h0 : ∀ w : M.F, 0 ≤ radius w := fun w => dist_nonneg
  have hx' : radius x ≤ radius z + c := by unfold radius; linarith [dist_triangle x z 0]
  have hy' : radius z - 3 * c ≤ radius y := by unfold radius; linarith [dist_triangle z y 0, dist_comm y z]
  have hsq := pow_le_pow_left₀ (h0 x) hx' 2
  rcases le_or_gt (radius z) (3 * c) with h | h
  · nlinarith [h0 z, sq_nonneg (radius y), mul_nonneg (h0 z) (sub_nonneg.2 h)]
  · nlinarith [h0 z, pow_le_pow_left₀ (by linarith) hy' 2]

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData M)

theorem stepBoundInProof_37 {θ : ℝ} (hθ : 0 ≤ θ) (H : ℤ) :
    rank (S.G.oneLeFinrank H ⊓ S.idealMvPolynomial_2 θ H) ≤ rank (S.L₀.step (H * S.h)) - rank (S.L₀.step (H * S.h + θ)) := by
  rw [S.ge, idealMvPolynomial_2]
  have hBA : S.L₀.step (H * S.h + θ) ≤ S.L₀.step (H * S.h) := S.L₀.anti (by linarith)
  have h0 : S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ)) ⊓ S.L₀.step (H * S.h + θ) = ⊥ :=
    eq_bot_iff.2
        ((inf_le_inf_right _ inf_le_right).trans
        (by rw [inf_comm]; exact (S.compl _).inf_eq_bot.le))
  have hm := rank_sup_add_rank_inf (S.L₀.step (H * S.h) ⊓ S.L'.step (-(H * S.h + θ))) (S.L₀.step (H * S.h + θ))
  rw [h0, FiniteMassSubmoduleSystem.rank_bot] at hm
  linarith [strictMono_rank.monotone (sup_le inf_le_left hBA : _ ⊓ S.L'.step (-(H * S.h + θ)) ⊔ _ ≤ _)]

theorem notInPrimeBound_2 (hh : 0 < S.h) (ha : ∀ a, S.L₀.rankMeasure {a} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ᶠ θ in 𝓝 (0 : ℝ), 0 ≤ θ → rank (notInPrime S.G (S.idealMvPolynomial_2 θ) N) ≤ ε := by
  have hPowEqMinLeRight : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨n, hn₀, hn'⟩ := (((L2Filtration.tendstoGtStep_6 S.L₀).eventually (gt_mem_nhds hPowEqMinLeRight)).and
    ((L2Filtration.tendstoGtStep_6 S.L').eventually (gt_mem_nhds hPowEqMinLeRight))).exists
  obtain ⟨N, hN⟩ := exists_nat_ge ((n : ℝ) / S.h)
  have hHDvdAlgebraMap : (n : ℝ) ≤ N * S.h := by rwa [div_le_iff₀ hh] at hN
  refine ⟨N, ?_⟩
  let f : ℝ → ℝ := fun θ =>
    ∑ i ∈ Finset.Ico (-(N : ℤ)) N, (rank (S.L₀.step (i * S.h)) - rank (S.L₀.step (i * S.h + θ)))
  have hf : Tendsto f (𝓝 0) (𝓝 0) := by
    have : Tendsto f (𝓝 0) (𝓝 (∑ i ∈ Finset.Ico (-(N : ℤ)) N,
        (rank (S.L₀.step (i * S.h)) - rank (S.L₀.step (i * S.h + 0))))) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.sub ?_
      have hθ : Tendsto (fun θ : ℝ => (i : ℝ) * S.h + θ) (𝓝 0) (𝓝 ((i : ℝ) * S.h)) := by
        simpa using (continuous_id.const_add ((i : ℝ) * S.h)).tendsto (0 : ℝ)
      rw [add_zero]
      exact (L2Filtration.continuousAtGtStep S.L₀ (ha (i * S.h))).tendsto.comp hθ
    simpa using this
  filter_upwards [hf.eventually (gt_mem_nhds hPowEqMinLeRight)] with θ hθ hθ₀
  have hsum : ∑ i ∈ Finset.Ico (-(N : ℤ)) N, rank (S.G.oneLeFinrank i ⊓ S.idealMvPolynomial_2 θ i) ≤ f θ :=
    Finset.sum_le_sum fun i _ => S.stepBoundInProof_37 hθ₀ i
  have h₁ : rank (S.G.oneLeFinrank N) ≤ rank (S.L₀.step n) := by
    rw [S.ge]; exact strictMono_rank.monotone (S.L₀.anti (by push_cast; linarith))
  have h₂ : rank (S.G.valuationStrictBound_2 (-N)) ≤ rank (S.L'.step n) := by
    rw [S.lt]; exact strictMono_rank.monotone (S.L'.anti (by push_cast; linarith))
  change rank (S.L₀.step n) < ε / 3 at hn₀
  change rank (S.L'.step n) < ε / 3 at hn'
  linarith [notInPrimeLeIco S.G (idealMvPolynomial_2 := S.idealMvPolynomial_2 θ) (T := N)]

variable [Infinite K]

def DistCondition (v : K × K) (Λ : ℝ≥0) : Prop := ∀ T : ComplIsComplStepRevData M, dist (T.valuationLePow_3.saturatedFiltration.fiber v) (Λ • S.L₁) ≤
  dist T.x₀ (Λ • S.L₀) + dist T.x₁ (Λ • S.L₁) + dist T.x' (Λ • S.L')

theorem labLeMul (v : K × K) : ∃ E : ℝ, ∀ (Λ : ℝ≥0) (hΛ : Λ ≠ 0), 1 ≤ Λ → S.DistCondition v Λ → ∀ᶠ R in atTop,
    (radius (S.lab hΛ R).x₁ ^ 2 - radius ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) ^ 2) / 2 ≤ E * Λ := by
  have hm : 0 ≤ √M.mass := Real.sqrt_nonneg _
  refine ⟨4 * (2 * √M.mass + 1) * (radius S.L₁ + 2 * (2 * √M.mass + 1)), fun Λ hΛ cardInProof_133 hfix => ?_⟩
  filter_upwards [distLeAdd_19 (Λ • S.L₀), distLeAdd_19 (Λ • S.L₁),
    distLeAdd_19 ((Λ • S.L').shift 1)] with R h₀ h₁ h'
  have hf := hfix (S.lab hΛ R)
  have e₀ : (S.lab hΛ R).x₀ = roundedTruncation R (Λ • S.L₀) := rfl
  have e₁ : (S.lab hΛ R).x₁ = roundedTruncation R (Λ • S.L₁) := rfl
  have e' : (S.lab hΛ R).x' = roundedTruncation R ((Λ • S.L').shift 1) := rfl
  rw [e₀, e₁, e'] at hf
  have ht := dist_triangle (roundedTruncation R ((Λ • S.L').shift 1)) ((Λ • S.L').shift 1) (Λ • S.L')
  have ha := distIdentity_152 (Λ • S.L')
  have hx : dist (S.lab hΛ R).x₁ (Λ • S.L₁) ≤ 2 * √M.mass + 1 := by rw [e₁]; linarith
  have hy : dist ((S.lab hΛ R).valuationLePow_3.saturatedFiltration.fiber v) (Λ • S.L₁) ≤ 3 * (2 * √M.mass + 1) := by linarith
  have hValueNonneg_27 : (1 : ℝ) ≤ Λ := by exact_mod_cast cardInProof_133
  refine (powLeAdd_17 hx hy).trans ?_
  rw [valuationIdentity_3]
  nlinarith
      [mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) (sq_nonneg (2 * √M.mass + 1))) (sub_nonneg.2 hValueNonneg_27),
    (dist_nonneg : 0 ≤ radius S.L₁)]

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem relLeNotInPrime {j : ℕ} (hh : S.h = 1 / p ^ j) {v : K × K} (hvImpl : v ≠ 0) (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e))
    (n a : ℕ) (β : ℝ) (N : ℤ) :
    RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤ rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N) := by
  have hp : p.Prime := Fact.out
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
  obtain ⟨E, hE⟩ := S.labLeMul v
  obtain ⟨J, hJImpl⟩ : ∃ J, n < p ^ J := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  have key : ∀ m : ℕ, RealValuedLattice.rel ((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub
      Unit)
      (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) ≤
        rank (notInPrime S.G (S.idealMvPolynomial_2 (1 / p ^ (j + a))) N) + max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by
    intro m
    have hΛ : (p : ℝ≥0) ^ (j + a + m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hE _ hΛ (one_le_pow₀
        (by exact_mod_cast hp.one_lt.le)) (hfix _))
    set k := R₀ + N.natAbs + (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^
        (a + m) * n
      with hk
    have hValueEqZero_15 : k ≤ p ^ (a + m) * (p ^ J * k) :=
      (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos)).trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
    have hQ : ((p ^ (a + m) : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * S.h := by
      rw [hh]
      push_cast
      field_simp
      ring
    have hW : ((p ^ m : ℕ) : ℝ) = (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * (1 / p ^ (j + a)) := by
      push_cast
      field_simp
      ring
    have hN : ((p ^ (a + m) : ℕ) : ℤ) * N ≤ ((p ^ (a + m) * (p ^ J * k) : ℕ) : ℤ) := by
      have : N.natAbs ≤ p ^ J * k :=
        (by omega : N.natAbs ≤ k).trans (Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ hp.pos))
      rw [Nat.cast_mul (p ^ (a + m))]
      exact mul_le_mul_of_nonneg_left (Int.le_natAbs.trans (by exact_mod_cast this)) (by positivity)
    have hβ : (⌊(((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) * β⌋).natAbs + 2 * p ^ m + p ^ (a + m) * n ≤
        p ^ (a + m) * (p ^ J * k) := by omega
    have hrel := S.relLeLab p hΛ hQ hW (pow_pos hp.pos m) (Nat.pow_le_pow_right hp.pos
        (by omega)) hJImpl rfl hN
      (by rw [Int.abs_eq_natAbs]; exact_mod_cast hβ) hvImpl
    have residueEqZero_2 := hR₀ (p ^ (a + m) * (p ^ J * k)) (by omega)
    have h₂ : E * (((p : ℝ≥0) ^ (j + a + m) : ℝ≥0) : ℝ) / ((p ^ m : ℕ) : ℝ) ^ 2 ≤
        max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m :=
      calc _ = E * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m := by push_cast; field_simp; ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    linarith [div_le_div_of_nonneg_right residueEqZero_2 (by positivity : (0 : ℝ) ≤ ((p ^ m : ℕ) : ℝ) ^ 2)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (max E 0 * (p : ℝ) ^ (j + a) / ε)
  have hpmImpl : (m : ℝ) < (p : ℝ) ^ m := by exact_mod_cast Nat.lt_pow_self hp.one_lt
  have hle : max E 0 * (p : ℝ) ^ (j + a) / (p : ℝ) ^ m ≤ ε := by
    rw [div_le_iff₀ (pow_pos hp₀ m)]
    rw [div_lt_iff₀ hε] at hm
    nlinarith [mul_lt_mul_of_pos_left hpmImpl hε]
  linarith [key m]

theorem stepBoundInProof_2 {j : ℕ} (hh : S.h = 1 / p ^ j) (ha : ∀ a, S.L₀.rankMeasure {a} = 0) {v : K × K} (hvImpl : v ≠ 0)
    (hfix : ∀ e, S.DistCondition v ((p : ℝ≥0) ^ e)) (n : ℕ) (β : ℝ) :
    (S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) ≤ S.L₁.step (β - n * S.h) := by
  have hp : p.Prime := Fact.out
  have hp₁ : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hExpPosIdentity_5 : ∀ a : ℕ, 0 < 1 / (p : ℝ) ^ (j + a) := fun a => one_div_pos.2
      (pow_pos (by linarith) _)
  have hh₀ : 0 < S.h := by simpa [hh] using hExpPosIdentity_5 0
  have hθ : Tendsto (fun a : ℕ => 1 / (p : ℝ) ^ (j + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop_atTop_of_one_lt hp₁).comp (tendsto_atTop_mono (Nat.le_add_left · j) tendsto_id))
  refine RealValuedLattice.aLeB (le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨N, hN⟩ := S.notInPrimeBound_2 hh₀ ha (half_pos hε)
  have hleft : Tendsto (fun a : ℕ => β - n * S.h - 1 / (p : ℝ) ^ (j + a)) atTop
      (𝓝[<] (β - n * S.h)) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (tendsto_const_nhds (x := β - n * S.h)).sub hθ,
      Eventually.of_forall fun a => by simpa using hExpPosIdentity_5 a⟩
  have hvalImpl := (L2Filtration.tendstoGtStep S.L₁ _).comp hleft
  obtain ⟨a, ha₁, ha₂⟩ := ((hθ.eventually hN).and
    (hvalImpl.eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hε))))).exists
  have hStepStrictBound : rank (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) < rank (S.L₁.step (β - n * S.h)) + ε /
      2 := ha₂
  have hgeImpl : S.L₁.step (β - n * S.h) ≤ S.L₁.step (β - n * S.h - 1 / p ^ (j + a)) :=
    S.L₁.anti (by linarith [hExpPosIdentity_5 a])
  have hstepImpl : RealValuedLattice.rel (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h)) =
      rank (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) - rank (S.L₁.step (β - n * S.h)) := by
    rw [RealValuedLattice.relEqSub_2, sup_eq_left.2 hgeImpl]
    rfl
  have htriImpl := RealValuedLattice.relBound_2 (((S.L₁.step β).subInProof_3 (S.G.instMulIdentityCard (stabInProof_2 K (-1) (-1) n)) : M.Sub
      Unit))
    (S.L₁.step (β - n * S.h - 1 / p ^ (j + a))) (S.L₁.step (β - n * S.h))
  linarith [S.relLeNotInPrime p hh hvImpl hfix n a β N, ha₁ (hExpPosIdentity_5 a).le]

end SubringGenEvalCanData
end ArithmeticProofFramework.ResidueGeometry.SubAddChooseEqTheory
