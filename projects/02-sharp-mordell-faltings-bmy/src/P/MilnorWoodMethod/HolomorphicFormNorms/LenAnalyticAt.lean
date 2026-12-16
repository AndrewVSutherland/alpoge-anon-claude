import P.MilnorWoodMethod.HolomorphicFormNorms.MapMulAlgEquivEq
import P.MilnorWoodMethod.HolomorphicFormNorms.BirationalData

noncomputable section

namespace Arithmetic.MilnorWood.GenusImpl.MetricBallCondition

open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open NormalForms (TopIntSmulSubData)
open RootMonodromy (MonicNatDegreeCondition AnalyticAtSeparableCondition)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace lenAnalyticAt

theorem germDistinct (G : FieldCharCharZeroMeromorphicAtData) (k : ℤ) :
    G.ι ((G.s ^ k : G.Kˣ) : G.K) =
      ((fun t : ℂ => t ^ k : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
  have hnatImpl : ∀ m : ℕ, G.ι ((G.s ^ m : G.Kˣ) : G.K) =
      ((fun t : ℂ => t ^ m : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
    intro m
    have h1 : ((fun t : ℂ => t ^ m) : ℂ → ℂ) = (id : ℂ → ℂ) ^ m := by
      funext t; simp
    rw [Units.val_pow_eq_pow_val, map_pow, G.coord, h1, Filter.Germ.coe_pow]
  cases k with
  | ofNat m =>
    have := hnatImpl m
    simpa [zpow_natCast] using this
  | negSucc m =>
    have hx0 : ((G.s ^ (m + 1) : G.Kˣ) : G.K) ≠ 0 := Units.ne_zero _
    have hinv : ((G.s ^ (Int.negSucc m) : G.Kˣ) : G.K) =
        ((G.s ^ (m + 1) : G.Kˣ) : G.K)⁻¹ := by
      rw [zpow_negSucc, Units.val_inv_eq_inv_val]
    have hprodImpl : G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K) *
        ((fun t : ℂ => t ^ (Int.negSucc m) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 := by
      rw [hnatImpl, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t ≠ 0 := ht
      simp only [Pi.mul_apply, Pi.one_apply]
      rw [zpow_negSucc, mul_inv_cancel₀ (pow_ne_zero _ ht')]
    rw [hinv]
    calc G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K)⁻¹
        = G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K)⁻¹ * (G.ι ((G.s ^ (m + 1) : G.Kˣ) : G.K) *
          ((fun t : ℂ => t ^ (Int.negSucc m) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ)) := by
          rw [hprodImpl, mul_one]
      _ = _ := by rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hx0, map_one, one_mul]

theorem placeSucc {N : ℕ} (hN : 0 < N) {P : ℂ → Prop}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), P (t ^ N)) : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h ⊢
  obtain ⟨ε, hε, hSubMemIdentity⟩ := h
  refine ⟨ε ^ N, pow_pos hε N, fun s hs hs0 => ?_⟩
  obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq s hN
  have ht0Impl : t ≠ 0 := by
    rintro rfl
    exact hs0 (by simp [zero_pow hN.ne'])
  have hLtOfLeOfLtIdentity : dist t 0 < ε := by
    rw [dist_zero_right] at hs ⊢
    rw [norm_pow] at hs
    exact lt_of_pow_lt_pow_left₀ N hε.le hs
  exact hSubMemIdentity hLtOfLeOfLtIdentity ht0Impl

end lenAnalyticAt

theorem lenAnalyticAt : ArithmeticGenusCondition_12 := by
  intro logMax_19 G R X _ ρ σ N len ρ' w hN hA hex
  obtain ⟨-, -, hordImpl, -, -⟩ := logMax_19 G
  obtain ⟨analyticAtInProof, hAlgebraMapNeZero⟩ := hex
  obtain ⟨l1, -, hl1Impl⟩ := Finset.exists_max_image Finset.univ
    (fun l => G.O.valuation (ρ' (w l))) ⟨analyticAtInProof, Finset.mem_univ _⟩
  have ha1Impl : ρ' (w l1) ≠ 0 := by
    intro h
    have := hl1Impl analyticAtInProof (Finset.mem_univ _)
    rw [h, map_zero] at this
    exact hAlgebraMapNeZero ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
  obtain ⟨n, hn⟩ := hordImpl _ ha1Impl
  have hle : ∀ l, G.O.valuation (ρ' (w l)) ≤ G.O.valuation ((G.s ^ n : G.Kˣ) : G.K) :=
    fun l => hn ▸ hl1Impl l (Finset.mem_univ _)
  refine ⟨n, ⟨hle, l1, hn⟩, ?_⟩
  have hsn : G.O.valuation ((G.s ^ n : G.Kˣ) : G.K) *
      G.O.valuation ((G.s ^ (-n) : G.Kˣ) : G.K) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
      map_one]
  have hb : ∀ l, ρ' (w l) * ((G.s ^ (-n) : G.Kˣ) : G.K) ∈ G.O := by
    intro l
    rw [← ValuationSubring.valuation_le_one_iff, map_mul, ← hsn]
    exact mul_le_mul_left (hle l) _
  choose h hh hι using fun l => (G.mem _).1 (hb l)
  have hunit : IsUnit (⟨_, hb l1⟩ : G.O) := by
    rw [ValuationSubring.valuation_eq_one_iff]
    show G.O.valuation (ρ' (w l1) * ((G.s ^ (-n) : G.Kˣ) : G.K)) = 1
    rw [map_mul, hn, hsn]
  have h10Impl : h l1 0 ≠ 0 := by
    rw [← G.value ⟨_, hb l1⟩ (h l1) (hh l1) (hι l1)]
    exact (hunit.map G.ev).ne_zero
  have hallImpl : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ∀ l, ρ (σ (t ^ N)) (w l) = h l t * t ^ n := by
    refine Filter.eventually_all.2 fun l => ?_
    have : ((fun t : ℂ => ρ (σ (t ^ N)) (w l) : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) =
        ((h l * fun t : ℂ => t ^ n : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := by
      rw [Filter.Germ.coe_mul, ← hι l, ← lenAnalyticAt.germDistinct, ← map_mul, mul_assoc,
        ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, mul_one]
      exact (hA (w l)).symm
    exact Filter.Germ.coe_eq.1 this
  set H : ℂ → ℝ := fun t => ∑ l, ‖h l t‖ ^ 2 with hPInProof_3
  have hHc : ContinuousAt H 0 := by
    have := tendsto_finsetSum (Finset.univ : Finset (Fin len))
      (fun l _ => ((hh l).continuousAt.norm.pow 2 : ContinuousAt (fun t => ‖h l t‖ ^ 2) 0))
    exact this
  have hH0 : 0 < H 0 := by
    have h1 : ‖h l1 0‖ ^ 2 ≤ H 0 :=
      Finset.single_le_sum (f := fun l => ‖h l 0‖ ^ 2) (fun l _ => by positivity)
        (Finset.mem_univ l1)
    have h2 : 0 < ‖h l1 0‖ ^ 2 := by positivity
    linarith
  have logHeightLeFinrank := (hHc.log hH0.ne').eventually (Metric.ball_mem_nhds _ one_pos)
  have hpos := hHc.eventually (lt_mem_nhds hH0)
  have key : ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      |expBound ρ w (σ (t ^ N)) - n * Real.log (‖t‖ ^ 2)| ≤ |Real.log (H 0)| + 1 := by
    filter_upwards [hallImpl, self_mem_nhdsWithin, nhdsWithin_le_nhds logHeightLeFinrank,
      nhdsWithin_le_nhds hpos] with t ht ht0Impl hd hp
    have hSubtypeDistinct_3 : t ≠ 0 := ht0Impl
    have hnt : 0 < ‖t‖ ^ 2 := by positivity
    have hsum : Hyperbolic.detIdentity (fun l => ρ (σ (t ^ N)) (w l)) = (‖t‖ ^ 2) ^ n * H t := by
      simp only [Hyperbolic.detIdentity, ht, hPInProof_3, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [norm_mul, norm_zpow, mul_pow, mul_comm, ← zpow_natCast (‖t‖ ^ n) 2,
        ← zpow_natCast (‖t‖) 2, ← zpow_mul, ← zpow_mul, mul_comm n]
    have hw : expBound ρ w (σ (t ^ N)) = n * Real.log (‖t‖ ^ 2) + Real.log (H t) := by
      unfold expBound
      rw [hsum, Real.log_mul (zpow_pos hnt n).ne' hp.ne', Real.log_zpow]
    rw [hw, add_sub_cancel_left]
    have hd' : |Real.log (H t) - Real.log (H 0)| < 1 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hd
    have := abs_sub_abs_le_abs_sub (Real.log (H t)) (Real.log (H 0))
    linarith
  unfold LogCondition_2
  refine ⟨|Real.log (H 0)| + 1, lenAnalyticAt.placeSucc hN ?_⟩
  filter_upwards [key, self_mem_nhdsWithin] with t hk ht0Impl
  have hSubtypeDistinct_3 : t ≠ 0 := ht0Impl
  have heq : ((n : ℝ) / (N : ℝ)) * Real.log (‖t ^ N‖ ^ 2) = n * Real.log (‖t‖ ^ 2) := by
    have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [norm_pow, ← pow_mul, mul_comm N 2, pow_mul, Real.log_pow]
    field_simp
  rw [heq]
  exact hk

end Arithmetic.MilnorWood.GenusImpl.MetricBallCondition
