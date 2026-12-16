module

public import P.GaussianGeometryEstimates.Ultralimits.NodeErr
public import P.GaussianGeometryEstimates.BoundedFiltrationIntegrals.ValuationBound
public import P.GaussianGeometryEstimates.Ultralimits.MulBound

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits
open RadialMetricAction

theorem addBound_174 (x : ℝ) : ∃ q : ℕ, Odd q ∧ (0 < x → 3 ≤ q ∧ x ≤ q ∧ (q : ℝ) ≤ x + 3) := by
  refine ⟨2 * ⌈x / 2⌉₊ + 1, odd_two_mul_add_one _, fun hx => ?_⟩
  have h₀ : 1 ≤ ⌈x / 2⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  have h₁ := Nat.le_ceil (x / 2)
  have h₂ := Nat.ceil_lt_add_one (by linarith : 0 ≤ x / 2)
  refine ⟨by omega, ?_, ?_⟩ <;> push_cast <;> linarith

theorem pairwiseGtDisjoint (q : ℕ) (I : Finset MixedAlphabetIndex) : ∃ l₁ l₂, l₁ ≠ l₂ ∧ Disjoint I (filterLab q l₁ l₂) := by
  refine ⟨I.sup Prod.snd + 1, I.sup Prod.snd + 2, by omega, Finset.disjoint_left.2 fun m hm h => ?_⟩
  have le : m.2 ≤ I.sup Prod.snd := Finset.le_sup (f := Prod.snd) hm
  rcases Finset.mem_insert.1 h with e | e
  · have : m.2 = I.sup Prod.snd + 1 := congrArg Prod.snd e
    omega
  · have : m.2 = I.sup Prod.snd + 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
    omega

namespace UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData}
theorem logBound_14 {q : ℕ → ℕ} (h : ∀ᶠ i in (R.U : Filter ℕ), (q i : ℝ) ≤ R.J i * (2 * R.P₀ i) ^ R.n + 3) :
    ∀ᶠ i in (R.U : Filter ℕ), Real.log (q i) ≤ (11 * R.n + 2) * Real.log (R.J i) := by
  filter_upwards [h, tendstoFilter.eventually_ge_atTop 4] with i h SubmoduleIdealConditionCondition
  have LamAlgebraicNumbersCondition : 1 ≤ R.J i := by linarith
  have P : (2 * R.P₀ i : ℝ) ≤ R.J i ^ 11 := by
    have h₁ : (R.P₀ i : ℝ) < R.J i ^ 10 + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith [powBoundInProof_25 SubmoduleIdealConditionCondition LamAlgebraicNumbersCondition (by norm_num : 10 < 11), one_le_pow₀ (n := 10) LamAlgebraicNumbersCondition]
  have le : (q i : ℝ) ≤ R.J i ^ (11 * R.n + 2) := by
    have h₁ : R.J i * (2 * R.P₀ i) ^ R.n ≤ R.J i ^ (11 * R.n + 1) := by
      rw [pow_succ', pow_mul]; gcongr
    linarith [powBoundInProof_25 SubmoduleIdealConditionCondition LamAlgebraicNumbersCondition (by norm_num : 11 * R.n + 1 < 11 * R.n + 2), one_le_pow₀ (n := 11 * R.n + 1) LamAlgebraicNumbersCondition]
  rcases Nat.eq_zero_or_pos (q i) with e | pos
  · rw [e, Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg LamAlgebraicNumbersCondition)
  · simpa using Real.log_le_log (by exact_mod_cast pos) le

theorem FilterPrimesPrimesCondition.pairwiseGtDisjoint {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} {E} (h : R.FilterPrimesPrimesCondition Z E) :
    ∃ I : ℕ → Finset MixedAlphabetIndex, ∀ᶠ p in R.filterPrimes, DependsOn (fun ω α => E p α ω) (I p.1 : Set MixedAlphabetIndex) := by
  obtain ⟨I, hI⟩ := (h.1.mono fun p hp => hp.1).choice
  refine ⟨fun i => ((R.subInProof i).subtype Nat.Prime : Finset Nat.Primes).biUnion fun P => I (i, P), ?_⟩
  filter_upwards [hI, tendsto_comap.eventually R.aMembershipEventuallyMem] with p hp hw
  refine hp.mono fun m hm => ?_
  exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨p.2, Finset.mem_subtype.2 hw, hm⟩)

variable {Z : Fin 2 → submoduleProjectiveVarieties} {z : Fin 2 → ℕ → ℝ}
theorem LocMeasureCondition_2.sizeLeMax (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) : R.MeasureUniformOnCondition (Z 0 + Z 1) (z 0) := by
  have below : R.BelowInProof (Z 1) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine IsBigO.trans (IsBigO.of_bound 1 ?_) (hZImpl.addGtLog 1).finitePlaceEqFinrank
    filter_upwards [hz, tendstoFilter.eventually_ge_atTop 1] with i hz LamAlgebraicNumbersCondition
    have le : Real.exp (z 1 i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
      rw [one_mul, ← Real.exp_log (by linarith : 0 < R.J i), ← Real.exp_sub]
      exact Real.exp_le_exp.2 (by linarith [Real.log_nonneg LamAlgebraicNumbersCondition])
    rw [Real.norm_of_nonneg measureReal_nonneg, Real.norm_of_nonneg measureReal_nonneg, one_mul (productUniformMeasure.real _)]
    exact measureReal_mono (fun ω hω => le.trans_lt hω) (measure_ne_top productUniformMeasure _)
  exact (updateGt_3 hZImpl 0 (fun _ w => w 1) (fun _ _ _ h => h 1 (by simp)) ⟨1, below⟩).1.addGtLog 0

def formsImpl (Z : Fin 2 → submoduleProjectiveVarieties) : Fin 3 → submoduleProjectiveVarieties := ![Z 0, Z 0 + Z 1, Z 1]
theorem LocMeasureCondition_2.existsForms (hZImpl : R.LocMeasureCondition_2 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) (v : Fin 3) :
    ∃ y, R.MeasureUniformOnCondition (formsImpl Z v) y := by
  fin_cases v
  exacts [⟨_, hZImpl.addGtLog 0⟩, ⟨_, hZImpl.sizeLeMax hz⟩, ⟨_, hZImpl.addGtLog 1⟩]
theorem FilterPrimesPrimesCondition.formsImpl {E} (h : R.FilterPrimesPrimesCondition Z E) (v : Fin 3) :
    R.FilterPrimesPrimesCondition (fun _ : Unit => formsImpl Z v) fun p _ => ![E p 0, E p 0 + E p 1, E p 1] v := by
  let e (α : Fin 2) : Unit ↪ Fin 2 := ⟨fun _ => α, fun _ _ _ => rfl⟩
  fin_cases v
  · exact h.comp (e 0)
  · have := (h.mvPolynomialDvdAeval (α := 0) (γ := 1) (by decide) (β := fun _ => 1) (χ := fun _ => 1) (cGt 1)
      (.of_forall fun _ => one_ne_zero)).comp (e 0)
    have he : ∀ u, e 0 u = 0 := fun _ => rfl
    convert this using 2 <;> ext <;> simp [he, UltrafilterFilterAtTopUniformOnData.formsImpl]
  · exact h.comp (e 1)
end UltrafilterFilterAtTopUniformOnData

namespace IndepCondition
variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) {Z : Fin 2 → submoduleProjectiveVarieties} {z : Fin 2 → ℕ → ℝ}
def adjoinEqA (Z : Fin 2 → submoduleProjectiveVarieties) (v : Fin 3) : S.X := S.K (fun _ : Unit => UltrafilterFilterAtTopUniformOnData.formsImpl Z v) fun p => top R.n 1 p.2
theorem resGt_2 (hZImpl : R.LocMeasureCondition_2 Z z) (hz : ∀ᶠ i in (R.U : Filter ℕ), z 1 i + 2 * Real.log (R.J i) ≤ z 0 i) {E}
    (hE : R.FilterPrimesPrimesCondition Z E) (v : Fin 3) :
    S.CondSuccCondition (fun p => S.A.reduceFiltration p.2 (S.rep (S.adjoinEqA Z v) p.1)) fun p => isHomogeneousDvdCastRingHom (S.ζ p) (E p) v :=
  (resGt (S.inlConditionRep _)).isOpenMemTarget (S.overIdentityUnfoldGt (fun _ => hZImpl.existsForms hz v) (hE.formsImpl v) _)
end IndepCondition

end ArithmeticProofFramework.Ultralimits
