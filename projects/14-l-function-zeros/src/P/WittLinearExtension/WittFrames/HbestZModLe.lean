module
public import P.Framework.PointHyperplaneModels.SL2Representations.ExistsMatrixTrace
public import P.Framework.PointHyperplaneModels.SL2Representations.SubMembership

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter

open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.OnePointInftyTheory

namespace MinLeOfLeftLeMinLeOfRightLeTheory

theorem minLeB (a b : ℤ) : min a (2 * b - a) ≤ b := by
  rcases le_total a b with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

section Field

variable {k : Type} [Field k]

theorem sumBound_135 (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) (f g : k[X]) :
    matrixIdentityOnePoint a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (maxNatDegree f g : ℤ) := by
  have h : ∑ v ∈ N, stepBoundInProof_2 (a v) v v f g ≤ ∑ v ∈ N, (a v : ℤ) :=
    Finset.sum_le_sum fun v _ => stepBoundLeA (a v) v v f g
  show ∑ v ∈ N, stepBoundInProof_2 (a v) (id v) (id v) f g - 2 * (maxNatDegree f g : ℤ) ≤ _
  exact sub_le_sub_right h _

theorem existsIsMaxOrderIndexSet (a : OnePoint k → ℕ) (N : Finset (OnePoint k)) :
    ∃ f g : k[X], IsMaxOrderIndexSet a N f g := by
  classical
  obtain ⟨m, ⟨f, g, hfg, rfl⟩, hm⟩ :=
    Int.exists_greatest_of_bdd (P := fun z => ∃ f g : k[X], IsCoprime f g ∧ matrixIdentityOnePoint a N f g = z)
      ⟨∑ v ∈ N, (a v : ℤ), by
        rintro z ⟨f, g, -, rfl⟩
        have h1 := sumBound_135 a N f g
        have h2 : (0 : ℤ) ≤ (maxNatDegree f g : ℤ) := by positivity
        linarith⟩
      ⟨_, 1, 0, isCoprime_one_left, rfl⟩
  exact ⟨f, g, hfg, fun f' g' h' => hm _ ⟨f', g', h', rfl⟩⟩

theorem sumBound_203 (a : OnePoint k → ℕ) {N : Finset (OnePoint k)} (hN : N.Nonempty)
    {f g : k[X]} (h : IsCoprime f g) (hD : maxNatDegree f g = 0) :
    ∃ v ∈ N, matrixIdentityOnePoint a N f g ≤ 2 * (a v : ℤ) - ∑ u ∈ N, (a u : ℤ) := by
  classical
  have hNeInProof : ∀ u, elimVAdd u f g ≠ 0 → stepBoundInProof_2 (a u) u u f g ≤ -(a u : ℤ) := by
    intro u hu
    rw [stepBoundEqMin _ _ _ hu]
    have h1 := vAddLeD_2 hu (natDegreeBound_5 u f g) u
    have h2 : (vAdd u (maxNatDegree f g) (elimVAdd u f g) : ℤ) ≤ 0 := by
      have : vAdd u (maxNatDegree f g) (elimVAdd u f g) = 0 := by omega
      rw [this]; rfl
    exact min_le_of_right_le (by linarith)
  have hMatrixBound : matrixIdentityOnePoint a N f g = ∑ u ∈ N, stepBoundInProof_2 (a u) u u f g := by
    show ∑ u ∈ N, stepBoundInProof_2 (a u) (id u) (id u) f g - 2 * (maxNatDegree f g : ℤ) = _
    rw [hD]; simp
  by_cases hz : ∃ v ∈ N, elimVAdd v f g = 0
  · obtain ⟨v, hvImpl, hv0Impl⟩ := hz
    refine ⟨v, hvImpl, ?_⟩
    rw [hMatrixBound]
    have hs : ∑ u ∈ N, stepBoundInProof_2 (a u) u u f g ≤
        ∑ u ∈ N, ((if u = v then 2 * (a u : ℤ) else 0) - (a u : ℤ)) := by
      refine Finset.sum_le_sum fun u _ => ?_
      split_ifs with huv
      · have := stepBoundLeA (a u) u u f g
        linarith
      · have := hNeInProof u fun h0 => huv (lIdentity_5 h h0 hv0Impl)
        linarith
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', if_pos hvImpl] at hs
    exact hs
  · push_neg at hz
    obtain ⟨v, hvImpl⟩ := hN
    refine ⟨v, hvImpl, ?_⟩
    rw [hMatrixBound]
    have hs : ∑ u ∈ N, stepBoundInProof_2 (a u) u u f g ≤ ∑ u ∈ N, -(a u : ℤ) :=
      Finset.sum_le_sum fun u hu => hNeInProof u (hz u hu)
    rw [Finset.sum_neg_distrib] at hs
    have : (0 : ℤ) ≤ a v := Int.natCast_nonneg _
    linarith

end Field

variable {p : ℕ} [Fact p.Prime]

theorem sumBound_214 (a : OnePoint (ZMod p) → ℕ) {N : Finset (OnePoint (ZMod p))} (h3 : N.card = 3)
    {f g : (ZMod p)[X]} (h : IsCoprime f g) (hD : maxNatDegree f g ≠ 0) :
    ∃ i : ℕ, matrixIdentityOnePoint a N f g ≤ (p : ℤ) ^ i ∧ matrixIdentityOnePoint a N f g ≤ ∑ v ∈ N, (a v : ℤ) - 2 * (p : ℤ) ^ i := by
  classical
  have hl : ∀ v, elimVAdd v f g ≠ 0 := fun v h0 => hD (valueEqZero_142 h h0)
  have hMatrixBound : matrixIdentityOnePoint a N f g = ∑ v ∈ N, min (a v : ℤ) (2 * (vAdd v (maxNatDegree f g) (elimVAdd v f g) : ℤ) - a v) -
      2 * (maxNatDegree f g : ℤ) := by
    show ∑ v ∈ N, stepBoundInProof_2 (a v) (id v) (id v) f g - 2 * (maxNatDegree f g : ℤ) = _
    congr 1
    exact Finset.sum_congr rfl fun v _ => stepBoundEqMin _ _ _ (hl v)
  rw [hMatrixBound]
  obtain ⟨i, f₀, g₀, rfl, rfl, hc, hW⟩ := polynomialNeZero h hD
  have hFactorialIdentity : maxNatDegree f₀ g₀ ≠ 0 := by
    intro h0; apply hD; rw [powEqMul_12, h0, mul_zero]
  refine ⟨i, ?_⟩
  simp_rw [vAddIdentity_9 hc hFactorialIdentity i, powEqMul_12]
  have nhdsInProof := vAddLeCard hW N
  rw [h3] at nhdsInProof
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp h3
  simp only [Finset.sum_insert (show x ∉ ({y, z} : Finset _) by simp [hxy, hxz]),
    Finset.sum_insert (show y ∉ ({z} : Finset _) by simp [hyz]), Finset.sum_singleton] at nhdsInProof ⊢
  push_cast
  have hq0Impl : (0 : ℤ) ≤ (p : ℤ) ^ i := by positivity
  generalize vAdd x (maxNatDegree f₀ g₀) (elimVAdd x f₀ g₀) = o₁ at nhdsInProof ⊢
  generalize vAdd y (maxNatDegree f₀ g₀) (elimVAdd y f₀ g₀) = o₂ at nhdsInProof ⊢
  generalize vAdd z (maxNatDegree f₀ g₀) (elimVAdd z f₀ g₀) = curInProof at nhdsInProof ⊢
  generalize maxNatDegree f₀ g₀ = D at nhdsInProof hFactorialIdentity ⊢
  generalize (p : ℤ) ^ i = q at hq0Impl ⊢
  have hs : (o₁ : ℤ) + o₂ + curInProof ≤ 2 * D + 1 := by omega
  have hD1 : (1 : ℤ) ≤ D := by omega
  have hqs := mul_le_mul_of_nonneg_left hs hq0Impl
  have coeffCondition_101 := mul_le_mul_of_nonneg_left hD1 hq0Impl
  have m₁ := minLeB (a x : ℤ) (q * o₁)
  have m₂ := minLeB (a y : ℤ) (q * o₂)
  have m₃ := minLeB (a z : ℤ) (q * curInProof)
  have n₁ := min_le_left (a x : ℤ) (2 * (q * o₁) - a x)
  have n₂ := min_le_left (a y : ℤ) (2 * (q * o₂) - a y)
  have n₃ := min_le_left (a z : ℤ) (2 * (q * curInProof) - a z)
  constructor <;> nlinarith

theorem powBoundInProof_1114 {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3) {ω : OnePoint (ZMod p) → ℝ≥0}
    (hsum : ∑ v ∈ N, ω v ≤ 1) (htriImpl : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) (e : ℕ) {f g : (ZMod p)[X]}
    (h : IsCoprime f g) : (matrixIdentityOnePoint (wt p ω e) N f g : ℝ) ≤ 1 / p * (p : ℝ) ^ e + 6 := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℝ) < p := by linarith
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb0Impl : 0 ≤ 1 / (p : ℝ) * (p : ℝ) ^ e := by positivity
  have hMinEqCard : ∑ v ∈ N, (ω v : ℝ) ≤ 1 := by exact_mod_cast hsum
  have hupImpl : ∑ v ∈ N, (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun v _ => subMembershipLePow p (ω v) e
  have hlo : (p : ℝ) ^ e * ∑ v ∈ N, (ω v : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) + 6 := by
    have hs : ∑ v ∈ N, (p : ℝ) ^ e * (ω v : ℝ) ≤ ∑ v ∈ N, ((wt p ω e v : ℝ) + 2) :=
      Finset.sum_le_sum fun v _ => (powLtSubMembership p (ω v) e).le
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hN] at hs
    norm_num at hs
    linarith
  by_cases hD : maxNatDegree f g = 0
  · obtain ⟨v, hvImpl, hle⟩ :=
      sumBound_203 (wt p ω e) (Finset.card_pos.mp (by rw [hN]; norm_num)) h hD
    have hPrimeFactorsIdentity_2 : (matrixIdentityOnePoint (wt p ω e) N f g : ℝ) ≤ 2 * (wt p ω e v : ℝ) - ∑ u ∈ N, (wt p ω e u : ℝ) := by
      exact_mod_cast hle
    have hv1 : (wt p ω e v : ℝ) ≤ (p : ℝ) ^ e * ω v := subMembershipLePow p (ω v) e
    have ht : 2 * (ω v : ℝ) ≤ ∑ u ∈ N, (ω u : ℝ) := by exact_mod_cast htriImpl v hvImpl
    have ht' := mul_le_mul_of_nonneg_left ht hpe.le
    linarith
  · obtain ⟨i, h1, h2⟩ := sumBound_214 (wt p ω e) hN h hD
    have hBallEqBy : (matrixIdentityOnePoint (wt p ω e) N f g : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast h1
    have hAddNeZero_3 : (matrixIdentityOnePoint (wt p ω e) N f g : ℝ) ≤ ∑ v ∈ N, (wt p ω e v : ℝ) - 2 * (p : ℝ) ^ i := by
      exact_mod_cast h2
    rcases lt_or_ge i e with hi | hi
    · have hpi : (p : ℝ) ^ i * p ≤ (p : ℝ) ^ e := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hp1 hi
      have h3 : (p : ℝ) ^ i ≤ 1 / p * (p : ℝ) ^ e := by
        rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hp0]; linarith
      linarith
    · have hpi : (p : ℝ) ^ e ≤ (p : ℝ) ^ i := pow_le_pow_right₀ hp1 hi
      have h3 := mul_le_mul_of_nonneg_left hMinEqCard hpe.le
      linarith

end MinLeOfLeftLeMinLeOfRightLeTheory

open MinLeOfLeftLeMinLeOfRightLeTheory

variable {p : ℕ} [Fact p.Prime]

theorem hbestZModLe (hp : 7 ≤ p) {N : Finset (OnePoint (ZMod p))} (hN : N.card = 3)
    {ω : OnePoint (ZMod p) → ℝ≥0} (hsum : ∑ v ∈ N, ω v ≤ 1) (htriImpl : ∀ v ∈ N, 2 * ω v ≤ ∑ u ∈ N, ω u) :
    (onePointZMod_7 N ω : ℝ) ≤ 1 / p := by
  have hbest : ∀ e, ∃ f g : (ZMod p)[X], IsMaxOrderIndexSet (wt p ω e) N f g := fun e => existsIsMaxOrderIndexSet _ N
  choose f g hfg using hbest
  have hlim := (tendstoAtTop_3 N ω f g hfg).1
  have hR : Tendsto (fun e : ℕ => 1 / (p : ℝ) + 6 / (p : ℝ) ^ e) atTop (𝓝 (1 / (p : ℝ))) := by
    have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => 1 / (p : ℝ)) atTop (𝓝 (1 / (p : ℝ)))).add
      (tendstoPeriodic (p := p) 6)
    rwa [add_zero] at this
  refine le_of_tendsto_of_tendsto' hlim hR fun e => ?_
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpe : (0 : ℝ) < (p : ℝ) ^ e := pow_pos hp0 e
  have hb := powBoundInProof_1114 hN hsum htriImpl e (hfg e).1
  rw [div_le_iff₀ hpe, add_mul, div_mul_cancel₀ (6 : ℝ) hpe.ne']
  linarith

end ArtinLSeries.Filter
