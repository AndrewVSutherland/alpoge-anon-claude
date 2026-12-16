module

public import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ProjectionToBaseCongr

import P.Framework.PrimePowerFiltrations.AsymptoticGeometry.DistIdentity

@[expose] public section

open Filter Topology

open scoped NNReal BigOperators

noncomputable section

namespace ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory

open RadialMetricAction IsCompleteCAT0

variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

section

omit [RadialMetricAction X]

private theorem distIdentity_178 (x y : X) : dist x (mid x y) = dist x y / 2 :=
  (distIdentity_13 x y (t := 1 / 2) ⟨by norm_num, by norm_num⟩).trans (by ring)

theorem midIdentity_12 {a b c d : X} (h₁ : dist c b ≤ dist (mid a b) (mid d c))
    (h₂ : dist a d ≤ dist (mid a b) (mid d c)) : mid a c = mid (mid a b) (mid d c) := by
  have := distBound_20 (mid a b) (mid d c) (mid a c); have := distBound_20 a b (mid a c)
  have := distBound_20 d c (mid a c); have := distBound_20 a c a; have := distBound_20 a c c
  have := distBound_20 a c b; have := distBound_20 a c d
  have := pow_le_pow_left₀ dist_nonneg h₁ 2; have := pow_le_pow_left₀ dist_nonneg h₂ 2
  simp only [dist_self, dist_comm] at *
  exact dist_eq_zero.mp
    (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))

theorem distBound_161 {a b c d : X} {β : ℝ} (h₀ : dist (mid a b) (mid d c) = β) (h₁ : dist c b = β)
    (h₂ : dist a d = β) : 2 * (dist a b ^ 2 + β ^ 2) ≤ dist a c ^ 2 + dist b d ^ 2 := by
  have hac := midIdentity_12 (h₁.trans h₀.symm).le (h₂.trans h₀.symm).le
  have hm' : dist (mid b a) (mid c d) = β := by rw [midIdentity_2 b a, midIdentity_2 c d]; exact h₀
  have hbdImpl : mid b d = mid (mid b a) (mid c d) :=
    midIdentity_12 (by rw [hm', dist_comm, h₂]) (by rw [hm', dist_comm, h₁])
  rw [midIdentity_2 b a, midIdentity_2 c d, ← hac] at hbdImpl
  have h := distBound_20 a b (mid (mid a b) (mid d c))
  rw [dist_comm _ (mid a b), dist_comm _ a, dist_comm _ b, distIdentity_178, h₀, ← hac,
    distIdentity_178, ← hbdImpl, distIdentity_178] at h
  nlinarith

end

theorem midIdentity_9 {V u u' : X} (h : conePairing V (u ⊞₂ u') = conePairing V u + conePairing V u') :
    mid (u ⊞₂ V) (u' ⊞₂ V) = mid u u' ⊞₂ V := by
  have hl := distBound u V (mid u u') V; have hr := distBound (mid u u') V u' V
  rw [dist_self, add_zero] at hl hr
  refine (pIdentity (t := 1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_).symm <;>
    rw [distIdentity_54 h] <;>
    linarith [distIdentity_178 u u', midIdentity_2 u' u ▸ distIdentity_178 u' u, dist_comm (mid u u') u',
      dist_comm u u']

theorem matrixBound_24 (x y x' y' : X) :
    conePairing x x' + conePairing x y' + (conePairing y x' + conePairing y y') ≤ conePairing (x ⊞₂ y) (x' ⊞₂ y') := by
  linarith [matrixBound (x ⊞₂ y) x' y', matrixBound x' x y, matrixBound y' x y, matrixIdentity x x', matrixIdentity y x',
    matrixIdentity (x ⊞₂ y) x', matrixIdentity x y', matrixIdentity y y', matrixIdentity (x ⊞₂ y) y']

section Prod

variable {𝒦 setInProof_5 : Set X} (spanInProof_19 : SmulBoxSpanDisjointUnionRightData 𝒦) (midInProof_3 : SmulBoxSpanDisjointUnionRightData setInProof_5) (h : ∀ x ∈ 𝒦, ∀ y ∈ setInProof_5, conePairing x y = 0)

include h

theorem powIdentity_122 {x y : X} (hx : x ∈ 𝒦) (hy : y ∈ setInProof_5) :
    radius (x ⊞₂ y) ^ 2 = radius x ^ 2 + radius y ^ 2 := by
  linarith [powEqMatrix x y, h x hx y hy]

theorem distBound_191 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 ≤ dist x x' ^ 2 + dist y y' ^ 2 := by
  linarith [matrixBound_24 x y x' y', h x hx y' hy', matrixIdentity y x', h x' hx' y hy,
    integrableOnEqIoi (x ⊞₂ y) (x' ⊞₂ y'), integrableOnEqIoi x x', integrableOnEqIoi y y',
    powIdentity_122 h hx hy, powIdentity_122 h hx' hy']

include midInProof_3 in
theorem distIdentity_138 {x y y' : X} (hx : x ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x ⊞₂ y') = dist y y' := by
  rw [boxMidIdentityEq x y, boxMidIdentityEq x y']
  apply distIdentity_54
  rw [h x hx _ (midInProof_3.box y hy y' hy'), h x hx y hy, h x hx y' hy', add_zero]

include spanInProof_19 midInProof_3

theorem distIdentity_69 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have ho : ∀ v ∈ setInProof_5, ∀ u ∈ 𝒦, conePairing v u = 0 := fun v hvImpl u hu => (matrixIdentity v u).trans (h u hu v hvImpl)
  have hmid : ∀ v ∈ setInProof_5, mid (x ⊞₂ v) (x' ⊞₂ v) = mid x x' ⊞₂ v := fun v hvImpl =>
    midIdentity_9 (by rw [ho v hvImpl _ (spanInProof_19.box x hx x' hx'), ho v hvImpl x hx, ho v hvImpl x' hx', add_zero])
  have hExpBound_9 : mid x x' ∈ 𝒦 := by rw [midIdentity]; exact spanInProof_19.smul _ _ (spanInProof_19.box x hx x' hx')
  have hsum :=
    distBound_161 (by rw [hmid y hy, hmid y' hy']; exact distIdentity_138 midInProof_3 h hExpBound_9 hy hy')
    (by rw [distIdentity_138 midInProof_3 h hx' hy' hy, dist_comm]) (distIdentity_138 midInProof_3 h hx hy hy')
  rw [show dist (x ⊞₂ y) (x' ⊞₂ y) = dist x x' by
    rw [boxMidIdentityEq x, boxMidIdentityEq x']; exact distIdentity_138 spanInProof_19 ho hy hx hx'] at hsum
  linarith [distBound_191 h hx hx' hy hy', dist_comm x' x ▸ distBound_191 h hx' hx hy hy']

theorem matrixIdentity_301 {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    conePairing (x ⊞₂ y) (x' ⊞₂ y') = conePairing x x' + conePairing y y' := by
  simp only [conePairing]
  linarith [distIdentity_69 spanInProof_19 midInProof_3 h hx hx' hy hy', powIdentity_122 h hx hy,
    powIdentity_122 h hx' hy']

theorem boxHxEq {x x' y y' : X} (hx : x ∈ 𝒦) (hx' : x' ∈ 𝒦) (hy : y ∈ setInProof_5) (hy' : y' ∈ setInProof_5) :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm ?_ (sq_nonneg _)))
  linarith [powEqMatrix (x ⊞₂ y) (x' ⊞₂ y'), powIdentity_122 h hx hy,
    powIdentity_122 h hx' hy', matrixIdentity_301 spanInProof_19 midInProof_3 h hx hx' hy hy', powEqMatrix x x', powEqMatrix y y',
    powIdentity_122 h (spanInProof_19.box x hx x' hx') (midInProof_3.box y hy y' hy'),
    matrixBound_24 (x ⊞₂ y) (x' ⊞₂ y') (x ⊞₂ x') (y ⊞₂ y'),
    conePairing.eq_1 ((x ⊞₂ y) ⊞₂ (x' ⊞₂ y')) ((x ⊞₂ x') ⊞₂ (y ⊞₂ y')), h x hx y hy, h x hx y' hy',
    h x' hx' y hy, h x' hx' y' hy', matrixIdentity y x, matrixIdentity y' x, matrixIdentity y x', matrixIdentity y' x',
    matrixIdentity x' x, matrixIdentity y' y, matrixBound_24 x y x x', matrixBound_24 x y y y', matrixBound_24 x' y' x x',
    matrixBound_24 x' y' y y', matrixEqPow x, matrixEqPow y, matrixEqPow x', matrixEqPow y']

end Prod

end ArithmeticProofFramework.ResidueGeometry.CastLEProdNonnegTheory
