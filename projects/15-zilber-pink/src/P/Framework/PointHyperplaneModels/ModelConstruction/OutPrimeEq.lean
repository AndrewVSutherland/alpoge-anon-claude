module
public import P.Framework.PointHyperplaneModels.SpectralRepresentations.InftyOnePoint
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
open RadialMetricAction IsCompleteCAT0 BinaryForms

section Cone
variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {x y z : X} {n : ℝ}
theorem nLeMatrix (hx : radius x ^ 2 = n) (hxy : conePairing x y = 0) : n ≤ conePairing x (x ⊞₂ y) := by
  have h := matrixBound x x y; rw [matrixEqPow, hx, hxy] at h; linarith
theorem powIdentity_122 (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hxy : conePairing x y = 0) :
    radius (x ⊞₂ y) ^ 2 = 2 * n := by rw [powEqMatrix, hx, hy, hxy]; ring
theorem sqEqSqValueNonnegEq_4 (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hz : radius z ^ 2 = n) (hxy : conePairing x y = 0)
    (hxz : conePairing x z = 0) : radius (x ⊞₂ y) = radius (x ⊞₂ z) :=
  (pow_left_inj₀ (valueNonneg _) (valueNonneg _) two_ne_zero).1 <|
    (powIdentity_122 hx hy hxy).trans (powIdentity_122 hx hz hxz).symm
theorem matrixLeN (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hz : radius z ^ 2 = n)
    (hxy : conePairing x y = 0) (hxz : conePairing x z = 0) : conePairing (x ⊞₂ y) z ≤ n := by
  have h := matrixLeDist z (x ⊞₂ y) x
  rw [dist_comm, distIdentity_4, matrixIdentity z x, hxz, sub_zero] at h
  rw [matrixIdentity]
  nlinarith [sq_nonneg (radius z - radius y)]
theorem wIdentityMatrixIdentityEq (hx : radius x ^ 2 = n) (hy : radius y ^ 2 = n) (hz : radius z ^ 2 = n)
    (hxy : conePairing x y = 0) (hxz : conePairing x z = 0) (h : n ≤ conePairing (x ⊞₂ y) z) : x ⊞₂ y = x ⊞₂ z :=
  wIdentity (sqEqSqValueNonnegEq_4 hx hy hz hxy hxz).le <| by
    linarith [powIdentity_122 hx hz hxz, matrixIdentity x (x ⊞₂ y), nLeMatrix hx hxy]
end Cone

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K}
theorem onePointIdentity : Fintype.card (OnePoint (ZMod p)) = p + 1 :=
  (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
theorem isAdmissibleEqRange (z : OnePoint (ZMod p) → M.F) : ∃ h : MonotoneCharZeroCondition p M, h.MatrixSubmonoidEndCondition ∧ radius h = matrixInProof_54 z ∧
    matrixInProof_54 z ^ 2 = ∑ s, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) h - h.ringHomEqSupport := by
  have H := submoduleInProof_52 p (Finset.univ.map (onePointEmbedding (K := K) p)) fun v => z (Function.invFun (onePointEmbedding p) v)
  refine ⟨_, H.fin, (matrixEqSubmodule_2 z).symm, ?_⟩
  rw [matrixEqSubmodule_2, ← H.eq, submonoidEnd.TotalDegreeTopCondition, Finset.sum_map]
  simp only [invFunEqU]
theorem univNonpos [DecidableEq (OnePoint (ZMod p))] (z : OnePoint (ZMod p) → M.F)
    {a b : OnePoint (ZMod p)} (hab : a ≠ b) {c : ℝ≥0} (hc : (c : ℝ) = p - 1) :
    ∑ s ∈ (Finset.univ.erase a).erase b, (matrixInProof_54 z ^ 2 - matrixInProof_54 z * radius ((z a ⊞₂ z b) ⊞₂ c • z s)) ≤ 0 := by
  obtain ⟨h, hfin, hn, hS⟩ := isAdmissibleEqRange (K := K) z
  set V := z a ⊞₂ z b
  have htermImpl : ∀ s, conePairing (submonoidEnd.coeffEqSupport _ V) h + c * submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) h ≤
      matrixInProof_54 z * radius (V ⊞₂ c • z s) := fun s => by
    have h2 := submonoidEnd.addBound_8 h (onePointEmbedding p s) 0 V
    rw [submonoidEnd.valueEqZero_29, zero_add, xIdentity] at h2
    have h4 := matrixBound (h.ringHomBound (onePointEmbedding p s)) V (c • z s)
    rw [matrixIdentity _ V, matrixIdentity _ (c • z s), matrixIdentity_4] at h4
    have h5 := matrixLeMul (V ⊞₂ c • z s) (h.ringHomBound (onePointEmbedding p s))
    rw [submonoidEnd.matrixIdentityMatrixEq, hn, matrixIdentity (V ⊞₂ c • z s)] at h5
    have h3 : submonoidEnd.isIntegralToSubring (onePointEmbedding p s) V h ≤ conePairing V (h.ringHomBound (onePointEmbedding p s)) := submonoidEnd.matrixBound_3 h (onePointEmbedding p s) V
    linarith [le_abs_self (conePairing (h.ringHomBound (onePointEmbedding p s)) (V ⊞₂ c • z s)),
      mul_le_mul_of_nonneg_left (submonoidEnd.matrixBound_3 h (onePointEmbedding p s) (z s)) c.coe_nonneg]
  have htwo := addLeMatrix p ((onePointEmbedding (K := K) p).injective.ne hab) (z a) (z b) hfin
  have hbUImpl : b ∈ Finset.univ.erase a := by simp [hab.symm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.add_sum_erase _ _ hbUImpl] at hS
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = c := by
    rw [Finset.card_erase_of_mem hbUImpl, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, onePointIdentity, hc, Nat.add_sub_cancel, Nat.cast_pred (Fact.out : p.Prime).pos]
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ (Finset.univ.erase a).erase b) => htermImpl s
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum,
    ← Finset.mul_sum] at hsum
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← Finset.mul_sum]
  rw [matrixIdentity] at htwo
  nlinarith [mul_le_mul_of_nonneg_left (by linarith : matrixInProof_54 z ^ 2 ≤ conePairing (submonoidEnd.coeffEqSupport _ V) h +
    ∑ s ∈ (Finset.univ.erase a).erase b, submonoidEnd.isIntegralToSubring (onePointEmbedding p s) (z s) h) c.coe_nonneg]
theorem outPrimeEq_2 (z : OnePoint (ZMod p) → M.F) {n : ℝ} (hn : ∀ s, radius (z s) ^ 2 = n)
    (h0 : ∀ s s', s ≠ s' → conePairing (z s) (z s') = 0) (hS : (p ^ 2 + 1) * n ≤ matrixInProof_54 z ^ 2)
    {a b s : OnePoint (ZMod p)} (hab : a ≠ b) (hasImpl : a ≠ s) (hbs : b ≠ s) :
    z a ⊞₂ z b = z a ⊞₂ z s := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hc : (((p : ℝ) - 1).toNNReal : ℝ) = p - 1 := Real.coe_toNNReal _ (by linarith)
  set c : ℝ≥0 := ((p : ℝ) - 1).toNNReal
  have hsum := univNonpos (K := K) z hab hc
  have hS0 : 0 ≤ matrixInProof_54 z := valueNonneg _
  have hV := powIdentity_122 (hn a) (hn b) (h0 a b hab)
  set V := z a ⊞₂ z b
  have hsq : ∀ t, radius (V ⊞₂ c • z t) ^ 2 = (2 + (p - 1) ^ 2) * n + 2 * (p - 1) * conePairing V (z t) :=
    fun t => by
    rw [powEqMatrix, hV, valuationIdentity_3, mul_pow, hn t, matrixIdentity_2, hc]
    ring
  have hle : ∀ t, t ≠ a → radius (V ⊞₂ c • z t) ≤ matrixInProof_54 z := fun t addBoundCls => by
    by_contra hlt
    nlinarith [not_le.mp hlt, hsq t, valueNonneg (V ⊞₂ c • z t), mul_le_mul_of_nonneg_left
      (matrixLeN (hn a) (hn b) (hn t) (h0 a b hab) (h0 a t addBoundCls.symm))
      (by linarith : (0 : ℝ) ≤ 2 * (p - 1))]
  have houseNonneg : ∀ t ∈ (Finset.univ.erase a).erase b,
      0 ≤ matrixInProof_54 z ^ 2 - matrixInProof_54 z * radius (V ⊞₂ c • z t) := fun t ht => by
    nlinarith [mul_le_mul_of_nonneg_left
      (hle t (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ht))) hS0]
  have hzeroImpl := (Finset.sum_eq_zero_iff_of_nonneg houseNonneg).1
    (le_antisymm hsum (Finset.sum_nonneg houseNonneg)) s (by simp [hasImpl.symm, hbs.symm])
  rcases hS0.eq_or_lt with hRangeIdentity_6 | hSPos
  · have hz : ∀ t, z t = 0 := fun t => iffDistEqZeroDistIdentity.1 <| by
      rw [← hRangeIdentity_6] at hS
      nlinarith [hn t, valueNonneg (z t), sq_nonneg (p : ℝ)]
    simp only [V, hz]
  · have heq := mul_left_cancel₀ hSPos.ne'
      (show matrixInProof_54 z * radius (V ⊞₂ c • z s) = matrixInProof_54 z * matrixInProof_54 z by linarith [sq (matrixInProof_54 z)])
    have hb := hsq s
    rw [heq] at hb
    refine wIdentityMatrixIdentityEq (hn a) (hn b) (hn s) (h0 a b hab) (h0 a s hasImpl) (not_lt.1 fun hlt => ?_)
    nlinarith [mul_lt_mul_of_pos_left hlt (by linarith : (0 : ℝ) < 2 * (p - 1))]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingInfiniteTheory
