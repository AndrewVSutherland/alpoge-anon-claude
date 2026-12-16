import P.DiophantineApplications.TwoAdicOcticApproximation.NonnegativeLtOne

noncomputable section
namespace Arithmetic.TwoAdicEighthPowers
open Arithmetic.FourTermSeventhPowers

theorem powIdentity_392 {B : Type} [CommRing B] (two : (2 : B) = 0) {t s r p m e y k l h w b c G i j x n Q N a d : B}
    (hQ : Q = s * (1 + t) + p * r * t + h * t) (hs : s ^ 2 + t + p ^ 2 * s - (e * Q + k * t ^ 2 + l * 1) = y * G)
    (hr : r ^ 2 = Q + n) (h4 : e ^ 2 + m = y ^ 2 * i) (h5 : k ^ 2 + l ^ 2 + h ^ 4 + m * (k + l) = y ^ 2 * j)
    (hx : m * p ^ 2 + e ^ 3 = y ^ 2 * x) (ha : a = 1 + t + p ^ 2 * (s + w)) (hd : d = b * t + c + p * r)
    (h0 : h = w + c) (hN : N = (t + m * (a + p ^ 2 * d)) * (1 + m * a)) (g1 : y ^ 2 * p = 0) (continuousLinearMapInProof : y ^ 2 * k = 0)
    (subgroupInProof_2 : y ^ 2 * l = 0) (decayLog : y ^ 2 * h = 0) (liftExistsNatGe : y ^ 2 * y = 0) (impLieMem : m * y = 0) (subDep_3 : m ^ 2 = 0) (finrankPosTransLe : m * n = 0)
    (hGBound : n ^ 2 = 0) (mulVecMulVecMulVecSmulMem_2 : (p ^ 2) ^ 2 * m = 0) :
    Q ^ 4 * N = y ^ 2 * (i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * G ^ 2 * t) +
      t ^ 7 * (1 + p ^ 4 * (s ^ 2 + p ^ 2 * r ^ 2 + h ^ 2) + k ^ 2 * t * N + e ^ 2 * (h ^ 2 + s ^ 2) + m * p ^ 2 * Q +
        m * k + m * a + m + m * p ^ 2 * b) +
      (t ^ 3 + p ^ 4 * t * s ^ 2 + l ^ 2 * N + e ^ 2 * (h ^ 2 * t ^ 3 + t * s ^ 2) + m * l * t ^ 3 +
        t ^ 2 * m * (a + p ^ 2 * d) + m * (1 + p ^ 2 * w) * t ^ 3) := by
  have q2Impl : Q ^ 2 = s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2 := by
    c2 two, (Q + s * (1 + t) + p * r * t + h * t) * hQ
  have q4Impl : Q ^ 4 = s ^ 4 * (1 + t) ^ 4 + p ^ 4 * Q ^ 2 * t ^ 4 + h ^ 4 * t ^ 4 := by
    c2 two, (Q ^ 2 + s ^ 2 * (1 + t) ^ 2 + p ^ 2 * r ^ 2 * t ^ 2 + h ^ 2 * t ^ 2) * q2Impl +
      p ^ 4 * t ^ 4 * ((r ^ 2 + Q + n) * hr + hGBound)
  have s4Impl : s ^ 4 = t ^ 2 + p ^ 4 * s ^ 2 + e ^ 2 * Q ^ 2 + k ^ 2 * t ^ 4 + l ^ 2 + y ^ 2 * G ^ 2 := by
    c2 two, (s ^ 2 + t + p ^ 2 * s + e * Q + k * t ^ 2 + l + y * G) * hs
  have hA : e ^ 2 * s ^ 2 = e ^ 2 * t + m * p ^ 2 * s + m * p ^ 2 * Q + y ^ 2 * x * s * (1 + t) + m * (k * t ^ 2 + l) := by
    c2 two, e ^ 2 * hs + (p ^ 2 * s + k * t ^ 2 + l + y * G) * h4 + i * (p * s * g1 + t ^ 2 * continuousLinearMapInProof + subgroupInProof_2 + G * liftExistsNatGe) +
      G * impLieMem + Q * hx + y ^ 2 * x * hQ + x * t * (r * g1 + decayLog)
  have hB : e ^ 2 * Q ^ 2 = e ^ 2 * s ^ 2 * (1 + t) ^ 2 + m * p ^ 2 * Q * t ^ 2 + e ^ 2 * h ^ 2 * t ^ 2 := by
    c2 two, e ^ 2 * q2Impl + p ^ 2 * r ^ 2 * t ^ 2 * h4 + i * p * r ^ 2 * t ^ 2 * g1 + m * p ^ 2 * t ^ 2 * hr +
      p ^ 2 * t ^ 2 * finrankPosTransLe
  have hC : m * Q ^ 4 = m * (t ^ 2 * (1 + t) ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) := by
    c2 two, m * q4Impl + m * (1 + t) ^ 4 * s4Impl + (Q ^ 2 * t ^ 4 + s ^ 2 * (1 + t) ^ 4) * mulVecMulVecMulVecSmulMem_2 + m * Q ^ 2 * (1 + t) ^ 4 * h4 +
      m * t ^ 4 * h5 + (Q ^ 2 * (1 + t) ^ 4 + (k + l) * t ^ 4) * subDep_3 +
      y * (i * Q ^ 2 * (1 + t) ^ 4 + j * t ^ 4 + G ^ 2 * (1 + t) ^ 4) * impLieMem
  have submoduleMatrix : N = t + m * (a * (1 + t) + p ^ 2 * d) := by c2 two, hN + a * (a + p ^ 2 * d) * subDep_3
  c2 two, (Q ^ 4 + k ^ 2 * t ^ 8 + l ^ 2) * submoduleMatrix + (a * (1 + t) + p ^ 2 * d) * hC + t * q4Impl + t * (1 + t) ^ 4 * s4Impl +
    p ^ 4 * t ^ 5 * q2Impl + t * (1 + t) ^ 4 * hB + t ^ 3 * (1 + t) ^ 2 * hA + t ^ 5 * h5 + t ^ 4 * (1 + t) ^ 2 * h4 +
    m * (t ^ 3 + t ^ 6) * ha + m * p ^ 2 * t ^ 6 * (hd + h0) + m * p ^ 2 * t ^ 5 * hQ

namespace submoduleCompletion
variable {κ : Type} [Field κ] {G : submoduleCompletion κ} {t s : κ} (ht : t ∉ G.C) (mvPolynomialSubring : s ^ 2 = t)
include ht mvPolynomialSubring
theorem logDetEqMax {c x : κ} {k : ℕ} (hc : c ∈ G.C) (hx : G.H t k x) (e : c = s * x) : c = 0 ∧ x = 0 := by
  obtain ⟨h1, h2⟩ := zero' ht (pow_mem hc 2) (hx.pow 2) (by rw [e, mul_pow, mvPolynomialSubring])
  exact ⟨pow_eq_zero_iff two_ne_zero |>.1 h1, pow_eq_zero_iff two_ne_zero |>.1 h2⟩
theorem aIdentity_97 {a b c : κ} (ha : a ∈ G.C) (hb : b ∈ G.C) (hc : c ∈ G.C)
    (e : a * (t * (1 + t) ^ 2) + b * t ^ 4 + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨h1, h2⟩ := zero' (k := 3) (x := a * (1 + t) ^ 2 + b * t ^ 3) ht hc (by hh) (by c2 G.two, e)
  obtain ⟨h3, h4⟩ := zero' (k := 2) (x := a * t + b * t ^ 2) ht ha (by hh) (by c2 G.two, h2)
  rw [h3, zero_mul, zero_add] at h4
  exact ⟨h3, (mul_eq_zero.1 h4).resolve_right (pow_ne_zero 2 (detLogNeZero ht)), h1⟩
theorem detNeZMod {i j x g y y' u u' : κ} (hi : i ∈ G.C) (hj : j ∈ G.C) (hx : x ∈ G.C) (hs : G.H t 1 s) (hg : G.H t 2 g)
    (hy : G.H t 3 y) (hy' : G.H t 3 y') (hu : G.H t 3 u) (hu' : G.H t 3 u')
    (e1 : i * t ^ 4 * (1 + t) ^ 2 + j * t ^ 5 + x * s * t ^ 3 * (1 + t) ^ 3 + (1 + t) ^ 4 * g ^ 2 * t = t ^ 7 * y + y')
    (e2 : g ^ 4 * t = t ^ 7 * u + u') :
    ∃ c ∈ G.C, x = 0 ∧ g ^ 2 = i * (t * (1 + t) ^ 2) + c * t ^ 4 + (c + j) ∧ u = (i + c * t) ^ 2 := by
  have two := G.two
  obtain ⟨a, b, ha, hb, rfl, -, e3Impl⟩ := l2Impl ht hg hu hu' e2
  rw [e3Impl] at e1
  obtain ⟨z, hz⟩ : ∃ z, z = i * (1 + t) ^ 2 + j * t + a + t * b + t ^ 4 * a + t ^ 3 * y := ⟨_, rfl⟩
  have existsIsUnitFactorial : G.H t 6 z := by rw [hz]; hh
  have h1 := (equivEqZero (G := G) (t := t) (k := 7) (j := 0) (x := x * s * (1 + t) ^ 3 + t * z) (y := y' + t * b) (topInProof_8 3)
    (by hh) (by hh)
    (by c2 two, e1 + t ^ 4 * hz)).toC
  have h2 := (logDetEqMax (k := 7) (x := x * (1 + t) ^ 3 + s * z) ht mvPolynomialSubring h1 (by hh) (by linear_combination -z * mvPolynomialSubring)).2
  obtain ⟨rfl, -⟩ := logDetEqMax (k := 6) (x := z + x * s * (1 + t + t ^ 2)) ht mvPolynomialSubring hx (by hh)
    (by c2 two, h2 + x * (1 + t + t ^ 2) * mvPolynomialSubring)
  obtain ⟨c, hc, e4, e5⟩ := natDegreeNeEval ht ha hb hi hj hi (expLeNorm (y := y + t * a) (y' := y' + t * b) ht (by hh) (by hh) (by hh)
    (by c2 two, e1))
  exact ⟨c, hc, rfl, by rw [e3Impl, e4, e5]; c2 two, two, by rw [e4]⟩
omit ht mvPolynomialSubring in
theorem powEqOne_8 (d : G.D) (h : G.v d (1 + t) < 1) : G.v d (t ^ 2) = 1 := by
  rw [map_pow, show t = 1 + (1 + t) by c2 G.two, G.two, Valuation.map_one_add_of_lt _ h, one_pow]
end submoduleCompletion

variable {K : Type} {F : Type} [NormedField K] [Field F] [Algebra K F] {t : F} [ValuationTacticClass K t]
local notation "T" => sumIffAeval K t
theorem nonnegativeBound_8 (c : subringInProof_32 K t) : ∃ (B : Type) (_ : CommRing B) (φ : subringInProof_32 K t →+* B), φ c = 0 ∧ ∀ g, φ g = 0 → pairedWronskianRatio g ≤ pairedWronskianRatio c :=
  ⟨subringInProof_32 K t ⧸ Ideal.span {c}, inferInstance, Ideal.Quotient.mk _,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self c), fun g h => by
      obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 h)
      exact nonnegativeBound _ _⟩
theorem nonnegativeEqDet {f g : subringInProof_32 K t} (h : pairedWronskianRatio (f ^ 2) < pairedWronskianRatio (g ^ 2)) : pairedWronskianRatio f < pairedWronskianRatio g := by
  rw [primrecSuccNonneg_2, primrecSuccNonneg_2] at h; exact lt_of_pow_lt_pow_left₀ 2 (isOfFinOrderLeSpan _) h
theorem nonnegativeBound_2 {f g : subringInProof_32 K t} {n : ℕ} (hn : n ≠ 0) (h : pairedWronskianRatio (f ^ n) ≤ pairedWronskianRatio (g ^ n)) : pairedWronskianRatio f ≤ pairedWronskianRatio g := by
  rw [primrecSuccNonneg_2, primrecSuccNonneg_2] at h; exact le_of_pow_le_pow_left₀ hn (isOfFinOrderLeSpan _) h
theorem nonnegativeStrictBound {f g c : subringInProof_32 K t} (a : pairedWronskianRatio f < pairedWronskianRatio c) (b : pairedWronskianRatio g ≤ pairedWronskianRatio c) : pairedWronskianRatio (f * g) < pairedWronskianRatio (c ^ 2) := by
  rw [primrecSuccNonneg_2, pow_two]
  exact (primrecSuccNonneg_3 f g).trans_lt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos a b (isOfFinOrderLeSpan _) ((isOfFinOrderLeSpan _).trans_lt a))
theorem addSubgroupLam.up {c f g : subringInProof_32 K t} (h : addSubgroupLam c) (h0 : c ≠ 0) (a : pairedWronskianRatio f < pairedWronskianRatio g) : pairedWronskianRatio (c * f) < pairedWronskianRatio (c * g) := by
  rw [h.primrecSuccNonneg_3, h.primrecSuccNonneg_3]; exact mul_lt_mul_of_pos_left a (nonnegativePos h0)
theorem RealDepData.powEqAdd_6 [IsAlgClosed K] (C : RealDepData K t) {φ : subringInProof_32 K t} (h : addSubgroupLam φ) : ∃ b, addSubgroupLam b ∧ b ^ 2 = 1 + φ * b := by
  obtain ⟨y, subIffAsIdeal, hy, h1⟩ : ∃ y, addSubgroupLam y ∧ y ^ 2 = φ ^ 2 + 4 ∧ pairedWronskianRatio (φ + y) ≤ pairedWronskianRatio (2 : subringInProof_32 K t) := by
    obtain ⟨y, subIffAsIdeal, hy⟩ := (show addSubgroupLam (φ ^ 2 + 4) by cn).pNeNatDegree two_pos
    by_contra b
    have b1Impl : pairedWronskianRatio (2 : subringInProof_32 K t) < pairedWronskianRatio (φ + y) := lt_of_not_ge fun z => b ⟨y, subIffAsIdeal, hy, z⟩
    have b2Impl : pairedWronskianRatio (2 : subringInProof_32 K t) < pairedWronskianRatio (φ + -y) := lt_of_not_ge fun z => b ⟨-y, subIffAsIdeal.existsCharZeroIsAlgClosed, by rw [neg_sq, hy], z⟩
    have := mul_lt_mul'' b1Impl b2Impl (isOfFinOrderLeSpan _) (isOfFinOrderLeSpan _)
    rw [← (addSubgroupLam.contDiffAtEqFderiv_2 2).primrecSuccNonneg_3, ← (h.add subIffAsIdeal).primrecSuccNonneg_3, ← nonnegativeIdentity,
      show (φ + y) * (φ + -y) = -(2 * 2) by linear_combination -hy] at this
    exact this.false
  obtain ⟨b, hb, cbImpl, -⟩ := (addSubgroupLam.contDiffAtEqFderiv_2 2).mulIdentity_10 h1
  exact ⟨b, cbImpl (h.add subIffAsIdeal), mul_left_cancel₀ (pow_ne_zero 2 C.valueNeZero_38) (by
    linear_combination hy - (y - φ + 2 * b) * hb)⟩

end Arithmetic.TwoAdicEighthPowers
