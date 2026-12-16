import P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import P.GaussianGeometryEstimates.Ultralimits.OnePointComm
import P.Framework.PrimePowerFiltrations.EquivariantRules.MulIdentity
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LamSqLeSq

section

open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework RadialMetricAction

namespace PrimeNeZeroCondition_55

variable {X : Type*} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem distIdentity_120 (x y : X) :
    4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 = 2 * radius x ^ 2 - radius y ^ 2 + 2 * dist y x ^ 2 := by
  have hc : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_4, hc, conePairing]
  ring

theorem distLePow_52 (x y : X) (e c : ℝ) (hd : dist y x ≤ e) (hc : 0 < c) (hx : c / 2 + e ≤ radius x) :
    dist ((1 / 2 : ℝ≥0) • y) x ≤ radius x - radius y / 2 + e ^ 2 / c := by
  have h4 := distIdentity_120 x y
  have hr : radius y ≤ radius x + dist y x := by
    have := dist_triangle y x 0
    unfold radius
    linarith
  have hd0Impl : 0 ≤ dist y x := dist_nonneg
  have hD0 : 0 ≤ dist ((1 / 2 : ℝ≥0) • y) x := dist_nonneg
  have hq : e ^ 2 / c * c = e ^ 2 := div_mul_cancel₀ _ hc.ne'
  have hq0Impl : 0 ≤ e ^ 2 / c := div_nonneg (sq_nonneg e) hc.le
  have hA : c / 2 ≤ 2 * radius x - radius y := by linarith
  have hdd : dist y x ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hd0Impl hd 2
  have hsq : 4 * dist ((1 / 2 : ℝ≥0) • y) x ^ 2 ≤ 4 * (radius x - radius y / 2 + e ^ 2 / c) ^ 2 := by
    have key : 2 * e ^ 2 ≤ 4 * ((2 * radius x - radius y) * (e ^ 2 / c)) := by
      nlinarith [mul_le_mul_of_nonneg_right hA hq0Impl]
    nlinarith [sq_nonneg (radius x - radius y), sq_nonneg (e ^ 2 / c)]
  nlinarith

end PrimeNeZeroCondition_55

theorem distInProof_4 : PrimeNeZeroCondition_55 := fun x y e c hd hc hx => by
  have := PrimeNeZeroCondition_55.distLePow_52 x y e c hd hc hx
  linarith

end Arithmetic.E.WidthExponentTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)

section CoprimeCardCondition
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ} {c : Fin k → ℤ}

open Classical in
private def onePoint_29 (K : Type) [Field K] (c : Fin k → ℤ) : Finset (OnePoint K) :=
  Finset.univ.image fun i => ((c i : K) : OnePoint K)

open Classical in
private def onePoint_5 (c : Fin k → ℤ) (z : Fin k → M.F) (v : OnePoint K) : M.F :=
  if h : ∃ i, ((c i : K) : OnePoint K) = v then z h.choose else 0

private theorem onePointIdentity_48 [Infinite K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    (z : Fin k → M.F)
    (s : ℤ) : hZImpl p c z s = frobeniusLimit p (onePoint_29 K c) (onePoint_5 c z) ((s : K) : OnePoint K) := rfl

private theorem onePointEqZero_2 {z : Fin k → M.F} (hz : ∀ i, (z i).firstMoment = 0) (v : OnePoint K) :
    (onePoint_5 c z v).firstMoment = 0 := by
  unfold onePoint_5
  split_ifs
  · exact hz _
  · exact L2Filtration.valueEqZero_6

variable (hc : Function.Injective fun i => (c i : K))
include hc

private theorem onePointIdentity_43 (z : Fin k → M.F) (i : Fin k) :
    onePoint_5 c z ((c i : K) : OnePoint K) = z i := by
  have h : ∃ i', ((c i' : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
  rw [onePoint_5, dite_eq_left h, hc (OnePoint.coe_injective h.choose_spec)]

private theorem onePointIdentity_37 {A : Type} [AddCommMonoid A] (f : OnePoint K → A) :
    ∑ v ∈ onePoint_29 K c, f v = ∑ i, f ((c i : K) : OnePoint K) := by
  classical
  exact Finset.sum_image fun _ _ _ _ e => hc (OnePoint.coe_injective e)

private theorem onePointEqK : (onePoint_29 K c).card = k := by
  classical
  rw [onePoint_29, Finset.card_image_of_injective _ fun _ _ e => hc (OnePoint.coe_injective e),
      Finset.card_univ,
    Fintype.card_fin]
end CoprimeCardCondition

private theorem bDistinct_2 {K : Type} [Ring K] {p : ℕ} [CharP K p] {a b : ℤ} (h0 : a < b)
    (hp : b - a < p) :
    (a : K) ≠ b := by
  intro e
  have h : ((b - a : ℤ) : K) = 0 := by rw [Int.cast_sub, e, sub_self]
  rw [CharP.intCast_eq_zero_iff K p] at h
  obtain ⟨m, hm⟩ := h
  rcases lt_trichotomy m 0 with hm0 | rfl | hm0
  · nlinarith
  · omega
  · nlinarith

private theorem injectiveNeAdd (K : Type) [Field K] {p k h : ℕ} [CharP K p] (hp : h + 1 + k < p) :
    (Function.Injective fun i : Fin k => ((((i : ℕ) : ℤ) + 1 : ℤ) : K)) ∧
      (Function.Injective fun v : Fin (h + 2) => ((existsIdealMvPolynomial (h + 2) v : ℤ) : K)) ∧
      ∀ (i : Fin k) (v : Fin (h + 2)), ((((i : ℕ) : ℤ) + 1 : ℤ) : K) ≠
          ((existsIdealMvPolynomial (h + 2) v : ℤ) : K) := by
  refine ⟨fun i j e => ?_, TranscendentalAevalCondition.injectiveGtOnePoint K p (by omega), fun i v e => ?_⟩
  · rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
    · exact absurd e (bDistinct_2 (by omega) (by omega))
    · exact Fin.ext hij
    · exact absurd e.symm (bDistinct_2 (by omega) (by omega))
  · refine bDistinct_2 (p := p) ?_ ?_ e.symm
    · simp only [existsIdealMvPolynomial]; omega
    · simp only [existsIdealMvPolynomial]; omega

theorem logBoundUnfold : PrimeNeZeroCondition_14 := by
  intro p _ _ V n t η l ν q logBound hν evalEqZero_3
  unfold SumIdentityDistCondition at evalEqZero_3
  have t0 : 0 < t := by linarith [logBound.factorialBound]
  have t1 : 1 ≤ t := by linarith [logBound.factorialBound]
  have hl : l ≤ ⌈l⌉₊ := Nat.le_ceil l
  have existsDenCast : (⌈l⌉₊ : ℝ) < l + 1 := Nat.ceil_lt_add_one (by linarith [logBound.par.two_le_l])
  have submoduleIffSubalgebra : t ^ 7 + 3 ≤ l := by
    have a : t ≤ t ^ 7 := le_self_pow₀ t1 (by norm_num)
    have b : t ≤ t ^ 13 := le_self_pow₀ t1 (by norm_num)
    have : t ^ 7 * t ≤ t ^ 7 * t ^ 13 := mul_le_mul_of_nonneg_left b (by positivity)
    nlinarith [logBound.pow, pow_add t 7 13, logBound.factorialBound]
  have hh : (sumIdentity_11 t : ℝ) < t ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
  generalize hk : ⌈l⌉₊ = k at evalEqZero_3 hl existsDenCast
  generalize hH : sumIdentity_11 t = h at hh ⊢
  have hp : h + 1 + k < p := by
    have : (h : ℝ) + 1 + k < p := by linarith [logBound.par.lp]
    exact_mod_cast this
  have k3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith [pow_pos t0 7]
    exact_mod_cast this
  obtain ⟨hc', hc, hd⟩ := injectiveNeAdd (AlgebraicClosure (ZMod p)) hp
  have mvPolynomialInProof : (0 : ℝ) < k := by positivity
  set c' : Fin k → ℤ := fun i => ((i : ℕ) : ℤ) + 1
  set z : Fin k → V.M.F := fun i => q (c' i)
  set g : ℤ → V.M.F := hZImpl p c' z
  have hz : ∑ i, radius (z i) = k * ν := by simp [z, fun σ => (evalEqZero_3 σ).1]
  have hTest : ∀ σ, radius (g σ) = radius (g 0) := fun σ => by
    simp only [g, onePointIdentity_48]
    exact sqEqSqValueNonnegEq p _ _ _ _
  refine ⟨fun σ => (k : ℝ≥0)⁻¹ • g σ, (k : ℝ)⁻¹ * radius (g 0), fun σ => ?_⟩
  obtain ⟨hq, -, hg⟩ := evalEqZero_3 σ
  obtain ⟨low, isOpenMemTarget⟩ := hg (g σ) rfl
  have sqrtLog_7 : radius ((k : ℝ≥0)⁻¹ • g σ) = (k : ℝ)⁻¹ * radius (g σ) := by rw [valuationIdentity_3]; simp
  have hdist : dist ((k : ℝ≥0)⁻¹ • g σ) (q σ) ≤ 3 / t := by
    have e : q σ = (k : ℝ≥0)⁻¹ • ((k : ℝ≥0) • q σ) := by
      rw [smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    rw [e, RadialMetricAction.distIdentity]
    calc ((k : ℝ≥0)⁻¹ : ℝ) * dist (g σ) ((k : ℝ≥0) • q σ) ≤ (k : ℝ)⁻¹ * (3 * l / t) := by
          push_cast; gcongr
      _ = 3 / t * (l / k) := by ring
      _ ≤ 3 / t := mul_le_of_le_one_right (by positivity) ((div_le_one mvPolynomialInProof).2 hl)
  refine ⟨by rw [sqrtLog_7, hTest], hdist, fun a ha => ?_⟩
  set G := radius (g σ) with hG
  have EvalEvalCondition : 0 ≤ G := valueNonneg _
  rw [← hTest σ, ← hG]
  have key : k * ν - G ≤ sumIdentity_22 η l / (ν - 1) := by
    have xNeZeroIsHomogeneousXNotMem : 0 ≤ k * ν - G := by linarith [(sumBound_9 p hc' z σ).trans_eq hz]
    have valuationIff_2 : ν - (k : ℝ)⁻¹ * G ≤ 3 / t := by
      have := TranscendentalAevalCondition.subLeDist_9 (q σ) ((k : ℝ≥0)⁻¹ • g σ)
      rw [hq, sqrtLog_7, dist_comm] at this
      exact (le_abs_self _).trans (this.trans hdist)
    have t3Impl : 3 / t ≤ 2 := by rw [div_le_iff₀ t0]; linarith [logBound.factorialBound]
    have hEBound_2 : k * (ν - 2) ≤ G := by
      have : k * (ν - (k : ℝ)⁻¹ * G) ≤ k * 2 := mul_le_mul_of_nonneg_left (by linarith) mvPolynomialInProof.le
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ mvPolynomialInProof.ne', one_mul] at this
      linarith
    rw [le_div_iff₀ (by linarith)]
    have : 2 * k * ((k * ν - G) * (ν - 1)) ≤ 2 * k * sumIdentity_22 η l := by
      nlinarith [mul_le_mul_of_nonneg_left (show 2 * k * (ν - 1) ≤ k * ν + G by linarith) xNeZeroIsHomogeneousXNotMem]
    exact le_of_mul_le_mul_left this (by positivity)
  have disjointSpan : Disjoint (onePoint_29 (AlgebraicClosure (ZMod p)) (existsIdealMvPolynomial (h + 2))) (onePoint_29 _ c') := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [onePoint_29, Finset.mem_image, Finset.mem_univ, true_and] at hx hx'
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨i, e⟩ := hx'
    exact hd i v (OnePoint.coe_injective e)
  have test := Ultralimits.distLeMatrix_3 p V.mass _ _ disjointSpan (by rw [onePointEqK hc']; exact k3)
      (onePoint_5 (existsIdealMvPolynomial (h + 2)) a)
    (fun _ => 0) (onePoint_5 c' z)
    (fun v => ⟨onePointEqZero_2 ha v, L2Filtration.valueEqZero_6, onePointEqZero_2 (fun i => (evalEqZero_3 _).2.1) v⟩)
        (k : ℝ≥0)
    (by rw [onePointEqK hc']; simp) ((σ : AlgebraicClosure (ZMod p)) : OnePoint _)
  have hz' : ∑ v ∈ onePoint_29 _ c', radius (onePoint_5 c' z v) = k * ν := by
    rw [onePointIdentity_37 hc', ← hz]
    exact Finset.sum_congr rfl fun i _ => congrArg radius (onePointIdentity_43 hc' z i)
  simp only [boxEqTop, matrixEqZero, Finset.sum_const_zero, add_zero, onePointIdentity_37 hc,
      onePointIdentity_43 hc, hz',
    ← onePointIdentity_48] at test
  change ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v)) * G) - G *
      (k * ν - G) ≤
    conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) at test
  change _ ≤ conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) ((k : ℝ≥0)⁻¹ • g σ)
  rw [matrixIdentity_2]
  have e : ∑ v, (G ^ 2 / ((k : ℝ≥0) : ℝ) - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v)) * G) =
      G * ∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by push_cast; ring
  rw [e] at test
  have main : G * (∑ v, ((k : ℝ)⁻¹ * G - dist (a v) ((k : ℝ≥0)⁻¹ • g (existsIdealMvPolynomial (h + 2) v))) - sumIdentity_22
      η l / (ν - 1))
      ≤ conePairing (hZImpl p (existsIdealMvPolynomial (h + 2)) a σ) (g σ) := by
    nlinarith [mul_le_mul_of_nonneg_left key EvalEvalCondition]
  push_cast
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left main (by positivity)

end Arithmetic.E.WidthExponentTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)

namespace ArithmeticCondition_90

variable {X : Type*} [MetricSpace X] [RadialMetricAction X]

theorem distBound_15 (x y : X) : radius x ≤ radius y + dist x y := by
  unfold radius
  linarith [dist_triangle x y 0]

theorem matrixLeMul_10 (x y : X) : conePairing x y ≤ radius x * radius y := by
  have h₁ := distBound_15 x y
  have h₂ := distBound_15 y x
  rw [dist_comm] at h₂
  have h₃ : 0 ≤ (dist x y - (radius x - radius y)) * (dist x y + (radius x - radius y)) :=
    mul_nonneg (by linarith) (by linarith)
  unfold conePairing
  nlinarith

end ArithmeticCondition_90

open ArithmeticCondition_90 in
theorem htposFactorialBound : ArithmeticCondition_90 := by
  intro hT hH p _ _ V n t η l ν r e r₀ q y a σ hR hν hq he hvImpl
  obtain ⟨γ, μ, hγ⟩ := hT hR (by linarith) hq
  have htposImpl : (0 : ℝ) < t := by linarith [hR.factorialBound]
  have hDivEqMulInvIdentity : 3 / t ≤ 1 := by rw [div_le_one htposImpl]; linarith [hR.factorialBound]
  have hDist_7 : 0 ≤ 3 / t := by positivity
  have hμ : ν - 3 / t ≤ μ := by
    have h := distBound_15 (q σ) (γ σ)
    rw [(hq σ).1, (hγ σ).1, dist_comm] at h
    linarith [(hγ σ).2.1]
  have hMinpolyIdentity_3 : 0 < μ := by linarith
  have hS : ∑ v, (μ - dist (a v) (γ (existsIdealMvPolynomial _ v))) - sumIdentity_22 η l / (ν - 1) ≤
      radius (hZImpl p (existsIdealMvPolynomial _) a σ) := by
    have h := ((hγ σ).2.2 a fun v => (hvImpl v).2.2.1).trans (matrixLeMul_10 _ _)
    rw [(hγ σ).1, mul_comm (radius _)] at h
    exact le_of_mul_le_mul_left h hMinpolyIdentity_3
  have elimNode : ∀ v, radius (a v) - μ + dist (a v) (γ (existsIdealMvPolynomial _ v)) ≤
      if (v : ℕ) < 2 then 2 * e + 2 * r₀ else e ^ 2 / ν + 2 * r₀ := by
    intro v
    obtain ⟨hy, hyqImpl, -, ha⟩ := hvImpl v
    obtain ⟨hSumIdentity_4, hDist_13, -⟩ := hγ (existsIdealMvPolynomial _ v)
    have hqnImpl := (hq (existsIdealMvPolynomial _ v)).1
    have hDistEqBy_4 : dist (y v) (γ (existsIdealMvPolynomial _ v)) ≤ e - 1 + 3 / t := by
      linarith [dist_triangle (y v) (q (existsIdealMvPolynomial _ v)) (γ (existsIdealMvPolynomial _ v)),
          dist_comm (q (existsIdealMvPolynomial _ v)) (γ (existsIdealMvPolynomial _ v))]
    have hay := distBound_15 (a v) (ncardCard v • y v)
    have hDistTriangleIdentity := dist_triangle (a v) (ncardCard v • y v) (γ (existsIdealMvPolynomial _ v))
    unfold ncardCard at hay hDistTriangleIdentity ha
    split_ifs at hay hDistTriangleIdentity ha ⊢ with hv2Impl
    · rw [one_smul] at hay hDistTriangleIdentity ha
      have hr := distBound_15 (y v) (q (existsIdealMvPolynomial _ v))
      rw [hy, hqnImpl] at hr
      rw [hy] at hay
      linarith
    · have hExpBound_9 := hH (γ (existsIdealMvPolynomial _ v)) (y v) e ν (by linarith) (by linarith) (by rw [hSumIdentity_4]; linarith)
      rw [RadialMetricAction.valuationIdentity_3, hy] at hay
      rw [hy] at hExpBound_9
      push_cast at hay hExpBound_9
      linarith
  have hsum : ∑ v : Fin (sumIdentity_11 t + 2), (radius (a v) - μ + dist (a v) (γ (existsIdealMvPolynomial _ v))) ≤
      2 * (2 * e + 2 * r₀) + sumIdentity_11 t * (e ^ 2 / ν + 2 * r₀) := by
    refine (Finset.sum_le_sum fun v _ => elimNode v).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have hsplit : ∑ v, radius (a v) - ∑ v, (μ - dist (a v) (γ (existsIdealMvPolynomial _ v))) =
      ∑ v, (radius (a v) - μ + dist (a v) (γ (existsIdealMvPolynomial _ v))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hPowLeJ_5 : sumIdentity_36 t η l ν e (2 * r₀) =
      sumIdentity_22 η l / (ν - 1) + (2 * (2 * e + 2 * r₀) + sumIdentity_11 t * (e ^ 2 / ν + 2 * r₀)) := by
    unfold sumIdentity_36
    ring
  rw [hPowLeJ_5]
  linarith

end Arithmetic.E.WidthExponentTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial)

namespace PrimeNeZeroCondition_56

section Field
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p]
  [PerfectRing K p]

theorem labOnePointEq {k : ℕ} {c : Fin (k + 2) → ℤ} (hc : Function.Injective fun i => (c i : K))
    (z : Fin (k + 2) → M.F) (hz : ∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → z v = 0) (s : ℤ) :
    hZImpl p c z s = z 0 ⊞₂ z 1 := by
  classical
  have lab : ∀ i, (if h : ∃ j, ((c j : K) : OnePoint K) =
      ((c i : K) : OnePoint K) then z h.choose else 0) =
      z i := fun i => by
    have h : ∃ j, ((c j : K) : OnePoint K) = ((c i : K) : OnePoint K) := ⟨i, rfl⟩
    simp only [dite_eq_left h]
    rw [hc (OnePoint.coe_injective h.choose_spec)]
  have ne : ((c 0 : K) : OnePoint K) ≠ ((c 1 : K) : OnePoint K) := fun e => by
    have := hc (OnePoint.coe_injective e)
    simp at this
  unfold hZImpl
  rw [offRangeConditionEq (N := {((c 0 : K) : OnePoint K), ((c 1 : K) : OnePoint K)}) p]
  · refine Eq.trans ?_ (congrArg₂ (· ⊞₂ ·) (lab 0) (lab 1))
    convert injInjectiveEq p _ _ ne
  · intro v hvImpl
    rcases Finset.mem_insert.1 hvImpl with rfl | hvImpl
    · exact Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
    · rw [Finset.mem_singleton.1 hvImpl]
      exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, rfl⟩
  · intro v hvImpl hn
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hvImpl
    rw [lab]
    refine hz i ?_
    by_contra hi
    have : i = 0 ∨ i = 1 := by
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]
      omega
    rcases this with rfl | rfl <;> simp at hn
end Field

end PrimeNeZeroCondition_56

open PrimeNeZeroCondition_56 in
theorem algebraicClosureZMod_3 : PrimeNeZeroCondition_56 := by
  intro p _ _ V k z r σ hk hz
  have hc := TranscendentalAevalCondition.injectiveGtOnePoint (AlgebraicClosure (ZMod p)) p hk
  let z' : Fin (k + 2) → V.M.F := fun v => if 2 ≤ (v : ℕ) then 0 else z v
  have two : hZImpl p (existsIdealMvPolynomial _) z' σ = z 0 ⊞₂ z 1 := by
    rw [labOnePointEq p hc z' (fun v hvImpl => ite_eq_left_iff.2 fun h => absurd hvImpl h) σ]
    simp [z']
  rw [← two]
  refine (distBound_19 p hc z z' σ).trans ?_
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  have signIdentity : ∀ i : Fin k, dist (z i.succ.succ) (z' i.succ.succ) ≤ r := fun i => by
    simp only [z', Fin.val_succ, le_add_iff_nonneg_left, zero_le, ite_true]
    exact hz _ (by simp)
  have sum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => signIdentity i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum
  simp only [z', Fin.val_zero, Fin.val_succ]
  simp only [show ¬ 2 ≤ 0 from by omega, show ¬ 2 ≤ 0 + 1 from by omega, ite_false, dist_self,
                                                                    zero_add]
  exact sum

end Arithmetic.E.WidthExponentTheory

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

namespace SubringArithmeticCondition_7

theorem minEqQ (k : ℕ) : ∑ v : Fin (k + 2), (ncardCard v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [ncardCard, Fin.val_succ]
  ring

end SubringArithmeticCondition_7

theorem arithmeticLeRfl_4 : SubringArithmeticCondition_7 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj hPowBound_73 hPowBound_75
  have ok := hs.ok
  obtain ⟨C', rfl, prodMulDistribHprod⟩ := Arithmetic.ScaleRegime.isRatBound (C₀ := 10) hA le_rfl 1
      (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  have prodMulDistribHprod := Arithmetic.ScaleRegime.iffSubIffSubring.1 prodMulDistribHprod s ok
  have hw := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.arithmeticSubIff_2 s ok
  have h8Impl := Arithmetic.ScaleRegime.iffSubIffSubring.1 (Arithmetic.ScaleRegime.aevalIdentity_9 8 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))
    (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s ok
  obtain ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.lamBound_2 s ok
  rw [pow_one] at h8Impl
  have hlo : 0 ≤ lo (Arithmetic.ScaleRegime.subringMembership s) s.lam := by linarith [hw.mulBoundInProof_2]
  have e : (toNNRealSubmodule_2 (Arithmetic.ScaleRegime.subringMembership s) s.lam : ℝ) = lo (Arithmetic.ScaleRegime.subringMembership s) s.lam :=
      Real.coe_toNNReal _ hlo
  have hJImpl : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod U.y₁ U.y₂ _ _ _ _ U.isRatInProof_4 U.isRatInProof_5 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := toNNRealSubmodule_2 (Arithmetic.ScaleRegime.subringMembership s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (Arithmetic.ScaleRegime.sumIffAeval s + 1 + (Arithmetic.ScaleRegime.sumIffAeval s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (sumIdentity_11 (Arithmetic.ScaleRegime.sumIffAeval s) + 2), ∃ u, A.IsFiniteStepGenerated u ∧ StepStepConditionCondition u 1 R ∧
      d.D u ≤ ncardCard v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (ncardCard v • c • w) ≤
          2 ∧ |u.firstMoment| ≤ 2 := by
    intro v
    have hvImpl : (ncardCard v : ℝ) ≤ 1 := by unfold ncardCard; split_ifs <;> norm_num
    obtain ⟨u, fin, cellInProof, hD, isOpenMemTarget, mean⟩ := (hz.smul hA (ncardCard v)).inlBound hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (Arithmetic.ScaleRegime.sumIffAeval s + 1 + (Arithmetic.ScaleRegime.sumIffAeval s + 1) + 1) := by positivity
        nlinarith [(ncardCard v).2])
    exact ⟨u, fin, cellInProof, hD, by simpa using isOpenMemTarget, by simpa using mean⟩
  choose u fin cellInProof hD isOpenMemTarget mean using round
  have spanUniv_33 : ∀ v, (ncardCard v • U.g v • c • w).firstMoment = 0 := fun v => by
    rw [L2Filtration.mulIdentity_2, (actIndEq _ _).2, hz.mean, mul_zero]
  have valuationAlgebraMap_5 : ∀ v, dist (U.g v • u v) (ncardCard v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (ncardCard v), _root_.dist_smul]
    exact isOpenMemTarget v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, radius (c • w), ?_, fun v => ⟨(fin v).valuationStrictBound _,
    supportMonomialIff.1 ((stepCondition_3 (U.g v)).2 (cellInProof v)), by
      rw [(actIndEq _ _).2]; exact mean v, by
        rw [radius, radius, ← _root_.dist_smul (U.g v) (c • w) 0, valueEqZero_4], valuationAlgebraMap_5 v,
    (distBound_2 (subEqOne A) _ (spanUniv_33 v)).1.trans (valuationAlgebraMap_5 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.actNatAbsEq _ (fin v)
      _ ≤ ∑ v, (ncardCard v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) :=
          Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, SubringArithmeticCondition_7.minEqQ, e, disjointUnionImpl]
        push_cast
        ring
  · have hti : lo (Arithmetic.ScaleRegime.subringMembership s) s.lam * s.tiImpl 1 ≤ 1 := by
      rw [Sc.tiImpl, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.leRfl_3.depGt U.lift₂).depGt hred).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [resIdentity_7]
    refine TranscendentalAevalCondition.distBound_48 (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.locInProof_12 U.locInProof_4 (fun E E' hE hEImpl => ?_) _
        (U.hat p v).1
      (U.hat p v).2
    rw [TranscendentalAevalCondition.lab, LamDenseIsDenseLamData.isometryDistEqEq, LamDenseIsDenseLamData.coneIdentityMatrixEq, ArithmeticGaussianGeometry.resIdentity, RadialMetricAction.distIdentity, e]
    have h₄ := (dist_triangle _ _ _).trans
        (add_le_add h₃ (distBound _ _ ((𝒮 p).evalEqZero_2 ((𝒮 p).T.ValuationMvPolynomialCondition j 1 E))
      ((𝒮 p).evalEqZero_2 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' hEImpl]

end Arithmetic.E.WidthExponentTheory

end

end
