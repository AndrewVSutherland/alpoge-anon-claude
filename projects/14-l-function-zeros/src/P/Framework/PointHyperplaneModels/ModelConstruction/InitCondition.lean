module

public import P.Framework.PointHyperplaneModels.ModelConstruction.IcoIsAlgClosed

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
open RadialMetricAction IsCompleteCAT0 PointHyperplaneModel
section initInProof_6
variable {p : ℕ} [Fact p.Prime]
theorem tLeMul {t μ : ℝ} (ht : 0 < t) (hμ : 0 < μ) :
    t ≤ BoundedWeight.logbPrime_2 p t μ ∧ BoundedWeight.logbPrime_2 p t μ < p * t := by
  have hq : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have e := Real.rpow_logb (by linarith) hq.ne' (div_pos ht hμ)
  have h₁ := Real.rpow_le_rpow_of_exponent_le hq.le (Int.le_ceil (Real.logb p (t / μ)))
  have h₂ := Real.rpow_lt_rpow_of_exponent_lt hq (Int.ceil_lt_add_one (Real.logb p (t / μ)))
  rw [Real.rpow_intCast, e] at h₁
  rw [Real.rpow_intCast, Real.rpow_add_one (by linarith), e] at h₂
  simp only [BoundedWeight.logbPrime_2, ht.ne', ↓reduceIte]
  have h₃ : μ * ((t / μ) * p) = p * t := by field_simp
  exact ⟨(div_le_iff₀' hμ).1 h₁, by nlinarith⟩
theorem icoCoeToNNReal (γ : BoundedWeight (p := p)) {μ : ℝ} (hμ : μ ∈ Ico (1 : ℝ) p) :
    (γ.primeLogbPrime.1 μ : ℝ) = BoundedWeight.logbPrime_2 p (γ.1 μ) μ := by
  refine Real.coe_toNNReal _ ?_
  unfold BoundedWeight.logbPrime_2; split_ifs
  exacts [le_rfl, mul_nonneg (by linarith [hμ.1]) (zpow_nonneg (Nat.cast_nonneg _) _)]
theorem exactsInl (γ : BoundedWeight (p := p)) : icoIsAlgClosed γ.primeLogbPrime := fun μ hμ => by
  have h := icoCoeToNNReal γ hμ
  unfold BoundedWeight.logbPrime_2 at h; split_ifs at h
  exacts [.inl (by exact_mod_cast h), .inr ⟨_, h⟩]
theorem icoSmul (γ : BoundedWeight (p := p)) (μ : ℝ) (hμ : μ ∈ Ico (1 : ℝ) p) :
    γ.primeLogbPrime.1 μ ≤ (γ.smul p).1 μ ∧ (γ.smul p).1 μ ≤ p * γ.primeLogbPrime.1 μ := by
  rw [← NNReal.coe_le_coe, ← NNReal.coe_le_coe, mulIdentity_129, NNReal.coe_mul, NNReal.coe_mul,
    icoCoeToNNReal γ hμ, NNReal.coe_natCast]
  rcases (γ.1 μ).coe_nonneg.eq_or_lt with h0 | h0
  · simp [← h0, BoundedWeight.logbPrime_2]
  · have h := tLeMul (p := p) h0 (one_pos.trans_le hμ.1)
    exact ⟨by linarith, mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg p)⟩
end initInProof_6
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {X : PointHyperplaneModel a} {B : SpectralRepresentation X}
theorem constInProof_11 {l : ℝ≥0} (hl : LogbPrimePrimeCondition p B.m l) : ∀ᵐ μ ∂B.m,
    (BoundedWeight.const (p := p) l).primeLogbPrime.1 μ < ((BoundedWeight.const (p := p) l).smul p).1 μ ∧
      ((BoundedWeight.const (p := p) l).smul p).1 μ < p * (BoundedWeight.const (p := p) l).primeLogbPrime.1 μ := by
  filter_upwards [icoMembership B, measure_eq_zero_iff_ae_notMem.1 hl.2] with μ hμ hNeInProof
  have h := tLeMul (p := p) (NNReal.coe_pos.2 hl.1) (one_pos.trans_le hμ.1)
  have hne' : BoundedWeight.logbPrime_2 p l μ ≠ l := hNeInProof
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_lt_coe, mulIdentity_129, NNReal.coe_mul, NNReal.coe_mul,
    icoCoeToNNReal _ hμ, NNReal.coe_natCast]
  exact ⟨h.2, mul_lt_mul_of_pos_left (h.1.lt_of_ne hne'.symm)
    (Nat.cast_pos.2 (Fact.out : p.Prime).pos)⟩
def existsSubmoduleAnalyticAt (a : Action (eventuallyFixingGL p) M) (z₀ : M.F) (s : OnePoint (ZMod p)) : M.F := a.smul (onePointZMod_29 s) z₀
variable {z₀ : M.F}
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem matrixIdentity_836 (W : PointHyperplaneModel a) (s) : conePairing (existsSubmoduleAnalyticAt a z₀ s) (W.F (pointVector s)) = conePairing z₀ (W.f 0) ∧
    conePairing (existsSubmoduleAnalyticAt a z₀ s) (W.F (evalEqZero_13 s)) = conePairing z₀ (W.f 1) ∧
      conePairing (existsSubmoduleAnalyticAt a z₀ s) (W.H (pointCovector s)) = conePairing z₀ (W.h 1) := by
  have hF : ∀ i, W.F ((onePointZMod_29 s).1 (e p i)) = a.smul (onePointZMod_29 s) (W.f i) := fun i =>
    (W.smul_F _ _ (valueNeZero_3 i)).symm
  have hH : W.H (pointCovector s) = a.smul (onePointZMod_29 s) (W.h 1) := by
    rw [W.smul_H _ _ (eventuallyGtAtTopMono 1), ← finsuppLapplyIdentity_8 s]
  simp only [existsSubmoduleAnalyticAt, ← onePointZModEq s, ← onePointZModEq_2 s, hF, hH, Action.smul, matrixIdentity_20, and_self]
def InitCondition (B : SpectralRepresentation X) (z₀ : M.F) : Prop :=
  ∀ δ, conePairing z₀ ((B.ofWeight δ).f 1) = 0 ∧ conePairing z₀ ((B.ofWeight δ).h 1) = 0
theorem InitCondition.onePointInfinite (h : InitCondition B z₀) : OnePointZModCondition B (existsSubmoduleAnalyticAt a z₀) := fun δ s =>
  ⟨(matrixIdentity_836 _ s).2.1.trans (h δ).1, (matrixIdentity_836 _ s).2.2.trans (h δ).2⟩
theorem InitCondition.initEqAdd (h : InitCondition B z₀) (c ψ) : setoidSmul (existsSubmoduleAnalyticAt a z₀) c (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)) ψ =
    (p + 1) * (conePairing z₀ ((B.ofWeight ψ).f 0) - pairing (B.ofWeight ψ) (B.ofWeight c)) := by
  have hs : ∀ s, conePairing ((MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)).d.mapFiltration (existsSubmoduleAnalyticAt a z₀ s))
      ((MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)).d.mapFiltration (B.ofWeight ψ).V) = conePairing z₀ ((B.ofWeight ψ).f 0) := fun s =>
    (h.onePointInfinite.topSetoidMembershipEq _ ψ s).trans (matrixIdentity_836 _ s).1
  rw [setoidSmul, cardOnePoint, Finset.sum_congr rfl fun s _ => hs s, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, onePointIdentity, mul_sub]
theorem powIdentity_98 (c) : linearIndependentInProof B (existsSubmoduleAnalyticAt a z₀) c =
    ((p + 1) ^ 2 * radius z₀ ^ 2 - matrixInProof_54 (existsSubmoduleAnalyticAt a z₀) ^ 2) / 2 - p * radius ((B.ofWeight c).f 0) ^ 2 := by
  rw [linearIndependentInProof, Finset.sum_congr rfl fun s _ => by rw [existsSubmoduleAnalyticAt, Action.smul, coneIdentity_4], Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, onePointIdentity]
  ring
variable [IsAlgClosed K] (hM : M.mass = 1) (h : InitCondition B z₀)
include hM h
theorem InitCondition.exactsInlIcoSmul (γ : BoundedWeight (p := p)) : p * ((p + 1) * (conePairing z₀ ((B.ofWeight γ).f 0) -
    pairing (B.ofWeight γ) (B.ofWeight γ.primeLogbPrime))) ≤ linearIndependentInProof B (existsSubmoduleAnalyticAt a z₀) γ.primeLogbPrime := by
  have hb := icoLinearIndependent_2 hM h.onePointInfinite (exactsInl γ) (ψ := γ.smul p) (fun μ hμ => icoSmul γ μ hμ)
    (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
  rwa [setoidSmulIdentity, h.initEqAdd, NNReal.coe_natCast] at hb
variable {l : ℝ≥0} (hl : LogbPrimePrimeCondition p B.m l) {E : ℝ}
  (hE : E ≤ conePairing z₀ ((B.ofWeight (.const l)).f 0) - pairing (B.ofWeight (.const l)) (B.ofWeight (BoundedWeight.const l).primeLogbPrime))
  (hcap : linearIndependentInProof B (existsSubmoduleAnalyticAt a z₀) (BoundedWeight.const l).primeLogbPrime ≤ p * ((p + 1) * E))
include hl hE hcap
omit hE in
private theorem InitCondition.isOpenMemTarget {η : ℝ} (hη : 0 < η) : ∃ ε : ℝ, 0 < ε ∧ ε < p * l ∧ ∀ ψ : BoundedWeight (p := p),
    (∀ μ ∈ Ico (1 : ℝ) p, |(ψ.1 μ : ℝ) - p * l| ≤ ε) → NumberFieldFinrankCondition_5 B (existsSubmoduleAnalyticAt a z₀) (BoundedWeight.const l).primeLogbPrime ψ
      (p * ((p + 1) * E) + η * ε) := by
  have logHeightLeFinrank := icoLinearIndependent hM h.onePointInfinite (exactsInl _) (matrixInProof_953 := (BoundedWeight.const l).smul p)
    (fun μ hμ => icoSmul _ μ hμ) (constInProof_11 hl) hη
  obtain ⟨ε, hε, hε₀⟩ := (logHeightLeFinrank.and (Ioo_mem_nhdsGT (show (0 : ℝ) < p * l by
    have := (Fact.out : p.Prime).pos; have := hl.1; positivity))).exists
  exact ⟨ε, hε₀.1, hε₀.2, fun ψ hψ σ => ((hε ψ fun μ hμ => by
    rw [mulIdentity_129, NNReal.coe_mul, NNReal.coe_natCast]; exact hψ μ hμ) σ).trans (by linarith)⟩
private theorem InitCondition.aEqZero : E = 0 := by
  by_contra hE0
  have hAlgebraMapNeZero : (0 : ℝ) < l := hl.1
  have hA : 0 < (p + 1) * |E| := by have := abs_pos.2 hE0; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.isOpenMemTarget hM hl hcap (η := (p + 1) * |E| / (2 * l)) (by positivity)
  set τ : ℝ≥0 := ⟨ε / l, by positivity⟩
  have hτ : (τ : ℝ) * l = ε := div_mul_cancel₀ _ hAlgebraMapNeZero.ne'
  have hCoreEqBy : τ ≤ p := by
    rw [← NNReal.coe_le_coe, NNReal.coe_natCast]; exact (div_le_iff₀ hAlgebraMapNeZero).2 hεp.le
  have key : ∀ s : ℝ≥0, |(s : ℝ) - p| ≤ τ →
      s * ((p + 1) * E) ≤ p * ((p + 1) * E) + (p + 1) * |E| * τ / 2 :=
    fun s hs => by
    have h₁ := hb ((BoundedWeight.const l).smul s) (fun μ _ => by
      simp only [mulIdentity_129, NNReal.coe_mul]
      change |(s : ℝ) * l - p * l| ≤ ε
      rw [← hτ, show (s : ℝ) * l - p * l = (s - p) * l by ring, abs_mul, abs_of_pos hAlgebraMapNeZero]
      exact mul_le_mul_of_nonneg_right hs hAlgebraMapNeZero.le) (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
    rw [setoidSmulIdentity, h.initEqAdd, ← hτ] at h₁
    have e : (p + 1) * |E| / (2 * l) * (τ * l) = (p + 1) * |E| * τ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
      s.coe_nonneg]
  have h₁ := key (p + τ) (by simp)
  have h₂ := key (p - τ) (by rw [NNReal.coe_sub hCoreEqBy]; simp)
  rw [NNReal.coe_sub hCoreEqBy] at h₂
  push_cast at h₁ h₂
  have h₃ := mul_pos hA (show (0 : ℝ) < τ from div_pos hε hAlgebraMapNeZero)
  rcases abs_cases E with ⟨hEImpl, -⟩ | ⟨hEImpl, -⟩ <;> rw [hEImpl] at h₁ h₂ h₃ <;> nlinarith
theorem InitCondition.eNonpos : E ≤ 0 := (h.aEqZero hM hl hE hcap).le
theorem InitCondition.constNonneg :
    0 ≤ setoidSmul (existsSubmoduleAnalyticAt a z₀) (BoundedWeight.const l).primeLogbPrime (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)) (BoundedWeight.const l).primeLogbPrime := by
  set c := (BoundedWeight.const (p := p) l).primeLogbPrime
  set N := setoidSmul (existsSubmoduleAnalyticAt a z₀) c (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B)) c
  by_contra! hN
  have hplImpl : (0 : ℝ) < p * l := by have := (Fact.out : p.Prime).pos; have := hl.1; positivity
  obtain ⟨ε, hε, hεp, hb⟩ := h.isOpenMemTarget hM hl hcap (η := -N / (2 * (p * l)))
    (by have := neg_pos.2 hN; positivity)
  set τ : ℝ≥0 := ⟨ε / (p * l), by positivity⟩
  have hτ : (τ : ℝ) * (p * l) = ε := div_mul_cancel₀ _ hplImpl.ne'
  have hcle : ∀ μ ∈ Ico (1 : ℝ) p, (c.1 μ : ℝ) ≤ p * l := fun μ hμ => by
    have h₁ := NNReal.coe_le_coe.2 (icoSmul (BoundedWeight.const l) μ hμ).1
    rwa [mulIdentity_129, NNReal.coe_mul, NNReal.coe_natCast] at h₁
  have hle : ∀ μ ∈ Ico (1 : ℝ) p, (c.smul τ).1 μ ≤ ((BoundedWeight.const (p := p) l).smul p).1 μ :=
    fun μ hμ => by
    have h₁ : (τ : ℝ) * c.1 μ ≤ p * l := by
      nlinarith [mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg]
    rwa [← NNReal.coe_le_coe, mulIdentity_129, mulIdentity_129, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_natCast]
  have hs := icoBoxCondition B (matrixInProof_953 := ((BoundedWeight.const l).smul p).logbPrime (c.smul τ)) (ψ₁ := c.smul τ)
    (ψ := (BoundedWeight.const l).smul p) fun μ hμ => (tsub_add_cancel_of_le (hle μ hμ)).symm
  have h₁ := (hb (((BoundedWeight.const l).smul p).logbPrime (c.smul τ)) fun μ hμ => by
    rw [icoMeasurable, NNReal.coe_sub (hle μ hμ), mulIdentity_129, mulIdentity_129, NNReal.coe_mul,
      NNReal.coe_mul, NNReal.coe_natCast]
    change |(p : ℝ) * l - τ * c.1 μ - p * l| ≤ ε
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (by positivity), ← hτ]
    exact mul_le_mul_of_nonneg_left (hcle μ hμ) τ.coe_nonneg).eNNRealBound hs
    (MvPolynomialSmallAevalIsLeftData.init (setoidInProof_15 B))
  rw [setoidSmulIdentity, setoidSmulIdentity, h.initEqAdd c (BoundedWeight.const l), NNReal.coe_natCast, ← hτ] at h₁
  change _ ≤ _ + _ + τ * N at h₁
  have e : -N / (2 * (p * l)) * (τ * (p * l)) = -N * τ / 2 := by
    rw [div_mul_eq_mul_div, show -N * (τ * (p * l)) = -N * τ * (p * l) by ring,
      mul_div_mul_right _ _ hplImpl.ne']
  nlinarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ p + 1))
    (Nat.cast_nonneg (α := ℝ) p), mul_pos (neg_pos.2 hN) (show (0 : ℝ) < τ from div_pos hε hplImpl)]
theorem InitCondition.constEqZero_5 : radius ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 0) ^ 2 ≤
    conePairing z₀ ((B.ofWeight (BoundedWeight.const l).primeLogbPrime).f 0) ∧ E = 0 := by
  have hN := h.constNonneg hM hl hE hcap
  rw [h.initEqAdd, pairing, matrixEqPow] at hN
  exact ⟨by nlinarith [show (0 : ℝ) < p + 1 by positivity], h.aEqZero hM hl hE hcap⟩
end ArithmeticProofFramework.ResidueGeometry.PerfectRingOnePointTheory
