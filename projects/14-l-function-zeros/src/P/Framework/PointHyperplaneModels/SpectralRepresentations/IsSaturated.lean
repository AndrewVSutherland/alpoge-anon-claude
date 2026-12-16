module

public import P.Framework.PointHyperplaneModels.SpectralRepresentations.FibHW

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal NNRat BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
open RadialMetricAction IsCompleteCAT0 BinaryForms PointHyperplaneModel
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {G P Q R Y : PointHyperplaneModel a}
theorem xStrictBound {x y : ℝ≥0} (h : x < y) : ∃ r : ℚ≥0, x < r ∧ (r : ℝ≥0) < y := by
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hq : (0 : ℚ) ≤ q := by exact_mod_cast x.2.trans h₁.le
  have e : (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = q := by
    rw [show (((q.toNNRat : ℚ≥0) : ℝ≥0) : ℝ) = ((q.toNNRat : ℚ≥0) : ℝ) from
      map_nnratCast NNReal.toRealHom _, ← Rat.cast_nnratCast, Rat.coe_toNNRat q hq]
  refine ⟨q.toNNRat, ?_, ?_⟩ <;> rw [← NNReal.coe_lt_coe, e] <;> assumption
def SatCondition (P R : PointHyperplaneModel a) (θ σ : ℝ≥0) : Prop :=
  ∀ (G : PointHyperplaneModel a) (c : ℝ≥0), Le G (c • R) → Compatible P G → θ * pairing P G ≤ σ * pairing R G
theorem SatCondition.mono {θ σ θ' σ' : ℝ≥0} (h : SatCondition P R θ σ) (hθ : θ' ≤ θ) (hσ : σ ≤ σ') :
    SatCondition P R θ' σ' := by
  intro G c hG hPG
  nlinarith [h G c hG hPG, hPG.valueNonneg_57, (mulIdentityPowEqZeroIff hG).symm.valueNonneg_57,
    NNReal.coe_le_coe.2 hθ, NNReal.coe_le_coe.2 hσ]
def IsSaturatedImpl (P R : PointHyperplaneModel a) : Prop :=
  ∀ s t : ℚ≥0, ∃ Y Q : PointHyperplaneModel a,
    IsBoxSum ((s : ℝ≥0) • P) ((t : ℝ≥0) • R) Y ∧ ExpSymCondition Y Q ∧ Compatible P Q ∧ Compatible R Q
variable [IsAlgClosed K] (hM : M.mass = 1)
include hM
theorem smulMulIdentity (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R) {θ σ : ℝ≥0}
    (hle : Le (θ • P) R) (h₁ : θ ≤ σ) (h₂ : 2 ≤ σ + p * θ) : SatCondition P R θ σ := by
  intro G c hG hPG
  have isOfFinAddOrderInProof_5 := (mulIdentityPowEqZeroIff hG).symm
  have ha := mulLeSubmonoid hM hR hP h hG
  have hT := submonoidBound_2 (A := (θ * 2) • P) (B := (2 : ℝ≥0) • R) (C := (θ * ((p : ℝ≥0) + 1)) • R)
    (h.smul _ _) (R.topConstSmul.smul _ _) (h.smul _ _) G
  have e : submonoidInProof_7 (θ • (2 : ℝ≥0) • P) ((2 : ℝ≥0) • R) G = 2 * submonoidInProof_7 (θ • P) R G := by
    rw [PointHyperplaneModel.mulIdentity_29, mul_comm, ← PointHyperplaneModel.mulIdentity_29, submonoidIdentity_4]; norm_num
  rw [← PointHyperplaneModel.mulIdentity_29 θ, ← PointHyperplaneModel.mulIdentity_29 θ, submonoidIdentity_4, e, submonoidIdentity (θ • P),
    submonoidEqSub hle (xIdentitySmul hPG θ) isOfFinAddOrderInProof_5, mulIdentity_49,
    PointHyperplaneModel.mulIdentity_29 θ, submonoidEqMul_2 isOfFinAddOrderInProof_5] at hT
  have hMulEqMulNonneg_14 : (θ : ℝ) ≤ σ := h₁
  have h2 : (2 : ℝ) ≤ σ + p * θ := by exact_mod_cast h₂
  have hmul := mul_le_mul_of_nonneg_left ha θ.2
  push_cast at hT hmul
  rcases le_total (2 : ℝ) (θ * (p + 1)) with hk | hk
  · rw [abs_of_nonpos (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right hMulEqMulNonneg_14 isOfFinAddOrderInProof_5.valueNonneg_57, hPG.valueNonneg_57]
  · rw [abs_of_nonneg (by linarith)] at hT
    nlinarith [mul_le_mul_of_nonneg_right h2 isOfFinAddOrderInProof_5.valueNonneg_57, hPG.valueNonneg_57]
theorem mulBoundInProof_227 {ε θ σ t : ℝ≥0} (h : Compatible P R) (hle : Le (θ • P) R) (hd : SatCondition P R θ σ)
    (hY : IsBoxSum ((ε * θ) • P) (t • R) Y) (hQ : ExpSymCondition Y Q) (hPQ : Compatible P Q) (extInProof_16 : Compatible R Q) :
    θ * (pairing Q P - pairing Y P) ≤ σ * (pairing Q R - pairing Y R) := by
  have hIndepIdentity := eNNRealBound hY (boxCondition_3 R ε t) (by rw [← PointHyperplaneModel.mulIdentity_29]; exact hle.smul ε)
  have hYBound := hY.topBoxCondition (xIdentitySmul P.topConstSmul _) (xIdentitySmul h.symm _)
  have hToNNRat := mulIdentityPowEqZeroIff hIndepIdentity
  obtain ⟨⟨G, hG⟩, hMulIdentity_19⟩ := ExpSymCondition.le hM hQ
  have emptyInProof_10 := hG.topBoxCondition_2 hToNNRat extInProof_16.symm
  have errInProof_16 := hG.topBoxCondition_2 hYBound hPQ.symm
  have hCoeffMemSubring : Le G (((p : ℝ≥0) * (ε + t)) • R) := by
    rw [← PointHyperplaneModel.mulIdentity_29]
    exact ((hCInProof_2 hG.symm).trans hMulIdentity_19 (boxCondition hG.1.symm _)).trans (hIndepIdentity.smul _)
      (boxCondition (boxCondition emptyInProof_10 _) _)
  have hD := hd G _ hCoeffMemSubring errInProof_16.symm
  rw [hG.tendstoGtAtTop_4 hYBound errInProof_16, hG.tendstoGtAtTop_4 hToNNRat emptyInProof_10, matrixIdentityEq_4 G P, matrixIdentityEq_4 G R]
  simpa using hD
theorem submonoidLePow {ε θ σ t : ℝ≥0} (hR : R.IsStarExtremal) (h : Compatible P R) (hle : Le (θ • P) R)
    (hd : SatCondition P R θ σ) (hε : 0 < ε) (ht : ε * σ + t = 1) (hY : IsBoxSum ((ε * θ) • P) (t • R) Y)
    (hQ : ExpSymCondition Y Q) (hPQ : Compatible P Q) (extInProof_16 : Compatible R Q) :
    2 * (p - 1) * submonoidInProof_7 (θ • P) (σ • R) R ≤ (p - 1) * (σ * pairing R R - θ * pairing P R) +
      ε * ((2 + (p + 1) / 2) * (σ ^ 2 * pairing R R - 2 * σ * θ * pairing P R + θ ^ 2 * pairing P P)) := by
  have hMulIdentity_318 := xIdentitySmul h (ε * θ)
  have hUnivEqCardUniv := xIdentitySmul R.topConstSmul t
  have hPP' := xIdentitySmul P.topConstSmul (ε * θ)
  have hNormIdentity_21 := xIdentitySmul h.symm t
  have hIndepIdentity := hY.topBoxCondition hMulIdentity_318 hUnivEqCardUniv
  have hYBound := hY.topBoxCondition hPP' hNormIdentity_21
  have iR := hY.tendstoGtAtTop_4 hMulIdentity_318 hUnivEqCardUniv
  have hEvalDistinctEqPull := hY.tendstoGtAtTop_4 hPP' hNormIdentity_21
  have logMvPolynomial := hY.tendstoGtAtTop_4 (xIdentitySmul hPQ _) (xIdentitySmul extInProof_16 _)
  have iY := hY.tendstoGtAtTop_4 (xIdentitySmul hYBound.symm _) (xIdentitySmul hIndepIdentity.symm _)
  simp only [mulIdentity_49] at iR hEvalDistinctEqPull logMvPolynomial iY
  rw [matrixIdentityEq_4 R P] at hEvalDistinctEqPull
  rw [matrixIdentityEq_4 P Q, matrixIdentityEq_4 R Q] at logMvPolynomial
  rw [matrixIdentityEq_4 P Y, hEvalDistinctEqPull, matrixIdentityEq_4 R Y, iR] at iY
  have hD := mulBoundInProof_227 hM h hle hd hY hQ hPQ extInProof_16
  have hb := powLeSubmonoid hR hIndepIdentity
  rw [mul_pow, distIdentity_57 hIndepIdentity, hQ.eq, completionIdentityEqPow hQ.compat] at hb
  have hRS : R.S ^ 2 ≤ completionIdentity R Q ^ 2 := pow_le_pow_left₀ (valueNonneg _) (completionIdentityBound hM R hQ.placeInProof) 2
  rw [completionIdentityEqPow extInProof_16, matrixIdentityEq_4 R Q] at hRS
  simp only [← tendstoGtAtTop_9] at hb hRS
  have hSupportEqBy_6 : IsBoxSum ((ε * σ) • R) (t • R) R := by
    simpa only [ht, PointHyperplaneModel.xIdentity_5] using boxCondition_3 R (ε * σ) t
  have hN : submonoidInProof_7 Y R R = ε * submonoidInProof_7 (θ • P) (σ • R) R := by
    rw [submonoidIdentity_3 hY hSupportEqBy_6 (h.smul _ _), ← PointHyperplaneModel.mulIdentity_29, ← PointHyperplaneModel.mulIdentity_29, submonoidIdentity_4]
  rw [hN] at hb
  have ht' : (t : ℝ) = 1 - ε * σ := by rw [← NNReal.coe_one, ← ht]; push_cast; ring
  push_cast at iR hEvalDistinctEqPull logMvPolynomial iY hD hb
  rw [ht'] at iR hEvalDistinctEqPull logMvPolynomial iY
  rw [iR, hEvalDistinctEqPull] at hD
  rw [iR, logMvPolynomial, iY] at hb
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (p + 1) * ε)
  nlinarith [mul_le_mul_of_nonneg_left hD (by positivity : (0 : ℝ) ≤ 2 * (p + 1) * ε), hb, hRS]
theorem linarSmulGe {θ σ : ℚ≥0} (hR : R.IsStarExtremal) (h : Compatible P R) (sat : IsSaturatedImpl P R)
    (hle : Le ((θ : ℝ≥0) • P) R) (hd : SatCondition P R θ σ) : Le ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) := by
  set C : ℝ := (2 + (p + 1) / 2) * ((σ : ℝ≥0) ^ 2 * pairing R R - 2 * (σ : ℝ≥0) * (θ : ℝ≥0) * pairing P R +
    (θ : ℝ≥0) ^ 2 * pairing P P)
  have key : ∀ ε : ℚ≥0, 0 < ε → ε * σ ≤ 1 → 2 * (p - 1) * submonoidInProof_7 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * pairing R R - (θ : ℝ≥0) * pairing P R) + (ε : ℝ≥0) * C := by
    intro ε hε hPowLePowIffLeftIdentity_2
    obtain ⟨Y, Q, hY, hQ, hPQ, extInProof_16⟩ := sat (ε * θ) (1 - ε * σ)
    rw [NNRat.cast_mul] at hY
    refine submonoidLePow hM hR h hle hd (by exact_mod_cast hε) ?_ hY hQ hPQ extInProof_16
    rw [← NNRat.cast_mul, ← NNRat.cast_add, add_tsub_cancel_of_le hPowLePowIffLeftIdentity_2, NNRat.cast_one]
  have hp : (1 : ℝ) ≤ p - 1 := by
    linarith [show (2 : ℝ) ≤ p by exact_mod_cast (Fact.out : p.Prime).two_le]
  have hlim : 2 * (p - 1) * submonoidInProof_7 ((θ : ℝ≥0) • P) ((σ : ℝ≥0) • R) R ≤
      (p - 1) * ((σ : ℝ≥0) * pairing R R - (θ : ℝ≥0) * pairing P R) := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (max (σ : ℝ) (|C| / δ))
    have hOrderOfIdentity : (σ : ℝ) < n := (le_max_left _ _).trans_lt hn
    have hn0Impl : (0 : ℝ) < n := (σ.cast_nonneg).trans_lt hOrderOfIdentity
    have hk := key (1 / n) (one_div_pos.2 (by exact_mod_cast hn0Impl)) (by
      rw [one_div, inv_mul_le_iff₀ (by exact_mod_cast hn0Impl), mul_one]; exact_mod_cast hOrderOfIdentity.le)
    have shortInProof_3 : (((1 / n : ℚ≥0) : ℝ≥0) : ℝ) * C ≤ |C| / n := by
      push_cast; rw [one_div_mul_eq_div]; gcongr; exact le_abs_self C
    have h3 : |C| / n < δ := by
      rw [div_lt_iff₀ hn0Impl]; linarith [(div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt hn)]
    linarith
  refine linar hle (h.smul _ _) (xIdentitySmul R.topConstSmul _) ?_
  rw [submonoidIdentity, mulIdentity_49, mulIdentity_49]
  nlinarith
theorem existsTopBound (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R) (sat : IsSaturatedImpl P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hIcoMembership : θ < 1) (hle : Le (θ • P) R) : ∃ θ' > θ, Le (θ' • P) R := by
  have h2 : 2 - p * θ < 1 := by
    rcases le_total ((p : ℝ≥0) * θ) 2 with h' | h'
    · rw [tsub_lt_iff_right h', show (2 : ℝ≥0) = 1 + 1 by norm_num]; exact add_lt_add_right hθ 1
    · rw [tsub_eq_zero_of_le h']; exact zero_lt_one
  obtain ⟨σ, hPowIdentity_12, hPowIdentity_13⟩ := xStrictBound (max_lt hIcoMembership h2)
  have hValuePos_26 : 0 < θ := pos_of_ne_zero fun h0 => by simp [h0] at hθ
  obtain ⟨τ, hτ₁, hτ₂⟩ := xStrictBound (mul_lt_of_lt_one_left hValuePos_26 hPowIdentity_13 : (σ : ℝ≥0) * θ < θ)
  have hMulEqMulNonneg_14 : θ ≤ σ := (le_max_left _ _).trans hPowIdentity_12.le
  have hd := (smulMulIdentity hM hR hP h hle hMulEqMulNonneg_14
    (tsub_le_iff_right.1 ((le_max_right _ _).trans hPowIdentity_12.le))).mono hτ₂.le le_rfl
  have hRingHomIdentity_5 := linarSmulGe hM hR h sat ((actSmul P hτ₂.le).trans hle (xIdentitySmul h _)) hd
  have algebraMapInProof_146 : (σ : ℝ≥0) ≠ 0 := (hValuePos_26.trans_le hMulEqMulNonneg_14).ne'
  refine ⟨(σ : ℝ≥0)⁻¹ * τ, ?_, ?_⟩
  · rwa [gt_iff_lt, lt_inv_mul_iff₀ (pos_iff_ne_zero.2 algebraMapInProof_146)]
  · simpa only [PointHyperplaneModel.mulIdentity_29, aIdentity_27 algebraMapInProof_146] using hRingHomIdentity_5.smul (σ : ℝ≥0)⁻¹
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K] hM in
theorem tendstoAtTop_16 (h : Compatible P R) {u : ℕ → ℝ≥0} {θ : ℝ≥0} (hu : Tendsto u atTop (𝓝 θ))
    (hle : ∀ n, Le (u n • P) R) : Le (θ • P) R :=
  Le.ecInProof hle (fun _ _ => P.topConstSmul.smul _ _) (fun _ _ => xIdentitySmul h _)
    (fun _ _ => R.topConstSmul)
    ⟨(RadialMetricAction.continuousGe.tendsto (θ, P.f 0)).comp (hu.prodMk_nhds tendsto_const_nhds),
      (RadialMetricAction.continuousGe.tendsto (θ, P.h 0)).comp (hu.prodMk_nhds tendsto_const_nhds)⟩
    ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem downActSmul (hR : R.IsStarExtremal) (hP : P.IsStarExtremal) (h : Compatible P R) (sat : IsSaturatedImpl P R) {θ : ℝ≥0}
    (hθ : 1 < p * θ) (hle : Le (θ • P) R) : Le P R := by
  rcases le_or_gt 1 θ with h1 | h1
  · exact (by simpa only [PointHyperplaneModel.xIdentity_5] using actSmul P h1 : Le P (θ • P)).trans hle h
  set S : Set ℝ≥0 := {x | θ ≤ x ∧ x ≤ 1 ∧ Le (x • P) R}
  have hS : IsClosed S := IsSeqClosed.isClosed fun {u x} hu hx =>
    ⟨ge_of_tendsto' hx fun n => (hu n).1, le_of_tendsto' hx fun n => (hu n).2.1,
      tendstoAtTop_16 h hx fun n => (hu n).2.2⟩
  have hbdd : BddAbove S := ⟨1, fun x hx => hx.2.1⟩
  obtain ⟨hT₁, hT₂, hT₃⟩ := hS.csSup_mem ⟨θ, le_rfl, h1.le, hle⟩ hbdd
  rcases hT₂.lt_or_eq with hT | hT
  · obtain ⟨θ', hIcoMembership, hle'⟩ := existsTopBound hM hR hP h sat (hθ.trans_le (by gcongr)) hT hT₃
    exact absurd (le_csSup hbdd ⟨le_min (hT₁.trans hIcoMembership.le) h1.le, min_le_right _ _,
      (actSmul P (min_le_left _ _)).trans hle' (xIdentitySmul h _)⟩) (lt_min hIcoMembership hT).not_ge
  · simpa only [hT, PointHyperplaneModel.xIdentity_5] using hT₃

end ArithmeticProofFramework.ResidueGeometry.CosSinDistCondition
