import P.PureShimuraVarieties.SymplecticEmbeddings.Clear
import P.PureShimuraVarieties.SymplecticEmbeddings.FromBlocksCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.T.K
open Matrix Complex SiegelModularVarieties
open SiegelModularVarieties.ThetaGaloisAction hiding matrixInProof_8 matrixInProof_6 zeroLocusGt
class FractionRingMvPolynomialCarrier where
  K : IntermediateField ℚ ℂ
  Q : ℕ
  un : ∀ z : ℂ, z ^ (2 * Q ^ 2) = 1 → z ∈ K
variable [κ : FractionRingMvPolynomialCarrier] {g : ℕ} {τ : Pt g} {s x y : ℂ} {B B' : ℝ}
def PowLePowRightOneLeTwoCondition (B : ℝ) (x : ℂ) : Prop := W.PowLePowRightOneLeTwoCondition B x ∧ x ∈ κ.K
theorem mono (h : PowLePowRightOneLeTwoCondition B x) (l : B ≤ B') : PowLePowRightOneLeTwoCondition B' x := ⟨W.ConsInjectiveIffLinearIndependentTheory.mono h.1 l, h.2⟩
theorem aevalIff : PowLePowRightOneLeTwoCondition B 0 := ⟨W.ConsInjectiveIffLinearIndependentTheory.aevalIff, zero_mem _⟩
theorem mul (h : PowLePowRightOneLeTwoCondition B x) (h' : PowLePowRightOneLeTwoCondition B' y) : PowLePowRightOneLeTwoCondition (B + B') (x * y) := ⟨W.ConsInjectiveIffLinearIndependentTheory.mul h.1 h'.1, mul_mem h.2 h'.2⟩
theorem pow (h : PowLePowRightOneLeTwoCondition B x) (n : ℕ) : PowLePowRightOneLeTwoCondition (n * B) (x ^ n) := ⟨W.ConsInjectiveIffLinearIndependentTheory.pow h.1 n, pow_mem h.2 n⟩
theorem cardInProof_24 {ι : Type} [Fintype ι] (f : ι → ℂ) (h : ∀ i, PowLePowRightOneLeTwoCondition B (f i)) (hc : (Fintype.card ι : ℝ) ≤ Real.exp B') :
    PowLePowRightOneLeTwoCondition (B' + B) (∑ i, f i) := ⟨T.cardInProof_24 f (fun i => (h i).1) hc, sum_mem fun i _ => (h i).2⟩
theorem isIntegralAlgebraMapMapIntCast (n : ℤ) (h : |(n : ℝ)| ≤ Real.exp B) : PowLePowRightOneLeTwoCondition B n := ⟨T.isIntegralAlgebraMapMapIntCast n h, intCast_mem _ n⟩
theorem monoLeRfl_4 (R k : ℕ) : PowLePowRightOneLeTwoCondition (k * R) ((R : ℂ) ^ k) := ⟨T.monoLeRfl_4 R k, pow_mem (natCast_mem _ R) k⟩
theorem natAbsInProof_3 {z : ℂ} {n : ℕ} (d : n ∣ 2 * κ.Q ^ 2) (hn : 0 < n) (h : z ^ n = 1) : PowLePowRightOneLeTwoCondition 0 z :=
  ⟨T.natAbsInProof_3 hn h, κ.un z (d.elim fun c e => by rw [e, pow_mul, h, one_pow])⟩
omit κ in
theorem powEqOne_10 {k : ℕ} {a : ℂ} (n : ℤ) (h : k * a = n) : ex a ^ k = 1 := by
  rw [← zpow_natCast, ← powEqMul_4, Int.cast_natCast, h, mulEqPow]
theorem mNeMul (q : ℚ) (n : ℤ) (h : 2 * κ.Q ^ 2 * q = n) : PowLePowRightOneLeTwoCondition 0 (ex q) := ⟨T.mNeMul q, κ.un _ (powEqOne_10 n (by exact_mod_cast h))⟩
def ForAllDataInProof (s : ℂ) (B : ℝ) (τ : Pt g) : Prop := ∀ (y : idealMvPowerSeries_2 g → ℚ) (n : idealMvPowerSeries_2 g → ℤ), (∀ i, κ.Q * y i = n i) → PowLePowRightOneLeTwoCondition B (s * SiegelModularVarieties.polynomialMvPolynomial τ y)
theorem mapsToIdentity (hτ : τ ∈ pNeEval g) (h : ForAllDataInProof s B τ) {R : ℕ} (hR : 0 < R) {F : (Fin g → ℤ) → ℂ} (hF : ∀ w, PowLePowRightOneLeTwoCondition 0 (F w))
    (hp : ∀ w e, F (w + (R : ℤ) • e) = F w) (a : Fin g → ℚ) (hQ : κ.Q = R) (n : Fin g → ℤ)
    (ha : ∀ j, R * a j = n j) :
    PowLePowRightOneLeTwoCondition (2 * g * R + B) (R ^ g * s * ∑' w, F w * E τ (ThetaGaloisAction.zeroLocusGt w - fun i => (a i : ℂ))) := by
  let y : (Fin g → Fin R) → idealMvPowerSeries_2 g → ℚ := fun k => Sum.elim (fun j => (valuationSubringValuation k j : ℚ) / R) a
  let q : (Fin g → Fin R) × (Fin g → Fin R) → ℚ := fun p => (∑ j, (a j / 2 - valuationSubringValuation p.2 j) * valuationSubringValuation p.1 j) / R
  have e : ∀ w, (R : ℂ) ^ g * s * (F w * E τ (ThetaGaloisAction.zeroLocusGt w - fun i => (a i : ℂ))) =
      ∑ p, F (valuationSubringValuation p.2) * ex (q p) * (s * term τ (fun i => y p.1 i) w) := fun w => by
    rw [mul_mul_mul_comm, castAddEqV hR hp, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun r _ => ?_)
    rw [mul_mul_mul_comm, mul_mul_mul_comm _ (ex _), E, term, ← addEqMul, ← addEqMul]
    congr 2
    change _ = _ + ((ThetaGaloisAction.zeroLocusGt w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (ThetaGaloisAction.zeroLocusGt w - fun i => (a i : ℂ)) / 2 + _ + _)
    generalize (ThetaGaloisAction.zeroLocusGt w - fun i => (a i : ℂ)) ⬝ᵥ τ *ᵥ (ThetaGaloisAction.zeroLocusGt w - fun i => (a i : ℂ)) / 2 = t
    rw [add_comm, add_assoc, add_left_comm]
    congr 1
    simp only [q, y, dotProduct, Finset.sum_div, Rat.cast_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [matrixMatrixEq]
    ring
  rw [← tsum_mul_left, tsum_congr e, Summable.tsum_finsetSum fun p _ =>
    ((summableGtTerm hτ _).of_norm.mul_left _).mul_left _]
  refine cardInProof_24 _ (fun p => ?_) (by convert powLeExp_5 R (2 * g) using 1 <;> simp [two_mul, pow_add])
  rw [tsum_mul_left, tsum_mul_left]
  simpa [inrIdentity_2, intermediateFieldInProof_2] using mul (mul (hF (valuationSubringValuation p.2)) (mNeMul (q p) (∑ j, (n j - 2 * R * valuationSubringValuation p.2 j) * valuationSubringValuation p.1 j) (by
    simp only [q, hQ, Finset.sum_div, Finset.mul_sum, Int.cast_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; rw [← ha]; field_simp)))
    (h (y p.1) (Sum.elim (valuationSubringValuation p.1) n) (by
      rw [hQ]; rintro (j | j)
      exacts [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hR.ne'), ha j]))
theorem triImpl (hτ : τ ∈ pNeEval g) (h : ForAllDataInProof s B τ) {N M : ℕ} (hN : 0 < N) (hM : 0 < M) (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    (X D S : Matrix (Fin g) (Fin g) ℤ)
    (hX : X * D = ((N : ℤ) ^ 2) • 1) {τ' : Pt g} (h' : τ' ∈ pNeEval g)
    (e : τ' = ((N : ℂ) ^ 2)⁻¹ • ((ThetaGaloisAction.matrixInProof_8 X)ᵀ * τ * ThetaGaloisAction.matrixInProof_8 X + ThetaGaloisAction.matrixInProof_8 S)) (c : toLexInProof g M) :
    PowLePowRightOneLeTwoCondition (g * N + (2 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + B)) ((2 * N ^ 4 * M ^ 2 : ℕ) ^ g * s * spanBound M τ' c) := by
  have n0 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have m0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have inj : Function.Injective X.mulVec := fun a b hab => by
    refine sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero (M := X) (fun h0 => ?_) (by rw [mulVec_sub, hab, sub_self]))
    have := congrArg det hX
    rw [det_mul, h0, zero_mul, det_smul, det_one, mul_one] at this
    exact absurd this.symm (by positivity)
  rw [spanBound, inrIdentity_2, intermediateFieldInProof_2, split hN (summableGtTerm h' _).of_norm, Finset.mul_sum]
  refine cardInProof_24 _ (fun r => ?_) (by simpa using powLeExp_5 N g)
  let u : (Fin g → ℤ) → Fin g → ℤ := fun m => (M : ℤ) • (valuationSubringValuation r + (N : ℤ) • m) - valuationSubringValuation (c ∘ .inr)
  let φ : (Fin g → ℤ) → ℂ := fun m => ex ((((u m ⬝ᵥ S *ᵥ u m + 2 * N ^ 2 * (u m ⬝ᵥ valuationSubringValuation (c ∘ .inl)) +
    N ^ 2 * (valuationSubringValuation (c ∘ .inr) ⬝ᵥ valuationSubringValuation (c ∘ .inl)) : ℤ) : ℚ) / (2 * N ^ 2 * M ^ 2) : ℚ))
  have hInlIdentity_11 : ∀ m v, φ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = φ m := fun m v => by
    obtain ⟨t, ht⟩ : ∃ t, u (m + (2 * N ^ 2 * M ^ 2 : ℤ) • v) = u m + (2 * N ^ 2 * M ^ 2 : ℤ) • t :=
      ⟨(M * N : ℤ) • v, funext fun j => by simp [u]; ring⟩
    refine mulOneMulRightCancelEq (t ⬝ᵥ S *ᵥ u m + u m ⬝ᵥ S *ᵥ t + 2 * N ^ 2 * M ^ 2 * (t ⬝ᵥ S *ᵥ t) + 2 * N ^ 2 * (t ⬝ᵥ valuationSubringValuation (c ∘ .inl))) ?_
    simp only [ht, add_dotProduct, mulVec_add, dotProduct_add, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    field_simp
    ring
  have sh : ∀ m v, X *ᵥ (m + (2 * N ^ 2 * M ^ 2 : ℤ) • D *ᵥ v) = X *ᵥ m + ((2 * N ^ 4 * M ^ 2 : ℕ) : ℤ) • v := fun m v => by
    rw [mulVec_add, mulVec_smul, mulVec_mulVec, hX, smul_mulVec, one_mulVec, smul_smul]
    congr 2
    push_cast
    ring
  convert mapsToIdentity hτ h (R := 2 * N ^ 4 * M ^ 2) (by positivity) (F := Function.extend X.mulVec φ 0) (fun w => ?_) (fun w v => ?_)
    (fun i => -((X *ᵥ u 0) i : ℚ) / (N * M)) hQ (fun i => -(X *ᵥ u 0) i * (2 * N ^ 3 * M))
    (fun i => by push_cast; field_simp) using 2
  · refine Eq.trans (tsum_congr fun m => ?_) (inj.tsum_eq fun w hw => by_contra fun H => hw
      (mul_eq_zero_of_left (Function.extend_apply' φ (0 : (Fin g → ℤ) → ℂ) w H) _))
    have e1 : ThetaGaloisAction.zeroLocusGt (valuationSubringValuation r + (N : ℤ) • m) - (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ .inr = (M : ℂ)⁻¹ • ThetaGaloisAction.zeroLocusGt (u m) := by
      ext j; simp [u, matrixMatrixEq, valuationSubringValuation]; field_simp
    have e2 : ∀ f : Fin g → idealMvPowerSeries_2 g, (fun i => ((((c i : ℕ) : ℚ) / M : ℚ) : ℂ)) ∘ f = (M : ℂ)⁻¹ • ThetaGaloisAction.zeroLocusGt (valuationSubringValuation (c ∘ f)) := fun f => by
      ext j; simp [matrixMatrixEq, valuationSubringValuation]; field_simp
    have e3Impl : (ThetaGaloisAction.zeroLocusGt (X *ᵥ m) - fun i => ((-((X *ᵥ u 0) i : ℚ) / (N * M) : ℚ) : ℂ)) = ((N : ℂ) * M)⁻¹ • ThetaGaloisAction.matrixInProof_8 X *ᵥ ThetaGaloisAction.zeroLocusGt (u m) := by
      have : u m = u 0 + (N * M : ℤ) • m := funext fun j => by simp [u]; ring
      rw [matrixIdentity_73, this, mulVec_add, mulVec_smul]
      ext j; simp [matrixMatrixEq]; field_simp; ring
    rw [inj.extend_apply, E, e3Impl, term, e1, e2, e2, ← addEqMul, e]
    congr 1
    simp only [smul_mulVec, add_mulVec, mulVec_smul, smul_dotProduct, dotProduct_smul, dotProduct_add, smul_eq_mul,
      ← mulVec_mulVec, dotProduct_mulVec _ (ThetaGaloisAction.matrixInProof_8 X)ᵀ, vecMul_transpose, matrixIdentity_73 S, dotProductIsSymmEq]
    push_cast
    field_simp
    ring
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [inj.extend_apply]
      exact mNeMul _ (_ * (4 * N ^ 6 * M ^ 2)) (by
        rw [hQ, Int.cast_mul, mul_comm, div_mul_eq_mul_div, mul_div_assoc]; congr 1; push_cast; field_simp; ring)
    · rw [Function.extend_apply' _ _ _ H]
      exact aevalIff
  · by_cases H : ∃ m, X *ᵥ m = w
    · obtain ⟨m, rfl⟩ := H
      rw [← sh, inj.extend_apply, inj.extend_apply, hInlIdentity_11]
    · rw [Function.extend_apply' _ _ _ H, Function.extend_apply']
      · rfl
      · rintro ⟨m, hm⟩
        exact H ⟨_, by rw [sh m (-v), hm, smul_neg, add_neg_cancel_right]⟩
theorem totalDegreeEqAeval {M N : ℕ} {c : ℝ} {𝒯 : _} (b : Base g M c 𝒯) (hM : 0 < M) (hN : 0 < N) (hτ : τ ∈ pNeEval g) (s0 : s ≠ 0) (h : ForAllDataInProof s B τ)
    (hQ : κ.Q = 2 * N ^ 4 * M ^ 2)
    {α : matrixSymplecticGroup g ℚ} (hα : α ∈ symplecticGroup (Fin g) ℚ) (hd : ∀ i j, (α i j).den ∣ N) : ∃ s' ≠ 0, ∀ i,
      PowLePowRightOneLeTwoCondition (3 * g * N + 4 * g * (2 * N ^ 4 * M ^ 2 : ℕ) + 2 * B) (s' * Sum.elim (fun i => spanBound M (castToBlocks α τ) i ^ 2)
        (fun i => ((matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂).det * spanBound M τ i ^ 2) i) := by
  have n0 : (N : ℚ) ≠ 0 := by exact_mod_cast hN.ne'
  have n1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨A, hA : derivationInProof A = _⟩ := clear hd
  have sp : ∀ (α : matrixSymplecticGroup g ℚ) (A : matrixSymplecticGroup g ℤ), α ∈ symplecticGroup (Fin g) ℚ → derivationInProof A = (N : ℚ) • α →
      Aᵀ * J (Fin g) ℤ * A = (N : ℤ) ^ 2 • J (Fin g) ℤ := fun α A hα hA => injectiveInProof_6 (by
    rw [mulIdentity_12, mulIdentity_12, oneApplyCastInjectiveEq_2, mapApplyMatrixEq, oneApplyCastInjectiveEq, hA, transpose_smul, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      SymplecticGroup.mem_iff'.1 hα, smul_smul, ← sq]; norm_cast)
  obtain ⟨γ, hγ⟩ := zeroLocusNeEval A (by positivity) (sp α A hα hA)
  obtain ⟨l1, l2Impl, -, expLeNorm⟩ := zmultiplesInProof g
  have hp := mul_mem (l2Impl γ).1 hα
  have hP : derivationInProof (γ.1 * A) = (N : ℚ) • (derivationInProof γ.1 * α) := by rw [mulIdentity_12, hA, mul_smul_comm]
  have ha : α = derivationInProof γ⁻¹.1 * (derivationInProof γ.1 * α) := by
    rw [← mul_assoc, ← mulIdentity_12, ← Submonoid.coe_mul, inv_mul_cancel]
    simp [derivationInProof]
  have hs := sp _ _ hp hP
  rw [← fromBlocks_toBlocks (γ.1 * A), hγ] at hP hs
  generalize (γ.1 * A).toBlocks₁₁ = a, (γ.1 * A).toBlocks₁₂ = b', (γ.1 * A).toBlocks₂₂ = d, derivationInProof γ.1 * α = p, γ⁻¹ = δ at hP hs hp ha
  have ad : aᵀ * d = (N : ℤ) ^ 2 • 1 := by
    have := congrArg toBlocks₁₂ hs
    simpa [J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_smul] using this
  have addLtR : ((N : ℂ)⁻¹ • (ThetaGaloisAction.matrixInProof_8 a)ᵀ) * ((N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 d) = 1 := by
    rw [smul_mul_smul_comm, ← matrixIdentity_75, ← map_mul, ad, ThetaGaloisAction.matrixIdentity_106, map_one, smul_smul]
    convert one_smul ℂ _; push_cast; field_simp
  have mp : matrixInProof_8 p = fromBlocks ((N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 a) ((N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 b') 0 ((N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 d) := by
    have := congrArg matrixInProof_8 hP
    rw [matrixIdentity_106, matrixIdentity_149, Rat.cast_natCast, ← inv_smul_eq_iff₀ n1] at this
    rw [← this]
    ext (i | i) (j | j) <;> simp [ThetaGaloisAction.matrixIdentity_70]
  have ap : castToBlocks p τ = ((N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 a * τ + (N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 b') * ((N : ℂ)⁻¹ • (ThetaGaloisAction.matrixInProof_8 a)ᵀ) := by
    change ((matrixInProof_8 p).toBlocks₁₁ * τ + (matrixInProof_8 p).toBlocks₁₂) * ((matrixInProof_8 p).toBlocks₂₁ * τ + (matrixInProof_8 p).toBlocks₂₂)⁻¹ = _
    rw [mp, ← inv_eq_left_inv addLtR]
    simp
  obtain ⟨p1, -, p2⟩ := (expLeNorm p hp).2 τ hτ
  have totalDegreeIffEval : (matrixInProof_8 α).toBlocks₂₁ * τ + (matrixInProof_8 α).toBlocks₂₂ = den δ.1 (castToBlocks p τ) * ((N : ℂ)⁻¹ • ThetaGaloisAction.matrixInProof_8 d) := by
    rw [ha, ofRealIdentity_7, matrixIdentity_149, ← fromBlocks_toBlocks (ThetaGaloisAction.matrixInProof_8 δ.1), mp, fromBlocks_multiply, ap, den, Matrix.add_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, addLtR, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, Matrix.mul_zero, add_zero,
      Matrix.mul_one, Matrix.mul_add, Matrix.mul_assoc, add_assoc]
    rfl
  have t1 := triImpl hτ h hN hM hQ aᵀ d (b' * aᵀ) ad p1 (by
    rw [ap, map_mul, matrixIdentity_75, transpose_transpose, smul_mul_assoc, ← smul_add, smul_mul_smul_comm, Matrix.add_mul, sq, mul_inv])
  obtain ⟨π, ζ, z1Impl, -, z2Impl⟩ := b.mono δ
  obtain ⟨t, t2, t3Impl⟩ := z2Impl _ p1
  have d0 := ((l2Impl δ).2 _ p1).1
  have q1Impl : 8 * M ^ 2 ∣ 2 * κ.Q ^ 2 := ⟨N ^ 8 * M ^ 2, by rw [hQ]; ring⟩
  replace h := fun i : toLexInProof g M => h (fun j => ((i j : ℕ) : ℚ) / M) (fun j => (i j : ℕ) * (2 * N ^ 4 * M)) fun j => by
    rw [hQ]; push_cast; field_simp
  have intermediateFieldFrame : 0 < 2 * N ^ 4 * M ^ 2 := by positivity
  rw [totalDegreeIffEval, ha, p2 _ (l2Impl δ).1, ← l1, det_mul, det_smul, Fintype.card_fin]
  generalize 2 * N ^ 4 * M ^ 2 = R, (den δ.1 (castToBlocks p τ)).det = Δ at *
  have R1Impl : (R : ℂ) ≠ 0 := by exact_mod_cast intermediateFieldFrame.ne'
  refine ⟨(R ^ g * s) ^ 2 * N ^ g / Δ, by simp [R1Impl, s0, n1, d0], ?_⟩
  rintro (i | i)
  · obtain ⟨i, rfl⟩ := π.surjective i
    convert mul (mul (monoLeRfl_4 N g) (natAbsInProof_3 (z := t ^ 2 / Δ * ζ i ^ 2) q1Impl (by positivity) ?_)) (pow (t1 i) 2) using 1
    · push_cast; ring
    · rw [Sum.elim_inl, t3Impl]; ring
    · rw [mul_pow, div_pow, ← t2, pow_right_comm (ζ i), z1Impl, ← pow_mul, show 2 * (8 * M ^ 2) = 16 * M ^ 2 by ring, div_self, one_pow,
        one_mul]
      rw [t2]; exact pow_ne_zero _ d0
  · have ddImpl : |((d.det : ℤ) : ℝ)| ≤ Real.exp ((2 * g : ℕ) * N) := by
      have := congrArg det ad
      rw [det_mul, det_smul, det_one, mul_one, Fintype.card_fin, ← pow_mul] at this
      refine le_trans ?_ (powLeExp_5 N _)
      exact_mod_cast Int.le_of_dvd (by positivity) ((abs_dvd _ _).2 (Dvd.intro_left _ this))
    refine mono (x := _) (by
      convert mul (mul (monoLeRfl_4 R (2 * g)) (isIntegralAlgebraMapMapIntCast _ ddImpl)) (pow (h i) 2) using 1
      rw [Sum.elim_inr, show (ThetaGaloisAction.matrixInProof_8 d).det = d.det from ((Int.castRingHom ℂ).map_det d).symm, spanBound, inv_pow]
      field_simp
      ring) ?_
    push_cast
    nlinarith [show (0 : ℝ) ≤ g * N by positivity, show (0 : ℝ) ≤ g * R by positivity]
theorem all (LatticeSubmoduleCondition : 0 < κ.Q) (h : T.ForAllDataInProof s B τ) (m : ∀ i, s * spanBound κ.Q τ i ∈ κ.K) : ForAllDataInProof s B τ := fun y n e => ⟨h y, by
  have q0 : (κ.Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne'
  have q1Impl : (κ.Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 LatticeSubmoduleCondition.ne'
  choose r a u using fun i => show ∃ (r : Fin κ.Q) (a : ℤ), n i = (r : ℕ) + κ.Q * a from
    ⟨⟨(n i).natMod κ.Q, Int.natMod_lt LatticeSubmoduleCondition.ne'⟩, n i / κ.Q, (Int.emod_add_mul_ediv _ _).symm.trans
      (congrArg (· + _) (Int.toNat_of_nonneg (Int.emod_nonneg (n i) (by omega))).symm)⟩
  rw [show y = fun i => ((r i : ℕ) : ℚ) / κ.Q + a i from funext fun i => mul_left_cancel₀ q0 (by
    rw [e, u]; push_cast; field_simp), addEqInl, mul_left_comm]
  refine mul_mem (κ.un _ (powEqOne_10 (∑ j, κ.Q * ((r (.inl j) : ℕ) * a (.inr j) - (r (.inr j) : ℕ) * a (.inl j) +
    κ.Q * (a (.inl j) * a (.inr j)))) ?_)) (m r)
  simp only [Finset.sum_div, Finset.mul_sum, Int.cast_sum]
  exact Finset.sum_congr rfl fun j _ => by push_cast; field_simp⟩
end PureShimura.InvariantKernel.T.K
