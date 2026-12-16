module
public import P.EllipticGaloisImages.QExpansionPrinciple.ZModPeriodPairCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.IdealHasSumCondition
public import P.EllipticGaloisImages.QExpansionPrinciple.HeightOneSpectrumMembership
public import P.EllipticGaloisImages.QExpansionPrinciple.DistEqOne
public import P.EllipticGaloisImages.QExpansionPrinciple.EvalEqZero
public import P.EllipticGaloisImages.QExpansionPrinciple.MLeAdd
import P.EllipticGaloisImages.TateParameters.JInvIdentity

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

section Helpers

private lemma valuationLeOne_3 {K : Type} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private lemma vAddPos_4 {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : v.valuation F x < 1) :
    0 < vAdd v x := by
  have hNeInProof : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold vAdd
  rw [neg_pos, WithZero.log_lt_iff_lt_exp hNeInProof, WithZero.exp_zero]
  exact h

private lemma aLeB_23 {a b : ℝ} (h : (2 : ℝ≥0) ^ a ≤ (2 : ℝ≥0) ^ b) : a ≤ b := by
  have h' := NNReal.coe_le_coe.2 h
  rw [NNReal.coe_rpow, NNReal.coe_rpow, NNReal.coe_ofNat] at h'
  exact (Real.rpow_le_rpow_left_iff one_lt_two).1 h'

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [NumberField F] [NumberField L] [FiniteDimensional F L] [IsGalois F L] in
private lemma algebraMapIdentity_284 (hJImpl : PeriodPairCondition) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : NumberFieldMvPolynomialCondition F L W p ι ζ) :
    modularFormDiscriminant P.τ = ι (algebraMap F L (jInv W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have hValueNeZero_15 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [jInvIdentity hJImpl _ hValueNeZero_15 Λ hΛ P.τ hτ]
  simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma algebraMapLePow_7 {v : HeightOneSpectrum (𝓞 F)} {w : HeightOneSpectrum (𝓞 L)}
    (hwv : AsIdealComapCondition w v) {ι : L →+* ℂ} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K)
    (v' : Valuation K ℝ≥0) (fIdentity : VAddCondition ι w K hK v') {j : F} {c : ℕ}
    (hj : v.valuation F (j - c) < 1) :
    v' ⟨ι (algebraMap F L (j - c)), hK _⟩ ≤ (2 : ℝ≥0) ^ (-(asIdealRamificationIdx (F := F) w : ℤ)) := by
  by_cases h0 : j - c = 0
  · have : (⟨ι (algebraMap F L (j - c)), hK _⟩ : K) = 0 := by
      ext
      simp [h0]
    rw [this, map_zero]
    positivity
  rw [fIdentity _ ((map_ne_zero _).2 h0), vAddIdentity hwv]
  have h1 : 1 ≤ vAdd v (j - c) := vAddPos_4 h0 hj
  apply zpow_le_zpow_right₀ one_le_two
  have : (0 : ℤ) ≤ asIdealRamificationIdx (F := F) w := by positivity
  nlinarith

theorem cardInProof_45
    (withTopInProof_6 : PrimeZModCondition_2) (withTopInProof_5 : PrimeZModCondition) (evalInProof_32 : PrimeZModCondition_5) (extInProof_6 : PrimeZModCondition_4)
    (hBallMembership_2 : PrimeZModCondition_3) (withTopInProof_4 : SubringMulActionCondition) (hgateInProof : PrimeMatrixCondition_2) (withTopInProof_7 : CorollariesCondition)
    (hXMemO : AnalyticOrderAtOfComplexCondition) (hJImpl : PeriodPairCondition) (hVarsSubsetV : ValuationPolynomialCondition) (hQ1Impl : IdealHasSumCondition_2)
    (hAddLeS : IdealEquivCondition) (hQ2Impl : IdealHasSumCondition)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (hValueNeZero_20 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : NumberFieldMvPolynomialCondition F L W₁ p ι ζ)
    (P₂ : NumberFieldMvPolynomialCondition F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → subringInProof_6 p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → subringInProof_6 p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : RedAlgebraMapMapAlgebraMapOnFunData t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ)
    (kInProof : ρ ≠ 0) {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : AsIdealComapCondition w v) (hValuationEqOne_2 : vAdd v (6 * p : F) = 0) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    (hc₁ : v.valuation F (jInv W₁ - c) < 1) (hc₂ : v.valuation F (jInv W₂ - c) < 1)
    {g₁ g₂ : SL(2, ℤ)} (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0)
    (fIdentity : VAddCondition ι w K hK v') (fieldRangeInProof_5 : ZModPeriodPairCondition K p c)
    (hm₁ : ZModPeriodPairCondition_2 ι w p (corollariesInProof_7 c) P₁.τ (upperHalfPlane c) g₁ K v')
    (hm₂ : ZModPeriodPairCondition_2 ι w p (corollariesInProof_7 c) P₂.τ (upperHalfPlane c) g₂ K v')
    (s : Finset (Matrix (Fin 2) (Fin 2) ℤ))
    (hs : ∀ X ∈ s, ZModDetCondition ψ X ∧ NullCondition X (g₁ • upperHalfPlane c) (g₂ • upperHalfPlane c) ∧ -X ∉ s) :
    (N * s.card * asIdealRamificationIdx (F := F) w : ℝ) / 3 ≤ vAdd w ρ := by
  classical
  set μ₀ := N * s.card with hμ₀
  set e' : ℕ := if c = 0 then 3 else 2 with heImpl
  have hHeIdentity : 0 < e' := by rw [heImpl]; split_ifs <;> norm_num
  have hHeIdentity_2 : (e' : ℝ) ≤ 3 := by rw [heImpl]; split_ifs <;> norm_num
  obtain ⟨T₁, hl₁, he₁, hv₁, hCoeRpow_2, hu₁⟩ := distEqOne withTopInProof_6 withTopInProof_5 hBallMembership_2 hgateInProof
    hJImpl hAddLeS hp hζ hwv hValuationEqOne_2 hc K hK v' fIdentity fieldRangeInProof_5 hm₁ μ₀
  obtain ⟨T₂, hl₂, he₂, hv₂, hCoeRpow, hu₂⟩ := distEqOne withTopInProof_6 withTopInProof_5 hBallMembership_2 hgateInProof
    hJImpl hAddLeS hp hζ hwv hValuationEqOne_2 hc K hK v' fIdentity fieldRangeInProof_5 hm₂ μ₀
  obtain ⟨Q, isMaximalInProof_12, hQi, hIsOpenEqErase, negYInProof⟩ := evalEqZero_23 hQ2Impl hζ hR ψ hψ K hK v' fIdentity s hs hl₁ hl₂
    he₁ he₂ hv₁ hv₂
  have hj₁ : modularFormDiscriminant P₁.τ ∈ K := (algebraMapIdentity_284 hJImpl hΔ₁ P₁) ▸ hK _
  have hj₂ : modularFormDiscriminant P₂.τ ∈ K := (algebraMapIdentity_284 hJImpl hValueNeZero_20 P₂) ▸ hK _
  have hy : R ψ P₁.τ P₂.τ * T₁ P₁.τ * T₂ P₂.τ ∈ K :=
    mul_mem (mul_mem (hρ ▸ hK ρ) hCoeRpow_2) hCoeRpow
  set x : Fin 2 → K := ![⟨_, hj₁⟩, ⟨_, hj₂⟩] with hx
  set y : K := ⟨_, hy⟩ with hydef
  have oneLeExpExp := negYInProof P₁.τ P₂.τ hj₁ hj₂ hy
  have aevalInProof_80 : ∀ k, v' (x k - (c : K)) ≤ (2 : ℝ≥0) ^ (-(asIdealRamificationIdx (F := F) w : ℤ)) := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : x 0 - (c : K) = ⟨ι (algebraMap F L (jInv W₁ - c)), hK _⟩ := by
        ext
        simp [x, algebraMapIdentity_284 hJImpl hΔ₁ P₁]
      rw [e]
      exact algebraMapLePow_7 hwv K hK v' fIdentity hc₁
    · have e : x 1 - (c : K) = ⟨ι (algebraMap F L (jInv W₂ - c)), hK _⟩ := by
        ext
        simp [x, algebraMapIdentity_284 hJImpl hValueNeZero_20 P₂]
      rw [e]
      exact algebraMapLePow_7 hwv K hK v' fIdentity hc₂
  have h2InProof_5 : (2 : ℝ≥0) ^ (-(asIdealRamificationIdx (F := F) w : ℤ)) ≤ 1 :=
    zpow_le_one_of_nonpos₀ one_le_two (by simp)
  have hint : ∀ k, v' ((fun _ => (c : K)) k) ≤ 1 ∧ v' (x k) ≤ 1 := by
    intro k
    refine ⟨valuationLeOne_3 v' c, ?_⟩
    have e : x k = (x k - (c : K)) + (c : K) := by ring
    rw [e]
    exact (v'.map_add _ _).trans
      (max_le ((aevalInProof_80 k).trans h2InProof_5) (valuationLeOne_3 v' c))
  have hSphereMembership := hVarsSubsetV K v' μ₀ (fun _ => e') (fun _ => (c : K)) x Q y (fun _ => hHeIdentity) isMaximalInProof_12 hint
    (fun i m => mvPolynomialLeOne_8 v' c _ (hQi i) m)
    (fun i m hm => mLeAdd_2 hXMemO hJImpl hc _ g₁ g₂ _ (hIsOpenEqErase i) m hm) oneLeExpExp
  have hyv : v' y = (2 : ℝ≥0) ^ (-vAdd w ρ) := by
    have e : y = ⟨ι ρ, hK ρ⟩ * ⟨_, hCoeRpow_2⟩ * ⟨_, hCoeRpow⟩ := by
      ext
      simp [y, hρ]
    rw [e, map_mul, map_mul, hu₁, hu₂, mul_one, mul_one, fIdentity ρ kInProof]
  set B : ℝ≥0 := (2 : ℝ≥0) ^ (-(asIdealRamificationIdx (F := F) w : ℝ) / e') with hB
  have hsup : (⨆ k, (v' (x k - (fun _ => (c : K)) k) : ℝ≥0) ^ ((1 : ℝ) / e')) ≤ B := by
    refine ciSup_le fun k => ?_
    have h1 := NNReal.rpow_le_rpow (aevalInProof_80 k) (by positivity : (0 : ℝ) ≤ 1 / e')
    refine h1.trans (le_of_eq ?_)
    rw [hB, ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    push_cast
    ring
  have hfin := hSphereMembership.trans (pow_le_pow_left₀ (by positivity) hsup μ₀)
  rw [hyv, hB, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, ← NNReal.rpow_intCast] at hfin
  have hexpImpl := aLeB_23 hfin
  have key : (asIdealRamificationIdx (F := F) w : ℝ) * μ₀ / e' ≤ vAdd w ρ := by
    have : -(asIdealRamificationIdx (F := F) w : ℝ) / e' * μ₀ = -((asIdealRamificationIdx (F := F) w : ℝ) *
      μ₀ / e') := by ring
    rw [Int.cast_neg] at hexpImpl
    linarith
  have h3 : (asIdealRamificationIdx (F := F) w : ℝ) * μ₀ / 3 ≤ (asIdealRamificationIdx (F := F) w : ℝ) * μ₀ / e' :=
    div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (by exact_mod_cast hHeIdentity) hHeIdentity_2
  have e3Impl : (N * s.card * asIdealRamificationIdx (F := F) w : ℝ) / 3 =
      (asIdealRamificationIdx (F := F) w : ℝ) * μ₀ / 3 := by
    rw [hμ₀]
    push_cast
    ring
  rw [e3Impl]
  exact h3.trans key

end Corollaries
