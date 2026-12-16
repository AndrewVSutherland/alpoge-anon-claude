module
public import P.EllipticGaloisImages.WeierstrassAffinePoints.NumberFieldPrimeHeightOneSpectrum
public import P.EllipticGaloisImages.WeierstrassAffinePoints.CardDvdVAdd
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IcoIdentity
public import P.EllipticGaloisImages.WeierstrassAffinePoints.IntermediateFieldGt

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma oneLtValuation_12 {y : L} (hy : vAdd P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [vAdd, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold vAdd at hy
    omega

open Classical in
private lemma xRepConditionValuation (hW : ValuationWithZeroMultiplicativeData (P.valuation L) W) {S : W.toAffine.Point}
    (hS : XRepCondition_2 (P.valuation L) S) (n : ℕ) :
    XRepCondition_2 (P.valuation L) (n • S) := by
  have h0 : XRepCondition_2 (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : XRepCondition_2 (P.valuation L) (-S) := by
    simpa using XRepCondition_2.intermediateFieldGt hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using XRepCondition_2.intermediateFieldGt hW ih hneg

private lemma zModNeZero_45 (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • zMod_53 p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [zMod_53] using congrFun h 1
  | some t => simpa [zMod_53] using congrFun h 0

private lemma zModNeZero_31 {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem vAddBound_9 (hD : NumberFieldPrimeHeightOneSpectrum p v P u W e ρ)
    (h : ∀ σ ∈ subgroupInProof_37 F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * vAdd v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := subgroupInProof_37 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have realInProof_46 : 0 < Nat.card H := Nat.card_pos
  have hIdealEqPosOfNeZero_3 : 0 < Nat.card (subgroupInProof_37 F P) := Nat.card_pos
  have hFr := hD.vAddPos_2
  obtain ⟨c0, hc0⟩ : ∃ c, vAdd v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.hVAddIdentity] at hs
    omega
  have hlowImpl : -12 * vAdd v (p : F) ≤ vAdd v (ρ c0) := by
    rw [← hD.hVAddIdentity, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, vAdd v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.vAddLeD_2 c
    omega
  set g := zMod_53 p c0
  have infinitePlaceInProof_41 : vAdd P (icoTwoCubic W p (e g)) = Nat.card (subgroupInProof_37 F P) * vAdd v (ρ c0) := by
    rw [← hD.ratio, hD.corollariesEqAssociates]
  have hAddEqBy_89 : vAdd P (icoTwoCubic W p (e g)) < 0 := by
    rw [infinitePlaceInProof_41]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast hIdealEqPosOfNeZero_3) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (oneBound_210 hD.good hn).not_gt (oneLtValuation_12 hAddEqBy_89)
  have hk0Impl := zModNeZero_31 hk
  have hallImpl : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := zModNeZero_31 hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ hk0Impl]
    rcases xRepConditionValuation hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact zModNeZero_45 c0 hm0)
    · rwa [hmul]
  have hexpImpl : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ vAdd P ((m • e g).xRep 0) := by
      refine cardDvdVAdd P H inf_le_left fun σ hσ => ?_
      have hMapMulIdentity : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 hMapMulIdentity _
    have hneg := hallImpl m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold vAdd at hq
    have hq0Impl : q < 0 := by nlinarith
    nlinarith
  have hprodImpl := Finset.prod_le_prod fun m hm => pow_le_pow_left' (hexpImpl m hm) 6
  rw [← icoIdentity_6 hD.good hallImpl, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at hprodImpl
  have differentiableOnEqExp := WithZero.le_log_of_exp_le hprodImpl
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at differentiableOnEqExp
  push_cast at differentiableOnEqExp
  have hordImpl : vAdd P (icoTwoCubic W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold vAdd
    linarith
  rw [infinitePlaceInProof_41] at hordImpl
  have hcard : (Nat.card (subgroupInProof_37 F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (subgroupInProof_37 F P) := by positivity
  have hH0 : (0 : ℤ) < Nat.card H := by exact_mod_cast realInProof_46
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ vAdd v (ρ c0) + 12 * vAdd v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (subgroupInProof_37 F P) by linarith) hFr.le,
    mul_pos hH0 (show (0 : ℤ) < p - 1 - 24 * vAdd v (p : F) by linarith)]

end Corollaries
