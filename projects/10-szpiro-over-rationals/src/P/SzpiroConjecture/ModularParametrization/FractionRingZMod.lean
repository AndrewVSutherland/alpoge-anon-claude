module
public import P.SzpiroConjecture.ModularParametrization.CorollariesCondition

public section

namespace Corollaries

open AbcStatement PowerSeries WeierstrassCurve

section Maps

variable {A B : Type} [CommRing A] [CommRing B]

private lemma constantCoeffIdentity_23 (f : A →+* B) (g : A⟦X⟧) :
    constantCoeff (g.map f) = f (constantCoeff g) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

private lemma coeffZeroEqConstantCoeffApplyCoeff (f : A →+* B) {W : WeierstrassCurve A} {P : A⟦X⟧ × A⟦X⟧}
    (h : ConstantCoeffCondition W P) : ConstantCoeffCondition (W.map f) (P.1.map f, P.2.map f) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [constantCoeffIdentity_23, h1], by simp [constantCoeffIdentity_23, h2], ?_⟩
  simpa [map_ofNat] using congrArg (PowerSeries.map f) h3

private lemma mapOfNatPowerSeries (f : A →+* B) {W : WeierstrassCurve A}
    {P Q S : A⟦X⟧ × A⟦X⟧} (h : ConstantCoeffCondition_3 W P Q S) :
    ConstantCoeffCondition_3 (W.map f) (P.1.map f, P.2.map f) (Q.1.map f, Q.2.map f)
      (S.1.map f, S.2.map f) := by
  obtain ⟨l, n, hl, h1, h2, h3, h4, h5, h6Impl⟩ := h
  refine ⟨l.map f, n.map f, by simp [constantCoeffIdentity_23, hl], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h1
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h2
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h3
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h4
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h5
  · simpa [map_ofNat] using congrArg (PowerSeries.map f) h6Impl

private lemma expandInProof_4 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} (h : ConstantCoeffCondition W P) :
    ConstantCoeffCondition W (expand q hq P.1, expand q hq P.2) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simp [h1], by simp [h2], ?_⟩
  simpa [expand_C, map_ofNat] using congrArg (expand q hq) h3

private lemma powerSeriesEqExpand (q : ℕ) (hq : q ≠ 0) (f : A⟦X⟧) :
    PowerSeries.derivative (expand q hq f) =
      expand q hq (PowerSeries.derivative f) * PowerSeries.derivative (X ^ q : A⟦X⟧) := by
  rw [expand_apply, expand_apply, derivative_subst (HasSubst.X_pow hq)]

private lemma expandInProof_3 (q : ℕ) (hq : q ≠ 0) {W : WeierstrassCurve A}
    {P : A⟦X⟧ × A⟦X⟧} {φ : A⟦X⟧} (h : ConstantCoeffPowerSeriesCondition W P φ) :
    ConstantCoeffPowerSeriesCondition W (expand q hq P.1, expand q hq P.2) (expand q hq φ) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by simp [h1], ?_⟩
  have hu : corollariesInProof_45 W (expand q hq P.1, expand q hq P.2) = expand q hq (corollariesInProof_45 W P) := by
    simp [corollariesInProof_45, expand_C, map_ofNat]
  rw [hu, powerSeriesEqExpand, powerSeriesEqExpand, ← h2, map_mul]
  ring

end Maps

section IsCMCondition

open scoped Classical

variable (W : WeierstrassCurve ℤ) (p : ℕ) [Fact p.Prime] {K : Type} [Field K]
  [Algebra (ZMod p) K] (ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K)

private def CastRingHomZModCondition (φ : ℚ⟦X⟧)
    (R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point) : Prop :=
  ∃ P : ℤ⟦X⟧ × ℤ⟦X⟧, CastRingHomCondition_2 W P φ ∧
    IdealSpanCondition (W.map (Int.castRingHom (ZMod p))) ι
      (P.1.map (Int.castRingHom (ZMod p)), P.2.map (Int.castRingHom (ZMod p))) R

private lemma inlInProof_53 : CastRingHomZModCondition W p ι 0 0 :=
  ⟨(0, 0), ⟨⟨by simp, by simp, by simp⟩, by simp, by simp⟩, Or.inl ⟨by simp, rfl⟩⟩

variable {W p ι}

private lemma CastRingHomZModCondition.analyticAtEqEval (hT : WeierstrassCurveCondition_2) (hL : WeierstrassCurveCondition_3) (hE : WeierstrassCurveInjectiveCondition_2)
    (hC : WeierstrassCurveInjectiveCondition) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : CastRingHomZModCondition W p ι φ R) (h₂ : CastRingHomZModCondition W p ι ψ S) :
    CastRingHomZModCondition W p ι (-φ - ψ) (-R - S) := by
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h₁
  obtain ⟨Q, ⟨hQ, hψ⟩, hAddLeS⟩ := h₂
  obtain ⟨T, hT', hcol⟩ := hT ℤ W P Q hP hQ
  have hPowEqLeTrans_14 := coeffZeroEqConstantCoeffApplyCoeff (Int.castRingHom ℚ) hT'
  have differentiableOnEqExp := hL ℚ _ _ _ _ φ ψ (coeffZeroEqConstantCoeffApplyCoeff _ hP) (coeffZeroEqConstantCoeffApplyCoeff _ hQ) hPowEqLeTrans_14
    (mapOfNatPowerSeries _ hcol) hφ hψ
  have ncardInProof_5 := coeffZeroEqConstantCoeffApplyCoeff (Int.castRingHom (ZMod p)) hT'
  obtain ⟨U, hU, -⟩ := (hE (ZMod p) K _ ι hι _ ncardInProof_5).1
  have hsum := hC (ZMod p) K _ ι hι _ _ _ R S U (coeffZeroEqConstantCoeffApplyCoeff _ hP) (coeffZeroEqConstantCoeffApplyCoeff _ hQ)
    ncardInProof_5 (mapOfNatPowerSeries _ hcol) hPR hAddLeS hU
  have hU' : U = -R - S := by
    rw [← sub_eq_zero, ← hsum]
    abel
  exact ⟨T, ⟨hT', differentiableOnEqExp⟩, hU' ▸ hU⟩

private lemma CastRingHomZModCondition.existsCharZeroIsAlgClosed (hT : WeierstrassCurveCondition_2) (hL : WeierstrassCurveCondition_3) (hE : WeierstrassCurveInjectiveCondition_2)
    (hC : WeierstrassCurveInjectiveCondition) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : CastRingHomZModCondition W p ι φ R) : CastRingHomZModCondition W p ι (-φ) (-R) := by
  simpa using h.analyticAtEqEval hT hL hE hC hι (inlInProof_53 W p ι)

private lemma CastRingHomZModCondition.add (hT : WeierstrassCurveCondition_2) (hL : WeierstrassCurveCondition_3) (hE : WeierstrassCurveInjectiveCondition_2)
    (hC : WeierstrassCurveInjectiveCondition) (hι : Function.Injective ι) {φ ψ : ℚ⟦X⟧}
    {R S : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h₁ : CastRingHomZModCondition W p ι φ R) (h₂ : CastRingHomZModCondition W p ι ψ S) :
    CastRingHomZModCondition W p ι (φ + ψ) (R + S) := by
  simpa [neg_sub, sub_neg_eq_add, add_comm] using
    ((h₁.analyticAtEqEval hT hL hE hC hι h₂).existsCharZeroIsAlgClosed hT hL hE hC hι)

private lemma CastRingHomZModCondition.natAbsInProof_5 (hT : WeierstrassCurveCondition_2) (hL : WeierstrassCurveCondition_3) (hE : WeierstrassCurveInjectiveCondition_2)
    (hC : WeierstrassCurveInjectiveCondition) (hι : Function.Injective ι) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : CastRingHomZModCondition W p ι φ R) (m : ℤ) : CastRingHomZModCondition W p ι (m • φ) (m • R) := by
  induction m using Int.induction_on with
  | zero => simpa using inlInProof_53 W p ι
  | succ m ih => simpa [add_smul] using ih.add hT hL hE hC hι h
  | pred m ih =>
    convert ih.add hT hL hE hC hι (h.existsCharZeroIsAlgClosed hT hL hE hC hι) using 1 <;>
      rw [sub_smul, one_smul, sub_eq_add_neg]

private lemma CastRingHomZModCondition.powerSeriesExpand (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p) {φ : ℚ⟦X⟧}
    {R : ((W.map (Int.castRingHom (ZMod p))).baseChange K).toAffine.Point}
    (h : CastRingHomZModCondition W p ι φ R) :
    CastRingHomZModCondition W p ι (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)
      (Affine.Point.map (W' := W.map (Int.castRingHom (ZMod p))) F R) := by
  have hp := (Fact.out : p.Prime).ne_zero
  have hι : ∀ f : (ZMod p)⟦X⟧, ι (PowerSeries.expand p hp f) = F (ι f) := by
    intro f
    rw [hF, ← map_pow, ← map_frobenius_expand p hp, ZMod.frobenius_zmod, PowerSeries.map_id]
    rfl
  obtain ⟨P, ⟨hP, hφ⟩, hPR⟩ := h
  refine ⟨(PowerSeries.expand p hp P.1, PowerSeries.expand p hp P.2),
    ⟨expandInProof_4 p hp hP, ?_⟩, ?_⟩
  · simpa using expandInProof_3 p hp hφ
  · rcases hPR with ⟨h0, rfl⟩ | ⟨x, y, hxy, rfl, hx, hy⟩
    · dsimp only at h0
      exact Or.inl ⟨by dsimp only; rw [map_expand, h0, map_zero], rfl⟩
    · refine Or.inr ⟨F x, F y, _, Affine.Point.map_some F hxy, ?_, ?_⟩
      · simp only [map_expand, hι, ← map_mul, hx]
      · simp only [map_expand, hι, ← map_mul, hy, map_neg, map_one]

private lemma CastRingHomZModCondition.deep (hD : WeierstrassCurvePrimeCondition_5) {ψ : ℚ⟦X⟧} (h : CastRingHomZModCondition W p ι ψ 0)
    (n : ℕ) :
    ¬ p ∣ (coeff n ψ / p : ℚ).den := by
  obtain ⟨P, hP, hPR⟩ := h
  refine hD W P ψ p Fact.out hP (fun m ↦ ?_) n
  rcases hPR with ⟨h0, -⟩ | ⟨x, y, hxy, h0, -⟩
  · dsimp only at h0
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← eq_intCast (Int.castRingHom (ZMod p)),
      ← coeff_map, h0, map_zero]
  · exact absurd h0 (by simp)

private lemma coeffDivisibility_2 (hT : WeierstrassCurveCondition_2) (hL : WeierstrassCurveCondition_3)
    (hE : WeierstrassCurveInjectiveCondition_2) (hC : WeierstrassCurveInjectiveCondition) (hG : WeierstrassCurvePrimeCondition_7) (hB : WeierstrassCurvePrimeCondition_6)
    (hD : WeierstrassCurvePrimeCondition_5) (hι : Function.Injective ι) (F : K →ₐ[ZMod p] K) (hF : ∀ z, F z = z ^ p)
    {P : ℤ⟦X⟧ × ℤ⟦X⟧} {φ : ℚ⟦X⟧} (hP : CastRingHomCondition_2 W P φ) (n : ℕ) :
    ¬ p ∣ (coeff n ((p : ℤ) • φ +
      (-cardZMod W p) • PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ +
      corollariesInProof_16 W p • PowerSeries.expand p (Fact.out : p.Prime).ne_zero
        (PowerSeries.expand p (Fact.out : p.Prime).ne_zero φ)) / p : ℚ).den := by
  have coneInProof_46 := coeffZeroEqConstantCoeffApplyCoeff (Int.castRingHom (ZMod p)) hP.1
  obtain ⟨R, hR, -⟩ := (hE (ZMod p) K _ ι hι _ coneInProof_46).1
  have h0 : CastRingHomZModCondition W p ι φ R := ⟨P, hP, hR⟩
  have h1 := h0.powerSeriesExpand F hF
  have h2 := h1.powerSeriesExpand F hF
  have hc : CastRingHomZModCondition W p ι _ (baseChangeToAffine_3 (W.map (Int.castRingHom (ZMod p))) F p
      (-cardZMod W p) (corollariesInProof_16 W p) R) :=
    ((h0.natAbsInProof_5 hT hL hE hC hι p).add hT hL hE hC hι
      (h1.natAbsInProof_5 hT hL hE hC hι (-cardZMod W p))).add hT hL hE hC hι
      (h2.natAbsInProof_5 hT hL hE hC hι (corollariesInProof_16 W p))
  have hz : baseChangeToAffine_3 (W.map (Int.castRingHom (ZMod p))) F p (-cardZMod W p)
      (corollariesInProof_16 W p) R = 0 := by
    by_cases hUnivGtGood : (p : ℤ) ∣ W.Δ
    · simpa [corollariesInProof_16, hUnivGtGood] using (hB W p hUnivGtGood).2 K F hF R
    · have hε : corollariesInProof_16 W p = 1 := by simp [corollariesInProof_16, hUnivGtGood]
      rw [hε] at hc ⊢
      rcases hR with ⟨-, rfl⟩ | ⟨x, y, hxy, rfl, hx⟩
      · simp [baseChangeToAffine_3]
      have htrImpl := (hE (ZMod p) K _ ι hι _ coneInProof_46).2 x y hxy (Or.inr ⟨x, y, hxy, rfl, hx⟩)
      have halg := (hG W p hUnivGtGood).2 K F hF x y hxy htrImpl
      obtain ⟨Q, hQ, hQR⟩ := hc
      revert halg hQR
      generalize baseChangeToAffine_3 _ F p (-cardZMod W p) 1 (.some x y hxy) = S
      rintro halg hQR
      rcases S with _ | ⟨x', y', h'⟩
      · rfl
      · have := (hE (ZMod p) K _ ι hι _ (coeffZeroEqConstantCoeffApplyCoeff _ hQ.1)).2 x' y' h' hQR
        exact absurd (by simpa using halg) this
  rw [hz] at hc
  exact hc.deep hD n

end IsCMCondition

private lemma coeffIdentity_128 (W : WeierstrassCurve ℤ) (p : ℕ) (hp : p ≠ 0)
    (φ : ℚ⟦X⟧) (n : ℕ) :
    coeff n ((p : ℤ) • φ + (-cardZMod W p) • PowerSeries.expand p hp φ +
      corollariesInProof_16 W p • PowerSeries.expand p hp (PowerSeries.expand p hp φ)) =
    p * coeff n φ - (if p ∣ n then cardZMod W p * coeff (n / p) φ else 0) +
      (if p ^ 2 ∣ n then corollariesInProof_16 W p * coeff (n / p ^ 2) φ else 0) := by
  rw [← expand_mul, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, coeff_expand,
    coeff_expand, ← sq]
  split_ifs <;> simp [zsmul_eq_mul] <;> ring

theorem fractionRingZMod : CorollariesCondition_200 := by
  intro hT hL hE hC hG hB hD W P φ hP p n hp
  have := Fact.mk hp
  let K := FractionRing (ZMod p)⟦X⟧
  let ι : (ZMod p)⟦X⟧ →ₐ[ZMod p] K := IsScalarTower.toAlgHom (ZMod p) (ZMod p)⟦X⟧ K
  have hι : Function.Injective ι := IsFractionRing.injective (ZMod p)⟦X⟧ K
  let F : K →ₐ[ZMod p] K := FiniteField.frobeniusAlgHom (ZMod p) K
  have hF : ∀ z, F z = z ^ p := fun z ↦ by simp [F, ZMod.card]
  have := coeffDivisibility_2 hT hL hE hC hG hB hD hι F hF hP n
  rwa [coeffIdentity_128] at this

end Corollaries
