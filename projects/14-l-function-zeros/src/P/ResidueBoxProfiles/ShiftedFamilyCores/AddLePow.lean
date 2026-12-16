module

public import P.ResidueBoxProfiles.ShiftedFamilyCores.PairRev
public import P.ResidueConePoints.PrimewiseSpans.DistLeLog
public import P.ResidueConePoints.TransvectionCones.AppIncGt
public import P.GaloisReductionEstimates.UniformModularVariables.LastHlast
public import P.ResidueConePoints.ProfileSpans.ValuePos

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Pair

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter ArtinLSeries.FamilyOperations ArtinLSeries.ShiftedCoefficientFamilies ArtinLSeries.ShiftedCoefficientFamilies.SysCoreTheory

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ}

theorem isUnitMatrix_17 {R : Type*} [CommRing R] (r : ℕ) (s : R) : IsUnit (matrixInProof_53 r s) := by
  have hU : (matrixInProof_53 r s).IsUpperTriangular := by
    intro i l hli
    simp only [matrixInProof_53]
    rw [Nat.choose_eq_zero_of_lt (by exact_mod_cast hli), Nat.cast_zero, zero_mul]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_of_isUpperTriangular hU]
  simp [matrixInProof_53]

theorem aevalIdentityGt {m : ℕ} [NeZero m] (s : ZMod m) {Z : MixedSampleSpace → Fin (r + 1) → ZMod m} (hZImpl : IsUniformLocal Z) :
    IsUniformLocal fun o => aevalIdentity_6 s (Z o) := by
  have hs : Function.Surjective (matrixInProof_53 r s).mulVec := Matrix.mulVec_surjective_iff_isUnit.2 (isUnitMatrix_17 r s)
  exact hZImpl.comp (cardEqFintypeCardCardSubtype (Matrix.mulVecLin (matrixInProof_53 r s)).toAddMonoidHom hs)


theorem linearIndependentUniqueIffLinear {m : ℕ} [NeZero m] {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m} (hE : IsUniformLocal E) (φ : Φ) :
    IsUniformLocal fun o (l : Fin (r + 1)) => E o (φ, l) := by
  let f : (Φ × Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (φ, l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun p => if p.1 = φ then z p.2 else 0, by
    funext l; simp [f]⟩
  exact hE.comp (cardEqFintypeCardCardSubtype f hf)

theorem addGtRev {m : ℕ} [NeZero m] {E : MixedSampleSpace → Φ × Fin (r + 1) → ZMod m} (hE : IsUniformLocal E) (φ : Φ) :
    IsUniformLocal fun o (l : Fin (r + 1)) => E o (φ, Fin.rev l) := by
  let f : (Fin (r + 1) → ZMod m) →+ (Fin (r + 1) → ZMod m) :=
    { toFun := fun e l => e (Fin.rev l), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun z => ⟨fun l => z (Fin.rev l), by funext l; simp [f]⟩
  exact (linearIndependentUniqueIffLinear hE φ).comp (cardEqFintypeCardCardSubtype f hf)

theorem coreEqAevalIdentity (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : FinSignTypeAttributeData r)
    (Z : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (u : ℤ) :
    (w.core P).evalEqZero_2 (coneRev (w.sys P h) n b Z (some u)) =
      w.lNeCard P n b (fun i o => aevalIdentity_6 (u : ZMod ((P : ℕ) ^ n)) (Z o) i) := by
  simp only [coneRev, coneAevalIdentity, Cone.lNeCard, PairMemDomUpperData.lNeCard, PairMemDomUpperData.coneImpl, h, ↓reduceDIte]
  exact ZeroFreeHalfPlane.spanIdentity_10 (w.core P) _ _

theorem coreEqRev (P : Nat.Primes) (h : 7 ≤ (P : ℕ)) (n : ℕ) (b : FinSignTypeAttributeData r)
    (Z : MixedSampleSpace → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) :
    (w.core P).evalEqZero_2 (coneRev (w.sys P h) n b Z none) = w.lNeCard P n (b ∘ Fin.rev) (fun i o => Z o i) := by
  simp only [coneRev, coneRev_2, Cone.lNeCard, PairMemDomUpperData.lNeCard, PairMemDomUpperData.coneImpl, h, ↓reduceDIte]
  exact ZeroFreeHalfPlane.spanIdentity_10 (w.core P) _ _

theorem distCore_2 (P : Nat.Primes) (n : ℕ) (v : SpecAlgebraicClosureCarrier) (a : Φ → FinSignTypeAttributeData r)
    (ha : ∀ φ i, MeasurableCondition n (a φ i)) {ϱ : ℝ} (hLamBound_3 : ∀ φ i m μ, (a φ i m μ : ℝ) ≤ ϱ)
    (E E' : MixedSampleSpace → Φ × Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') {t : ℝ} (ht0Impl : 0 ≤ t)
    (ht1Impl : (r + 1) * t ≤ 1) (ht : ∀ α, eventProbability (fun o => E o α ≠ E' o α) ≤ t) :
    dist ((w.core P).evalEqZero_2 (coreInProof_24 (w := w) P n a E v)) ((w.core P).evalEqZero_2 (coreInProof_24 (w := w) P n a E' v)) ≤
      Fintype.card Φ * (4 * ϱ * (r + 1) * toFunToLex ((r + 1) * t) (n * Real.log P)) := by
  have hκ : ∀ s h, 0 ≤ toFunToLex s h := fun _ _ => Real.sqrt_nonneg _
  have hLogIdentity_77 : ∀ φ : Φ, 0 ≤ 4 * ϱ * (r + 1) * toFunToLex ((r + 1) * t) (n * Real.log P) := fun φ => by
    have : (0 : ℝ) ≤ ϱ := le_trans (by positivity) (hLamBound_3 φ 0 0 0)
    have := hκ ((r + 1) * t) (n * Real.log P)
    positivity
  rw [show (Fintype.card Φ : ℝ) * (4 * ϱ * (r + 1) * toFunToLex ((r + 1) * t) (n * Real.log P)) =
      ∑ _φ : Φ, 4 * ϱ * (r + 1) * toFunToLex ((r + 1) * t) (n * Real.log P) by
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]]
  by_cases h : 7 ≤ (P : ℕ)
  swap
  · simp only [coreInProof_24, h, ↓reduceDIte, dist_self]
    exact Finset.sum_nonneg fun φ _ => hLogIdentity_77 φ
  simp only [coreInProof_24, h, ↓reduceDIte, ZeroFreeHalfPlane.spanIdentity_10 (w.core P)]
  refine (distBound_7 _ _ _).trans (Finset.sum_le_sum fun φ _ => ?_)
  have hpr : ∀ l : Fin (r + 1), eventProbability (fun o => E o (φ, l) ≠ E' o (φ, l)) ≤ t := fun l => ht (φ, l)
  have hallImpl : ∀ (G : (Fin (r + 1) → ZMod ((P : ℕ) ^ n)) → Fin (r + 1) → ZMod ((P : ℕ) ^ n)) (i : Fin (r + 1)),
      eventProbability (fun o => G (fun l => E o (φ, l)) i ≠ G (fun l => E' o (φ, l)) i) ≤ (r + 1) * t := by
    intro G i
    refine le_trans (AbsSubLeExpectEqSumDivCardTheory.measureRealMonoSubmoduleLe (B := fun o => ∃ l ∈ (Finset.univ : Finset (Fin (r + 1))),
      E o (φ, l) ≠ E' o (φ, l)) fun o ho => ?_) ((sumBound_3 _ _).trans ?_)
    · by_contra hNeInProof
      exact ho (congrArg (fun z => G z i) (funext fun l => by
        by_contra hl
        exact hNeInProof ⟨l, Finset.mem_univ l, hl⟩))
    · calc ∑ l ∈ (Finset.univ : Finset (Fin (r + 1))), eventProbability (fun o => E o (φ, l) ≠ E' o (φ, l))
          ≤ ∑ _l ∈ (Finset.univ : Finset (Fin (r + 1))), t := Finset.sum_le_sum fun l _ => hpr l
        _ = (r + 1) * t := by simp
  have hSubtypeDistinct_3 : 0 ≤ (r + 1) * t := by positivity
  cases v with
  | none =>
    rw [coreEqRev P h, coreEqRev P h]
    have := w.distLeCard P (a := a φ ∘ Fin.rev) (fun i => ha φ _) (ϱ := ϱ) (fun i m μ => hLamBound_3 φ _ m μ)
      (E := fun i o => E o (φ, i)) (E' := fun i o => E' o (φ, i)) (linearIndependentUniqueIffLinear hE φ) (linearIndependentUniqueIffLinear hEImpl φ) hSubtypeDistinct_3 ht1Impl
      (fun i => hallImpl (fun z => z) i)
    simpa using this
  | some u =>
    rw [coreEqAevalIdentity P h, coreEqAevalIdentity P h]
    have := w.distLeCard P (a := a φ) (fun i => ha φ i) (ϱ := ϱ) (fun i m μ => hLamBound_3 φ i m μ)
      (E := fun i o => aevalIdentity_6 (u : ZMod ((P : ℕ) ^ n)) (fun l => E o (φ, l)) i)
      (E' := fun i o => aevalIdentity_6 (u : ZMod ((P : ℕ) ^ n)) (fun l => E' o (φ, l)) i)
      (aevalIdentityGt _ (linearIndependentUniqueIffLinear hE φ)) (aevalIdentityGt _ (linearIndependentUniqueIffLinear hEImpl φ)) hSubtypeDistinct_3 ht1Impl
      (fun i => hallImpl (fun z => aevalIdentity_6 (u : ZMod ((P : ℕ) ^ n)) z) i)
    simpa using this


theorem cLePow_7 {T x c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hx : 1 / 1000 ≤ x) (hc : c ≤ 10 ^ 5) :
    c ≤ T ^ x := by
  have coefficientNormInProof : (1 : ℝ) ≤ T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ T ^ (1 / 1000 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h3 : T ^ (1 / 1000 : ℝ) ≤ T ^ x := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof hx
  linarith

theorem mulNotMemNonunits_2 {T u v c : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (huv : 1 / 1000 ≤ v - u) (hc : c ≤ 10 ^ 5) :
    c * T ^ u ≤ T ^ v := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := cLePow_7 hT huv hc
  have h2 : T ^ v = T ^ (v - u) * T ^ u := by rw [← Real.rpow_add hT0Impl]; ring_nf
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hT0Impl.le _)

theorem addLePow_112 {T a τ e s W : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (hs : s ≤ 2 * a * (a * (τ / T)))
    (hW : W ≤ a * T ^ (-10 : ℝ)) : s + W ≤ 3 * (T ^ 4)⁻¹ := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h4 : (T ^ 4)⁻¹ = T ^ (-(4 : ℝ)) := by
    rw [Real.rpow_neg hT0Impl.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [h4]
  have hτ' : τ ≤ T ^ (-(84 : ℝ)) := by
    have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
      rw [div_le_iff₀ hT0Impl, ← Real.rpow_add_one hT0Impl.ne']
      convert he using 2
      norm_num
    have h2 := pow_le_pow_left₀ (div_nonneg he0.le hT0Impl.le) h1 4
    rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0Impl.le,
      show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
    linarith
  have hs' : s ≤ 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by
    have e1 : 2 * a * (a * (τ / T)) = 2 * (a * a) * τ / T := by ring
    rw [e1] at hs
    have e2 : a * a = T ^ (2 / 1000 : ℝ) := by rw [ha, ← Real.rpow_add hT0Impl]; norm_num
    rw [e2] at hs
    have e3Impl : T ^ (2 / 1000 + (-(84 : ℝ)) - 1) = T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      rw [Real.rpow_sub hT0Impl, Real.rpow_add hT0Impl, Real.rpow_one]
    have : 2 * T ^ (2 / 1000 : ℝ) * τ / T ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := by
      gcongr
    calc s ≤ 2 * T ^ (2 / 1000 : ℝ) * τ / T := hs
      _ ≤ 2 * T ^ (2 / 1000 : ℝ) * T ^ (-(84 : ℝ)) / T := this
      _ = 2 * T ^ (2 / 1000 + (-(84 : ℝ)) - 1) := by rw [e3Impl]; ring
  have hW' : W ≤ T ^ (1 / 1000 + (-(10 : ℝ))) := by
    rw [Real.rpow_add hT0Impl, ← ha]; exact hW
  have b1Impl := mulNotMemNonunits_2 (c := 2) hT (u := 2 / 1000 + (-(84 : ℝ)) - 1) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have b2Impl := mulNotMemNonunits_2 (c := 1) hT (u := 1 / 1000 + (-(10 : ℝ))) (v := -(4 : ℝ)) (by norm_num) (by norm_num)
  have := Real.rpow_nonneg hT0Impl.le (-(4 : ℝ))
  linarith

theorem cardLePow_2 {T τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e)
    (hτ : τ ≤ (e / T) ^ 4) : τ ≤ T ^ (-(84 : ℝ)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 : e / T ≤ T ^ (-(21 : ℝ)) := by
    rw [div_le_iff₀ hT0Impl, ← Real.rpow_add_one hT0Impl.ne']
    convert he using 2
    norm_num
  have h2 := pow_le_pow_left₀ (div_nonneg he0.le hT0Impl.le) h1 4
  rw [← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0Impl.le,
    show (-(21 : ℝ)) * ((4 : ℕ) : ℝ) = -(84 : ℝ) by norm_num] at h2
  linarith

theorem mulLePow_56 {T a τ e : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (he : e ≤ T ^ (-20 : ℝ)) (he0 : 0 < e) (hτ : τ ≤ (e / T) ^ 4) (inlInProof_57 : 0 < τ) :
    2 * a * (2 * a * (τ / T)) ≤ T ^ (-(84 : ℝ)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have h1 := cardLePow_2 hT he he0 hτ
  have e1 : 2 * a * (2 * a * (τ / T)) = (4 * T ^ (2 / 1000 - 1 : ℝ)) * τ := by
    rw [ha, Real.rpow_sub hT0Impl, Real.rpow_one, show (2 / 1000 : ℝ) = 1 / 1000 + 1 / 1000 by norm_num,
      Real.rpow_add hT0Impl]
    field_simp
    ring
  have b := mulNotMemNonunits_2 (c := 4) hT (u := 2 / 1000 - 1) (v := 0) (by norm_num) (by norm_num)
  rw [Real.rpow_zero] at b
  rw [e1]
  calc 4 * T ^ (2 / 1000 - 1 : ℝ) * τ ≤ 1 * T ^ (-(84 : ℝ)) := mul_le_mul b h1 inlInProof_57.le (by norm_num)
    _ = T ^ (-(84 : ℝ)) := one_mul _

theorem measurableCondition_2 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (t : ℝ≥0) : MeasurableCondition n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hd m μ) bot_le
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem powBoundInProof_1001 {T : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) :
    T ^ (-(1 / 2 : ℝ)) + T ^ (-(1 / 2 : ℝ)) ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have e5 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [e5]
  have b1Impl := mulNotMemNonunits_2 (c := 8) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  linarith

theorem powBoundInProof_642 {T a t h : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ)) (ht0Impl : 0 ≤ t)
    (ht : t ≤ T ^ (-(84 : ℝ))) (listHeightLog : 0 ≤ h) (hh : h ≤ a) : toFunToLex t h ≤ 2 * T ^ (-(21 : ℝ)) := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  unfold toFunToLex
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsq : (2 * T ^ (-(21 : ℝ))) ^ 2 = 4 * T ^ (-(42 : ℝ)) := by
    rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0Impl.le]
    norm_num
  rw [hsq]
  have h1 : t ^ ((3 : ℝ) / 4) ≤ T ^ (-(63 : ℝ)) := by
    have := Real.rpow_le_rpow ht0Impl ht (by norm_num : (0 : ℝ) ≤ 3 / 4)
    rw [← Real.rpow_mul hT0Impl.le] at this
    norm_num at this ⊢
    exact this
  have h2 : t * h ≤ T ^ (-(84 : ℝ)) * a := mul_le_mul ht hh listHeightLog (Real.rpow_nonneg hT0Impl.le _)
  have h3 : T ^ (-(84 : ℝ)) * a = T ^ (-(84 : ℝ) + 1 / 1000) := by rw [ha, ← Real.rpow_add hT0Impl]
  have b1Impl := mulNotMemNonunits_2 (c := 3) hT (u := -(63 : ℝ)) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  have b2Impl := mulNotMemNonunits_2 (c := 1) hT (u := -(84 : ℝ) + 1 / 1000) (v := -(42 : ℝ)) (by norm_num) (by norm_num)
  rw [h3] at h2
  have := Real.rpow_nonneg hT0Impl.le (-(42 : ℝ))
  linarith

theorem addLePow_231 {T a x y z : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ha : a = T ^ (1 / 1000 : ℝ))
    (hx : x ≤ T ^ (-(1 / 2 : ℝ))) (hy : y ≤ a * a * 3 / T) (hz : z ≤ 16 * a ^ 3 * T ^ (-(21 : ℝ))) :
    x + y + z ≤ T ^ (-((1 / 3 : ℝ) ^ 5)) / 4 := by
  have hT0Impl : 0 < T := lt_of_lt_of_le (by positivity) hT
  have e5 : -((1 / 3 : ℝ) ^ 5) = -(1 / 243) := by norm_num
  rw [e5]
  have hy' : a * a * 3 / T = 3 * T ^ (2 / 1000 - 1 : ℝ) := by
    rw [ha, ← Real.rpow_add hT0Impl, Real.rpow_sub hT0Impl, Real.rpow_one]
    ring_nf
  have hz' : 16 * a ^ 3 * T ^ (-(21 : ℝ)) = 16 * T ^ (3 / 1000 - 21 : ℝ) := by
    rw [ha, ← Real.rpow_natCast, ← Real.rpow_mul hT0Impl.le, mul_assoc, ← Real.rpow_add hT0Impl]
    norm_num
  have b1Impl := mulNotMemNonunits_2 (c := 12) hT (u := -(1 / 2)) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have b2Impl := mulNotMemNonunits_2 (c := 36) hT (u := 2 / 1000 - 1) (v := -(1 / 243)) (by norm_num) (by norm_num)
  have b3Impl := mulNotMemNonunits_2 (c := 192) hT (u := 3 / 1000 - 21) (v := -(1 / 243)) (by norm_num) (by norm_num)
  rw [hy'] at hy
  rw [hz'] at hz
  linarith

end ArtinLSeries.Pair
