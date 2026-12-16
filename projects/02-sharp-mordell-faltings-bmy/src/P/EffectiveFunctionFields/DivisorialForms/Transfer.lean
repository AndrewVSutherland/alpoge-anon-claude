import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
import P.EffectiveFunctionFields.DivisorialForms.BoundedDegree
import P.EffectiveFunctionFields.DivisorialForms.DegreeOfLeE
import P.EffectiveFunctionFields.DivisorialForms.TraceMemAdjoin
import P.EffectiveFunctionFields.DivisorialForms.IntermediateFieldIdentity
import P.EffectiveFunctionFields.DivisorialForms.AvoidsCenters

noncomputable section

namespace Arithmetic.MilnorWood.Cone

open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality
open MvPolynomial Module Arithmetic.V Arithmetic.V.EffectiveForm TupleHeightInequality

namespace nonnegativeGtValuationCondition

variable {K : Type} [Field K] [CharZero K]

def intermediateFieldInProof_62 : ℚ ≃+* (⊥ : IntermediateField ℚ K) :=
  (IntermediateField.botEquiv ℚ K).symm.toRingEquiv

theorem aevalMvPolynomial_12 {σ : Type} (T : σ → K) (c : MvPolynomial σ ℚ) :
    aeval T (MvPolynomial.mapEquiv σ (intermediateFieldInProof_62 (K := K)) c) = aeval T c := by
  rw [MvPolynomial.mapEquiv_apply]
  change eval₂ (algebraMap _ K) T (map _ c) = eval₂ (algebraMap ℚ K) T c
  rw [eval₂_map]
  congr 1

theorem existsMvPolynomialMapEquiv {σ : Type} (c : MvPolynomial σ (⊥ : IntermediateField ℚ K)) :
    ∃ c' : MvPolynomial σ ℚ, MvPolynomial.mapEquiv σ (intermediateFieldInProof_62 (K := K)) c' = c :=
  ⟨_, RingEquiv.apply_symm_apply _ c⟩

theorem xMemAdjoin_3 {S : Set K} {x : K}
    (hx : x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S) : x ∈ Algebra.adjoin ℚ S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    obtain ⟨a, ha⟩ := IntermediateField.mem_bot.1 r.2
    have h : algebraMap (⊥ : IntermediateField ℚ K) K r = algebraMap ℚ K a := ha.symm
    rw [h]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem xMemAdjoin_5 {S : Set K} {x : K} (hx : x ∈ Algebra.adjoin ℚ S) :
    x ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) S := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap r =>
    rw [IsScalarTower.algebraMap_apply ℚ (⊥ : IntermediateField ℚ K) K]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem aevalMemAdjoin {n : ℕ} (T : Fin n → K)
    (c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K)) :
    aeval T c ∈ Algebra.adjoin ℚ (Set.range T) := by
  apply xMemAdjoin_3
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨c, rfl⟩

theorem isIntegralInProof_3 {R : Type} [CommRing R] [Algebra R K] (A : Subalgebra R K) {x : K}
    (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (x := (⟨x, hx⟩ : A))

def mvPolynomialIdentity_12 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) : A₁ →+* A₂ where
  toFun a := ⟨a, h a a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isIntegralInProof_26 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K] [Algebra R₂ K]
    (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsIntegral A₁ x) : IsIntegral A₂ x := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p.map (mvPolynomialIdentity_12 A₁ A₂ h), hp.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hpx

theorem isAlgebraicAdjoin_7 {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂] [Algebra R₁ K]
    [Algebra R₂ K] (A₁ : Subalgebra R₁ K) (A₂ : Subalgebra R₂ K) (h : ∀ x ∈ A₁, x ∈ A₂) {x : K}
    (hx : IsAlgebraic A₁ x) : IsAlgebraic A₂ x := by
  obtain ⟨p, hp0, hpx⟩ := hx
  have hf : Function.Injective (mvPolynomialIdentity_12 A₁ A₂ h) := fun a b hab => by
    have h' := congrArg Subtype.val hab
    exact Subtype.ext h'
  refine ⟨p.map (mvPolynomialIdentity_12 A₁ A₂ h), (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  exact hpx

theorem isTranscendenceBasisIntermediate {n : ℕ} {T : Fin n → K} (hT : IsTranscendenceBasis ℚ T) :
    IsTranscendenceBasis (⊥ : IntermediateField ℚ K) T := by
  obtain ⟨hind, halg⟩ := isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.1 hT
  refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.2 ⟨?_, ?_⟩
  · refine algebraicIndependent_iff.2 fun p hp => ?_
    obtain ⟨c, rfl⟩ := existsMvPolynomialMapEquiv p
    rw [aevalMvPolynomial_12] at hp
    rw [algebraicIndependent_iff.1 hind c hp, map_zero]
  · exact ⟨fun x => isAlgebraicAdjoin_7 _ _ (fun y hy => xMemAdjoin_5 hy)
      (halg.isAlgebraic x)⟩

theorem intermediateFieldInProof_50 {ι : Type} [Fintype ι] (y : ι → K)
    (hy : IntermediateField.adjoin ℚ (Set.range y) = ⊤) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  classical
  refine ⟨Finset.univ.image y, ?_⟩
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hy]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem isUnitIdentity {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ) {x : K}
    (h1 : v x ≤ 1) (h2 : v x⁻¹ ≤ 1) (hx : x ≠ 0) : v x = 1 := by
  refine le_antisymm h1 (not_lt.1 fun hlt => ?_)
  have h : v (x * x⁻¹) < 1 := by
    rw [map_mul]
    calc v x * v x⁻¹ ≤ v x * 1 := mul_le_mul_right h2 _
      _ < 1 := by rwa [mul_one]
  rw [mul_inv_cancel₀ hx, map_one] at h
  exact lt_irrefl _ h

theorem univMembership {n : ℕ} (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K)
    (h : ∀ i j, M i j ∈ O) : M.det ∈ O := by
  rw [Matrix.det_apply]
  refine sum_mem fun σ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (prod_mem fun i _ => h _ _) _

theorem clear {n : ℕ} (T : Fin n → K) (q : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K))
    (hq : Prime q) (R : Subalgebra ℚ K)
    (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K),
      ¬ q ∣ b ∧ x * aeval T b = aeval T a)
    (x : K) (hx : IsIntegral R x) :
    ∃ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ K), ¬ q ∣ c ∧
      IsIntegral (Algebra.adjoin ℚ (Set.range T)) (aeval T c * x) := by
  classical
  obtain ⟨p, hp, hpx⟩ := hx
  choose A Bd hBd hAB using fun k => (hR (p.coeff k : K)).1 (p.coeff k).2
  obtain ⟨N, hN⟩ : ∃ N, p.natDegree = N := ⟨_, rfl⟩
  refine ⟨∏ k ∈ Finset.range (N + 1), Bd k, ?_, ?_⟩
  · rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hBd k hk
  set c := ∏ k ∈ Finset.range (N + 1), Bd k with hCEqAdd
  have hcR : aeval T c ∈ R := (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
  set s : R := ⟨aeval T c, hcR⟩
  have oneLeExpExp := Polynomial.scaleRoots_eval₂_eq_zero (algebraMap R K) (s := s) hpx
  have hmonImpl : ((p.scaleRoots s).map (algebraMap R K)).Monic :=
    ((Polynomial.monic_scaleRoots_iff s).2 hp).map _
  have hlift : (p.scaleRoots s).map (algebraMap R K) ∈
      Polynomial.lifts (algebraMap (Algebra.adjoin ℚ (Set.range T)) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map, Polynomial.coeff_scaleRoots, map_mul, map_pow, hN]
    suffices h : (p.coeff k : K) * aeval T c ^ (N - k) ∈ Algebra.adjoin ℚ (Set.range T) from
      ⟨⟨_, h⟩, rfl⟩
    rcases lt_trichotomy k N with hk | hk | hk
    · have hsplit : (p.coeff k : K) * aeval T c =
          aeval T (A k * ∏ j ∈ (Finset.range (N + 1)).erase k, Bd j) := by
        have hc : c = Bd k * ∏ j ∈ (Finset.range (N + 1)).erase k, Bd j :=
          (Finset.mul_prod_erase _ _ (Finset.mem_range.2 (by omega))).symm
        rw [hc, map_mul, ← mul_assoc, hAB k, map_mul]
      obtain ⟨e, he⟩ : ∃ e, N - k = e + 1 := ⟨N - k - 1, by omega⟩
      rw [he, pow_succ', ← mul_assoc, hsplit]
      exact mul_mem (aevalMemAdjoin T _) (pow_mem (aevalMemAdjoin T c) e)
    · rw [hk, Nat.sub_self, pow_zero, mul_one, ← hN, hp.coeff_natDegree]
      simp
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  obtain ⟨Q, hQ, -, isMaximalInProof_12⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmonImpl
  refine ⟨Q, isMaximalInProof_12, ?_⟩
  rw [← Polynomial.eval_map, hQ, Polynomial.eval_map]
  exact oneLeExpExp


theorem intermediateFieldInProof_76 (h : (⊤ : IntermediateField ℚ K).FG) :
    (⊤ : IntermediateField (⊥ : IntermediateField ℚ K) K).FG := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, ?_⟩
  apply IntermediateField.restrictScalars_injective ℚ
  rw [IntermediateField.restrictScalars_adjoin, IntermediateField.restrictScalars_top,
    eq_top_iff, ← hS]
  exact IntermediateField.adjoin.mono _ _ _ Set.subset_union_right

theorem aevalIdentity_568 {L R σ : Type} [Field L] [CommRing R] [Algebra R K] [Algebra R L]
    [Subsingleton (R →+* L)] (ι : K →+* L) (τ : σ → K) (H : MvPolynomial σ R) :
    ι (aeval τ H) = aeval (ι ∘ τ) H := by
  rw [MvPolynomial.map_aeval, MvPolynomial.aeval_eq_eval₂Hom]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

theorem isIntegralInProof_175 {L : Type} [Field L] [CharZero L] {n : ℕ} (ι : K →+* L)
    (τ : Fin n → K) (x : K) (hx : IsIntegral (ring (ι ∘ τ)) (ι x)) :
    IsIntegral (ring τ) x := by
  obtain ⟨p, hp, hpx⟩ := hx
  let f : ring τ →+* L := ι.comp (algebraMap (ring τ) K)
  have hlift : p.map (algebraMap (ring (ι ∘ τ)) L) ∈ Polynomial.lifts f := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro k
    rw [Polynomial.coeff_map]
    have hc : ((p.coeff k : L)) ∈ (ring τ).map ι.toRatAlgHom := by
      have h1 : (p.coeff k : L) ∈ Algebra.adjoin ℚ (Set.range (ι ∘ τ)) := (p.coeff k).2
      have h2 : Set.range (ι ∘ τ) = ι.toRatAlgHom '' Set.range τ := by
        rw [Set.range_comp]; rfl
      rwa [h2, Algebra.adjoin_image] at h1
    obtain ⟨y, hy, hyx⟩ := hc
    exact ⟨⟨y, hy⟩, by simpa [f] using hyx⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (hp.map _)
  refine ⟨q, hqm, ι.injective ?_⟩
  rw [map_zero, Polynomial.hom_eval₂]
  change Polynomial.eval₂ f (ι x) q = 0
  rw [← Polynomial.eval_map, hq, Polynomial.eval_map]
  exact hpx

theorem aevalMembership_6 {σ : Type} (O : ValuationSubring K) (τ : σ → K) (hτ : ∀ i, τ i ∈ O)
    (H : MvPolynomial σ ℤ) : aeval τ H ∈ O := by
  rw [aeval_def]
  exact MvPolynomial.eval₂_mem (fun i _ => by simpa using intCast_mem O (H.coeff i)) hτ

theorem valuationIffIsLocalRing_2 (O : ValuationSubring K) (x : K) :
    O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · intro h
    have hx : x ≠ 0 := by rintro rfl; simp at h
    refine ⟨hx, (O.valuation_le_one_iff _).1 h.le, (O.valuation_le_one_iff _).1 ?_⟩
    rw [map_inv₀, h, inv_one]
  · rintro ⟨hx, h1, h2⟩
    exact isUnitIdentity O.valuation ((O.valuation_le_one_iff _).2 h1) ((O.valuation_le_one_iff _).2 h2) hx

theorem transfer {L : Type} [Field L] [CharZero L] (ι : K →+* L) (O : ValuationSubring K)
    (O' : ValuationSubring L) (h : ∀ x, ι x ∈ O' ↔ x ∈ O) (x : K) :
    (O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1) ∧ (O'.valuation (ι x) = 1 ↔ O.valuation x = 1) ∧
    (O'.valuation (ι x) < 1 ↔ O.valuation x < 1) := by
  have h1 : O'.valuation (ι x) ≤ 1 ↔ O.valuation x ≤ 1 := by
    rw [O'.valuation_le_one_iff, O.valuation_le_one_iff, h]
  have h2 : O'.valuation (ι x) = 1 ↔ O.valuation x = 1 := by
    rw [valuationIffIsLocalRing_2, valuationIffIsLocalRing_2, ← map_inv₀, h, h, map_ne_zero]
  refine ⟨h1, h2, ?_⟩
  simp only [lt_iff_le_and_ne, ne_eq, h1, h2]

theorem aEqOne_2 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b : Γ} (ha : a ≤ 1)
    (hb : b ≤ 1) (h : a * b = 1) : a = 1 :=
  le_antisymm ha (h ▸ mul_le_of_le_one_right' hb)

theorem algOfSize {σ K : Type} [CommRing K] {y : σ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨P, hP, hb, h0⟩ := hx
  exact ⟨P, hP, (boundedDegree_2 _ Empty g g' P P).1 h hb, h0⟩

theorem huInProof_2 {n : ℕ} {z : Fin n → K} {g g' : ℕ} (h : g ≤ g') (hz : IndexMatrixCondition g z) :
    IndexMatrixCondition g' z := by
  obtain ⟨h1, h2, k, hk, w, hw, hg⟩ := hz
  exact ⟨h1, h2.trans h, k, hk.trans h, w, fun l => algOfSize h (hw l), hg⟩

theorem aevalBound {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ} (τ : Fin n → K)
    (l : Fin n) (hτ : ∀ k, k ≠ l → τ k ∈ O) (hl : 1 ≤ O.valuation (τ l))
    (P : MvPolynomial (Fin n) ℤ) :
    O.valuation (aeval τ P) ≤ O.valuation (τ l) ^ P.totalDegree := by
  rw [aeval_def, eval₂_eq]
  apply Valuation.map_sum_le
  intro d hd
  rw [map_mul, map_prod]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [ValuationSubring.valuation_le_one_iff]
    simp
  have h2 : ∏ i ∈ d.support, O.valuation (τ i ^ d i) ≤
      O.valuation (τ l) ^ P.totalDegree := by
    calc ∏ i ∈ d.support, O.valuation (τ i ^ d i)
        ≤ ∏ i ∈ d.support, O.valuation (τ l) ^ d i := by
          apply Finset.prod_le_prod
          intro i _
          rw [map_pow]
          apply pow_le_pow_left'
          by_cases hi : i = l
          · rw [hi]
          · exact ((O.valuation_le_one_iff _).2 (hτ i hi)).trans hl
      _ = O.valuation (τ l) ^ ∑ i ∈ d.support, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ _ := pow_le_pow_right₀ hl (le_totalDegree hd)
  calc _ ≤ 1 * O.valuation (τ l) ^ P.totalDegree := mul_le_mul' h1 h2
    _ = _ := one_mul _

end nonnegativeGtValuationCondition

theorem nonnegativeGtValuationCondition : LiftAvoidsCentersCondition_3 := by
  intro polynomialInProof_117 hML hDL G G' liftInProof_39 logHeightInProof_12 hAlgebraMapIdentity_8 hClosureMembership s n P hP
  obtain ⟨hBs, nonnegativeGt, hms, hCs⟩ := hP
  have hG : ValuationCondition G := liftInProof_39.1
  obtain ⟨C0, hC0Impl⟩ := P.nonempty
  have hLogIdentity_406 : C0 ∈ P.log := P.sub hC0Impl
  obtain ⟨HomogeneousStdElimFderivData, hHouse, hCone_21, hCone_26⟩ := (hAlgebraMapIdentity_8 s n C0.Y (hCs C0 hLogIdentity_406).1).1
  have hns : n ≤ G s := hBs.2.1.trans (hG.valuationStrictBound_2 s).le
  obtain ⟨Hc, hHcNonneg, hPowEqBy_133, -, hCone_23⟩ := hClosureMembership (G s) n hns
  have phiInProof_4 : SizeCalculus.AlgOfSizeNatAbsCondition G := logHeightInProof_12.1
  have addBoundCls : ∀ C ∈ P.log, (∀ i, AlgOfSize (G s) C.Y.τ (C.t i)) ∧
      AlgOfSize (G s) C.Y.τ (C.a)⁻¹ := by
    intro C hC
    obtain ⟨hYLeS, htF, haS⟩ := hCs C hC
    let E : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (K := C.Y.K) (τ := Fin n) C.Y.τ hYLeS.1
    exact ⟨fun i => _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.algOfSize
      (hG.valuationStrictBound_2 s).le (htF.2 i), (phiInProof_4 E s C.a C.a haS haS).2.2.2.1⟩
  have hclr : ∀ C ∈ P.log, ∀ O : ValuationSubring C.Y.K, (∀ l, C.Y.τ l ∈ O) →
      ∀ x, AlgOfSize (G s) C.Y.τ x → O.valuation (aeval C.Y.τ Hc * x) ≤ 1 := by
    intro C _ O hO x hx
    have := hCone_23 C.Y O x hx 1 le_rfl (fun l => (O.valuation_le_one_iff _).2 (hO l))
    rwa [one_pow] at this
  have hCone_8 : C0.a ≠ 0 := P.ne C0 hLogIdentity_406
  have hWittVectorEqToRingHom : ∀ C : EtaleCoordinates P.B, ∀ {R : Type} [CommRing R] [Algebra R P.B.K] [Algebra R C.Y.K]
      [Subsingleton (R →+* C.Y.K)] (c : MvPolynomial (Fin n) R),
      C.ι (aeval P.B.τ c) = aeval C.Y.τ c := by
    intro C R _ _ _ _ c
    rw [_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalIdentity_568, C.map]
  have hint : ∀ f, P.SmoothMatrixMembershipCondition 1 f →
      IsIntegral (ring P.B.τ) (aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) * f) := by
    intro f hf
    simp only [SubmoduleLogEtaleCoordinatesRegData.SmoothMatrixMembershipCondition, mul_one, pow_one] at hf
    by_contra hρ
    have hLamBound_4 : ¬ IsIntegral (ring C0.Y.τ) (C0.ι (aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) * f)) := by
      intro h
      apply hρ
      refine _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.isIntegralInProof_175 C0.ι P.B.τ _ ?_
      rwa [C0.map]
    have hTB := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.isTranscendenceBasisIntermediate
      C0.Y.basis
    obtain ⟨q, v, R, B, e, hq, shiftInProof_7, polynomialAeval_26, hR, hB, -, hOneBound_30, hunit⟩ :=
      polynomialInProof_117 C0.Y.K ⊥ (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.intermediateFieldInProof_76 C0.Y.fg) n
        C0.Y.τ hTB _ (fun h => hLamBound_4 (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.isIntegralInProof_26
          _ _ (fun x hx =>
            _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.xMemAdjoin_3 hx) h))
    obtain ⟨q', rfl⟩ := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.existsMvPolynomialMapEquiv q
    have hq' : Prime q' := (MulEquiv.prime_iff (MvPolynomial.mapEquiv (Fin n)
      (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.intermediateFieldInProof_62 (K := C0.Y.K)))).1 hq
    set O := v.valuationSubring with latticeInProof_22
    have hE := v.isEquiv_valuation_valuationSubring
    have hmem : ∀ x, x ∈ O ↔ v x ≤ 1 := fun x => v.mem_valuationSubring_iff x
    have hValueEqZero_16 : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
      hOneBound_30 x ((hB x).2 (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.isIntegralInProof_3 R hx))
    have hAevalIdentity_75 : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        aeval C0.Y.τ c ∈ R :=
      fun c => (hR _).2 ⟨c, 1, hq.not_dvd_one, by simp⟩
    have hAevalIdentity_105 : ∀ c : MvPolynomial (Fin n) ℚ, v (aeval C0.Y.τ c) ≤ 1 := fun c => by
      rw [← _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalMvPolynomial_12]
      exact hValueEqZero_16 _ (hAevalIdentity_75 _)
    have hMvPolynomialIntermediate : ∀ c : MvPolynomial (Fin n) (⊥ : IntermediateField ℚ C0.Y.K),
        ¬ MvPolynomial.mapEquiv (Fin n)
          (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.intermediateFieldInProof_62 (K := C0.Y.K)) q' ∣ c →
        v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      have hNeInProof : aeval C0.Y.τ c ≠ 0 := by
        intro h0
        apply hc
        rw [algebraicIndependent_iff.1 hTB.1 c h0]
        exact dvd_zero _
      have hinv : (aeval C0.Y.τ c)⁻¹ ∈ R :=
        (hR _).2 ⟨1, c, hc, by rw [map_one, inv_mul_cancel₀ hNeInProof]⟩
      exact _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.isUnitIdentity v
        (hValueEqZero_16 _ (hAevalIdentity_75 c)) (hValueEqZero_16 _ hinv) hNeInProof
    have hAevalIdentity_89 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → v (aeval C0.Y.τ c) = 1 := by
      intro c hc
      rw [← _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalMvPolynomial_12]
      exact hMvPolynomialIntermediate _ (by rwa [map_dvd_iff])
    have hcont : ArithmeticCondition_2 O C0.Y.τ := by
      refine ⟨fun r => (hmem _).2 ?_, fun j => (hmem _).2 ?_⟩
      · have h : (r : C0.Y.K) = aeval C0.Y.τ (MvPolynomial.C r) := by
          rw [aeval_C]
          exact (eq_ratCast (algebraMap ℚ C0.Y.K) r).symm
        rw [h]
        exact hAevalIdentity_105 _
      · have h : C0.Y.τ j = aeval C0.Y.τ (MvPolynomial.X j : MvPolynomial (Fin n) ℚ) :=
          (aeval_X _ _).symm
        rw [h]
        exact hAevalIdentity_105 _
    have hValuationEqBy_15 : O.valuation (aeval C0.Y.τ q') < 1 := by
      rw [_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalMvPolynomial_12] at polynomialAeval_26
      exact hE.lt_one_iff_lt_one.1 polynomialAeval_26
    have hIsLocalRingDistinct : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c → O.valuation (aeval C0.Y.τ c) = 1 :=
      fun c hc => hE.eq_one_iff_eq_one.1 (hAevalIdentity_89 c hc)
    have hAbsurdIdentity : C0.ι (aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) * f) ∉ O := by
      rw [hmem]
      exact not_le.2 shiftInProof_7
    apply hAbsurdIdentity
    have hAevalIdentity_37 : ∀ Y : submoduleInProof_4 n, ∀ H : MvPolynomial (Fin n) ℤ,
        aeval Y.τ H = aeval Y.τ (MvPolynomial.map (algebraMap ℤ ℚ) H) :=
      fun Y H => (MvPolynomial.aeval_map_algebraMap ℚ _ _).symm
    have hle1 : ∀ H : MvPolynomial (Fin n) ℤ, O.valuation (aeval C0.Y.τ H) ≤ 1 := fun H =>
      (O.valuation_le_one_iff _).2
        (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalMembership_6 O _ hcont.2 H)
    by_cases hMvPolynomialDivisibility : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) (Hc * HomogeneousStdElimFderivData)
    ·
      set MatrixDecData := O.comap C0.ι with hSqrtEqMulNonneg_3
      have hm0 : ∀ x, C0.ι x ∈ O ↔ x ∈ MatrixDecData := fun x => ValuationSubring.mem_comap.symm
      have hAevalGtElim : ∀ r : ℚ, (r : P.B.K) ∈ MatrixDecData := fun r => by
        rw [← hm0, map_ratCast]; exact hcont.1 r
      obtain ⟨C, hC, OfFunCondition, hHcomapCover, hcomap⟩ := P.cover MatrixDecData hAevalGtElim
      have hm2Impl : ∀ x, C.ι x ∈ OfFunCondition ↔ x ∈ MatrixDecData := fun x => by
        rw [← hcomap, ValuationSubring.mem_comap]
      have dDvdT := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.transfer C0.ι MatrixDecData O hm0
      have trdegEqM := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.transfer C.ι MatrixDecData OfFunCondition hm2Impl
      have hContinuousOnEqBy_3 : ArithmeticCondition_2 OfFunCondition C.Y.τ := by
        refine ⟨hHcomapCover.1, fun j => ?_⟩
        rw [← congrFun C.map j, Function.comp_apply, hm2Impl, ← hm0]
        rw [← Function.comp_apply (f := C0.ι), C0.map]
        exact hcont.2 j
      have hValuationEqBy_39 : OfFunCondition.valuation (aeval C.Y.τ q') < 1 := by
        rw [← hWittVectorEqToRingHom C q']
        refine (trdegEqM _).2.2.2 ((dDvdT _).2.2.1 ?_)
        rw [hWittVectorEqToRingHom C0 q']
        exact hValuationEqBy_15
      have hMvPolynomial_18 : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q' ∣ c →
          OfFunCondition.valuation (aeval C.Y.τ c) = 1 := by
        intro c hc
        rw [← hWittVectorEqToRingHom C c]
        refine (trdegEqM _).2.1.2 ((dDvdT _).2.1.1 ?_)
        rw [hWittVectorEqToRingHom C0 c]
        exact hIsLocalRingDistinct c hc
      obtain ⟨hPowIdentity_298, hLogIdentity_3⟩ := (hDL n C.Y OfFunCondition).1 q' hq' hContinuousOnEqBy_3 hValuationEqBy_39 hMvPolynomial_18
      obtain ⟨u, hu⟩ := hf.1 C hC OfFunCondition hPowIdentity_298 hHcomapCover
      have hc2Impl := hclr C hC OfFunCondition hContinuousOnEqBy_3.2 _ (addBoundCls C hC).2
      have hValuationEqBy_62 : OfFunCondition.valuation (aeval C.Y.τ q') * OfFunCondition.valuation (eNNReal_2 C.Y.D u) ≤ 1 := by
        rw [← map_mul]; exact (OfFunCondition.valuation_le_one_iff _).2 (hLogIdentity_3 u)
      obtain ⟨r, hr⟩ := hMvPolynomialDivisibility
      have hr1 : OfFunCondition.valuation (aeval C.Y.τ r) ≤ 1 := by
        rw [OfFunCondition.valuation_le_one_iff, aeval_def]
        exact MvPolynomial.eval₂_mem (fun i _ => by simpa using hContinuousOnEqBy_3.1 (r.coeff i)) hContinuousOnEqBy_3.2
      have hu2 : OfFunCondition.valuation (aeval C.Y.τ HomogeneousStdElimFderivData) ≤ 1 := (OfFunCondition.valuation_le_one_iff _).2
        (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalMembership_6 OfFunCondition _ hContinuousOnEqBy_3.2 HomogeneousStdElimFderivData)
      have mvPolynomialEval_43 : OfFunCondition.valuation (aeval C.Y.τ (Hc * HomogeneousStdElimFderivData)) ≤ OfFunCondition.valuation (aeval C.Y.τ q') := by
        rw [hAevalIdentity_37 C.Y, hr, map_mul, map_mul]
        exact mul_le_of_le_one_right' hr1
      have arithmeticSubmoduleMatrix_87 : C.a ≠ 0 := P.ne C hC
      have hmid : OfFunCondition.valuation (aeval C.Y.τ (Hc * HomogeneousStdElimFderivData)) * OfFunCondition.valuation (C.ι f) ≤
          OfFunCondition.valuation (aeval C.Y.τ Hc * (C.a)⁻¹) * OfFunCondition.valuation (C.a * C.ι f) := by
        rw [← map_mul, ← map_mul]
        have he : aeval C.Y.τ Hc * (C.a)⁻¹ * (C.a * C.ι f) = aeval C.Y.τ Hc * C.ι f := by
          field_simp
        rw [he, map_mul, map_mul, map_mul]
        exact mul_le_mul' (mul_le_of_le_one_right' hu2) le_rfl
      rw [hm0, ← hm2Impl, ← OfFunCondition.valuation_le_one_iff, map_mul C.ι, map_pow C.ι, hWittVectorEqToRingHom C (Hc * HomogeneousStdElimFderivData),
        map_mul OfFunCondition.valuation, map_pow OfFunCondition.valuation]
      calc OfFunCondition.valuation (aeval C.Y.τ (Hc * HomogeneousStdElimFderivData)) ^ (P.m + 1) * OfFunCondition.valuation (C.ι f)
          = OfFunCondition.valuation (aeval C.Y.τ (Hc * HomogeneousStdElimFderivData)) ^ P.m *
            (OfFunCondition.valuation (aeval C.Y.τ (Hc * HomogeneousStdElimFderivData)) * OfFunCondition.valuation (C.ι f)) := by
            rw [pow_succ, mul_assoc]
        _ ≤ OfFunCondition.valuation (aeval C.Y.τ q') ^ P.m *
            (1 * OfFunCondition.valuation (eNNReal_2 C.Y.D u) ^ P.m) :=
            mul_le_mul' (pow_le_pow_left' mvPolynomialEval_43 _) (hmid.trans (mul_le_mul' hc2Impl hu))
        _ = (OfFunCondition.valuation (aeval C.Y.τ q') * OfFunCondition.valuation (eNNReal_2 C.Y.D u)) ^ P.m := by
            rw [one_mul, mul_pow]
        _ ≤ 1 := pow_le_one' hValuationEqBy_62 _
    ·
      have expInProof_149 : O.valuation (aeval C0.Y.τ (Hc * HomogeneousStdElimFderivData)) = 1 := by
        rw [hAevalIdentity_37]; exact hIsLocalRingDistinct _ hMvPolynomialDivisibility
      rw [map_mul, map_mul] at expInProof_149
      have hValuationIdentity_29 : O.valuation (aeval C0.Y.τ Hc) = 1 :=
        _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aEqOne_2 (hle1 Hc) (hle1 HomogeneousStdElimFderivData) expInProof_149
      have hValuationIdentity_31 : O.valuation (aeval C0.Y.τ HomogeneousStdElimFderivData) = 1 :=
        _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aEqOne_2 (hle1 HomogeneousStdElimFderivData) (hle1 Hc)
          (by rw [mul_comm]; exact expInProof_149)
      obtain ⟨hdivImpl, -⟩ := (hDL n C0.Y O).1 q' hq' hcont hValuationEqBy_15 hIsLocalRingDistinct
      have ht0Impl : ∀ i, C0.t i ∈ O := by
        intro i
        have := hclr C0 hLogIdentity_406 O hcont.2 _ ((addBoundCls C0 hLogIdentity_406).1 i)
        rwa [map_mul, hValuationIdentity_29, one_mul, O.valuation_le_one_iff] at this
      have hPBound_8 : O.valuation (C0.a)⁻¹ ≤ 1 := by
        have := hclr C0 hLogIdentity_406 O hcont.2 _ (addBoundCls C0 hLogIdentity_406).2
        rwa [map_mul, hValuationIdentity_29, one_mul] at this
      obtain ⟨u, hu1, hLe⟩ := hf.2 C0 hC0Impl O hdivImpl ⟨hcont.1, ht0Impl⟩
      have hderImpl := hCone_26 O hcont hValuationIdentity_31
      have hCone_5 : ∀ x y, x ∈ O → v y = 1 → x / y ∈ O := fun x y hx hy => by
        rw [hmem, map_div₀, hy, div_one]
        exact (hmem _).1 hx
      have hkeyImpl : ∀ z ∈ B, v z = 1 → ∀ j, C0.Y.D j z / z ∈ O := by
        intro z hz hz1Impl j
        obtain ⟨c, hc, hint⟩ := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.clear C0.Y.τ _ hq
          R hR z ((hB z).1 hz)
        have hc1 := hMvPolynomialIntermediate c hc
        have hAevalEqMapMul : v (aeval C0.Y.τ c * z) = 1 := by rw [map_mul, hc1, hz1Impl, one_mul]
        have h1 : C0.Y.D j (aeval C0.Y.τ c * z) ∈ O := hderImpl _ hint j
        have h2 : C0.Y.D j (aeval C0.Y.τ c) ∈ O :=
          hderImpl _ (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.isIntegralInProof_3 _
            (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalMemAdjoin C0.Y.τ c)) j
        have hcneImpl : aeval C0.Y.τ c ≠ 0 := fun h => by simp [h] at hc1
        have hzneImpl : z ≠ 0 := fun h => by simp [h] at hz1Impl
        have hidImpl : C0.Y.D j z / z = C0.Y.D j (aeval C0.Y.τ c * z) / (aeval C0.Y.τ c * z) -
            C0.Y.D j (aeval C0.Y.τ c) / aeval C0.Y.τ c := by
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
          field_simp
          ring
        rw [hidImpl]
        exact sub_mem (hCone_5 _ _ h1 hAevalEqMapMul) (hCone_5 _ _ h2 hc1)
      have hentry : ∀ j i, C0.Y.D j (u i) / u i ∈ O := by
        intro j i
        have hPlaceIdentity_3 : v (u i) = 1 := hE.eq_one_iff_eq_one.2 (hu1 i)
        obtain ⟨a, ha, b, hb, hvb, hab⟩ := hunit (u i) hPlaceIdentity_3
        have complexInProof_10 : b ≠ 0 := fun h => by simp [h] at hvb
        have hva : v a = 1 := by rw [← hab, map_mul, hPlaceIdentity_3, hvb, one_mul]
        have hy : u i = a / b := (eq_div_iff complexInProof_10).2 hab
        have hidImpl : C0.Y.D j (u i) / u i = C0.Y.D j a / a - C0.Y.D j b / b := by
          have hane : a ≠ 0 := fun h => by simp [h] at hva
          rw [hy, Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
          field_simp
        rw [hidImpl]
        exact sub_mem (hkeyImpl a ha hva j) (hkeyImpl b hb hvb j)
      have basisInProof_18 : O.valuation (eNNReal_2 C0.Y.D u) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (_root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.univMembership O _
          fun j i => hentry j i)
      rw [← O.valuation_le_one_iff, map_mul C0.ι, map_pow C0.ι, hWittVectorEqToRingHom C0 (Hc * HomogeneousStdElimFderivData),
        map_mul O.valuation, map_pow O.valuation, map_mul (aeval C0.Y.τ), map_mul O.valuation,
        hValuationIdentity_29, hValuationIdentity_31, one_mul, one_pow, one_mul]
      have he : C0.ι f = (C0.a)⁻¹ * (C0.a * C0.ι f) := by field_simp
      rw [he, map_mul]
      calc O.valuation (C0.a)⁻¹ * O.valuation (C0.a * C0.ι f)
          ≤ 1 * O.valuation (eNNReal_2 C0.Y.D u) ^ P.m := mul_le_mul' hPBound_8 hLe
        _ ≤ 1 := by rw [one_mul]; exact pow_le_one' basisInProof_18 _
  have hFixingSubgroupEqMemFixingSubgroup : ∀ C : EtaleCoordinates P.B, ∀ k, C.Y.τ k = C.ι (P.B.τ k) := fun C k => (congrFun C.map k).symm
  set E := P.m * (Hc * HomogeneousStdElimFderivData).totalDegree + HomogeneousStdElimFderivData.totalDegree + G (G s) with hBallIdentity_2
  have hdc : Hc.totalDegree ≤ G^[2] s := hPowEqBy_133.1
  have hdu : HomogeneousStdElimFderivData.totalDegree ≤ G^[1] s := hCone_21.1
  have isIntegralInProof_187 : (Hc * HomogeneousStdElimFderivData).totalDegree ≤ G^[3] s :=
    (totalDegree_mul _ _).trans (hG.add_memInProof hdc (hG.up hdu (by norm_num)))
  have hMBound : P.m ≤ G^[3] s := hms.trans (hG.bLePow 3 s)
  have hMap_3 : E ≤ G^[6] s :=
    hG.add_memInProof (hG.add_memInProof (hG.mulLeMax hMBound isIntegralInProof_187) (hG.up hdu (by norm_num)))
      (hG.up (show G (G s) ≤ G^[2] s from le_rfl) (by norm_num))
  set s' := G^[6] s with hs'
  have hinf : ∀ f, P.SmoothMatrixMembershipCondition 1 f → ∀ l O, UpdateCondition_2 P.B.τ l O →
      aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) * f / P.B.τ l ^ s' ∈ O := by
    intro f hf l O hO
    simp only [SubmoduleLogEtaleCoordinatesRegData.SmoothMatrixMembershipCondition, mul_one, pow_one] at hf
    have hQ : ∀ r : ℚ, (r : P.B.K) ∈ O := (hO 0).1.1
    obtain ⟨C, hC, OfFunCondition, hHcomapCover, hcomap⟩ := P.cover O hQ
    have hm2Impl : ∀ x, C.ι x ∈ OfFunCondition ↔ x ∈ O := fun x => by
      rw [← hcomap, ValuationSubring.mem_comap]
    have tr := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.transfer C.ι O OfFunCondition hm2Impl
    have hz2 : C.ι ∘ Function.update P.B.τ l (P.B.τ l)⁻¹ =
        Function.update C.Y.τ l (C.Y.τ l)⁻¹ := by
      funext k
      by_cases hk : k = l
      · subst hk; simp [hFixingSubgroupEqMemFixingSubgroup C]
      · simp [Function.update_of_ne hk, hFixingSubgroupEqMemFixingSubgroup C]
    have hAI : UpdateCondition_2 C.Y.τ l OfFunCondition := by
      show ∀ h, ValuationMvPolynomialCondition_3 h OfFunCondition (Function.update C.Y.τ l (C.Y.τ l)⁻¹) l
      rw [← hz2]
      intro h
      obtain ⟨⟨-, hc2Impl⟩, hlt, hunImpl⟩ := hO h
      refine ⟨⟨hHcomapCover.1, fun j => (hm2Impl _).2 (hc2Impl j)⟩, (tr _).2.2.2 hlt, fun c hcb hcd => ?_⟩
      rw [← _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalIdentity_568]
      exact (tr _).2.1.2 (hunImpl c hcb hcd)
    obtain ⟨hPowIdentity_298, hLogIdentity_3⟩ := (hDL n C.Y OfFunCondition).2.1 l hAI
    obtain ⟨u, hu⟩ := hf.1 C hC OfFunCondition hPowIdentity_298 hHcomapCover
    have hL1Impl : OfFunCondition.valuation (eNNReal_2 C.Y.D u) ≤ 1 := (OfFunCondition.valuation_le_one_iff _).2 (hLogIdentity_3 u)
    obtain ⟨⟨-, hz0Impl⟩, hlt0, -⟩ := hAI 0
    have hMapOneIdentity : ∀ k, k ≠ l → C.Y.τ k ∈ OfFunCondition := fun k hk => by
      simpa [Function.update_of_ne hk] using hz0Impl k
    have inlInProof_57 : C.Y.τ l ≠ 0 := C.Y.basis.1.ne_zero l
    have hlt' : OfFunCondition.valuation (C.Y.τ l)⁻¹ < 1 := by simpa using hlt0
    set T := OfFunCondition.valuation (C.Y.τ l) with hT
    have coefficientNormInProof : 1 ≤ T := le_of_lt ((Valuation.one_lt_val_iff _ inlInProof_57).2 hlt')
    have hbdImpl : ∀ k, OfFunCondition.valuation (C.Y.τ k) ≤ T := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      · exact ((OfFunCondition.valuation_le_one_iff _).2 (hMapOneIdentity k hk)).trans coefficientNormInProof
    have hc2Impl := hCone_23 C.Y OfFunCondition _ (addBoundCls C hC).2 T coefficientNormInProof hbdImpl
    have hH := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalBound OfFunCondition C.Y.τ l hMapOneIdentity coefficientNormInProof
      (Hc * HomogeneousStdElimFderivData)
    have hRootIdentity_2 := _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.aevalBound OfFunCondition C.Y.τ l hMapOneIdentity coefficientNormInProof
      HomogeneousStdElimFderivData
    have arithmeticSubmoduleMatrix_87 : C.a ≠ 0 := P.ne C hC
    have hidImpl : C.ι (aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) * f) =
        aeval C.Y.τ (Hc * HomogeneousStdElimFderivData) ^ P.m * aeval C.Y.τ HomogeneousStdElimFderivData * (aeval C.Y.τ Hc * (C.a)⁻¹) *
          (C.a * C.ι f) := by
      rw [map_mul C.ι, map_pow C.ι, hWittVectorEqToRingHom C (Hc * HomogeneousStdElimFderivData), map_mul (aeval C.Y.τ)]
      field_simp
      ring
    have hvalImpl : OfFunCondition.valuation (C.ι (aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) * f)) ≤ T ^ E := by
      rw [hidImpl, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ (T ^ (Hc * HomogeneousStdElimFderivData).totalDegree) ^ P.m * T ^ HomogeneousStdElimFderivData.totalDegree * T ^ G (G s) * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (pow_le_pow_left' hH _) hRootIdentity_2) hc2Impl)
              (hu.trans (pow_le_one' hL1Impl _))
        _ = T ^ E := by
            rw [mul_one, ← pow_mul, ← pow_add, ← pow_add, hBallIdentity_2, Nat.mul_comm P.m]
    rw [← hm2Impl, map_div₀, map_pow, ← hFixingSubgroupEqMemFixingSubgroup C l, ← OfFunCondition.valuation_le_one_iff, map_div₀, map_pow]
    have hpos : 0 < T ^ s' := lt_of_lt_of_le zero_lt_one (one_le_pow₀ coefficientNormInProof)
    exact (div_le_one₀ hpos).2 (hvalImpl.trans (pow_le_pow_right₀ coefficientNormInProof hMap_3))
  have hValueNonneg_70 : IndexMatrixCondition s' P.B.τ :=
    _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.huInProof_2 (hG.bLePow 6 s) hBs
  obtain ⟨N, e, he, hspanImpl⟩ := (hAlgebraMapIdentity_8 s' n P.B hValueNonneg_70).2.1
  have hPowEqIterateOne : G s' = G^[7] s := (Function.iterate_succ_apply' G 6 s).symm
  have hc0 : aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ≠ 0 := by
    rw [← MvPolynomial.aeval_map_algebraMap ℚ]
    intro h0
    apply mul_ne_zero hHcNonneg hHouse
    have := (injective_iff_map_eq_zero _).1 P.B.basis.1 _ h0
    exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using this)
  have boundedDegree_138 : Bounded (G (G s) + G s) (Hc * HomogeneousStdElimFderivData) :=
    (boundedDegree_2 (Fin n) Empty _ _ Hc HomogeneousStdElimFderivData).2.2.2.2.2.2.1 hPowEqBy_133 hCone_21
  have hHp := (boundedDegree_2 (Fin n) Empty (G (G s) + G s) 0 (Hc * HomogeneousStdElimFderivData) (Hc * HomogeneousStdElimFderivData)).2.2.2.2.2.2.2.1
    boundedDegree_138 (P.m + 1)
  have heightLeFinrank : (P.m + 1) * (G (G s) + G s) ≤ G s' := by
    rw [hPowEqIterateOne]
    have h1 : P.m + 1 ≤ G^[1] s := by
      have := hG.valuationStrictBound_2 s; simp only [Function.iterate_one]; omega
    refine hG.up (i := 4) (hG.mulLeMax (hG.up (i := 1) h1 (by norm_num))
      (hG.add_memInProof (show G (G s) ≤ G^[2] s from le_rfl)
        (hG.up (i := 1) (show G s ≤ G^[1] s from le_rfl) (by norm_num)))) (by norm_num)
  have hMatrixBound_2 : Bounded (G s') ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1)) :=
    (boundedDegree_2 (Fin n) Empty _ _ ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1)) ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1))).1 heightLeFinrank hHp
  obtain ⟨i1Impl, -⟩ := P.one
  let subalgebraInProof_4 : FieldCharZeroCharZeroQuotData := FieldCharZeroCharZeroQuotData.mk (K := P.B.K) (τ := Fin n) P.B.τ hBs.1
  have tendstoAtTop_25 : ∀ k, AlgOfSize (G s') P.B.τ (P.B.τ k) := fun k =>
    _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.algOfSize
      (hG.1 (hG.bLePow 6 s))
      ((phiInProof_4 subalgebraInProof_4 s (P.y i1Impl) (P.y i1Impl) (nonnegativeGt.2 i1Impl) (nonnegativeGt.2 i1Impl)).2.2.2.2.1 k)
  have toSInProof : SizeCalculus.AlgOfSizeQuotOfSizeCondition G := logHeightInProof_12.2.1
  set c := aeval P.B.τ (Hc * HomogeneousStdElimFderivData) ^ (P.m + 1) with hCEqAdd
  have hc' : c ≠ 0 := pow_ne_zero _ hc0
  refine ⟨N, fun i => e i * c⁻¹, ⟨he.1.trans ?_, fun i => ?_⟩, ?_⟩
  · rw [hPowEqIterateOne]; exact liftInProof_39.le (i := 7) le_rfl (by norm_num)
  · let w : Option (Fin n) → P.B.K := fun o => o.elim (e i) P.B.τ
    have hw : ∀ o, AlgOfSize (G s') subalgebraInProof_4.y (w o) := by
      intro o; cases o with
      | none => exact he.2 i
      | some k => exact tendstoAtTop_25 k
    have hq : QuotOfSize (G s') w (e i * c⁻¹) := by
      refine ⟨MvPolynomial.X none, rename some ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1)), ?_,
        (boundedDegree_2 (Fin n) (Option (Fin n)) (G s') 0 ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1))
          ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1))).2.2.2.2.2.2.2.2.2.1 hMatrixBound_2 some, ?_, ?_⟩
      · have h1 := (boundedDegree_2 (Option (Fin n)) Empty 0 0 0 0).2.2.1 none
        exact (boundedDegree_2 _ Empty 1 _ (MvPolynomial.X none) (MvPolynomial.X none)).1
          (by have := hG.valuationStrictBound_2 s'; omega) h1
      · rw [aeval_rename]; simpa [w, Function.comp_def, hCEqAdd] using hc'
      · rw [aeval_rename, MvPolynomial.aeval_X]
        have : aeval (w ∘ some) ((Hc * HomogeneousStdElimFderivData) ^ (P.m + 1)) = c := by
          simp [w, Function.comp_def, hCEqAdd]
        rw [this]; simp [w]; field_simp
    have := (toSInProof subalgebraInProof_4 (G s') (Option (Fin n))).1 w (e i * c⁻¹) hw hq
    refine _root_.Arithmetic.MilnorWood.Cone.nonnegativeGtValuationCondition.algOfSize ?_ this
    rw [hPowEqIterateOne]
    exact liftInProof_39.le (i := 8) (show G (G^[7] s) ≤ G^[8] s from
      (Function.iterate_succ_apply' G 7 s).symm.le) (by norm_num)
  · intro f hf
    have hx := hspanImpl (c * f) (hint f hf) (hinf f hf)
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hx
    refine (Submodule.mem_span_range_iff_exists_fun ℚ).2 ⟨a, ?_⟩
    have : f = (c * f) * c⁻¹ := by field_simp
    rw [this, ← ha, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]

end Arithmetic.MilnorWood.Cone
