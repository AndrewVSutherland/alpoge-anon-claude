module
public import P.FaltingsHeightBounds.GaussValuationResidues.HomeomorphReflCondition

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.Dual.ValuationAlgebraMapCondition_2
open Polynomial IntermediateField
open scoped NNReal

section Integral
variable (s : FieldPointAbsoluteValueStrictData) (g : ℕ)

def subringMvPolynomial_13 : Subring (MvPolynomial (Fin g) AlgebraicClosureCarrier) where
  carrier := {P | ∀ d, s.v (P.coeff d) ≤ 1}
  mul_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_mul]
    exact Valuation.map_sum_le _ fun x _ => by
      rw [map_mul]; exact mul_le_one' (hP _) (hP' _)
  one_mem' d := by
    rw [MvPolynomial.coeff_one]; split_ifs <;> simp
  add_mem' {P P'} hP hP' d := by
    rw [MvPolynomial.coeff_add]; exact Valuation.map_add_le _ (hP d) (hP' d)
  zero_mem' d := by simp
  neg_mem' {P} hP d := by simpa using hP d

def subringMvPolynomial_21 : Subring (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X] where
  carrier := {N | ∀ k, N.coeff k ∈ subringMvPolynomial_13 s g}
  mul_mem' {N N'} hN hN' k := by
    rw [coeff_mul]
    exact Subring.sum_mem _ fun x _ => Subring.mul_mem _ (hN _) (hN' _)
  one_mem' k := by
    rw [coeff_one]; split_ifs
    exacts [Subring.one_mem _, Subring.zero_mem _]
  add_mem' {N N'} hN hN' k := by
    rw [coeff_add]; exact Subring.add_mem _ (hN k) (hN' k)
  zero_mem' k := by simpa using Subring.zero_mem _
  neg_mem' {N} hN k := by simpa using Subring.neg_mem _ (hN k)

variable {s g}

theorem coeffCExactsMem_2 {P : MvPolynomial (Fin g) AlgebraicClosureCarrier} (hP : P ∈ subringMvPolynomial_13 s g) : C P ∈ subringMvPolynomial_21 s g :=
  fun k => by rw [coeff_C]; split_ifs; exacts [hP, Subring.zero_mem _]

theorem mvPolynomialMembership_72 : (X : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X]) ∈ subringMvPolynomial_21 s g :=
  fun k => by rw [coeff_X]; split_ifs; exacts [Subring.one_mem _, Subring.zero_mem _]

theorem derivativeMembership_2 {N : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X]} (hN : N ∈ subringMvPolynomial_21 s g) :
    derivative N ∈ subringMvPolynomial_21 s g := fun k => by
  rw [coeff_derivative]
  exact Subring.mul_mem _ (hN _) (Subring.add_mem _ (natCast_mem _ k) (Subring.one_mem _))

end Integral

def subringInProof_376 {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) : Subring (L × L) where
  carrier := {p | w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ}
  mul_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h1Impl, h2', h3Impl⟩ := hp'
    refine ⟨?_, ?_, ?_⟩
    · simpa using mul_le_one' h1 h1Impl
    · simpa using mul_le_one' h2 h2'
    · have e : (p * p').1 - (p * p').2 = p.1 * (p'.1 - p'.2) + (p.1 - p.2) * p'.2 := by simp; ring
      rw [e]
      refine Valuation.map_add_le _ ?_ ?_ <;> rw [map_mul]
      · calc w p.1 * w (p'.1 - p'.2) ≤ 1 * ρ := mul_le_mul' h1 h3Impl
          _ = ρ := one_mul ρ
      · calc w (p.1 - p.2) * w p'.2 ≤ ρ * 1 := mul_le_mul' h3 h2'
          _ = ρ := mul_one ρ
  one_mem' := by simp
  add_mem' {p p'} hp hp' := by
    obtain ⟨h1, h2, h3⟩ := hp
    obtain ⟨h1Impl, h2', h3Impl⟩ := hp'
    refine ⟨Valuation.map_add_le _ h1 h1Impl, Valuation.map_add_le _ h2 h2', ?_⟩
    have e : (p + p').1 - (p + p').2 = (p.1 - p.2) + (p'.1 - p'.2) := by simp; ring
    rw [e]; exact Valuation.map_add_le _ h3 h3Impl
  zero_mem' := by simp
  neg_mem' {p} hp := by
    obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨by simpa using h1, by simpa using h2, ?_⟩
    have e : (-p).1 - (-p).2 = -(p.1 - p.2) := by simp; ring
    rw [e, Valuation.map_neg]; exact h3

theorem subringIffSub {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) {p : L × L} :
    p ∈ subringInProof_376 w ρ ↔ w p.1 ≤ 1 ∧ w p.2 ≤ 1 ∧ w (p.1 - p.2) ≤ ρ := Iff.rfl

theorem evalLeMvPolynomial (s : FieldPointAbsoluteValueStrictData) {g : ℕ} {L : Type*} [Field L] (w : Valuation L ℝ≥0) (ρ : ℝ≥0) (ι : AlgebraicClosureCarrier →+* L)
    (hι : ∀ a, w (ι a) = s.v a) (X : Fin g → L) (t : Fin g → AlgebraicClosureCarrier) (hX : ∀ i, w (X i) ≤ 1)
    (ht : ∀ i, s.v (t i) ≤ 1) (algebraicClosureInProof_18 : ∀ i, w (X i - ι (t i)) ≤ ρ) (z : L) (e : AlgebraicClosureCarrier) (hz : w z ≤ 1)
    (he : s.v e ≤ 1) (hSubringMemDep : w (z - ι e) ≤ ρ) {N : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X]} (hN : N ∈ subringMvPolynomial_21 s g) :
    w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z) ≤ 1 ∧ s.v ((N.map (MvPolynomial.eval t)).eval e) ≤ 1 ∧
      w (N.eval₂ (MvPolynomial.eval₂Hom ι X) z - ι ((N.map (MvPolynomial.eval t)).eval e)) ≤ ρ := by
  set Φ : MvPolynomial (Fin g) AlgebraicClosureCarrier →+* L × L := MvPolynomial.eval₂Hom (ι.prod ι) fun i => (X i, ι (t i))
  have hmem : N.eval₂ Φ (z, ι e) ∈ subringInProof_376 w ρ := by
    rw [eval₂_eq_sum_range]
    refine Subring.sum_mem _ fun k _ => Subring.mul_mem _ ?_
      (Subring.pow_mem _ ((subringIffSub w ρ).2 ⟨hz, by simpa [hι] using he, hSubringMemDep⟩) _)
    refine MvPolynomial.eval₂_mem (fun d _ => ?_) (fun i => (subringIffSub w ρ).2 ⟨hX i, by simpa [hι] using ht i, algebraicClosureInProof_18 i⟩)
    exact (subringIffSub w ρ).2 ⟨by simpa [hι] using hN k d, by simpa [hι] using hN k d, by simp⟩
  have h1 : (N.eval₂ Φ (z, ι e)).1 = N.eval₂ (MvPolynomial.eval₂Hom ι X) z := by
    have hc : (RingHom.fst L L).comp Φ = MvPolynomial.eval₂Hom ι X :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.fst L L) (z, ι e)
    rw [hc] at this; simpa using this
  have h2 : (N.eval₂ Φ (z, ι e)).2 = ι ((N.map (MvPolynomial.eval t)).eval e) := by
    have hc : (RingHom.snd L L).comp Φ = ι.comp (MvPolynomial.eval t) :=
      MvPolynomial.ringHom_ext (fun a => by simp [Φ]) (fun i => by simp [Φ])
    have := Polynomial.hom_eval₂ N Φ (RingHom.snd L L) (z, ι e)
    rw [hc] at this
    rw [eval_map, Polynomial.hom_eval₂]; simpa using this
  obtain ⟨m1, prodEqMul, maxLeMaxRightMap⟩ := (subringIffSub w ρ).1 hmem
  rw [h1, h2, hι] at *
  exact ⟨m1, prodEqMul, maxLeMaxRightMap⟩

theorem oneBound_405 {L : Type*} [Field L] (w : Valuation L ℝ≥0) {p : L[X]} (hp : p.Monic)
    (hc : ∀ i, w (p.coeff i) ≤ 1) {x : L} (hx : p.eval x = 0) : w x ≤ 1 := by
  by_contra h
  push_neg at h
  have hx0 : x ≠ 0 := by rintro rfl; simp at h
  have hlt : w (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < w (x ^ p.natDegree) := by
    refine Valuation.map_sum_lt _ (by simp [hx0]) fun i hi => ?_
    rw [map_mul, map_pow, map_pow]
    calc w (p.coeff i) * w x ^ i ≤ 1 * w x ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
      _ = w x ^ i := one_mul _
      _ < w x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have heval : p.eval x = x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul, add_comm]
  have := Valuation.map_add_eq_of_lt_left w hlt
  rw [← heval, hx, map_zero] at this
  exact pow_ne_zero _ ((w.ne_zero_iff).2 hx0) (by rw [map_pow] at this; exact this.symm)

section Clear
variable {s : FieldPointAbsoluteValueStrictData} {g : ℕ} {E : Type*} [Field E] [Algebra AlgebraicClosureCarrier E] (u : Valuation E ℝ≥0) (T : Fin g → E)

def MvPolynomialCoeffCondition_7 (s : FieldPointAbsoluteValueStrictData) : Prop := ∀ x, u x ≤ 1 → ∃ A B : MvPolynomial (Fin g) AlgebraicClosureCarrier,
  (∀ d, s.v (A.coeff d) ≤ 1 ∧ s.v (B.coeff d) ≤ 1) ∧ u (MvPolynomial.aeval T B) = 1 ∧
    x * MvPolynomial.aeval T B = MvPolynomial.aeval T A

variable {u T}

theorem mvPolynomialIdentity_29 (hValuationIdentity : MvPolynomialCoeffCondition_7 u T s) (p : E[X]) (hp : ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ subringMvPolynomial_13 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ subringMvPolynomial_21 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  suffices h : ∀ I : Finset ℕ, ∃ D ∈ subringMvPolynomial_13 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∃ N ∈ subringMvPolynomial_21 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * ∑ i ∈ I, monomial i (p.coeff i) by
    obtain ⟨D, hD, hu, N, hN, h⟩ := h p.support
    exact ⟨D, hD, hu, N, hN, by rw [h, ← p.as_sum_support]⟩
  intro I
  induction I using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, 0, Subring.zero_mem _, by simp⟩
  | insert i I hi ih =>
    obtain ⟨D, hD, hu, N, hN, h⟩ := ih
    obtain ⟨A, B, hAB, hB, hx⟩ := hValuationIdentity _ (hp i)
    refine ⟨D * B, Subring.mul_mem _ hD fun d => (hAB d).2, by rw [map_mul, map_mul, hu, hB, one_mul],
      C B * N + C (D * A) * X ^ i, ?_, ?_⟩
    · exact Subring.add_mem _ (Subring.mul_mem _ (coeffCExactsMem_2 fun d => (hAB d).2) hN)
        (Subring.mul_mem _ (coeffCExactsMem_2 (Subring.mul_mem _ hD fun d => (hAB d).1))
          (Subring.pow_mem _ mvPolynomialMembership_72 _))
    · rw [Finset.sum_insert hi, ← C_mul_X_pow_eq_monomial]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X, h]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, ← hx, C_mul]
      ring

theorem mvPolynomialIdentity_420 (hValuationIdentity : MvPolynomialCoeffCondition_7 u T s) (Ps : Finset E[X])
    (hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1) :
    ∃ D ∈ subringMvPolynomial_13 s g, u (MvPolynomial.aeval T D) = 1 ∧ ∀ p ∈ Ps, ∃ N ∈ subringMvPolynomial_21 s g,
      N.map (MvPolynomial.aeval T).toRingHom = C (MvPolynomial.aeval T D) * p := by
  classical
  induction Ps using Finset.induction_on with
  | empty => exact ⟨1, Subring.one_mem _, by simp, by simp⟩
  | insert p Ps hp ih =>
    obtain ⟨D, hD, hu, h⟩ := ih fun q hq => hPs q (Finset.mem_insert_of_mem hq)
    obtain ⟨D', hD', hu', N', hN', h'⟩ := mvPolynomialIdentity_29 hValuationIdentity p (hPs p (Finset.mem_insert_self _ _))
    refine ⟨D * D', Subring.mul_mem _ hD hD', by rw [map_mul, map_mul, hu, hu', one_mul], fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · refine ⟨C D * N', Subring.mul_mem _ (coeffCExactsMem_2 hD) hN', ?_⟩
      rw [Polynomial.map_mul, h', map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring
    · obtain ⟨N, hN, hLogBound_45⟩ := h q hq
      refine ⟨C D' * N, Subring.mul_mem _ (coeffCExactsMem_2 hD') hN, ?_⟩
      rw [Polynomial.map_mul, hLogBound_45, map_C]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, C_mul]; ring

end Clear

theorem adjoinEqTop_36 {F : Type*} [Field F] [Algebra AlgebraicClosureCarrier F] {g : ℕ} (T : Fin g → F) :
    adjoin AlgebraicClosureCarrier (Set.range fun i => (⟨T i, subset_adjoin AlgebraicClosureCarrier _ ⟨i, rfl⟩⟩ : adjoin AlgebraicClosureCarrier (Set.range T))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hle : adjoin AlgebraicClosureCarrier (Set.range T) ≤ (adjoin AlgebraicClosureCarrier (Set.range fun i =>
      (⟨T i, subset_adjoin AlgebraicClosureCarrier _ ⟨i, rfl⟩⟩ : adjoin AlgebraicClosureCarrier (Set.range T)))).map (adjoin AlgebraicClosureCarrier (Set.range T)).val := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨_, subset_adjoin AlgebraicClosureCarrier _ ⟨i, rfl⟩, rfl⟩
  obtain ⟨m, hm, hmxImpl⟩ := hle x.2
  rwa [show m = x from Subtype.ext hmxImpl] at hm

set_option maxHeartbeats 1000000 in
theorem etaleAdjoin (hP : ValuationMvPolynomialCondition_2) (hR : HomeomorphReflCondition) : ConeConditionCondition_3 := by
  intro _ hzInProof hGE scaleInProof_5 errInProof_16 numInProof_6 hEF F _ _ s v g T S c hch hS hc0 hc1
  classical
  obtain ⟨y, hy⟩ := hch.etale
  set K := adjoin AlgebraicClosureCarrier (Set.range T) with hK
  set toAffinePoint_51 : Fin g → K := fun i => ⟨T i, subset_adjoin AlgebraicClosureCarrier _ ⟨i, rfl⟩⟩ with subsetAdjoin_4
  have hAdjoinEqTop_10 : adjoin AlgebraicClosureCarrier (Set.range toAffinePoint_51) = ⊤ := adjoinEqTop_36 T
  have hAlgebraMapEqMvPolynomial_2 : ∀ P : MvPolynomial (Fin g) AlgebraicClosureCarrier, algebraMap K F (MvPolynomial.aeval toAffinePoint_51 P) = MvPolynomial.aeval T P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C a => rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, ← IsScalarTower.algebraMap_apply]
    | add P P' h h' => simp only [map_add, h, h']
    | mul_X P i h => simp only [map_mul, h, MvPolynomial.aeval_X]; rfl
  have hinj : Function.Injective (MvPolynomial.aeval (R := AlgebraicClosureCarrier) toAffinePoint_51) := by
    have h' : AlgebraicIndependent AlgebraicClosureCarrier (IsScalarTower.toAlgHom AlgebraicClosureCarrier K F ∘ toAffinePoint_51) := hch.frame.basis.1
    exact algebraicIndependent_iff_injective_aeval.1 (h'.of_comp _)
  set u := v.comap (algebraMap K F) with hu
  have hAlgebraicClosure_4 : ContinuousOnPtsCondition s.v u toAffinePoint_51 := fun P => by
    rw [hu, Valuation.comap_apply, hAlgebraMapEqMvPolynomial_2]; exact hch.algebraicIndependentIdentity P
  obtain ⟨hAlgebraicClosure_14, hValuationIdentity⟩ := errInProof_16 AlgebraicClosureCarrier K g toAffinePoint_51 s s.v u (scaleInProof_5 s).1 hAdjoinEqTop_10 hAlgebraicClosure_4
  obtain ⟨-, hrep⟩ := numInProof_6 K F s v y hAlgebraicClosure_14 hy
  choose! a b hab using fun r (hr : r ∈ S) => hrep r (hS r hr)
  set q := minpoly K y with hq
  set Ps : Finset K[X] := insert q (S.image a ∪ S.image b) with insertImage
  have hMemInsertSelfIdentity_7 : q ∈ Ps := Finset.mem_insert_self _ _
  have hAlgebraicClosure_6 : ∀ r ∈ S, a r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))
  have hAlgebraicClosure_5 : ∀ r ∈ S, b r ∈ Ps := fun r hr =>
    Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))
  have hPs : ∀ p ∈ Ps, ∀ i, u (p.coeff i) ≤ 1 := by
    intro p hp i
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hy.2.2.1 i
    · rcases Finset.mem_union.1 hp with hp | hp <;> obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hp
      exacts [((hab r hr).1 i).1, ((hab r hr).1 i).2]
  obtain ⟨D, hD, hValuationEqOne, hN⟩ := mvPolynomialIdentity_420 (s := s) hValuationIdentity Ps hPs
  choose! N hENNRealEqBy_2 hCastRingHomEqPolynomial using hN
  set d := MvPolynomial.aeval toAffinePoint_51 D with hd
  have hDv : v (algebraMap K F d) = 1 := hValuationEqOne
  have hEvalIdentity_30 : ∀ M : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X], M.eval₂ (MvPolynomial.aeval T).toRingHom y =
      aeval y (M.map (MvPolynomial.aeval toAffinePoint_51).toRingHom) := fun M => by
    rw [aeval_def, eval₂_map, show (algebraMap K F).comp (MvPolynomial.aeval toAffinePoint_51).toRingHom =
      (MvPolynomial.aeval T).toRingHom from RingHom.ext fun P => hAlgebraMapEqMvPolynomial_2 P]
  set Q := N q with hQEqAdd
  set G := derivative Q * (∏ r ∈ S, N (b r)) * C D with hGdef
  have hQmap : Q.map (MvPolynomial.aeval toAffinePoint_51).toRingHom = C d * q := hCastRingHomEqPolynomial q hMemInsertSelfIdentity_7
  have hlc : Q.leadingCoeff = D := hinj (by
    have := congrArg leadingCoeff hQmap
    rwa [leadingCoeff_map_of_injective (f := (MvPolynomial.aeval toAffinePoint_51).toRingHom) hinj, leadingCoeff_mul,
      leadingCoeff_C, (minpoly.monic hy.1).leadingCoeff, mul_one] at this)
  have hvy : v y ≤ 1 := oneBound_405 v ((minpoly.monic hy.1).map _)
    (fun i => by rw [coeff_map]; exact hy.2.2.1 i) (by rw [eval_map, ← aeval_def, minpoly.aeval])
  have hSubringIdentity_3 : G ∈ subringMvPolynomial_21 s g := Subring.mul_mem _ (Subring.mul_mem _
    (derivativeMembership_2 (hENNRealEqBy_2 q hMemInsertSelfIdentity_7)) (Subring.prod_mem _ fun r hr => hENNRealEqBy_2 _ (hAlgebraicClosure_5 r hr)))
    (coeffCExactsMem_2 hD)
  have hAevalGtElim : Q.eval₂ (MvPolynomial.aeval T).toRingHom y = 0 := by
    rw [hEvalIdentity_30, hQmap, map_mul, aeval_C, minpoly.aeval, mul_zero]
  have hMvPolynomialIdentity_116 : v (MvPolynomial.aeval T Q.leadingCoeff) = 1 := by rw [hlc, ← hAlgebraMapEqMvPolynomial_2]; exact hDv
  have hb : ∀ r ∈ S, v (aeval y ((N (b r)).map (MvPolynomial.aeval toAffinePoint_51).toRingHom)) = 1 := fun r hr => by
    rw [hCastRingHomEqPolynomial _ (hAlgebraicClosure_5 r hr), map_mul, aeval_C, map_mul, hDv, one_mul]; exact (hab r hr).2.1
  have hIdealIdentityNotMem : v (G.eval₂ (MvPolynomial.aeval T).toRingHom y) = 1 := by
    rw [hEvalIdentity_30]
    have e1 : G.map (MvPolynomial.aeval toAffinePoint_51).toRingHom = C d * derivative q *
        (∏ r ∈ S, (N (b r)).map (MvPolynomial.aeval toAffinePoint_51).toRingHom) * C d := by
      rw [hGdef, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, ← derivative_map, hQmap,
        derivative_C_mul]; rfl
    rw [e1, map_mul, map_mul, map_mul, aeval_C, map_prod, map_mul, map_mul, map_mul, map_prod, hDv,
      Finset.prod_eq_one hb, hy.2.2.2, mul_one, mul_one, mul_one]
    all_goals (try rw [aeval_C]); all_goals (try exact hDv)
  obtain ⟨t, η, ht, hη, elimInProof_170, hDt, evalRingHomInProof_6⟩ := hP F s v g T y Q G hch.place.const hch.frame.mem hvy
    (fun k d => hENNRealEqBy_2 q hMemInsertSelfIdentity_7 k d) (fun k d => hSubringIdentity_3 k d) hAevalGtElim hMvPolynomialIdentity_116 hIdealIdentityNotMem
  rw [hlc] at hDt
  set TotalDegreeValuationSubringCondition : Fin g → K := fun i => (toAffinePoint_51 i - algebraMap AlgebraicClosureCarrier K (t i)) / algebraMap AlgebraicClosureCarrier K c with algebraMapInProof_202
  have hcKImpl : algebraMap AlgebraicClosureCarrier K c ≠ 0 := (_root_.map_ne_zero _).2 hc0
  have hAlgebraMapIdentity_273 : ∀ i, toAffinePoint_51 i = algebraMap AlgebraicClosureCarrier K c * TotalDegreeValuationSubringCondition i + algebraMap AlgebraicClosureCarrier K (t i) := fun i => by
    simp only [algebraMapInProof_202]; rw [mul_comm, div_mul_cancel₀ _ hcKImpl, sub_add_cancel]
  have hAdjoinEqTop_5 : adjoin AlgebraicClosureCarrier (Set.range TotalDegreeValuationSubringCondition) = ⊤ := by
    rw [eq_top_iff, ← hAdjoinEqTop_10, adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hAlgebraMapIdentity_273 i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _) (subset_adjoin _ _ ⟨i, rfl⟩))
      (IntermediateField.algebraMap_mem _ _)
  have hAlgebraicIndependentEqBy_8 : AlgebraicIndependent AlgebraicClosureCarrier TotalDegreeValuationSubringCondition := by
    rw [algebraicIndependent_iff_injective_aeval]
    let σ : MvPolynomial (Fin g) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] MvPolynomial (Fin g) AlgebraicClosureCarrier :=
      MvPolynomial.aeval fun i => MvPolynomial.C c⁻¹ * (MvPolynomial.X i - MvPolynomial.C (t i))
    let τ : MvPolynomial (Fin g) AlgebraicClosureCarrier →ₐ[AlgebraicClosureCarrier] MvPolynomial (Fin g) AlgebraicClosureCarrier :=
      MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.C (t i)
    have hRingHomIdentity_5 : ∀ x, τ (σ x) = x := fun x => by
      have : τ.comp σ = AlgHom.id AlgebraicClosureCarrier _ := MvPolynomial.algHom_ext fun i => by
        simp only [σ, τ, AlgHom.comp_apply, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, add_sub_cancel_right, ← mul_assoc, ← MvPolynomial.C_mul,
          inv_mul_cancel₀ hc0, MvPolynomial.C_1, one_mul, AlgHom.id_apply]
      exact congrArg (· x) this
    have hcomp : MvPolynomial.aeval TotalDegreeValuationSubringCondition = (MvPolynomial.aeval toAffinePoint_51).comp σ := MvPolynomial.algHom_ext fun i => by
      simp [σ, algebraMapInProof_202, div_eq_inv_mul]
    rw [hcomp, AlgHom.coe_comp]
    exact hinj.comp (Function.LeftInverse.injective hRingHomIdentity_5)
  obtain ⟨finsuppStrictBound, hw0⟩ := hGE AlgebraicClosureCarrier K g TotalDegreeValuationSubringCondition s.v hAlgebraicIndependentEqBy_8 hAdjoinEqTop_5
  obtain ⟨hAlgebraicClosure_15, -⟩ := errInProof_16 AlgebraicClosureCarrier K g TotalDegreeValuationSubringCondition s s.v finsuppStrictBound (scaleInProof_5 s).1 hAdjoinEqTop_5 hw0
  have hAlgebraicClosure_8 : OrthonormalCondition finsuppStrictBound TotalDegreeValuationSubringCondition := hEF.2 K s finsuppStrictBound g TotalDegreeValuationSubringCondition hAdjoinEqTop_5 hw0
  obtain ⟨w, hw⟩ := hzInProof K (AlgebraicClosure K) finsuppStrictBound
  set ι : AlgebraicClosureCarrier →+* AlgebraicClosure K := (algebraMap K (AlgebraicClosure K)).comp (algebraMap AlgebraicClosureCarrier K) with algebraicClosureAlgebraMap_2
  have hι : ∀ x, w (ι x) = s.v x := fun x => by rw [algebraicClosureAlgebraMap_2, RingHom.comp_apply, hw, hAlgebraicClosure_15.const]
  set AnalyticOnNhdMapsToCondition_4 : Fin g → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (toAffinePoint_51 i) with algebraicClosureAlgebraMap_3
  have algebraMapCoordBlowupChartRing : (algebraMap K (AlgebraicClosure K)).comp (MvPolynomial.aeval toAffinePoint_51).toRingHom =
      MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4 :=
    MvPolynomial.ringHom_ext (fun x => by simp [algebraicClosureAlgebraMap_2]) (fun i => by simp [algebraicClosureAlgebraMap_3])
  have derivInProof_3 : ∀ i, w (AnalyticOnNhdMapsToCondition_4 i) ≤ 1 ∧ w (AnalyticOnNhdMapsToCondition_4 i - ι (t i)) ≤ s.v c := fun i => by
    have h1 : w (AnalyticOnNhdMapsToCondition_4 i - ι (t i)) ≤ s.v c := by
      have e : AnalyticOnNhdMapsToCondition_4 i - ι (t i) = algebraMap K (AlgebraicClosure K) (algebraMap AlgebraicClosureCarrier K c * TotalDegreeValuationSubringCondition i) := by
        show algebraMap K _ (toAffinePoint_51 i) - algebraMap K _ (algebraMap AlgebraicClosureCarrier K (t i)) = _
        rw [← map_sub, hAlgebraMapIdentity_273 i, add_sub_cancel_right]
      rw [e, hw, map_mul, hAlgebraicClosure_15.const]
      calc s.v c * finsuppStrictBound (TotalDegreeValuationSubringCondition i) ≤ s.v c * 1 := mul_le_mul_of_nonneg_left (hAlgebraicClosure_8.mem i) (by positivity)
        _ = s.v c := mul_one _
    refine ⟨?_, h1⟩
    have e : AnalyticOnNhdMapsToCondition_4 i = (AnalyticOnNhdMapsToCondition_4 i - ι (t i)) + ι (t i) := by ring
    rw [e]; exact Valuation.map_add_le _ (h1.trans hc1.le) (by rw [hι]; exact ht i)
  have hcong : ∀ {M : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X]}, M ∈ subringMvPolynomial_21 s g → ∀ z : AlgebraicClosure K,
      w z ≤ 1 → w (z - ι η) ≤ s.v c → w (M.eval₂ (MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4) z) ≤ 1 ∧
        s.v ((M.map (MvPolynomial.eval t)).eval η) ≤ 1 ∧
        w (M.eval₂ (MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4) z - ι ((M.map (MvPolynomial.eval t)).eval η)) ≤ s.v c :=
    fun hM z hz hSubringMemDep => evalLeMvPolynomial s w (s.v c) ι hι AnalyticOnNhdMapsToCondition_4 t (fun i => (derivInProof_3 i).1) ht (fun i => (derivInProof_3 i).2) z η hz
      hη hSubringMemDep hM
  have hLBound_2 : w (ι η) ≤ 1 := by rw [hι]; exact hη
  have hMvPolynomialIdentity_148 := fun {M : (MvPolynomial (Fin g) AlgebraicClosureCarrier)[X]} (hM : M ∈ subringMvPolynomial_21 s g) =>
    hcong hM (ι η) hLBound_2 (by simp)
  have hNlt : ∀ p ∈ Ps, ∀ z, (N p).eval₂ (MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4) z =
      algebraMap K (AlgebraicClosure K) d * (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p hp z => by
    rw [← eval_map, ← algebraMapCoordBlowupChartRing, ← Polynomial.map_map, hCastRingHomEqPolynomial p hp, Polynomial.map_mul, map_C, eval_mul, eval_C]
  have hDerivativeIdentity_26 : ∀ z, (derivative Q).eval₂ (MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4) z =
      algebraMap K (AlgebraicClosure K) d * (derivative (q.map (algebraMap K (AlgebraicClosure K)))).eval z :=
    fun z => by
      rw [← eval_map, ← derivative_map, ← algebraMapCoordBlowupChartRing, ← Polynomial.map_map, hQmap, Polynomial.map_mul, map_C,
        derivative_C_mul, eval_mul, eval_C]
  have hMvPolynomialEqAlgebraMap_2 : MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4 D = algebraMap K (AlgebraicClosure K) d := by rw [← algebraMapCoordBlowupChartRing]; rfl
  have hunit : ∀ x x' : ℝ≥0, x ≤ 1 → x' ≤ 1 → x * x' = 1 → x = 1 ∧ x' = 1 := fun x x' hx hx' h =>
    ⟨le_antisymm hx (by calc 1 = x * x' := h.symm
        _ ≤ x := mul_le_of_le_one_right (by positivity) hx'),
      le_antisymm hx' (by calc 1 = x * x' := h.symm
        _ ≤ x' := mul_le_of_le_one_left (by positivity) hx)⟩
  have hDerivativeMvPolynomial_2 : s.v (((derivative Q).map (MvPolynomial.eval t)).eval η) *
      (∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η)) * s.v (MvPolynomial.eval t D) = 1 := by
    rw [← evalRingHomInProof_6, hGdef, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_prod, map_C, eval_mul, eval_mul,
      eval_prod, eval_C, map_mul, map_mul, map_prod]
  have hprodImpl : ∏ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) ≤ 1 :=
    Finset.prod_le_one' fun r hr => (hMvPolynomialIdentity_148 (hENNRealEqBy_2 _ (hAlgebraicClosure_5 r hr))).2.1
  obtain ⟨h12, -⟩ := hunit _ _ (mul_le_one' (hMvPolynomialIdentity_148 (derivativeMembership_2 (hENNRealEqBy_2 q hMemInsertSelfIdentity_7))).2.1 hprodImpl)
    hDt.le hDerivativeMvPolynomial_2
  obtain ⟨hAevalDistinct_26, hP1⟩ := hunit _ _ (hMvPolynomialIdentity_148 (derivativeMembership_2 (hENNRealEqBy_2 q hMemInsertSelfIdentity_7))).2.1 hprodImpl h12
  have hbt : ∀ r ∈ S, s.v (((N (b r)).map (MvPolynomial.eval t)).eval η) = 1 := fun r hr => by
    rw [← Finset.mul_prod_erase S _ hr] at hP1
    exact (hunit _ _ (hMvPolynomialIdentity_148 (hENNRealEqBy_2 _ (hAlgebraicClosure_5 r hr))).2.1
      (Finset.prod_le_one' fun r' hr' => (hMvPolynomialIdentity_148 (hENNRealEqBy_2 _ (hAlgebraicClosure_5 r' (Finset.mem_of_mem_erase hr')))).2.1) hP1).1
  have algebraMapInProof_150 : w (algebraMap K (AlgebraicClosure K) d) = 1 := by
    have h := (hMvPolynomialIdentity_148 (coeffCExactsMem_2 hD)).2.2
    rw [eval₂_C, map_C, eval_C, hMvPolynomialEqAlgebraMap_2] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, hDt]; exact hc1))
    rwa [hι, hDt] at this
  have hAlgebraMapEqBy_53 : w ((q.map (algebraMap K (AlgebraicClosure K))).eval (ι η)) ≤ s.v c := by
    have h := (hMvPolynomialIdentity_148 (hENNRealEqBy_2 q hMemInsertSelfIdentity_7)).2.2
    rw [hNlt q hMemInsertSelfIdentity_7, elimInProof_170, map_zero, sub_zero, map_mul, algebraMapInProof_150, one_mul] at h
    exact h
  have hAlgebraMapIdentity_243 : w ((q.map (algebraMap K (AlgebraicClosure K))).derivative.eval (ι η)) = 1 := by
    have h := (hMvPolynomialIdentity_148 (derivativeMembership_2 (hENNRealEqBy_2 q hMemInsertSelfIdentity_7))).2.2
    rw [hDerivativeIdentity_26] at h
    have := Valuation.map_eq_of_sub_lt w (h.trans_lt (by rw [hι, hAevalDistinct_26]; exact hc1))
    rwa [map_mul, algebraMapInProof_150, one_mul, hι, hAevalDistinct_26] at this
  have hCoeffIdentity_51 : ∀ i, finsuppStrictBound (q.coeff i) ≤ 1 := fun i => by
    have h1 := (hMvPolynomialIdentity_148 (coeffCExactsMem_2 (hENNRealEqBy_2 q hMemInsertSelfIdentity_7 i))).1
    rw [eval₂_C] at h1
    have e : MvPolynomial.eval₂Hom ι AnalyticOnNhdMapsToCondition_4 (Q.coeff i) =
        algebraMap K (AlgebraicClosure K) d * algebraMap K (AlgebraicClosure K) (q.coeff i) := by
      have hc := congrArg (·.coeff i) hQmap
      simp only [coeff_map, coeff_C_mul] at hc
      rw [← map_mul, ← hc, ← algebraMapCoordBlowupChartRing]; rfl
    rwa [e, map_mul, algebraMapInProof_150, one_mul, hw] at h1
  obtain ⟨z, hPolynomialIdentity_28, hInrEqBy_2, hz'⟩ := hR (AlgebraicClosure K) w (q.map (algebraMap K (AlgebraicClosure K))) (ι η)
    (s.v c) ((minpoly.monic hy.1).map _) (fun i => by rw [coeff_map, hw]; exact hCoeffIdentity_51 i) hLBound_2 hAlgebraMapEqBy_53 hc1 hAlgebraMapIdentity_243
  have hzw : w z ≤ 1 := by
    have e : z = ι η - (ι η - z) := by ring
    rw [e]; exact Valuation.map_sub_le _ hLBound_2 (hInrEqBy_2.trans hc1.le)
  have hSubringMemDep : w (z - ι η) ≤ s.v c := by rw [Valuation.map_sub_swap]; exact hInrEqBy_2
  have hMinpolyEqBy_10 : z ∈ (minpoly K y).aroots (AlgebraicClosure K) := by
    rw [mem_aroots]
    exact ⟨minpoly.ne_zero hy.1, by rw [aeval_def, ← eval_map]; exact hPolynomialIdentity_28⟩
  set ψ := (algHomAdjoinIntegralEquiv K hy.1).symm ⟨z, hMinpolyEqBy_10⟩ with hψ
  set φ : F →ₐ[K] AlgebraicClosure K :=
    ψ.comp ((equivOfEq hy.2.1.symm).toAlgHom.comp topEquiv.symm.toAlgHom) with hDerivativeIdentity_4
  have hContDiffAtIdentity_3 : φ y = z := by
    have e0 : topEquiv.symm y = (⟨y, trivial⟩ : (⊤ : IntermediateField K F)) := by
      apply topEquiv.injective; rw [AlgEquiv.apply_symm_apply]; rfl
    have e : (equivOfEq hy.2.1.symm) (topEquiv.symm y) = AdjoinSimple.gen K y := by rw [e0]; rfl
    have := algHomAdjoinIntegralEquiv_symm_apply_gen K hy.1 ⟨z, hMinpolyEqBy_10⟩
    rw [← e] at this
    exact this
  have hOneIdentity_17 : ∀ x : K, φ (algebraMap K F x) = algebraMap K (AlgebraicClosure K) x := φ.commutes
  have hMvPolynomialIdentity_23 : ∀ x : AlgebraicClosureCarrier, φ (algebraMap AlgebraicClosureCarrier F x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply AlgebraicClosureCarrier K F, hOneIdentity_17]; rfl
  have hAevalEqAlgebraMap_15 : ∀ p : K[X], φ (aeval y p) = (p.map (algebraMap K (AlgebraicClosure K))).eval z := fun p => by
    rw [← Polynomial.aeval_algHom_apply, hContDiffAtIdentity_3, aeval_def, eval_map]
  set v' := w.comap (φ : F →+* AlgebraicClosure K) with hv'
  have hAlgebraicClosure_11 : ∀ x, v' x = w (φ x) := fun x => rfl
  have hComapEqValuation : v'.comap (algebraMap K F) = finsuppStrictBound := Valuation.ext fun x => by
    rw [Valuation.comap_apply, hAlgebraicClosure_11, hOneIdentity_17, hw]
  have hetale : IsIntegralAlgebraMapCondition K v' y := ⟨hy.1, hy.2.1, fun i => by rw [hAlgebraicClosure_11, hOneIdentity_17, hw]; exact hCoeffIdentity_51 i, by
    rw [hAlgebraicClosure_11, hAevalEqAlgebraMap_15, ← derivative_map]; exact hz'⟩
  have hComapIdentity_8 : ArithmeticCondition_4 s (v'.comap (algebraMap K F)) := hComapEqValuation ▸ hAlgebraicClosure_15
  obtain ⟨hHetale, -⟩ := numInProof_6 K F s v' y hComapIdentity_8 hetale
  have hframe := hEF.1 K F s v' y g TotalDegreeValuationSubringCondition hComapIdentity_8 hetale (hComapEqValuation ▸ hAlgebraicClosure_8)
  refine ⟨v', t, hHetale, ?_, ?_⟩
  · convert hframe using 1
    funext i
    simp only [Function.comp_apply, algebraMapInProof_202, map_div₀, map_sub, ← IsScalarTower.algebraMap_apply]
    rfl
  · intro r hr
    obtain ⟨-, -, hCastSubIdentity⟩ := hab r hr
    obtain ⟨ha1Impl, ha2Impl, ha3Impl⟩ := hcong (hENNRealEqBy_2 _ (hAlgebraicClosure_6 r hr)) z hzw hSubringMemDep
    obtain ⟨hb1, -, coeffInProof_53⟩ := hcong (hENNRealEqBy_2 _ (hAlgebraicClosure_5 r hr)) z hzw hSubringMemDep
    rw [hNlt _ (hAlgebraicClosure_6 r hr)] at ha1Impl ha3Impl
    rw [hNlt _ (hAlgebraicClosure_5 r hr)] at coeffInProof_53
    set α := ((N (a r)).map (MvPolynomial.eval t)).eval η with hα
    set β := ((N (b r)).map (MvPolynomial.eval t)).eval η with hAddIdentity_9
    have hβ : s.v β = 1 := hbt r hr
    set placeInProof_3 := algebraMap K (AlgebraicClosure K) d * ((a r).map (algebraMap K (AlgebraicClosure K))).eval z
      with hEa
    set MatrixMulApplyCondition := algebraMap K (AlgebraicClosure K) d * ((b r).map (algebraMap K (AlgebraicClosure K))).eval z
      with hEb
    have hAlgebraicClosure_9 : w MatrixMulApplyCondition = 1 := by
      have := Valuation.map_eq_of_sub_lt w (coeffInProof_53.trans_lt (by rw [hι, hβ]; exact hc1))
      rwa [hι, hβ] at this
    have hrel : φ r * MatrixMulApplyCondition = placeInProof_3 := by
      have h := congrArg φ hCastSubIdentity
      rw [map_mul, hAevalEqAlgebraMap_15, hAevalEqAlgebraMap_15] at h
      rw [hEa, hEb, ← h]; ring
    have hR1 : w (φ r) ≤ 1 := by
      have h := congrArg w hrel
      rw [map_mul, hAlgebraicClosure_9, mul_one] at h
      rw [h]; exact ha1Impl
    have filterInProof_54 : ι β ≠ 0 := by
      intro h; have h' := hι β; rw [h, map_zero, hβ] at h'; exact zero_ne_one h'
    refine ⟨α / β, by rw [map_div₀, hβ, div_one]; exact ha2Impl, ?_⟩
    rw [hAlgebraicClosure_11, map_sub, hMvPolynomialIdentity_23, map_div₀]
    have e : φ r - ι α / ι β = (φ r * (ι β - MatrixMulApplyCondition) + (placeInProof_3 - ι α)) / ι β := by
      rw [eq_div_iff filterInProof_54, sub_mul, div_mul_cancel₀ _ filterInProof_54]
      linear_combination hrel
    rw [e, map_div₀, hι β, hβ, div_one]
    refine Valuation.map_add_le _ ?_ ha3Impl
    rw [map_mul]
    calc w (φ r) * w (ι β - MatrixMulApplyCondition) ≤ 1 * s.v c :=
          mul_le_mul' hR1 (by rw [Valuation.map_sub_swap]; exact coeffInProof_53)
      _ = s.v c := one_mul _

end Arithmetic.AbelianHeights.Dual.ValuationAlgebraMapCondition_2
