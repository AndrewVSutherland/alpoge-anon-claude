import P.TranscendenceValuations.ProjectiveEndomorphisms.Subring
import P.TranscendenceValuations.ProjectiveEndomorphisms.RelativeInequalityAt
set_option autoImplicit false

namespace ProjectiveDynamics.C
open FunctionFieldHeights MvPolynomial ProjectiveLineDynamics
noncomputable section
section
variable {k Φ ι κ : Type} [Field k] [Field Φ] [Algebra k Φ] [Fintype ι] [Fintype κ] {v O : PlaceImpl k Φ} {x : Φ}
  {y : ι → Φ} {p : ι → k}
omit [Fintype ι] in
theorem elimMulAssoc {h : Φ} (c : v.AlgebraMapCondition_3 (h • y) p) : v.AlgebraMapCondition_3 y p :=
  ⟨c.1, c.2.elim fun a e => ⟨a * h, fun i => by rw [mul_assoc]; exact e i⟩⟩
omit [Fintype κ] in
theorem aevalGtEval (c : v.AlgebraMapCondition_3 y p) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) : v.AlgebraMapCondition_3 (fun i => aeval y (G i)) fun i => eval p (G i) :=
  ⟨fun e => c.1 (nd p (congrFun e)), c.2.elim fun s e => ⟨s ^ a, fun i => by
    rw [← mvPolynomialIdentity_14 (hG i)]; exact idealIdentity_2 zero_le_one e _⟩⟩
theorem pNeTotalDegree [Infinite k] {A : MvPolynomial (Fin 2) k} {m : ℕ} (hA : A.IsHomogeneous m) (hx : Transcendental k x)
    (h : aeval ![x, 1] A = 0) : A = 0 := by
  have ev : ∀ {L : Type} [CommRing L] [Algebra k L] (c : L),
      Polynomial.aeval c (aeval ![Polynomial.X, 1] A : Polynomial k) = aeval ![c, 1] A := fun c => by
    rw [comp_aeval_apply]
    exact congrArg (aeval · A) (_root_.funext (Fin.forall_fin_two.2 (by simp)))
  have h1 := _root_.transcendental_iff.1 hx _ ((ev x).trans h)
  refine (mul_eq_zero.1 (MvPolynomial.funext fun y => ?_)).resolve_right (X_ne_zero 1)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_right]
  intro n
  have h2 := ev ((y 1)⁻¹ * y 0)
  rw [h1, map_zero, ← show (y 1)⁻¹ • y = ![(y 1)⁻¹ * y 0, 1] from
    _root_.funext (Fin.forall_fin_two.2 ⟨rfl, inv_mul_cancel₀ n⟩), mvPolynomialIdentity_14 hA] at h2
  exact (mul_eq_zero.1 h2.symm).resolve_left (pow_ne_zero _ (inv_ne_zero n))
theorem oneNeZeroForallFinTwo {c : k} (h : subringInProof_10 v x c) : v.AlgebraMapCondition_3 ![x, 1] ![c, 1] :=
  ⟨fun e => one_ne_zero (congrFun e 1), 1, Fin.forall_fin_two.2 ⟨by simpa [subringInProof_10] using h, by simp⟩⟩
theorem oneNeZeroForallFinTwo_2 (h : O.valuationIdentity x < 0) : O.AlgebraMapCondition_3 ![x, 1] ![1, 0] :=
  have x0 : x ≠ 0 := fun e => by simp [e] at h
  ⟨fun e => one_ne_zero (congrFun e 0), x⁻¹, Fin.forall_fin_two.2
    ⟨by simp [x0], by simpa using (O.valuationIdentity_16 x⁻¹).mono (m := 1) (by rw [O.orderIdentity]; omega)⟩⟩
omit [Fintype ι] in
theorem smulNeZeroElim (c : v.AlgebraMapCondition_3 y p) {a : k} (a0 : a ≠ 0) : v.AlgebraMapCondition_3 y (a • p) :=
  ⟨smul_ne_zero a0 c.1, c.2.elim fun u e => ⟨a • u, fun j => by
    convert (e j).smul a using 1
    rw [smul_sub, smul_mul_assoc, Pi.smul_apply, smul_eq_mul, map_mul, ← Algebra.smul_def]⟩⟩
theorem Lst.logUniv_3 (h : Lst O x) : O.logUniv_3 ![x, 1] = O.valuationIdentity x ∧ ∀ v, v ≠ O → v.logUniv_3 ![x, 1] = 0 :=
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  ⟨PlaceImpl.nIdentity_10 (i := 0) (Fin.forall_fin_two.2 ⟨O.valuationIdentity_16 x, O.nonunitsIff.mono h.neg.le⟩) (by simp [O.valuationIff_3 x0]),
    fun v hvImpl => PlaceImpl.nIdentity_10 (i := 1) (Fin.forall_fin_two.2 ⟨h.reg v hvImpl, v.nonunitsIff⟩) (by simp [PlaceImpl.valuationIdentityIff_4])⟩

variable [IsAlgClosed k] [CharZero k] [IrreducibleSubmoduleCondition k Φ]
theorem zModMatrix (hy : y ≠ 0) {G : κ → MvPolynomial ι k} {a : ℕ} (hG : ∀ i, (G i).IsHomogeneous a)
    (nd : ∀ t, (∀ i, eval t (G i) = 0) → t = 0) (v : PlaceImpl k Φ) :
    (fun i => aeval y (G i)) ≠ 0 ∧ v.logUniv_3 (fun i => aeval y (G i)) = a * v.logUniv_3 y := by
  obtain ⟨t, ht⟩ := v.aevalEqMvPolynomial hy
  obtain ⟨i, hi⟩ := not_forall.1 (mt (nd t) ht.1)
  rw [← ht.aevalIff_9 (hG i), PlaceImpl.aevalIff_9 (hG i)] at hi
  exact ⟨fun e => hi ((congrFun e i).symm ▸ v.genInProof_2 _), PlaceImpl.nIdentity_10 (i := i)
    (fun j => by simpa using (PlaceImpl.aevalIff_9 (hG j)).1 (v.placeAeval y _)) hi⟩
theorem Lst.surjectiveIffValuation (h : Lst O x) {t : Fin 2 → k} (ht : t ≠ 0) : ∃ v : PlaceImpl k Φ, v.AlgebraMapCondition_3 ![x, 1] t := by
  by_cases e : t 1 = 0
  · refine ⟨O, ?_⟩
    convert smulNeZeroElim (oneNeZeroForallFinTwo_2 h.neg) (a := t 0) fun s => ht (_root_.funext (Fin.forall_fin_two.2 ⟨s, e⟩))
    exact _root_.funext (Fin.forall_fin_two.2 (by simp [e]))
  obtain ⟨a1, -, -⟩ := h.intermediateFieldGt (t 0 / t 1)
  obtain ⟨T, t1, t2⟩ := xMemZ (k := k) (x - algebraMap k Φ (t 0 / t 1))
  obtain ⟨v, hvImpl, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (t2.trans_ne (by have := a1.neg; rw [a1.reg.finsuppIdentity_4]; omega))
  refine ⟨v, ?_⟩
  convert smulNeZeroElim (oneNeZeroForallFinTwo (v.valuationIdentityIff_4.2 (.inr ((t1 v).1 hvImpl)))) e
  exact _root_.funext (Fin.forall_fin_two.2 (by simp [mul_div_cancel₀ _ e]))
theorem Lst.starRingEndEqPadicAlgCl (h : Lst O x) (h1 : O.valuationIdentity x = -1) (N : ℕ) : ∀ b, CoeffEvalCondition O b → O.WithTopCondition b (-N) →
    ∃ A : MvPolynomial (Fin 2) k, A.IsHomogeneous N ∧ aeval ![x, 1] A = b := by
  induction N with
  | zero =>
    intro b r e
    obtain ⟨c, rfl⟩ := r.const ((valuationIdentityIff_5 O le_rfl).1 e)
    exact ⟨C c, isHomogeneous_C _ c, aeval_C _ c⟩
  | succ N ih =>
    intro b r e
    obtain ⟨c, hc⟩ := polynomialIdentity (pow_ne_zero (N + 1) fun e : x = 0 => by simp [e] at h1) (e.mono (by simp [h1]))
    obtain ⟨A, a1, a2⟩ := ih _ (fun v hvImpl => (r v hvImpl).intermediateFieldGt ((h.reg.pow _ v hvImpl).smul c)) (hc.mono (by simp [h1]))
    exact ⟨_, (a1.mul (isHomogeneous_X k 1)).add ((isHomogeneous_X_pow 0 _).C_mul c), by simp [a2, Algebra.smul_def]⟩
end

variable {K : Type} [Field K] [NumberField K] {P P' : Pt (subfieldInProof K) 2}
theorem algebraMapIdentity_4 {ι τ : Type} (A : ι → MvPolynomial τ (subfieldInProof K)) {j : ι} (h0 : A j ≠ 0)
    (h : ∀ σ : subfieldInProof K ≃ₐ[K] subfieldInProof K, ∃ c, ∀ i, map (σ : subfieldInProof K →+* subfieldInProof K) (A i) = C c * A i) :
    ∃ (s : subfieldInProof K) (B : ι → MvPolynomial τ K), s ≠ 0 ∧ ∀ i, map (algebraMap K (subfieldInProof K)) (B i) = C s * A i := by
  obtain ⟨α, a0⟩ := exists_coeff_ne_zero h0
  choose B hB using fun i => (mem_range_map_iff_coeffs_subset (f := algebraMap K (subfieldInProof K))
    (x := C ((A j).coeff α)⁻¹ * A i)).2 fun t ht => (InfiniteGalois.mem_range_algebraMap_iff_fixed t).2 fun σ => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 ht
      obtain ⟨c, hc⟩ := h σ
      have e : ∀ i β, σ ((A i).coeff β) = c * (A i).coeff β := fun i β => by
        rw [← coeff_C_mul, ← hc, coeff_map]; rfl
      have c0 : c ≠ 0 := left_ne_zero_of_mul (e j α ▸ (map_ne_zero σ).2 a0)
      rw [coeff_C_mul, map_mul, map_inv₀, e, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left₀ c0]
  exact ⟨_, B, inv_ne_zero a0, hB⟩
omit [NumberField K] in
theorem subgroupInProof.map {σ : subfieldInProof K ≃ₐ[K] subfieldInProof K} {τ : P.Φ →+* P.Φ} (t : subgroupInProof P σ τ) {ι : Type} {y : ι → P.Φ} (h : ∀ i, τ (y i) = y i)
    (A : MvPolynomial ι (subfieldInProof K)) : τ (MvPolynomial.aeval y A) = MvPolynomial.aeval y (map (σ : subfieldInProof K →+* subfieldInProof K) A) := by
  induction A using MvPolynomial.induction_on with
  | C a => rw [map_C, aeval_C, aeval_C, t.1]; rfl
  | add p q a b => simp only [map_add, a, b]
  | mul_X p i a => simp only [map_mul, map_X, aeval_X, a, h]
theorem existsMvPolynomialAeval_2 (d : logDet P) : ∃ (s : subfieldInProof K) (q : ModelEmbZetaZetaData K 2), s ≠ 0 ∧ map (algebraMap K (subfieldInProof K)) q = C s * P.H := by
  obtain ⟨s, B, a, b⟩ := algebraMapIdentity_4 (fun _ : Unit => P.H) (j := ()) P.idealMembershipPrime.1 fun σ => by
    obtain ⟨τ, t⟩ := d σ
    have h1 := P.idealMembershipPrime.2.map (σ : subfieldInProof K →+* subfieldInProof K)
    obtain ⟨R, e⟩ := (P.mvPolynomialIffPowerSeries h1).1 (by
      rw [← t.map t.2, (P.mvPolynomialIffPowerSeries P.idealMembershipPrime.2).2 dvd_rfl, map_zero])
    rcases eq_or_ne R 0 with rfl | tendstoGtAtTop
    · exact ⟨0, fun _ => by rw [e, mul_zero, C_0, zero_mul]⟩
    have h2 := h1.totalDegree_le
    rw [e, totalDegree_mul_of_isDomain P.idealMembershipPrime.1 tendstoGtAtTop, add_le_iff_nonpos_right, Nat.le_zero,
      totalDegree_eq_zero_iff_eq_C] at h2
    exact ⟨_, fun _ => by rw [e, mul_comm, ← h2]⟩
  exact ⟨s, _, a, b ()⟩

def argInProof_2 {ι : Type} (m : ℕ) (A : ι → ModelEmbZetaZetaData K 1) : Prop :=
  (∀ i, (A i).IsHomogeneous m) ∧ ∀ t, (∀ i, eval t (map (algebraMap K (subfieldInProof K)) (A i)) = 0) → t = 0
def aevalEqSupport {ι : Type} (x : P.Φ) (A : ι → ModelEmbZetaZetaData K 1) (i : ι) : P.Φ := aeval ![x, 1] (map (algebraMap K (subfieldInProof K)) (A i))
variable {O : PlaceImpl (subfieldInProof K) P.Φ} {x : P.Φ}

theorem aevalIff_4 (d : logDet P) (hO : submoduleMatrix_2 P O) (h : LstSubgroupCondition P O x) (h1 : O.valuationIdentity x = -1) :
    ∃ (A : Fin 3 → ModelEmbZetaZetaData K 1) (u : P.Φ), argInProof_2 P.e A ∧ aevalEqSupport x A = u • P.y := by
  classical
  have matrixAddBoundGt := O.transcendentalInProof_10 h.1.neg.ne
  obtain ⟨_, ⟨u, ⟨u0, u1⟩, rfl⟩, primrecGtUnpair⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ u, (u ≠ 0 ∧ ∀ i, CoeffEvalCondition O (u * P.y i)) ∧ O.valuationIdentity u = n)
    ⟨0, fun _ ⟨u, a, e⟩ => e ▸ by simpa [P.one] using (a.2 P.b).le⟩ (by
      choose p p0 p1 p2 _ using fun i => h.1.clear (P.y i)
      refine ⟨_, ∏ i, p i, ⟨Finset.prod_ne_zero_iff.2 fun i _ => p0 i, fun i v hvImpl => ?_⟩, rfl⟩
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
      simpa using (PlaceImpl.WithTopCondition.inlMemInr (s := Finset.univ.erase i) (n := fun _ => 0) fun j _ => p1 j v hvImpl).mul (p2 i v hvImpl))
  have k1Impl : ∀ v, v ≠ O → v.logUniv_3 (u • P.y) = 0 := fun v hvImpl => by
    obtain ⟨i, hi⟩ : ∃ i, ¬ v.WithTopCondition (u * P.y i) 1 := by_contra fun n => by
      obtain ⟨z, z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts⟩ := valuationIdentityEqZero_18 (fun s => s O x h.1.reg h1) hvImpl
      have z0 : z⁻¹ ≠ 0 := inv_ne_zero fun e => by simp [e] at z2Impl
      have := primrecGtUnpair _ ⟨z⁻¹ * u, ⟨mul_ne_zero z0 u0, fun i w hw => by
        rw [mul_assoc, PlaceImpl.mulIffValuationIdentity z0, w.orderIdentity]
        by_cases e : w = v
        · rw [e, powMemAddSubmonoid]; exact by_contra fun s => n ⟨i, s⟩
        · rw [finCasesExacts w e hw]; exact u1 i w hw⟩, rfl⟩
      rw [O.orderIdentity_2 z0 u0, O.orderIdentity] at this
      omega
    exact PlaceImpl.nIdentity_10 (i := i) (fun j => u1 j v hvImpl) hi
  have k2Impl : O.logUniv_3 (u • P.y) = -P.e := by
    rw [P.fderivEqElim, ← placeIdentityFinsumCongrEq P.y u0, FunctionFieldHeights.ht, finsum_eq_single _ O fun v hvImpl => by rw [k1Impl v hvImpl, neg_zero], neg_neg]
  choose A a1 a2 using fun i => h.1.starRingEndEqPadicAlgCl h1 P.e _ (u1 i) (k2Impl ▸ O.placeNegNeg (u • P.y) i)
  obtain ⟨s, B, s0, b⟩ := algebraMapIdentity_4 A (j := P.b) (fun e => u0 (by simpa [e, P.one] using (a2 P.b).symm)) fun σ => by
    obtain ⟨τ, t⟩ := d σ
    obtain ⟨c, hc⟩ := CoeffEvalCondition.const (O := O) (a := τ u / u) (fun v hvImpl => by
      obtain ⟨i, i0, i1Impl⟩ := v.valuationIdentityDistinct_3 (smul_ne_zero u0 P.valueNeZero_94)
      have r := (hO.idealMemAdjoin t (u1 i) v hvImpl).mul (v.valuationIdentity_16 (u * P.y i)⁻¹)
      rwa [v.orderIdentity, show v.valuationIdentity (u * P.y i) = 0 from i1Impl.trans (k1Impl v hvImpl), map_mul, t.2, ← div_eq_mul_inv,
        mul_div_mul_right _ _ (right_ne_zero_of_mul i0)] at r)
      (by rw [O.valuationIdentityIdentity_2 ((map_ne_zero τ).2 u0) u0, hO σ τ t, sub_self])
    refine ⟨c, fun i => sub_eq_zero.1 (pNeTotalDegree (((a1 i).map _).sub ((a1 i).C_mul c)) matrixAddBoundGt ?_)⟩
    rw [map_sub, ← t.map (Fin.forall_fin_two.2 ⟨h.2 σ τ t, map_one τ⟩), map_mul, aeval_C, a2, ← hc, map_mul, t.2,
      ← mul_assoc, div_mul_cancel₀ _ u0, sub_self]
  refine ⟨B, algebraMap _ _ s * u, ⟨fun i => IsHomogeneous.of_map (algebraMap K (subfieldInProof K)).injective
    (b i ▸ (a1 i).C_mul s), fun t ht => by_contra fun n => ?_⟩,
    _root_.funext fun i => by rw [aevalEqSupport, b, map_mul, aeval_C, a2, ← mul_assoc]; rfl⟩
  obtain ⟨v, hvImpl⟩ := h.1.surjectiveIffValuation n
  obtain ⟨i, i0, i1Impl⟩ := v.valuationIdentityDistinct_3 (smul_ne_zero u0 P.valueNeZero_94)
  have r := (hvImpl.aevalIff_9 (a1 i)).2 (by simpa [b, s0] using ht i)
  rw [PlaceImpl.aevalIff_9 (a1 i), a2] at r
  replace r := ((v.valuationIff_3 i0).1 r).trans_eq i1Impl
  by_cases e : v = O
  · rw [e, k2Impl, h.1.logUniv_3.1, h1] at r; omega
  · rw [k1Impl v e, h.1.logUniv_3.2 v e] at r; omega

theorem aEqMul_2 (h : Lst O x) {A B : Fin 3 → ModelEmbZetaZetaData K 1} {a b : ℕ} (hA : argInProof_2 a A) (hB : argInProof_2 b B) {α β : P.Φ}
    {u : Fin 3 → P.Φ} (e : aevalEqSupport x A = α • u) (e' : aevalEqSupport x B = β • u) : a = b ∧ ∃ c : K, ∀ i, A i = C c * B i := by
  have n1 : (![x, 1] : Fin 2 → P.Φ) ≠ 0 := fun s => one_ne_zero (congrFun s 1)
  have k1Impl : ∀ v : PlaceImpl (subfieldInProof K) P.Φ, aevalEqSupport x A ≠ 0 ∧ v.logUniv_3 (aevalEqSupport x A) = _ := zModMatrix n1 (fun i => (hA.1 i).map _) hA.2
  have k2Impl : ∀ v : PlaceImpl (subfieldInProof K) P.Φ, aevalEqSupport x B ≠ 0 ∧ v.logUniv_3 (aevalEqSupport x B) = _ := zModMatrix n1 (fun i => (hB.1 i).map _) hB.2
  obtain ⟨a0, u0⟩ := smul_ne_zero_iff.1 (e ▸ (k1Impl O).1)
  obtain ⟨b0Impl, -⟩ := smul_ne_zero_iff.1 (e' ▸ (k2Impl O).1)
  have k3 := fun v : PlaceImpl (subfieldInProof K) P.Φ => (v.valuationIdentityIdentity_43 u0 a0).symm.trans (e ▸ (k1Impl v).2)
  have k4 := fun v : PlaceImpl (subfieldInProof K) P.Φ => (v.valuationIdentityIdentity_43 u0 b0Impl).symm.trans (e' ▸ (k2Impl v).2)
  obtain ⟨c, c0, rfl⟩ := cNeAlgebraMap_2 O a0 b0Impl fun v hvImpl => by
    have := k3 v
    have := k4 v
    rw [h.logUniv_3.2 v hvImpl] at *
    omega
  obtain rfl : a = b := by
    have s := k3 O
    rw [O.orderIdentity_2 ((map_ne_zero _).2 c0) b0Impl, O.algebraMapEqZero, zero_add, k4, h.logUniv_3.1] at s
    exact_mod_cast (mul_right_cancel₀ h.neg.ne s).symm
  have k5 : ∀ i, map (algebraMap K (subfieldInProof K)) (A i) = C c * map (algebraMap K (subfieldInProof K)) (B i) := fun i =>
    sub_eq_zero.1 (pNeTotalDegree (((hA.1 i).map _).sub (((hB.1 i).map _).C_mul c)) (O.transcendentalInProof_10 h.neg.ne) (by
      rw [map_sub, map_mul, aeval_C, sub_eq_zero]
      exact (congrFun e i).trans ((mul_assoc _ _ _).trans (congrArg _ (congrFun e' i).symm))))
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (k2Impl O).1
  obtain ⟨γ, g0Impl⟩ := exists_coeff_ne_zero (show B j ≠ 0 from fun s => hj (by simp [aevalEqSupport, s]))
  refine ⟨rfl, (A j).coeff γ / (B j).coeff γ, fun i => map_injective _ (algebraMap K (subfieldInProof K)).injective ?_⟩
  rw [k5, map_mul, map_C, map_div₀, ← coeff_map _ (A j), k5, coeff_C_mul, coeff_map,
    mul_div_cancel_right₀ _ ((map_ne_zero _).2 g0Impl)]

omit [NumberField K] in
theorem EncPrimrecCondition.mulEqZero {m : ℕ} (ψ : EncPrimrecCondition K 1 m) : argInProof_2 m ψ.F := ⟨ψ.hom, fun t h => ψ.wEqZero t fun i => by
  rw [aeval_def, ← eval_map]; exact h i⟩
omit [NumberField K] in
theorem aevalIdentity_621 {L ι τ : Type} [CommRing L] [Algebra (subfieldInProof K) L] (y : τ → L) (F : ι → MvPolynomial τ K) (G : MvPolynomial ι K) :
    aeval y (map (algebraMap K (subfieldInProof K)) (bind₁ F G)) =
      aeval (fun i => aeval y (map (algebraMap K (subfieldInProof K)) (F i))) (map (algebraMap K (subfieldInProof K)) G) := by
  rw [map_bind₁, aeval_bind₁]

theorem mulEqBind {δ m : ℕ} (f : MvPolynomialIsHomogeneousAlgebraic K δ) (δ0 : 0 < δ) (o : Over (grpOver f δ0) P P') (h : Lst O x) {z : P'.Φ}
    (ψ : EncPrimrecCondition K 1 m) (hψ : aevalEqSupport x ψ.F 0 = aevalEqSupport x ψ.F 1 * o.φ z) {A A' : Fin 3 → ModelEmbZetaZetaData K 1} {u : P.Φ} {u' : P'.Φ}
    (n : argInProof_2 P.e A) (e : aevalEqSupport x A = u • P.y) (n' : argInProof_2 P'.e A') (e' : aevalEqSupport z A' = u' • P'.y) :
    m * P'.e = δ * P.e ∧ ∃ c : K, ∀ i, bind₁ ψ.F (A' i) = C c * bind₁ A (f.F i) := by
  rw [mul_comm δ]
  refine aEqMul_2 h ⟨fun i => (n'.1 i).aeval _ ψ.hom, fun t s => (EncPrimrecCondition.mulEqZero ψ).2 t (congrFun (n'.2 _ fun i =>
      (aevalIdentity_621 t _ _).symm.trans (s i)))⟩ ⟨fun i => (f.hom i).aeval _ n.1, fun t s => n.2 t (congrFun
      ((grpOver f δ0).hYEqZero _ fun i => (aevalIdentity_621 t _ _).symm.trans (s i)))⟩ (α := aevalEqSupport x ψ.F 1 ^ P'.e * (o.φ u' * o.c))
    (β := u ^ δ) (u := (grpOver f δ0).eNNRealIdentity P.y) (_root_.funext fun i => ?_) (_root_.funext fun i => ?_)
  · have k : aevalEqSupport x ψ.F = aevalEqSupport x ψ.F 1 • fun i => o.φ (![z, 1] i) :=
      _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)
    refine (aevalIdentity_621 _ _ _).trans ((congrArg (aeval · _) k).trans ?_)
    rw [mvPolynomialIdentity_14 ((n'.1 i).map _), ← aevalIdentity_91, show aeval _ _ = u' * P'.y i from congrFun e' i, map_mul, o.eq,
      Pi.smul_apply, smul_eq_mul, mul_assoc, mul_assoc]
  · exact (aevalIdentity_621 _ _ _).trans ((congrArg (aeval · _) e).trans (mvPolynomialIdentity_14 ((f.hom i).map _) _ _))

def adjoinMembership_2 (x : P.Φ) (S : Set (PlaceImpl (subfieldInProof K) P.Φ)) : Set (MvPolynomialCarrier K 1) :=
  homogeneousCoords '' {a | ∃ v ∈ S, v.AlgebraMapCondition_3 ![x, 1] (up (homogeneousCoords a))}
omit [NumberField K] in
theorem existsEqOrNeRoot {ι : Type} {t t' : ι → K} {c : subfieldInProof K} (h : up t' = c • up t) : ∃ a : K, t' = a • t := by
  rcases eq_or_ne t 0 with rfl | t0
  · exact ⟨0, _root_.funext fun i => (algebraMap K (subfieldInProof K)).injective (by simpa [up] using congrFun h i)⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 t0
  refine ⟨t' i / t i, _root_.funext fun j => (algebraMap K (subfieldInProof K)).injective ?_⟩
  have a : algebraMap K (subfieldInProof K) (t' i) = c * algebraMap K _ (t i) := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, map_mul, map_div₀, a, mul_div_cancel_right₀ _ ((map_ne_zero _).2 hi)]
  exact congrFun h j
omit [NumberField K] in
theorem adjoinMembershipNotMem {S : Set (PlaceImpl (subfieldInProof K) P.Φ)} (h : S.Finite) : (adjoinMembership_2 x S).Finite ∧ 0 ∉ adjoinMembership_2 x S := by
  refine ⟨((h.biUnion fun v _ => Set.Subsingleton.finite (s := {a | v.AlgebraMapCondition_3 ![x, 1] (up (homogeneousCoords a))})
    fun a s b s' => ?_).subset fun a z => ?_).image _, ?_⟩
  · obtain ⟨c, e⟩ := (s.isomorphicImpl s').elim fun _ => existsEqOrNeRoot
    have e0 := congrFun e 0
    have e1 := congrFun e 1
    clear e s s'
    rcases a with _ | a <;> rcases b with _ | b
    · rfl
    · exact absurd (e1.trans (mul_zero c)) one_ne_zero
    · obtain rfl : 0 = c := e1.trans (mul_one c)
      exact absurd (e0.trans (zero_mul a)) one_ne_zero
    · obtain rfl : 1 = c := e1.trans (mul_one c)
      exact congrArg some (e0.trans (one_mul a)).symm
  · exact z.elim fun v s => Set.mem_iUnion₂.2 ⟨v, s.1, s.2⟩
  · rintro ⟨a, ⟨v, -, s⟩, e⟩
    exact s.1 (by rw [e]; exact _root_.funext fun _ => map_zero _)
theorem LstSubgroupCondition.cenImpl (h : LstSubgroupCondition P O x) (d : logDet P) {v : PlaceImpl (subfieldInProof K) P.Φ} (hvImpl : submoduleMatrix_2 P v) :
    ∃ a, v.AlgebraMapCondition_3 ![x, 1] (up (homogeneousCoords a)) := by
  by_cases e : v = O
  · exact ⟨none, by
      convert e ▸ oneNeZeroForallFinTwo_2 h.1.neg
      exact _root_.funext (Fin.forall_fin_two.2 ⟨map_one _, map_zero _⟩)⟩
  obtain ⟨c, hc⟩ := v.bNeMvPolynomial (h.1.reg v e)
  obtain ⟨a, rfl⟩ := h.val d hvImpl hc
  exact ⟨some a, by
    convert oneNeZeroForallFinTwo hc
    exact _root_.funext (Fin.forall_fin_two.2 ⟨rfl, map_one _⟩)⟩
omit [NumberField K] in
theorem argInProof_2.cenImpl {ι : Type} {m : ℕ} {A : ι → ModelEmbZetaZetaData K 1} (n : argInProof_2 m A) {v : PlaceImpl (subfieldInProof K) P.Φ} {t : MvPolynomialCarrier K 1}
    (h : v.AlgebraMapCondition_3 ![x, 1] (up t)) : v.AlgebraMapCondition_3 (aevalEqSupport x A) (up fun i => eval t (A i)) := by
  rw [show (up fun i => eval t (A i)) = fun i => eval (up t) (map (algebraMap K (subfieldInProof K)) (A i)) from
    _root_.funext fun i => MvPolynomial.map_eval (algebraMap K (subfieldInProof K)) t (A i)]
  exact aevalGtEval h (fun i => (n.1 i).map _) n.2
theorem adjoinMembership_27 {m : ℕ} (φ : P'.Φ →ₐ[subfieldInProof K] P.Φ) {O' : PlaceImpl (subfieldInProof K) P'.Φ} {z : P'.Φ} (h : LstSubgroupCondition P' O' z) (d : logDet P')
    (ψ : EncPrimrecCondition K 1 m) (hψ : aevalEqSupport x ψ.F 0 = aevalEqSupport x ψ.F 1 * φ z) {S : Set (PlaceImpl (subfieldInProof K) P.Φ)} {S' : Set (PlaceImpl (subfieldInProof K) P'.Φ)}
    (hS : ∀ v ∈ S, finrankBound φ v ∈ S' ∧ submoduleMatrix_2 P' (finrankBound φ v)) : ψ.IdealMvPolynomialBaseDenData (adjoinMembership_2 x S) (adjoinMembership_2 z S') := by
  rintro _ ⟨a, ⟨v, hvImpl, s⟩, rfl⟩
  obtain ⟨b, hb⟩ := h.cenImpl d (hS v hvImpl).2
  have k1Impl := (EncPrimrecCondition.mulEqZero ψ).cenImpl s
  rw [show aevalEqSupport x ψ.F = aevalEqSupport x ψ.F 1 • fun i => φ (![z, 1] i) from
    _root_.funext (Fin.forall_fin_two.2 ⟨hψ, by simp⟩)] at k1Impl
  obtain ⟨c, e⟩ := ((elimMulAssoc k1Impl).isomorphicImpl ⟨hb.1, hb.2.elim fun u e => ⟨φ u, fun i => by
    simpa only [map_sub, map_mul, AlgHom.commutes] using (finrankBoundIff_3 φ v _).2 (e i)⟩⟩).elim fun _ => existsEqOrNeRoot
  exact ⟨c, fun n => hb.1 (by rw [e, n, zero_smul]; exact _root_.funext fun _ => map_zero _), b,
    ⟨_, (hS v hvImpl).1, hb⟩, e⟩

end
end ProjectiveDynamics.C
