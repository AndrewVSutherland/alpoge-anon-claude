import P.PadicFrobeniusMethod.WeightSupportedMatrices.SpanSingletonLeSpanSingletonX
import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPolynomialPolynomial
import P.PadicFrobeniusMethod.WeightSupportedMatrices.HomExtOfCompEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.PowerSeriesExpansions.TrdegOverCondition
open Matrix PureShimura.PadicFrobenius PureShimura.PadicFrobenius.submoduleInProof_18 PureShimura.PadicFrobenius.FrobeniusMatrices Ideal.Quotient
section
variable {n p : ℕ} {A B : Type} [CommRing A] [CommRing B] {τ : A →+* B} {x y x' y' : MatrixMvPolynomialCondition n A}
theorem coeffIdentity (h : τ ∘ x = τ ∘ y) (k : τ ∘ x' = τ ∘ y') : τ ∘ (x + x') = τ ∘ (y + y') := funext fun i =>
  (map_add τ _ _).trans ((congrArg₂ _ (congrFun h i) (congrFun k i)).trans (map_add τ _ _).symm)
theorem mapNegComapValuationEq (h : τ ∘ x = τ ∘ y) : τ ∘ (-x) = τ ∘ (-y) := funext fun i =>
  (map_neg τ _).trans ((congrArg _ (congrFun h i)).trans (map_neg τ _).symm)
theorem comapValuation (M : FlipCondition n A) (h : τ ∘ x = τ ∘ y) : τ ∘ (M *ᵥ x) = τ ∘ (M *ᵥ y) := by rw [← ringHomMapMulVecEq, ← ringHomMapMulVecEq, h]
theorem subIff_62 {I : Ideal A} : mk I ∘ x = mk I ∘ y ↔ ∀ i, x i - y i ∈ I := funext_iff.trans (forall_congr' fun _ => Ideal.Quotient.eq)
open Polynomial in
theorem aevalIdentity {g M : FlipCondition n A} {N : ℕ} (h : (g - 1) ^ N = (p : A) • M) (i : ℕ) : ∃ M', g ^ p ^ (i + N * (i + 1)) = 1 + (p : A) ^ (i + 1) • M' := by
  have := SModEq.sub_mem.1 (SModEq.pow_pow_add_one (I := Ideal.span {(p : A[X])} ⊔ Ideal.span {X}) (x := X + 1) (y := 1)
    (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)) (SModEq.sub_mem.2 (Ideal.mem_sup_right (by
      rw [add_sub_cancel_right]; exact Ideal.mem_span_singleton_self _))) (i + N * (i + 1)))
  rw [add_right_comm] at this
  obtain ⟨a, a1, b, b1Impl, e⟩ := Submodule.mem_sup.1 (Ideal.sup_pow_add_le_pow_sup_pow this)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at a1 b1Impl
  obtain ⟨a, rfl⟩ := a1
  obtain ⟨b, rfl⟩ := b1Impl
  have := congrArg (aeval (g - 1)) e
  simp only [map_add, map_mul, map_pow, map_sub, map_one, aeval_X, map_natCast, sub_add_cancel, one_pow] at this
  exact ⟨aeval (g - 1) a + M ^ (i + 1) * aeval (g - 1) b, by
    rw [← sub_eq_iff_eq_add', ← this, pow_mul, h, _root_.smul_pow, smul_add, smul_mul_assoc, ← Nat.cast_pow, ← Nat.cast_pow,
      ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul A _ (aeval (g - 1) a)]⟩
theorem continuousLinearMapProj {K v g g' : FlipCondition n A} (u : IsUnit K.det) (h : vᵀ * K = K * v) (k : gᵀ * K = K * g') (i : g' * g = 1) (s : v * v = v)
    (e : v * g * v = g * v) : g * v * g' = v := by
  have e' : v * g' * v = v * g' := by
    have := congrArg (fun X : FlipCondition n A => K⁻¹ * (Xᵀ * K)) e
    simp only [transpose_mul, mul_assoc, h, k] at this
    rwa [← mul_assoc gᵀ, k, mul_assoc K, ← mul_assoc vᵀ, ← mul_assoc vᵀ, h, mul_assoc K, mul_assoc K, nonsing_inv_mul_cancel_left _ _ u,
      nonsing_inv_mul_cancel_left _ _ u, ← mul_assoc] at this
  have := mul_eq_one_comm.1 (show (v * g' + (1 - v)) * (g * v + (1 - v)) = 1 by
    simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, e, e', s, mul_assoc v g' g, i]; abel)
  simp only [add_mul, mul_add, mul_sub, sub_mul, mul_one, one_mul, ← mul_assoc, mul_assoc g v v, s] at this
  linear_combination (norm := abel) this
end

variable {p : ℕ} {e : Loc p} (v : IsRegularIsAdicCompleteCondition p e.w.V) {π : e.w.V} {Λ : ChevalleyGroups.LtImpl e.l}
theorem subgroupEquivEval {ι : Type} [Finite ι] {f : ι → e.w.V} {r : ℝ} (tendstoGtAtTop : 0 ≤ r) (h : ∀ i, e.v.ν (f i) ≤ r) : ∃ t : e.w.V, e.v.ν t ≤ r ∧ ∀ i, t ∣ f i :=
  let ⟨t, a, _, b⟩ := valuationBound 0 f; ⟨t, a.elim (fun u => u ▸ (map_zero e.v.ν).trans_le tendstoGtAtTop) fun ⟨i, u⟩ => u ▸ h i, b⟩
variable (e) in
def supIdentity {A : Type} [CommRing A] (w : Fin e.s.m → A) : MatrixMvPolynomialCondition e.s.N A := ∑ k, w k • Pi.single (e.s.low k).1 1
section
variable {A : Type} [CommRing A] {w : Fin e.s.m → A} {W : MatrixMvPolynomialCondition e.s.N A}
theorem valueEqZero_263 {i} : e.H.wt i ⬝ᵥ e.μ = -1 ↔ e.s.w i = 0 := by
  have := e.hH.2.2 i
  rw [Fin.ext_iff]
  change _ ↔ _ = 0
  omega
theorem supIdentityIdentity_5 (k) : supIdentity e w (e.s.low k).1 = w k := by simp [supIdentity, Pi.single_apply, Subtype.val_inj]
theorem supIdentity_13 (h : ∀ k, w k ≠ 0 → e.H.wt (e.s.low k).1 ∈ Λ) : SubmoduleCondition e.H e.μ Λ (supIdentity e w) := fun i u => by
  obtain ⟨k, -, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply _ _ _).symm.trans_ne u)
  obtain rfl : i = (e.s.low k).1 := by_contra fun n => z (by simp [n])
  exact ⟨valueEqZero_263.2 (e.s.low k).2, h k (left_ne_zero_of_mul z)⟩
theorem elimLow (P : Fin e.s.N → Prop) (h : ∀ k, P (e.s.low k).1) (h' : ∀ i, e.H.wt i ⬝ᵥ e.μ ≠ -1 → P i) (i) : P i :=
  (em _).elim (fun u => by have := h (e.s.low.symm ⟨i, valueEqZero_263.1 u⟩); rwa [Equiv.apply_symm_apply] at this) (h' i)
theorem supIdentityEqAevalIdentity (h : SubmoduleCondition e.H e.μ Λ W) (u : ∀ k, w k = W (e.s.low k).1) : supIdentity e w = W := funext (elimLow _ (fun k => (supIdentityIdentity_5 k).trans (u k))
  fun i n => (by_contra fun z => n (supIdentity_13 (Λ := ⊤) (fun _ _ => trivial) i z).1 : supIdentity e w i = 0).trans
    (by_contra fun z => n (h i (Ne.symm z)).1))
theorem tDvdSupIdentity {t : A} {w' : Fin e.s.m → A} (h : ∀ k, t ∣ w k - w' k) (i) : t ∣ supIdentity e w i - supIdentity e w' i := by
  rw [supIdentity, supIdentity, Finset.sum_apply, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun k _ => (sub_mul (w k) _ _ ▸ (h k).mul_right _ :)
end

include v
theorem bindEqAdd {n : ℕ} (d : (p : e.w.V) ∣ π) (T : MatrixMvPolynomialCondition n e.w.V → MatrixMvPolynomialCondition n e.w.V → MatrixMvPolynomialCondition n e.w.V)
    (h : ∀ (I : Ideal e.w.V) u u' z z', mk I ∘ u = mk I ∘ u' → mk I ∘ z = mk I ∘ z' → mk I ∘ T u z = mk I ∘ T u' z') :
    ∃ s : MatrixMvPolynomialCondition n e.w.V → MatrixMvPolynomialCondition n e.w.V, (∀ z u, z + π • T u z = u ↔ u = s z) ∧
      ∀ t z z', (∀ i, t ∣ z i - z' i) → ∀ i, π * t ∣ (s z - z - (s z' - z')) i := by
  have := v.2
  have m := Ideal.mem_span_singleton.2 d
  choose s s1 s2 using fun z => aevalEqU (Ideal.span {(p : e.w.V)}) (fun u => z + π • T u z) fun k u u' c i => by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub, Pi.smul_apply, Pi.smul_apply, ← smul_sub]
    exact MvPowerSeriesSliceCondition.powMemO_2 m (subIff_62.1 (h _ u u' z z (subIff_62.2 c) rfl) i)
  refine ⟨s, fun z u => ⟨s2 z u, fun q => q ▸ s1 z⟩, fun t z z' c => ?_⟩
  obtain ⟨δ, d1, d2, d3⟩ := valuationBound t (s z - s z')
  have q : ∀ i, π * δ ∣ (s z - z - (s z' - z')) i := fun i => by
    rw [sub_eq_iff_eq_add'.2 (s1 z).symm, sub_eq_iff_eq_add'.2 (s1 z').symm, ← smul_sub]
    exact mul_dvd_mul_left π (Ideal.mem_span_singleton.1 (subIff_62.1 (h _ _ _ _ _ (subIff_62.2 fun i => Ideal.mem_span_singleton.2 (d3 i))
      (subIff_62.2 fun i => Ideal.mem_span_singleton.2 (d2.trans (c i)))) i))
  refine fun i => (mul_dvd_mul_left π (d1.elim (fun u => u.symm.dvd) fun ⟨i, u⟩ => ?_)).trans (q i)
  obtain ⟨b, hb⟩ := q i
  refine (matrixBound_22 this (z := 1 - π * b) (by rw [sub_sub_cancel_left]; exact neg_mem (Ideal.mul_mem_right _ _ m))).dvd_mul_right.1 ?_
  convert c i using 1
  simp only [Pi.sub_apply] at hb u
  linear_combination hb + u
theorem evalDistinctEqComapSubmodule (γ : TwoFamGenSymData e.H e.μ e.w.V) (d : (p : e.w.V) ∣ π) {M : FlipCondition e.s.N e.w.V} (a : DerivationSubmoduleDiagonalCondition e.H ⊤ (1 + π • M)) (Λ : ChevalleyGroups.LtImpl e.l) :
    ∃ ζ ω : MatrixMvPolynomialCondition e.s.N e.w.V → MatrixMvPolynomialCondition e.s.N e.w.V, ∀ z, SubmoduleCondition e.H e.μ Λ z → SubmoduleCondition e.H e.μ Λ (ζ z) ∧ SubmoduleCondition e.H e.μ ⊤ (ω z) ∧
      AddSubgroupMonoEqZeroOfNegEqZeroOf e.H e.μ (ex e.H (-ω z) * (1 + π • M) * ex e.H (ζ z)) ∧
      (∀ i, (e.H.wt i ∈ Λ → ω z i = z i) ∧ π ∣ (ω z - z) i ∧ π ∣ (ζ z - z) i) ∧ ∀ t z', SubmoduleCondition e.H e.μ Λ z' →
        ((∀ i, t ∣ z i - z' i) → ∀ i, π * t ∣ (ω z - z - (ω z' - z')) i) ∧
        ((∀ i, t ∣ z' i - ζ z i) → ∃ y, SubmoduleCondition e.H e.μ Λ y ∧ ζ y = z' ∧ ∀ i, t ∣ y i - z i) := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : _ → _ → _, ∀ Z W, Ψ Z W = matrixInProof_40 e.H e.μ _ *ᵥ ex e.H (-W) *ᵥ M *ᵥ (γ.h + Z) := ⟨_, fun _ _ => rfl⟩
  have hContinuousOnGt : ∀ (I : Ideal e.w.V) Z Z' W W', mk I ∘ Z = mk I ∘ Z' → mk I ∘ W = mk I ∘ W' → mk I ∘ Ψ Z W = mk I ∘ Ψ Z' W' :=
    fun I Z Z' W W' h k => by
      rw [hΨ, hΨ]
      refine comapValuation _ ?_
      rw [← ringHomMapMulVecEq _ (ex _ _), ← ringHomMapMulVecEq _ (ex _ _), γ.expIdentity_6, γ.expIdentity_6, mapNegComapValuationEq k, comapValuation M (coeffIdentity rfl h)]
  have lo : ∀ {Z : MatrixMvPolynomialCondition e.s.N e.w.V} (c : e.w.V) Z' W, SubmoduleCondition e.H e.μ Λ Z → SubmoduleCondition e.H e.μ ⊤ (Z + c • Ψ Z' W) := fun c Z' W h =>
    matrixMulVecDiagonal (by rw [hΨ, mulVec_add, matrixEqZ h, mulVec_smul, mulVec_mulVec _ _ (matrixInProof_40 _ _ _), weightProjectionIdempotent]) fun _ _ => trivial
  obtain ⟨A, hA⟩ : ∃ A : FlipCondition e.s.N e.w.V, ∀ x i, (A *ᵥ x) i = if e.H.wt i ∈ Λ then x i else 0 :=
    ⟨diagonal fun i => if e.H.wt i ∈ Λ then 1 else 0, fun x i => by simp [mulVec_diagonal]⟩
  have a1 : ∀ {x}, SubmoduleCondition e.H e.μ Λ x → A *ᵥ x = x := fun h => funext fun i => (hA _ i).trans
    (ite_eq_left_iff.2 fun n => by_contra fun z => n (h i (Ne.symm z)).2)
  have a2 : ∀ {x}, SubmoduleCondition e.H e.μ ⊤ x → SubmoduleCondition e.H e.μ Λ (A *ᵥ x) := fun h i z => by
    rw [hA, ite_ne_right_iff] at z
    exact ⟨(h i z.2).1, z.1⟩
  have a3 : ∀ {t x}, (∀ i, t ∣ x i) → ∀ i, t ∣ (A *ᵥ x) i := fun h i => by rw [hA]; split_ifs; exacts [h i, dvd_zero _]
  obtain ⟨s, s1, s2⟩ := bindEqAdd v d (fun u z => -Ψ (A *ᵥ u) (z + (A *ᵥ u + -u))) fun I u u' z z' h k =>
    mapNegComapValuationEq (hContinuousOnGt I _ _ _ _ (comapValuation A h) (coeffIdentity k (coeffIdentity (comapValuation A h) (mapNegComapValuationEq h))))
  obtain ⟨r, r1, r2⟩ := bindEqAdd v d (fun W Z => Ψ Z W) fun I u u' z z' h k => hContinuousOnGt I _ _ _ _ k h
  refine ⟨fun z => A *ᵥ s z, fun z => z + (A *ᵥ s z + -s z), fun z h => ?_⟩
  have q := (s1 z _).2 rfl
  have l1 : SubmoduleCondition e.H e.μ Λ (A *ᵥ s z) := a2 (by rw [← q, smul_neg, ← neg_smul]; exact lo _ _ _ h)
  have q' : A *ᵥ s z + π • Ψ (A *ᵥ s z) (z + (A *ᵥ s z + -s z)) = z + (A *ᵥ s z + -s z) := by linear_combination (norm := module) -q
  have l2Impl := q' ▸ lo π _ _ l1
  have d1 : ∀ i, π ∣ (s z - z) i := fun i => by rw [sub_eq_iff_eq_add'.2 q.symm]; exact dvd_mul_right _ _
  have w : ∀ {z}, SubmoduleCondition e.H e.μ Λ z → z + (A *ᵥ s z + -s z) - z = A *ᵥ (s z - z) - (s z - z) := fun h => by rw [mulVec_sub, a1 h]; abel
  have az : A *ᵥ (z + (A *ᵥ s z + -s z)) = z := by rw [mulVec_add, mulVec_add, a1 h, a1 l1, mulVec_neg, add_neg_cancel, add_zero]
  refine ⟨l1, l2Impl, ?_, fun i => ⟨fun m => (if_pos m).symm.trans ((hA _ i).symm.trans (congrFun az i)), by
      rw [w h]; exact dvd_sub (a3 d1 i) (d1 i), by have := a3 d1 i; rwa [mulVec_sub, a1 h] at this⟩, fun t z' h' => ⟨fun c i => by
      rw [w h, w h', sub_sub_sub_comm, ← mulVec_sub]; exact dvd_sub (a3 (s2 t z z' c) i) (s2 t z z' c i), fun c => ?_⟩⟩
  · dsimp only
    generalize z + (A *ᵥ s z + -s z) = W at *
    generalize A *ᵥ s z = Z at *
    have expLeNorm : SubmoduleCondition e.H e.μ ⊤ Z := fun i z => ⟨(l1 i z).1, trivial⟩
    have logLeMul : SubmoduleCondition e.H e.μ ⊤ (-W) := fun i z => l2Impl i (neg_ne_zero.1 z)
    have := v.2
    have z : ∀ x, mk (Ideal.span {(p : e.w.V)}) (π * x) = 0 := fun x => eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (d.mul_right x))
    refine γ.existsMonicNatDegree (addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (γ.submoduleIsUnitIffIsUnitDet logLeMul) a) (γ.submoduleIsUnitIffIsUnitDet expLeNorm)) (γ.isUnitInProof_17 (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : e.w.V)})) ?_) ?_
    · rw [Matrix.map_mul, Matrix.map_mul, show (1 + π • M).map (mk _) = (1 : FlipCondition _ e.w.V).map (mk _) from Matrix.ext fun i j =>
        (map_add _ _ _).trans (add_eq_left.2 (z _)), γ.expIdentity_6 _ (-W), mapNegComapValuationEq (show mk _ ∘ W = mk _ ∘ Z from q' ▸ funext fun i =>
        (map_add _ _ _).trans (add_eq_left.2 (z _))), ← γ.expIdentity_6, ← Matrix.map_mul, ← Matrix.map_mul, mul_one, γ.unfoldExpNegEq l1, ← sumIdentity_24, renameEqCoeff,
        mul_one, weightProjectionIdempotent, add_sub_cancel]
      exact isUnit_one.map (mk _).mapMatrix
    · rw [← mulVec_mulVec, ← mulVec_mulVec, γ.addIdentity_65 l1, add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_add, mulVec_smul,
        mulVec_smul, ← hΨ, mulVec_add, γ.addIdentity_65 logLeMul, γ.mulEqComap logLeMul expLeNorm, mulVec_add, mulVec_add, γ.matrixEqZero_42, matrixEqZ logLeMul, matrixEqZ expLeNorm, add_assoc, q']
      simp
  have q2Impl := (r1 z' _).2 rfl
  have expLeNorm := a2 (q2Impl ▸ lo π _ _ h')
  have q3Impl : A *ᵥ (z' + (A *ᵥ r z' - r z')) = z' := by rw [mulVec_add, mulVec_sub, a1 h', a1 expLeNorm, sub_self, add_zero]
  refine ⟨_, expLeNorm, (congrArg _ ((s1 _ _).1 (by
    rw [q3Impl, show A *ᵥ r z' + (z' + -(z' + (A *ᵥ r z' - r z'))) = r z' by abel]
    linear_combination (norm := module) -q2Impl)).symm).trans q3Impl, fun i => ?_⟩
  have := a3 (x := r z' - r (A *ᵥ s z)) (fun i => by
    convert dvd_add ((dvd_mul_left t π).trans (r2 t _ _ c i)) (c i) using 1
    simp only [Pi.sub_apply]
    ring) i
  rwa [mulVec_sub, ← (r1 _ _).1 q', az] at this

open MvPowerSeries in
theorem evalEqCoeff (m : ℕ) : ∃ ev : (Fin m → e.w.V) → MvPowerSeries (Fin m) e.w.V →ₐ[e.w.V] e.w.V, (∀ w k, ev w (X k) = p * w k) ∧
    ∀ F ρ t w w', (∀ k, ρ ∣ w k ∧ ρ ∣ w' k ∧ t ∣ w k - w' k) →
      ρ * t ∣ ev w F - ev w' F - ∑ k, p * coeff (Finsupp.single k 1) F * (w k - w' k) := by
  have mp := Ideal.mem_span_singleton_self (p : e.w.V)
  choose ev e1 e2 using fun w : Fin m → e.w.V => MvPowerSeriesSliceCondition.existsMvPowerSeries v.2 (.id _) (fun k => p * w k) fun _ => Ideal.mul_mem_right _ _ mp
  have evalBoundInProof : ∀ F t w w', (∀ k, t ∣ w k - w' k) → t ∣ ev w F - ev w' F := fun F t w w' h => by
    obtain rfl | t0 := eq_or_ne t 0
    · rw [show w = w' from funext fun k => sub_eq_zero.1 (zero_dvd_iff.1 (h k)), sub_self]
    obtain ⟨k, l⟩ := valuationBound_14 (valuationLePow_4.trans_lt (valuationEqOne_3 (e := e))) t0
    exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (DFunLike.congr_fun (MvPowerSeriesSliceCondition.hom_ext_of_comp_eq (f := (mk (Ideal.span {t})).comp (ev w))
      (g := (mk (Ideal.span {t})).comp (ev w')) (isAdicCompleteInProof_2 (I := (Ideal.span {(p : e.w.V)}).map (mk (Ideal.span {t}))) (J := ⊥) (k := k) inferInstance bot_le
        (by rw [← Ideal.map_pow]; exact Ideal.map_le_iff_le_comap.2 (l.trans Ideal.mk_ker.ge)))
      (fun i => Ideal.mem_map_of_mem _ (e2 w i ▸ Ideal.mul_mem_right _ _ mp)) (fun c => congrArg _ ((e1 w c).trans (e1 w' c).symm))
      fun i => Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (show t ∣ ev w (X i) - ev w' (X i) by
        rw [e2, e2, ← mul_sub]; exact (h i).mul_left _))) F))
  have e0 : ev 0 = constantCoeff := MvPowerSeriesSliceCondition.hom_ext_of_comp_eq v.2 (fun i => e2 0 i ▸ Ideal.mul_mem_right _ _ mp) (fun c => by simp [e1])
    fun i => by simp [e2]
  refine ⟨fun w => ⟨ev w, e1 w⟩, e2, fun F ρ t w w' h => ?_⟩
  obtain ⟨g, hg, -⟩ := MvPowerSeriesSliceCondition.mulEqSubring F
  have c : ∀ k, coeff (Finsupp.single k 1) F = ev 0 (g k) := fun k => by
    rw [hg, map_add, map_sum, coeff_C, if_neg (by simp), zero_add, Finset.sum_eq_single k (fun i _ n => X_dvd_iff.1 (dvd_mul_right _ _) _
      (Finsupp.single_eq_of_ne n)) (by simp), e0]
    simpa [X_def] using coeff_add_monomial_mul (Finsupp.single k 1) 0 (g k) 1
  convert Finset.dvd_sum (s := Finset.univ) fun k _ => (dvd_add (mul_dvd_mul (evalBoundInProof (g k) ρ w 0 fun k => by simpa using (h k).1) (h k).2.2)
    (mul_dvd_mul (h k).2.1 (evalBoundInProof (g k) t w w' fun k => (h k).2.2))).mul_left (p : e.w.V) using 1
  change ev w F - ev w' F - _ = _
  simp only [c]
  rw [hg]
  simp only [map_add, map_sum, map_mul, e1, e2, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

end PureShimura.PowerSeriesExpansions.TrdegOverCondition
