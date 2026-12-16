import P.IntegralShimuraModels.IntegralAffineCharts.RelativeInequalityAt
import P.IntegralShimuraModels.IntegralAffineCharts.ExpSym

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 Subring

section
variable {F : Type} [Field F] {S S' : Subring F} {a h : F}
theorem isIntegralInProof_61 {F' : Type} [CommRing F'] {T : Subring F'} (e : F →+* F') (l : ∀ s ∈ S, IsIntegral T (e s)) (i : IsIntegral S a) :
    IsIntegral T (e a) :=
  isIntegral_trans (A := integralClosure T F') _
    (i.map_of_comp_eq ((e.comp S.subtype).codRestrict (integralClosure T F') fun s => l _ s.2) e rfl)
theorem isIntegralGtPow (m : a ∈ S) : IsIntegral S a := isIntegral_algebraMap (x := (⟨a, m⟩ : S))
theorem isIntegralInProof_6 (l : S ≤ S') (i : IsIntegral S a) : IsIntegral S' a := isIntegralInProof_61 (.id F) (fun _ m => isIntegralGtPow (l m)) i
def subringInProof_25 (S : Subring F) (h : F) (m : h ∈ S) : Subring F where
  carrier := {a | ∃ n : ℕ, h ^ n * a ∈ S}
  mul_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert mul_mem u w using 1; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨n, u⟩ ⟨k, w⟩ => ⟨n + k, by convert add_mem (mul_mem (pow_mem m k) u) (mul_mem (pow_mem m n) w) using 1; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' := fun ⟨n, u⟩ => ⟨n, by simpa using u⟩
theorem sLeSubring (m : h ∈ S) : S ≤ subringInProof_25 S h m := fun a u => ⟨0, by simpa using u⟩
theorem subringMembership_10 (m : h ∈ S) : h⁻¹ ∈ subringInProof_25 S h m := ⟨1, by rcases eq_or_ne h 0 with rfl | n <;> simp [*]⟩
theorem subringBound (m : h ∈ S) (n : h ≠ 0) (l : S ≤ S') (i : h⁻¹ ∈ S') : subringInProof_25 S h m ≤ S' := fun a ⟨k, u⟩ => by
  simpa [n] using mul_mem (pow_mem i k) (l u)
theorem letIInProof_27 (m : h ∈ S) (n : h ≠ 0) (e : S' = subringInProof_25 S h m) (l : S ≤ S') :
    letI := (inclusion l).toAlgebra; IsLocalization.Away (⟨h, m⟩ : S) S' := by
  subst e
  letI := (inclusion l).toAlgebra
  exact IsLocalization.Away.mk _ (.of_mul_eq_one ⟨h⁻¹, subringMembership_10 m⟩ (Subtype.ext (mul_inv_cancel₀ n)))
    (fun ⟨a, k, u⟩ => ⟨k, ⟨_, u⟩, Subtype.ext (mul_comm _ _)⟩) fun a b e => ⟨0, congrArg _ (Subtype.ext (congrArg Subtype.val e :))⟩
theorem inclusionEtale (m : h ∈ S) (n : h ≠ 0) (e : S' = subringInProof_25 S h m) (l : S ≤ S') : (inclusion l).Etale := by
  letI := (inclusion l).toAlgebra
  haveI := letIInProof_27 m n e l
  exact RingHom.etale_algebraMap.2 (.of_isLocalizationAway (⟨h, m⟩ : S))
theorem inclusionIdentity (m : h ∈ S) (n : h ≠ 0) (e : S' = subringInProof_25 S h m) (l : S ≤ S') {R : Type} [CommRing R] (μ : S →+* R) (u : IsUnit (μ ⟨h, m⟩)) :
    ∃ ν : S' →+* R, ν.comp (inclusion l) = μ := by
  letI := (inclusion l).toAlgebra
  haveI := letIInProof_27 m n e l
  exact ⟨_, IsLocalization.Away.lift_comp _ u⟩
theorem existsIsIntegral_3 (m : h ∈ S) (i : IsIntegral (subringInProof_25 S h m) a) : ∃ n : ℕ, IsIntegral S (h ^ n * a) := by
  rcases eq_or_ne h 0 with rfl | n
  · exact ⟨1, by simpa using isIntegral_zero⟩
  letI := (inclusion (sLeSubring m)).toAlgebra
  haveI := letIInProof_27 m n rfl (sLeSubring m)
  haveI : IsScalarTower S (subringInProof_25 S h m) F := .of_algebraMap_eq fun _ => rfl
  obtain ⟨⟨_, k, rfl⟩, u⟩ := i.exists_multiple_integral_of_isLocalization (Submonoid.powers (⟨h, m⟩ : S)) a
  exact ⟨k, u⟩
theorem monotoneLeMapSupEq {R : Type} [CommRing R] {μ ν : ↥(S ⊔ S') →+* R} (e : μ.comp (inclusion le_sup_left) = ν.comp (inclusion le_sup_left))
    (e' : μ.comp (inclusion le_sup_right) = ν.comp (inclusion le_sup_right)) : μ = ν := RingHom.ext fun ⟨a, m⟩ => by
  have : S ⊔ S' ≤ (μ.eqLocus ν).map (S ⊔ S').subtype := sup_le (fun b u => ⟨_, RingHom.congr_fun e ⟨b, u⟩, rfl⟩)
    fun b u => ⟨_, RingHom.congr_fun e' ⟨b, u⟩, rfl⟩
  obtain ⟨b, u, rfl⟩ := this m
  exact u
theorem ringHomClosureLeEq {R : Type} [CommRing R] {s : Set F} (e : S = closure s) {μ ν : S →+* R} (u : ∀ a : S, a.1 ∈ s → μ a = ν a) : μ = ν :=
  RingHom.ext fun ⟨a, m⟩ => by
    subst e
    obtain ⟨b, u, rfl⟩ := (closure_le (t := (μ.eqLocus ν).map (closure s).subtype)).2 (fun b k => ⟨⟨b, subset_closure k⟩, u _ k, rfl⟩) m
    exact u
variable [Algebra AlgebraicNumbersImpl F] {O O' : Subring ℂ}
theorem topIffAlgebraicNumbers : a ∈ coeffEqSupport F O ↔ ∃ c : AlgebraicNumbersImpl, c.1 ∈ O ∧ algebraMap AlgebraicNumbersImpl F c = a := Iff.rfl
theorem supportedMembership {c : AlgebraicNumbersImpl} (m : c.1 ∈ O) : algebraMap AlgebraicNumbersImpl F c ∈ coeffEqSupport F O := ⟨c, m, rfl⟩
theorem algebraicNumbersAlgebraMapLe (l : O ≤ O') : coeffEqSupport F O ≤ coeffEqSupport F O' := fun _ ⟨c, m, e⟩ => ⟨c, l m, e⟩
theorem powLeAdd_2 (l : ∀ c : AlgebraicNumbersImpl, c.1 ∈ O → algebraMap AlgebraicNumbersImpl F c ∈ S) : coeffEqSupport F O ≤ S := fun _ ⟨c, m, e⟩ => e ▸ l c m
end
def sNeMass (σ : ℂ ≃+* ℂ) (c : AlgebraicNumbersImpl) : AlgebraicNumbersImpl := ⟨σ c, mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).algHom σ.toRingHom.toRatAlgHom)⟩
theorem valuationSubringLePow : PrimesPminLogPminData 3 := ⟨three_pos, dvd_rfl⟩

namespace DetIdentityAlgAlgebraicNumbersToData
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {y y' : MatrixMvPolynomialCondition D.n ℝ} {a b : W.F} {z z' : ℂ} {S S' : Subring W.F}
  {O : Subring ℂ} {M M' d d' : ℕ} {α β : FlipCondition D.n ℚ} {i i' : Fin (C.r 3)} {j j' : Fin W.n} {γ : memPts D.n}
instance : CharZero W.F := (algebraMap AlgebraicNumbersImpl W.F).charZero_iff (algebraMap AlgebraicNumbersImpl W.F).injective |>.1 inferInstance
theorem subringInProof_10.zModIff (h : W.subringInProof_10 y a z) : a ∈ W.L y := h.2.1
theorem polynomialIdentityEqResidue_2 (m : y ∈ D.X) (a : W.L y) : W.subringInProof_10 y a (W.ev y a) := ⟨m, a.2, rfl⟩
theorem subringInProof_10.toPIdentity (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y a z') : z = z' := h.2.2.symm.trans h'.2.2
theorem subringInProof_10.add (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y b z') : W.subringInProof_10 y (a + b) (z + z') :=
  ⟨h.1, add_mem h.zModIff h'.zModIff, (map_add _ (⟨a, h.zModIff⟩ : W.L y) ⟨b, h'.zModIff⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem subringInProof_10.mul (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y b z') : W.subringInProof_10 y (a * b) (z * z') :=
  ⟨h.1, mul_mem h.zModIff h'.zModIff, (map_mul _ (⟨a, h.zModIff⟩ : W.L y) ⟨b, h'.zModIff⟩).trans (by rw [h.2.2, h'.2.2])⟩
theorem subringInProof_10.existsCharZeroIsAlgClosed (h : W.subringInProof_10 y a z) : W.subringInProof_10 y (-a) (-z) := ⟨h.1, neg_mem h.zModIff, (map_neg _ (⟨a, h.zModIff⟩ : W.L y)).trans (by rw [h.2.2])⟩
theorem subringInProof_10.intermediateFieldGt (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y b z') : W.subringInProof_10 y (a - b) (z - z') := by simpa only [sub_eq_add_neg] using h.add h'.existsCharZeroIsAlgClosed
theorem vMemLinearMap (m : y ∈ D.X) : W.subringInProof_10 y 1 1 := ⟨m, one_mem _, map_one _⟩
theorem depEqConstantCoeff (m : y ∈ D.X) : W.subringInProof_10 y 0 0 := ⟨m, zero_mem _, map_zero _⟩
theorem subringInProof_165 (m : y ∈ D.X) (n : ℕ) : W.subringInProof_10 y n n := ⟨m, natCast_mem _ n, map_natCast (W.ev y) n⟩
theorem subringInProof_10.pow (h : W.subringInProof_10 y a z) (n : ℕ) : W.subringInProof_10 y (a ^ n) (z ^ n) := by
  induction n with
  | zero => simpa using vMemLinearMap h.1
  | succ n u => simpa only [pow_succ] using u.mul h
theorem ringHomEqCoeff {ι : Type} (m : y ∈ D.X) (t : Finset ι) {a : ι → W.F} {z : ι → ℂ} (h : ∀ i ∈ t, W.subringInProof_10 y (a i) (z i)) :
    W.subringInProof_10 y (∑ i ∈ t, a i) (∑ i ∈ t, z i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using depEqConstantCoeff m
  | insert a t n u => simpa only [Finset.sum_insert n] using (h a (by simp)).add (u fun i k => h i (by simp [k]))
theorem subringInProof_10.evalIffFilter (h : W.subringInProof_10 y a z) (n : a ≠ 0) (i : a⁻¹ ∈ W.L y) : z ≠ 0 := fun e => by
  have := (h.mul (polynomialIdentityEqResidue_2 h.1 ⟨_, i⟩)).toPIdentity (mul_inv_cancel₀ n ▸ vMemLinearMap h.1)
  simp [e] at this
theorem subringInProof_10.int (h : W.subringInProof_10 y a z) {V : ValuationSubring ℂ} (l : ∀ s ∈ S, ∃ z ∈ V, W.subringInProof_10 y s z) (i : a ∈ W.toSubringIff S) : z ∈ V := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.zModIff
  letI := (inclusion le).toAlgebra
  haveI : IsScalarTower S (W.L y) W.F := .of_algebraMap_eq fun _ => rfl
  have k : IsIntegral S (⟨a, h.zModIff⟩ : W.L y) := (isIntegral_algebraMap_iff (A := W.L y) (B := W.F)).1 i
  have k := k.map_of_comp_eq (((W.ev y).comp (inclusion le)).codRestrict V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m) (W.ev y) rfl
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 k
  exact h.2.2 ▸ e ▸ w.2
section
variable {ε ε' : S →+* ℂ}
theorem Pt.zModIff (h : W.Pt y ε) : y ∈ D.X := (h 1).1
theorem Pt.le (h : W.Pt y ε) : S ≤ W.L y := fun a m => (h ⟨a, m⟩).zModIff
theorem polynomialEqEval (m : y ∈ D.X) (l : S ≤ W.L y) : W.Pt y ((W.ev y).comp (inclusion l)) := fun a => ⟨m, l a.2, rfl⟩
theorem Pt.toPIdentity (h : W.Pt y ε) (h' : W.Pt y ε') : ε = ε' := RingHom.ext fun a => (h a).toPIdentity (h' a)
theorem Pt.finrankBound (h : W.Pt y ε) (l : S' ≤ S) : W.Pt y (ε.comp (inclusion l)) := fun a => h ⟨a, l a.2⟩
theorem Pt.submoduleEqTop {ε : ↥(S ⊔ S') →+* ℂ} (h : W.Pt y (ε.comp (inclusion le_sup_left))) (h' : W.Pt y (ε.comp (inclusion le_sup_right))) :
    W.Pt y ε := by
  have k := polynomialEqEval h.zModIff (sup_le h.le h'.le)
  rwa [monotoneLeMapSupEq ((k.finrankBound _).toPIdentity h) ((k.finrankBound _).toPIdentity h')] at k
theorem closureLeSubsetClosure {t : Set W.F} (e : S = closure t) (m : y ∈ D.X) (h : ∀ a : S, a.1 ∈ t → W.subringInProof_10 y a (ε a)) : W.Pt y ε := by
  have k := polynomialEqEval m (e.le.trans (closure_le.2 fun a u => (h ⟨a, e.ge (subset_closure u)⟩ u).zModIff))
  rwa [ringHomClosureLeEq e fun a u => (k a).toPIdentity (h a u)] at k
theorem existsOneMemInclusion {p : ℕ} (v : valuationSubringInProof p) (l : ∀ s ∈ S, ∃ z ∈ v.V, W.subringInProof_10 y s z) : ∃ ε : S →+* v.V, W.Pt y (comapIffValuation_3 v ε) := by
  have le : S ≤ W.L y := fun s m => let ⟨_, _, u⟩ := l s m; u.zModIff
  obtain ⟨_, _, u⟩ := l 1 (one_mem _)
  exact ⟨((W.ev y).comp (inclusion le)).codRestrict v.V fun s => let ⟨_, m, u⟩ := l _ s.2; u.2.2 ▸ m, polynomialEqEval u.1 le⟩
def subringInProof_34 (W : DetIdentityAlgAlgebraicNumbersToData D C s K) (y : MatrixMvPolynomialCondition D.n ℝ) (O : Subring ℂ) : Subring W.F := (O.comap (W.ev y)).map (W.L y).subtype
theorem subringIff_4 (m : y ∈ D.X) : a ∈ W.subringInProof_34 y O ↔ ∃ z ∈ O, W.subringInProof_10 y a z :=
  ⟨fun ⟨b, u, e⟩ => ⟨_, u, e ▸ polynomialIdentityEqResidue_2 m b⟩, fun ⟨_, u, h⟩ => ⟨⟨a, h.zModIff⟩, (congrArg (· ∈ O) h.2.2).mpr u, rfl⟩⟩
end
theorem isIntegralIff_4 : a ∈ W.toSubringIff S ↔ IsIntegral S a := Iff.rfl
theorem sBound_4 : S ≤ W.toSubringIff S := fun _ => isIntegralGtPow
theorem isIntegralSBoundLe (l : S ≤ W.toSubringIff S') : W.toSubringIff S ≤ W.toSubringIff S' := fun _ => isIntegralInProof_61 (.id _) l
theorem sBoundIsIntegralLe (l : S ≤ S') : W.toSubringIff S ≤ W.toSubringIff S' := isIntegralSBoundLe (l.trans sBound_4)
theorem isIntegralSubringMem (e : W.F →+* W.F) (l : ∀ s ∈ S, e s ∈ W.toSubringIff S') (i : a ∈ W.toSubringIff S) : e a ∈ W.toSubringIff S' := isIntegralInProof_61 e l i
theorem subringBound_7 (m : b ∈ W.toSubringIff S') (l : S ≤ subringInProof_25 _ b m) : W.toSubringIff S ≤ subringInProof_25 _ b m := fun _ i =>
  let ⟨n, u⟩ := existsIsIntegral_3 m (isIntegralInProof_6 l i); ⟨n, isIntegralSBoundLe le_rfl u⟩
theorem subringIffSubMembership : a ∈ W.subringInProof M ↔ ∀ γ ∈ D.subMembership M, W.π (isAlgebraicIff γ.1) a = a := by simp [subringInProof, mem_iInf]
theorem subringBound_3 (l : M ∣ M') : W.subringInProof M ≤ W.subringInProof M' := fun _ u => subringIffSubMembership.2 fun γ m => subringIffSubMembership.1 u γ (subMembershipLePow l m)
theorem subringMembership_34 (h : a ∈ W.subringInProof M) : a⁻¹ ∈ W.subringInProof M := subringIffSubMembership.2 fun γ m => by rw [map_inv₀, subringIffSubMembership.1 h γ m]
theorem subringBound_10 : coeffEqSupport W.F O ≤ W.subringInProof M := powLeAdd_2 fun c _ => subringIffSubMembership.2 fun _ _ => AlgEquiv.commutes _ c
theorem leSupRightSubsetClosureMem (l : Fin (C.r 3)) : W.f i l ∈ W.Z O i := le_sup_right (a := coeffEqSupport W.F O) (subset_closure ⟨l, rfl⟩)
theorem sBound_2 (h : coeffEqSupport W.F O ≤ S) (h' : ∀ l, W.f i l ∈ S) : W.Z O i ≤ S := sup_le h (closure_le.2 (Set.range_subset_iff.2 h'))
theorem supLeSupRightIsFormLe {O' : Subring ℂ} (l : O ≤ O') : W.Z O i ≤ W.Z O' i := sup_le_sup_right (algebraicNumbersAlgebraMapLe l) _
theorem isForm (n : W.ζ 1 i' ≠ 0) (a : W.F) : W.f i i' * (a / W.ζ 1 i') = a / W.ζ 1 i := by unfold f; field_simp
theorem differentiableAtEqToP (h : a ∈ W.toSubringIff (W.Z O i)) (i' : Fin (C.r 3)) : ∃ n : ℕ, W.f i' i ^ n * a ∈ W.toSubringIff (W.Z O i') := by
  refine subringBound_7 (sBound_4 (leSupRightSubsetClosureMem i)) (sBound_2 ((le_sup_left.trans sBound_4).trans (sLeSubring _)) fun l => ⟨1, sBound_4 ?_⟩) h
  rcases eq_or_ne (W.ζ 1 i) 0 with e | n
  · simp [f, e]
  · exact (pow_one (W.f i' i)).symm ▸ (isForm n _).symm ▸ leSupRightSubsetClosureMem l
theorem iffIffEvalBound : a ∈ W.pS α S ↔ ∃ b ∈ S, W.π α b = a := Iff.rfl
theorem evalBoundInProof_2 {x : Fin (C.r 3) → W.F} (h : ∀ a, W.κ a ∈ S) (h' : ∀ l, x l ∈ S) (P : MvPolynomial _ (𝓞 K)) : eval₂ W.κ x P ∈ S :=
  eval₂_mem (fun _ _ => h _) h'

variable {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
namespace FinFiniteDimensionalAlgebraicData
theorem algebraMapMemSubring (m : y ∈ D.X) (c : AlgebraicNumbersImpl) : W.subringInProof_10 y (algebraMap _ _ c) c := (A.loc y m).1 c
theorem fderivIdentity (h : W.subringInProof_10 y a z) (n : z ≠ 0) : W.subringInProof_10 y a⁻¹ z⁻¹ := by
  have k := polynomialIdentityEqResidue_2 h.1 ⟨_, (A.loc y h.1).2 ⟨a, h.zModIff⟩ (h.2.2.trans_ne n)⟩
  have a0 : a ≠ 0 := fun e => n (h.toPIdentity (e ▸ depEqConstantCoeff h.1))
  have e := h.mul k
  rw [mul_inv_cancel₀ a0] at e
  exact eq_inv_of_mul_eq_one_right (e.toPIdentity (vMemLinearMap h.1)) ▸ k
theorem evalLePow (h : W.subringInProof_10 y a z) (h' : W.subringInProof_10 y b z') (n : z' ≠ 0) : W.subringInProof_10 y (a / b) (z / z') := by
  simpa only [div_eq_mul_inv] using h.mul (A.fderivIdentity h' n)
theorem ext' (E : Finset W.F) (h : ∀ y z z', (∀ e ∈ E, ∃ w, W.subringInProof_10 y e w ∧ (w = 0 → e = 0)) → W.subringInProof_10 y a z → W.subringInProof_10 y b z' → z = z') :
    a = b := by
  classical
  obtain ⟨y, -, k⟩ := A.den (E ∪ {a, b, a - b})
  obtain ⟨z, u, -⟩ := k a (by simp)
  obtain ⟨z', u', -⟩ := k b (by simp)
  obtain ⟨w, e, e'⟩ := k (a - b) (by simp)
  exact sub_eq_zero.1 (e' ((e.toPIdentity (u.intermediateFieldGt u')).trans (sub_eq_zero.2 (h y z z' (fun e m => k e (by simp [m])) u u'))))
theorem ext (h : ∀ y z, W.subringInProof_10 y a z → W.subringInProof_10 y b z) : a = b := A.ext' ∅ fun y z _ _ u u' => (h y z u).toPIdentity u'
theorem aIdentity_42 (a : W.F) : W.π 1 a = a := A.ext fun y z u => by simpa only [adjoinIff] using (A.pull 1 1 botLtIdentity y u.1 a z).1 u
theorem mulIdentity_1291 (h : DenEqvCondition D D d α) (h' : DenEqvCondition D D d' β) (a : W.F) : W.π α (W.π β a) = W.π (β * α) a := A.ext fun y z u =>
  (A.pull _ _ (mulApplyOfRealAdd h' h) y u.1 a z).2 (mulIdentity_6 β α y ▸ (A.pull _ _ h' _ (memPtsSubMembershipMem h u.1) a z).1 ((A.pull _ _ h y u.1 _ z).1 u))
theorem matEqA (h : DenEqvCondition D D d α) (a : W.F) : W.π α (W.π α⁻¹ a) = a := by rw [A.mulIdentity_1291 h (addIff h), mulEqOne_2 h, A.aIdentity_42]
theorem aIdentity_144 (h : DenEqvCondition D D d α) (a : W.F) : W.π α⁻¹ (W.π α a) = a := by rw [A.mulIdentity_1291 (addIff h) h, mulEqOne_3 h, A.aIdentity_42]
theorem subringIff_8 (m : γ ∈ D.subMembership M) (k : y ∈ D.X) : W.subringInProof_10 y (W.π (isAlgebraicIff γ.1) a) z ↔ W.subringInProof_10 (PureShimura.arithmeticAction γ y) a z :=
  arithmeticActionMulIdentity γ y ▸ A.pull 1 _ (subMembershipAddIff m) y k a z
theorem subringArithmeticAction_2 (m : γ ∈ D.subMembership M) (u : a ∈ W.subringInProof M) (h : W.subringInProof_10 y a z) : W.subringInProof_10 (PureShimura.arithmeticAction γ y) a z :=
  (A.subringIff_8 m h.1).1 ((subringIffSubMembership.1 u γ m).symm ▸ h)
theorem subringMembership_16 (h : DenEqvCondition D D d α) (u : a ∈ W.subringInProof M) : W.π α a ∈ W.subringInProof (M * d ^ 2) := subringIffSubMembership.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := mulIdentity_275 h m
  rw [A.mulIdentity_1291 (subMembershipAddIff m) h, e, ← A.mulIdentity_1291 h (subMembershipAddIff k), subringIffSubMembership.1 u δ k]
theorem oneMulSubringEq_2 (m : γ ∈ D.subMembership 3) : W.ζ (isAlgebraicIff γ.1) = W.ζ 1 := by simpa using (A.castGtDistinct 1 1 1 1 botLtIdentity botLtIdentity).2 γ m
theorem oneMulSubringEq (h : DenEqvCondition D D d α) (i l : Fin (C.r 3)) : W.π α (W.f i l) = W.ζ α l / W.ζ α i := by
  simpa only [one_mul, f] using (A.castGtDistinct d α 1 1 h botLtIdentity).1 i l
theorem subringMembership_28 (h : DenEqvCondition D D d α) (i l : Fin (C.r 3)) : W.ζ α l / W.ζ 1 i ∈ W.subringInProof (3 * d ^ 2) := subringIffSubMembership.2 fun γ m => by
  obtain ⟨δ, k, e⟩ := mulIdentity_275 h m
  rw [(A.castGtDistinct _ _ _ _ (subMembershipAddIff m) h).1, e, (A.castGtDistinct _ _ _ _ h h).2 δ k, A.oneMulSubringEq_2 (subMembershipLePow (dvd_mul_right _ _) m)]
theorem subringMembership_39 (h : 3 ∣ M) (i l : Fin (C.r 3)) : W.f i l ∈ W.subringInProof M := subringBound_3 h (A.subringMembership_28 botLtIdentity i l)
theorem leInfSBoundLe (h : 3 ∣ M) : W.Z O i ≤ W.B O M i := le_inf (sBound_2 subringBound_10 (A.subringMembership_39 h i)) sBound_4
theorem zilberPinkHeightsIdentity (a : 𝓞 K) : ∃ c : AlgebraicNumbersImpl, c.1 = (a : K) ∧ IsIntegral ℤ c.1 ∧ W.κ a = algebraMap _ _ c := by
  have i : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  exact ⟨⟨_, mem_algebraicClosure_iff'.2 i.tower_top⟩, rfl, i, A.fin.2.2.2 a _ rfl⟩
theorem lamBound_11 (m : y ∈ D.X) (a : 𝓞 K) : W.subringInProof_10 y (W.κ a) (a : K) := let ⟨c, e, _, u⟩ := A.zilberPinkHeightsIdentity a; e ▸ u ▸ A.algebraMapMemSubring m c
theorem toSubringMembership_4 (V : ValuationSubring ℂ) (a : 𝓞 K) : W.κ a ∈ coeffEqSupport W.F V.toSubring := by
  obtain ⟨c, -, i, u⟩ := A.zilberPinkHeightsIdentity a
  obtain ⟨w, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (i.tower_top (A := V))
  exact ⟨c, (congrArg (· ∈ V) e).mp w.2, u.symm⟩
theorem algEquivCommutesEq (a : 𝓞 K) : W.π α (W.κ a) = W.κ a := let ⟨c, _, _, u⟩ := A.zilberPinkHeightsIdentity a; u ▸ AlgEquiv.commutes _ c
theorem setoidBound : W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
  rw [(A.gen j).1, closure_le]
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
theorem setoidBoundLeRflMem (a : 𝓞 K) : W.κ a ∈ W.S j := (A.setoidBound.1 le_rfl).1.1 a
theorem setoidBoundLeRflMem_2 (l : Fin (C.r 3)) : W.f (W.i j) l ∈ W.S j := (A.setoidBound.1 le_rfl).1.2 l
theorem evalBoundValuationSubringMem (j' : Fin W.n) : W.h (W.i j) j' 1 ∈ W.S j := evalBoundInProof_2 A.setoidBoundLeRflMem A.setoidBoundLeRflMem_2 _
theorem toSubringMembership_7 (V : ValuationSubring ℂ) : W.h i j 1 ∈ W.Z V.toSubring i := evalBoundInProof_2 (fun a => le_sup_left (a := coeffEqSupport _ _) (A.toSubringMembership_4 V a)) leSupRightSubsetClosureMem _
theorem sBoundLeSupRightLe : W.Z O (W.i j) ≤ W.S j ⊔ coeffEqSupport W.F O := sBound_2 le_sup_right fun l => le_sup_left (a := W.S j) (A.setoidBoundLeRflMem_2 l)
theorem subringMembership_66 (h : DenEqvCondition D D d α) : W.h i j α ∈ W.subringInProof (3 * d ^ 2) := evalBoundInProof_2 (fun a => subringBound_10 (A.toSubringMembership_4 ⊤ a)) (A.subringMembership_28 h i) _
theorem subringBound_2 (h : 3 ∣ M) : W.S j ≤ W.subringInProof M := A.setoidBound.2 ⟨⟨fun a => subringBound_10 (A.toSubringMembership_4 ⊤ a), A.subringMembership_39 h _⟩, subringMembership_34 (natCast_mem (W.subringInProof M) N),
  subringMembership_34 (subringBound_3 (M := 3 * 1 ^ 2) h (A.subringMembership_66 botLtIdentity))⟩
theorem aIdentity_43 (m : γ ∈ D.subMembership 3) (u : a ∈ W.S j) : W.π (isAlgebraicIff γ.1) a = a := subringIffSubMembership.1 (A.subringBound_2 dvd_rfl u) γ m
theorem mulIdentity_257 (j : Fin W.n) : ∃ T ∈ C.𝒯 3, ∀ l, l = W.i j ∨ l ∈ T → ∃ P, W.U j = X l * P := by
  obtain ⟨T, m, u⟩ := (A.gen j).2.2.2
  exact ⟨T, m, fun l h => h.elim (fun e => e ▸ (dvd_mul_right _ _).trans u) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans u⟩
theorem valueNeZero_12 (j : Fin W.n) : W.ζ 1 (W.i j) ≠ 0 := fun e => by
  obtain ⟨_, -, u⟩ := A.mulIdentity_257 j
  obtain ⟨P, u⟩ := u _ (.inl rfl)
  exact (A.gen j).2.1 (by simp [h, u, e])
theorem submoduleMemSubring (j : Fin W.n) : ∃ e : ℕ, ∀ (R : Type) [CommRing R] (κ : 𝓞 K →+* R) (c : R) x,
    eval₂ κ (fun l => c * x l) (W.U j) = c ^ e * eval₂ κ x (W.U j) := by
  obtain ⟨e, u⟩ := (A.gen j).2.2.1
  refine ⟨e, fun R _ κ c x => ?_⟩
  simp only [eval₂_eq', Finset.mul_sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  refine Finset.sum_congr rfl fun m k => ?_
  rw [show ∑ i, m i = e by simp [← u (mem_support_iff.1 k), Finsupp.weight_apply, Finsupp.sum_fintype]]
  ring
theorem valueNeZero_96 (h : DenEqvCondition D D d α) (n : W.ζ 1 i ≠ 0) : W.ζ α i ≠ 0 := fun e => by
  have := A.oneMulSubringEq h i i
  simp [f, e, n] at this
theorem powIdentity_148 (h : DenEqvCondition D D d α) (i : Fin (C.r 3)) (j' : Fin W.n) :
    ∃ e : ℕ, W.h i j' α = (W.ζ α (W.i j') / W.ζ 1 i) ^ e * W.π α (W.h (W.i j') j' 1) := by
  obtain ⟨e, u⟩ := A.submoduleMemSubring j'
  have n := A.valueNeZero_96 h (A.valueNeZero_12 j')
  refine ⟨e, Eq.trans ?_ (congrArg _ (eval₂_comp_left (W.π α : W.F →+* W.F) _ _ _).symm)⟩
  rw [← u, show (W.π α : W.F →+* W.F).comp W.κ = W.κ from RingHom.ext A.algEquivCommutesEq]
  exact congrArg (eval₂ _ · _) (funext fun l => ((congrArg _ (A.oneMulSubringEq h _ l)).trans (by field_simp)).symm)
theorem detDistinct_2 (h : DenEqvCondition D D d α) (n : W.ζ 1 i ≠ 0) : W.h i j' α ≠ 0 := by
  obtain ⟨e, u⟩ := A.powIdentity_148 h i j'
  exact u ▸ mul_ne_zero (pow_ne_zero _ (div_ne_zero (A.valueNeZero_96 h (A.valueNeZero_12 j')) n)) ((map_ne_zero _).2 (A.gen j').2.1)
theorem sBound_8 (h : DenEqvCondition D D d α) (n : W.ζ 1 i ≠ 0) (k : ∀ a, W.κ a ∈ S) (k' : (N : W.F)⁻¹ ∈ S) (w : ∀ l, W.ζ α l / W.ζ 1 i ∈ S)
    (u : (W.h i j' α)⁻¹ ∈ S) : W.pS α (W.S j') ≤ S := by
  obtain ⟨e, he⟩ := A.powIdentity_148 h i j'
  obtain ⟨_, -, q⟩ := A.mulIdentity_257 j'
  obtain ⟨P, q⟩ := q _ (.inl rfl)
  have n1 := A.valueNeZero_96 h (A.valueNeZero_12 j')
  have n2Impl := A.detDistinct_2 (j' := j') h n
  have toNNRealSubmodule : W.π α (W.h (W.i j') j' 1) ≠ 0 := (map_ne_zero _).2 (A.gen j').2.1
  have q' : W.h i j' α = W.ζ α (W.i j') / W.ζ 1 i * eval₂ W.κ (fun l => W.ζ α l / W.ζ 1 i) P := by simp [DetIdentityAlgAlgebraicNumbersToData.h, q]
  refine map_le_iff_le_comap.2 (A.setoidBound.2 ⟨⟨fun a => (congrArg (· ∈ S) (A.algEquivCommutesEq a)).mpr (k a), fun l => ?_⟩, by simpa using k', ?_⟩)
  · refine (congrArg (· ∈ S) ((A.oneMulSubringEq h _ l).trans ?_)).mpr (mul_mem (mul_mem (w l) (evalBoundInProof_2 k w P)) u)
    have powBoundInProof_3 := right_ne_zero_of_mul (q' ▸ n2Impl)
    rw [q']; field_simp
  · refine (congrArg (· ∈ S) ((map_inv₀ (W.π α) _).trans ?_)).mpr (mul_mem (pow_mem (w (W.i j')) e) u)
    rw [he]; field_simp
theorem sIdentity_18 : W.pS 1 S = S := Subring.ext fun _ => ⟨fun ⟨b, u, e⟩ => e ▸ (A.aIdentity_42 b).symm ▸ u, fun u => ⟨_, u, A.aIdentity_42 _⟩⟩
theorem subringIdentity_12 (l : W.S j ≤ S) (j' : Fin W.n) : S ⊔ W.S j' = subringInProof_25 S _ (l (A.evalBoundValuationSubringMem j')) := by
  refine le_antisymm (sup_le (sLeSubring _) (A.sIdentity_18.ge.trans (A.sBound_8 botLtIdentity (A.valueNeZero_12 j) (fun a => sLeSubring _ (l (A.setoidBoundLeRflMem a)))
    (sLeSubring _ (l (A.setoidBound.1 le_rfl).2.1)) (fun a => sLeSubring _ (l (A.setoidBoundLeRflMem_2 a))) (subringMembership_10 _)))) (subringBound _ (A.detDistinct_2 botLtIdentity (A.valueNeZero_12 j)) le_sup_left ?_)
  obtain ⟨e, he⟩ := A.powIdentity_148 botLtIdentity (W.i j) j'
  rw [he, A.aIdentity_42, mul_inv, ← inv_pow, inv_div]
  exact le_sup_right (a := S) (mul_mem (pow_mem (A.setoidBoundLeRflMem_2 _) _) (A.setoidBound.1 le_rfl).2.2)
theorem toSubringEqSubring (V : ValuationSubring ℂ) (n : V.valuation N = 1) : W.S j ⊔ coeffEqSupport W.F V.toSubring = subringInProof_25 _ _ (A.toSubringMembership_7 (i := W.i j) (j := j) V) := by
  refine le_antisymm (sup_le (A.setoidBound.2 ⟨⟨fun a => sLeSubring _ (le_sup_left (a := coeffEqSupport _ _) (A.toSubringMembership_4 V a)), fun l => sLeSubring _ (leSupRightSubsetClosureMem l)⟩,
    sLeSubring _ (le_sup_left (a := coeffEqSupport _ _) ⟨(N : AlgebraicNumbersImpl)⁻¹, ?_, by simp⟩), subringMembership_10 _⟩) (le_sup_left.trans (sLeSubring _)))
    (subringBound _ (A.gen j).2.1 A.sBoundLeSupRightLe (le_sup_left (a := W.S j) (A.setoidBound.1 le_rfl).2.2))
  exact (V.valuation_le_one_iff _).1 (by simp [n])
theorem intermediateFieldNeZero_5 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : C.θ 3 y (W.i j) ≠ 0 := fun e => by
  obtain ⟨i, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne y m)
  refine (((A.val 1 1 botLtIdentity i (W.i j)).2 y m).2 n).2.evalIffFilter (div_ne_zero (A.valueNeZero_12 j) ((A.reg y m i).1 n).1) ?_ (by simp [e])
  rw [f, inv_div]
  exact l (A.setoidBoundLeRflMem_2 i)
theorem subringInProof_66 (m : y ∈ D.X) (n : C.θ 3 y i ≠ 0) (l : Fin (C.r 3)) : W.subringInProof_10 y (W.f i l) (C.θ 3 y l / C.θ 3 y i) :=
  (((A.val 1 1 botLtIdentity i l).2 y m).2 n).2
theorem topBound_7 (m : y ∈ D.X) (l : W.S j ≤ W.L y) : W.toSubringIff (W.S j ⊔ coeffEqSupport W.F ⊤) ≤ W.L y :=
  (subringBound_7 (sBound_4 (A.toSubringMembership_7 ⊤)) ((A.toSubringEqSubring ⊤ (by
    simpa using ((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1 (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩
      (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))))).le.trans fun _ ⟨n, u⟩ => ⟨n, sBound_4 u⟩)).trans
    (subringBound _ (A.gen j).2.1 ((A.reg y m _).1 (A.intermediateFieldNeZero_5 m l)).2 (l (A.setoidBound.1 le_rfl).2.2))
theorem subMemSubmodule {p : ℕ} {v : valuationSubringInProof p} {ε : W.S j →+* v.V} (h : W.Pt y (comapIffValuation_3 v ε)) : HasDerivAtCondition v C (W.i j) y := by
  have n := A.intermediateFieldNeZero_5 h.zModIff h.le
  have e : ∀ l, C.θ 3 y l / C.θ 3 y (W.i j) = ε ⟨_, A.setoidBoundLeRflMem_2 l⟩ := fun l => (A.subringInProof_66 h.zModIff n l).toPIdentity (h ⟨_, A.setoidBoundLeRflMem_2 l⟩)
  obtain ⟨T, m, q⟩ := A.mulIdentity_257 j
  refine ⟨h.zModIff, n, fun l => e l ▸ (ε _).2, T, m, fun l k => ?_⟩
  obtain ⟨P, q⟩ := q l (.inr k)
  rw [e, ← v.V.valuation_eq_one_iff]
  refine (IsUnit.of_mul_eq_one (⟨_, evalBoundInProof_2 A.setoidBoundLeRflMem A.setoidBoundLeRflMem_2 P⟩ * ⟨_, (A.setoidBound.1 le_rfl).2.2⟩) (Subtype.ext ?_)).map ε
  exact (mul_assoc _ _ _).symm.trans ((congrArg (· * _) (by simp [DetIdentityAlgAlgebraicNumbersToData.h, q, f]; exact .inl rfl)).trans (mul_inv_cancel₀ (A.gen j).2.1))
end FinFiniteDimensionalAlgebraicData
end DetIdentityAlgAlgebraicNumbersToData

end PureShimura.IntegralAffineCharts
