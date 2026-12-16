import P.PadicFrobeniusMethod.WeightSupportedMatrices.MvPowerSeriesIdentity

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.FrobeniusMatrices
open Matrix
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l p N M : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : FlipCondition n A} {Z : MatrixMvPolynomialCondition n A} {φ : A →+* A}

theorem idealIdentity_2 {I J : Ideal A} (h : ∀ a ∈ I, (p : A) * φ a ∈ J) (P : FlipCondition n A) {v v' : MatrixMvPolynomialCondition n A} (e : ∀ i, v i - v' i ∈ I) :
    Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v)) = Ideal.Quotient.mk J ∘ ((p : A) • φ ∘ (P *ᵥ v')) := funext fun i =>
  Ideal.Quotient.eq.2 (by
    have := h _ (sum_mem fun j (_ : j ∈ Finset.univ) => I.mul_mem_left (P i j) (e j))
    simp only [mul_sub, Finset.sum_sub_distrib, map_sub] at this
    exact this)

namespace TwoFamGenSymData
variable (E : TwoFamGenSymData H μ A)
include E
theorem mvPolynomialInProof_273 (a : submoduleInProof_38 p H μ Λ G) : mvPolynomialInProof_6 p H Λ 1 G := by
  obtain ⟨g, a, rfl⟩ := a
  exact valuationIdentity_14 (N := 1) ⟨fun x => (pow_one (p : A)).symm ▸ E.derivationSubmoduleIdentity_3 x, ⟨_, E.derivationSubmoduleEqPow⟩, diagonalInProof_2 (H := H) (S := Λ) Λ.zero_mem _⟩ (mvPolynomialInProof_100 a)
theorem mvPolynomialInProof_836 (a : submoduleInProof_38 p H μ Λ G) (N : ℕ) : mvPolynomialInProof_6 p H Λ N (submonoidCharZero φ G N) := by
  induction N with
  | zero => exact mvPolynomialInProof_100 isUnitOneDiagonal
  | succ N ih => exact valuationIdentity_14 (mvPolynomialInProof_73 ih φ) (E.mvPolynomialInProof_273 a)
theorem pairInProof_2 (a : Pair p H μ Λ φ N G G' Γ) : Pair p H μ Λ φ (2 * N) G (G'.map (φ ^ N : A →+* A)) (constInProof φ G Γ N) :=
  ⟨⟨a.wn.1, comapIdentity_4 a.wn.2 _⟩, two_mul N ▸ valuationIdentity_14 (mvPolynomialInProof_73 a.up _) (E.mvPolynomialInProof_836 a.wn.1 N),
    coeffMemW (G' := G.map (φ ^ N : A →+* A)) (addEqPow_3 N).symm (mvPolynomialInProof_41 a.mvPolynomialNeAeval _ ((pow_succ' φ N).symm.trans (pow_succ φ N)))⟩
theorem submoduleZeroMem_2 (r : IsRegular (p : A)) (a : mvPolynomialInProof_6 p H Λ N Γ) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) Γ) : SubmoduleCondition H μ Λ (Γ *ᵥ E.h - (p : A) ^ N • E.h) := by
  have s : submoduleInProof_32 H Λ E.h := fun i h => by rw [show H.wt i = 0 from E.submoduleInProof_174 i h]; exact Λ.zero_mem
  have := E.mvPolynomialInProof_9 (S := {s | s ⬝ᵥ μ < 0}) ((blockTriangularIff.1 b).equivEqZero _ (isRegularDet r a) (k := ad H.L A (Γ *ᵥ E.h - (p : A) ^ N • E.h))
    (fun i j z => by
      rw [L.subIdentity, L.matrixMapSmulEq, sub_mul, ← a.1, E.submoduleMvPolynomialEq, smul_mul_assoc, ← smul_sub, arithmeticInProof_3, Matrix.smul_apply, Matrix.sub_apply,
        mul_diagonal, diagonal_mul] at z
      have h1 : H.wt i ⬝ᵥ μ ≠ H.wt j ⬝ᵥ μ := fun e => z (by rw [e, mul_comm, sub_self, smul_zero])
      have h2 := mt (b i j) fun e => z (by simp [e])
      simp only [Set.mem_setOf, sub_dotProduct, dotProduct_neg] at h2 ⊢
      omega) fun s a t (b : 0 ≤ t ⬝ᵥ (-μ)) => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega)
  refine fun i z => ⟨?_, (sub_eq_add_neg (Γ *ᵥ E.h) _ ▸ (submoduleAddSubmonoid.valuationStrictBound (H := H) (S := Λ) a.2.2 s fun _ s _ t => Λ.add_mem s t).add
    (s.smul _).existsCharZeroIsAlgClosed :) i z⟩
  have : H.wt i ⬝ᵥ μ < 0 := this i z
  have := abs_le.1 (E.w i)
  omega
theorem memSetOfAddDotProduct (a : DerivationSubmoduleDiagonalCondition H Λ g) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) (z : SubmoduleCondition H μ Λ Z) : SubmoduleCondition H μ Λ (g *ᵥ Z) := fun i e => by
  have : H.wt i ⬝ᵥ μ ≤ -1 := (blockTriangularIff.1 b).valuationStrictBound (T := {s | s ⬝ᵥ μ = -1}) (U := {s | s ⬝ᵥ μ ≤ -1}) (fun i e => (z i e).1)
    (fun s (a : 0 ≤ s ⬝ᵥ (-μ)) t b => by
      simp only [Set.mem_setOf, add_dotProduct, dotProduct_neg] at a b ⊢
      omega) i e
  have := abs_le.1 (E.w i)
  exact ⟨by omega, submoduleAddSubmonoid.valuationStrictBound (H := H) (S := Λ) (T := Λ) (U := Λ) a.2 (fun i e => (z i e).2) (fun _ s _ t => Λ.add_mem s t) i e⟩
theorem polynomialIdentity_2 (r : IsRegular (p : A)) (a : DerivationSubmoduleDiagonalCondition H Λ g) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) : ∃ Y, SubmoduleCondition H μ Λ Y ∧ ∀ (c : A) Z, SubmoduleCondition H μ Λ Z →
    (derivationSubmodule p H μ A * g) *ᵥ (c • E.h + Z) = (c * p) • E.h + (p : A) ^ 2 • (c • Y + g *ᵥ Z) := by
  have y := E.submoduleZeroMem_2 r (mvPolynomialInProof_100 a) b
  have d : ∀ (s : ℤ) (x : MatrixMvPolynomialCondition n A), submoduleInProof_32 H {v | v ⬝ᵥ μ = s} x → derivationSubmodule p H μ A *ᵥ x = (p : A) ^ (1 - s).toNat • x := fun s x h =>
    funext fun i => by
      by_cases z : x i = 0
      · simp [derivationSubmodule, mulVec_diagonal, z]
      · rw [derivationSubmodule, mulVec_diagonal, show H.wt i ⬝ᵥ μ = s from h i z]; rfl
  rw [pow_zero, one_smul] at y
  refine ⟨_, y, fun c Z z => ?_⟩
  have e1 : derivationSubmodule p H μ A *ᵥ E.h = (p : A) ^ 1 • E.h := d 0 _ fun i e => (congrArg (· ⬝ᵥ μ) (E.submoduleInProof_174 i e)).trans (zero_dotProduct μ)
  have e2 : derivationSubmodule p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (y i e).1
  have e3Impl : derivationSubmodule p H μ A *ᵥ _ = (p : A) ^ 2 • _ := d (-1) _ fun i e => (E.memSetOfAddDotProduct a b z i e).1
  rw [mulVec_sub, e1] at e2
  rw [← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul, e3Impl, eq_add_of_sub_eq e2]
  module
theorem expLen (P : IsRegularIsAdicCompleteCondition p A) (φ : A →+* A) (a : submoduleInProof_38 p H μ Λ G) (u : IsUnit (coeffEqSum H μ G)) : ∃ k g, DerivationSubmoduleDiagonalCondition H Λ k ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k ∧
    DerivationSubmoduleDiagonalCondition H Λ g ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g ∧ CommuteIsHomogeneousCondition φ G (derivationSubmodule p H μ A * g) k := by
  classical
  obtain ⟨g, a, rfl⟩ := a
  have := P.2
  obtain ⟨Q, q1Impl, q2Impl⟩ : ∃ Q : FlipCondition n A, (∀ v, SubmoduleCondition H (-μ) Λ (Q *ᵥ v)) ∧ ∀ v, SubmoduleCondition H (-μ) Λ v → Q *ᵥ v = v :=
    ⟨diagonal fun i => if H.wt i ⬝ᵥ (-μ) = -1 ∧ H.wt i ∈ Λ then 1 else 0, fun v i e => by_contra fun c => e (by
      rw [mulVec_diagonal, ite_eq_right c, zero_mul]), fun v h => funext fun i => by
      by_cases z : v i = 0
      · rw [mulVec_diagonal, z, mul_zero]
      · rw [mulVec_diagonal, ite_eq_left (h i z), one_mul]⟩
  have lo : ∀ v, SubmoduleCondition H (-μ) Λ (φ ∘ (Q *ᵥ v)) := fun v => submoduleInProof_32.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (q1Impl v) φ
  have auImpl : ∀ v, DerivationSubmoduleDiagonalCondition H Λ (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g) := fun v =>
    addMemIsUnitNonsingInvIff (E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet (submoduleInProof_32.smul (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (lo v) _)) a
  have un : ∀ v, IsUnit (renameEqCoeff H (-μ) (ex H ((p : A) • φ ∘ (Q *ᵥ v)) * g)) := fun v =>
    E.existsCharZeroIsAlgClosed.isUnitInProof_17 (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : A)})) (by
      rw [Matrix.map_mul, E.expIdentity_6, show Ideal.Quotient.mk _ ∘ ((p : A) • φ ∘ (Q *ᵥ v)) = 0 from funext fun i =>
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), oneIdentity, one_mul, ← sumIdentity_24]
      exact ((isUnit_iff_isUnit_det _).2 (derivationSubmoduleEqDet (g := g) ▸ u)).map (RingHom.mapMatrix _))
  choose T hT using fun v => (E.existsCharZeroIsAlgClosed.factorialBound (auImpl v) (un v)).exists
  obtain ⟨v, e, -⟩ := aevalEqU (Ideal.span {(p : A)}) (fun v => -T v) fun k v v' h i => by
    have m := fun v => And.intro (submoduleInProof_32.map (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
      (kerRange (hT v).2 (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1))))
    have b := (E.existsCharZeroIsAlgClosed.map (Ideal.Quotient.mk (Ideal.span {(p : A)} ^ (k + 1)))).factorialBound (aevalIdentity_7 (auImpl v') _)
      (isUnitInProof_32 (un v') (Ideal.Quotient.mk _))
    simp only [Matrix.map_mul, E.expIdentity_6] at m b
    have m1 := m v
    rw [idealIdentity_2 (fun a h => by
      rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h ⊢
      rw [pow_succ']
      exact mul_dvd_mul_left _ (by simpa using map_dvd φ h)) Q h] at m1
    exact neg_sub_neg (T v i) (T v' i) ▸ Ideal.Quotient.eq.1 (congrFun (b.unique (m v') m1) i)
  have z : SubmoduleCondition H (-μ) Λ v := e ▸ submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ (-μ) = -1 ∧ s ∈ Λ}) (hT v).1
  have t := hT v
  have auImpl := auImpl v
  have lo := lo v
  rw [neg_eq_iff_eq_neg.1 e] at t
  rw [q2Impl v z] at t auImpl lo
  have s : submoduleAddSubmonoid H (aIdentity μ) (ad H.L A v) := submoduleInProof_32.ad fun i e => show 0 ≤ _ ⬝ᵥ μ by
    have := (z i e).1
    rw [dotProduct_neg] at this; omega
  refine ⟨ex H v, _, E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet z, blockTriangularIff.2 (((diagonalInProof_2 (aIdentity μ).zero_mem _).add s).add (submoduleAddSubmonoid.smul (sq (ad H.L A v) ▸
    s.mul s fun _ s _ t => (aIdentity μ).add_mem s t) _)), addMemIsUnitNonsingInvIff auImpl (E.existsCharZeroIsAlgClosed.submoduleIsUnitIffIsUnitDet t.1), t.2, ?_⟩
  rw [CommuteIsHomogeneousCondition, mul_assoc, mul_assoc, E.existsCharZeroIsAlgClosed.unfoldExpNegEq z, mul_one, E.expIdentity_6, ← mul_assoc, ← mul_assoc, E.derivationSubmoduleIdentity_6 lo]
theorem finitePlaceLeInfinitePlace (P : IsRegularIsAdicCompleteCondition p A) (a : DerivationSubmoduleDiagonalCondition H Λ g') (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g) (b' : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) g')
    (c : CommuteIsHomogeneousCondition φ (derivationSubmodule p H μ A * g) (derivationSubmodule p H μ A * g') Γ) (u : IsUnit g.det) : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) Γ := by
  have := P.2
  have e : derivationSubmodule p H μ A * (g' * Γ * g⁻¹) = Γ.map φ * derivationSubmodule p H μ A := by
    rw [← mul_assoc, ← mul_assoc, c, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
  have k : ∀ k i j, H.wt i ⬝ᵥ (-μ) < H.wt j ⬝ᵥ (-μ) → (p : A) ^ k ∣ Γ i j := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have : AddSubgroupMonoEqZeroOfNegEqZeroOf H (-μ) ((g' * Γ * g⁻¹).map (Ideal.Quotient.mk (Ideal.span {(p : A) ^ (k + 1)}))) := fun i j h => by
        have e := congrFun₂ e i j
        have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
        obtain ⟨w, hw⟩ := ih i j h
        rw [dotProduct_neg, dotProduct_neg] at h
        obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt j ⬝ᵥ μ).toNat = (1 - H.wt i ⬝ᵥ μ).toNat + (d + 1) :=
          ⟨(H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ - 1).toNat, by omega⟩
        rw [derivationSubmodule, diagonal_mul, mul_diagonal, hd, pow_add, mul_left_comm, map_apply, hw, map_mul, map_pow, map_natCast] at e
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 ⟨φ w * p ^ d, ((P.1.pow _).left e).trans (by ring)⟩)
      have := mulEqSubmodule (mulEqSubmodule (kerRange (insertDistinct b' (analyticAtGtDet a)) (Ideal.Quotient.mk _)) this) (kerRange b (Ideal.Quotient.mk _))
      rw [← Matrix.map_mul, ← Matrix.map_mul, mul_assoc, nonsing_inv_mul_cancel_right _ _ u,
        nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet a)] at this
      exact fun i j h => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 (this i j h))
  exact fun i j h => IsHausdorff.haus (I := Ideal.span {(p : A)}) inferInstance _ fun m => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, sub_zero, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact k m i j h
theorem left {π : A} (r : IsRegular π) (j : π ∈ Ideal.jacobson ⊥) (a : DerivationSubmoduleDiagonalCondition H Λ k) (b : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k) (z : SubmoduleCondition H μ Λ Z)
    (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H (π • Z) * (k * Γ))) : ∃ Y, SubmoduleCondition H μ Λ Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H (π • Y) * Γ) := by
  have x := addMemIsUnitNonsingInvIff (E.submoduleIsUnitIffIsUnitDet (submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) z π)) a
  obtain ⟨Y, ⟨y, e⟩, -⟩ := E.existsIdealQuotient r j x fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.expIdentity_6, show Ideal.Quotient.mk _ ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)), oneIdentity, one_mul]
    exact kerRange b _ : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  have y' := submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y π
  refine ⟨-Y, submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y, ?_⟩
  have := mulEqSubmodule (insertDistinct e (analyticAtGtDet (addMemIsUnitNonsingInvIff x (E.submoduleIsUnitIffIsUnitDet y')))) h
  rwa [Matrix.mul_inv_rev, ← mul_assoc (ex H _) k, mul_assoc, nonsing_inv_mul_cancel_left _ _ (analyticAtGtDet x),
    inv_eq_left_inv (E.unfoldExpNegEq y'), ← smul_neg] at this
end TwoFamGenSymData

theorem mulEqSum (psImpl : PrimeLiftCondition) : PairCondition_5 := algebIdentityImp_2 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.pairInProof_2 a, fun k _ h => ⟨aIdentityAddMem h (isRegularDet P.1 a.up), (mulEqSubmodule · h)⟩, ?_⟩
  rintro m ψ _ hScIdentity _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, e3Impl, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, oneMemPow⟩, ⟨a2, powBoundInProof⟩, ⟨a3, oneBound⟩, a4Impl, mulBoundInProof_4⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := gIdentity_3 P.1 e
  have o : ∀ M : FlipCondition n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : SubmoduleSystemMatrixCondition m A →+* A) = M := fun M => rfl
  have e4 := mvPolynomialInProof_41 a.mvPolynomialNeAeval MvPowerSeries.C (RingHom.ext w.2.2.2)
  have e5 := congrArg (·.map ψ) e2
  have e6 := congrArg (·.map MvPowerSeries.constantCoeff) e3Impl
  simp only [CommuteIsHomogeneousCondition, Matrix.map_mul, derivationSubmoduleIdentity, o, powBoundInProof, mulBoundInProof_4, mul_one] at e3Impl e4 e5 e6
  refine ⟨⟨⟨⟨_, addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (isAlgebraicValuation (aevalIdentity_7 a3 ψ)) (aevalIdentity_7 b _)) a1, rfl⟩, _, addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (aevalIdentity_7 b' MvPowerSeries.C) a2) (isAlgebraicValuation a4Impl), ?_⟩,
    by simpa using valuationIdentity_14 (mvPolynomialInProof_100 (p := p) a4Impl) (mvPolynomialInProof_73 a.up _), ?_⟩, ?_, e6, by rw [Matrix.map_mul, mulBoundInProof_4, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← e3Impl, mul_nonsing_inv_cancel_right _ _ (analyticAtGtDet a4Impl)]
  · rw [CommuteIsHomogeneousCondition, ← mul_assoc, e3Impl, mul_assoc, e1, ← mul_assoc, e4, Matrix.map_mul, ← mul_assoc _ (derivationSubmodule p H μ _) (_ * α), mul_assoc (β'.map ψ),
      e5, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← oneBound]
      exact Matrix.ext fun i j => DFunLike.congr_fun (mvPowerSeriesIdentity_2 psImpl hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, derivationSubmoduleIdentity, evalIff_3 (analyticAtGtDet (aevalIdentity_7 a3 ψ)), this, inv_one, one_mul, o, oneMemPow, mul_one]
theorem valuationIdentity : LiftPairCondition_3 := algebIdentityImp_2 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, k1Impl, k2Impl, g1, g2, c⟩ := E.expLen P φ a.wn.1 u
  obtain ⟨k', g', k1', matrixIdentity_41, subalgebraCoreCondition, hMulLeMulOfNonnegRightIdentity_2, c'⟩ := E.expLen P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', subalgebraCoreCondition, rfl⟩, mvPolynomialInProof_115 k1' a.up (isAlgebraicValuation k1Impl),
    coeffMemW (continuousAtGtOfReal c (analyticAtGtDet k1Impl)) (coeffMemW a.mvPolynomialNeAeval c')⟩
  have e0 : constInProof φ (derivationSubmodule p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * constInProof φ G Γ N := by
    rw [constInProof, constInProof, mul_assoc, mulEqPow_6 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet k1Impl),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, SubmoduleCondition H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.submoduleZeroMem_2 P.1 b.up (E.finitePlaceLeInfinitePlace P subalgebraCoreCondition g2 hMulLeMulOfNonnegRightIdentity_2 b.mvPolynomialNeAeval (analyticAtGtDet g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.polynomialIdentity_2 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.polynomialIdentity_2 P.1 subalgebraCoreCondition hMulLeMulOfNonnegRightIdentity_2
  have e := congrArg (· *ᵥ E.h) b.mvPolynomialNeAeval
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.injDiagonalMapEq φ E, ringHomMapMulVecEq, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => polynomialIdentity l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, SubmoduleCondition H μ Λ X ∧ submonoidCharZero φ (derivationSubmodule p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [submonoidCharZero, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, y1Impl, y⟩ := E.polynomialIdentity_2 P.1 (aevalIdentity_7 subalgebraCoreCondition (φ ^ j)) (kerRange hMulLeMulOfNonnegRightIdentity_2 _)
      refine ⟨_, submoduleInProof_32.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) y1Impl ((p : B) ^ d)) (E.memSetOfAddDotProduct (aevalIdentity_7 subalgebraCoreCondition (φ ^ j)) (kerRange hMulLeMulOfNonnegRightIdentity_2 _) x), ?_⟩
      rw [addEqPow_3, ← mulVec_mulVec, e, Matrix.map_mul, derivationSubmoduleIdentity, y _ _ (submoduleInProof_32.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := submoduleInProof_32.existsCharZeroIsAlgClosed (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := submoduleInProof_32.smul x' (p : B)
  rw [mulVec_mulVec, mulEqPow_6 b.mvPolynomialNeAeval, ← constInProof] at e
  have U := (valuationIdentity_14 (mvPolynomialInProof_100 (E.submoduleIsUnitIffIsUnitDet x'')) (E.pairInProof_2 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.addIdentity_65 x'', E.mulEqComap x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.matrixMapSmulEq, smul_mul_assoc, E.submoduleMvPolynomialEq] at U
  refine E.left P.1 (arithmeticEqMvPolynomial P) (aevalIdentity_7 k1' (φ ^ N)) (kerRange matrixIdentity_41 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine mulEqSubmodule (fun i j h => ?_) k2Impl
  have := congrFun₂ (gIdentity_2 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, a4Impl⟩ := abs_le.1 (E.w j)
  rw [arithmeticInProof_3, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * constInProof φ _ Δ N : FlipCondition n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.starIdentity
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2

end PureShimura.PadicFrobenius.FrobeniusMatrices
