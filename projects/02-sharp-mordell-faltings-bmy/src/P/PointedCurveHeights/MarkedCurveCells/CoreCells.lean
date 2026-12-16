import P.PointedCurveHeights.MarkedCurveCells.TableLinear

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.MarkedCurves.ProofTable
open GenusImpl NormalForms

variable {R : Type} [CommRing R] {g n : ℕ}

private lemma valueIdentity_3 (p : ℕ → R) (a : R) (y : R⸨X⸩) : valueImpl p (a • y) = a * valueImpl p y := by
  have hfin : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
    refine (Finset.range ((-y.order).toNat + 1)).finite_toSet.subset fun l hl => ?_
    simp only [Function.mem_support, Finset.coe_range, Set.mem_Iio] at hl ⊢
    by_contra hlt
    apply hl
    rw [HahnSeries.coeff_eq_zero_of_lt_order, zero_mul]
    omega
  simp only [valueImpl, HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  exact (mul_finsum' _ _ hfin).symm

private lemma valueIdentity_12 {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (p : ℕ → R) (y : R⸨X⸩) :
    valueImpl (fun j => (μ : R) ^ j * p j) (σ y) = valueImpl p y := by
  simp only [valueImpl, hσ]
  refine finsum_congr fun l => ?_
  have h : ((μ ^ (-(l : ℤ)) : Rˣ) : R) * (μ : R) ^ l = 1 := by
    rw [zpow_neg, zpow_natCast, ← Units.val_pow_eq_pow_val, Units.inv_mul]
  linear_combination (y.coeff (-(l : ℤ)) * p l) * h

private lemma MvPolynomialPolynomialConstBallData.OrderTacticData.eventuallyAllEventuallyAllFiniteGt {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.OrderTacticData μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) (j : ℕ) : C'.f j = (μ : R) ^ j • σ (C.f j) := by
  ext k
  have h := h.2 j (k + j)
  simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at h
  rw [h, HahnSeries.coeff_smul, hσ, smul_eq_mul, zpow_add, zpow_natCast, Units.val_mul,
    Units.val_pow_eq_pow_val]
  ring

private lemma isPointGtPow {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {σ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : C.OrderTacticData μ C')
    (hσ : ∀ y k, (σ y).coeff k = (μ ^ k : Rˣ) * y.coeff k) {p : ℕ → R} (hp : IsPointInProof C p) :
    IsPointInProof C' (fun j => (μ : R) ^ j * p j) := by
  refine ⟨by simp [hp.1], fun j hj => by show (μ : R) ^ j * p j = 0; rw [hp.2.1 j (h.1 ▸ hj), mul_zero], fun a b => ?_⟩
  rw [MvPolynomialPolynomialConstBallData.OrderTacticData.eventuallyAllEventuallyAllFiniteGt h hσ a, MvPolynomialPolynomialConstBallData.OrderTacticData.eventuallyAllEventuallyAllFiniteGt h hσ b, ← HahnSeries.C_mul_eq_smul,
    ← HahnSeries.C_mul_eq_smul]
  have hm : HahnSeries.C ((μ : R) ^ a) * σ (C.f a) * (HahnSeries.C ((μ : R) ^ b) * σ (C.f b)) =
      HahnSeries.C ((μ : R) ^ a * (μ : R) ^ b) * σ (C.f a * C.f b) := by
    rw [map_mul, map_mul]
    ring
  rw [hm, HahnSeries.C_mul_eq_smul, valueIdentity_3, valueIdentity_12 hσ, ← hp.2.2 a b]
  ring

private lemma CellData.powIff_39 {M M' : CellData R g n} {μ : Rˣ} :
    M.OrderTacticData μ M' ↔ M.toMvPolynomialPolynomialConstBallData.OrderTacticData μ M'.toMvPolynomialPolynomialConstBallData ∧ ∀ i j, M'.val i j = (μ : R) ^ j * M.val i j := by
  constructor
  · rintro ⟨hg, he⟩
    refine ⟨⟨hg, fun j w => he (Sum.inl (j, w))⟩, fun i j => ?_⟩
    simpa [CellData.evalIdentity_2, CardCarrier.expBound] using he (Sum.inr (i, j))
  · rintro ⟨⟨hg, hc⟩, hvImpl⟩
    refine ⟨hg, ?_⟩
    rintro (⟨j, w⟩ | ⟨i, j⟩)
    · exact hc j w
    · simpa [CellData.evalIdentity_2, CardCarrier.expBound] using hvImpl i j

private lemma MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl {C C' C'' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} (h' : C.OrderTacticData μ C')
    (h'' : C.OrderTacticData μ C'') : C' = C'' := by
  obtain ⟨G', f'⟩ := C'
  obtain ⟨G'', f''⟩ := C''
  obtain ⟨hg', hc'⟩ := h'
  obtain ⟨hAlgebraicIndependentEqBy, hcImpl⟩ := h''
  have hf : f' = f'' := by
    funext j
    ext k
    have h1 := hc' j (k + j)
    have h2 := hcImpl j (k + j)
    simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at h1 h2
    rw [h1, h2]
  simp only at hg' hAlgebraicIndependentEqBy
  subst hf
  rw [hg', hAlgebraicIndependentEqBy]

private lemma CellData.OrderTacticData.isomorphicImpl {M M' M'' : CellData R g n} {μ : Rˣ} (h' : M.OrderTacticData μ M')
    (h'' : M.OrderTacticData μ M'') : M' = M'' := by
  obtain ⟨C', v'⟩ := M'
  obtain ⟨C'', v''⟩ := M''
  rw [CellData.powIff_39] at h' h''
  have hc : C' = C'' := MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl h'.1 h''.1
  subst hc
  have hvImpl : v' = v'' := by
    funext i j
    exact (h'.2 i j).trans (h''.2 i j).symm
  subst hvImpl
  rfl

private lemma powIdentity_441 (a : R) (x : R⸨X⸩) (j : ℕ) : (a • x) ^ j = a ^ j • x ^ j := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, mul_pow, map_pow]

private lemma aMembership_44 (A : Subalgebra R R⸨X⸩) (a : R) {x : R⸨X⸩} (hx : x ∈ A) : a • x ∈ A := by
  rw [← HahnSeries.C_mul_eq_smul]
  refine A.mul_mem ?_ hx
  have h : (algebraMap R R⸨X⸩ a) = HahnSeries.C a := by
    rw [HahnSeries.algebraMap_apply']
    simp
  exact h ▸ A.algebraMap_mem a

private lemma CellData.subsemiringDepAlgEquiv (pl : MetricDistPData) (cells : TopIntSmulSubData) {M : CellData R g n} (hM : M.IsAdmissibleImpl) :
    M.subsemiringDep M 1 AlgEquiv.refl := by
  refine ⟨⟨(cells.rootIff.genusInProof_2 R).1, ?_⟩, fun i j => ?_⟩
  · ext y
    simp
  · exact (((pl R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.1 j).symm

private lemma CellData.genEqAlgebraMap (pl : MetricDistPData) (cells : TopIntSmulSubData) {M : CellData R g n} (hM : M.IsAdmissibleImpl) (μ : Rˣ) :
    ∃ M' Φ, M'.IsAdmissibleImpl ∧ M.OrderTacticData μ M' ∧ M.subsemiringDep M' μ Φ ∧ ∀ S, M.IsFormImpl S → M'.IsFormImpl S := by
  obtain ⟨C', Φ, hC', hscImpl, hiso, hΦ, -, hN, hE⟩ := (cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.1 μ
  have hvImpl : (⟨C', fun i j => (μ : R) ^ j * M.val i j⟩ : CellData R g n).IsAdmissibleImpl :=
    ⟨hC', fun i => isPointGtPow hscImpl hΦ (hM.2 i)⟩
  refine ⟨⟨C', fun i j => (μ : R) ^ j * M.val i j⟩, Φ, hvImpl, CellData.powIff_39.2 ⟨hscImpl, fun _ _ => rfl⟩,
    ⟨hiso, fun i j => ?_⟩, fun S hS => ⟨⟨hC', hE hS.1.2.1, hN hS.1.2.2.1, hscImpl.1.trans hS.1.2.2.2⟩, hvImpl⟩⟩
  change M.val i j = valueImpl (fun j => (μ : R) ^ j * M.val i j) (Φ (M.f j))
  rw [valueIdentity_12 hΦ]
  exact (((pl R g _ hM.1).2 _ (hM.2 i)).2.1 j).symm

private lemma CellData.subsemiringDep.symm (pl : MetricDistPData) (cells : TopIntSmulSubData) {M D : CellData R g n} (hM : M.IsAdmissibleImpl)
    (hD : D.IsAdmissibleImpl) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.subsemiringDep D μ Φ) : D.subsemiringDep M μ⁻¹ Φ.symm := by
  refine ⟨⟨(((cells.rootIff.genusInProof_2 R).2 μ).2 Φ h.1.1).1, ?_⟩, fun i j => ?_⟩
  · rw [← h.1.2, Subalgebra.map_map]
    ext y
    simp
  · have hy : Φ.symm (D.f j) ∈ M.ring := by
      have hf : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← h.1.2] at hf
      obtain ⟨x, hx, hxe⟩ := Subalgebra.mem_map.1 hf
      have : x = Φ.symm (D.f j) := by
        rw [← hxe]
        simp
      exact this ▸ hx
    have hF := (((pl R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toMvPolynomialPolynomialConstBallData μ Φ hD.1 h.1).2
      (D.val i) (hD.2 i) (h.2 i) _ hy
    rw [hF, AlgEquiv.apply_symm_apply, ((pl R g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.1 j]

private lemma CellData.subsemiringDep.hcommCells (pl : MetricDistPData) (cells : TopIntSmulSubData) {M D : CellData R g n} (hM : M.IsAdmissibleImpl)
    (hD : D.IsAdmissibleImpl) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.subsemiringDep D μ Φ) (hg : M.IsSmoothIsSaturatedCondition) : D.IsSmoothIsSaturatedCondition := by
  intro L _ _ ρ
  refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => ⟨(), by simp⟩⟩
  · obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((cells.rootIff.genusInProof_2 R).2 μ).2 Φ h.1.1).2.2.1 L ρ
    have hiso' := ((cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.2.1 L ρ).2.2.2.2 D.toMvPolynomialPolynomialConstBallData μ Φ Φ'
      hD.1 h.1 latticeInProof_18 hcomm
    have hic : IsIntegrallyClosed (M.toMvPolynomialPolynomialConstBallData.map ρ).ring := ((hg L ρ).1 ⟨(), by simp⟩).1
    change IsIntegrallyClosed (D.toMvPolynomialPolynomialConstBallData.map ρ).ring
    rw [← hiso'.2]
    exact IsIntegrallyClosed.of_equiv (AlgEquiv.subalgebraMap Φ' (M.toMvPolynomialPolynomialConstBallData.map ρ).ring).toRingEquiv
  · intro i j hij
    have hinj : Function.Injective (M.map ρ).val := ((hg L ρ).1 ⟨(), by simp⟩).2
    apply hinj
    change ρ ∘ M.val i = ρ ∘ M.val j
    change ρ ∘ D.val i = ρ ∘ D.val j at hij
    funext k
    simp only [Function.comp_apply, h.2 i k, h.2 j k]
    rw [← ((pl R g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.1 L ρ |>.2,
      ← ((pl R g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val j) (hD.2 j)).2.2.2.2.1 L ρ |>.2, hij]

private lemma CellData.subsemiringDep.supportLeLog (pl : MetricDistPData) {M D : CellData R g n} (hM : M.IsAdmissibleImpl)
    (hD : D.IsAdmissibleImpl) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.subsemiringDep D μ Φ) (hb : M.notInPrime) : D.notInPrime := by
  obtain ⟨T, hT, hTj⟩ := hb
  have hc := h.1.1 (-1) T (fun m hm => hT.2 m (by simpa using hm))
  refine ⟨(μ : R) • Φ T, ⟨?_, fun m hm => ?_⟩, fun j hj => ⟨?_, fun i => ?_⟩⟩
  · have h1 : (-((1 : ℕ) : ℤ)) = -1 := by simp
    rw [HahnSeries.coeff_smul, h1, hc.2, smul_eq_mul, show T.coeff (-1) = 1 by simpa using hT.1, mul_one,
      ← Units.val_mul, zpow_neg_one, mul_inv_cancel, Units.val_one]
  · rw [HahnSeries.coeff_smul, hc.1 m (by simpa using hm), smul_zero]
  · rw [powIdentity_441, ← map_pow]
    refine aMembership_44 _ _ ?_
    rw [← h.1.2]
    exact Subalgebra.mem_map.2 ⟨_, (hTj j hj).1, rfl⟩
  · rw [powIdentity_441, ← map_pow, valueIdentity_3,
      ← (((pl R g M.toMvPolynomialPolynomialConstBallData hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 D.toMvPolynomialPolynomialConstBallData μ Φ hD.1 h.1).2
        (D.val i) (hD.2 i) (h.2 i) _ (hTj j hj).1, (hTj j hj).2 i, mul_zero]

private lemma CellData.subsemiringDep.trans (pl : MetricDistPData) (cells : TopIntSmulSubData) {M D D' : CellData R g n}
    (hD : D.IsAdmissibleImpl) (hD' : D'.IsAdmissibleImpl) {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.subsemiringDep D μ Φ) (h' : D.subsemiringDep D' ν Ψ) :
    M.subsemiringDep D' (μ * ν) (Φ.trans Ψ) := by
  refine ⟨⟨(((cells.rootIff.genusInProof_2 R).2 μ).2 Φ h.1.1).2.1 ν Ψ h'.1.1, ?_⟩, fun i j => ?_⟩
  · rw [← h'.1.2, ← h.1.2, Subalgebra.map_map]
    congr 1
  · have hy : Φ (M.f j) ∈ D.ring := by
      rw [← h.1.2]
      exact Subalgebra.mem_map.2 ⟨_, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
    rw [h.2 i j, AlgEquiv.trans_apply]
    exact (((pl R g D.toMvPolynomialPolynomialConstBallData hD.1).2 (D.val i) (hD.2 i)).2.2.2.2.2 D'.toMvPolynomialPolynomialConstBallData ν Ψ hD'.1 h'.1).2
      (D'.val i) (hD'.2 i) (h'.2 i) _ hy

private lemma mapMulAlgEquivEq (Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (r : R) (y : R⸨X⸩) : Ψ (r • y) = r • Ψ y := by
  rw [← HahnSeries.C_mul_eq_smul, ← HahnSeries.C_mul_eq_smul, map_mul]
  congr 1
  have h : (algebraMap R R⸨X⸩ r) = HahnSeries.C r := by
    rw [HahnSeries.algebraMap_apply']
    simp
  rw [← h]
  exact Ψ.commutes r

private lemma CellData.SmoothMatrixMembershipCondition.evalIff (cells : TopIntSmulSubData) {M M' D D' : CellData R g n} (hM : M.IsAdmissibleImpl)
    {μ : Rˣ} {S : Finset ℕ} {b : Fin (2 * g) → R} (hM' : M.OrderTacticData μ M') (hD' : D.OrderTacticData μ D')
    (hs : M.SmoothMatrixMembershipCondition S b D) : ∃ b', M'.SmoothMatrixMembershipCondition S b' D' := by
  obtain ⟨⟨⟨hb0Impl, -, hDS, -⟩, hN, hjacImpl⟩, hDv, Φ, ⟨hiso, hvalImpl⟩, hfnImpl⟩ := hs
  rw [CellData.powIff_39] at hM' hD'
  obtain ⟨C₁, mvPolynomialPadicAlgCl, -, hC₁, hisoC, coeffInProof_58, -, -, -⟩ := (cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hM.1).2.2.2.2.1 μ
  obtain ⟨D₁, hDifferentiableAtEqBy, hCells_14, hPowBound_73, hCells_12, hNatDegreeLeG, hCells_15, transcendentalZMod, -⟩ :=
    (cells.rootIff.genusInProof R g D.toMvPolynomialPolynomialConstBallData hDv.1).2.2.2.2.1 μ
  obtain rfl := MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl hM'.1 hC₁
  obtain rfl := MvPolynomialPolynomialConstBallData.OrderTacticData.isomorphicImpl hD'.1 hPowBound_73
  have hframesInProof := cells.rootIff.genusInProof_2 R
  have hsymm := ((hframesInProof.2 μ).2 mvPolynomialPadicAlgCl hisoC.1).1
  have h1 := ((hframesInProof.2 1).2 Φ hiso.1).2.1 μ hDifferentiableAtEqBy hCells_12.1
  have h2 := ((hframesInProof.2 μ⁻¹).2 mvPolynomialPadicAlgCl.symm hsymm).2.1 _ _ h1
  rw [one_mul, inv_mul_cancel] at h2
  have hf := MvPolynomialPolynomialConstBallData.OrderTacticData.eventuallyAllEventuallyAllFiniteGt hM'.1 coeffInProof_58
  have hAevalIdentity_31 : ∀ i, D'.val i = fun j => (μ : R) ^ j * D.val i j := fun i => funext (hD'.2 i)
  have starNegNegDotProductEq : M'.instMulIdentityCard (fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      (μ : R) ^ (2 * g) • mvPolynomialPadicAlgCl (M.instMulIdentityCard b) := by
    simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, hf, map_add, map_sum, mapMulAlgEquivEq, smul_add, Finset.smul_sum, smul_smul]
    congr 1
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel h.2.le]
  have hring : M'.ring.map (mvPolynomialPadicAlgCl.symm.trans (Φ.trans hDifferentiableAtEqBy) : R⸨X⸩ →ₐ[R] R⸨X⸩) = D'.ring := by
    rw [← hCells_12.2, ← hiso.2, ← hisoC.2, Subalgebra.map_map, Subalgebra.map_map]
    congr 1
    ext y
    simp
  have hPowIdentity_585 : (mvPolynomialPadicAlgCl.symm.trans (Φ.trans hDifferentiableAtEqBy)) (M'.instMulIdentityCard fun h : Fin (2 * g) => (μ : R) ^ (2 * g - h.1) * b h) =
      single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [starNegNegDotProductEq, AlgEquiv.trans_apply, AlgEquiv.trans_apply, mapMulAlgEquivEq, AlgEquiv.symm_apply_apply,
      mapMulAlgEquivEq, hfnImpl, mapMulAlgEquivEq]
    ext k
    rw [HahnSeries.coeff_smul, hNatDegreeLeG, smul_eq_mul, HahnSeries.coeff_single]
    split_ifs with hk
    · subst hk
      rw [mul_one, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg, zpow_natCast,
        mul_inv_cancel, Units.val_one]
    · simp
  have hValueEqZero_35 : D'.IsAdmissibleImpl := ⟨hCells_14, fun i => by rw [hAevalIdentity_31 i]; exact isPointGtPow hD'.1 hNatDegreeLeG (hDv.2 i)⟩
  refine ⟨fun h => (μ : R) ^ (2 * g - h.1) * b h,
    ⟨⟨fun h hh => ?_, hCells_14, by rw [hD'.1.1, hDS], mvPolynomialPadicAlgCl.symm.trans (Φ.trans hDifferentiableAtEqBy), ⟨h2, hring⟩, hPowIdentity_585⟩, transcendentalZMod hN,
      by rw [hCells_15]; exact hjacImpl⟩, hValueEqZero_35, mvPolynomialPadicAlgCl.symm.trans (Φ.trans hDifferentiableAtEqBy), ⟨⟨h2, hring⟩, fun i j => ?_⟩, hPowIdentity_585⟩
  · simp [hb0Impl h (hM'.1.1 ▸ hh)]
  · rw [hM'.2 i j, hf j, AlgEquiv.trans_apply, AlgEquiv.trans_apply, mapMulAlgEquivEq, AlgEquiv.symm_apply_apply,
      mapMulAlgEquivEq, mapMulAlgEquivEq, hAevalIdentity_31 i, valueIdentity_3, valueIdentity_12 hNatDegreeLeG, ← hvalImpl i j]

private lemma CellData.existsHCHcoverAdm (pl : MetricDistPData) (cells : TopIntSmulSubData) {M : CellData R g n} (hg : 0 < g)
    (hM : M.IsAdmissibleImpl) (hs : IsUnit (small g : R)) {S : Finset ℕ} {b : Fin (2 * g) → R} {C' : MvPolynomialPolynomialConstBallData R g}
    (hC : M.toMvPolynomialPolynomialConstBallData.SmoothMatrixMembershipCondition S b C') : ∃! p, M.SmoothMatrixMembershipCondition S b ⟨C', p⟩ := by
  obtain ⟨hMc, hMp⟩ := hM
  have hC' := hC
  obtain ⟨⟨-, hcoverAdm, -, hPeriodicIdentity_4, hHcoverAdmHC, hMapZeroDistinct_9⟩, -, -⟩ := hC'
  have h2g : IsUnit ((2 * g : ℕ) : R) := by
    refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
  have hframesInProof := cells.rootIff.genusInProof_2 R
  have hsymm := (((hframesInProof.2 1).2 hPeriodicIdentity_4 hHcoverAdmHC.1).1)
  have hmonic : CoeffCondition_2 (2 * g) (M.instMulIdentityCard b) := by
    have hy : M.instMulIdentityCard b = hPeriodicIdentity_4.symm (single (-(2 * g : ℕ) : ℤ) 1) := by
      rw [← hMapZeroDistinct_9, AlgEquiv.symm_apply_apply]
    have hz : ∀ m < (-(2 * g : ℕ) : ℤ), (single (-(2 * g : ℕ) : ℤ) (1 : R)).coeff m = 0 := fun m hm => by
      simp only [HahnSeries.coeff_single]
      split_ifs with h
      · omega
      · rfl
    have h1 := hsymm _ _ hz
    refine ⟨?_, fun m hm => ?_⟩
    · rw [hy, h1.2]
      simp
    · rw [hy]
      exact h1.1 m hm
  obtain ⟨isLocalizationLift_2, -, huniq⟩ := cells.rootIff.root R (2 * g) (M.instMulIdentityCard b) (by omega) h2g hmonic
  have hptImpl := fun i => ((pl R g M.toMvPolynomialPolynomialConstBallData hMc).2 (M.val i) (hMp i)).2.2.2.2.2 C' 1 hPeriodicIdentity_4 hcoverAdm hHcoverAdmHC
  choose p hp hpu using fun i => (hptImpl i).1
  refine ⟨p, ⟨hC, ⟨hcoverAdm, fun i => (hp i).1⟩, hPeriodicIdentity_4, ⟨hHcoverAdmHC, fun i j => (hp i).2 j⟩, hMapZeroDistinct_9⟩, ?_⟩
  rintro q ⟨-, hqv, complexInProof_23, cellsInProof_31, cellsInProof_32⟩
  have e1 := huniq complexInProof_23 ⟨cellsInProof_31.1.1, cellsInProof_32⟩
  have e0 := huniq hPeriodicIdentity_4 ⟨hHcoverAdmHC.1, hMapZeroDistinct_9⟩
  have e : complexInProof_23 = hPeriodicIdentity_4 := e1.trans e0.symm
  subst e
  funext i
  exact hpu i (q i) ⟨hqv.2 i, cellsInProof_31.2 i⟩

private lemma CellData.subsemiringDep.map (pl : MetricDistPData) (cells : TopIntSmulSubData) {M D : CellData R g n} (hM : M.IsAdmissibleImpl)
    (hD : D.IsAdmissibleImpl) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (h : M.subsemiringDep D μ Φ) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, (M.map ρ).subsemiringDep (D.map ρ) (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨hMc, -⟩ := hM
  obtain ⟨hDrestrict, hAdjoinMembership⟩ := hD
  obtain ⟨Φ', latticeInProof_18, hcomm⟩ := (((cells.rootIff.genusInProof_2 R).2 μ).2 Φ h.1.1).2.2.1 R' ρ
  have hiso' := ((cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hMc).2.2.2.2.2.1 R' ρ).2.2.2.2 D.toMvPolynomialPolynomialConstBallData μ Φ Φ' hDrestrict
    h.1 latticeInProof_18 hcomm
  refine ⟨Φ', ⟨hiso', fun i j => ?_⟩, hcomm⟩
  show ρ (M.val i j) = valueImpl (ρ ∘ D.val i) (Φ' ((M.f j).map ρ))
  rw [hcomm, (((pl R g D.toMvPolynomialPolynomialConstBallData hDrestrict).2 (D.val i) (hAdjoinMembership i)).2.2.2.2.1 R' ρ).2, h.2 i j]

private lemma CellData.isAdmissibleInProof_2 (pl : MetricDistPData) (cells : TopIntSmulSubData) {M : CellData R g n} (hM : M.IsAdmissibleImpl)
    {R' : Type} [CommRing R'] (ρ : R →+* R') : (M.map ρ).IsAdmissibleImpl := by
  obtain ⟨hC, hp⟩ := hM
  exact ⟨((cells.rootIff.genusInProof R g M.toMvPolynomialPolynomialConstBallData hC).2.2.2.2.2.1 R' ρ).1,
    fun i => (((pl R g M.toMvPolynomialPolynomialConstBallData hC).2 (M.val i) (hp i)).2.2.2.2.1 R' ρ).1⟩

private lemma MvPolynomialPolynomialConstBallData.hahnSeriesCoeffSumEq (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (C.map ρ).instMulIdentityCard (ρ ∘ b) = (C.instMulIdentityCard b).map ρ := by
  ext k
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, MvPolynomialPolynomialConstBallData.map, HahnSeries.map]

private lemma CellData.SmoothMatrixMembershipCondition.map (pl : MetricDistPData) (cells : TopIntSmulSubData) {M D : CellData R g n} (hM : M.IsAdmissibleImpl)
    {S : Finset ℕ} {b : Fin (2 * g) → R} (hs : M.SmoothMatrixMembershipCondition S b D) {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (M.map ρ).SmoothMatrixMembershipCondition S (ρ ∘ b) (D.map ρ) := by
  obtain ⟨⟨⟨hb0Impl, hDv, hDS, -⟩, hN, hjacImpl⟩, hAevalIdentity_31, Φ, hiso, hfnImpl⟩ := hs
  obtain ⟨Φ', hiso', hcomm⟩ := CellData.subsemiringDep.map pl cells hM hAevalIdentity_31 hiso ρ
  rw [map_one] at hiso'
  have hD := (cells.rootIff.genusInProof R g D.toMvPolynomialPolynomialConstBallData hDv).2.2.2.2.2.1 R' ρ
  have starNegNegDotProductEq : Φ' ((M.map ρ).toMvPolynomialPolynomialConstBallData.instMulIdentityCard (ρ ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [show (M.map ρ).toMvPolynomialPolynomialConstBallData = M.toMvPolynomialPolynomialConstBallData.map ρ from rfl, MvPolynomialPolynomialConstBallData.hahnSeriesCoeffSumEq, hcomm, hfnImpl]
    ext k
    simp [HahnSeries.map, HahnSeries.coeff_single]
  refine ⟨⟨⟨fun h hh => ?_, hD.1, hDS, Φ', hiso'.1, starNegNegDotProductEq⟩, hD.2.2.1 hN, ?_⟩,
    CellData.isAdmissibleInProof_2 pl cells hAevalIdentity_31 ρ, Φ', hiso', starNegNegDotProductEq⟩
  · show ρ (b h) = 0
    rw [hb0Impl h hh, map_zero]
  · show IsUnit (D.toMvPolynomialPolynomialConstBallData.map ρ).arithmeticEqMvPolynomial
    rw [hD.2.1]
    exact hjacImpl.map ρ

theorem coreCells : ArithmeticGeneratorsCondition_35 := by
  intro coreInProof_3 pl R _ g n M hg hM
  have cells := coreInProof_3.cells
  refine ⟨CellData.subsemiringDepAlgEquiv pl cells hM, CellData.genEqAlgebraMap pl cells hM, fun _ _ _ => CellData.OrderTacticData.isomorphicImpl,
    fun D μ Φ hD h => ⟨CellData.subsemiringDep.symm pl cells hM hD h, CellData.subsemiringDep.hcommCells pl cells hM hD h,
      CellData.subsemiringDep.supportLeLog pl hM hD h, fun D' ν Ψ hD' h' => CellData.subsemiringDep.trans pl cells hD hD' h h'⟩,
    fun _ _ _ _ _ _ hM' hD' hs => CellData.SmoothMatrixMembershipCondition.evalIff cells hM hM' hD' hs,
    fun hs _ _ _ hC => CellData.existsHCHcoverAdm pl cells hg hM hs hC,
    fun R' _ ρ => ⟨CellData.isAdmissibleInProof_2 pl cells hM ρ, fun _ _ _ hs => CellData.SmoothMatrixMembershipCondition.map pl cells hM hs ρ,
      fun D μ Φ hD h => (CellData.subsemiringDep.map pl cells hM hD h ρ).imp fun _ h => h.1⟩⟩

end Arithmetic.MilnorWood.MarkedCurves.ProofTable
