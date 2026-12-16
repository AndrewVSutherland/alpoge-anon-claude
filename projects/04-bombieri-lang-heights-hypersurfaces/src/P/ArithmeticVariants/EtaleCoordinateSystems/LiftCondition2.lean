module
public import P.ArithmeticVariants.EtaleCoordinateSystems.LiftCondition
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply
public import P.ArithmeticVariants.EtaleCoordinateSystems.SupportCoeff

@[expose] public section

noncomputable section
namespace Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
open MvPolynomial Arithmetic.V.EffectiveForm
open Fintype (card)

variable {σ : Type}

private def specialiseImpl {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom

private theorem specialiseEqAeval {K : Type} [Field K] (y : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (specialiseImpl y H).eval x = aeval (fun o : Option σ => o.elim x y) H := by
  have key : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom).comp
      (optionEquivLeft ℤ σ).toRingEquiv.toRingHom) = (aeval fun o : Option σ => o.elim x y).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      cases i <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact RingHom.congr_fun key H

private theorem specialiseNeZero {K : Type} [Field K] [CharZero K] {y : σ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : specialiseImpl y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K) :=
    hy.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ))
  intro h
  apply hH
  apply (optionEquivLeft ℤ σ).injective
  rw [map_zero]
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_zero]
  exact h

private theorem specialiseLeTotalDegree_2 {K : Type} [Field K] (y : σ → K) {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : Bounded g H) : (specialiseImpl y H).natDegree ≤ g :=
  (Polynomial.natDegree_map_le).trans (MvPolynomialBoundedDegreeCondition.optionEquivLeftInProof hH).1

private def eeInProof (g : ℕ) (m : σ → Fin (g + 1)) [Finite σ] : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ)

private theorem coeffLeSupport {g : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded g H) (d : σ →₀ ℕ) :
    (H.coeff d).natAbs ≤ 2 ^ g := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.mp hd]
    simp

private theorem mvPolynomialLeCard_9 (g : ℕ) [Fintype σ] [DecidableEq σ] :
    {H : MvPolynomial σ ℤ | Bounded g H}.Finite ∧
      {H : MvPolynomial σ ℤ | Bounded g H}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ card σ := by
  set T := Fintype.piFinset fun _ : σ → Fin (g + 1) => Finset.Icc (-(2 ^ g : ℤ)) (2 ^ g)
  set ψ : MvPolynomial σ ℤ → (σ → Fin (g + 1)) → ℤ := fun H m => H.coeff (eeInProof g m)
  have maps : ∀ H ∈ {H : MvPolynomial σ ℤ | Bounded g H}, ψ H ∈ (T : Set ((σ → Fin (g + 1)) → ℤ)) := by
    intro H hH
    simp only [T, Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_Icc]
    intro m
    have h : |H.coeff (eeInProof g m)| ≤ 2 ^ g := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast coeffLeSupport hH (eeInProof g m)
    exact abs_le.mp h
  have inj : Set.InjOn ψ {H : MvPolynomial σ ℤ | Bounded g H} := by
    intro H hH H' hHImpl h
    ext d
    by_cases hd : ∀ i, d i ≤ g
    · have hm : eeInProof g (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩) = d := by
        ext i
        simp [eeInProof]
      have := congrFun h (fun i => ⟨d i, Nat.lt_succ_of_le (hd i)⟩)
      simpa [ψ, hm] using this
    · push Not at hd
      obtain ⟨i, hi⟩ := hd
      have zero : ∀ P : MvPolynomial σ ℤ, Bounded g P → P.coeff d = 0 := by
        intro P hP
        apply notMem_support_iff.mp
        intro hmem
        have := (MvPolynomialBoundedDegreeCondition.totalDegreeBound P hmem i).trans hP.1
        omega
      rw [zero H hH, zero H' hHImpl]
  have hT : (T : Set ((σ → Fin (g + 1)) → ℤ)).Finite := T.finite_toSet
  refine ⟨Set.Finite.of_finite_image (hT.subset (Set.image_subset_iff.mpr maps)) inj, ?_⟩
  refine (Set.ncard_le_ncard_of_injOn ψ maps inj hT).trans (le_of_eq ?_)
  rw [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Int.card_Icc,
    Fintype.card_fun, Fintype.card_fin]
  congr 1
  have h2 : (2 : ℤ) ^ g = ((2 ^ g : ℕ) : ℤ) := by push_cast; rfl
  rw [h2]
  omega

private theorem algOfSizeLePow (E : FieldCharZeroCharZeroQuotData) (g : ℕ) (hτ : card E.τ ≤ g) :
    {f | AlgOfSize g E.y f}.Finite ∧ {f | AlgOfSize g E.y f}.ncard ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
  classical
  obtain ⟨hB, hcard⟩ := mvPolynomialLeCard_9 (σ := Option E.τ) g
  set R : Finset E.K := hB.toFinset.biUnion fun H => (specialiseImpl E.y H).roots.toFinset
  have sub : {f | AlgOfSize g E.y f} ⊆ R := by
    rintro f ⟨H, hH0, hH, hf⟩
    simp only [R, Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Finset.mem_coe,
      Multiset.mem_toFinset, exists_prop]
    refine ⟨H, hH, (Polynomial.mem_roots (specialiseNeZero E.indep hH0)).mpr ?_⟩
    rw [Polynomial.IsRoot.def, specialiseEqAeval]
    exact hf
  refine ⟨R.finite_toSet.subset sub, ?_⟩
  calc {f | AlgOfSize g E.y f}.ncard ≤ R.card := by
        rw [← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard sub R.finite_toSet
    _ ≤ ∑ H ∈ hB.toFinset, (specialiseImpl E.y H).roots.toFinset.card := Finset.card_biUnion_le
    _ ≤ hB.toFinset.card * g := by
        rw [← smul_eq_mul]
        apply Finset.sum_le_card_nsmul
        intro H hH
        rw [Set.Finite.mem_toFinset] at hH
        exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (specialiseLeTotalDegree_2 E.y hH))
    _ ≤ (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g := by
        apply Nat.mul_le_mul_right
        rw [← Set.ncard_eq_toFinset_card _ hB]
        refine hcard.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
        rw [Fintype.card_option]
        omega

private theorem finsuppLeCard {G : ℕ → ℕ} (hG : ValuationCondition G) (g : ℕ) :
    (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) * g ≤ G^[6] g := by
  have l1 : g ≤ G^[1] g := hG.bLePow 1 g
  have oneMemPow : 1 ≤ G^[1] g := by have := hG.addLeMax 1 g; omega
  have t2 : 2 ≤ G^[2] g := by have := hG.addLeMax 2 g; omega
  have p2 : 2 ^ g ≤ G^[2] g := hG.powLeExp l1
  have maxLeMaxRightMap : 2 * 2 ^ g ≤ G^[3] g := hG.mulLeMax t2 p2
  have a4Impl : 2 * 2 ^ g + 1 ≤ G^[4] g := hG.add_memInProof maxLeMaxRightMap (hG.up oneMemPow (by norm_num))
  have s2 : g + 1 ≤ G^[2] g := hG.add_memInProof l1 oneMemPow
  have q4Impl : (g + 1) ^ (g + 1) ≤ G^[4] g := hG.up (hG.derivIdealSheafIterate_pow_le s2 s2) (by norm_num)
  exact hG.mulLeMax (hG.derivIdealSheafIterate_pow_le a4Impl q4Impl) (hG.bLePow 5 g)

theorem liftCondition_24 : LiftCondition_25 := fun _ _ hL E g hτ =>
  ⟨(algOfSizeLePow E g hτ).1, (algOfSizeLePow E g hτ).2.trans (hL.le (finsuppLeCard hL.1 g) (by norm_num))⟩

end Arithmetic.V.EffectiveLogDerivatives.HeightTransferImpl
