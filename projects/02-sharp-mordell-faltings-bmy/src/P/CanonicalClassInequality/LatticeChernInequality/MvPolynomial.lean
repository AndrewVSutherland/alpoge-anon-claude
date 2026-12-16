import P.CanonicalClassInequality.LatticeChernInequality.DisjointUnion
import P.CanonicalClassInequality.LatticeChernInequality.Frames

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace mvPolynomialInProof_114

variable {Ω J : Type} [Field Ω] [Fintype J] {r : ℕ}

omit [Fintype J] in
theorem mulIdentity_82 (σ : Fin r ≃ J) (d : J → Ω) (a : Fin r → Ω) (j : J) :
    (∑ i, a i • d (σ i) • Pi.single (σ i) (1 : Ω) : J → Ω) j = a (σ.symm j) * d j := by
  rw [Finset.sum_apply, Finset.sum_eq_single (σ.symm j)]
  · simp
  · intro i _ hi
    have h : σ i ≠ j := fun h => hi (by simp [← h])
    simp [h.symm]
  · simp

theorem univGt_12 (σ : Fin r ≃ J) (b : Valuation Ω ℝ≥0) (m : J → ℝ≥0) (d : J → Ω)
    (hm : ∀ j, m j ≠ 0) (hd : ∀ j, b (d j) = m j) :
    UnivSupCondition b (fun z : J → Ω => Finset.univ.sup fun j => b (z j) / m j)
      (fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) := by
  intro a
  simp only [mulIdentity_82, map_mul, hd, mul_div_cancel_right₀ _ (hm _)]
  refine le_antisymm (Finset.sup_le fun j _ => ?_) (Finset.sup_le fun i _ => ?_)
  · exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ _)
  · have h := Finset.le_sup (f := fun j => b (a (σ.symm j))) (Finset.mem_univ (σ i))
    simpa using h

theorem submoduleEqTop_2 (σ : Fin r ≃ J) (d : J → Ω) (hd : ∀ j, d j ≠ 0) :
    Submodule.span Ω (Set.range fun i => d (σ i) • Pi.single (σ i) (1 : Ω)) = ⊤ := by
  refine eq_top_iff.mpr fun z _ => ?_
  rw [← Finset.univ_sum_single z]
  refine Submodule.sum_mem _ fun j _ => ?_
  have h1 : Pi.single j (z j) =
      (z j * (d j)⁻¹) • (d (σ (σ.symm j)) • Pi.single (σ (σ.symm j)) (1 : Ω)) := by
    rw [Equiv.apply_symm_apply, smul_smul, inv_mul_cancel_right₀ (hd j)]
    ext k
    by_cases h : k = j
    · subst h; simp
    · simp [h]
  rw [h1]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ.symm j, rfl⟩)

theorem xEqY_22 {x y : ℝ≥0} (hx : x ≠ 0) (hy : y ≠ 0) (h : logLeNatAbs x = logLeNatAbs y) : x = y := by
  have h' : Real.log x = Real.log y := by simpa [logLeNatAbs] using h
  have := Real.log_injOn_pos (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx)))
    (Set.mem_Ioi.mpr (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hy))) h'
  exact_mod_cast this

variable {L : Type} [Field L] [Algebra L Ω] {t : Ω}

theorem inductionOnEmptyMem_2 (hA : ∀ p q : FieldPointAbsoluteValueStrictData L t → Prop, CharZeroIsHomogeneousCondition p → CharZeroIsHomogeneousCondition q → CharZeroIsHomogeneousCondition fun b => p b ∧ q b)
    {ι : Type} (s : Finset ι) (p : ι → FieldPointAbsoluteValueStrictData L t → Prop) (h : ∀ j ∈ s, CharZeroIsHomogeneousCondition (p j)) :
    CharZeroIsHomogeneousCondition fun b => ∀ j ∈ s, p j b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ _ j hj => by simp at hj⟩
  | insert j s hj ih =>
    obtain ⟨a, ha, hb⟩ := hA _ _ (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨a, ha, fun b hb' i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact (hb b hb').1
    · exact (hb b hb').2 i hi

end mvPolynomialInProof_114

theorem mvPolynomialInProof_114 : ArithmeticValuationCondition_2 := by
  intro hB L Ω _ _ _ t ht J _ l hl
  have hM := hB.2.mean L Ω t ht
  have hD := hB.2.degree L Ω t ht (J → Ω) (J → Ω) (J → Ω)
  let σ : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  choose c hc0 hcb using fun j b => (hl j).1 b
  have hAlgebraMapNeZero : ∀ j b, l j b ≠ 0 := fun j b => by
    rw [← hcb j b]; exact (Valuation.ne_zero_iff _).mpr (hc0 j b)
  choose mvPolynomialCard_15 algebraicNumbersInr using fun j => (hl j).2.1
  have : ∀ j, FiniteDimensional L⟮t⟯ (mvPolynomialCard_15 j).1 := fun j => (mvPolynomialCard_15 j).2
  let N : GenElimCondition L t := ⟨⨆ j, (mvPolynomialCard_15 j).1, IntermediateField.finiteDimensional_iSup_of_finite⟩
  have hNle : ∀ j, (mvPolynomialCard_15 j).1 ≤ N.1 := fun j => le_iSup (fun j => (mvPolynomialCard_15 j).1) j
  let e₀ : Fin (Fintype.card J) → J → Ω := fun i => (fun _ : J => (1 : Ω)) (σ i) • Pi.single (σ i) 1
  have hSubmoduleEqTop : Submodule.span Ω (Set.range e₀) = ⊤ :=
    mvPolynomialInProof_114.submoduleEqTop_2 σ (fun _ : J => (1 : Ω)) fun _ => one_ne_zero
  have hInfinitePlaceEqLog : ∀ (a : Fin (Fintype.card J) → Ω) j, (∑ i, a i • e₀ i) j = a (σ.symm j) :=
      fun a j => by
    have h := mvPolynomialInProof_114.mulIdentity_82 σ (fun _ : J => (1 : Ω)) a j
    rw [mul_one] at h; exact h
  have hValuationIff : ∀ j (b b' : FieldPointAbsoluteValueStrictData L t), FieldPointAbsoluteValueStrictData.ReadCondition N b b' → l j b = l j b' := fun j b b' h =>
    mvPolynomialInProof_114.xEqY_22 (hAlgebraMapNeZero j b) (hAlgebraMapNeZero j b') (algebraicNumbersInr j b b' fun a ha => h a (hNle j ha))
  have gam_3 : SubmoduleSpanCondition_2 (wittVector_3 l) (⊤ : Submodule Ω (J → Ω)) := by
    refine ⟨fun b => ⟨_, _, mvPolynomialInProof_114.submoduleEqTop_2 σ (fun j => c j b) fun j => hc0 j b,
      mvPolynomialInProof_114.univGt_12 σ b.1 (fun j => l j b) (fun j => c j b) (fun j => hAlgebraMapNeZero j b) fun j => hcb j b⟩,
      N, _, e₀, hSubmoduleEqTop, ?_, ?_⟩
    · intro γ b b' algebraMapInProof_147 a
      have hs : FieldPointAbsoluteValueStrictData.ReadCondition N b b' := fun x hx => by
        rw [algebraMapInProof_147 x]; congr 1; exact (γ.commutes ⟨x, hx⟩).symm
      have hl' : ∀ j, l j b' = l j b := fun j => (hValuationIff j b b' hs).symm
      show (Finset.univ.sup fun j => b'.1 ((∑ i, a i • e₀ i) j) / l j b') =
        Finset.univ.sup fun j => b.1 ((∑ i, γ (a i) • e₀ i) j) / l j b
      have hOfReal : ∀ x, b'.1 x = b.1 (γ x) := algebraMapInProof_147
      simp only [hInfinitePlaceEqLog, hOfReal, hl']
    · obtain ⟨a, ha, hab⟩ := mvPolynomialInProof_114.inductionOnEmptyMem_2 hM.both Finset.univ (fun j b => logLeNatAbs (l j b) = 0)
        fun j _ => (hl j).2.2
      refine ⟨a, ha, fun b hb => ?_⟩
      have h1 : ∀ j, l j b = 1 := fun j =>
        mvPolynomialInProof_114.xEqY_22 (hAlgebraMapNeZero j b) one_ne_zero ((hab b hb j (Finset.mem_univ j)).trans valueEqZero_15.symm)
      exact mvPolynomialInProof_114.univGt_12 σ b.1 (fun j => l j b) (fun _ => 1) (fun j => hAlgebraMapNeZero j b) fun j => by simp [h1]
  refine ⟨gam_3, ?_⟩
  have hli : LinearIndependent Ω e₀ := by
    have h : e₀ = fun i => Pi.basisFun Ω J (σ i) := by funext i; simp [e₀]
    rw [h]; exact (Pi.basisFun Ω J).linearIndependent.comp _ σ.injective
  obtain ⟨-, hdegImpl, -⟩ := hD.basis (wittVector_3 l) _ e₀ (by rw [hSubmoduleEqTop]; exact gam_3) hli
  rw [hSubmoduleEqTop] at hdegImpl
  have hvol : ∀ b : FieldPointAbsoluteValueStrictData L t, logLeNatAbs (integralIdentity Ω (wittVector_3 l b) e₀) = -∑ j, logLeNatAbs (l j b) := by
    intro b
    have appendInProof_8 := mvPolynomialInProof_114.univGt_12 σ b.1 (fun j => l j b) (fun j => c j b) (fun j => hAlgebraMapNeZero j b)
      fun j => hcb j b
    have h := (hB.2.norm Ω (J → Ω) (J → Ω) b.1).integralIdentityEqProd _ _ _
      (Matrix.diagonal fun i => (c (σ i) b)⁻¹) appendInProof_8
    have he : (fun i => ∑ k, Matrix.diagonal (fun i => (c (σ i) b)⁻¹) i k •
        (fun j => c j b) (σ k) • Pi.single (σ k) (1 : Ω)) = e₀ := by
      funext i
      simp [Matrix.diagonal_apply, smul_smul, inv_mul_cancel₀ (hc0 _ b), e₀]
    rw [he] at h
    have h' : integralIdentity Ω (wittVector_3 l b) e₀ = b.1 (Matrix.diagonal fun i => (c (σ i) b)⁻¹).det := h
    rw [h', Matrix.det_diagonal, map_prod, prodEqSum _ _ fun i _ => by
      rw [map_inv₀, hcb]; exact inv_ne_zero (hAlgebraMapNeZero _ b)]
    simp only [map_inv₀, hcb, logInvEq, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp σ (fun j => logLeNatAbs (l j b))]
  have hfunImpl : (fun b => logLeNatAbs (integralIdentity Ω (wittVector_3 l b) e₀)) = (-1 : ℝ) • ∑ j, fun b => logLeNatAbs (l j b) := by
    funext b; simp [hvol b, Finset.sum_apply]
  obtain ⟨hs, hsum⟩ := hM.vInProof.mprInProof hM.both Finset.univ (fun j b => logLeNatAbs (l j b)) fun j _ => (hl j).2
  rw [hdegImpl, hfunImpl, hM.vInProof.smul _ _ hs, hsum]
  ring

end Arithmetic.Parshin.LatticeChernInequality
