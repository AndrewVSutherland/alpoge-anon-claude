import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms

open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

private theorem ringHomEqC (C : MvPolynomialPolynomialConstBallData R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk cardLeDistBound f =>
    simp only [MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem hahnSeriesCoeffSumEq_3 {R' : Type} [CommRing R'] (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (b : Fin (2 * g) → R) :
    (C.instMulIdentityCard b).map ρ = (C.map ρ).instMulIdentityCard (ρ ∘ b) := by
  ext n
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, MvPolynomialPolynomialConstBallData.map, HahnSeries.coeff_sum]

private theorem arithmeticGenusEq_9 {R' : Type} [CommRing R'] (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (h : ℕ) :
    (C.map ρ).existsMvPolynomialAeval_2 h = ρ (C.existsMvPolynomialAeval_2 h) := rfl

private theorem matrixNthIdentity_2 {R' : Type} [CommRing R'] (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R')
    (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (hΦ : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) (S : Finset ℕ) :
    (C.map ρ).matrixNth Φ' S = ρ (C.matrixNth Φ S) := by
  unfold MvPolynomialPolynomialConstBallData.matrixNth
  rw [RingHom.map_det]
  congr 1
  ext a c
  simp [MvPolynomialPolynomialConstBallData.map, hΦ]

private theorem coeffIdentity_156 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (j i : ℕ) (hi : i ∉ C.cardLeDistBound) :
    (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  by_cases hj : j ∈ C.cardLeDistBound
  · have hij : i ≠ j := fun h => hi (h ▸ hj)
    simp [hC.zero j hj, hij]
  · exact hC.mvPolynomialEqCoeff j hj i hi

private theorem coeffEqSum_3 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (b : Fin (2 * g) → R) (i : ℕ)
    (hi : i ∉ C.cardLeDistBound) :
    (C.instMulIdentityCard b).coeff (-(i : ℤ)) = (if i = 2 * g then 1 else 0) + ∑ h : Fin (2 * g), b h * if i = h.1 then 1 else 0 := by
  simp only [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul,
    coeffIdentity_156 C hC _ i hi]

private theorem iNotMem_4 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (i : ℕ) (hi : 2 * g ≤ i) : i ∉ C.cardLeDistBound :=
  fun h => absurd (hC.range i h).2 (not_lt.mpr hi)

private theorem coeffCondition_8 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (b : Fin (2 * g) → R) : CoeffCondition_2 (2 * g) (C.instMulIdentityCard b) := by
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeffEqSum_3 C hC b _ (iNotMem_4 C hC _ le_rfl)]
    rw [Finset.sum_eq_zero (fun h _ => by simp [show 2 * g ≠ h.1 by omega]), add_zero]
    simp
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
    have hi : 2 * g < i := by omega
    rw [coeffEqSum_3 C hC b _ (iNotMem_4 C hC _ hi.le),
      Finset.sum_eq_zero (fun h _ => by simp [show i ≠ h.1 by omega]), add_zero]
    simp [show i ≠ 2 * g by omega]

private theorem coeffIdentity_302 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (b : Fin (2 * g) → R) (h : Fin (2 * g))
    (hh : h.1 ∉ C.cardLeDistBound) : (C.instMulIdentityCard b).coeff (-(h.1 : ℤ)) = b h := by
  rw [coeffEqSum_3 C hC b _ hh]
  simp [show h.1 ≠ 2 * g by omega, Fin.val_inj]

private theorem isUnitInProof_16 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit ?_ hs
  exact Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) (by
    calc 2 * g ≤ 4 * g + 2 := by omega
      _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _))

private theorem subMemI_2 (rootIff : NormedAddCommGroupInnerProduct_4) (extensionsInProof_2 : IsUnitSmallCondition) (C C₁ C₂ : MvPolynomialPolynomialConstBallData R g)
    (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) (b β : Fin (2 * g) → R)
    (h₁ : C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C₁) (h₂ : C₁.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound β C₂) (I : Ideal R) (hβ : ∀ h, β h ∈ I) :
    ∃ b', C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b' C₂ ∧ ∀ h, b' h - b h ∈ I := by
  obtain ⟨hb0Impl, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩ := h₁
  obtain ⟨filterInProof_54, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩ := h₂
  have hΨ : CoeffCondition_4 1 (Φ₁.trans Φ₂) := by
    simpa using (((rootIff.genusInProof_2 R).2 1).2 Φ₁ hΦ₁).2.1 1 Φ₂ hΦ₂
  have hiso : C.ring.map ((Φ₁.trans Φ₂ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : R⸨X⸩ →ₐ[R] R⸨X⸩) = C₂.ring := by
    rw [← hr₂, ← hr₁, Subalgebra.map_map]
    rfl
  have hMulEqSingle : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((extensionsInProof_2 R g C hg hs hC).1 C.cardLeDistBound b C₁ ⟨hb0Impl, hC₁, hg₁, Φ₁, ⟨hΦ₁, hr₁⟩, hf₁⟩).1
  have hMulEqSingle_2 : C₂.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 :=
    ((extensionsInProof_2 R g C₁ hg hs hC₁).1 C.cardLeDistBound β C₂ ⟨filterInProof_54, hC₂, hg₂, Φ₂, ⟨hΦ₂, hr₂⟩, hf₂⟩).1
  obtain ⟨b', hb', hHbExtensions⟩ := (extensionsInProof_2 R g C hg hs hC).2 C₂ (Φ₁.trans Φ₂) hC₂ ⟨hΨ, hiso⟩ hMulEqSingle_2
  rw [hg₂] at hb'
  refine ⟨b', hb', fun h => ?_⟩
  by_cases hh : h.1 ∈ C.cardLeDistBound
  · rw [hb'.1 h hh, hb0Impl h hh, sub_zero]
    exact I.zero_mem
  have key : C₁.instMulIdentityCard β = Φ₁ (C.instMulIdentityCard b') := by
    apply Φ₂.injective
    rw [hf₂, ← hHbExtensions]
    rfl
  have hdiff : C.instMulIdentityCard b' - C.instMulIdentityCard b = ∑ h', β h' • Φ₁.symm (C₁.f h') := by
    apply Φ₁.injective
    rw [map_sub, ← key, map_sum, MvPolynomialPolynomialConstBallData.instMulIdentityCard, hMulEqSingle, ← hf₁]
    simp only [mapMulAlgEquivEq, AlgEquiv.apply_symm_apply]
    abel
  have hcoeff := congrArg (fun y : R⸨X⸩ => y.coeff (-(h.1 : ℤ))) hdiff
  simp only [HahnSeries.coeff_sub, coeffIdentity_302 C hC _ h hh, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul] at hcoeff
  rw [hcoeff]
  exact I.sum_mem fun h' _ => I.mul_mem_right _ (hβ h')

private theorem cellsRootIff_2 (rootIff : NormedAddCommGroupInnerProduct_4) (extensionsInProof_2 : IsUnitSmallCondition) {R' : Type} [CommRing R']
    (C C₁ : MvPolynomialPolynomialConstBallData R g) (hg : 0 < g) (hs : IsUnit (small g : R)) (hC : C.IsAdmissibleImpl) (b : Fin (2 * g) → R)
    (h₁ : C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C₁) (hjacImpl : IsUnit C₁.arithmeticEqMvPolynomial) (ρ : R →+* R')
    (hConeMemRange : ∀ h < 2 * g, h ∉ C.cardLeDistBound → ρ (C₁.existsMvPolynomialAeval_2 h) = 0) :
    (C.map ρ).SmoothMatrixMembershipCondition C.cardLeDistBound (ρ ∘ b) (C₁.map ρ) := by
  have hl := (extensionsInProof_2 R g C hg hs hC).1 C.cardLeDistBound b C₁ h₁
  refine ⟨hl.2.2 R' ρ, ⟨?_, fun h hh hMatrixBound => ?_⟩, ?_⟩
  · change (C₁.f (2 * g)).map ρ = _
    rw [hl.1]
    ext n
    simp [HahnSeries.coeff_single]
  · change (C₁.map ρ).existsMvPolynomialAeval_2 h = 0
    rw [arithmeticGenusEq_9]
    exact hConeMemRange h hh (h₁.2.2.1 ▸ hMatrixBound)
  · rw [((rootIff.genusInProof R g C₁ h₁.2.1).2.2.2.2.2.1 R' ρ).2.1]
    exact hjacImpl.map ρ

private theorem singleIdentity_103 {R' : Type} [CommRing R'] (ρ : R →+* R') (a : ℤ) :
    (single a (1 : R)).map ρ = single a (1 : R') := by
  ext n
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem residueEqD (rootIff : NormedAddCommGroupInnerProduct_4) (extensionsInProof_2 : IsUnitSmallCondition) {O : Type} [CommRing O]
    [IsLocalRing O] (C : MvPolynomialPolynomialConstBallData O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.IsAdmissibleImpl)
    (b : Fin (2 * g) → O) (hb : ∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) (D : MvPolynomialPolynomialConstBallData (ResidueField O) g)
    (hD : (C.map (residue O)).IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound (residue O ∘ b) D) :
    ∃ C₁, C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C₁ ∧ C₁.map (residue O) = D := by
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have hFinrankEqBy_2 : (C.map (residue O)).IsAdmissibleImpl :=
    ((rootIff.genusInProof O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  have hcell : CardCondition_8 g C.cardLeDistBound := ⟨hC.card, hC.range⟩
  obtain ⟨Φ, ⟨coeffInProof_58, hSingleIdentity⟩, -⟩ := rootIff.root O (2 * g) (C.instMulIdentityCard b) (by omega) (isUnitInProof_16 hg hs)
    (coeffCondition_8 C hC b)
  obtain ⟨Φ', hExtra_3, hGenus⟩ := (((rootIff.genusInProof_2 O).2 1).2 Φ coeffInProof_58).2.2.1 (ResidueField O) (residue O)
  rw [map_one] at hExtra_3
  obtain ⟨-, hDv, hCastSuccIdentity, Ψ, hΨ, hahnSeries_9⟩ := hD
  have hResidueEqSingle : Φ' ((C.map (residue O)).instMulIdentityCard (residue O ∘ b)) = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← hahnSeriesCoeffSumEq_3, hGenus, hSingleIdentity, singleIdentity_103]
  have hSeq_4 : Φ' = Ψ := by
    obtain ⟨Θ, -, hΘ⟩ := rootIff.root (ResidueField O) (2 * g) ((C.map (residue O)).instMulIdentityCard (residue O ∘ b))
      (by omega) (isUnitInProof_16 hg hsk) (coeffCondition_8 _ hFinrankEqBy_2 _)
    rw [hΘ Φ' ⟨hExtra_3, hResidueEqSingle⟩, hΘ Ψ ⟨hΨ.1, hahnSeries_9⟩]
  have hk : IsUnit ((C.map (residue O)).matrixNth Ψ C.cardLeDistBound) :=
    (rootIff.move (ResidueField O) g (C.map (residue O)) 1 Ψ C.cardLeDistBound hFinrankEqBy_2 hΨ.1 hcell).mpr ⟨D, hDv, hCastSuccIdentity, hΨ⟩
  rw [← hSeq_4, matrixNthIdentity_2 C (residue O) Φ Φ' hGenus] at hk
  have hunit : IsUnit (C.matrixNth Φ C.cardLeDistBound) := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp hk.ne_zero
  obtain ⟨C₁, hIsAdmissibleIdentity_4, hRootIffMove, hIso⟩ := (rootIff.move O g C 1 Φ C.cardLeDistBound hC coeffInProof_58 hcell).mp hunit
  have hstr : C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C₁ := ⟨hb, hIsAdmissibleIdentity_4, hRootIffMove, Φ, hIso, hSingleIdentity⟩
  refine ⟨C₁, hstr, ?_⟩
  have hmapImpl := ((extensionsInProof_2 O g C hg hs hC).1 C.cardLeDistBound b C₁ hstr).2.2 (ResidueField O) (residue O)
  exact ((extensionsInProof_2 (ResidueField O) g (C.map (residue O)) hg hsk hFinrankEqBy_2).1 C.cardLeDistBound (residue O ∘ b) D
    ⟨fun h hh => by simp [hb h hh], hDv, hCastSuccIdentity, Ψ, hΨ, hahnSeries_9⟩).2.1 _ hmapImpl

private theorem xLeEval (rootIff : NormedAddCommGroupInnerProduct_4) (extensionsInProof_2 : IsUnitSmallCondition) (polynomialIdentity_7 : FiniteDimensionalCharZeroCondition) {O : Type}
    [CommRing O] [IsLocalRing O] (C C₁ : MvPolynomialPolynomialConstBallData O g) (hg : 0 < g) (hs : IsUnit (small g : O)) (hC : C.IsAdmissibleImpl)
    (b : Fin (2 * g) → O) (h₁ : C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b C₁) (hjacImpl : IsUnit C₁.arithmeticEqMvPolynomial) (n : ℕ)
    (hConeMemRange : ∀ h < 2 * g, h ∉ C.cardLeDistBound → C₁.existsMvPolynomialAeval_2 h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ b' C₂, C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound b' C₂ ∧ IsUnit C₂.arithmeticEqMvPolynomial ∧
      (∀ h < 2 * g, h ∉ C.cardLeDistBound → C₂.existsMvPolynomialAeval_2 h ∈ maximalIdeal O ^ (n + 2)) ∧
      ∀ h, b' h - b h ∈ maximalIdeal O ^ (n + 1) := by
  have hIsAdmissibleIdentity_4 : C₁.IsAdmissibleImpl := h₁.2.1
  have hOrderDistinct : C₁.cardLeDistBound = C.cardLeDistBound := h₁.2.2.1
  have hf : C₁.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 := ((extensionsInProof_2 O g C hg hs hC).1 C.cardLeDistBound b C₁ h₁).1
  set I := maximalIdeal O ^ (n + 1) with hI
  have hIj : I ≤ Ideal.jacobson ⊥ := by
    rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    exact Ideal.pow_le_self (by omega)
  let M : Matrix {h : Fin (2 * g) // h.1 ∉ C₁.cardLeDistBound} {h : Fin (2 * g) // h.1 ∉ C₁.cardLeDistBound} O :=
    Matrix.of fun h h' => C₁.conjIdentity C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
      LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h.1)))
  have hM : IsUnit M.det := hjacImpl
  let e : {h : Fin (2 * g) // h.1 ∉ C₁.cardLeDistBound} → O := fun h => -((2 * g : ℕ) : O) * C₁.existsMvPolynomialAeval_2 h.1
  have he : ∀ h, e h ∈ I := fun h => I.mul_mem_left _ (hConeMemRange h.1.1 h.1.2 (hOrderDistinct ▸ h.2))
  let β' := Matrix.mulVec M⁻¹ e
  have hMatrixIdentity_224 : Matrix.mulVec M β' = e := by
    simp only [β', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
  let β : Fin (2 * g) → O := fun h => if hh : h.1 ∉ C₁.cardLeDistBound then β' ⟨h, hh⟩ else 0
  have hWeightNotMem : ∀ h, β h ∈ I := by
    intro h
    by_cases hh : h.1 ∉ C₁.cardLeDistBound
    · simp only [β, hh, β', Matrix.mulVec, dotProduct]
      exact I.sum_mem fun j _ => I.mul_mem_left _ (he j)
    · simp only [β, hh, ↓reduceDIte]
      exact I.zero_mem
  have hSeq_2 : ∀ h : Fin (2 * g), h.1 ∈ C₁.cardLeDistBound → β h = 0 := by
    intro h hh
    simp [β, hh]
  obtain ⟨C₂, hS, hcong, hnew⟩ := polynomialIdentity_7 O g C₁ I β hg hs hIsAdmissibleIdentity_4 hf hIj hWeightNotMem hSeq_2
  have hSeq_3 : C₂.cardLeDistBound = C₁.cardLeDistBound := hS.2.2.1
  have hIsAdmissibleIdentity_5 : C₂.IsAdmissibleImpl := hS.2.1
  obtain ⟨b', hb', hdiff⟩ := subMemI_2 rootIff extensionsInProof_2 C C₁ C₂ hg hs hC b β h₁ (hOrderDistinct ▸ hS) I hWeightNotMem
  refine ⟨b', C₂, hb', ?_, ?_, hdiff⟩
  · have hmapImpl : C₂.map (residue O) = C₁.map (residue O) := by
      unfold MvPolynomialPolynomialConstBallData.map
      congr 1
      funext j
      ext w
      simp only [HahnSeries.map_coeff]
      rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
      have := hcong j (w + j)
      simp only [MvPolynomialPolynomialConstBallData.c, add_sub_cancel_right] at this
      exact Ideal.pow_le_self (by omega) this
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit,
      ← ((rootIff.genusInProof O g C₂ hIsAdmissibleIdentity_5).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1, hmapImpl,
      ((rootIff.genusInProof O g C₁ hIsAdmissibleIdentity_4).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1,
      IsLocalRing.residue_ne_zero_iff_isUnit]
    exact hjacImpl
  · intro h hh hMatrixBound
    have hSeq_5 : h ∉ C₁.cardLeDistBound := hOrderDistinct ▸ hMatrixBound
    have key := hnew h hh
    have hsum : ∑ h' : Fin (2 * g), β h' * C₁.conjIdentity C₁.top (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1 *
        LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = e ⟨⟨h, hh⟩, hSeq_5⟩ := by
      rw [← Fintype.sum_subtype_add_sum_subtype (fun h' : Fin (2 * g) => h'.1 ∉ C₁.cardLeDistBound)]
      have h0 : ∑ h' : {h' : Fin (2 * g) // ¬ h'.1 ∉ C₁.cardLeDistBound}, β h'.1 * C₁.conjIdentity C₁.top
          (single (2 * g + 1 : ℤ) 1 * C₁.f h'.1.1 * LaurentSeries.derivative O (C₁.f (C₁.top + 2 * g - h))) = 0 :=
        Finset.sum_eq_zero fun h' _ => by rw [hSeq_2 h'.1 (not_not.mp h'.2), zero_mul]
      rw [h0, add_zero, ← hMatrixIdentity_224]
      simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
      refine Finset.sum_congr rfl fun h' _ => ?_
      simp only [β, h'.2, not_false_eq_true, ↓reduceDIte, Subtype.coe_eta]
      rw [mul_comm]
    rw [hsum] at key
    have h2 : ((2 * g : ℕ) : O) * C₂.existsMvPolynomialAeval_2 h ∈ I ^ 2 := by
      have : ((2 * g : ℕ) : O) * C₂.existsMvPolynomialAeval_2 h =
          ((2 * g : ℕ) : O) * (C₂.existsMvPolynomialAeval_2 h - C₁.existsMvPolynomialAeval_2 h) - e ⟨⟨h, hh⟩, hSeq_5⟩ := by
        simp only [e]; ring
      rw [this]; exact key
    obtain ⟨u, hu⟩ := isUnitInProof_16 hg hs
    have h3 : C₂.existsMvPolynomialAeval_2 h ∈ I ^ 2 := by
      have := (I ^ 2).mul_mem_left (↑u⁻¹ : O) h2
      rwa [← hu, ← mul_assoc, Units.inv_mul, one_mul] at this
    rw [hI, ← pow_mul] at h3
    exact Ideal.pow_le_pow_right (by omega) h3

private theorem valuedLeMultiplicative {O : Type} [CommRing O] [IsLocalRing O] [IsAdicComplete (maximalIdeal O) O] {ι : Type}
    (b : ℕ → ι → O) (hb : ∀ n h, b (n + 1) h - b n h ∈ maximalIdeal O ^ (n + 1)) :
    ∃ L : ι → O, ∀ n h, b n h - L h ∈ maximalIdeal O ^ n := by
  have auxInProof : ∀ h {m n : ℕ}, m ≤ n → b m h - b n h ∈ maximalIdeal O ^ m := by
    intro h m n hmn
    induction n, hmn using Nat.le_induction with
    | base => simp
    | succ n hmn ih =>
      have := (maximalIdeal O ^ m).sub_mem ih (Ideal.pow_le_pow_right (by omega) (hb n h))
      convert this using 1
      abel
  have hL : ∀ h, ∃ L : O, ∀ n, b n h - L ∈ maximalIdeal O ^ n := by
    intro h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := maximalIdeal O) inferInstance (f := fun n => b n h)
      (fun hmn => by rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]; exact auxInProof h hmn)
    exact ⟨L, fun n => by have := hL n; rwa [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at this⟩
  choose L hL using hL
  exact ⟨L, fun n h => hL h n⟩

private theorem mvPolynomialEqIdeal_3 {σ : Type} (I : Ideal R) (x : σ → R) (p : MvPolynomial σ R) :
    MvPolynomial.eval₂ (Ideal.Quotient.mk I) (Ideal.Quotient.mk I ∘ x) p =
      Ideal.Quotient.mk I (MvPolynomial.eval x p) := by
  rw [MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, RingHom.comp_id]

private theorem mvPolynomialMemI_2 {σ : Type} (I : Ideal R) (x y : σ → R) (hxy : ∀ i, x i - y i ∈ I)
    (p : MvPolynomial σ R) : MvPolynomial.eval x p - MvPolynomial.eval y p ∈ I := by
  rw [← Ideal.Quotient.eq, ← mvPolynomialEqIdeal_3, ← mvPolynomialEqIdeal_3]
  congr 1
  funext i
  exact Ideal.Quotient.eq.mpr (hxy i)

theorem rootIffPolynomialIdentity : ArithmeticGenusCondition_25 := by
  intro rootIff extensionsInProof_2 extensionsInProof_8 polynomialIdentity_7 normalForm O _ _ _ g C hg hs hC hexact
  set m := maximalIdeal O with hm
  have hsk : IsUnit (small g : ResidueField O) := by simpa using hs.map (residue O)
  have hFinrankEqBy_2 : (C.map (residue O)).IsAdmissibleImpl :=
    ((rootIff.genusInProof O g C hC).2.2.2.2.2.1 (ResidueField O) (residue O)).1
  obtain ⟨-, ⟨b₀, D, ⟨hD, hDn, hDj⟩, -⟩, -⟩ := normalForm (ResidueField O) g (C.map (residue O)) hg hsk hFinrankEqBy_2 hexact
  choose lift hlift using IsLocalRing.residue_surjective (R := O)
  let b : Fin (2 * g) → O := fun h => if h.1 ∈ C.cardLeDistBound then 0 else lift (b₀ h)
  have hb : ∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0 := fun h hh => by simp [b, hh]
  have hbrImpl : residue O ∘ b = b₀ := by
    funext h
    by_cases hh : h.1 ∈ C.cardLeDistBound
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, map_zero]
      exact (hD.1 h hh).symm
    · simp only [Function.comp_apply, b, hh, ↓reduceIte, hlift]
  rw [← hbrImpl] at hD
  obtain ⟨C₁, hC₁, hAddEqBy_50⟩ := residueEqD rootIff extensionsInProof_2 C hg hs hC b hb D hD
  have hIsUnitEqBy_26 : IsUnit C₁.arithmeticEqMvPolynomial := by
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := ((rootIff.genusInProof O g C₁ hC₁.2.1).2.2.2.2.2.1 (ResidueField O) (residue O)).2.1
    rw [← this, hAddEqBy_50]
    exact hDj.ne_zero
  have hPowEqBy_752 : ∀ h < 2 * g, h ∉ C.cardLeDistBound → C₁.existsMvPolynomialAeval_2 h ∈ m ^ (0 + 1) := by
    intro h hh hMatrixBound
    rw [zero_add, pow_one, hm, ← IsLocalRing.residue_eq_zero_iff, ← arithmeticGenusEq_9, hAddEqBy_50]
    exact hDn.2 h hh (hD.2.2.1 ▸ hMatrixBound)
  let ValuationCondition : ℕ → (Fin (2 * g) → O) × MvPolynomialPolynomialConstBallData O g → Prop := fun n p =>
    C.IsAdmissibleSubsemiringDepCondition_2 C.cardLeDistBound p.1 p.2 ∧ IsUnit p.2.arithmeticEqMvPolynomial ∧ ∀ h < 2 * g, h ∉ C.cardLeDistBound → p.2.existsMvPolynomialAeval_2 h ∈ m ^ (n + 1)
  have step : ∀ n p, ValuationCondition n p → ∃ q, ValuationCondition (n + 1) q ∧ ∀ h, q.1 h - p.1 h ∈ m ^ (n + 1) := by
    rintro n ⟨b', C'⟩ ⟨h₁, hj, he⟩
    obtain ⟨b'', C'', h₂, hj₂, he₂, hd⟩ := xLeEval rootIff extensionsInProof_2 polynomialIdentity_7 C C' hg hs hC b' h₁ hj n he
    exact ⟨(b'', C''), ⟨h₂, hj₂, he₂⟩, hd⟩
  choose next hnext hdiff using step
  let seq : (n : ℕ) → {p // ValuationCondition n p} := fun n =>
    Nat.rec ⟨(b, C₁), hC₁, hIsUnitEqBy_26, hPowEqBy_752⟩ (fun n p => ⟨next n p.1 p.2, hnext n p.1 p.2⟩) n
  have hseq : ∀ n h, (seq (n + 1)).1.1 h - (seq n).1.1 h ∈ m ^ (n + 1) :=
    fun n h => hdiff n (seq n).1 (seq n).2 h
  obtain ⟨L, hL⟩ := valuedLeMultiplicative (fun n => (seq n).1.1) hseq
  obtain ⟨P, μ, hrep⟩ := extensionsInProof_8 O g C C.cardLeDistBound hg hs hC
  have hmodImpl : ∀ n, IsUnit (MvPolynomial.eval (seq n).1.1 μ) ∧
      ∀ i, MvPolynomial.eval (seq n).1.1 (P i) ∈ m ^ (n + 1) := by
    intro n
    obtain ⟨hS, hU, hE⟩ := (seq n).2
    have hle : m ^ (n + 1) ≤ m := Ideal.pow_le_self (by omega)
    have hNeInProof : m ^ (n + 1) ≠ ⊤ := fun htop => (maximalIdeal.isMaximal O).ne_top (top_le_iff.mp (htop ▸ hle))
    have : Nontrivial (O ⧸ m ^ (n + 1)) := Ideal.Quotient.nontrivial_iff.mpr hNeInProof
    have aevalElim_16 := cellsRootIff_2 rootIff extensionsInProof_2 C (seq n).1.2 hg hs hC (seq n).1.1 hS hU
      (Ideal.Quotient.mk (m ^ (n + 1))) (fun h hh hMatrixBound => Ideal.Quotient.eq_zero_iff_mem.mpr (hE h hh hMatrixBound))
    obtain ⟨hunit, hzeroImpl⟩ := (hrep (O ⧸ m ^ (n + 1)) (Ideal.Quotient.mk (m ^ (n + 1)))
      (Ideal.Quotient.mk (m ^ (n + 1)) ∘ (seq n).1.1)).mp ⟨_, aevalElim_16⟩
    simp only [mvPolynomialEqIdeal_3] at hunit hzeroImpl
    refine ⟨?_, fun i => Ideal.Quotient.eq_zero_iff_mem.mp (hzeroImpl i)⟩
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    have := (hunit.map (Ideal.Quotient.factor hle)).ne_zero
    rwa [Ideal.Quotient.factor_mk] at this
  have hIsUnitEqBy_35 : IsUnit (MvPolynomial.eval L μ) := by
    have h1 := mvPolynomialMemI_2 m (seq 1).1.1 L (fun h => by have := hL 1 h; rwa [pow_one] at this) μ
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit]
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero] at h1
    rw [← h1, IsLocalRing.residue_ne_zero_iff_isUnit]
    exact (hmodImpl 1).1
  have hMvPolynomialIdentity_123 : ∀ i, MvPolynomial.eval L (P i) = 0 := by
    intro i
    apply IsHausdorff.haus (I := m) inferInstance
    intro n
    rw [SModEq.sub_mem, sub_zero, smul_eq_mul, Ideal.mul_top]
    have h1 := mvPolynomialMemI_2 (m ^ n) ((seq n).1.1) L (hL n) (P i)
    have h2 := Ideal.pow_le_pow_right (I := m) (Nat.le_succ n) ((hmodImpl n).2 i)
    have h3 := (m ^ n).sub_mem h2 h1
    rwa [sub_sub_cancel] at h3
  obtain ⟨C', hC'⟩ := (hrep O (RingHom.id O) L).mpr ⟨hIsUnitEqBy_35, hMvPolynomialIdentity_123⟩
  rw [ringHomEqC] at hC'
  exact ⟨L, C', hC'⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
