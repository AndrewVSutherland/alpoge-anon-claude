import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open HahnSeries (single)

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem arithmeticGenusEq_2 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [MvPolynomialPolynomialConstBallData.map]
  congr 1

private theorem hahnSeriesIdentity_2 (n : ℤ) (ρ : R →+* R') : (single n (1 : R)).map ρ = single n 1 := by
  ext m
  simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
  split_ifs <;> simp

private theorem coeffIdentity_224 (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) (n : ℤ) :
    (C.instMulIdentityCard b).coeff n = (C.f a).coeff n + ∑ h, b h * (C.f h).coeff n := by
  simp [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_sum, HahnSeries.coeff_smul]

private theorem hahnSeriesCoeffSumEq (C : MvPolynomialPolynomialConstBallData R g) {a : ℕ} (b : Fin a → R) (ρ : R →+* R') :
    (C.map ρ).instMulIdentityCard (ρ ∘ b) = (C.instMulIdentityCard b).map ρ := by
  ext n
  simp [coeffIdentity_224, MvPolynomialPolynomialConstBallData.map, map_sum]

private theorem matrixNthIdentity (C : MvPolynomialPolynomialConstBallData R g) (Φ : R⸨X⸩ → R⸨X⸩) (Φ' : R'⸨X⸩ → R'⸨X⸩) (ρ : R →+* R')
    (S : Finset ℕ) (h : ∀ y, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).matrixNth Φ' S = ρ (C.matrixNth Φ S) := by
  simp only [MvPolynomialPolynomialConstBallData.matrixNth, RingHom.map_det]
  congr 1
  ext a b
  simp [MvPolynomialPolynomialConstBallData.map, h]

private theorem wittVector_97 (C : MvPolynomialPolynomialConstBallData R g) (ρ : R →+* R') (h : ℕ) : (C.map ρ).existsMvPolynomialAeval_2 h = ρ (C.existsMvPolynomialAeval_2 h) := by
  simp [MvPolynomialPolynomialConstBallData.existsMvPolynomialAeval_2, MvPolynomialPolynomialConstBallData.map, MvPolynomialPolynomialConstBallData.top]

private theorem coeffCondition_8 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (hm : CoeffCondition_2 (2 * g) (C.f (2 * g)))
    (b : Fin (2 * g) → R) : CoeffCondition_2 (2 * g) (C.instMulIdentityCard b) := by
  have hz : ∀ (h : Fin (2 * g)) (n : ℤ), n ≤ -(2 * g : ℕ) → (C.f h).coeff n = 0 := by
    intro h n hn
    by_cases hh : h.1 ∈ C.cardLeDistBound
    · simp [hC.zero _ hh]
    · have hi : (-n).toNat ∉ C.cardLeDistBound := fun hi => by have := (hC.range _ hi).2; omega
      have e : n = -(((-n).toNat : ℕ) : ℤ) := by omega
      rw [e, hC.mvPolynomialEqCoeff h.1 hh _ hi]
      exact ite_eq_right_iff.mpr fun h' => absurd h'    (by omega)
  refine ⟨?_, fun n hn => ?_⟩
  · rw [coeffIdentity_224, hm.1, Finset.sum_eq_zero fun h _ => by rw [hz h _ le_rfl, mul_zero], add_zero]
  · rw [coeffIdentity_224, hm.2 n hn, Finset.sum_eq_zero fun h _ => by rw [hz h _ hn.le, mul_zero], add_zero]

private theorem isUnitInProof_16 (hg : 0 < g) (hs : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  refine isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial (by omega) ?_)) hs
  calc 2 * g ≤ 4 * g + 2 := by omega
    _ ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _

private theorem mulIffAdd_3 (p : ℕ → Prop) :
    (∀ i : Fin (4 * g), p i.1) ↔ (∀ h < 2 * g, p h) ∧ ∀ h < 2 * g, p (h + 2 * g) := by
  refine ⟨fun H => ⟨fun h hh => H ⟨h, by omega⟩, fun h hh => H ⟨h + 2 * g, by omega⟩⟩, fun H i => ?_⟩
  by_cases hi : i.1 < 2 * g
  · exact H.1 _ hi
  · have := H.2 (i.1 - 2 * g) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this

private theorem isUnitSmall_2 (hs : IsUnit (small g : R)) (ρ : R →+* R') : IsUnit (small g : R') := by
  simpa using hs.map ρ

private theorem coeffConditionIdentity_3 (hc : CoeffConditionAlgEquivCondition) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ) (ρ : R →+* R') :
    ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩, CoeffCondition_4 1 Φ' ∧ ∀ y, Φ' (y.map ρ) = (Φ y).map ρ := by
  obtain ⟨Φ', h1, h2⟩ := (((hc R).2 1).2 Φ hΦ).2.2.1 R' ρ
  exact ⟨Φ', by simpa using h1, h2⟩

theorem genusCardCondition : ArithmeticGenusCondition_35 := by
  intro hs hslImpl R _ g C S hg hsmImpl hC
  classical
  have hB := hs.genusInProof
  by_cases hS : CardCondition_8 g S
  swap
  · refine ⟨0, 0, fun R' _ _ ρ b => ⟨fun ⟨C', hC'⟩ => absurd ?_ hS, fun h => absurd h.1 (by simp)⟩⟩
    obtain ⟨-, hvImpl, hgSImpl, -⟩ := hC'.1
    rw [← hgSImpl]
    exact ⟨hvImpl.card, hvImpl.range⟩
  have hmonImpl : ∀ {T : Type} [CommRing T] (D : MvPolynomialPolynomialConstBallData T g), D.IsAdmissibleImpl → CoeffCondition_2 (2 * g) (D.f (2 * g)) :=
    fun D hD => (hB _ g D hD).2.1 _ le_rfl
  let A := MvPolynomial (Fin (2 * g)) R
  let ι : R →+* A := MvPolynomial.C
  let CA := C.map ι
  have hCA : CA.IsAdmissibleImpl := ((hB R g C hC).2.2.2.2.2.1 A ι).1
  let b' : Fin (2 * g) → A := fun h => if h.1 ∈ C.cardLeDistBound then 0 else MvPolynomial.X h
  obtain ⟨Φ, ⟨coeffInProof_58, hSingleIdentity⟩, -⟩ := hs.root A (2 * g) (CA.instMulIdentityCard b') (by omega)
    (isUnitInProof_16 hg (isUnitSmall_2 hsmImpl ι)) (coeffCondition_8 CA hCA (hmonImpl CA hCA) b')
  let m0 := CA.matrixNth Φ S
  let L := Localization.Away m0
  let κ : A →+* L := algebraMap A L
  let IsDomainHenselianLocalRingCondition := CA.map κ
  have extInProof_5 : IsDomainHenselianLocalRingCondition.IsAdmissibleImpl := ((hB A g CA hCA).2.2.2.2.2.1 L κ).1
  obtain ⟨hGenus_4, hGenus_7, hCoeffMemL_2⟩ := coeffConditionIdentity_3 hs.genusInProof_2 coeffInProof_58 κ
  have hLogLeL : IsUnit (IsDomainHenselianLocalRingCondition.matrixNth hGenus_4 S) := by
    rw [matrixNthIdentity CA Φ hGenus_4 κ S hCoeffMemL_2]
    exact IsLocalization.Away.algebraMap_isUnit m0
  obtain ⟨C', isAdmissibleInProof_14, hCInProof_11, hCellsGenus⟩ := (hs.move L g IsDomainHenselianLocalRingCondition 1 hGenus_4 S extInProof_5 hGenus_7 hS).1 hLogLeL
  have hstr : IsDomainHenselianLocalRingCondition.IsAdmissibleSubsemiringDepCondition_2 S (κ ∘ b') C' := by
    refine ⟨fun h hh => ?_, isAdmissibleInProof_14, hCInProof_11, hGenus_4, hCellsGenus, ?_⟩
    · have hh' : h.1 ∈ C.cardLeDistBound := hh
      simp [b', hh']
    · rw [hahnSeriesCoeffSumEq CA b' κ, hCoeffMemL_2, hSingleIdentity, hahnSeriesIdentity_2]
  have hSLImpl := (hslImpl L g IsDomainHenselianLocalRingCondition hg (isUnitSmall_2 hsmImpl (κ.comp ι)) extInProof_5).1 S _ C' hstr
  let num : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.1
  let den : L → A := fun z => (IsLocalization.surj (Submonoid.powers m0) z).choose.2
  have hnum : ∀ z, z * κ (den z) = κ (num z) := fun z =>
    (IsLocalization.surj (Submonoid.powers m0) z).choose_spec
  have hden : ∀ z, ∃ k : ℕ, den z = m0 ^ k := fun z => by
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp
      (IsLocalization.surj (Submonoid.powers m0) z).choose.2.2
    exact ⟨k, hk.symm⟩
  let Q : ℕ → A := fun n => if hn : n < 2 * g then (if n ∈ C.cardLeDistBound then MvPolynomial.X ⟨n, hn⟩ else 0)
    else if n - 2 * g ∉ S then num (C'.existsMvPolynomialAeval_2 (n - 2 * g)) else 0
  refine ⟨fun i => Q i.1, m0 * num C'.arithmeticEqMvPolynomial, fun R' _ _ ρ b => ?_⟩
  let castAddEqEval : A →+* R' := MvPolynomial.eval₂Hom ρ b
  have hMulEqMulLeMulOfNonnegRight_9 : C.map ρ = CA.map castAddEqEval := by
    rw [arithmeticGenusEq_2, MvPolynomial.eval₂Hom_comp_C]
  have logHeightLeFinrank : ∀ p : A, p.eval₂ ρ b = castAddEqEval p := fun p => rfl
  have hX : ∀ h, castAddEqEval (MvPolynomial.X h) = b h := fun h => MvPolynomial.eval₂_X ρ b h
  simp only [logHeightLeFinrank]
  have hP : (∀ i : Fin (4 * g), castAddEqEval (Q i.1) = 0) ↔ (∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) ∧
      ∀ h < 2 * g, h ∉ S → castAddEqEval (num (C'.existsMvPolynomialAeval_2 h)) = 0 := by
    rw [mulIffAdd_3 (g := g) (fun n => castAddEqEval (Q n) = 0)]
    refine and_congr ⟨fun H h hh => ?_, fun H h hh => ?_⟩ (forall₂_congr fun h hh => ?_)
    · simpa [Q, hX, h.2, hh] using H h.1 h.2
    · by_cases hg' : h ∈ C.cardLeDistBound
      · simpa [Q, hX, hh, hg'] using H ⟨h, hh⟩ hg'
      · simp [Q, hh, hg']
    · have hn : ¬ (h + 2 * g < 2 * g) := by omega
      by_cases hh' : h ∈ S <;> simp [Q, hn, hh']
  have hb' : (∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) → castAddEqEval ∘ b' = b := fun H => funext fun h => by
    by_cases hh : h.1 ∈ C.cardLeDistBound <;> simp [b', hX, hh, H]
  have key : ∀ ψ : L →+* R', ψ.comp κ = castAddEqEval → (∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0) →
      (C.map ρ).IsAdmissibleSubsemiringDepCondition_2 S b (C'.map ψ) := by
    intro ψ hψ H
    have h1 := hSLImpl.2.2 R' ψ
    have e1 : IsDomainHenselianLocalRingCondition.map ψ = C.map ρ := by
      rw [hMulEqMulLeMulOfNonnegRight_9, ← hψ]
      exact arithmeticGenusEq_2 CA κ ψ
    have e2 : ψ ∘ (κ ∘ b') = b := by
      rw [← Function.comp_assoc, ← RingHom.coe_comp, hψ, hb' H]
    rwa [e1, e2] at h1
  have lift : IsUnit (castAddEqEval m0) → ∃ ψ : L →+* R', ψ.comp κ = castAddEqEval := fun hu =>
    ⟨IsLocalization.Away.lift (S := L) m0 hu, IsLocalization.Away.lift_comp m0 hu⟩
  have hDenEqNum : ∀ ψ : L →+* R', ψ.comp κ = castAddEqEval → ∀ z, ψ z * castAddEqEval (den z) = castAddEqEval (num z) := by
    intro ψ hψ z
    have := congrArg ψ (hnum z)
    rwa [map_mul, ← RingHom.comp_apply, ← RingHom.comp_apply, hψ] at this
  have hIsUnitIdentity_16 : IsUnit (castAddEqEval m0) → ∀ z, IsUnit (castAddEqEval (den z)) := fun hu z => by
    obtain ⟨k, hk⟩ := hden z
    rw [hk, map_pow]
    exact hu.pow k
  have hjacImpl : ∀ ψ : L →+* R', (C'.map ψ).arithmeticEqMvPolynomial = ψ C'.arithmeticEqMvPolynomial := fun ψ =>
    ((hB L g C' isAdmissibleInProof_14).2.2.2.2.2.1 R' ψ).2.1
  have hOrderDistinct : ∀ (ψ : L →+* R') (h : ℕ), h ∉ (C'.map ψ).cardLeDistBound ↔ h ∉ S := fun ψ h => by
    change h ∉ C'.cardLeDistBound ↔ _
    rw [hCInProof_11]
  rw [map_mul, IsUnit.mul_iff, hP]
  constructor
  · rintro ⟨C'', aevalElim_16⟩
    have H : ∀ h : Fin (2 * g), h.1 ∈ C.cardLeDistBound → b h = 0 := aevalElim_16.1.1
    obtain ⟨-, hv'', hS'', hGt_14, hi'', hBaseChangeEqAdd⟩ := aevalElim_16.1
    obtain ⟨hPeriodicIdentity_4, hGenus_6, mvPowerSeriesConstantCoeff_4⟩ := coeffConditionIdentity_3 hs.genusInProof_2 coeffInProof_58 castAddEqEval
    have hfnImpl : (C.map ρ).instMulIdentityCard b = (CA.instMulIdentityCard b').map castAddEqEval := by
      rw [← hahnSeriesCoeffSumEq, hb' H, ← hMulEqMulLeMulOfNonnegRight_9]
    have hIsAdmissibleIdentity_6 : (C.map ρ).IsAdmissibleImpl := ((hB R g C hC).2.2.2.2.2.1 R' ρ).1
    have heq : hPeriodicIdentity_4 = hGt_14 := (hs.root R' (2 * g) ((C.map ρ).instMulIdentityCard b) (by omega)
      (isUnitInProof_16 hg (isUnitSmall_2 hsmImpl ρ)) (coeffCondition_8 _ hIsAdmissibleIdentity_6 (hmonImpl _ hIsAdmissibleIdentity_6) b)).unique
      ⟨hGenus_6, by rw [hfnImpl, mvPowerSeriesConstantCoeff_4, hSingleIdentity, hahnSeriesIdentity_2]⟩ ⟨hi''.1, hBaseChangeEqAdd⟩
    have hu : IsUnit (castAddEqEval m0) := by
      rw [← matrixNthIdentity CA Φ hPeriodicIdentity_4 castAddEqEval S mvPowerSeriesConstantCoeff_4, ← hMulEqMulLeMulOfNonnegRight_9, heq]
      exact (hs.move R' g (C.map ρ) 1 hGt_14 S hIsAdmissibleIdentity_6 hi''.1 hS).2 ⟨C'', hv'', hS'', hi''⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    have hC'' : C'' = C'.map ψ :=
      ((hslImpl R' g (C.map ρ) hg (isUnitSmall_2 hsmImpl ρ) hIsAdmissibleIdentity_6).1 S b _ (key ψ hψ H)).2.1 C'' aevalElim_16.1
    subst hC''
    obtain ⟨-, hN, hJImpl⟩ := aevalElim_16
    refine ⟨⟨hu, ?_⟩, H, fun h hh hS' => ?_⟩
    · rw [← hDenEqNum ψ hψ, ← hjacImpl]
      exact hJImpl.mul (hIsUnitIdentity_16 hu _)
    · have := hN.2 h hh ((hOrderDistinct ψ h).2 hS')
      change (C'.map ψ).existsMvPolynomialAeval_2 h = 0 at this
      rw [wittVector_97] at this
      rw [← hDenEqNum ψ hψ, this, zero_mul]
  · rintro ⟨⟨hu, hJImpl⟩, H, hE⟩
    obtain ⟨ψ, hψ⟩ := lift hu
    refine ⟨C'.map ψ, key ψ hψ H, ⟨?_, fun h hh hS' => ?_⟩, ?_⟩
    · change (C'.f (2 * g)).map ψ = _
      rw [hSLImpl.1, hahnSeriesIdentity_2]
    · change (C'.map ψ).existsMvPolynomialAeval_2 h = 0
      rw [wittVector_97]
      have := hE h hh ((hOrderDistinct ψ h).1 hS')
      rw [← hDenEqNum ψ hψ] at this
      exact (hIsUnitIdentity_16 hu _).mul_left_eq_zero.mp this
    · rw [hjacImpl]
      rw [← hDenEqNum ψ hψ] at hJImpl
      exact isUnit_of_mul_isUnit_left hJImpl

end Arithmetic.MilnorWood.GenusImpl.NormalForms
