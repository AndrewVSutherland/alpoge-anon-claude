import P.PointedCurveHeights.PointedCurveNormalForms.MvPolynomialValuation

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms.CardSdiffFilterNotTheory

open Arithmetic.MilnorWood.GenusImpl Arithmetic.MilnorWood.GenusImpl.NormalForms.OrderTopAddLeMulSingleEqZeroTheory

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem coeffConditionMemSubmodule {g : ℕ} (C : MvPolynomialPolynomialConstBallData K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoeffCondition_2 j y ∧ LowStepFtopData (algebraMap O K).range y)
    (Cb : MvPolynomialPolynomialConstBallData (ResidueField O) g) (sizesInProof_6 : Cb.IsAdmissibleImpl) (nthInProof : Cb.ValuationSubringMvPolynomial) (hEqInProof_62 : Cb.ring = mvPolynomialValuation C.ring)
    (j N : ℕ) (hj : j ∉ Cb.cardLeDistBound) (hAddLeN : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.cardLeDistBound, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.cardLeDistBound) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have hGLeLamIdentity := Finset.mem_range.1 hl.1
    refine coeffAlgebraMap C hg hy ?_ N hN ?_
    · rw [← hEqInProof_62]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := nthInProof l (n + l) (by omega)
      simpa [MvPolynomialPolynomialConstBallData.c] using this
  choose y hyA hyr minpolyInProof_4 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, sizesInProof_6.mvPolynomialEqCoeff l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have hdetImpl : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdetImpl
  let ballInProof : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have hcoefImpl : ∀ n, (∑ l, HahnSeries.C (M⁻¹ ballInProof l) * y l).coeff n = ∑ l, M⁻¹ ballInProof l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ ballInProof l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ ballInProof l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ ballInProof l)) * (y l).map (algebraMap O K) := by
      change toFunMapOne (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← algebraMapEqHahnSeries]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [hcoefImpl]
    exact Finset.sum_eq_zero fun l _ => by rw [minpolyInProof_4 l n hn, mul_zero]
  · intro i hi hiN
    have hiTImpl : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [hcoefImpl]
    have := congrFun (congrFun hinv ballInProof) ⟨i, hiTImpl⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [ballInProof]
    · have h' : ballInProof ≠ ⟨i, hiTImpl⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem nthEqI {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (hOneLeMul_4 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have hcountImpl : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (hOneLeMul_4 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(hOneLeMul_4 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [hcountImpl]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi hLtSuccIffIdentity_5 => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count hLtSuccIffIdentity_5⟩
  rw [← hcountImpl]; exact Nat.count_strict_mono hLtSuccIffIdentity_5 hi

private theorem yIdentity_81 {R : Type} [CommRing R] {g : ℕ} (D : MvPolynomialPolynomialConstBallData R g) (hD : D.IsAdmissibleImpl)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.cardLeDistBound, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.cardLeDistBound) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases hPowLeG_3 : l ∈ D.cardLeDistBound
    · rw [hD.zero l hPowLeG_3, smul_zero]
    · rw [hyc l hPowLeG_3, if_neg hl, zero_smul]

private theorem yMemSubmodule_14 {g : ℕ} {C : MvPolynomialPolynomialConstBallData K g} (hg : 0 < g) (hC : C.IsAdmissibleImpl)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.cardLeDistBound → ∃ a : Fin g, Nat.nth (· ∉ C.cardLeDistBound) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (hlowImpl : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.cardLeDistBound) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases hPowLeG_3 : l ∈ C.cardLeDistBound
    · rw [hC.zero l hPowLeG_3, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl hPowLeG_3
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [hlowImpl _ (by omega), zero_smul])

private theorem coeffIdentity_267 {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (hAddLeN : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (qIdentity : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases hGLeLamIdentity : l ≤ N
  · rw [qIdentity l hl hGLeLamIdentity]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem isAdmissibleEqAlgebraMap (hS : NormedAddCommGroupInnerProduct_4) {g : ℕ} (C : MvPolynomialPolynomialConstBallData K g) (hg : 0 < g) (hC : C.IsAdmissibleImpl)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, CoeffCondition_2 j y ∧ LowStepFtopData (algebraMap O K).range y)
    (Cb : MvPolynomialPolynomialConstBallData (ResidueField O) g) (sizesInProof_6 : Cb.IsAdmissibleImpl) (nthInProof : Cb.ValuationSubringMvPolynomial) (hEqInProof_62 : Cb.ring = mvPolynomialValuation C.ring) :
    ∃ C' : MvPolynomialPolynomialConstBallData K g, C'.IsAdmissibleImpl ∧ C'.cardLeDistBound = Cb.cardLeDistBound ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.cardLeDistBound with hSdef
  obtain ⟨hdSImpl, hCardRange, hCardRange_2⟩ := nthEqI S sizesInProof_6.card sizesInProof_6.range
  obtain ⟨hcSImpl, hcinj, hcsurj⟩ := nthEqI C.cardLeDistBound hC.card hC.range
  have hBijOnGt := (hS.genusInProof K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    coeffConditionMemSubmodule C hg hy Cb sizesInProof_6 nthInProof hEqInProof_62 _ _ (hdSImpl b).1 (by have := (hdSImpl b).2; omega) (by omega)
  choose e germInProof_15 heN qIdentity using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with hBallIdentity_2
  have hEcImpl : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    coeffIdentity_267 _ S (by have := (hdSImpl b).2; omega) (heN b) (qIdentity b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.cardLeDistBound) a)) with hV
  have hEV : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine yMemSubmodule_14 hg hC hBijOnGt hcsurj (germInProof_15 b) fun n hn => ?_
    simp only [hBallIdentity_2, HahnSeries.map_coeff, heN b n hn, map_zero]
  have hLinearIndependentEqBy_21 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [hEcImpl b _ (hdSImpl b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [hEcImpl b' _ (hdSImpl b).1, if_neg (fun h => hb' (hCardRange h).symm), mul_zero]
    · simp
  have hspanImpl : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le hEV ?_
    rw [finrank_span_eq_card hLinearIndependentEqBy_21]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.cardLeDistBound) a))
  have hunit : IsUnit (C.matrixNth (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv0Impl, hvImpl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply hv0Impl
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.cardLeDistBound) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [hspanImpl]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have filterInProof_54 : β = 0 := by
      funext b
      have h1 := congrFun hvImpl b
      simp only [Matrix.vecMul, dotProduct, MvPolynomialPolynomialConstBallData.matrixNth, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [hEcImpl b _ (hdSImpl b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [hEcImpl b' _ (hdSImpl b).1, if_neg (fun h => hb' (hCardRange h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, filterInProof_54]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.cardLeDistBound) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.mvPolynomialEqCoeff _ (hcSImpl a).1 _ (hcSImpl a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.mvPolynomialEqCoeff _ (hcSImpl a').1 _ (hcSImpl a).1, if_neg (fun h => ha' (hcinj h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', hOrderDistinct, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.genusInProof_2 K).1
    ⟨sizesInProof_6.card, sizesInProof_6.range⟩).1 hunit
  have hring : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have hGenusIdentity := (hS.genusInProof K g C' hC').1
  have hGenusIdentity_3 := (hS.genusInProof (ResidueField O) g Cb sizesInProof_6).1
  refine ⟨C', hC', hOrderDistinct, hring, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (hOrderDistinct ▸ hj)]; ext; simp
    · rw [sizesInProof_6.zero j hj]; ext; simp
  · obtain ⟨e, germInProof_15, heN, qIdentity⟩ := coeffConditionMemSubmodule C hg hy Cb sizesInProof_6 nthInProof hEqInProof_62 j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine yIdentity_81 C' hC' hGenusIdentity (hring ▸ germInProof_15) j ?_ (hOrderDistinct ▸ hj)
      rw [hOrderDistinct]
      exact coeffIdentity_267 _ S (le_max_left _ _) heN qIdentity
    · refine yIdentity_81 Cb sizesInProof_6 hGenusIdentity_3 (hEqInProof_62 ▸ ⟨e, germInProof_15, rfl⟩) j ?_ hj
      exact coeffIdentity_267 _ S (le_max_left _ _) heN qIdentity

end Arithmetic.MilnorWood.GenusImpl.NormalForms.CardSdiffFilterNotTheory
