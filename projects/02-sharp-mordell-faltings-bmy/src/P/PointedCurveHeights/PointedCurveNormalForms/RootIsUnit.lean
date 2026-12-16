import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open Arithmetic.MilnorWood.GenusImpl

variable {R : Type} [CommRing R]

private def idealInProof_64 (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | LowStepFtopData (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem idealIff_11 {J : Ideal R} {y : R⸨X⸩} : y ∈ idealInProof_64 J ↔ LowStepFtopData (J : Set R) y :=
  Iff.rfl

private theorem mulMemIdeal_8 {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ idealInProof_64 I)
    (hy : y ∈ idealInProof_64 J) : x * y ∈ idealInProof_64 (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem coeffDistinct_6 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem sumMemJ {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem supportGtCoeff_7 (C : MvPolynomialPolynomialConstBallData R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (coeffDistinct_6 y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem conjIdentityIdentity_3 (C : MvPolynomialPolynomialConstBallData R g) (i : ℕ) (x y : R⸨X⸩) :
    C.conjIdentity i (x + y) = C.conjIdentity i x + C.conjIdentity i y := by
  unfold MvPolynomialPolynomialConstBallData.conjIdentity
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (supportGtCoeff_7 C i x) (supportGtCoeff_7 C i y)]
  ring

private theorem conjIdentityIdentity (C : MvPolynomialPolynomialConstBallData R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.conjIdentity i (a • y) = a * C.conjIdentity i y := by
  unfold MvPolynomialPolynomialConstBallData.conjIdentity
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (supportGtCoeff_7 C i y)]
  ring

private theorem conjIdentityMemJ (C : MvPolynomialPolynomialConstBallData R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : LowStepFtopData (J : Set R) y) :
    C.conjIdentity i y ∈ J := by
  unfold MvPolynomialPolynomialConstBallData.conjIdentity
  exact J.sub_mem (hy _) (sumMemJ fun _ => J.mul_mem_right _ (hy _))

private def addMonoidHomMk_14 (C : MvPolynomialPolynomialConstBallData R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.conjIdentity i) (conjIdentityIdentity_3 C i)

private theorem isUnitInProof_16 (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem coeffEqZero_14 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases hMatrixBound : h ∈ C.cardLeDistBound
  · rw [hC.zero h hMatrixBound]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.cardLeDistBound := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.mvPolynomialEqCoeff h hMatrixBound i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem coeffCondition_8 (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : CoeffCondition_2 (2 * g) (C.instMulIdentityCard b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, coeffEqZero_14 C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem singleMemIdeal (C : MvPolynomialPolynomialConstBallData R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.instMulIdentityCard b - single (-(2 * g : ℕ) : ℤ) 1 ∈ idealInProof_64 I := by
  rw [idealIff_11]
  intro n
  rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem subMemIdeal_3 (hS : NormedAddCommGroupInnerProduct_4) (C : MvPolynomialPolynomialConstBallData R g) (hg : 0 < g)
    (finsuppSingle_53 : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ)
    (hahnSeries_8 : Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ idealInProof_64 I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', latticeInProof_18, hGenus⟩ := (((hS.genusInProof_2 R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at latticeInProof_18
  have hsingle : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.instMulIdentityCard b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← hsingle]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using singleMemIdeal C h2g hb n)
  have hmonic : CoeffCondition_2 (2 * g) ((C.instMulIdentityCard b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (isUnitInProof_16 hg finsuppSingle_53).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.instMulIdentityCard b).map ρ) (by omega) hunit hmonic).unique
      ⟨latticeInProof_18, by rw [hGenus, hahnSeries_8, hsingle]⟩ ⟨(hS.genusInProof_2 (R ⧸ I)).1, hy0⟩
  have hmapImpl : (Φ y).map ρ = y.map ρ := by rw [← hGenus, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) hmapImpl
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem isUnitMatrixNth (C : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ idealInProof_64 I) : IsUnit (C.matrixNth Φ C.cardLeDistBound) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.cardLeDistBound}.Infinite := C.cardLeDistBound.finite_toSet.infinite_compl
  have hdetImpl : ρ (C.matrixNth Φ C.cardLeDistBound) = ρ 1 := by
    unfold MvPolynomialPolynomialConstBallData.matrixNth
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.cardLeDistBound) a)) (-(Nat.nth (· ∉ C.cardLeDistBound) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.mvPolynomialEqCoeff _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have hNeInProof : Nat.nth (· ∉ C.cardLeDistBound) a' ≠ Nat.nth (· ∉ C.cardLeDistBound) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [hNeInProof, h]
  have hmem : C.matrixNth Φ C.cardLeDistBound - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 hdetImpl)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem subMemI_3 (hS : NormedAddCommGroupInnerProduct_4) (C C' : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl)
    (hOrderDistinct : C'.cardLeDistBound = C.cardLeDistBound) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.subsemiringDep C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ idealInProof_64 I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hmapImpl : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, hHvalidGenus⟩ := (hS.genusInProof R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.genusInProof R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have baseChangeInProof_6 : CoeffCondition_4 (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.genusInProof_2 (R ⧸ I)).1
  have hring := (hHvalidGenus C' 1 Φ AlgEquiv.refl hC' hiso baseChangeInProof_6 fun y => (hmapImpl y).symm).2
  have hHahnSeries_18 : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← hring]
    ext z
    simp
  have heq := (hS.genusInProof (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [MvPolynomialPolynomialConstBallData.map, hOrderDistinct]) hHahnSeries_18
  have := congrArg (fun D : MvPolynomialPolynomialConstBallData (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [MvPolynomialPolynomialConstBallData.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem singleMemIdeal_2 (hS : NormedAddCommGroupInnerProduct_4) (C : MvPolynomialPolynomialConstBallData R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 1 Φ)
    (hSubMemIdeal_3 : ∀ y, Φ y - y ∈ idealInProof_64 I) (hahnSeries_8 : Φ (C.instMulIdentityCard b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      idealInProof_64 (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set ddImpl := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.instMulIdentityCard b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [MvPolynomialPolynomialConstBallData.instMulIdentityCard, h2g]
  have hZImpl := ((((hS.genusInProof_2 R).2 1).2 Φ hΦ).2.2.2 I (hSubMemIdeal_3 (single 1 1)) (C.instMulIdentityCard b)).2
  rw [hahnSeries_8, hy0, map_add] at hZImpl
  have hB : B ∈ idealInProof_64 I := (idealInProof_64 I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ idealInProof_64 I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have hMulBound_44 : ε * LaurentSeries.derivative R B ∈ idealInProof_64 (I ^ 2) := by
    rw [sq]
    exact mulMemIdeal_8 (hSubMemIdeal_3 _) hB'
  have hsdImpl : single (2 * g + 1 : ℤ) 1 * ddImpl = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [ddImpl, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (ddImpl + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * hsdImpl
  rw [key]
  exact (idealInProof_64 (I ^ 2)).add_mem ((idealInProof_64 (I ^ 2)).mul_mem_left _ hZImpl)
    ((idealInProof_64 (I ^ 2)).mul_mem_left _ hMulBound_44)

private theorem coeffMemPow_9 (hS : NormedAddCommGroupInnerProduct_4) (C C' : MvPolynomialPolynomialConstBallData R g) (hC : C.IsAdmissibleImpl) (hC' : C'.IsAdmissibleImpl)
    (hOrderDistinct : C'.cardLeDistBound = C.cardLeDistBound) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.subsemiringDep C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ idealInProof_64 I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.conjIdentity C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (coeffDistinct_6 x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have hexpImpl := ((hS.genusInProof R g C' hC').1 y).1 hy
  have hcoefImpl : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (coeffDistinct_6 y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← hexpImpl]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.cardLeDistBound
      · simp [hC.zero k hk, hC'.zero k (hOrderDistinct ▸ hk)]
      · simp [hC.mvPolynomialEqCoeff k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.cardLeDistBound
      · simp [hC'.zero l (hOrderDistinct ▸ hlg)]
      by_cases hk : k ∈ C.cardLeDistBound
      · simp [hC.zero k hk]
      · simp [hC.mvPolynomialEqCoeff k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := subMemI_3 hS C C' hC hC' hOrderDistinct hiso hΦ l ((l : ℤ) - t)
    simpa only [MvPolynomialPolynomialConstBallData.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    sumMemJ fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.conjIdentity t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold MvPolynomialPolynomialConstBallData.conjIdentity
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * hcoefImpl - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem rootIsUnit : ArithmeticConditionCondition_21 := by
  intro hS R _ g C I b hg finsuppSingle_53 hC h2g hI hbIImpl hahnSeries_13
  obtain ⟨Φ, ⟨hΦ, hahnSeries_8⟩, -⟩ :=
    hS.root R (2 * g) (C.instMulIdentityCard b) (by omega) (isUnitInProof_16 hg finsuppSingle_53) (coeffCondition_8 C hC h2g b)
  have hSubMemIdeal_3 := subMemIdeal_3 hS C hg finsuppSingle_53 h2g hbIImpl hΦ hahnSeries_8
  obtain ⟨C', hC', hOrderDistinct, hiso⟩ :=
    (hS.move R g C 1 Φ C.cardLeDistBound hC hΦ ⟨hC.card, hC.range⟩).1 (isUnitMatrixNth C hC hI hSubMemIdeal_3)
  refine ⟨C', ⟨hahnSeries_13, hC', hOrderDistinct, Φ, hiso, hahnSeries_8⟩, subMemI_3 hS C C' hC hC' hOrderDistinct hiso hSubMemIdeal_3, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [MvPolynomialPolynomialConstBallData.top, hOrderDistinct]
  set k := C.top + 2 * g - h
  set P := addMonoidHomMk_14 C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := coeffMemPow_9 hS C C' hC hC' hOrderDistinct hiso hSubMemIdeal_3 k
  have h2 := singleMemIdeal_2 hS C h2g hbIImpl hΦ hSubMemIdeal_3 hahnSeries_8
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    conjIdentityMemJ C C.top ((((hS.genusInProof_2 R).2 1).2 Φ hΦ).2.2.2 I (hSubMemIdeal_3 (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    conjIdentityMemJ C C.top ((idealInProof_64 (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.conjIdentity C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [algebraMapIdentity_7, algebraMapIdentity_7]; ring]
    exact conjIdentityIdentity C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.conjIdentity C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold MvPolynomialPolynomialConstBallData.existsMvPolynomialAeval_2
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.conjIdentity C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.conjIdentity C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.conjIdentity C.top (Φ (C.f k) - C.f k) - C.conjIdentity C.top (ε * d)) +
      ((2 * g : ℕ) • C.conjIdentity C.top (ε * d) -
        ∑ h', b h' * C.conjIdentity C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end Arithmetic.MilnorWood.GenusImpl.NormalForms
