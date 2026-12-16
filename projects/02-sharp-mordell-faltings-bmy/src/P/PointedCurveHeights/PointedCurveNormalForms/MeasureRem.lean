import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.NormalForms
open HahnSeries (single)

variable {R : Type} [CommRing R]

private lemma coeffEqZero_22 {x y : R⸨X⸩} {p q : ℤ} (hx : ∀ m < p, x.coeff m = 0)
    (hy : ∀ m < q, y.coeff m = 0) : ∀ m < p + q, (x * y).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ijImpl hij => ?_
  rw [Finset.mem_antidiagonal] at hij
  by_cases h : ijImpl.1 < p
  · rw [hx _ h, zero_mul]
  · rw [hy ijImpl.2 (by omega), mul_zero]

private lemma hahnSeriesCoeffAdd {I : Ideal R} {x y : R⸨X⸩} (hx : LowStepFtopData (I : Set R) x)
    (hy : LowStepFtopData (I : Set R) y) : LowStepFtopData (I : Set R) (x + y) := fun n => by
  rw [HahnSeries.coeff_add]; exact I.add_mem (hx n) (hy n)

private lemma hahnSeriesCoeffNeg {I : Ideal R} {x : R⸨X⸩} (hx : LowStepFtopData (I : Set R) x) :
    LowStepFtopData (I : Set R) (-x) := fun n => by
  rw [HahnSeries.coeff_neg]; exact I.neg_mem (hx n)

private lemma hahnSeriesCoeffMul {I : Ideal R} (x : R⸨X⸩) {y : R⸨X⸩} (hy : LowStepFtopData (I : Set R) y) :
    LowStepFtopData (I : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact I.sum_mem fun ijImpl _ => I.mul_mem_left _ (hy ijImpl.2)

private lemma mulCommInProof {I : Ideal R} {x : R⸨X⸩} (y : R⸨X⸩) (hx : LowStepFtopData (I : Set R) x) :
    LowStepFtopData (I : Set R) (x * y) := by
  rw [mul_comm]; exact hahnSeriesCoeffMul y hx

private lemma idealInProof_57 {I : Ideal R} {x y : R⸨X⸩} (hx : LowStepFtopData (I : Set R) x)
    (hy : LowStepFtopData (I : Set R) y) : LowStepFtopData ((I ^ 2 : Ideal R) : Set R) (x * y) := fun n => by
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun ijImpl _ => by rw [pow_two]; exact Ideal.mul_mem_mul (hx ijImpl.1) (hy ijImpl.2)

private lemma coeffMemA_4 {S : Type} [CommRing S] (F : R⸨X⸩ →+ S⸨X⸩)
    (A : AddSubgroup S)
    (hF : ∀ (N : ℤ) (y : R⸨X⸩), (∀ m < N, y.coeff m = 0) → ∀ m < N, (F y).coeff m = 0)
    (hs : ∀ k c n, (F (single k c)).coeff n ∈ A) (y : R⸨X⸩) (n : ℤ) : (F y).coeff n ∈ A := by
  obtain ⟨P, hP⟩ : ∃ P : R⸨X⸩, P = ∑ k ∈ Finset.Ico y.order (n + 1), single k (y.coeff k) :=
    ⟨_, rfl⟩
  have hz : ∀ m < n + 1, (y - P).coeff m = 0 := by
    intro m hm
    rw [HahnSeries.coeff_sub, hP, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_single]
    by_cases h : m ∈ Finset.Ico y.order (n + 1)
    · rw [Finset.sum_eq_single_of_mem m h (fun b _ hb => by simp [Ne.symm hb])]
      simp
    · rw [Finset.sum_eq_zero (fun b hb => by simp [show m ≠ b from fun e => h (e ▸ hb)]),
        sub_zero]
      rw [Finset.mem_Ico] at h
      exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  have h1 : F y = F P + F (y - P) := by rw [← map_add, add_sub_cancel]
  rw [h1, HahnSeries.coeff_add, hF _ _ hz n (lt_add_one n), add_zero, hP, map_sum,
    HahnSeries.coeff_sum]
  exact A.sum_mem fun k _ => hs k _ n

private lemma singleInProof_28 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hupImpl : ∀ (k : ℤ) c, P (single k c) → P (single (k + 1) c))
    (hdownImpl : ∀ (k : ℤ) c, P (single k c) → P (single (k - 1) c)) (k : ℤ) (c : R) :
    P (single k c) := by
  induction k using Int.induction_on with
  | zero => exact h0 c
  | succ k ih => exact hupImpl _ _ ih
  | pred k ih => exact hdownImpl _ _ ih

private lemma singleEqAlgebraMap_2 (c : R) : (single 0 c : R⸨X⸩) = algebraMap R R⸨X⸩ c := by
  simp [HahnSeries.algebraMap_apply']

private lemma singleEqOne_4 :
    (single 1 1 : R⸨X⸩) * single (-1) 1 = 1 := by
  rw [HahnSeries.single_mul_single, mul_one]; rfl

private lemma laurentSeriesEqSingle (k : ℤ) (c : R) :
    LaurentSeries.derivative R (single k c : R⸨X⸩) = single (k - 1) ((k : R) * c) := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, HahnSeries.coeff_single,
    HahnSeries.coeff_single]
  by_cases h : n = k - 1
  · subst h
    simp [zsmul_eq_mul]
  · simp [h, show n + 1 ≠ k by omega]

private lemma antiInProof (I : Ideal R) : LowStepFtopData (I : Set R) (0 : R⸨X⸩) := fun n => by
  rw [HahnSeries.coeff_zero]; exact I.zero_mem

private lemma aEqB_63 {w a b : R⸨X⸩} (ha : w * a = 1) (hb : w * b = 1) : a = b := by
  linear_combination b * ha - a * hb

private lemma hahnSeriesIdentity (k : ℤ) (c : R) :
    (single (k + 1) c : R⸨X⸩) = single k c * single 1 1 := by
  rw [HahnSeries.single_mul_single, mul_one]

private lemma singleIdentity_97 (k : ℤ) (c : R) :
    (single (k - 1) c : R⸨X⸩) = single k c * single (-1) 1 := by
  rw [HahnSeries.single_mul_single, mul_one, sub_eq_add_neg]

private lemma singleInProof_46 (P : R⸨X⸩ → Prop) (h0 : ∀ c, P (single 0 c))
    (hmul : ∀ a b, P a → P b → P (a * b)) (hX : P (single 1 1)) (singleInProof_50 : P (single (-1) 1))
    (k : ℤ) (c : R) : P (single k c) :=
  singleInProof_28 P h0 (fun k c h => by rw [hahnSeriesIdentity]; exact hmul _ _ h hX)
    (fun k c h => by rw [singleIdentity_97]; exact hmul _ _ h singleInProof_50) k c

private lemma coeffConditionEquiv : CoeffCondition_4 (1 : Rˣ) (AlgEquiv.refl : R⸨X⸩ ≃ₐ[R] R⸨X⸩) :=
  fun n y hy => ⟨hy, by rw [one_zpow, Units.val_one, one_mul]; rfl⟩

private lemma coeffCondition_25 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) :
    CoeffCondition_4 μ⁻¹ Φ.symm := by
  intro n y hy
  have hyz : Φ (Φ.symm y) = y := Φ.apply_symm_apply y
  have hlowImpl : ∀ m < n, (Φ.symm y).coeff m = 0 := by
    intro m hm
    by_contra hzmImpl
    have hz0Impl : Φ.symm y ≠ 0 := fun h => hzmImpl (by rw [h, HahnSeries.coeff_zero])
    have hordImpl : (Φ.symm y).order < n :=
      lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hzmImpl) hm
    have h := (hΦ (Φ.symm y).order (Φ.symm y) fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm).2
    rw [hyz, hy _ hordImpl] at h
    exact hz0Impl (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h.symm))
  refine ⟨hlowImpl, ?_⟩
  have h2 := (hΦ n (Φ.symm y) hlowImpl).2
  rw [hyz] at h2
  rw [h2, ← mul_assoc, ← Units.val_mul, inv_zpow, inv_mul_cancel, Units.val_one, one_mul]

private lemma coeffCondition_47 {μ ν : Rˣ} {Φ Ψ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ)
    (hΨ : CoeffCondition_4 ν Ψ) : CoeffCondition_4 (μ * ν) (Φ.trans Ψ) := by
  intro n y hy
  obtain ⟨h1, h2⟩ := hΦ n y hy
  obtain ⟨h3, h4⟩ := hΨ n (Φ y) h1
  refine ⟨h3, ?_⟩
  rw [AlgEquiv.trans_apply, h4, h2, mul_zpow, Units.val_mul]
  ring

private def tendstoDistinct (μ : Rˣ) : R⸨X⸩ →+ R⸨X⸩ where
  toFun y := ⟨fun n => ((μ ^ n : Rˣ) : R) * y.coeff n,
    y.isPWO_support.mono fun n hn h => hn (by simp only [h, mul_zero])⟩
  map_zero' := by ext; simp
  map_add' x y := by ext; simp [mul_add]

private lemma tendstoDistinctEqCoeff_2 (μ : Rˣ) (y : R⸨X⸩) (n : ℤ) :
    (tendstoDistinct μ y).coeff n = ((μ ^ n : Rˣ) : R) * y.coeff n := rfl

private lemma tendstoDistinctEqSingle (μ : Rˣ) (k : ℤ) (c : R) :
    tendstoDistinct μ (single k c) = single k (((μ ^ k : Rˣ) : R) * c) := by
  ext n
  rw [tendstoDistinctEqCoeff_2, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

private lemma singleEqZero_5 {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) :
    ∀ m < (1 : ℤ), (Φ (single 1 1) - single 1 1).coeff m = 0 := by
  intro m hm
  rw [HahnSeries.coeff_sub, (hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne
    (by omega)).1 m hm, HahnSeries.coeff_single_of_ne (by omega), sub_zero]

private lemma coeffConditionEqCoeff_2 (hex : CoeffCoeffConditionCondition) (μ : Rˣ) : ∃ Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩,
    CoeffCondition_4 μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n := by
  obtain ⟨Φ, ⟨hΦ, hX⟩, -⟩ := hex R μ (single 1 (μ : R)) (HahnSeries.coeff_single_same _ _)
    (fun n hn => HahnSeries.coeff_single_of_ne (by omega))
  refine ⟨Φ, hΦ, fun y n => ?_⟩
  have singleInProof_50 : Φ (single (-1) 1) = single (-1) ((μ⁻¹ : Rˣ) : R) := by
    refine aEqB_63 (w := single 1 (μ : R)) ?_ ?_
    · rw [← hX, ← map_mul, singleEqOne_4, map_one]
    · rw [HahnSeries.single_mul_single, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have hs : ∀ (k : ℤ) (c : R), Φ (single k c) = tendstoDistinct μ (single k c) := by
    refine singleInProof_28 (fun y => Φ y = tendstoDistinct μ y) (fun c => ?_) (fun k c h => ?_)
      (fun k c h => ?_)
    · rw [tendstoDistinctEqSingle, singleEqAlgebraMap_2, Φ.commutes, zpow_zero, Units.val_one,
        one_mul, singleEqAlgebraMap_2]
    · simp only [tendstoDistinctEqSingle] at h ⊢
      rw [hahnSeriesIdentity, map_mul, h, hX, HahnSeries.single_mul_single, zpow_add_one,
        Units.val_mul]
      congr 1; ring
    · simp only [tendstoDistinctEqSingle] at h ⊢
      rw [singleIdentity_97, map_mul, h, singleInProof_50, HahnSeries.single_mul_single, ← sub_eq_add_neg,
        zpow_sub_one, Units.val_mul]
      congr 1; ring
  have key := coeffMemA_4 ((Φ : R⸨X⸩ →+* R⸨X⸩).toAddMonoidHom - tendstoDistinct μ) ⊥
    (fun N z hz m hm => by
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, tendstoDistinctEqCoeff_2, (hΦ N z hz).1 m hm, hz m hm,
        mul_zero, sub_zero])
    (fun k c n => by
      rw [AddSubgroup.mem_bot]
      simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
        RingHom.coe_coe, HahnSeries.coeff_sub, tendstoDistinctEqCoeff_2]
      rw [hs, tendstoDistinctEqCoeff_2, sub_self]) y n
  rw [AddSubgroup.mem_bot] at key
  simp only [AddMonoidHom.sub_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe,
    RingHom.coe_coe, HahnSeries.coeff_sub, tendstoDistinctEqCoeff_2] at key
  exact sub_eq_zero.1 key

private lemma addIdentity_1177 {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x + y).map ρ = x.map ρ + y.map ρ := by
  ext; simp

private lemma mulIdentity_1445 {R' : Type} [CommRing R'] (ρ : R →+* R') (x y : R⸨X⸩) :
    (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

private lemma oneIdentity_396 {R' : Type} [CommRing R'] (ρ : R →+* R') :
    (1 : R⸨X⸩).map ρ = 1 := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_one, HahnSeries.coeff_one]
  split_ifs <;> simp

private lemma singleIdentity_56 {R' : Type} [CommRing R'] (ρ : R →+* R') (k : ℤ) (c : R) :
    (single k c : R⸨X⸩).map ρ = single k (ρ c) := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs <;> simp

private lemma coeffConditionIdentity_3 (hex : CoeffCoeffConditionCondition) {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ)
    (R' : Type) [CommRing R'] (ρ : R →+* R') : ∃ Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩,
      CoeffCondition_4 (Units.map (ρ : R →* R') μ) Φ' ∧ ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ := by
  have hu := hΦ 1 (single 1 1) fun m hm => HahnSeries.coeff_single_of_ne (by omega)
  obtain ⟨Φ', ⟨latticeInProof_18, hX'⟩, -⟩ := hex R' (Units.map (ρ : R →* R') μ) ((Φ (single 1 1)).map ρ)
    (by rw [HahnSeries.map_coeff, hu.2, HahnSeries.coeff_single_same, mul_one, zpow_one]; rfl)
    (fun n hn => by rw [HahnSeries.map_coeff, hu.1 n hn, map_zero])
  refine ⟨Φ', latticeInProof_18, fun y => ?_⟩
  have hX : Φ' ((single 1 1 : R⸨X⸩).map ρ) = (Φ (single 1 1)).map ρ := by
    rw [singleIdentity_56, map_one, hX']
  have singleInProof_50 : Φ' ((single (-1) 1 : R⸨X⸩).map ρ) = (Φ (single (-1) 1)).map ρ := by
    refine aEqB_63 (w := (Φ (single 1 1)).map ρ) ?_ ?_
    · rw [← hX, ← map_mul, ← mulIdentity_1445, singleEqOne_4, oneIdentity_396,
        map_one]
    · rw [← mulIdentity_1445, ← map_mul, singleEqOne_4, map_one, oneIdentity_396]
  have hs : ∀ (k : ℤ) (c : R), Φ' ((single k c : R⸨X⸩).map ρ) = (Φ (single k c)).map ρ := by
    refine singleInProof_46 (fun y => Φ' (y.map ρ) = (Φ y).map ρ) (fun c => ?_)
      (fun a b ha hb => ?_) hX singleInProof_50
    · rw [singleIdentity_56, singleEqAlgebraMap_2, singleEqAlgebraMap_2, Φ'.commutes, Φ.commutes,
        ← singleEqAlgebraMap_2, ← singleEqAlgebraMap_2, singleIdentity_56]
    · rw [mulIdentity_1445, map_mul, ha, hb, map_mul, mulIdentity_1445]
  let F : R⸨X⸩ →+ R'⸨X⸩ := AddMonoidHom.mk' (fun y => Φ' (y.map ρ) - (Φ y).map ρ) fun a b => by
    simp only [addIdentity_1177, map_add]; abel
  have key := coeffMemA_4 F ⊥
    (fun N z hz m hm => by
      have h1 : ∀ m < N, (z.map ρ).coeff m = 0 := fun m hm => by
        rw [HahnSeries.map_coeff, hz m hm, map_zero]
      simp only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, HahnSeries.map_coeff,
        (latticeInProof_18 N _ h1).1 m hm, (hΦ N z hz).1 m hm, map_zero, sub_zero])
    (fun k c n => by simp only [F, AddMonoidHom.mk'_apply, hs, sub_self, HahnSeries.coeff_zero,
      AddSubgroup.zero_mem])
  ext n
  have := key y n
  rw [AddSubgroup.mem_bot] at this
  simpa only [F, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, sub_eq_zero] using this

private lemma laurentSeriesEqZero_2 {N : ℤ} {y : R⸨X⸩} (hy : ∀ m < N, y.coeff m = 0) :
    ∀ m < N - 1, (LaurentSeries.derivative R y).coeff m = 0 := by
  intro m hm
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, hy _ (by omega), smul_zero]

private lemma idealSingle {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : CoeffCondition_4 μ Φ) (I : Ideal R)
    (he : LowStepFtopData (I : Set R) (Φ (single 1 1) - single 1 1)) (y : R⸨X⸩) :
    LowStepFtopData (I : Set R) (Φ y - y) ∧ LowStepFtopData ((I ^ 2 : Ideal R) : Set R)
      (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y) := by
  set X : R⸨X⸩ := single 1 1 with hAlgebraMapEqEval
  set matrixInProof_32 : R⸨X⸩ := single (-1) 1 with matrixSingle_6
  set u := Φ X with hudef
  set v := Φ matrixInProof_32 with hvdef
  have hMatrixIdentity_184 : X * matrixInProof_32 = 1 := singleEqOne_4
  have huv : u * v = 1 := by rw [hudef, hvdef, ← map_mul, hMatrixIdentity_184, map_one]
  have hMatrixEqBy_35 : LowStepFtopData (I : Set R) (v - matrixInProof_32) := by
    rw [show v - matrixInProof_32 = -(matrixInProof_32 * v) * (u - X) by linear_combination matrixInProof_32 * huv - v * hMatrixIdentity_184]
    exact hahnSeriesCoeffMul _ he
  have hMatrixEqNegSub : LowStepFtopData (I : Set R) (matrixInProof_32 - v) := by rw [← neg_sub]; exact hahnSeriesCoeffNeg hMatrixEqBy_35
  have hs : ∀ (k : ℤ) (c : R), LowStepFtopData (I : Set R) (Φ (single k c) - single k c) ∧
      LowStepFtopData ((I ^ 2 : Ideal R) : Set R) (Φ (single k c) - single k c -
        (u - X) * LaurentSeries.derivative R (single k c)) := by
    refine singleInProof_28 (fun y => LowStepFtopData (I : Set R) (Φ y - y) ∧
      LowStepFtopData ((I ^ 2 : Ideal R) : Set R) (Φ y - y - (u - X) * LaurentSeries.derivative R y))
      (fun c => ?_) (fun k c h => ?_) (fun k c h => ?_)
    · rw [laurentSeriesEqSingle, Int.cast_zero, zero_mul, HahnSeries.single_eq_zero, mul_zero,
        singleEqAlgebraMap_2, Φ.commutes, sub_self, sub_zero]
      exact ⟨antiInProof _, antiInProof _⟩
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k + 1) c) =
          LaurentSeries.derivative R (single k c) * X + single k c := by
        rw [laurentSeriesEqSingle, laurentSeriesEqSingle, hAlgebraMapEqEval, HahnSeries.single_mul_single,
          add_sub_cancel_right, sub_add_cancel, mul_one, ← HahnSeries.single_add]
        congr 1; push_cast; ring
      have hm : Φ (single (k + 1) c) = Φ (single k c) * u := by rw [hahnSeriesIdentity, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k + 1) c) - single (k + 1) c = (Φ (single k c) - single k c) * u +
          single k c * (u - X) by rw [hm, hahnSeriesIdentity]; ring]
        exact hahnSeriesCoeffAdd (mulCommInProof u h1) (hahnSeriesCoeffMul _ he)
      · rw [show Φ (single (k + 1) c) - single (k + 1) c -
            (u - X) * LaurentSeries.derivative R (single (k + 1) c) =
          (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * X +
            (Φ (single k c) - single k c) * (u - X) by rw [hm, hd, hahnSeriesIdentity]; ring]
        exact hahnSeriesCoeffAdd (mulCommInProof X h2) (idealInProof_57 h1 he)
    · obtain ⟨h1, h2⟩ := h
      have hd : LaurentSeries.derivative R (single (k - 1) c) =
          LaurentSeries.derivative R (single k c) * matrixInProof_32 - single k c * matrixInProof_32 * matrixInProof_32 := by
        rw [laurentSeriesEqSingle, laurentSeriesEqSingle, matrixSingle_6, HahnSeries.single_mul_single,
          HahnSeries.single_mul_single, HahnSeries.single_mul_single,
          show k - 1 + -1 = k - 1 - 1 by ring, show k + -1 + -1 = k - 1 - 1 by ring,
          ← HahnSeries.single_sub]
        congr 1; push_cast; ring
      have hm : Φ (single (k - 1) c) = Φ (single k c) * v := by rw [singleIdentity_97, map_mul]
      refine ⟨?_, ?_⟩
      · rw [show Φ (single (k - 1) c) - single (k - 1) c = (Φ (single k c) - single k c) * v +
          single k c * (v - matrixInProof_32) by rw [hm, singleIdentity_97]; ring]
        exact hahnSeriesCoeffAdd (mulCommInProof v h1) (hahnSeriesCoeffMul _ hMatrixEqBy_35)
      · rw [show Φ (single (k - 1) c) - single (k - 1) c -
            (u - X) * LaurentSeries.derivative R (single (k - 1) c) =
          single k c * (matrixInProof_32 * ((u - X) * (matrixInProof_32 - v))) +
            (Φ (single k c) - single k c - (u - X) * LaurentSeries.derivative R (single k c)) * v +
            LaurentSeries.derivative R (single k c) * ((u - X) * (v - matrixInProof_32)) by
          rw [hm, hd, singleIdentity_97]
          linear_combination (single k c * matrixInProof_32) * huv - (single k c * v) * hMatrixIdentity_184]
        exact hahnSeriesCoeffAdd (hahnSeriesCoeffAdd (hahnSeriesCoeffMul _ (hahnSeriesCoeffMul _ (idealInProof_57 he hMatrixEqNegSub)))
          (mulCommInProof v h2)) (hahnSeriesCoeffMul _ (idealInProof_57 he hMatrixEqBy_35))
  have heN := singleEqZero_5 hΦ
  let F₁ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk' (fun y => Φ y - y) fun a b => by
    simp only [map_add]; abel
  let F₂ : R⸨X⸩ →+ R⸨X⸩ := AddMonoidHom.mk'
    (fun y => Φ y - y - (u - X) * LaurentSeries.derivative R y) fun a b => by
      simp only [map_add]; ring
  refine ⟨fun n => ?_, fun n => ?_⟩
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeffMemA_4 F₁ I.toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).1 n)) y n)
    simp only [F₁, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      sub_zero]
  · refine (Submodule.mem_toAddSubgroup _).1
      (coeffMemA_4 F₂ (I ^ 2).toAddSubgroup (fun N z hz m hm => ?_)
        (fun k c n => (Submodule.mem_toAddSubgroup _).2 ((hs k c).2 n)) y n)
    have h3 : ((u - X) * LaurentSeries.derivative R z).coeff m = 0 :=
      coeffEqZero_22 heN (laurentSeriesEqZero_2 hz) m (by omega)
    simp only [F₂, AddMonoidHom.mk'_apply, HahnSeries.coeff_sub, (hΦ N z hz).1 m hm, hz m hm,
      h3, sub_zero]

theorem measureRem : ArithmeticGenusCondition_3 := by
  intro hex R _
  exact ⟨coeffConditionEquiv, fun μ => ⟨coeffConditionEqCoeff_2 hex μ, fun Φ hΦ => ⟨coeffCondition_25 hΦ,
    fun _ _ hΨ => coeffCondition_47 hΦ hΨ, fun R' _ ρ => coeffConditionIdentity_3 hex hΦ R' ρ,
    fun I he y => idealSingle hΦ I he y⟩⟩⟩

end Arithmetic.MilnorWood.GenusImpl.NormalForms
