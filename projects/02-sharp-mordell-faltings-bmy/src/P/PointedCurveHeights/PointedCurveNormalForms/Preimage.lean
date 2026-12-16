import P.PointedCurveHeights.PointedCurveNormalForms.ExtensionsNormalForm

noncomputable section

open scoped LaurentSeries

namespace Arithmetic.MilnorWood.GenusImpl.BaseChange
open HahnSeries (single)

variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ}

def toFunAlgebraMap (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (ρ : R →ₙ+* R')
  map_zero' := by ext n; simp
  map_add' x y := by ext n; simp

theorem arithmeticGenusEq (ρ : R →+* R') (y : R⸨X⸩) : toFunAlgebraMap ρ y = y.map ρ := rfl

theorem submoduleSystemIdentity_3 (ρ : R →+* R') (a : R) (y : R⸨X⸩) : (a • y).map ρ = ρ a • y.map ρ := by
  ext n; simp

theorem singleIdentity_28 (ρ : R →+* R') (n : ℤ) (a : R) : (single n a).map ρ = single n (ρ a) := by
  ext m; simp [HahnSeries.coeff_single]; split_ifs <;> simp

theorem laurentSeriesIdentity_5 (ρ : R →+* R') (y : R⸨X⸩) :
    (LaurentSeries.derivative R y).map ρ = LaurentSeries.derivative R' (y.map ρ) := by
  ext n; simp

theorem injectiveRingHom {R₀ : Type} [CommRing R₀] {ρ : R₀ →+* R} (hρ : Function.Injective ρ) :
    Function.Injective fun y : R₀⸨X⸩ => y.map ρ := by
  intro y z h
  ext n
  exact hρ (by simpa using congrArg (fun w : R⸨X⸩ => w.coeff n) h)

theorem coeffDistinct_3 (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hl' : y.coeff (-(l : ℤ)) ≠ 0 := hl
  simp only [Set.mem_Iic]
  by_contra h
  exact hl' (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

theorem keySubmoduleEq (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) (i : ℕ) (y : R⸨X⸩) :
    (C.map ρ).conjIdentity i (y.map ρ) = ρ (C.conjIdentity i y) := by
  simp only [MvPolynomialPolynomialConstBallData.conjIdentity, map_sub, HahnSeries.map_coeff, MvPolynomialPolynomialConstBallData.map]
  rw [map_finsum ρ]
  · simp [map_mul]
  · exact (coeffDistinct_3 y).subset fun l hl => by
      simp only [Function.mem_support] at hl
      exact left_ne_zero_of_mul hl

theorem evalIdentity_70 (ρ : R →+* R') (C : MvPolynomialPolynomialConstBallData R g) : (C.map ρ).arithmeticEqMvPolynomial = ρ C.arithmeticEqMvPolynomial := by
  rw [MvPolynomialPolynomialConstBallData.arithmeticEqMvPolynomial, MvPolynomialPolynomialConstBallData.arithmeticEqMvPolynomial, RingHom.map_det]
  congr 1
  ext h h'
  show _ = ρ (C.conjIdentity C.top _)
  rw [← keySubmoduleEq]
  rw [← arithmeticGenusEq, map_mul, map_mul, arithmeticGenusEq, arithmeticGenusEq, arithmeticGenusEq,
    singleIdentity_28, laurentSeriesIdentity_5, ρ.map_one]
  rfl

theorem algebraMapMemSubmodule (ρ : R →+* R') {s : Set R⸨X⸩} {y : R⸨X⸩} (hy : y ∈ Submodule.span R s) :
    y.map ρ ∈ Submodule.span R' ((fun z : R⸨X⸩ => z.map ρ) '' s) := by
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [← arithmeticGenusEq, map_zero]; exact zero_mem _
  | add x z _ _ hx hz => rw [← arithmeticGenusEq, map_add]; exact add_mem hx hz
  | smul a x _ hx => rw [submoduleSystemIdentity_3]; exact Submodule.smul_mem _ _ hx

theorem isAdmissibleInProof_2 (ρ : R →+* R') {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) : (C.map ρ).IsAdmissibleImpl where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one, ← arithmeticGenusEq, map_one]
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj, ← arithmeticGenusEq, map_zero]
  mvPolynomialEqCoeff j hj i hi := by
    show ((C.f j).map ρ).coeff _ = _
    rw [HahnSeries.map_coeff, hC.mvPolynomialEqCoeff j hj i hi]
    split_ifs <;> simp
  mul i j := by
    have h := algebraMapMemSubmodule ρ (hC.mul i j)
    rw [← Set.range_comp] at h
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← arithmeticGenusEq, ← arithmeticGenusEq, ← map_mul]
    exact h

theorem singleIdentityMapOne (ρ : R →+* R') {C : MvPolynomialPolynomialConstBallData R g} (h : C.SubMatrixLowRelEqCases) : (C.map ρ).SubMatrixLowRelEqCases := by
  refine ⟨?_, fun k hk hKLeG => ?_⟩
  · show (C.f (2 * g)).map ρ = _
    rw [h.1, singleIdentity_28, map_one]
  · show ((C.f (C.top + 2 * g - k)).map ρ).coeff _ = 0
    rw [HahnSeries.map_coeff]
    exact (congrArg ρ (h.2 k hk hKLeG)).trans (map_zero ρ)

theorem adjoinInductionMemMem (ρ : R →+* R') {C : MvPolynomialPolynomialConstBallData R g} {y : R⸨X⸩} (hy : y ∈ C.ring) :
    y.map ρ ∈ (C.map ρ).ring := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Algebra.subset_adjoin ⟨j, rfl⟩
  | algebraMap r =>
    rw [algebraMapEqHahnSeries, singleIdentity_28, ← algebraMapEqHahnSeries]
    exact Subalgebra.algebraMap_mem _ _
  | add x z _ _ hx hz => rw [← arithmeticGenusEq, map_add]; exact add_mem hx hz
  | mul x z _ _ hx hz => rw [← arithmeticGenusEq, map_mul]; exact mul_mem hx hz

theorem existsSubsemiringDepUnits (ρ : R →+* R') {C C' : MvPolynomialPolynomialConstBallData R g} {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩}
    {Φ' : R'⸨X⸩ ≃ₐ[R'] R'⸨X⸩} (h : C.subsemiringDep C' μ Φ) (latticeInProof_18 : CoeffCondition_4 (Units.map (ρ : R →* R') μ) Φ')
    (hcomm : ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) :
    (C.map ρ).subsemiringDep (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ' := by
  refine ⟨latticeInProof_18, le_antisymm ?_ ?_⟩
  · rw [Subalgebra.map_le, MvPolynomialPolynomialConstBallData.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    show Φ' ((C.f j).map ρ) ∈ (C'.map ρ).ring
    rw [hcomm]
    apply adjoinInductionMemMem
    rw [← h.2]
    exact Subalgebra.mem_map.2 ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩, rfl⟩
  · rw [MvPolynomialPolynomialConstBallData.ring, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hj : C'.f j ∈ C'.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    rw [← h.2] at hj
    obtain ⟨y, hy, hyjImpl⟩ := Subalgebra.mem_map.1 hj
    refine Subalgebra.mem_map.2 ⟨y.map ρ, adjoinInductionMemMem ρ hy, ?_⟩
    show Φ' (y.map ρ) = (C'.f j).map ρ
    rw [hcomm]
    exact congrArg (fun w : R⸨X⸩ => w.map ρ) hyjImpl

open Classical in
def preimageImpl {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (y : R⸨X⸩) : R₀⸨X⸩ where
  coeff n := if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)
  isPWO_support' := y.isPWO_support.mono fun n hn => by
    by_contra h
    have h0 : y.coeff n = 0 := by simpa using h
    exact hn (by simp [h0])

open Classical in
theorem preimageEqY {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) {y : R⸨X⸩} (hy : ∀ n, y.coeff n ∈ ρ.range) :
    (preimageImpl ρ y).map ρ = y := by
  ext n
  show ρ (if y.coeff n = 0 then 0 else Function.invFun ρ (y.coeff n)) = y.coeff n
  split_ifs with h
  · rw [map_zero, h]
  · exact Function.invFun_eq (hy n)

theorem existsIsAdmissible {R₀ : Type} [CommRing R₀] (ρ : R₀ →+* R) (hρ : Function.Injective ρ)
    {C : MvPolynomialPolynomialConstBallData R g} (hC : C.IsAdmissibleImpl) (hdec : ∀ y, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hc : ∀ j w, C.c j w ∈ ρ.range) :
    ∃ C₀ : MvPolynomialPolynomialConstBallData R₀ g, C₀.IsAdmissibleImpl ∧ C₀.map ρ = C ∧ (C.SubMatrixLowRelEqCases → C₀.SubMatrixLowRelEqCases) ∧ (C.ValuationSubringMvPolynomial → C₀.ValuationSubringMvPolynomial) := by
  have hrange : ∀ j n, (C.f j).coeff n ∈ ρ.range := fun j n => by
    simpa [MvPolynomialPolynomialConstBallData.c] using hc j (n + j)
  let C₀ : MvPolynomialPolynomialConstBallData R₀ g := ⟨C.cardLeDistBound, fun j => preimageImpl ρ (C.f j)⟩
  have hf : ∀ j, (C₀.f j).map ρ = C.f j := fun j => preimageEqY ρ (hrange j)
  have hinj := injectiveRingHom hρ
  have hcoeff : ∀ j n, ρ ((C₀.f j).coeff n) = (C.f j).coeff n := fun j n => by
    rw [← HahnSeries.map_coeff, hf]
  have hmapImpl : C₀.map ρ = C := by
    show MvPolynomialPolynomialConstBallData.mk C.cardLeDistBound (fun j => (preimageImpl ρ (C.f j)).map ρ) = C
    simp only [preimageEqY ρ (hrange _)]
  refine ⟨C₀, ⟨hC.card, hC.range, ?_, fun j hj => ?_, fun j hj i hi => ?_, fun i j => ?_⟩, hmapImpl, fun hN => ?_,
    fun hE j w hw => ?_⟩
  · apply hinj
    simp only [hf, hC.one]
    rw [← arithmeticGenusEq, map_one]
  · apply hinj
    simp only [hf, hC.zero j hj]
    rw [← arithmeticGenusEq, map_zero]
  · apply hρ
    rw [hcoeff, hC.mvPolynomialEqCoeff j hj i hi]
    split_ifs <;> simp
  · set P₀ := C₀.f i * C₀.f j
    have hP : P₀.map ρ = C.f i * C.f j := by
      rw [← arithmeticGenusEq, map_mul, arithmeticGenusEq, arithmeticGenusEq, hf, hf]
    have hmem : C.f i * C.f j ∈ C.ring :=
      mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)
    have hfin : (Function.support fun l : ℕ => P₀.coeff (-(l : ℤ)) • C₀.f l).Finite :=
      (coeffDistinct_3 P₀).subset fun l hl => by
        simp only [Function.mem_support] at hl
        exact fun h0 => hl (by rw [h0, zero_smul])
    have hCoeffIdentity_103 : P₀ = ∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l := by
      apply hinj
      show P₀.map ρ = (∑ᶠ l : ℕ, P₀.coeff (-(l : ℤ)) • C₀.f l).map ρ
      rw [← arithmeticGenusEq, ← arithmeticGenusEq, map_finsum (toFunAlgebraMap ρ) hfin]
      simp only [arithmeticGenusEq, submoduleSystemIdentity_3, hf]
      rw [hP, (hdec _).1 hmem]
      congr 1
      ext1 l
      rw [← HahnSeries.map_coeff, hP]
    rw [hCoeffIdentity_103, finsum_eq_sum _ hfin]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · refine ⟨hinj ?_, fun k hk hKLeG => hρ ?_⟩
    · show (C₀.f (2 * g)).map ρ = (single (-(2 * g : ℕ) : ℤ) (1 : R₀)).map ρ
      rw [hf, hN.1, singleIdentity_28, ρ.map_one]
    · show ρ ((C₀.f (C.top + 2 * g - k)).coeff (-(C.top : ℤ))) = ρ 0
      rw [hcoeff, map_zero]
      exact hN.2 k hk hKLeG
  · apply hρ
    show ρ ((C₀.f j).coeff (w - j)) = ρ 0
    rw [hcoeff, map_zero]
    exact hE j w hw

end Arithmetic.MilnorWood.GenusImpl.BaseChange
