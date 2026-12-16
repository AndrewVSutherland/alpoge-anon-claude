module
public import P.EllipticGaloisImages.WeilRepresentationForms.MulIteZeroStdAddChar
public import P.EllipticGaloisImages.WeilRepresentationForms.SubmoduleMatrixIff

@[expose] public section

open Corollaries UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace LargeGaloisImage.E1Impl
noncomputable section

variable {p : ℕ} [Fact p.Prime]

variable (p) in
def subsemiringDep : Subgroup (matrixZMod_2 p ≃ₗ[ZMod p] matrixZMod_2 p) where
  carrier := {κ | ∀ X, (κ X).det = X.det}
  mul_mem' := fun {a b} ha hb X => (ha (b X)).trans (hb X)
  one_mem' := fun _ => rfl
  inv_mem' := fun {a} ha X => by
    have := ha (a.symm X)
    rw [LinearEquiv.apply_symm_apply] at this
    exact this.symm

instance : Fintype (subsemiringDep p) :=
  haveI : Finite (matrixZMod_2 p ≃ₗ[ZMod p] matrixZMod_2 p) := Finite.of_injective _ DFunLike.coe_injective
  Fintype.ofFinite _

def integrableGtNorm (κ : subsemiringDep p) (U : Sub p) : Sub p := U.map (κ.1 : matrixZMod_2 p →ₗ[ZMod p] matrixZMod_2 p)

theorem detIdentity_88 (κ : subsemiringDep p) (X : matrixZMod_2 p) : (κ.1 X).det = X.det := κ.2 X

theorem zModIdentity_307 (κ : subsemiringDep p) (X Y : matrixZMod_2 p) : zMod_12 (κ.1 X) (κ.1 Y) = zMod_12 X Y := by
  rw [withLpIdentity, withLpIdentity, ← map_add, detIdentity_88, detIdentity_88, detIdentity_88]

theorem iffElim (κ : subsemiringDep p) (U : Sub p) (X : matrixZMod_2 p) : κ.1 X ∈ integrableGtNorm κ U ↔ X ∈ U := by
  simp [integrableGtNorm]

theorem iffIffElimSurjective (κ : subsemiringDep p) (U : Sub p) (X : matrixZMod_2 p) : NegZeroBoxCondition (integrableGtNorm κ U) (κ.1 X) ↔ NegZeroBoxCondition U X := by
  refine ⟨fun h Y hY => ?_, fun h Y hY => ?_⟩
  · rw [← zModIdentity_307 κ]
    exact h _ ((iffElim κ U Y).2 hY)
  · obtain ⟨Z, rfl⟩ := κ.1.surjective Y
    rw [zModIdentity_307]
    exact h _ ((iffElim κ U Z).1 hY)

theorem finrankIdentity_94 (κ : subsemiringDep p) (U : Sub p) : finrank (ZMod p) (integrableGtNorm κ U) = finrank (ZMod p) U :=
  LinearEquiv.finrank_map_eq _ _

theorem mulIdentity_48 (κ σ : subsemiringDep p) (U : Sub p) : integrableGtNorm (κ * σ) U = integrableGtNorm κ (integrableGtNorm σ U) := by
  ext X
  obtain ⟨Z, rfl⟩ := (κ * σ).1.surjective X
  rw [iffElim]
  change _ ↔ κ.1 (σ.1 Z) ∈ _
  rw [iffElim, iffElim]

theorem subsemiringDepIdentity_4 {R : Type*} [AddCommMonoid R] (σ : subsemiringDep p) (f : Sub p → matrixZMod_2 p → R) (U : Sub p) (X : matrixZMod_2 p) :
    ∑ κ : subsemiringDep p, f (integrableGtNorm κ (integrableGtNorm σ U)) (κ.1 (σ.1 X)) = ∑ κ : subsemiringDep p, f (integrableGtNorm κ U) (κ.1 X) := by
  rw [← Equiv.sum_comp (Equiv.mulRight σ) fun κ : subsemiringDep p => f (integrableGtNorm κ U) (κ.1 X)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← mulIdentity_48]
  rfl

theorem exists_iso (f : matrixZMod_2 p →ₗ[ZMod p] matrixZMod_2 p) (hinj : Function.Injective f)
    (hf : ∀ X, (f X).det = X.det) : ∃ σ : subsemiringDep p, (∀ X, σ.1 X = f X) ∧ ∀ U, integrableGtNorm σ U = U.map f :=
  ⟨⟨LinearEquiv.ofInjectiveEndo f hinj, hf⟩, fun _ => rfl, fun _ => rfl⟩

theorem mulIdentity_1561 {g h : matrixZMod_2 p} (hgh : g.det * h.det = 1) :
    ∃ σ : subsemiringDep p, (∀ X, σ.1 X = g * X * h) ∧ ∀ U, integrableGtNorm σ U = valuationStrictBound g h U := by
  have hg : IsUnit g := (isUnit_iff_isUnit_det g).2 (IsUnit.of_mul_eq_one _ hgh)
  have hh : IsUnit h := (isUnit_iff_isUnit_det h).2 (IsUnit.of_mul_eq_one_right _ hgh)
  refine exists_iso (LinearMap.mulLeftRight (ZMod p) (g, h))
    (fun X Y e => hg.mul_left_cancel (hh.mul_right_cancel e)) fun X => ?_
  rw [LinearMap.mulLeftRight_apply, det_mul, det_mul]
  linear_combination X.det * hgh

theorem adjugateIdentity_18 : ∃ σ : subsemiringDep p, ∀ X, σ.1 X = X.adjugate := by
  have hinv : Function.Involutive fun X : matrixZMod_2 p => X.adjugate := by
    intro X
    ext i j
    fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]
  obtain ⟨σ, h, -⟩ := exists_iso (p := p) ⟨⟨fun X => X.adjugate, fun X Y => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two, add_comm]⟩, fun k X => by simp [adjugate_smul]⟩
    hinv.injective fun X => by simp [det_adjugate]
  exact ⟨σ, h⟩

theorem hasSumIff_2 {a : ℤ → ℂ} {q s : ℂ} (hq : q ≠ 0) {M : ℕ} (B : ℕ)
    (ha : ∀ m : ℤ, m < -(M : ℤ) → a m = 0) :
    HasSum (fun n : ℕ => a ((n : ℤ) - (M + B : ℕ)) * q ^ n) (q ^ (M + B) * s) ↔
      HasSum (fun n : ℕ => a ((n : ℤ) - M) * q ^ n) (q ^ M * s) := by
  have hz : ∑ i ∈ Finset.range B, a ((i : ℤ) - (M + B : ℕ)) * q ^ i = 0 :=
    Finset.sum_eq_zero fun i hi => by
      rw [ha _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  rw [← hasSum_nat_add_iff' B, hz, sub_zero, ← hasSum_mul_left_iff (pow_ne_zero B hq)
    (f := fun n : ℕ => a ((n : ℤ) - M) * q ^ n)]
  have e : (fun n : ℕ => a (((n + B : ℕ) : ℤ) - (M + B : ℕ)) * q ^ (n + B)) =
      fun n : ℕ => q ^ B * (a ((n : ℤ) - M) * q ^ n) := by
    funext n
    rw [show ((n + B : ℕ) : ℤ) - (M + B : ℕ) = (n : ℤ) - M by push_cast; ring, pow_add]
    ring
  rw [e, show q ^ (M + B) * s = q ^ B * (q ^ M * s) by ring]

theorem hcongPeriodic {F : matrixZMod_2 p → ℍ → ℂ} {A M : ℕ} {c : ℤ → matrixZMod_2 p → ℂ} (h : ZModDetCondition_2 F A c)
    (hM : ∀ (m : ℤ) X, m < -(M : ℤ) → c m X = 0) : ZModDetCondition_2 F M c := by
  intro X
  obtain ⟨⟨hd, hs⟩, hlowImpl, hcong⟩ := h X
  refine ⟨⟨hd, fun τ => ?_⟩, fun m => hM m X, hcong⟩
  have hq : Function.Periodic.qParam (p : ℝ) τ ≠ 0 := Complex.exp_ne_zero _
  have h1 := (hasSumIff_2 (a := fun m => c m X) hq M hlowImpl).2 (hs τ)
  rw [Nat.add_comm] at h1
  exact (hasSumIff_2 (a := fun m => c m X) hq A fun m => hM m X).1 h1

theorem polynomialNeNum {i M : ℕ} {a b : ℕ → ℚ} (h0 : ∀ m, M < m → a m = 0 ∧ b m = 0)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, MatrixZModCondition_2 F ∧ CorollariesCondition_17 F P ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det →
        P (m, X) = (if X ∈ U then a m else 0) + if NegZeroBoxCondition U X then b m else 0) :
    ∃ (d : ℕ) (F : Sub p → matrixZMod_2 p → ℍ → ℂ) (z : Sub p → ℤ → matrixZMod_2 p → ℤ), 0 < d ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ZModDetCondition_2 (F U) M (fun m X => z U m X / d) ∧
        (∀ X τ, F U X (ModularGroup.S • τ) = zModStdAddChar_3 (fun Y => F U Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if NegZeroBoxCondition U X then (b m : ℝ) else 0) := by
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  have : Fintype (Sub p) := Fintype.ofFinite _
  have h' : ∀ U : Sub p, ∃ (d : ℕ) (F : matrixZMod_2 p → ℍ → ℂ) (z : ℤ → matrixZMod_2 p → ℤ), 0 < d ∧
      (finrank (ZMod p) U = i → ZModDetCondition_2 F M (fun m X => z m X / d) ∧
        (∀ X τ, F X (ModularGroup.S • τ) = zModStdAddChar_3 (fun Y => F Y τ) X) ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z (-(m : ℤ)) X : ℝ) =
          d * ((if X ∈ U then (a m : ℝ) else 0) + if NegZeroBoxCondition U X then (b m : ℝ) else 0)) := fun U => by
    by_cases hU : finrank (ZMod p) U = i
    swap
    · exact ⟨1, 0, 0, one_pos, fun h => absurd h hU⟩
    obtain ⟨F, P, ⟨⟨-, hS⟩, A, d, c, hd, hc, hq⟩, ⟨A', c', hc', hcP⟩, hP⟩ := h U hU
    obtain rfl := hc.coeffIdentity_5 hc'
    choose z hz using hq
    obtain rfl : c = fun m X => (z m X : ℂ) / d := by funext m X; exact hz m X
    refine ⟨d, F, z, hd, fun _ => ⟨hcongPeriodic hc fun m X hm => ?_, hS, fun m X hX => ?_⟩⟩
    · obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = -(n : ℤ) := ⟨(-m).toNat, by omega⟩
      by_cases hX : (n : ZMod p) = X.det
      · have := hcP n X
        rw [hP n X hX, (h0 n (by omega)).1, (h0 n (by omega)).2] at this
        simpa using this
      · exact (hc X).2.2 _ (by simpa using hX)
    · have h1 := hcP m X
      have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      rw [hP m X hX, div_eq_iff hd', mul_comm] at h1
      apply Complex.ofReal_injective
      rw [Complex.ofReal_intCast, h1]
      split_ifs <;> simp
  choose d F z hd hF using h'
  refine ⟨∏ U, d U, F, fun U m X => (∏ V ∈ Finset.univ.erase U, d V : ℕ) * z U m X,
    Finset.prod_pos fun U _ => hd U, fun U hU => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF U hU
  have hpos : 0 < ∏ V ∈ Finset.univ.erase U, d V := Finset.prod_pos fun V _ => hd V
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ U)]
  beta_reduce
  generalize ∏ V ∈ Finset.univ.erase U, d V = e at hpos ⊢
  refine ⟨?_, h2, fun m X hX => ?_⟩
  · convert h1 using 3 with m X
    push_cast
    exact mul_div_mul_left _ _ (by exact_mod_cast hpos.ne')
  · push_cast
    rw [h3 m X hX, mul_assoc]

theorem cardGtSubsemiringDep {i y M d : ℕ} {a b : ℕ → ℚ} (ha : a 0 = 1) (hb : b 0 = y / p ^ (4 - i))
    (hab : ∀ m, 0 < m → m ≤ M → (expInProof_15 y m / 2 ≤ a m ∧ a m ≤ 2 * expInProof_15 y m) ∧
      wbImpl p i y m / 2 ≤ b m ∧ b m ≤ 2 * wbImpl p i y m)
    {F : Sub p → matrixZMod_2 p → ℍ → ℂ} {z : Sub p → ℤ → matrixZMod_2 p → ℤ} (hd : 0 < d)
    (h : ∀ U : Sub p, finrank (ZMod p) U = i → ZModDetCondition_2 (F U) M (fun m X => z U m X / d) ∧
      (∀ X τ, F U X (ModularGroup.S • τ) = zModStdAddChar_3 (fun Y => F U Y τ) X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) = X.det → (z U (-(m : ℤ)) X : ℝ) =
        d * ((if X ∈ U then (a m : ℝ) else 0) + if NegZeroBoxCondition U X then (b m : ℝ) else 0))
    {U : Sub p} (hU : finrank (ZMod p) U = i) :
    SubMatrixZModExpansionNonunitsData i y (2 * p * d * Fintype.card (subsemiringDep p)) M
      (fun U m X => (2 * p : ℤ) * ∑ κ : subsemiringDep p, z (integrableGtNorm κ U) m (κ.1 X))
      (fun U X τ => 2 * p * d * ∑ κ : subsemiringDep p, F (integrableGtNorm κ U) (κ.1 X) τ) U := by
  have hκ := fun κ : subsemiringDep p => h (integrableGtNorm κ U) ((finrankIdentity_94 κ U).trans hU)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hz0Impl : ∀ n : ℤ, (n : ℂ) / d = 0 → n = 0 := fun n hn => by simpa [hd.ne'] using hn
  have hvalImpl : ∀ (m : ℕ) X, (m : ZMod p) = X.det →
      (((2 * p : ℤ) * ∑ κ : subsemiringDep p, z (integrableGtNorm κ U) (-(m : ℤ)) (κ.1 X) : ℤ) : ℝ) =
        (2 * p * d * Fintype.card (subsemiringDep p) : ℕ) *
          ((if X ∈ U then (a m : ℝ) else 0) + if NegZeroBoxCondition U X then (b m : ℝ) else 0) := fun m X hX => by
    push_cast
    rw [Finset.sum_congr rfl fun κ _ => (hκ κ).2.2 m (κ.1 X) (by rwa [detIdentity_88])]
    simp only [iffElim, iffIffElimSurjective, Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    ring
  refine ⟨fun X => ⟨?_, fun τ => ?_⟩, fun X τ => ?_, fun m X => dvd_mul_right _ _,
    fun m X hm => ?_, fun m X hm => ?_, fun X hX hClosedBallMembership => ?_, fun m X hm hmM hX => ?_,
    fun g h hgh m X => ?_, fun U' hU' m X => ?_⟩
  · refine mdifferentiable_const.mul ?_
    have := MDifferentiable.sum (t := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.1
    convert this using 1
    ext τ
    simp
  · have := (hasSum_sum (s := Finset.univ) fun κ _ => ((hκ κ).1 (κ.1 X)).1.2 τ).mul_left (2 * p * d : ℂ)
    convert this using 1
    · funext n
      push_cast
      simp only [← Finset.sum_mul, ← Finset.sum_div]
      field_simp
    · rw [← Finset.mul_sum]
      ring
  · have e : ∀ κ : subsemiringDep p, F (integrableGtNorm κ U) (κ.1 X) (ModularGroup.S • τ) =
        ∑ Y, ((p : ℂ) ^ 2)⁻¹ * (ZMod.stdAddChar (zMod_12 X Y) * F (integrableGtNorm κ U) (κ.1 Y) τ) := fun κ => by
      rw [(hκ κ).2.1, zModStdAddChar_3, ← Equiv.sum_comp κ.1.toEquiv, Finset.mul_sum]
      simp only [LinearEquiv.coe_toEquiv, zModIdentity_307]
    simp only [e]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun κ _ => ?_
    ring
  · rw [Finset.sum_eq_zero fun κ _ => hz0Impl _ (((hκ κ).1 (κ.1 X)).2.1 m hm), mul_zero]
  · rw [Finset.sum_eq_zero fun κ _ => hz0Impl _ (((hκ κ).1 (κ.1 X)).2.2 m (by rwa [detIdentity_88])), mul_zero]
  · have := hvalImpl 0 X (by simp [hX])
    rw [Nat.cast_zero, neg_zero] at this
    rw [this, ha, hb]
    simp [wt]
  · rw [hvalImpl m X hX]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hab m hm hmM
    generalize (2 * p * d * Fintype.card (subsemiringDep p) : ℕ) = N
    have hN : (0 : ℝ) ≤ N := N.cast_nonneg
    have e : wt i y U X m = (if X ∈ U then expInProof_15 y m else 0) + if NegZeroBoxCondition U X then wbImpl p i y m else 0 := rfl
    rw [e, mul_div_assoc, mul_comm (2 : ℝ), mul_assoc]
    constructor <;> refine mul_le_mul_of_nonneg_left ?_ hN <;> split_ifs <;> linarith
  · obtain ⟨σ, h1, h2⟩ := mulIdentity_1561 hgh
    rw [← h1, ← h2, subsemiringDepIdentity_4 σ fun V Y => z V m Y]
  · obtain ⟨σ, h1⟩ := adjugateIdentity_18 (p := p)
    obtain rfl : U' = integrableGtNorm σ U := by
      ext Y
      obtain ⟨Z, rfl⟩ := σ.1.surjective Y
      rw [iffElim, h1, hU']
    rw [← h1, subsemiringDepIdentity_4 σ fun V Y => z V m Y]

end
end LargeGaloisImage.E1Impl
