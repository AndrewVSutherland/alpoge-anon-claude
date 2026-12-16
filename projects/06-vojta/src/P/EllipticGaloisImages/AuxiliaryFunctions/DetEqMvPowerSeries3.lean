module

public import P.EllipticGaloisImages.AuxiliaryFunctions.Isomorphic
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExistsMatrixZModDet2

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

private lemma subringEqZMod (b : ZMod p) :
    (subringInProof_6 p).subtype (subringInProof_48 p ^ b.val) = ZMod.stdAddChar b := by
  rw [map_pow]
  change (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ b.val = _
  rw [← AddChar.map_nsmul_eq_pow]
  simp

private lemma toRingHomEqSubring (σ : subringInProof_6 p ≃+* subringInProof_6 p) {s : ZMod p}
    (hσ : σ (subringInProof_48 p) = subringInProof_48 p ^ s.val) (b : ZMod p) :
    σ.toRingHom (subringInProof_48 p ^ b.val) = subringInProof_48 p ^ (s * b).val := by
  apply (subringInProof_6 p).subtype_injective
  change (subringInProof_6 p).subtype (σ (subringInProof_48 p ^ b.val)) = _
  rw [map_pow σ, hσ, map_pow, subringEqZMod, subringEqZMod,
    ← AddChar.map_nsmul_eq_pow]
  simp [mul_comm]

private noncomputable def finsuppSingle_26 (x : ℕ × ZMod p × ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (x.1 + 1) + Finsupp.single 1 (x.2.2 + 1)

omit [Fact p.Prime] in
private lemma finsuppSingleEqPow {M : Type*} [CommMonoid M] (y : Fin 2 → M)
    (x : ℕ × ZMod p × ℕ) :
    corollariesInProof_163 y (finsuppSingle_26 x) = y 0 ^ (x.1 + 1) * y 1 ^ (x.2.2 + 1) := by
  simp [corollariesInProof_163, finsuppSingle_26]

omit [Fact p.Prime] in
private lemma finsuppSingleNeZero (x : ℕ × ZMod p × ℕ) : finsuppSingle_26 x ≠ 0 := fun h => by
  simpa [finsuppSingle_26] using DFunLike.congr_fun h 0

private noncomputable def mvPowerSeriesSubring_2 (c : matrixZMod_3 p) (ψ : CardZModCondition p) (x : ℕ × ZMod p × ℕ) :
    MvPowerSeries (Fin 2) (subringInProof_6 p) :=
  mvPowerSeries_22 (subringInProof_48 p ^ x.2.1.val) (finsuppSingle_26 x)
    (24 * finsuppSingle c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)))

private lemma mvPowerSeriesEqOne_2 (c : matrixZMod_3 p) (ψ : CardZModCondition p) :
    ∃ P, AtTopMvPowerSeriesCondition (mvPowerSeriesSubring_2 c ψ) P ∧ MvPowerSeries.constantCoeff P = 1 := by
  refine mvPowerSeriesEqOne finsuppSingleNeZero (fun e => ?_)
    fun x e h => zeroLePowMemMem _ _ h
  refine ((Set.finite_Iic (e 0)).prod
    ((Set.toFinite (Set.univ : Set (ZMod p))).prod (Set.finite_Iic (e 1)))).subset fun x hx => ?_
  have h₀ : finsuppSingle_26 x 0 ≤ e 0 := hx 0
  have h₁ : finsuppSingle_26 x 1 ≤ e 1 := hx 1
  simp [finsuppSingle_26] at h₀ h₁
  simp only [Set.mem_prod, Set.mem_Iic, Set.mem_univ, true_and]
  omega

private lemma summableGt_3 {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Summable (corollariesInProof_163 fun _ : Fin 2 => ρ) := by
  have hg := summable_geometric_of_lt_one h0 h1
  refine (finTwoArrowEquiv' ℕ).symm.summable_iff.1 ?_
  convert hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity) using 2 with x
  simp [corollariesInProof_163]

private lemma hasProdGtExp_2 {ι : Type*} {y : ι → ℂ} {n : ι → ℤ} {r : ι → ℝ}
    (hy : ∀ i, ‖y i‖ ≤ r i) (hr : ∀ i, r i ≤ 1 / 2) (hs : Summable fun i => |(n i : ℝ)| * r i) :
    HasProd (fun i => (1 - y i) ^ n i) (Complex.exp (∑' i, n i * Complex.log (1 - y i))) := by
  have h : Summable fun i => (n i : ℂ) * Complex.log (1 - y i) := by
    refine Summable.of_norm_bounded (hs.mul_left (3 / 2)) fun i => ?_
    have := Complex.norm_log_one_add_half_le_self (z := -y i) (by simpa using (hy i).trans (hr i))
    rw [norm_neg, ← sub_eq_add_neg] at this
    rw [norm_mul, Complex.norm_intCast, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith [hy i]) (abs_nonneg _)
  convert h.hasSum.cexp using 2 with i
  have h1 : 1 - y i ≠ 0 := fun h0 => by
    have := (hy i).trans (hr i)
    rw [← sub_eq_zero.1 h0, norm_one] at this
    norm_num at this
  rw [Function.comp_apply, Complex.exp_int_mul, Complex.exp_log h1]

private lemma DetModularGroupCondition.summablePos (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) :
    ∃ R : ℝ, 0 < R ∧ R ≤ 1 / 2 ∧ Summable fun x : ℕ × ZMod p × ℕ =>
      |((24 * finsuppSingle c ψ (x.1 + 1 : ℕ) x.2.1 (-((x.2.2 + 1 : ℕ) : ℤ)) : ℤ) : ℝ)| *
        corollariesInProof_163 (fun _ => R) (finsuppSingle_26 x) := by
  obtain ⟨C, K, hC⟩ := H.existsMatrixZModDet
  have hK : exp (-|K|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg K))
  refine ⟨exp (-|K|) / 2, by positivity, by linarith, ?_⟩
  have hg := summable_geometric_two
  have h₁ : Summable fun x : ZMod p × ℕ => (1 : ℝ) * (1 / 2 : ℝ) ^ x.2 :=
    Summable.mul_of_nonneg (f := fun _ : ZMod p => (1 : ℝ)) .of_finite hg
      (fun _ => zero_le_one) fun _ => by positivity
  have h₂ := Summable.mul_of_nonneg hg h₁ (fun _ => by positivity) fun _ => by positivity
  refine (h₂.mul_left (24 * |C|)).of_nonneg_of_le
    (fun x => mul_nonneg (abs_nonneg _) (valueNonneg_161 (by positivity) _)) ?_
  rintro ⟨a, b, d⟩
  have h₃ := hC ψ hψ (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
    (matrixZMod_4 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
  have h₄ : √((-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)) : ℤ) : ℝ) ≤
      ((a + 1 + (d + 1) : ℕ) : ℝ) := by
    refine sqrt_le_iff.2 ⟨by positivity, ?_⟩
    push_cast
    nlinarith [a.cast_nonneg (α := ℝ), d.cast_nonneg (α := ℝ)]
  have h₅ := h₃.trans (mul_le_mul (le_abs_self C) (exp_le_exp.2
    (mul_le_mul (le_abs_self K) h₄ (sqrt_nonneg _) (abs_nonneg K))) (exp_pos _).le (abs_nonneg C))
  rw [finsuppSingleEqPow, ← pow_add, Int.cast_mul, abs_mul, finsuppSingle]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (abs_nonneg _))
    (by positivity)).trans ?_
  have h₆ : exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) * exp (-|K|) ^ (a + 1 + (d + 1)) = 1 := by
    rw [← exp_nat_mul, ← exp_add, ← exp_zero]
    congr 1
    ring
  have h₇ : (0 : ℝ) ≤ |C| * ((1 / 2) ^ a * (1 / 2) ^ d) := by positivity
  calc _ = 24 * |C| * (exp (|K| * ((a + 1 + (d + 1) : ℕ) : ℝ)) *
        exp (-|K|) ^ (a + 1 + (d + 1))) * (1 / 2) ^ (a + 1 + (d + 1)) := by
        rw [div_eq_mul_one_div, mul_pow]
        norm_num
        ring
    _ = 6 * (|C| * ((1 / 2) ^ a * (1 / 2) ^ d)) := by rw [h₆]; ring
    _ ≤ _ := by nlinarith

theorem DetModularGroupCondition.detEqMvPowerSeries_2 (H : DetModularGroupCondition t N₀ m₀ c F) :
    ∃ P : CardZModCondition p → MvPowerSeries (Fin 2) (subringInProof_6 p),
      (∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → MvPowerSeries.constantCoeff (P ψ) = 1 ∧
        ∃ Y : ℝ, ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
          HasSum (fun e : Fin 2 →₀ ℕ => ((MvPowerSeries.coeff e (P ψ) : subringInProof_6 p) : ℂ) *
            qParam p τ₁ ^ e 0 * qParam p τ₂ ^ e 1) (Complex.exp (24 * zModFinsuppSingle c ψ τ₁ τ₂))) ∧
      ∀ (σ : subringInProof_6 p ≃+* subringInProof_6 p) (s : ZMod p), s ≠ 0 →
        σ (subringInProof_48 p) = subringInProof_48 p ^ s.val → ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t →
          MvPowerSeries.map σ.toRingHom (P ψ) = P (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  choose P hP hP1 using mvPowerSeriesEqOne_2 c
  refine ⟨P, fun ψ hψ => ⟨hP1 ψ, ?_⟩, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨R, hR0Impl, hR, hsum⟩ := H.summablePos hψ
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine ⟨-(p * log (1 / 2 * R)) / (2 * π), fun τ₁ τ₂ h₁ h₂ => ?_⟩
    have hq : ∀ τ : ℍ, -(p * log (1 / 2 * R)) / (2 * π) < τ.im → ‖qParam p τ‖ ≤ 1 / 2 * R := by
      intro τ hτ
      refine ((norm_qParam_lt_iff hp _ _).2 hτ).le.trans_eq ?_
      rw [← exp_log (x := 1 / 2 * R) (by positivity), log_exp]
      congr 1
      field_simp
    have hx : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ 1 / 2 * R :=
      Fin.forall_fin_two.2 ⟨hq τ₁ h₁, hq τ₂ h₂⟩
    have hxR : ∀ j, ‖![qParam p τ₁, qParam p τ₂] j‖ ≤ R := fun j => (hx j).trans (by linarith)
    have ha : ∀ b : ZMod p, ‖(subringInProof_6 p).subtype (subringInProof_48 p ^ b.val)‖ ≤ 1 := fun b => by
      rw [subringEqZMod, AddChar.norm_apply]
    have hV := hasProdGtExp_2 (y := fun x : ℕ × ZMod p × ℕ =>
        (subringInProof_6 p).subtype (subringInProof_48 p ^ x.2.1.val) *
          corollariesInProof_163 ![qParam p τ₁, qParam p τ₂] (finsuppSingle_26 x)) (fun x => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ha _)).trans (normBoundInProof_43 hxR _))
      (fun x => (rBound_15 hR0Impl.le (by linarith) (finsuppSingleNeZero x)).trans hR) hsum
    have h := (hP ψ).hasSumQExpansion hR0Impl (by norm_num) (by norm_num)
      (summableGt_3 (by norm_num) (by norm_num)) hx
      (fun x => div_nonneg (mul_nonneg (abs_nonneg _) (valueNonneg_161 hR0Impl.le _))
        (by linarith)) (hsum.div_const (1 - R))
      (fun x => expGtSub hR0Impl.le (by linarith) hxR (ha _) (finsuppSingleNeZero x) _) hV
    convert h using 2 with e
    · simp [corollariesInProof_163, mul_assoc]
    · rw [zModFinsuppSingle, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [subringEqZMod, finsuppSingleEqPow]
      simp [mul_assoc]
  · let u : ℕ × ZMod p × ℕ ≃ ℕ × ZMod p × ℕ :=
      (Equiv.refl ℕ).prodCongr ((Equiv.mulLeft₀ s hs).prodCongr (Equiv.refl ℕ))
    refine ((hP ψ).map σ.toRingHom).isomorphicImpl ?_
    convert (hP _).algebraicNumbers_2 u using 2 with x
    obtain ⟨a, b, d⟩ := x
    let g : GL (Fin 2) (ZMod p) := ⟨!![1, 0; 0, s⁻¹], !![1, 0; 0, s],
      by simp [hs, ← Matrix.one_fin_two], by simp [hs, ← Matrix.one_fin_two]⟩
    have hc := (H.2.2 ψ hψ).2.2.2.2.2.2.2.2.2 g (-(((a + 1 : ℕ) : ℤ) * -((d + 1 : ℕ) : ℤ)))
      (matrixZMod_4 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)))
    have hm : (!![1, 0; 0, s⁻¹] : matrixZMod_2 p) * matrixZMod_4 (a + 1 : ℕ) b (-((d + 1 : ℕ) : ℤ)) *
        !![1, 0; 0, s] = matrixZMod_4 (a + 1 : ℕ) (s * b) (-((d + 1 : ℕ) : ℤ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [matrixZMod_4, mul_comm]
      field_simp
    change c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) _ (!![1, 0; 0, s⁻¹] * _ * !![1, 0; 0, s]) = _
      at hc
    rw [hm] at hc
    rw [mvPowerSeriesSubring_2, mvPowerSeriesIdentity_9, toRingHomEqSubring σ hσ, finsuppSingle, ← hc]
    rfl

end LargeGaloisImage.E
