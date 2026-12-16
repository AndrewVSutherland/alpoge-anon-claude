module

public import P.EllipticGaloisImages.AuxiliaryFunctions.DetEqMvPowerSeries3
public import P.EllipticGaloisImages.AuxiliaryFunctions.MvPowerSeriesEqHasSum
public import P.EllipticGaloisImages.AuxiliaryFunctions.ExpEqModularForm2

@[expose] public section

namespace LargeGaloisImage.E
open Corollaries hiding matrixZMod_3 DetModularGroupCondition finsuppSingle iccZMod_3 zModFinsuppSingle zModMatrixZMod iccZMod qParamIccZMod qParamIccZMod_2
  icc modularFormDiscriminant_3 iccZMod_2 iccZModIcc mvPowerSeriesSubring zModStdAddChar_2 mvPolynomialInProof_27 univFilter CoreMatrixZModSubringQParamData

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ℕ × ℕ} {N₀ m₀ : ℕ} {c : matrixZMod_3 p}
  {F : CardZModCondition p → matrixZMod_2 p → ℍ → ℂ} {ψ : CardZModCondition p}

section Sums

variable {R : Type*} [CommRing R] {φ : R →+* ℂ} {x y v w : ℂ} {S T : MvPowerSeries (Fin 2) R}

private def HasSumMvPowerSeriesCondition_2 (φ : R →+* ℂ) (x y : ℂ) (S : MvPowerSeries (Fin 2) R) (v : ℂ) : Prop :=
  HasSum (fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e S) * x ^ e 0 * y ^ e 1) v

private lemma hasSumGtHasAntidiagonal_4 {K : Type*} [RCLike K] {f g : (Fin 2 →₀ ℕ) → K} {a b : K}
    (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun e => ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) (a * b) := by
  have hf' : Summable fun e => ‖f e‖ := summable_norm_iff.mpr hf.summable
  have hg' : Summable fun e => ‖g e‖ := summable_norm_iff.mpr hg.summable
  have h : Summable fun z : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => f z.1 * g z.2 :=
    summable_mul_of_summable_norm hf' hg'
  have h1 := (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := Fin 2 →₀ ℕ)).hasSum_iff.mpr
    (HasSum.mul hf hg h)
  exact h1.sigma fun e =>
    Finset.hasSum (Finset.HasAntidiagonal.antidiagonal e) (fun z => f z.1 * g z.2)

private lemma HasSumMvPowerSeriesCondition_2.monomialMemFinsupp (d : Fin 2 →₀ ℕ) (r : R) :
    HasSumMvPowerSeriesCondition_2 φ x y (MvPowerSeries.monomial d r) (φ r * x ^ d 0 * y ^ d 1) := by
  have h := hasSum_single (f := fun e : Fin 2 →₀ ℕ =>
    φ (MvPowerSeries.coeff e (MvPowerSeries.monomial d r)) * x ^ e 0 * y ^ e 1) d
    (fun e he => by simp [MvPowerSeries.coeff_monomial_ne he])
  simpa [HasSumMvPowerSeriesCondition_2] using h

private lemma HasSumMvPowerSeriesCondition_2.const (r : R) : HasSumMvPowerSeriesCondition_2 φ x y (MvPowerSeries.C r) (φ r) := by
  simpa using HasSumMvPowerSeriesCondition_2.monomialMemFinsupp (φ := φ) (x := x) (y := y) 0 r

private lemma HasSumMvPowerSeriesCondition_2.ackMembership : HasSumMvPowerSeriesCondition_2 φ x y 1 1 := by
  simpa using HasSumMvPowerSeriesCondition_2.const (φ := φ) (x := x) (y := y) 1

private lemma HasSumMvPowerSeriesCondition_2.mvPowerSeries_28 : HasSumMvPowerSeriesCondition_2 φ x y (MvPowerSeries.X 0) x := by
  simpa [← MvPowerSeries.X_def] using
    HasSumMvPowerSeriesCondition_2.monomialMemFinsupp (φ := φ) (x := x) (y := y) (Finsupp.single 0 1) 1

private lemma HasSumMvPowerSeriesCondition_2.mvPowerSeries_31 : HasSumMvPowerSeriesCondition_2 φ x y (MvPowerSeries.X 1) y := by
  simpa [← MvPowerSeries.X_def] using
    HasSumMvPowerSeriesCondition_2.monomialMemFinsupp (φ := φ) (x := x) (y := y) (Finsupp.single 1 1) 1

private lemma HasSumMvPowerSeriesCondition_2.intermediateFieldGt (hS : HasSumMvPowerSeriesCondition_2 φ x y S v) (hT : HasSumMvPowerSeriesCondition_2 φ x y T w) :
    HasSumMvPowerSeriesCondition_2 φ x y (S - T) (v - w) := by
  simpa [HasSumMvPowerSeriesCondition_2, sub_mul] using HasSum.sub hS hT

private lemma HasSumMvPowerSeriesCondition_2.mprInProof {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, HasSumMvPowerSeriesCondition_2 φ x y (S i) (v i)) : HasSumMvPowerSeriesCondition_2 φ x y (∑ i ∈ s, S i) (∑ i ∈ s, v i) := by
  simpa [HasSumMvPowerSeriesCondition_2, Finset.sum_mul] using hasSum_sum h

private lemma HasSumMvPowerSeriesCondition_2.mul (hS : HasSumMvPowerSeriesCondition_2 φ x y S v) (hT : HasSumMvPowerSeriesCondition_2 φ x y T w) :
    HasSumMvPowerSeriesCondition_2 φ x y (S * T) (v * w) := by
  convert hasSumGtHasAntidiagonal_4 hS hT using 1
  unfold HasSumMvPowerSeriesCondition_2
  congr! 2 with e
  rw [MvPowerSeries.coeff_mul, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
  rw [← hz, map_mul]
  simp only [Finsupp.add_apply]
  ring

private lemma HasSumMvPowerSeriesCondition_2.pow (hS : HasSumMvPowerSeriesCondition_2 φ x y S v) (n : ℕ) : HasSumMvPowerSeriesCondition_2 φ x y (S ^ n) (v ^ n) := by
  induction n with
  | zero => simpa using HasSumMvPowerSeriesCondition_2.ackMembership
  | succ n ih => simpa only [pow_succ] using ih.mul hS

private lemma HasSumMvPowerSeriesCondition_2.inlMemInr {ι : Type*} (s : Finset ι) {S : ι → MvPowerSeries (Fin 2) R} {v : ι → ℂ}
    (h : ∀ i ∈ s, HasSumMvPowerSeriesCondition_2 φ x y (S i) (v i)) : HasSumMvPowerSeriesCondition_2 φ x y (∏ i ∈ s, S i) (∏ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using HasSumMvPowerSeriesCondition_2.ackMembership
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma HasSumMvPowerSeriesCondition_2.natAbsMvPolynomial {S : MvPowerSeries (Fin 2) ℤ}
    (h : HasSumMvPowerSeriesCondition_2 (Int.castRingHom ℂ) x y S v) :
    HasSumMvPowerSeriesCondition_2 φ x y (MvPowerSeries.map (Int.castRingHom R) S) v := by
  simpa [HasSumMvPowerSeriesCondition_2] using h

private noncomputable def mvPowerSeries_32 {ι : Type*} (g : ι → (Fin 2 →₀ ℕ)) (a : ι → R) :
    MvPowerSeries (Fin 2) R :=
  Function.extend g a 0

private lemma HasSumMvPowerSeriesCondition_2.surjectiveIffValuation {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    {a : ι → R} (h : HasSum (fun i => φ (a i) * x ^ g i 0 * y ^ g i 1) v) :
    HasSumMvPowerSeriesCondition_2 φ x y (mvPowerSeries_32 g a) v := by
  refine (hg.hasSum_iff fun e he => ?_).mp ?_
  · have h0 : MvPowerSeries.coeff e (mvPowerSeries_32 g a) = 0 :=
      Function.extend_apply' _ _ _ fun h' => he h'
    simp [h0]
  · convert h using 2 with i
    have h0 : MvPowerSeries.coeff (g i) (mvPowerSeries_32 g a) = a i := hg.extend_apply _ _ _
    simp [h0]

private lemma mvPowerSeriesIdentity_21 {ι : Type*} {g : ι → (Fin 2 →₀ ℕ)} (hg : Function.Injective g)
    (a : ι → R) (σ : R →+* R) :
    MvPowerSeries.map σ (mvPowerSeries_32 g a) = mvPowerSeries_32 g fun i => σ (a i) := by
  ext e
  rw [MvPowerSeries.coeff_map]
  by_cases he : ∃ i, g i = e
  · obtain ⟨i, rfl⟩ := he
    exact (congrArg σ (hg.extend_apply _ _ _)).trans
      (hg.extend_apply (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) i).symm
  · exact ((congrArg σ (Function.extend_apply' _ _ _ he)).trans (map_zero σ)).trans
      (Function.extend_apply' (fun i => σ (a i)) (0 : (Fin 2 →₀ ℕ) → R) _ he).symm

private lemma summableInProof_7 {f g : (Fin 2 →₀ ℕ) → ℝ} (hf : ∀ e, 0 ≤ f e)
    (hg : ∀ e, 0 ≤ g e) {M : ℝ} (hM : M ≤ 1 / 2) (hS : HasSum f M)
    (hrec : ∀ e, g e ≤ (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2) : Summable g := by
  classical
  have prodMulDistribHprod : ∀ d : Fin 2 →₀ ℕ, ∑ e ∈ Finset.Iic d, g e ≤ 2 := by
    intro d
    obtain ⟨g', hg'⟩ : ∃ g' : (Fin 2 →₀ ℕ) → ℝ, ∀ e, g' e = if e ≤ d then g e else 0 :=
      ⟨_, fun _ => rfl⟩
    have hg0 : ∀ e, 0 ≤ g' e := fun e => by
      rw [hg']
      split_ifs
      exacts [hg e, le_rfl]
    have hs : HasSum g' (∑ e ∈ Finset.Iic d, g' e) :=
      hasSum_sum_of_ne_finset_zero fun e he => by simp [hg', Finset.mem_Iic.not.mp he]
    rw [Finset.sum_congr rfl fun e he => show g' e = g e by simp [hg', Finset.mem_Iic.mp he]] at hs
    have hc := sum_le_hasSum (Finset.Iic d) (fun e _ => Finset.sum_nonneg fun z _ =>
      mul_nonneg (hf z.1) (hg0 z.2)) (hasSumGtHasAntidiagonal_4 hS hs)
    have hc' : ∑ e ∈ Finset.Iic d, ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e, f z.1 * g z.2 ≤
        M * ∑ e ∈ Finset.Iic d, g e := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun e he =>
        Finset.sum_congr rfl fun z hz => ?_) hc
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      have hz2 : z.2 ≤ d := le_trans (hz ▸ le_add_self) (Finset.mem_Iic.mp he)
      simp [hg', hz2]
    have h2 := Finset.sum_le_sum fun e (_ : e ∈ Finset.Iic d) => hrec e
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq'] at h2
    simp only [Finset.mem_Iic, zero_le, ite_true] at h2
    have h3 : 0 ≤ ∑ e ∈ Finset.Iic d, g e := Finset.sum_nonneg fun e _ => hg e
    nlinarith
  refine summable_of_sum_le hg (c := 2) fun s => ?_
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun e he => ?_)
    fun e _ _ => hg e) (prodMulDistribHprod (s.sup id))
  exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) he)

private lemma summableGtMvPowerSeries (hST : S * T = 1) {M : ℝ} (hM : M ≤ 1 / 2)
    (hS : HasSum (fun e : Fin 2 →₀ ℕ =>
      ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖) M) :
    Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  classical
  have hT : T = 1 + (1 - S) * T := by rw [sub_mul, hST]; ring
  refine Summable.of_norm (summableInProof_7 (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _) hM hS fun e => ?_)
  have he : φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 = (if e = 0 then 1 else 0) +
      ∑ z ∈ Finset.HasAntidiagonal.antidiagonal e,
        (φ (MvPowerSeries.coeff z.1 (1 - S)) * x ^ z.1 0 * y ^ z.1 1) *
          (φ (MvPowerSeries.coeff z.2 T) * x ^ z.2 0 * y ^ z.2 1) := by
    conv_lhs => rw [hT, map_add, map_add, add_mul, add_mul, MvPowerSeries.coeff_mul, map_sum,
      Finset.sum_mul, Finset.sum_mul]
    congr 1
    · rw [MvPowerSeries.coeff_one]
      split_ifs with h0 <;> simp [h0]
    · refine Finset.sum_congr rfl fun z hz => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hz
      rw [← hz, map_mul]
      simp only [Finsupp.add_apply]
      ring
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (le_of_eq ?_)))
  · split_ifs <;> simp
  · exact Finset.sum_congr rfl fun z _ => norm_mul _ _

private lemma normLeSummable (hST : S * T = 1) (h1 : MvPowerSeries.constantCoeff S = 1)
    {z : ℂ} (hz : z ≠ 0) (hS : HasSumMvPowerSeriesCondition_2 φ z z S v) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : ℂ, ‖x‖ ≤ δ → ‖y‖ ≤ δ →
      Summable fun e : Fin 2 →₀ ℕ => φ (MvPowerSeries.coeff e T) * x ^ e 0 * y ^ e 1 := by
  have hρ : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hw := (summable_norm_iff.mpr (HasSumMvPowerSeriesCondition_2.ackMembership.intermediateFieldGt hS).summable).hasSum
  set M := ∑' e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  set ε : ℝ := 1 / (2 * (M + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hSubMemPow : ε ≤ 1 := by rw [hε, div_le_one (by positivity)]; linarith
  refine ⟨ε * ‖z‖, by positivity, fun x y hx hy => ?_⟩
  have hle : ∀ e : Fin 2 →₀ ℕ, ‖φ (MvPowerSeries.coeff e (1 - S)) * x ^ e 0 * y ^ e 1‖ ≤
      ε * ‖φ (MvPowerSeries.coeff e (1 - S)) * z ^ e 0 * z ^ e 1‖ := by
    intro e
    by_cases he : e = 0
    · simp [he, h1]
    have hn : e 0 + e 1 ≠ 0 := fun h => he (by
      ext i
      fin_cases i <;> simp <;> omega)
    have hpowImpl : ε ^ (e 0 + e 1) ≤ ε := pow_le_of_le_one hε0.le hSubMemPow hn
    simp only [norm_mul, norm_pow]
    calc _ ≤ ‖φ (MvPowerSeries.coeff e (1 - S))‖ * (ε * ‖z‖) ^ e 0 * (ε * ‖z‖) ^ e 1 := by gcongr
      _ = ε ^ (e 0 + e 1) * (‖φ (MvPowerSeries.coeff e (1 - S))‖ * ‖z‖ ^ e 0 * ‖z‖ ^ e 1) := by
        ring
      _ ≤ _ := by gcongr
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle (hw.mul_left ε).summable
  refine summableGtMvPowerSeries hST ?_ hs.hasSum
  refine (hasSum_le hle hs.hasSum (hw.mul_left ε)).trans ?_
  rw [hε, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

end Sums

private lemma qParamIdentity (z : ℂ) : qParam 1 z = qParam p z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

private lemma qParamBound {δ : ℝ} (hδ : 0 < δ) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im → ‖qParam 1 (τ : ℂ)‖ ≤ δ := by
  refine ⟨-Real.log δ / (2 * π), fun τ hτ => ?_⟩
  rw [norm_qParam, ← Real.exp_log hδ, Real.exp_le_exp, div_one]
  rw [div_lt_iff₀ (by positivity)] at hτ
  simp only [UpperHalfPlane.coe_im]
  linarith

private lemma existsMvPowerSeriesCastRingHom (p : ℕ) [Fact p.Prime] :
    ∃ (B : ℕ → MvPowerSeries (Fin 2) ℤ) (Y : ℝ), ∀ τ₁ τ₂ : ℍ, Y < τ₁.im → Y < τ₂.im →
      modularFormDiscriminant τ₁ ≠ modularFormDiscriminant τ₂ → ∀ a, p ∣ a → HasSumMvPowerSeriesCondition_2 (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
        ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂))) := by
  obtain ⟨u, hu1, hu⟩ := mvPowerSeriesEqHasSum
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hinv : u * MvPowerSeries.invOfUnit u 1 = 1 := MvPowerSeries.mul_invOfUnit u 1 hu1
  obtain ⟨v₀, hv₀, -⟩ := hu I I
  obtain ⟨δ, hδ, hsum⟩ := normLeSummable (φ := Int.castRingHom ℂ) hinv hu1
    (Complex.exp_ne_zero _) hv₀
  obtain ⟨Y, hY⟩ := qParamBound hδ
  refine ⟨fun a => (∑ i ∈ Finset.range (a / p),
      (MvPowerSeries.X 1 ^ p) ^ i * (MvPowerSeries.X 0 ^ p) ^ (a / p - 1 - i)) *
    mvPowerSeries_32 (fun e : Fin 2 →₀ ℕ => p • e)
      (fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1)), Y,
    fun τ₁ τ₂ h₁ h₂ hj a ha => ?_⟩
  obtain ⟨k, rfl⟩ := ha
  obtain ⟨v, hvImpl, hOneBound_32⟩ := hu τ₁ τ₂
  obtain ⟨w, hw⟩ := hsum _ _ (hY τ₁ h₁) (hY τ₂ h₂)
  have hvw : v * w = 1 := by
    have h := HasSumMvPowerSeriesCondition_2.mul (φ := Int.castRingHom ℂ) hvImpl hw
    rw [hinv] at h
    exact HasSum.unique h HasSumMvPowerSeriesCondition_2.ackMembership
  rw [qParamIdentity (p := p), qParamIdentity (p := p)] at hw hOneBound_32
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  generalize qParam p (τ₁ : ℂ) = x at *
  generalize qParam p (τ₂ : ℂ) = y at *
  have hW := HasSumMvPowerSeriesCondition_2.surjectiveIffValuation (φ := Int.castRingHom ℂ) (x := x) (y := y) (v := w)
    (g := fun e : Fin 2 →₀ ℕ => p • e) (smul_right_injective _ hp)
    (a := fun e => MvPowerSeries.coeff e (MvPowerSeries.invOfUnit u 1))
    (by simpa [pow_mul] using hw)
  have hG := HasSumMvPowerSeriesCondition_2.mprInProof (φ := Int.castRingHom ℂ) (x := x) (y := y) (Finset.range k)
    fun i _ => ((HasSumMvPowerSeriesCondition_2.mvPowerSeries_31.pow p).pow i).mul ((HasSumMvPowerSeriesCondition_2.mvPowerSeries_28.pow p).pow (k - 1 - i))
  simp only [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hp)]
  convert hG.mul hW using 1
  have hNeInProof : (x * y) ^ p * (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (mul_ne_zero hT₁ hT₂)) (sub_ne_zero.mpr hj)
  rw [div_eq_iff hNeInProof, mul_pow, hOneBound_32, pow_mul, pow_mul, ← geom_sum₂_mul]
  linear_combination
    -(∑ i ∈ Finset.range k, (y ^ p) ^ i * (x ^ p) ^ (k - 1 - i)) * (y ^ p - x ^ p) * hvw

private lemma DetModularGroupCondition.finsuppSingleNonneg_2 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    {a d : ℕ} (ha : 0 < a) (hd : 0 < d) (b : ZMod p) : 0 ≤ finsuppSingle c ψ a b d := by
  obtain ⟨-, -, hallImpl⟩ := H
  obtain ⟨-, -, -, hlowImpl, -, -, fMembership, -⟩ := hallImpl ψ hψ
  unfold finsuppSingle
  rw [← Nat.cast_mul]
  rcases le_or_gt (a * d) m₀ with h | h
  · have h1 := (fMembership (a * d) (matrixZMod_4 a b d) (Nat.mul_pos ha hd) h
      (by simp [matrixZMod_4, Matrix.det_fin_two])).1
    have h2 : 0 ≤ wt t.1 t.2 ψ (matrixZMod_4 a b d) (a * d : ℕ) := by
      unfold wt
      positivity
    have h3 : (0 : ℝ) ≤ c ψ (-((a * d : ℕ) : ℤ)) (matrixZMod_4 a b d) := le_trans (by positivity) h1
    exact_mod_cast h3
  · exact (hlowImpl _ _ (by omega)).ge

private lemma DetModularGroupCondition.iccIdentity_4 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) :
    icc c ψ m₀ = ∑ a ∈ Finset.Icc 1 m₀, ∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * finsuppSingle c ψ a b d else 0 := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨-, -, hallImpl⟩ := H
  obtain ⟨-, -, -, hlowImpl, -⟩ := hallImpl ψ hψ
  have h1 : ∀ a ∈ Finset.Icc 1 m₀, (∑ d ∈ Finset.Icc 1 m₀, ∑ b : ZMod p,
      if a = d ∧ p ∣ a ∧ b = 0 then 24 * finsuppSingle c ψ a b d else 0) =
      if p ∣ a then 24 * c ψ (-(a : ℤ) ^ 2) 0 else 0 := by
    intro a ha
    rw [Finset.sum_eq_single_of_mem a ha fun d _ hd => by simp [hd.symm]]
    split_ifs with hpa
    · have h0 : matrixZMod_4 (a : ℤ) (0 : ZMod p) a = 0 := by
        have : (a : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff a p).mpr hpa
        ext i j
        fin_cases i <;> fin_cases j <;> simp [matrixZMod_4, this]
      simp [hpa, finsuppSingle, h0, sq]
    · simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, icc, Finset.mul_sum]
  symm
  refine Finset.sum_bij_ne_zero (fun a _ _ => a / p) (fun a ha _ => ?_)
    (fun a ha _ a' ha' _ h => ?_) (fun k hk hk0Impl => ?_) (fun a ha _ => ?_)
  · obtain ⟨ha, k, rfl⟩ := Finset.mem_filter.mp ha
    rw [Finset.mem_Icc] at ha ⊢
    rw [Nat.mul_div_cancel_left k hp]
    refine ⟨Nat.pos_of_mul_pos_left ha.1, le_trans (Nat.le_mul_of_pos_left k hp) ha.2⟩
  · rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2, h,
      Nat.mul_div_cancel' (Finset.mem_filter.mp ha').2]
  · rw [Finset.mem_Icc] at hk
    refine ⟨p * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp hk.1, ?_⟩,
      dvd_mul_right _ _⟩, hk0Impl, Nat.mul_div_cancel_left k hp⟩
    by_contra hlt
    refine hk0Impl ?_
    rw [hlowImpl _ _ ?_, mul_zero]
    have h2 : (m₀ : ℤ) < (p * k : ℕ) := by exact_mod_cast not_le.mp hlt
    nlinarith [Int.natCast_nonneg m₀]
  · rw [Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2]

private lemma DetModularGroupCondition.finsuppSingleIdentity_6 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    {s : ZMod p} (hs : s ≠ 0) (a d : ℤ) (b : ZMod p) :
    finsuppSingle c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) a (b * s) d =
      finsuppSingle c ψ a b d := by
  obtain ⟨-, -, hallImpl⟩ := H
  obtain ⟨-, -, -, -, -, -, -, -, -, hconj⟩ := hallImpl ψ hψ
  have h1 : (!![1, 0; 0, s⁻¹] : matrixZMod_2 p) * !![1, 0; 0, s] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h2 : (!![1, 0; 0, s] : matrixZMod_2 p) * !![1, 0; 0, s⁻¹] = 1 := by
    simp [hs, Matrix.one_fin_two]
  have h := hconj ⟨_, _, h1, h2⟩ (-(a * d)) (matrixZMod_4 a b d)
  have h3 : (!![1, 0; 0, s⁻¹] : matrixZMod_2 p) * matrixZMod_4 a b d * !![1, 0; 0, s] = matrixZMod_4 a (b * s) d := by
    simp [matrixZMod_4, mul_comm (s⁻¹), hs]
  unfold finsuppSingle
  rw [← h, ← h3]
  rfl

private lemma DetModularGroupCondition.addIdentity_625 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t) {s : ZMod p} (hs : s ≠ 0) (k l) :
    (coeffEqSupport k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) + ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)
      (Option.map (· * s) l) = (coeffEqSupport k c ψ + ext k ψ N₀) l := congrArg₂ (· + ·) (H.mulIdentity_838 hψ hs k l) (mulIdentity_786 hs k l)

private lemma DetModularGroupCondition.mulIdentity_606 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    {s : ZMod p} (hs : s ≠ 0) (k : Fin 2) :
    iccZModIcc k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ N₀ = iccZModIcc k c ψ m₀ N₀ := by
  have hdetImpl := hψ.conj hs
  have h1 : iccZMod k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ =
      iccZMod k c ψ m₀ := by
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    exact Finset.sum_congr rfl fun b _ => congrArg _ (H.finsuppSingleIdentity_6 hψ hs a d b)
  have h2 : icc c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = icc c ψ m₀ := by
    rw [H.iccIdentity_4 hdetImpl, H.iccIdentity_4 hψ]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
    rw [← Equiv.sum_comp (Equiv.mulRight₀ s hs)]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Equiv.mulRight₀_apply, H.finsuppSingleIdentity_6 hψ hs, mul_eq_zero, hs, or_false]
  have h3 := matrixIdentity_744 hs (H.addIdentity_625 hψ hs k)
  rw [iccZModIcc, iccZModIcc, h1, h2, h3]

private noncomputable def mvPowerSeries_30 (B : ℕ → MvPowerSeries (Fin 2) ℤ) (c : matrixZMod_3 p)
    (ψ : CardZModCondition p) (m₀ : ℕ) : MvPowerSeries (Fin 2) ℤ :=
  ∏ a ∈ Finset.Icc 1 m₀, ∏ d ∈ Finset.Icc 1 m₀, ∏ b : ZMod p,
    if a = d ∧ p ∣ a ∧ b = 0 then B a ^ (24 * finsuppSingle c ψ a b d).toNat else 1

private lemma DetModularGroupCondition.mulIdentity_593 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    {s : ZMod p} (hs : s ≠ 0) (B : ℕ → MvPowerSeries (Fin 2) ℤ) :
    mvPowerSeries_30 B c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) m₀ = mvPowerSeries_30 B c ψ m₀ := by
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun d _ => ?_
  rw [← Equiv.prod_comp (Equiv.mulRight₀ s hs)]
  refine Finset.prod_congr rfl fun b _ => ?_
  simp only [Equiv.mulRight₀_apply, H.finsuppSingleIdentity_6 hψ hs, mul_eq_zero, hs, or_false]

private lemma sumEqProd_4 {ι : Type*} (s : Finset ι) {J : ℂ} (hJImpl : J ≠ 0) (n : ι → ℤ) :
    J ^ (∑ i ∈ s, n i) = ∏ i ∈ s, J ^ n i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hJImpl, ih]

private lemma DetModularGroupCondition.subringSubtype_5 (H : DetModularGroupCondition t N₀ m₀ c F) (hψ : ψ.subalgebraInProof t)
    {B : ℕ → MvPowerSeries (Fin 2) ℤ} {τ₁ τ₂ : ℍ} {J : ℂ} (hJImpl : J ≠ 0)
    (hB : ∀ a, p ∣ a → HasSumMvPowerSeriesCondition_2 (Int.castRingHom ℂ) (qParam p τ₁) (qParam p τ₂) (B a)
      ((qParam p τ₂ ^ a - qParam p τ₁ ^ a) / J)) :
    HasSumMvPowerSeriesCondition_2 (subringInProof_6 p).subtype (qParam p τ₁) (qParam p τ₂)
      (mvPowerSeriesSubring c ψ m₀ * MvPowerSeries.map (Int.castRingHom _) (mvPowerSeries_30 B c ψ m₀))
      (iccZMod_3 c ψ m₀ τ₁ τ₂ ^ 24 / J ^ icc c ψ m₀) := by
  rw [H.iccIdentity_4 hψ, iccZMod_3, mvPowerSeriesSubring, mvPowerSeries_30]
  simp only [sumEqProd_4 _ hJImpl, map_prod, ← Finset.prod_pow, ← Finset.prod_div_distrib,
    ← Finset.prod_mul_distrib]
  refine HasSumMvPowerSeriesCondition_2.inlMemInr _ fun a ha => HasSumMvPowerSeriesCondition_2.inlMemInr _ fun d hd => HasSumMvPowerSeriesCondition_2.inlMemInr _ fun b _ => ?_
  have h0 := H.finsuppSingleNonneg_2 hψ (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hd).1 b
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
  have hn' : (24 * (n : ℤ)).toNat = n * 24 := by omega
  rw [hn, hn', zpow_natCast, ← pow_mul]
  split_ifs with h
  · obtain ⟨rfl, hpa, rfl⟩ := h
    have h1 : J ^ (24 * (n : ℤ)) = J ^ (n * 24) := by
      rw [← zpow_natCast]
      congr 1
      push_cast
      ring
    rw [one_mul, h1, ← div_pow, AddChar.map_zero_eq_one, one_mul]
    exact ((hB a hpa).pow _).natAbsMvPolynomial
  · have h1 : (subringInProof_6 p).subtype (subringInProof_48 p ^ b.val) = ZMod.stdAddChar b := by
      rw [map_pow]
      change ZMod.stdAddChar (1 : ZMod p) ^ b.val = _
      rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
    rw [map_one, mul_one, zpow_zero, div_one, ← h1]
    exact ((HasSumMvPowerSeriesCondition_2.mvPowerSeries_31.pow d).intermediateFieldGt ((HasSumMvPowerSeriesCondition_2.const _).mul (HasSumMvPowerSeriesCondition_2.mvPowerSeries_28.pow a))).pow _

omit [Fact p.Prime] in
private lemma toNatEqPow_3 {T : ℂ} (hT : T ≠ 0) {A : ℕ} {α e o : ℤ}
    (h : 24 * α - o - p * e ≤ A) :
    T ^ (A - (24 * α - o - p * e)).toNat * T ^ (-o) =
      T ^ A * (T ^ (-α)) ^ 24 * (T ^ p) ^ e := by
  simp only [← zpow_natCast, ← _root_.zpow_mul, ← zpow_add₀ hT]
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr h)]
  congr 1
  push_cast
  ring

private lemma qParamEqIccZMod {A : ℕ} (hA : ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A) (τ₁ τ₂ : ℍ) :
    (qParam p τ₁ * qParam p τ₂) ^ A * modularFormDiscriminant_3 c ψ m₀ N₀ τ₁ τ₂ =
      iccZMod_3 c ψ m₀ τ₁ τ₂ ^ 24 /
          ((qParam p τ₁ * qParam p τ₂) ^ p * (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂)) ^ icc c ψ m₀ *
        ((p : ℂ) ^ (12 * coeffEqSupport 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
          qParam p τ₁ ^ (A - iccZModIcc 0 c ψ m₀ N₀).toNat *
          qParam p τ₂ ^ (A - iccZModIcc 1 c ψ m₀ N₀).toNat) *
        Complex.exp (24 * zModFinsuppSingle c ψ τ₁ τ₂) *
        (qParam p τ₁ ^ (-matrixInProof_298 (coeffEqSupport 0 c ψ + ext 0 ψ N₀)) * zModMatrix_3 (coeffEqSupport 0 c ψ + ext 0 ψ N₀) τ₁ *
          (qParam p τ₂ ^ (-matrixInProof_298 (coeffEqSupport 1 c ψ + ext 1 ψ N₀)) * zModMatrix_3 (coeffEqSupport 1 c ψ + ext 1 ψ N₀) τ₂)) := by
  have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
  have k₁ := eq_div_of_mul_eq (zpow_ne_zero (icc c ψ m₀) (pow_ne_zero p hT₁))
    (toNatEqPow_3 hT₁ (hA 0)).symm
  have k₂ := eq_div_of_mul_eq (zpow_ne_zero (icc c ψ m₀) (pow_ne_zero p hT₂))
    (toNatEqPow_3 hT₂ (hA 1)).symm
  have hexpImpl : Complex.exp (24 * zModFinsuppSingle c ψ τ₁ τ₂) = Complex.exp (zModFinsuppSingle c ψ τ₁ τ₂) ^ 24 := by
    rw [← Complex.exp_nat_mul, Nat.cast_ofNat]
  rw [modularFormDiscriminant_3, qParamIccZMod, hexpImpl, iccZModIcc, iccZModIcc, mul_pow (qParam p (τ₁ : ℂ)) _ p, mul_zpow,
    mul_zpow, qParamInProof, qParamInProof]
  simp only [mul_div_assoc, mul_pow]
  generalize (qParam p (τ₁ : ℂ) ^ p) ^ icc c ψ m₀ = a₁ at *
  generalize (qParam p (τ₂ : ℂ) ^ p) ^ icc c ψ m₀ = a₂ at *
  generalize (modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂) ^ icc c ψ m₀ = a₃
  generalize zModMatrix_3 (coeffEqSupport 0 c ψ + ext 0 ψ N₀) τ₁ = b₁
  generalize zModMatrix_3 (coeffEqSupport 1 c ψ + ext 1 ψ N₀) τ₂ = b₂
  linear_combination ((p : ℂ) ^ (12 * coeffEqSupport 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none) *
    iccZMod_3 c ψ m₀ τ₁ τ₂ ^ 24 * Complex.exp (zModFinsuppSingle c ψ τ₁ τ₂) ^ 24 * b₁ * b₂ / a₃) *
    congr($k₁ * $k₂)

theorem DetModularGroupCondition.detEqMvPowerSeries (H : DetModularGroupCondition t N₀ m₀ c F) (_ht : t ≠ 0) {A : ℕ}
    (hA : ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → ∀ k, iccZModIcc k c ψ m₀ N₀ ≤ A) :
    ∃ G : CardZModCondition p → MvPowerSeries (Fin 2) (subringInProof_6 p),
      (∀ ψ : CardZModCondition p, ψ.subalgebraInProof t → HasSumMvPowerSeriesCondition A (modularFormDiscriminant_3 c ψ m₀ N₀) (mvPowerSeriesSubring c ψ m₀ * G ψ)) ∧
      ∀ (σ : subringInProof_6 p ≃+* subringInProof_6 p) (s : ZMod p), s ≠ 0 →
        σ (subringInProof_48 p) = subringInProof_48 p ^ s.val → ∀ ψ : CardZModCondition p, ψ.subalgebraInProof t →
          MvPowerSeries.map σ.toRingHom (G ψ) = G (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) := by
  obtain ⟨P, hP, subringInProof_502⟩ := H.detEqMvPowerSeries_2
  obtain ⟨V, hV, hMvPowerSeries_12⟩ := powerSeriesIdentity_15 (p := p)
  obtain ⟨B, Y, hB⟩ := existsMvPowerSeriesCastRingHom p
  refine ⟨fun ψ => MvPowerSeries.map (Int.castRingHom _) (mvPowerSeries_30 B c ψ m₀) *
      MvPowerSeries.map (Int.castRingHom _)
        (MvPowerSeries.C ((p : ℤ) ^ (12 * coeffEqSupport 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none)) *
          MvPowerSeries.X 0 ^ (A - iccZModIcc 0 c ψ m₀ N₀).toNat *
          MvPowerSeries.X 1 ^ (A - iccZModIcc 1 c ψ m₀ N₀).toNat) * P ψ *
      (mvPowerSeries_32 (Finsupp.single 0) (fun n => PowerSeries.coeff n (V (coeffEqSupport 0 c ψ + ext 0 ψ N₀))) *
        mvPowerSeries_32 (Finsupp.single 1) (fun n => PowerSeries.coeff n (V (coeffEqSupport 1 c ψ + ext 1 ψ N₀)))),
    fun ψ hψ => ?_, fun σ s hs hσ ψ hψ => ?_⟩
  · obtain ⟨-, Y', hY'⟩ := hP ψ hψ
    refine ⟨max Y Y', fun τ₁ τ₂ h₁ h₂ hj => ?_⟩
    rw [max_lt_iff] at h₁ h₂
    have hT₁ : qParam p (τ₁ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hT₂ : qParam p (τ₂ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    have hj' : modularFormDiscriminant τ₁ - modularFormDiscriminant τ₂ ≠ 0 := sub_ne_zero.mpr hj
    have e₁ := H.subringSubtype_5 hψ (mul_ne_zero (pow_ne_zero p (mul_ne_zero hT₁ hT₂)) hj')
      (hB τ₁ τ₂ h₁.1 h₂.1 hj)
    have e₂ := (((HasSumMvPowerSeriesCondition_2.const (x := qParam p τ₁) (y := qParam p τ₂)
      ((p : ℤ) ^ (12 * coeffEqSupport 0 c ψ none + 12 * ext 0 ψ N₀ none + 12 * ext 1 ψ N₀ none))).mul
      (HasSumMvPowerSeriesCondition_2.mvPowerSeries_28.pow (A - iccZModIcc 0 c ψ m₀ N₀).toNat)).mul
      (HasSumMvPowerSeriesCondition_2.mvPowerSeries_31.pow (A - iccZModIcc 1 c ψ m₀ N₀).toNat)).natAbsMvPolynomial
      (φ := (subringInProof_6 p).subtype)
    have e₃ : HasSumMvPowerSeriesCondition_2 (subringInProof_6 p).subtype _ _ (P ψ) _ := hY' τ₁ τ₂ h₁.2 h₂.2
    have e₄ := HasSumMvPowerSeriesCondition_2.surjectiveIffValuation (φ := (subringInProof_6 p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (0 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (coeffEqSupport 0 c ψ + ext 0 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₁)
    have e₅ := HasSumMvPowerSeriesCondition_2.surjectiveIffValuation (φ := (subringInProof_6 p).subtype) (x := qParam p τ₁)
      (y := qParam p τ₂) (Finsupp.single_injective (1 : Fin 2))
      (a := fun n => PowerSeries.coeff n (V (coeffEqSupport 1 c ψ + ext 1 ψ N₀)))
      (by simpa [-_root_.zpow_neg] using (hV _).2 τ₂)
    have e := ((e₁.mul e₂).mul e₃).mul (e₄.mul e₅)
    simp only [mul_assoc (mvPowerSeriesSubring c ψ m₀)] at e
    rw [qParamEqIccZMod (hA ψ hψ)]
    rw [map_pow (Int.castRingHom ℂ), map_natCast] at e
    exact e
  · have hint : ∀ S : MvPowerSeries (Fin 2) ℤ, MvPowerSeries.map σ.toRingHom
        (MvPowerSeries.map (Int.castRingHom (subringInProof_6 p)) S) =
        MvPowerSeries.map (Int.castRingHom (subringInProof_6 p)) S := fun S => by
      ext e
      simp
    have hVc : ∀ k, (fun n => σ.toRingHom (PowerSeries.coeff n (V (coeffEqSupport k c ψ + ext k ψ N₀)))) =
        fun n => PowerSeries.coeff n (V (coeffEqSupport k c (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) +
          ext k (!![1, 0; 0, s⁻¹] * ψ * !![1, 0; 0, s]) N₀)) := fun k => by
      funext n
      rw [← hMvPowerSeries_12 σ s hs hσ _ _ (H.addIdentity_625 hψ hs k), PowerSeries.coeff_map]
    rw [map_mul, map_mul, map_mul, hint, hint, subringInProof_502 σ s hs hσ ψ hψ,
      map_mul (MvPowerSeries.map σ.toRingHom),
      mvPowerSeriesIdentity_21 (Finsupp.single_injective _), mvPowerSeriesIdentity_21 (Finsupp.single_injective _),
      hVc, hVc]
    simp only [H.mulIdentity_606 hψ hs, H.mulIdentity_593 hψ hs, show coeffEqSupport 0 c _ none = _ from H.mulIdentity_838 hψ hs 0 none,
      fun k => show ext k _ N₀ none = _ from mulIdentity_786 (ψ := ψ) hs k none]

end LargeGaloisImage.E
