module
public import P.EllipticGaloisImages.WeilRepresentationForms.NatDegreeIdentity
public import P.EllipticGaloisImages.WeilRepresentationForms.SumIdentity
import P.EllipticGaloisImages.WeilRepresentationForms.ToFunCoeff

@[expose] public section

namespace Corollaries

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [InvolutiveNeg ι] {H H' : ι → ι → ℂ} {v w : ι → ℂ}

private def corollariesInProof_200 (Z X : ι) : ℂ := (if X = Z then 1 else 0) - if X = -Z then 1 else 0

private theorem sumEqSub_2 (Z : ι) (w : ι → ℂ) : ∑ X, corollariesInProof_200 Z X * w X = w Z - w (-Z) := by
  simp [corollariesInProof_200, sub_mul, Finset.sum_sub_distrib]

private theorem matrixIffSum_2 (hH : ∀ Z, H (-Z) = H Z) (hvImpl : ∀ Z, v (-Z) = v Z) :
    (Matrix.of fun Z X => H Z X + corollariesInProof_200 Z X) *ᵥ w = v ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have key : ∀ Z, ((Matrix.of fun Z X => H Z X + corollariesInProof_200 Z X) *ᵥ w) Z =
      ∑ X, H Z X * w X + (w Z - w (-Z)) := fun Z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      sumEqSub_2]
  refine ⟨fun h => ?_, fun h => funext fun Z => by rw [key, h.2, h.1, sub_self, add_zero]⟩
  have h1 : ∀ Z, ∑ X, H Z X * w X + (w Z - w (-Z)) = v Z := fun Z =>
    (key Z).symm.trans (congrFun h Z)
  have h2 : ∀ X, w (-X) = w X := fun X => by
    have ha := h1 X
    have hb := h1 (-X)
    rw [hH, hvImpl, neg_neg] at hb
    linear_combination (hb - ha) / 2
  exact ⟨h2, fun Z => by simpa [h2] using h1 Z⟩

private theorem wEqZero_8 (hH : ∀ Z, H (-Z) = H Z) :
    (Matrix.of fun Z X => H Z X + corollariesInProof_200 Z X).det ≠ 0 ↔
      ∀ w : ι → ℂ, (∀ X, w (-X) = w X) → (∀ Z, ∑ X, H Z X * w X = 0) → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [matrixIffSum_2 (v := 0) hH fun _ => rfl, Pi.zero_apply]
  push Not
  exact ⟨fun h w h1 h2 => by_contra fun h0 => (h w h0 h1).elim fun Z hZImpl => hZImpl (h2 Z),
    fun h w h0 h1 => by_contra fun hn => h0 (h w h1 (by simpa using hn))⟩

private theorem matrixIffSum (hH : ∀ Z, H (-Z) = H Z) (hvImpl : ∀ Z, v (-Z) = v Z)
    (hD : (Matrix.of fun Z X => H Z X + corollariesInProof_200 Z X).det ≠ 0) :
    (Matrix.of fun Z X => H Z X + corollariesInProof_200 Z X)⁻¹ *ᵥ v = w ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have hu := isUnit_iff_ne_zero.mpr hD
  rw [← matrixIffSum_2 hH hvImpl]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem matrixNeZero_53 (hH : ∀ Z, H (-Z) = H Z) (hHImpl : ∀ Z, H' (-Z) = H' Z)
    (L : (ι → ℂ) → ι → ℂ) (hL : ∀ w Z, ∑ X, H' Z X * w X = ∑ X, H Z X * L w X)
    (heven : ∀ w, (∀ X, w (-X) = w X) → ∀ X, L w (-X) = L w X) (hinj : ∀ w, L w = 0 → w = 0)
    (hD : (Matrix.of fun Z X => H Z X + corollariesInProof_200 Z X).det ≠ 0) :
    (Matrix.of fun Z X => H' Z X + corollariesInProof_200 Z X).det ≠ 0 :=
  (wEqZero_8 hHImpl).mpr fun w hw h0 =>
    hinj w ((wEqZero_8 hH).mp hD _ (heven w hw) fun Z => (hL w Z).symm.trans (h0 Z))

end Linear

section IsOpenInterPreimageIsOpenComplTheory

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℍ → ℂ} {V : ι → ℍ → ℂ}

private theorem mDiffGtMatrix (hM : ∀ i k, MDiff (M i k)) :
    MDiff fun τ : ℍ => (Matrix.of fun i k => M i k τ).det := by
  have : (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, M (σ i) i := by
    funext τ
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact MDifferentiable.sum fun σ _ =>
    mdifferentiable_const.mul (MDifferentiable.prod fun i _ => hM _ _)

private theorem mDifferentiableAtGtMatrix (hM : ∀ i k, MDiff (M i k)) (hV : ∀ i, MDiff (V i))
    (k : ι) {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) τ := by
  have : (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) =
      (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det)⁻¹ *
        fun τ : ℍ => (Matrix.of fun i l => (if l = k then V i else M i l) τ).det := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul,
      Pi.mul_apply, Pi.inv_apply]
    congr 2
    ext i l
    by_cases h : l = k <;> simp [h]
  rw [this]
  refine ((mDiffGtMatrix hM τ).inv hτ).mul (mDiffGtMatrix (fun i l => ?_) τ)
  split_ifs
  exacts [hV i, hM i l]

end IsOpenInterPreimageIsOpenComplTheory

section Series

open Function.Periodic

private theorem hasSumGtPow {c : ℤ → ℂ} {A K : ℕ} (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0)
    (hAK : A ≤ K) {q s : ℂ} (h : HasSum (fun n : ℕ => c ((n : ℤ) - A) * q ^ n) (q ^ A * s)) :
    HasSum (fun n : ℕ => c ((n : ℤ) - K) * q ^ n) (q ^ K * s) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAK
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  refine (hasSum_nat_add_iff' B).mp ?_
  rw [hz, sub_zero]
  convert h.mul_left (q ^ B) using 1
  · funext n
    rw [show ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A by push_cast; ring, pow_add]
    ring
  · ring

private theorem hasSumGtPow_2 {N : ℕ} (hN : 0 < N) {u : ℕ → ℂ} {q s : ℂ}
    (h : HasSum (fun k => u k * (q ^ N) ^ k) s) :
    HasSum (fun n => (if N ∣ n then u (n / N) else 0) * q ^ n) s := by
  refine ((mul_right_injective₀ hN.ne').hasSum_iff fun n hn => ?_).mp ?_
  · rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩
    exact hn ⟨k, rfl⟩
  · convert h using 1
    funext k
    simp [Nat.mul_div_cancel_left k hN, pow_mul]

variable {ι : Type*} [Fintype ι] {N E : ℕ} {g : ℕ → ι → ℂ}

private def HasSumQParamCondition (N E : ℕ) (g : ℕ → ι → ℂ) (f : ι → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop :=
  ∃ (φ : ι → ℕ → ℂ) (ψ : ℕ → ℂ),
    (∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E * f k τ)) ∧
    (∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E * Ψ τ)) ∧
    ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n

private theorem HasSumQParamCondition.mprInProof {κ : Type*} [Fintype κ] {f : κ → ι → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, HasSumQParamCondition N E g (f i) (Ψ i)) (a : κ → ℂ) :
    HasSumQParamCondition N E g (fun k τ => ∑ i, a i * f i k τ) fun τ => ∑ i, a i * Ψ i τ := by
  choose φ ψ hφ hψ hg using h
  refine ⟨fun k n => ∑ i, a i * φ i k n, fun n => ∑ i, a i * ψ i n, fun k τ => ?_, fun τ => ?_,
    fun n => ?_⟩
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hφ i k τ).mul_left (a i)
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hψ i τ).mul_left (a i)
  · simp only [← hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem HasSumQParamCondition.addGt_83 [DecidableEq ι] [InvolutiveNeg ι] {f : ι → ℍ → ℂ}
    {Ψ : ℍ → ℂ} (h : HasSumQParamCondition N E g f Ψ) (hg : ∀ m X, g m (-X) = g m X) (Z : ι) :
    HasSumQParamCondition N E g (fun X τ => f X τ + corollariesInProof_200 Z X) Ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hfg⟩ := h
  refine ⟨fun X n => φ X n + (if n = E then 1 else 0) * corollariesInProof_200 Z X, ψ, fun X τ => ?_, hψ,
    fun n => ?_⟩
  · have h1 : HasSum (fun n => (if n = E then 1 else 0) * corollariesInProof_200 Z X * qParam N τ ^ n)
        (qParam N τ ^ E * corollariesInProof_200 Z X) := by
      convert hasSum_single (f := fun n => (if n = E then 1 else 0) * corollariesInProof_200 Z X * qParam N τ ^ n)
        E (fun n hn => by simp [hn]) using 1
      simp [mul_comm]
    simpa only [add_mul, mul_add] using (hφ X τ).add h1
  · simp only [add_mul, Finset.sum_add_distrib, hfg, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sumEqSub_2, hg, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]

end Series

variable {p : ℕ} [Fact p.Prime]

section Fourier

private theorem zModIdentity_185 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 X Y = zMod_12 Y X := by
  simp [zMod_12, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem zModIdentity_139 (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zMod_12 (-X) Y = -zMod_12 X Y := by
  simp [zMod_12]

private theorem sumIdentity_417 (f w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ X, zModStdAddChar_3 f X * w X = ∑ X, f X * zModStdAddChar_3 w X := by
  simp only [zModStdAddChar_3, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [zModIdentity_185]
  ring

private theorem unfoldSumEquivEq {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ X, w (-X) = w X)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : zModStdAddChar_3 w (-X) = zModStdAddChar_3 w X := by
  unfold zModStdAddChar_3
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => ?_
  rw [Equiv.neg_apply, hw, zModIdentity_139, zModIdentity_185 X (-Y), zModIdentity_139, zModIdentity_185 Y]

private theorem mulSumSumCongrEq (hL : PrimeMatrixCondition_3)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zModStdAddChar_3 (zModStdAddChar_3 w) X = w (-X) := by
  rw [← (hL p).1 w X]
  simp only [zModStdAddChar_3, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

private theorem detIdentity_54 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem modularGroupIdentity_5 (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [modular_S_smul, modular_S_smul]
  ext
  simp

private theorem zModEqOne_9 (a : ZMod p) : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem ZModDetCondition_2.modularGroupEqZMod_3 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : ZModDetCondition_2 F A c)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    F X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * F X τ := by
  obtain ⟨⟨-, hs⟩, -, hcong⟩ := h X
  have hζ : ∀ n : ℕ, zModStdAddChar p ^ n = ZMod.stdAddChar (n : ZMod p) := fun n => by
    rw [zModStdAddChar, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 := hs (ModularGroup.T • τ)
  rw [periodicIdentity_5] at h1
  have h2 := (hs τ).mul_left (ZMod.stdAddChar ((A : ZMod p) - X.det))
  have h3 : (zModStdAddChar p * Function.Periodic.qParam p τ) ^ A * F X (ModularGroup.T • τ) =
      ZMod.stdAddChar ((A : ZMod p) - X.det) * (Function.Periodic.qParam p τ ^ A * F X τ) := by
    refine h1.unique ?_
    convert h2 using 1
    funext n
    by_cases hn : (((n : ℤ) - A : ℤ) : ZMod p) = -X.det
    · rw [mul_pow, hζ, show (A : ZMod p) - X.det = n by push_cast at hn; linear_combination -hn]
      ring
    · simp [hcong _ hn]
  have h4 : ZMod.stdAddChar (A : ZMod p) * Function.Periodic.qParam p τ ^ A ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (zModEqOne_9 _))
      (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  refine mul_left_cancel₀ h4 ?_
  rw [mul_pow, hζ, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  linear_combination h3

end Fourier

section IsCMCondition

open Function.Periodic Filter
open scoped Manifold

variable {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}

private theorem qParamIdentity (z : ℂ) : qParam (1 : ℕ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private theorem derivEval_2 {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A d K : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : ZModDetCondition_2 F A c)
    (hg : ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) {P : Polynomial ℂ} {b : ℕ → ℂ}
    (hb : SummableExpCondition 1 d (fun τ => P.eval (modularFormDiscriminant τ)) b)
    (pairInProof_27 : ∀ n : ℤ, rangeToNat A c g n = if 0 ≤ n + d then n * b (n + d).toNat else 0)
    (hK : A + d ≤ K) : HasSumQParamCondition p (p * K) g F (derivEval P) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAK : A ≤ p * K := (le_of_add_le_left hK).trans (Nat.le_mul_of_pos_left K hp)
  refine ⟨fun X n => c ((n : ℤ) - (p * K : ℕ)) X,
    fun n => if p ∣ n then rangeToNat A c g (((n / p : ℕ) : ℤ) - K) else 0,
    fun X τ => hasSumGtPow (c := fun m => c m X) (hc X).2.1 hAK ((hc X).1.2 τ), fun τ => ?_,
    fun n => ?_⟩
  · refine hasSumGtPow_2 hp (u := fun k => rangeToNat A c g ((k : ℤ) - K)) ?_
    rw [pow_mul, ← qParamIdentity]
    refine hasSumGtPow (A := d) (fun m hm => ?_) (le_of_add_le_right hK) ?_
    · rw [pairInProof_27, ite_eq_right (by omega)]
    · simpa [pairInProof_27] using hasSumGtQParam_4 hb τ
  · beta_reduce
    split_ifs with hn
    · obtain ⟨s, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left s hp, rangeToNat]
      refine Finset.sum_congr rfl fun X _ => ?_
      have hIntermediateFieldIdentity_10 : (A : ℤ) ≤ p * K := by exact_mod_cast hAK
      have hs : (0 : ℤ) ≤ p * s := by positivity
      have e : ((s : ℤ) - K) * p = p * s - p * K := by ring
      rw [e]
      symm
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by
        have : ((p * s : ℕ) : ℤ) = p * s := Nat.cast_mul p s
        omega)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
      · rw [(hc X).2.1 _ (by simp only [Finset.mem_range] at hm; omega), zero_mul]
      · rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        push_cast
        ring_nf
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m hm => ?_
      by_cases hm' : (m : ZMod p) = X.det
      · rw [(hc X).2.2 _ fun h => hn ?_, zero_mul]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
        push_cast at h
        rw [← ZMod.natCast_eq_zero_iff]
        rw [ZMod.natCast_self] at h
        linear_combination h + hm'
      · rw [hg m X hm', mul_zero]

private structure IntegralIsIntegralDualSumEqData (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where
  mDiff_11 : ∀ X, MDiff (f X)
  mDiff_10 : MDiff Ψ
  hModularGroupIdentity_2 : ∀ X τ, f X (ModularGroup.S • τ) = zModStdAddChar_3 (fun Y => f Y τ) X
  hModularGroupEqZMod : ∀ X τ, f X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * f X τ
  hModularGroupEqPow : ∀ τ, Ψ (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * Ψ τ
  hModularGroupIdentity : ∀ τ, Ψ (ModularGroup.T • τ) = Ψ τ
  atTopInProof_3 : ∀ᶠ K in atTop, HasSumQParamCondition p (p * K) g f Ψ

private theorem IntegralIsIntegralDualSumEqData.mprInProof {κ : Type*} [Fintype κ]
    {f : κ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, IntegralIsIntegralDualSumEqData g (f i) (Ψ i)) (a : κ → ℂ) :
    IntegralIsIntegralDualSumEqData g (fun X τ => ∑ i, a i * f i X τ) fun τ => ∑ i, a i * Ψ i τ where
  mDiff_11 X := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul ((h i).mDiff_11 X) using 1
    funext τ
    simp
  mDiff_10 := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul (h i).mDiff_10 using 1
    funext τ
    simp
  hModularGroupIdentity_2 X τ := by
    simp only [(h _).hModularGroupIdentity_2, zModStdAddChar_3, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => by ring
  hModularGroupEqZMod X τ := by simp only [(h _).hModularGroupEqZMod, Finset.mul_sum, mul_left_comm (a _)]
  hModularGroupEqPow τ := by simp only [(h _).hModularGroupEqPow, Finset.mul_sum, mul_left_comm (a _)]
  hModularGroupIdentity τ := by simp only [(h _).hModularGroupIdentity]
  atTopInProof_3 := (eventually_all.mpr fun i => (h i).atTopInProof_3).mono fun _ hK => HasSumQParamCondition.mprInProof hK a

variable {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}

private theorem lamFinsuppEqZero (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) :
    (∀ m X, matrixInlIdentity lam m (-X) = matrixInlIdentity lam m X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → matrixInlIdentity lam m X = 0 := by
  refine ⟨fun m X => ?_, fun m X hm => ?_⟩
  · have := hlam _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨m, X, rfl⟩)))
    rw [map_sub, sub_eq_zero] at this
    rw [matrixInlIdentity, matrixInlIdentity, this]
  · rw [matrixInlIdentity, hlam _ (Submodule.mem_sup_right
      (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))), Rat.cast_zero]

private theorem MatrixZModCondition_2.existsPolynomialLam (hL : PrimeMatrixCondition_3) (withTopInProof_7 : CorollariesCondition) {a : ℕ → ℤ}
    (ha : SummableExpCondition 1 1 modularFormDiscriminant fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : MatrixZModCondition_2 F) :
    ∃ P : Polynomial ℂ, IntegralIsIntegralDualSumEqData (matrixInlIdentity lam) F (derivEval P) := by
  obtain ⟨A, c, hc⟩ := hF.1.1
  obtain ⟨P, b, hb, pairInProof_27⟩ := natDegreeIdentity_3 withTopInProof_7 ha ha0 lam hlam hF hc
  exact ⟨P, fun X => (hc X).1.1, mDiff_6 hb.1, hF.1.2, hc.modularGroupEqZMod_3,
    modularGroupEqPow withTopInProof_7 hb.1, modularGroupIdentity withTopInProof_7, (eventually_ge_atTop _).mono fun K hK =>
      derivEval_2 hc (lamFinsuppEqZero hlam).2 hb pairInProof_27 hK⟩

private theorem lamFinsuppNeZero (hL : PrimeMatrixCondition_3) (hW : PrimeZModCondition_2)
    (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition)
    (withTopInProof_7 : CorollariesCondition) {a : ℕ → ℤ} (ha : SummableExpCondition 1 1 modularFormDiscriminant fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
      (V : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), (∀ Z, IntegralIsIntegralDualSumEqData (matrixInlIdentity lam) (H Z) (V Z)) ∧
      (∀ Z, H (-Z) = H Z) ∧ (∀ Z, V (-Z) = V Z) ∧
      ∃ τ, (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X).det ≠ 0 := by
  obtain ⟨τ₁, hτ₁⟩ := withTopInProof_7.1 1
  have key : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ,
      ∃ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ),
        (∀ X, v (-X) = v X) → IntegralIsIntegralDualSumEqData (matrixInlIdentity lam) f Ψ ∧ ∀ X, f X τ₁ = v X := by
    intro v
    by_cases hvImpl : ∀ X, v (-X) = v X
    · obtain ⟨n, F, s, hF, hs⟩ := sumIdentity_55 hW hE hG hS hJImpl
        (τ₁ := τ₁) (by rw [hτ₁]; norm_num) (by rw [hτ₁]; norm_num) v hvImpl
      choose P hP using fun i => (hF i).existsPolynomialLam hL withTopInProof_7 ha ha0 hlam
      exact ⟨_, _, fun _ => ⟨IntegralIsIntegralDualSumEqData.mprInProof hP s, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h hvImpl⟩
  choose f Ψ hf using key
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Z X =>
    (if X = Z then 1 else 0) + if X = -Z then 1 else 0
  have hvImpl : ∀ Z X, v Z (-X) = v Z X := fun Z X => by
    simp only [v, neg_eq_iff_eq_neg (a := X), neg_neg, add_comm]
  have hv' : ∀ Z, v (-Z) = v Z := fun Z => funext fun X => by simp only [v, neg_neg, add_comm]
  refine ⟨fun Z => f (v Z), fun Z => Ψ (v Z), fun Z => (hf _ (hvImpl Z)).1,
    fun Z => congrArg f (hv' Z), fun Z => congrArg Ψ (hv' Z), τ₁, ?_⟩
  have : (Matrix.of fun Z X => f (v Z) X τ₁ + corollariesInProof_200 Z X) = Matrix.diagonal fun _ => 2 := by
    ext Z X
    rw [Matrix.of_apply, (hf _ (hvImpl Z)).2, Matrix.diagonal_apply]
    simp only [v, corollariesInProof_200, eq_comm (a := Z)]
    split_ifs <;> norm_num
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => two_ne_zero

end IsCMCondition

open scoped Manifold in
theorem derivEvalDistinct (hL : PrimeMatrixCondition_3) (hW : PrimeZModCondition_2) (hE : PrimeZModCondition) (hG : PrimeZModCondition_5) (hS : PrimeZModCondition_3) (hJImpl : PeriodPairCondition)
    (withTopInProof_7 : CorollariesCondition) {a : ℕ → ℤ} (ha : SummableExpCondition 1 1 modularFormDiscriminant (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (hlam : ∀ P ∈ submoduleMatrix_26 p ⊔ submoduleMatrix_27 p, lam P = 0) :
    ∃ (D : ℍ → ℂ) (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), MDiff D ∧ (∃ τ, D τ ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ) ∧
      (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0) ∧ (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
        (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-zMod_12 X Y) * G Y τ)) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ) ∧
      (∀ F, MatrixZModCondition_2 F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
        ∑ X, F X τ * G X τ = derivEval P τ) ∧
      ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → D τ ≠ 0 ∧
        ∀ X, HasSum (fun m => matrixInlIdentity lam m X * Function.Periodic.qParam p τ ^ m) (G X τ) := by
  obtain ⟨H, V, hHV, hH, hV, τ₀, isSymmInProof_32⟩ :=
    lamFinsuppNeZero hL hW hE hG hS hJImpl withTopInProof_7 ha ha0 hlam
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hHImpl : ∀ τ Z, (fun X => H (-Z) X τ) = fun X => H Z X τ := fun τ Z => by rw [hH]
  have aevalElim_16 : ∀ τ w, (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X).det ≠ 0 →
      ((Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w ↔
        (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X τ * w X = V Z τ) :=
    fun τ w => matrixIffSum (hHImpl τ) fun Z => congrFun (hV Z) τ
  have hM : ∀ Z X, MDiff fun τ => H Z X τ + corollariesInProof_200 Z X := fun Z X =>
    ((hHV Z).mDiff_11 X).add mdifferentiable_const
  obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr fun Z => (hHV Z).atTopInProof_3).exists
  choose μ ν hμ hν hg using fun Z => (hK Z).addGt_83 (lamFinsuppEqZero hlam).1 Z
  have hModularGroupEqSum : ∀ τ w Z, ∑ X, H Z X (ModularGroup.S • τ) * w X = ∑ X, H Z X τ * zModStdAddChar_3 w X :=
    fun τ w Z => by simp only [(hHV Z).hModularGroupIdentity_2, sumIdentity_417]
  have hMatrixZMod : ∀ (τ : ℍ) (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Z,
      ∑ X, H Z X (ModularGroup.T • τ) * (ZMod.stdAddChar X.det * w X) = ∑ X, H Z X τ * w X :=
    fun τ w Z => Finset.sum_congr rfl fun X _ => by
      rw [(hHV Z).hModularGroupEqZMod]
      linear_combination H Z X τ * w X * zModEqOne_9 X.det
  have hNeInProof : ∀ b : ZMod p, ZMod.stdAddChar b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (zModEqOne_9 b)
  have hDS : ∀ τ, (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X).det ≠ 0 →
      (Matrix.of fun Z X => H Z X (ModularGroup.S • τ) + corollariesInProof_200 Z X).det ≠ 0 := fun τ =>
    matrixNeZero_53 (hHImpl τ) (hHImpl _) zModStdAddChar_3 (hModularGroupEqSum τ) (fun _ => unfoldSumEquivEq)
      fun w hw => funext fun X => by
        have := mulSumSumCongrEq hL w (-X)
        rw [hw, neg_neg] at this
        simpa [zModStdAddChar_3] using this.symm
  have hbalanced : ∀ τ, (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X).det ≠ 0 ↔
      (Matrix.of fun Z X => H Z X (ModularGroup.T • τ) + corollariesInProof_200 Z X).det ≠ 0 := fun τ =>
    ⟨matrixNeZero_53 (hHImpl τ) (hHImpl _) (fun w X => ZMod.stdAddChar (-X.det) * w X)
      (fun w Z => Finset.sum_congr rfl fun X _ => by rw [(hHV Z).hModularGroupEqZMod]; ring)
      (fun w hw X => by rw [hw, detIdentity_54])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (hNeInProof _),
    matrixNeZero_53 (hHImpl _) (hHImpl τ) (fun w X => ZMod.stdAddChar X.det * w X)
      (fun w Z => (hMatrixZMod τ w Z).symm) (fun w hw X => by rw [hw, detIdentity_54])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (hNeInProof _)⟩
  refine ⟨fun τ => (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X).det,
    fun X τ => ((Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X)⁻¹ *ᵥ fun Z => V Z τ) X,
    mDiffGtMatrix hM, ⟨τ₀, isSymmInProof_32⟩,
    fun X τ hτ => mDifferentiableAtGtMatrix hM (fun Z => (hHV Z).mDiff_10) X hτ,
    fun τ => ⟨hDS τ, fun h => by simpa only [modularGroupIdentity_5] using hDS _ h⟩, hbalanced,
    fun X τ hτ => ?_, fun X τ hτ => ?_, fun F hF => ?_, matrixNeHasSum hp hμ hν hg isSymmInProof_32⟩
  · obtain ⟨heven, pairInProof_27⟩ := (aevalElim_16 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    have := (aevalElim_16 _ (fun X => (τ : ℂ) ^ 2 * zModStdAddChar_3 w X) (hDS τ hτ)).mpr
      ⟨fun X => by rw [unfoldSumEquivEq heven], fun Z => by
        simp only [mul_left_comm _ ((τ : ℂ) ^ 2), ← Finset.mul_sum]
        rw [hModularGroupEqSum, (hHV Z).hModularGroupEqPow, ← pairInProof_27]
        simp only [mulSumSumCongrEq hL, heven]⟩
    rw [this]
    beta_reduce
    rw [← unfoldSumEquivEq heven, zModStdAddChar_3]
    simp only [zModIdentity_139]
  · obtain ⟨heven, pairInProof_27⟩ := (aevalElim_16 τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + corollariesInProof_200 Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    exact congrFun ((aevalElim_16 _ (fun X => ZMod.stdAddChar X.det * w X) ((hbalanced τ).mp hτ)).mpr
      ⟨fun X => by rw [heven, detIdentity_54], fun Z => by rw [hMatrixZMod, pairInProof_27, (hHV Z).hModularGroupIdentity]⟩) X
  · obtain ⟨P, hP⟩ := hF.existsPolynomialLam hL withTopInProof_7 ha ha0 hlam
    obtain ⟨K', φ, ψ, hφ, hψ, hfg⟩ := hP.atTopInProof_3.exists
    exact ⟨P, fun τ hτ => matrixIdentity_374 hp hμ hν hg hφ hψ hfg hτ⟩

end Corollaries
