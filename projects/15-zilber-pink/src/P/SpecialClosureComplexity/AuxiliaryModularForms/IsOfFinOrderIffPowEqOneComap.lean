import Mathlib
import P.SpecialClosureComplexity.AuxiliaryModularForms.ValuationConditionLieCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix Complex ComplexConjugate

theorem starIdentity_47 {n : ℕ} (M : FlipCondition n ℝ) (hM : M.PosDef) (v : Fin n → ℂ) (hvImpl : v ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) = (t : ℂ) := by
  set a : Fin n → ℝ := fun i => (v i).re with ha
  set b : Fin n → ℝ := fun i => (v i).im with hb
  have hsym : ∀ i j, M j i = M i j := fun i j => by
    have := congrFun (congrFun hM.1 i) j
    simpa [Matrix.conjTranspose_apply] using this
  have e1 : star v ⬝ᵥ (Complex.ofRealHom.mapMatrix M *ᵥ v) =
      ∑ i, ∑ j, star (v i) * ((M i j : ℂ) * v j) := by
    simp [dotProduct, mulVec, Finset.mul_sum, RingHom.mapMatrix_apply]
  have hStarEqAdd : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).re = M i j * (a i * a j + b i * b j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have hStarEqMul : ∀ i j, (star (v i) * ((M i j : ℂ) * v j)).im = M i j * (a i * b j - b i * a j) := by
    intro i j; simp [ha, hb, Complex.mul_re, Complex.mul_im]; ring
  have hreImpl : a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) = ∑ i, ∑ j, M i j * (a i * a j + b i * b j) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have himImpl : ∑ i, ∑ j, M i j * (a i * b j - b i * a j) = 0 := by
    have hswap : ∑ i, ∑ j, M i j * (b i * a j) = ∑ i, ∑ j, M i j * (a i * b j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i]; ring
    simp only [mul_sub, Finset.sum_sub_distrib, hswap, sub_self]
  have hM' := Matrix.posDef_iff_dotProduct_mulVec.1 hM
  have hnn : ∀ w : Fin n → ℝ, 0 ≤ w ⬝ᵥ (M *ᵥ w) := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have := hM'.2 hw
      simpa using this.le
  have hpos : 0 < a ⬝ᵥ (M *ᵥ a) + b ⬝ᵥ (M *ᵥ b) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hvImpl
    by_cases hai : a = 0
    · have hbiImpl : b ≠ 0 := by
        intro hbz
        apply hi
        apply Complex.ext
        · simpa [ha] using congrFun hai i
        · simpa [hb] using congrFun hbz i
      have := hM'.2 hbiImpl
      have h2 := hnn a
      simp only [star_trivial] at this
      linarith
    · have := hM'.2 hai
      have h2 := hnn b
      simp only [star_trivial] at this
      linarith
  refine ⟨_, hpos, ?_⟩
  rw [e1]
  apply Complex.ext
  · rw [Complex.re_sum, Complex.ofReal_re, hreImpl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ => hStarEqAdd i j
  · rw [Complex.im_sum, Complex.ofReal_im, ← himImpl]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.im_sum]
    exact Finset.sum_congr rfl fun j _ => hStarEqMul i j

theorem isOfFinOrderIffPowEqOneComap : SubfieldOverCondition := by
  intro n L x hx s hK hA hc hfin
  obtain ⟨N, hN, hsN⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
  set A := ad L ℂ (comapIdentity x) with hAEqAdd
  set supportFilter_10 : FlipCondition n ℝ := -(isKillingDistinct L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2)) with flipCondition_14
  have negYInProof : supportFilter_10.PosDef := hx.2
  set Q : FlipCondition n ℂ := Complex.ofRealHom.mapMatrix supportFilter_10 with hQEqAdd
  have realInProof_40 : Complex.ofRealHom.mapMatrix (isKillingDistinct L ℝ) = isKillingDistinct L ℂ := by
    ext i j; simp [isKillingDistinct, RingHom.mapMatrix_apply]
  have hac : Complex.ofRealHom.mapMatrix (ad L ℝ x) = A := by
    ext i j; simp [hAEqAdd, ad, comapIdentity, RingHom.mapMatrix_apply, Matrix.sum_apply]
  have hQ : Q = -(isKillingDistinct L ℂ * (1 + (A ^ 2 + A ^ 2))) := by
    rw [hQEqAdd, flipCondition_14, two_smul]
    simp only [map_neg, map_mul, map_add, map_one, map_pow, realInProof_40, hac]
  have hX : Commute s (1 + (A ^ 2 + A ^ 2)) :=
    (Commute.one_right s).add_right ((hA.pow_right 2).add_right (hA.pow_right 2))
  have hinv : sᵀ * Q * s = Q := by
    rw [hQ]
    calc sᵀ * -(isKillingDistinct L ℂ * (1 + (A ^ 2 + A ^ 2))) * s
        = -(sᵀ * isKillingDistinct L ℂ * ((1 + (A ^ 2 + A ^ 2)) * s)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = -(sᵀ * isKillingDistinct L ℂ * (s * (1 + (A ^ 2 + A ^ 2)))) := by rw [hX.eq]
      _ = -((sᵀ * isKillingDistinct L ℂ * s) * (1 + (A ^ 2 + A ^ 2))) := by simp only [Matrix.mul_assoc]
      _ = -(isKillingDistinct L ℂ * (1 + (A ^ 2 + A ^ 2))) := by rw [hK]
  have hpowImpl : ∀ k : ℕ, (s ^ k)ᵀ * Q * s ^ k = Q := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.transpose_mul]
      calc sᵀ * (s ^ k)ᵀ * Q * (s ^ k * s) = sᵀ * ((s ^ k)ᵀ * Q * s ^ k) * s := by
            simp only [Matrix.mul_assoc]
        _ = Q := by rw [ih, hinv]
  set C : FlipCondition n ℂ →+* FlipCondition n ℂ := (starRingEnd ℂ).mapMatrix with hCdef
  set constantCoeffEqAdd : FlipCondition n ℂ := s.map star with hsbImpl
  have hCs : C s = constantCoeffEqAdd := by ext i j; simp [hCdef, hsbImpl, RingHom.mapMatrix_apply]
  have placeInProof_29 : C Q = Q := by ext i j; simp [hCdef, hQEqAdd, RingHom.mapMatrix_apply]
  have evalEvalInProof_14 : ∀ M : FlipCondition n ℂ, C Mᵀ = (C M)ᵀ := fun M => by
    ext i j; simp [hCdef, RingHom.mapMatrix_apply]
  have hLogIdentity_104 : ∀ k : ℕ, (constantCoeffEqAdd ^ k)ᵀ * Q * constantCoeffEqAdd ^ k = Q := by
    intro k
    have := congrArg C (hpowImpl k)
    rwa [map_mul, map_mul, evalEvalInProof_14, map_pow, hCs, placeInProof_29] at this
  have hPowEqMapPow_9 : constantCoeffEqAdd ^ N = 1 := by rw [← hCs, ← map_pow, hsN, map_one]
  have hcomm : Commute constantCoeffEqAdd s := hc.symm
  have he : ∀ k : ℕ, (constantCoeffEqAdd ^ k)ᵀ * Q = Q * constantCoeffEqAdd ^ (k * (N - 1)) := by
    intro k
    have h1 : constantCoeffEqAdd ^ (k * N) = 1 := by rw [mul_comm, pow_mul, hPowEqMapPow_9, one_pow]
    have h2 : constantCoeffEqAdd ^ k * constantCoeffEqAdd ^ (k * (N - 1)) = 1 := by
      rw [← pow_add, ← h1]
      congr 1
      obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    calc (constantCoeffEqAdd ^ k)ᵀ * Q = (constantCoeffEqAdd ^ k)ᵀ * Q * (constantCoeffEqAdd ^ k * constantCoeffEqAdd ^ (k * (N - 1))) := by rw [h2, Matrix.mul_one]
      _ = ((constantCoeffEqAdd ^ k)ᵀ * Q * constantCoeffEqAdd ^ k) * constantCoeffEqAdd ^ (k * (N - 1)) := by simp only [Matrix.mul_assoc]
      _ = Q * constantCoeffEqAdd ^ (k * (N - 1)) := by rw [hLogIdentity_104]
  set P : FlipCondition n ℂ := constantCoeffEqAdd ^ (N - 1) * s with hPdef
  have coneInProof_46 : ∀ k : ℕ, P ^ k = constantCoeffEqAdd ^ (k * (N - 1)) * s ^ k := by
    intro k
    rw [hPdef, ((hcomm.pow_left (N - 1))).mul_pow, ← pow_mul, Nat.mul_comm (N - 1) k]
  have hH : ∀ k : ℕ, (s ^ k)ᴴ * Q * s ^ k = Q * P ^ k := by
    intro k
    have : (s ^ k)ᴴ = (constantCoeffEqAdd ^ k)ᵀ := by
      rw [← hCs, ← map_pow]
      ext i j; simp [hCdef, RingHom.mapMatrix_apply, Matrix.conjTranspose_apply]
    rw [this, he, coneInProof_46, Matrix.mul_assoc]
  have hform : ∀ (k : ℕ) (v : Fin n → ℂ),
      star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (Q *ᵥ (P ^ k *ᵥ v)) := by
    intro k v
    have h1 : star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) = star v ⬝ᵥ (((s ^ k)ᴴ * Q * s ^ k) *ᵥ v) := by
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, hH, ← Matrix.mulVec_mulVec]
  have hinj : ∀ (k : ℕ) (v : Fin n → ℂ), v ≠ 0 → s ^ k *ᵥ v ≠ 0 := by
    intro k v hvImpl h0
    apply hvImpl
    have h1 : s ^ (N * k - k) * s ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_of_pos_left k hN), pow_mul, hsN, one_pow]
    rw [← Matrix.one_mulVec v, ← h1, ← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
  set S : FlipCondition n ℂ := ∑ k ∈ Finset.range N, P ^ k with hSdef
  have hInjectiveIdentity_30 : ∀ v : Fin n → ℂ, S *ᵥ v = 0 → v = 0 := by
    intro v hvImpl
    by_contra hv0Impl
    have hsum : star v ⬝ᵥ (Q *ᵥ (S *ᵥ v)) =
        ∑ k ∈ Finset.range N, star (s ^ k *ᵥ v) ⬝ᵥ (Q *ᵥ (s ^ k *ᵥ v)) := by
      rw [hSdef, Matrix.sum_mulVec, Matrix.mulVec_sum, dotProduct_sum]
      exact Finset.sum_congr rfl fun k _ => (hform k v).symm
    rw [hvImpl, Matrix.mulVec_zero, dotProduct_zero] at hsum
    choose t ht hteqImpl using fun k => starIdentity_47 supportFilter_10 negYInProof (s ^ k *ᵥ v) (hinj k v hv0Impl)
    have : (0 : ℂ) = ((∑ k ∈ Finset.range N, t k : ℝ) : ℂ) := by
      rw [hsum, Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun k _ => hteqImpl k
    have hpos : 0 < ∑ k ∈ Finset.range N, t k :=
      Finset.sum_pos (fun k _ => ht k) ⟨0, Finset.mem_range.2 hN⟩
    have := congrArg Complex.re this
    simp only [Complex.zero_re, Complex.ofReal_re] at this
    linarith
  have hPN : P ^ N = 1 := by
    rw [coneInProof_46, hsN, Matrix.mul_one, pow_mul, hPowEqMapPow_9, one_pow]
  have hgeom : S * (P - 1) = 0 := by
    rw [hSdef, geom_sum_mul, hPN, sub_self]
  have hP1 : P = 1 := by
    have : Matrix.toLin' (P - 1) = 0 := by
      apply LinearMap.ext
      intro w
      rw [Matrix.toLin'_apply, LinearMap.zero_apply]
      apply hInjectiveIdentity_30
      rw [Matrix.mulVec_mulVec, hgeom, Matrix.zero_mulVec]
    have h2 : P - 1 = 0 := Matrix.toLin'.injective (by rw [this, map_zero])
    exact sub_eq_zero.1 h2
  have : constantCoeffEqAdd * P = constantCoeffEqAdd := by rw [hP1, Matrix.mul_one]
  rw [hPdef, ← Matrix.mul_assoc, ← pow_succ', Nat.sub_add_cancel hN, hPowEqMapPow_9, Matrix.one_mul] at this
  exact this.symm

end PureShimura.E7
