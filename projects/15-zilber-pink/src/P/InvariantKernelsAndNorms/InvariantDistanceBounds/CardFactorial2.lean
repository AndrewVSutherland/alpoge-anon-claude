import P.InvariantKernelsAndNorms.InvariantDistanceBounds.CardFactorial
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.InvariantDistanceBounds.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel
open Matrix
set_option maxHeartbeats 1600000 in
theorem cardFactorial_16 : MatrixSubringCondition_30 := by
  intro ι _
  classical
  set n := Fintype.card ι with hn
  set integerInProof_35 : ℕ := n.factorial * (16 * n + 1) ^ n with hGenEqBy_2
  set K₁ : ℕ := n * (n * (4 * integerInProof_35)) + 1 with hK₁
  refine ⟨n + 1, fun C => ?_⟩
  have hRelativeInequalityAtIdentity : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 fun s : Fin (n + 1) => K₁ * ((C + 5) * K₁) ^ (s : ℕ)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) := by
    have e1 : K₁ = (n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1) := by simp only [hK₁, hGenEqBy_2]
    have b2Impl : PureShimuraBounds.SizeBounds.RelativeInequalityAt ((PureShimuraBounds.SizeBounds.subringInProof_5 n).depGt (PureShimuraBounds.SizeBounds.subringInProof_5 C)) (PureShimuraBounds.SizeBounds.subringInProof_5 ((n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1) * ((C + 5) * (n * (n * (4 * (n.factorial * (16 * n + 1) ^ n))) + 1)) ^ n)) (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) := inferInstance
    refine ⟨fun R hR z => ?_⟩
    have h1 : _ ≤ PureShimuraBounds.SizeBounds.ValuationSubringValuationCondition (PureShimuraBounds.SizeBounds.mvPolynomialInProof_3 8) R := b2Impl.le R hR
    refine le_trans ?_ h1
    show K₁ * ((C + 5) * K₁) ^ (z : ℕ) ≤ _
    rw [e1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.mul_pos (by omega) (Nat.succ_pos _)) (Nat.le_of_lt_succ z.2))
  refine ⟨fun s => K₁ * ((C + 5) * K₁) ^ (s : ℕ), fun τ l hτ => ?_⟩
  set θ : ℕ := (C + 5) * K₁ with hθ
  have hK1 : 1 ≤ K₁ := by omega
  have hOneLeExp : 1 ≤ θ := by rw [hθ]; nlinarith
  set isAdicCompleteIdeal : (ι → ℤ) → (ι → ℚ) := fun m i => (m i : ℚ) with hcqImpl
  set subringInProof_5 : ℕ → Set (ι → ℤ) := fun j =>
    {m | ∑ i, |m i| ≤ 4 ∧ |∑ i, (m i : ℝ) * l i| ≤ (θ : ℝ) ^ j * τ} with hValuationIdentity_2
  set W : ℕ → Submodule ℚ (ι → ℚ) := fun j => Submodule.span ℚ (isAdicCompleteIdeal '' subringInProof_5 j) with hW
  have hmono : Monotone W := by
    intro j j' hjj'
    apply Submodule.span_mono
    apply Set.image_mono
    intro m hm
    refine ⟨hm.1, hm.2.trans ?_⟩
    have : (θ : ℝ) ^ j ≤ (θ : ℝ) ^ j' := pow_le_pow_right₀ (by exact_mod_cast hOneLeExp) hjj'
    nlinarith
  obtain ⟨s, hs, hWs⟩ := addBound_332 W hmono n (by simp [hn])
  have hfin : (subringInProof_5 s).Finite := by
    apply Set.Finite.subset (Set.Finite.pi (t := fun _ : ι => Set.Icc (-4 : ℤ) 4)
      (fun _ => Set.finite_Icc _ _))
    intro m hm
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro i
    exact abs_le.mp ((Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)).trans hm.1)
  haveI : Finite (subringInProof_5 s) := hfin.to_subtype
  obtain ⟨κ, ackBound_6, hak, hspanImpl, hli⟩ := exists_linearIndependent' ℚ (fun m : subringInProof_5 s => isAdicCompleteIdeal (m : ι → ℤ))
  haveI : Finite κ := Finite.of_injective ackBound_6 hak
  letI : Fintype κ := Fintype.ofFinite κ
  set rr : κ → ι → ℤ := fun k => ((ackBound_6 k : subringInProof_5 s) : ι → ℤ) with hrrImpl
  have hSubringEqAckBound : ∀ k, rr k ∈ subringInProof_5 s := fun k => (ackBound_6 k).2
  have linearIndependentInProof_54 : LinearIndependent ℚ (fun k => fun i => (rr k i : ℚ)) := hli
  have hCardIdentity_8 : Fintype.card κ ≤ n := by simpa [hn] using linearIndependentInProof_54.fintype_card_le_finrank
  have hMulIdentity_43 : ∀ m : ι → ℤ, isAdicCompleteIdeal m ∈ W s →
      (fun i => (m i : ℚ)) ∈ Submodule.span ℚ (Set.range (fun k => fun i => (rr k i : ℚ))) := by
    intro m hm
    have e1 : W s = Submodule.span ℚ (Set.range (fun m : subringInProof_5 s => isAdicCompleteIdeal (m : ι → ℤ))) := by
      rw [hW]; simp only; rw [Set.image_eq_range]
    rw [e1, ← hspanImpl] at hm
    exact hm
  set A : Matrix κ ι ℤ := Matrix.of fun k i => rr k i with hA
  set H : Matrix κ κ ℤ := A * Aᵀ with hH
  set d : ℤ := H.det with hd
  have hd0Impl : d ≠ 0 := by
    intro h0
    obtain ⟨y, hy0, hy⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have h1 : (Aᵀ *ᵥ y) ⬝ᵥ (Aᵀ *ᵥ y) = 0 := by
      rw [← mulIdentity_721 A y]
      have : y ⬝ᵥ (H *ᵥ y) = 0 := by rw [hy, dotProduct_zero]
      exact this
    have h2 : Aᵀ *ᵥ y = 0 := dotProduct_self_eq_zero.mp h1
    apply hy0
    apply yEqZero_17 rr linearIndependentInProof_54 y
    intro i
    have := congrFun h2 i
    simpa [Matrix.mulVec, dotProduct, hA] using this
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd0Impl
  have hd1Impl : (1 : ℝ) ≤ |(d : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hd0Impl
  set Pm : Matrix ι ι ℤ := Matrix.diagonal (fun _ => d) - Aᵀ * H.adjugate * A with hSubringGtMvPolynomial
  have setInProof_2 : A * Pm = 0 := matrixEqZero_91 A
  set f := Int.castRingHom ℝ with hf
  set φ : ι → ℝ := (d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l) with hφ
  have hHahnSeriesEqWeierstrassCurve : (A.map f) *ᵥ φ = 0 := by
    rw [hφ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.map_mul, setInProof_2, Matrix.map_zero _ (map_zero f),
      Matrix.zero_mulVec, smul_zero]
  have hSumIdentity_25 : ∀ k, ∑ i, (rr k i : ℝ) * φ i = 0 := by
    intro k
    have := congrFun hHahnSeriesEqWeierstrassCurve k
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have hKerEqBy : ∀ m : ι → ℤ, isAdicCompleteIdeal m ∈ W s → ∑ i, (m i : ℝ) * φ i = 0 :=
    fun m hm => sumEqZero_29 rr m (hMulIdentity_43 m hm) φ hSumIdentity_25
  have hres := detIdentity_49 A l hdR
  have hAdjugateEqBy : ∀ i k, |(Aᵀ * H.adjugate) i k| ≤ (n : ℤ) * (4 * integerInProof_35) := by
    have hAb : ∀ k i, |A k i| ≤ 4 := fun k i =>
      (Finset.single_le_sum (f := fun j => |rr k j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans (hSubringEqAckBound k).1
    have boundedDegree_138 : ∀ k k', |H k k'| ≤ (16 * n + 1 : ℤ) := by
      intro k k'
      have := cardMatrix_4 A Aᵀ 4 4 hAb (fun i k => hAb k i) k k'
      rw [hH]
      calc _ ≤ (Fintype.card ι : ℤ) * (4 * 4) := this
        _ ≤ (16 * n + 1 : ℤ) := by rw [hn]; nlinarith
    have hadj : ∀ k k', |H.adjugate k k'| ≤ (integerInProof_35 : ℤ) := by
      intro k k'
      calc |H.adjugate k k'| ≤ (((Fintype.card κ).factorial : ℕ) : ℤ) * (16 * n + 1 : ℤ) ^ Fintype.card κ :=
            adjugateCard_2 H _ (by linarith) boundedDegree_138 k k'
        _ ≤ (n.factorial : ℤ) * (16 * n + 1 : ℤ) ^ n := by
            apply mul_le_mul
            · exact_mod_cast Nat.factorial_le hCardIdentity_8
            · exact pow_le_pow_right₀ (by linarith) hCardIdentity_8
            · positivity
            · positivity
        _ = (integerInProof_35 : ℤ) := by rw [hGenEqBy_2]; push_cast; ring
    intro i k
    have := cardMatrix_4 Aᵀ H.adjugate 4 (integerInProof_35 : ℤ) (fun i k => hAb k i) hadj i k
    calc _ ≤ (Fintype.card κ : ℤ) * (4 * (integerInProof_35 : ℤ)) := this
      _ ≤ (n : ℤ) * (4 * integerInProof_35) := by gcongr <;> exact_mod_cast hCardIdentity_8
  have extraInProof : ∀ k, |((A.map f) *ᵥ l) k| ≤ (θ : ℝ) ^ s * τ := by
    intro k
    have := (hSubringEqAckBound k).2
    simpa [Matrix.mulVec, dotProduct, hA, hf] using this
  have hlφ : ∀ i, |l i - φ i| ≤ (K₁ * θ ^ s : ℕ) * τ := by
    intro i
    have e := congrFun hres i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e
    rw [show φ i = ((d : ℝ)⁻¹ • ((Pm.map f) *ᵥ l)) i from rfl]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [e]
    have hsum : |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i| ≤
        (n : ℝ) * ((n : ℝ) * (4 * integerInProof_35)) * ((θ : ℝ) ^ s * τ) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      calc |∑ k, f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k|
          ≤ ∑ k, |f ((Aᵀ * H.adjugate) i k) * ((A.map f) *ᵥ l) k| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : κ, ((n : ℝ) * (4 * integerInProof_35)) * ((θ : ℝ) ^ s * τ) := by
            apply Finset.sum_le_sum
            intro k _
            rw [abs_mul]
            apply mul_le_mul _ (extraInProof k) (abs_nonneg _) (by positivity)
            rw [hf, eq_intCast, ← Int.cast_abs]
            exact_mod_cast hAdjugateEqBy i k
        _ = (Fintype.card κ : ℝ) * (((n : ℝ) * (4 * integerInProof_35)) * ((θ : ℝ) ^ s * τ)) := by simp
        _ ≤ (n : ℝ) * (((n : ℝ) * (4 * integerInProof_35)) * ((θ : ℝ) ^ s * τ)) := by
            gcongr <;> exact_mod_cast hCardIdentity_8
        _ = _ := by ring
    rw [abs_mul, abs_inv]
    calc |(d : ℝ)|⁻¹ * |((Aᵀ * H.adjugate).map f *ᵥ ((A.map f) *ᵥ l)) i|
        ≤ 1 * ((n : ℝ) * ((n : ℝ) * (4 * integerInProof_35)) * ((θ : ℝ) ^ s * τ)) := by
          apply mul_le_mul _ hsum (abs_nonneg _) zero_le_one
          exact inv_le_one_of_one_le₀ hd1Impl
      _ ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ := by
          rw [one_mul]
          have hK : ((n : ℝ) * ((n : ℝ) * (4 * integerInProof_35))) ≤ (K₁ : ℝ) := by
            rw [hK₁]; push_cast; linarith
          push_cast
          have : 0 ≤ (θ : ℝ) ^ s * τ := by positivity
          nlinarith
  set mvPolynomialSubring : ℕ := K₁ * θ ^ s with uniformPoints
  have uniformBoundsDistinct : 0 < mvPolynomialSubring := by rw [uniformPoints]; positivity
  set δ : ℝ := ((C : ℝ) + 1) * (mvPolynomialSubring : ℝ) * τ with hδ
  have hValueNonneg : 0 < δ := by positivity
  have hbig : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 → isAdicCompleteIdeal m ∉ W s → δ < |∑ i, (m i : ℝ) * φ i| := by
    intro m hltInProof_2 hMinEqMinLeRight
    have hnot : m ∉ subringInProof_5 (s + 1) := by
      intro hm
      exact hMinEqMinLeRight (hWs (Submodule.subset_span ⟨m, hm, rfl⟩))
    have hl : (θ : ℝ) ^ (s + 1) * τ < |∑ i, (m i : ℝ) * l i| := by
      by_contra hc
      push_neg at hc
      exact hnot ⟨hltInProof_2, hc⟩
    have hSumEqBy_2 : ∑ i, |(m i : ℝ)| ≤ 4 := by
      have e : ∑ i, |(m i : ℝ)| = ((∑ i, |m i| : ℤ) : ℝ) := by push_cast; rfl
      rw [e]; exact_mod_cast hltInProof_2
    have hdiff : |∑ i, (m i : ℝ) * l i - ∑ i, (m i : ℝ) * φ i| ≤ 4 * ((mvPolynomialSubring : ℝ) * τ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i, ((m i : ℝ) * l i - (m i : ℝ) * φ i)|
          ≤ ∑ i, |((m i : ℝ) * l i - (m i : ℝ) * φ i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, |(m i : ℝ)| * |l i - φ i| := by
            apply Finset.sum_congr rfl; intro i _; rw [← mul_sub, abs_mul]
        _ ≤ ∑ i, |(m i : ℝ)| * ((mvPolynomialSubring : ℝ) * τ) := by
            apply Finset.sum_le_sum; intro i _
            exact mul_le_mul_of_nonneg_left (hlφ i) (abs_nonneg _)
        _ = (∑ i, |(m i : ℝ)|) * ((mvPolynomialSubring : ℝ) * τ) := by rw [Finset.sum_mul]
        _ ≤ 4 * ((mvPolynomialSubring : ℝ) * τ) := by
            apply mul_le_mul_of_nonneg_right hSumEqBy_2 (by positivity)
    have hθs : (θ : ℝ) ^ (s + 1) * τ = ((C : ℝ) + 5) * ((mvPolynomialSubring : ℝ) * τ) := by
      rw [uniformPoints, hθ]; push_cast; ring
    have := abs_sub_abs_le_abs_sub (∑ i, (m i : ℝ) * l i) (∑ i, (m i : ℝ) * φ i)
    rw [hδ]
    nlinarith
  set E₀ : ℝ := ∑ i, ∑ j, |((Pm i j : ℤ) : ℝ)| with distInProof_12
  have hValueNonneg_69 : 0 ≤ E₀ := by positivity
  set lam : ℝ := (4 * E₀ + 1) / δ with hlam
  have hLamNonneg_2 : 0 < lam := by positivity
  have hLamEqFieldSimp_2 : lam * δ = 4 * E₀ + 1 := by rw [hlam]; field_simp
  set q : ι → ℤ := fun j => ⌊lam * φ j⌋ with hq
  set a : ι → ℤ := d • (Pm *ᵥ q) with ha
  have hAa : ∀ k, ∑ i, (rr k i : ℝ) * (a i : ℝ) = 0 := by
    intro k
    have h1 : A *ᵥ (Pm *ᵥ q) = 0 := by rw [Matrix.mulVec_mulVec, setInProof_2, Matrix.zero_mulVec]
    have h2 := congrFun h1 k
    have h3 : (∑ i, rr k i * (Pm *ᵥ q) i) = (A *ᵥ (Pm *ᵥ q)) k := by
      simp [Matrix.mulVec, dotProduct, hA]
    have : (∑ i, rr k i * a i : ℤ) = 0 := by
      simp only [ha, Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, rr k i * (d * (Pm *ᵥ q) i)) = d * ∑ i, rr k i * (Pm *ᵥ q) i by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring]
      rw [h3, h2, Pi.zero_apply, mul_zero]
    exact_mod_cast this
  have hWa : ∀ m : ι → ℤ, isAdicCompleteIdeal m ∈ W s → ∑ i, m i * a i = 0 := by
    intro m hm
    have := sumEqZero_29 rr m (hMulIdentity_43 m hm) (fun i => (a i : ℝ)) hAa
    exact_mod_cast this
  have hAevalIdentity_13 : (Pm.map f) *ᵥ φ = (d : ℝ) • φ := matrixEqDet_20 A φ hHahnSeriesEqWeierstrassCurve
  set aevalIff_2 : ι → ℝ := fun j => (q j : ℝ) - lam * φ j with hrq
  have hAevalIffEqBy : ∀ j, |aevalIff_2 j| ≤ 1 := by
    intro j
    have h1 := Int.floor_le (lam * φ j)
    have h2 := Int.lt_floor_add_one (lam * φ j)
    rw [hrq]
    simp only [hq]
    rw [abs_le]; constructor <;> linarith
  have hav : (fun i => (a i : ℝ)) = (d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ aevalIff_2) := by
    have hqv : (fun j => (q j : ℝ)) = lam • φ + aevalIff_2 := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrq]; ring
    have e1 : (fun i => (a i : ℝ)) = (d : ℝ) • ((Pm.map f) *ᵥ (fun j => (q j : ℝ))) := by
      ext i
      simp [ha, Matrix.mulVec, dotProduct, hf]
    rw [e1, hqv, Matrix.mulVec_add, Matrix.mulVec_smul, hAevalIdentity_13]
  have hLtInProof_10 : ∀ m : ι → ℤ, ∑ i, |m i| ≤ 4 →
      (δ < ∑ i, (m i : ℝ) * φ i → 0 < ∑ i, m i * a i) ∧
      (∑ i, (m i : ℝ) * φ i < -δ → ∑ i, m i * a i < 0) := by
    intro m hltInProof_2
    set P := ∑ i, (m i : ℝ) * φ i with hP
    set err := ∑ i, (m i : ℝ) * ((Pm.map f) *ᵥ aevalIff_2) i with hErrBound
    have hS : ((∑ i, m i * a i : ℤ) : ℝ) = lam * (d : ℝ) ^ 2 * P + (d : ℝ) * err := by
      push_cast
      have : ∀ i, (a i : ℝ) = ((d : ℝ) • (lam • ((d : ℝ) • φ) + (Pm.map f) *ᵥ aevalIff_2)) i :=
        fun i => congrFun hav i
      simp only [this, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hP, hErrBound]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    have hmi : ∀ i, |(m i : ℝ)| ≤ 4 := by
      intro i
      have := (Finset.single_le_sum (f := fun j => |m j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans hltInProof_2
      rw [← Int.cast_abs]; exact_mod_cast this
    have hErrEqBy : |err| ≤ 4 * E₀ := by
      rw [hErrBound, distInProof_12, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul]
      apply mul_le_mul (hmi i) _ (abs_nonneg _) (by norm_num)
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, hf, eq_intCast]
      calc |((Pm i j : ℤ) : ℝ)| * |aevalIff_2 j| ≤ |((Pm i j : ℤ) : ℝ)| * 1 :=
            mul_le_mul_of_nonneg_left (hAevalIffEqBy j) (abs_nonneg _)
        _ = |((Pm i j : ℤ) : ℝ)| := mul_one _
    have hd2Impl : |(d : ℝ)| ≤ (d : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [hd1Impl]
    have hErrLePow : |(d : ℝ) * err| ≤ |(d : ℝ)| * (4 * E₀) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hErrEqBy (abs_nonneg _)
    have hLdNonneg : 0 ≤ lam * (d : ℝ) ^ 2 := by positivity
    constructor
    · intro hNatDegreeIdentity_4
      have h1 : lam * (d : ℝ) ^ 2 * δ ≤ lam * (d : ℝ) ^ 2 * P := mul_le_mul_of_nonneg_left hNatDegreeIdentity_4.le hLdNonneg
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← hLamEqFieldSimp_2]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right hd2Impl (by positivity)
      have h4 := neg_abs_le ((d : ℝ) * err)
      have : (0 : ℝ) < ((∑ i, m i * a i : ℤ) : ℝ) := by rw [hS]; nlinarith
      exact_mod_cast this
    · intro hNatDegreeIdentity_4
      have h1 : lam * (d : ℝ) ^ 2 * P ≤ lam * (d : ℝ) ^ 2 * (-δ) := mul_le_mul_of_nonneg_left hNatDegreeIdentity_4.le hLdNonneg
      have h2 : lam * (d : ℝ) ^ 2 * δ = (d : ℝ) ^ 2 * (4 * E₀ + 1) := by rw [← hLamEqFieldSimp_2]; ring
      have h3 : |(d : ℝ)| * (4 * E₀ + 1) ≤ (d : ℝ) ^ 2 * (4 * E₀ + 1) :=
        mul_le_mul_of_nonneg_right hd2Impl (by positivity)
      have h4 := le_abs_self ((d : ℝ) * err)
      have : ((∑ i, m i * a i : ℤ) : ℝ) < 0 := by rw [hS]; nlinarith
      exact_mod_cast this
  refine ⟨⟨s, hs⟩, a, φ, ?_, ?_, ?_⟩
  · show 0 < K₁ * θ ^ s
    exact uniformBoundsDistinct
  · intro i
    show |l i - φ i| ≤ ((K₁ * θ ^ s : ℕ) : ℝ) * τ
    exact hlφ i
  · intro m hltInProof_2
    by_cases hMinEqMinLeRight : isAdicCompleteIdeal m ∈ W s
    · exact ⟨fun _ => hKerEqBy m hMinEqMinLeRight, fun h => absurd (hWa m hMinEqMinLeRight) (ne_of_gt h)⟩
    · have hb := hbig m hltInProof_2 hMinEqMinLeRight
      obtain ⟨hpos, hneg⟩ := hLtInProof_10 m hltInProof_2
      have hCe : (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ δ := by
        rw [hδ]
        have : 0 ≤ (mvPolynomialSubring : ℝ) * τ := by positivity
        nlinarith
      refine ⟨fun h0 => ?_, fun hp => ?_⟩
      · exfalso
        rcases lt_abs.mp hb with h | h
        · have := hpos h; omega
        · have := hneg (by linarith); omega
      · rcases lt_abs.mp hb with h | h
        · show (C : ℝ) * ((K₁ * θ ^ s : ℕ) : ℝ) * τ ≤ ∑ i, (m i : ℝ) * φ i
          linarith
        · exfalso; have := hneg (by linarith); omega
end PureShimura.InvariantKernel
