import P.ArithmeticHyperbolicity.BirationalValuations.BirationalData

open MvPolynomial Arithmetic.V Arithmetic.V.SchemeSetting NumberField Module

namespace Arithmetic.BombieriLang.MulISupOfNonnegLogHeightZeroTheory

section Point

variable {K F : Type} [Field K] [Field F]

theorem pointEq (z : PointImpl K F) {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [PointImpl.val, h]

theorem addNePadicValRat (z : PointImpl K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x + y) = z.val x + z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.add_mem hx hy)]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem algebraMapInProof_2 (z : PointImpl K F) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  rw [pointEq z hx, pointEq z hy, pointEq z (z.A.mul_mem hx hy)]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem valuationEqOne (z : PointImpl K F) : z.val 1 = 1 := by
  rw [pointEq z z.A.one_mem]
  exact map_one z.φ

variable {k : Type} [Field k] [Algebra k K] [Algebra k F]

theorem algebraMapMemSubring_3 (z : PointImpl K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a) (a : k) :
    algebraMap k K a ∈ z.A := by
  by_cases ha : a = 0
  · rw [ha, map_zero]
    exact z.A.zero_mem
  · by_contra h
    have hvImpl := hk a
    simp only [PointImpl.val, h, ↓reduceDIte] at hvImpl
    exact ha ((map_eq_zero_iff _ (algebraMap k F).injective).mp hvImpl.symm)

theorem mvPolynomialIdentity_16 {σ : Type} (z : PointImpl K F)
    (hk : ∀ a : k, z.val (algebraMap k K a) = algebraMap k F a)
    (x : σ → K) (hx : ∀ i, x i ∈ z.A) (P : MvPolynomial σ k) :
    aeval x P ∈ z.A ∧ z.val (aeval x P) = aeval (fun i => z.val (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨algebraMapMemSubring_3 z hk a, hk a⟩
  | add P Q hP hQ =>
    rw [map_add, map_add]
    exact ⟨z.A.add_mem hP.1 hQ.1, by rw [addNePadicValRat z hP.1 hQ.1, hP.2, hQ.2]⟩
  | mul_X P i hP =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨z.A.mul_mem hP.1 (hx i), by rw [algebraMapInProof_2 z hP.1 (hx i), hP.2]⟩

end Point

theorem mvPolynomialIdentity_14 {k σ S : Type} [Field k] [CommRing S] [Algebra k S] {P : MvPolynomial σ k}
    {n : ℕ} (hP : P.IsHomogeneous n) (r : S) (x : σ → S) : aeval (r • x) P = r ^ n * aeval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [aeval_monomial, aeval_monomial, hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finsupp.prod, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

variable {k K : Type} [Field k] [Field K] [Algebra k K] {Y : Model k K} (Δ : ModelCountSizeEqnData Y)
  {F : Type} [Field F] [NumberField F] [Algebra k F]

theorem iffFinitePlacePosIff (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) (w : FinitePlace F) :
    Δ.AevalEqnCondition (r • y) w ↔ Δ.AevalEqnCondition y w := by
  have hw : 0 < w r := FinitePlace.pos_iff.mpr hr
  have key : ∀ j, (⨆ l, w (aeval (r • y) (Δ.eqn j l))) / (⨆ b, w ((r • y) b)) ^ Δ.deg j =
      (⨆ l, w (aeval y (Δ.eqn j l))) / (⨆ b, w (y b)) ^ Δ.deg j := by
    intro j
    have h1 : ∀ l, w (aeval (r • y) (Δ.eqn j l)) = w r ^ Δ.deg j * w (aeval y (Δ.eqn j l)) :=
        fun l => by
      rw [mvPolynomialIdentity_14 (Δ.homogeneous j l), map_mul, map_pow]
    have h2 : ∀ b, w ((r • y) b) = w r * w (y b) := fun b => by
      rw [Pi.smul_apply, smul_eq_mul, map_mul]
    simp only [h1, h2]
    rw [← Real.mul_iSup_of_nonneg (pow_nonneg hw.le _), ← Real.mul_iSup_of_nonneg hw.le, mul_pow,
      mul_div_mul_left _ _ (pow_ne_zero _ hw.ne')]
  simp only [ModelCountSizeEqnData.AevalEqnCondition, key]

theorem unfoldEqInProof_54 (y : Fin (Y.M + 1) → F) {r : F} (hr : r ≠ 0) :
    Δ.heightOneSpectrumValuation_4 (r • y) = Δ.heightOneSpectrumValuation_4 y := by
  unfold ModelCountSizeEqnData.heightOneSpectrumValuation_4
  congr 1
  funext w
  rw [iffFinitePlacePosIff Δ y hr w]

theorem valueNonneg_334 (y : Fin (Y.M + 1) → F) : 0 ≤ Δ.heightOneSpectrumValuation_4 y :=
  finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _

end Arithmetic.BombieriLang.MulISupOfNonnegLogHeightZeroTheory

namespace Arithmetic.BombieriLang

open MulISupOfNonnegLogHeightZeroTheory

theorem isHomogeneousOneAeval : ArithmeticCondition_400 := by
  intro hap algRel_2 k K _ _ _ _ Y Δ p m e τ f q c hSLeUniv hq ε hε
  by_cases hc : c = 0
  · refine ⟨1, 0, isHomogeneous_one _ _, by simp, fun d => ⟨0, fun F _ _ _ _ y hy _ => ?_⟩⟩
    have h0 : (fun i => aeval y (q i)) = 0 :=
      funext fun i => hy.2 (q i) e (hq i).1 (by rw [(hq i).2, hc, zero_mul])
    rw [h0, Height.logHeight_zero, zero_mul, add_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (valueNonneg_334 Δ y)
  classical
  obtain ⟨G₀, hG₀⟩ := hap k K Y Δ p m τ f hSLeUniv ε hε
  obtain ⟨G, g, hCoeffEqBy, hDetIdentityDistinct, hG⟩ := algRel_2 k K Y (G₀ ∪ {c, c⁻¹} ∪ Finset.univ.image f)
  refine ⟨G, g, hCoeffEqBy, hDetIdentityDistinct, fun d => ?_⟩
  obtain ⟨C, hC⟩ := hG₀ d
  refine ⟨C, fun F _ _ _ hd y hy hPowEqAeval => ?_⟩
  obtain ⟨z, hzT, hzkImpl, hzx⟩ := hG F y hy hPowEqAeval
  have hCNotMemAdjoin : c ∈ z.A := hzT c (by simp)
  have hEqn_3 : c⁻¹ ∈ z.A := hzT _ (by simp)
  have hfA : ∀ i, f i ∈ z.A := fun i => hzT _ (by simp)
  have hxA : ∀ i, Y.x i ∈ z.A := fun i => (hzx i).1
  set t := y 0
  have hyyImpl : y = t • fun i => z.val (Y.x i) := funext fun i => (hzx i).2
  have ht0Impl : t ≠ 0 := by
    intro h0
    apply hy.1
    rw [hyyImpl, h0, zero_smul]
  have hzcImpl : z.val c ≠ 0 := by
    intro h
    have hvImpl := algebraMapInProof_2 z hCNotMemAdjoin hEqn_3
    rw [mul_inv_cancel₀ hc, valuationEqOne, h, zero_mul] at hvImpl
    exact one_ne_zero hvImpl
  have hqyImpl : (fun i => aeval y (q i)) = (t ^ e * z.val c) • fun i => z.val (f i) := by
    funext i
    rw [hyyImpl, mvPolynomialIdentity_14 (hq i).1, ← (mvPolynomialIdentity_16 z hzkImpl Y.x hxA (q i)).2, (hq i).2,
      algebraMapInProof_2 z hCNotMemAdjoin (hfA i), Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hqyImpl, Height.logHeight_smul_eq_logHeight _ (mul_ne_zero (pow_ne_zero _ ht0Impl) hzcImpl), hyyImpl,
    unfoldEqInProof_54 Δ _ ht0Impl]
  exact hC F hd z (fun a ha => hzT a (by simp [ha])) hzkImpl

end Arithmetic.BombieriLang
