import P.BombieriLangHeights.HeightTransferSites.LiftCondition

noncomputable section

namespace Arithmetic.Brody

open MvPolynomial NumberField Module Height V V.EffectiveForm HeightTransfer Hyperbolic MilnorWood.Cone MilnorWood.TupleHeightInequality


namespace poleDivisor

open Polynomial in
theorem isIntegralInProof_160 {K F : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
    (R : Subalgebra ℚ K) (A : Subalgebra F K) (a σ : K) (p : R[X]) (hp : p.Monic)
    (ha : p.eval₂ (algebraMap R K) a = 0)
    (hσ : σ ∈ A) (hc : ∀ k, σ * (p.coeff k : K) ∈ A) : IsIntegral A (σ * a) := by
  have hdegImpl : (p.map (algebraMap R K)).natDegree = p.natDegree :=
    natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective R K) p
  have hlift : (p.map (algebraMap R K)).scaleRoots σ ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro k
    rw [coeff_scaleRoots, Polynomial.coeff_map, hdegImpl]
    rcases lt_or_ge k p.natDegree with hk | hk
    · obtain ⟨j, hj⟩ : ∃ j, p.natDegree - k = j + 1 := ⟨p.natDegree - k - 1, by omega⟩
      rw [hj, pow_succ]
      refine ⟨⟨_, A.mul_mem (hc k) (A.pow_mem hσ j)⟩, ?_⟩
      change σ * (p.coeff k : K) * σ ^ j = (p.coeff k : K) * (σ ^ j * σ)
      ring
    · rw [Nat.sub_eq_zero_of_le hk, pow_zero, mul_one]
      rcases eq_or_lt_of_le hk with h | h
      · rw [← h]
        have h1 : p.coeff p.natDegree = 1 := hp
        rw [h1, map_one]
        exact ⟨1, map_one _⟩
      · rw [coeff_eq_zero_of_natDegree_lt h, map_zero]
        exact ⟨0, map_zero _⟩
  have hmonImpl : ((p.map (algebraMap R K)).scaleRoots σ).Monic :=
    (monic_scaleRoots_iff σ).mpr (hp.map _)
  obtain ⟨q, hq, -, hqm⟩ := lifts_and_degree_eq_and_monic hlift hmonImpl
  refine ⟨q, hqm, ?_⟩
  rw [← Polynomial.eval_map, hq]
  have h2 := scaleRoots_eval₂_mul (p := p.map (algebraMap R K)) (RingHom.id K) a σ
  simp only [RingHom.id_apply] at h2
  rw [Polynomial.eval, h2, ← Polynomial.eval, Polynomial.eval_map, ha, mul_zero]

theorem isIntegralInProof_143 {K : Type} [Field K] [CharZero K] {n : ℕ} (τ : Fin n → K) (y : K)
    (h : IsIntegral (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)) y) :
    IsIntegral (ring τ) y := by
  have hle : ∀ z ∈ Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ), z ∈ ring τ := by
    intro z hz
    have hz' : z ∈ (Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ)).restrictScalars ℚ :=
      hz
    rw [Algebra.Subalgebra.restrictScalars_adjoin] at hz'
    refine SetLike.le_def.mp (sup_le ?_ le_rfl) hz'
    rintro _ ⟨w, rfl⟩
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.mp w.2
    change (w : K) ∈ ring τ
    rw [← hr]
    exact Subalgebra.algebraMap_mem _ r
  let φ : Algebra.adjoin (⊥ : IntermediateField ℚ K) (Set.range τ) →+* ring τ :=
    { toFun := fun z => ⟨z, hle z z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  simpa using IsIntegral.map_of_comp_eq φ (RingHom.id K) rfl h

theorem univMembership {K : Type} [Field K] (O : ValuationSubring K) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) : A.det ∈ O := by
  have hA : A = O.subtype.mapMatrix (Matrix.of fun a b => (⟨A a b, h a b⟩ : O)) := by
    ext a b; rfl
  rw [hA, ← RingHom.map_det]
  exact (Matrix.det (Matrix.of fun a b => (⟨A a b, h a b⟩ : O))).2

theorem aevalBound {K : Type} [Field K] {σ : Type} [Fintype σ] (O : ValuationSubring K)
    (y : σ → K) (P : MvPolynomial σ ℤ) (N : ℕ) (hP : P.totalDegree ≤ N) (B : O.ValueGroup)
    (hB : 1 ≤ B) (hy : ∀ i, O.valuation (y i) ≤ B) : O.valuation (aeval y P) ≤ B ^ N := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d hd => ?_
  rw [map_mul]
  have h1 : O.valuation (algebraMap ℤ K (P.coeff d)) ≤ 1 := by
    rw [O.valuation_le_one_iff]
    simp
  have h2 : O.valuation (∏ i, y i ^ d i) ≤ B ^ N := by
    rw [map_prod]
    calc ∏ i, O.valuation (y i ^ d i) ≤ ∏ i, B ^ d i :=
          Finset.prod_le_prod fun i _ => by rw [map_pow]; exact pow_le_pow_left' (hy i) _
      _ = B ^ ∑ i, d i := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ B ^ N := by
          refine pow_le_pow_right' hB ?_
          have := MvPolynomial.le_totalDegree hd
          rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
          omega
  calc _ ≤ 1 * B ^ N := mul_le_mul' h1 h2
    _ = B ^ N := one_mul _

theorem aevalIdentity_33 {K : Type} [Field K] {N e : ℕ} (P : MvPolynomial (Fin N) ℤ)
    (hP : P.IsHomogeneous e) (c : K) (y : Fin N → K) :
    aeval (fun i => c * y i) P = c ^ e * aeval y P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.aeval_def,
    MvPolynomial.eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hdegImpl := hP (MvPolynomial.mem_support_iff.mp hd)
  have : ∑ i, d i = e := by
    rw [← hdegImpl, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
    simp
  rw [this]
  ring

theorem mvPolynomialNeZero {K : Type} [Field K] [CharZero K] {n : ℕ} {τ : Fin n → K}
    (hτ : AlgebraicIndependent ℚ τ) {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _)
  rw [map_zero]
  exact hτ (h.trans (map_zero _).symm)

theorem aevalMemAdjoin {F K : Type} [Field F] [Field K] [Algebra F K] {n : ℕ} (y : Fin n → K)
    (p : MvPolynomial (Fin n) F) : aeval y p ∈ Algebra.adjoin F (Set.range y) := by
  rw [← MvPolynomial.aeval_range]
  exact ⟨p, rfl⟩

abbrev submoduleInProof_574 {M : ℕ} (X : Site M) : submoduleInProof_4 X.n where
  K := X.K
  τ := X.x ∘ X.T
  D := X.D
  basis := X.basis
  dual := fun i j => X.dual i j
  fg := by
    classical
    exact ⟨Finset.univ.image X.x, by
      rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact X.top⟩

theorem matrixIdentity_147 {M : ℕ} (X : Site M) (u : Fin X.n → X.K) :
    X.addLeCard u = MilnorWood.eNNReal_2 (⇑(submoduleInProof_574 X).D) u := by
  unfold Site.addLeCard MilnorWood.eNNReal_2
  rw [← Matrix.det_transpose]
  rfl

theorem valuationLtOne_4 {M : ℕ} (X : Site M) (O : ValuationSubring X.K) :
    ∃ b, X.x b ≠ 0 ∧ ∀ i, X.x i / X.x b ∈ O := by
  obtain ⟨b, hb⟩ := Finite.exists_max (fun k => O.valuation (X.x k))
  have hb1 : 1 ≤ O.valuation (X.x b) := by simpa [X.one] using hb 0
  have hb0Impl : X.x b ≠ 0 := by
    intro h
    rw [h, map_zero] at hb1
    exact absurd hb1 (not_le.mpr zero_lt_one)
  refine ⟨b, hb0Impl, fun i => (O.valuation_le_one_iff _).mp ?_⟩
  rw [map_div₀]
  exact div_le_one_of_le₀ (hb i) zero_le

theorem valuationLePow_14 {K : Type} [Field K] (O : ValuationSubring K) (c f submoduleInProof_41 V : K) (m i : ℕ)
    (hxb : submoduleInProof_41 ≠ 0) (hV : V ≠ 0) (hF : f / (submoduleInProof_41 ^ i * V ^ m) ∈ O) (W : O.ValueGroup)
    (h1 : O.valuation (c * submoduleInProof_41) ≤ W) (h2 : O.valuation (c * V) ≤ W) :
    O.valuation (c ^ (m + i) * f) ≤ W ^ (m + i) := by
  have : c ^ (m + i) * f = f / (submoduleInProof_41 ^ i * V ^ m) * ((c * submoduleInProof_41) ^ i * (c * V) ^ m) := by
    field_simp
    ring
  rw [this, map_mul, map_mul, map_pow, map_pow]
  calc _ ≤ 1 * (W ^ i * W ^ m) :=
        mul_le_mul' ((O.valuation_le_one_iff _).mpr hF)
          (mul_le_mul' (pow_le_pow_left' h1 i) (pow_le_pow_left' h2 m))
    _ = W ^ (m + i) := by rw [one_mul, ← pow_add, add_comm]

theorem boundedDegree {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded g P) (hg : g ≤ g') :
    Bounded g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem algOfSize {K : Type} [CommRing K] {n : ℕ} {y : Fin n → K} {x : K} {g g' : ℕ}
    (h : AlgOfSize g y x) (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, boundedDegree hb hg, hz⟩

theorem sqrtLeExp {G G' : ℕ → ℕ} (h : Lift G G') (g e : ℕ) (he : e ≤ g) :
    G (g + 1) * (e + 2) ≤ G' g := by
  obtain ⟨⟨hmono, hG⟩, hitImpl⟩ := h
  have hgeImpl : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG b)
  have hsq : ∀ b, b * b ≤ G b := fun b => by
    have := hG b
    calc b * b ≤ (b + 2) ^ 2 := by nlinarith
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := this
  have hiterImpl : ∀ k b, b ≤ G^[k] b := by
    intro k
    induction k with
    | zero => intro b; rfl
    | succ k ih =>
      intro b
      rw [Function.iterate_succ_apply']
      exact (ih b).trans ((Nat.le_add_right _ 2).trans (hgeImpl _))
  have hmonImpl : ∀ k a b, a ≤ b → G^[k] a ≤ G^[k] b := fun k => (hmono.iterate k)
  set y := G (G g)
  have h1 : G (g + 1) ≤ y := hmono ((Nat.le_add_right _ 1).trans (by have := hgeImpl g; omega))
  have h2 : e + 2 ≤ y := by
    have := hgeImpl g
    have := hgeImpl (G g)
    have := hmono (show g ≤ G g by omega)
    omega
  have h3 : y * y ≤ G^[3] g := by
    have := hsq y
    simpa [Function.iterate_succ_apply', y] using this
  have h4 : G^[3] g ≤ G^[99] g := by
    have := hiterImpl 96 (G^[3] g)
    rwa [← Function.iterate_add_apply] at this
  calc G (g + 1) * (e + 2) ≤ y * y := Nat.mul_le_mul h1 h2
    _ ≤ G' g := h3.trans (h4.trans (hitImpl g))

section finite

variable {M : ℕ} (X : Site M) (q : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K))
  (v : Valuation X.K (WithZero (Multiplicative ℤ))) (R BbImpl : Subalgebra ℚ X.K)
  (hq : Prime q) (hind : AlgebraicIndependent (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T))
  (hR : ∀ x, x ∈ R ↔ ∃ a b : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
    ¬ q ∣ b ∧ x * aeval (X.x ∘ X.T) b = aeval (X.x ∘ X.T) a)
  (hB : ∀ x, x ∈ BbImpl ↔ IsIntegral R x) (hOneBound_30 : ∀ b ∈ BbImpl, v b ≤ 1)
include hq hind hR hB hOneBound_30

theorem aevalMemValuationSubring (p : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K)) :
    aeval (X.x ∘ X.T) p ∈ v.valuationSubring ∧
      (¬ q ∣ p → (aeval (X.x ∘ X.T) p)⁻¹ ∈ v.valuationSubring) := by
  have hAlgebraMapMemO : ∀ x ∈ R, v x ≤ 1 := fun x hx =>
    hOneBound_30 x ((hB x).mpr (isIntegral_algebraMap (x := (⟨x, hx⟩ : R))))
  refine ⟨(v.mem_valuationSubring_iff _).mpr (hAlgebraMapMemO _ ((hR _).mpr ⟨p, 1, hq.not_dvd_one, by simp⟩)),
    fun hp => (v.mem_valuationSubring_iff _).mpr (hAlgebraMapMemO _ ((hR _).mpr ⟨1, p, hp, ?_⟩))⟩
  have hp0 : p ≠ 0 := by rintro rfl; exact hp (dvd_zero q)
  have : aeval (X.x ∘ X.T) p ≠ 0 := fun h => hp0 (hind (h.trans (map_zero _).symm))
  simp [this]

theorem hasDerivAtGtExpIdentity (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (a : X.K) (ha : a ∈ BbImpl) : X.D j a ∈ v.valuationSubring := by
  classical
  obtain ⟨p, hpmImpl, hpa⟩ := (hB a).mp ha
  have hcoImpl : ∀ k, ∃ α β : MvPolynomial (Fin X.n) (⊥ : IntermediateField ℚ X.K),
      ¬ q ∣ β ∧ (p.coeff k : X.K) * aeval (X.x ∘ X.T) β = aeval (X.x ∘ X.T) α :=
    fun k => (hR _).mp (p.coeff k).2
  choose α β hβ hαβ using hcoImpl
  set S := ∏ k ∈ Finset.range (p.natDegree + 1), β k with hSdef
  have hS : ¬ q ∣ S := by
    rw [hq.dvd_finsetProd_iff]
    rintro ⟨k, -, hk⟩
    exact hβ k hk
  set A := Algebra.adjoin (⊥ : IntermediateField ℚ X.K) (Set.range (X.x ∘ X.T))
  have hMulEqSubMem : aeval (X.x ∘ X.T) S ∈ A := aevalMemAdjoin _ _
  have hc : ∀ k, aeval (X.x ∘ X.T) S * (p.coeff k : X.K) ∈ A := by
    intro k
    by_cases hk : k ∈ Finset.range (p.natDegree + 1)
    · have : aeval (X.x ∘ X.T) S * (p.coeff k : X.K) = aeval (X.x ∘ X.T) (α k) *
          aeval (X.x ∘ X.T) (∏ l ∈ (Finset.range (p.natDegree + 1)).erase k, β l) := by
        rw [← hαβ k, hSdef, ← Finset.mul_prod_erase _ _ hk, map_mul]
        ring
      rw [this]
      exact A.mul_mem (aevalMemAdjoin _ _)
        (aevalMemAdjoin _ _)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simp at hk; omega)]
      simp
  have hint : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S * a) :=
    isIntegralInProof_143 _ _ (isIntegralInProof_160 R A a _ p hpmImpl hpa hMulEqSubMem hc)
  have hIsIntegralIdentity_37 : IsIntegral (ring (X.x ∘ X.T)) (aeval (X.x ∘ X.T) S) :=
    isIntegralInProof_143 _ _ (isIntegral_algebraMap (x := (⟨_, hMulEqSubMem⟩ : A)))
  have h1 := hD _ hint
  have h2 := hD _ hIsIntegralIdentity_37
  obtain ⟨-, hValuationLeOneIffIdentity⟩ := aevalMemValuationSubring X q v R BbImpl hq hind hR hB hOneBound_30 S
  have hValuationLeOneIffIdentity := hValuationLeOneIffIdentity hS
  have haO : a ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr (hOneBound_30 a ha)
  have hS0 : S ≠ 0 := by rintro h; exact hS (h ▸ dvd_zero q)
  have algebraMapInProof_146 : aeval (X.x ∘ X.T) S ≠ 0 := fun h => hS0 (hind (h.trans (map_zero _).symm))
  have : X.D j a = (aeval (X.x ∘ X.T) S)⁻¹ * (X.D j (aeval (X.x ∘ X.T) S * a) -
      a * X.D j (aeval (X.x ∘ X.T) S)) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem hValuationLeOneIffIdentity (sub_mem h1 (mul_mem haO h2))

theorem valuationSubringMembership_7 (j : Fin X.n)
    (hD : ∀ y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ BbImpl, ∃ b ∈ BbImpl, v b = 1 ∧ x * b = a)
    (w : X.K) (hw : v w = 1) : X.D j w ∈ v.valuationSubring := by
  obtain ⟨a, ha, b, hb, hvb, hwb⟩ := hunit w hw
  have hb0Impl : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hvb
    exact zero_ne_one hvb
  have hAevalEqMapInv : b⁻¹ ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvb, inv_one]
  have hwO : w ∈ v.valuationSubring := (v.mem_valuationSubring_iff _).mpr hw.le
  have h1 := hasDerivAtGtExpIdentity X q v R BbImpl hq hind hR hB hOneBound_30 j hD a ha
  have h2 := hasDerivAtGtExpIdentity X q v R BbImpl hq hind hR hB hOneBound_30 j hD b hb
  have : X.D j w = b⁻¹ * (X.D j a - w * X.D j b) := by
    rw [← hwb, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [this]
  exact mul_mem hAevalEqMapInv (sub_mem h1 (mul_mem hwO h2))

theorem eNNRealMemValuationSubring
    (hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ v.valuationSubring)
    (hunit : ∀ x, v x = 1 → ∃ a ∈ BbImpl, ∃ b ∈ BbImpl, v b = 1 ∧ x * b = a)
    (u : Fin X.n → X.K) (hu : ∀ l, v.valuationSubring.valuation (u l) = 1) :
    MilnorWood.eNNReal_2 (⇑X.D) u ∈ v.valuationSubring := by
  apply univMembership
  intro a l
  simp only [Matrix.of_apply]
  have hvu : v (u l) = 1 := by
    have := (v.isEquiv_valuation_valuationSubring.eq_iff (r := u l) (s := 1)).mpr
      (by rw [hu, map_one])
    rwa [map_one] at this
  rw [div_eq_mul_inv]
  refine mul_mem (valuationSubringMembership_7 X q v R BbImpl hq hind hR hB hOneBound_30 a (hD a) hunit (u l) hvu) ?_
  rw [Valuation.mem_valuationSubring_iff, map_inv₀, hvu, inv_one]

end finite

section core

variable {M r : ℕ} (X : Site M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (j0Impl : Fin r) (E : ℕ)
  (HomogeneousStdElimFderivData Hc : MvPolynomial (Fin X.n) ℤ)

abbrev den : X.K :=
  aeval (X.x ∘ X.T) HomogeneousStdElimFderivData * aeval (X.x ∘ X.T) Hc ^ (E + 1) * aeval X.x (B j0Impl)

theorem aevalIdentity_429 (hE : (B j0Impl).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    aeval X.x (B j0Impl) = X.x b ^ E * aeval (fun i => X.x i / X.x b) (B j0Impl) := by
  conv_lhs => rw [show X.x = fun i => X.x b * (X.x i / X.x b) from funext fun i => by field_simp]
  exact aevalIdentity_33 _ hE _ _

theorem sMemEval (hE : (B j0Impl).IsHomogeneous E) (O : ValuationSubring X.K) (hdivImpl : IsDivisorialImpl X.n O)
    (W : O.ValueGroup) (valuationAeval : O.valuation (aeval (X.x ∘ X.T) HomogeneousStdElimFderivData) ≤ W)
    (hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ W)
    (hcvImpl : ∀ b u, X.x b ≠ 0 → (∀ k, X.x k / X.x b ∈ O) → X.addLeCard u ≠ 0 →
      ((∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1) →
        ∀ l, O.valuation (u l) = 1) → O.valuation (den X B j0Impl E HomogeneousStdElimFderivData Hc * X.addLeCard u) ≤ W ^ (E + 2))
    (m i : ℕ) (f : X.K) (hf : X.WittVectorMvPolynomialCondition B m i f) :
    O.valuation (den X B j0Impl E HomogeneousStdElimFderivData Hc ^ (m + i) * f) ≤ (W ^ (E + 2)) ^ (m + i) := by
  obtain ⟨b, hb0Impl, hbO⟩ := valuationLtOne_4 X O
  obtain ⟨u, hu0, hF, hsecImpl⟩ := hf O b hdivImpl hb0Impl hbO
  refine valuationLePow_14 O _ f (X.x b) (X.addLeCard u) m i hb0Impl hu0 hF _ ?_ (hcvImpl b u hb0Impl hbO hu0 hsecImpl)
  have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B j0Impl)) ≤ 1 := by
    have := aevalBound O (fun i => X.x i / X.x b) (B j0Impl) _ le_rfl 1 le_rfl
      (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    rwa [one_pow] at this
  have : den X B j0Impl E HomogeneousStdElimFderivData Hc * X.x b = aeval (X.x ∘ X.T) HomogeneousStdElimFderivData *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ (E + 1) * aeval (fun i => X.x i / X.x b) (B j0Impl) := by
    rw [den, aevalIdentity_429 X B j0Impl E hE b hb0Impl]
    ring
  rw [this, map_mul, map_mul, map_pow]
  calc _ ≤ W * W ^ (E + 1) * 1 := mul_le_mul' (mul_le_mul' valuationAeval (pow_le_pow_left' (hAx b) _)) hβ
    _ = W ^ (E + 2) := by rw [mul_one, ← pow_succ']

theorem denEqAeval (hE : (B j0Impl).IsHomogeneous E) (b : Fin (M + 1)) (hb : X.x b ≠ 0) :
    den X B j0Impl E HomogeneousStdElimFderivData Hc = aeval (X.x ∘ X.T) HomogeneousStdElimFderivData * aeval (X.x ∘ X.T) Hc *
      (aeval (X.x ∘ X.T) Hc * X.x b) ^ E * aeval (fun i => X.x i / X.x b) (B j0Impl) := by
  rw [den, aevalIdentity_429 X B j0Impl E hE b hb]
  ring

end core

end poleDivisor

theorem poleDivisor : LiftAvoidsCentersCondition_4 := by
  intro pole divisor G G' hlift poleDivisor_2 bound clear g M r B e X hdata hX hB
  obtain ⟨j0Impl, hj0⟩ := hB
  have hM : M ≤ g := by have := hdata.1; omega
  have hind : AlgebraicIndependent ℚ (X.x ∘ X.T) := X.basis.1
  have hn : X.n ≤ M + 1 := by
    have hT : Function.Injective X.T := Function.Injective.of_comp hind.injective
    simpa using Fintype.card_le_of_injective X.T hT
  have hBasisIdentity_2 : IndexMatrixCondition (g + 1) (poleDivisor.submoduleInProof_574 X).τ :=
    ⟨hind, by omega, M + 1, by omega, X.x,
      fun l => poleDivisor.algOfSize (hX l) (by omega), X.top⟩
  obtain ⟨HomogeneousStdElimFderivData, hHouse, hCone_21, valuationAeval⟩ := (bound (g + 1) X.n (poleDivisor.submoduleInProof_574 X) hBasisIdentity_2).1
  obtain ⟨Hc, hHcNonneg, hPowEqBy_133, -, hHc⟩ := clear (g + 1) X.n (by omega)
  have castAddInProof_8 : B j0Impl ≠ 0 := by
    rintro h
    rw [h, map_zero] at hj0
    exact hj0 rfl
  have hE := (hdata.2.1 j0Impl).1
  have naturalInProof_39 : e j0Impl ≤ g := by
    rw [← hE.totalDegree castAddInProof_8]
    exact (hdata.2.1 j0Impl).2.1
  set E := e j0Impl with hBallIdentity_2
  have hA0Impl : aeval (X.x ∘ X.T) Hc ≠ 0 := poleDivisor.mvPolynomialNeZero hind hHcNonneg
  refine ⟨poleDivisor.den X B j0Impl E HomogeneousStdElimFderivData Hc, ?_, ?_⟩
  · exact mul_ne_zero (mul_ne_zero (poleDivisor.mvPolynomialNeZero hind hHouse) (pow_ne_zero _ hA0Impl)) hj0
  intro m i f hf
  refine ⟨?_, ?_⟩
  · by_contra hni
    have hEqInProof_35 : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (X.x ∘ X.T) := by
      refine ⟨hind.extendScalars _, fun s hs hsub => X.basis.2 s ?_ hsub⟩
      exact hs.restrictScalars (algebraMap ℚ (⊥ : IntermediateField ℚ X.K)).injective
    have hfg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG := by
      apply IntermediateField.FG.of_restrictScalars (K := ℚ)
      rw [IntermediateField.restrictScalars_top]
      exact (poleDivisor.submoduleInProof_574 X).fg
    obtain ⟨q, v, R, BbImpl, -, hq, shiftInProof_7, polynomialAeval_26, hR, hB1, -, hOneBound_30, hunit⟩ :=
      pole X.K ⊥ hfg X.n (X.x ∘ X.T) hEqInProof_35 _ (fun h => hni (poleDivisor.isIntegralInProof_143 _ _ h))
    have heq := v.isEquiv_valuation_valuationSubring
    set ι := algebraMap ℚ (⊥ : IntermediateField ℚ X.K) with algebraicClosureAlgebraMap_2
    have hIsUnitEqMapNeZeroIff : Function.Surjective ι := fun w =>
      ⟨IntermediateField.botEquiv ℚ X.K w, by
        rw [algebraicClosureAlgebraMap_2, ← IntermediateField.botEquiv_symm, AlgEquiv.symm_apply_apply]⟩
    have hψ : Function.Bijective (MvPolynomial.map (σ := Fin X.n) ι) :=
      ⟨MvPolynomial.map_injective _ ι.injective, MvPolynomial.map_surjective _ hIsUnitEqMapNeZeroIff⟩
    set hValueEqZero_31 := RingEquiv.ofBijective _ hψ
    obtain ⟨q', rfl⟩ := hψ.2 q
    have hq' : Prime q' := (MulEquiv.prime_iff hValueEqZero_31).mp hq
    have hFilterGtMvPolynomial : ∀ p : MvPolynomial (Fin X.n) ℚ,
        aeval (X.x ∘ X.T) (MvPolynomial.map ι p) = aeval (X.x ∘ X.T) p := fun p =>
      MvPolynomial.aeval_map_algebraMap _ _ _
    have hnd : ∀ c, ¬ q' ∣ c → ¬ MvPolynomial.map ι q' ∣ MvPolynomial.map ι c := by
      intro c hc h
      apply hc
      have := map_dvd hValueEqZero_31.symm h
      rwa [show MvPolynomial.map ι q' = hValueEqZero_31 q' from rfl, show MvPolynomial.map ι c = hValueEqZero_31 c from rfl,
        RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at this
    have hpmImpl := fun p => poleDivisor.aevalMemValuationSubring X _ v R BbImpl hq hEqInProof_35.1 hR hB1 hOneBound_30 p
    set O := v.valuationSubring
    have hnposInProof : ∀ k, (X.x ∘ X.T) k ∈ O := fun k => by simpa using (hpmImpl (MvPolynomial.X k)).1
    have hcont : ArithmeticCondition_2 O (X.x ∘ X.T) := ⟨fun r' => by
      simpa using (hpmImpl (MvPolynomial.C (ι r'))).1, hnposInProof⟩
    have hIsLocalRingDistinct : ∀ c, ¬ q' ∣ c → O.valuation (aeval (X.x ∘ X.T) c) = 1 := by
      intro c hc
      obtain ⟨h1, h2⟩ := hpmImpl (MvPolynomial.map ι c)
      have h2 := h2 (hnd c hc)
      rw [hFilterGtMvPolynomial] at h1 h2
      rw [← O.valuation_le_one_iff] at h1 h2
      rw [map_inv₀] at h2
      have hc0 : c ≠ 0 := by rintro rfl; exact hc (dvd_zero _)
      have hx0 : aeval (X.x ∘ X.T) c ≠ 0 := fun h => hc0 (hind (h.trans (map_zero _).symm))
      exact le_antisymm h1 ((inv_le_one₀ ((Valuation.pos_iff _).mpr hx0)).mp h2)
    have hValuationEqBy_19 : O.valuation (aeval (X.x ∘ X.T) q') < 1 := by
      rw [← hFilterGtMvPolynomial]
      have := (heq.lt_iff_lt (x := aeval (X.x ∘ X.T) (MvPolynomial.map ι q')) (y := 1)).mp
        (by rwa [map_one])
      rwa [map_one] at this
    obtain ⟨hDifferentiableOn, hDivisorPoleDivisor⟩ := (divisor X.n (poleDivisor.submoduleInProof_574 X) O).1 q' hq' hcont hValuationEqBy_19 hIsLocalRingDistinct
    have hDivisorIdentity := (divisor X.n (poleDivisor.submoduleInProof_574 X) O).2.2
    have hle1 : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ 1 := fun k =>
      (O.valuation_le_one_iff _).mpr (hnposInProof k)
    have hValuationIdentity_31 : O.valuation (aeval (X.x ∘ X.T) HomogeneousStdElimFderivData) ≤ 1 := by
      simpa using poleDivisor.aevalBound O _ HomogeneousStdElimFderivData _ le_rfl 1 le_rfl hle1
    have hA1 : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ 1 := by
      simpa using poleDivisor.aevalBound O _ Hc _ le_rfl 1 le_rfl hle1
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ 1 := fun k => by
      simpa using hHc (poleDivisor.submoduleInProof_574 X) O (X.x k)
        (poleDivisor.algOfSize (hX k) (by omega)) 1 le_rfl hle1
    have key := poleDivisor.sMemEval X B j0Impl E HomogeneousStdElimFderivData Hc hE O hDifferentiableOn 1 hValuationIdentity_31 hAx ?_ m i f hf
    · rw [one_pow, one_pow, O.valuation_le_one_iff] at key
      exact absurd ((v.mem_valuationSubring_iff _).mp key) (not_le.mpr shiftInProof_7)
    intro b u hb0Impl hbO hu0 hsecImpl
    rw [one_pow, poleDivisor.matrixIdentity_147]
    have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B j0Impl)) ≤ 1 := by
      simpa using poleDivisor.aevalBound O (fun i => X.x i / X.x b) (B j0Impl) _ le_rfl 1 le_rfl
        (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
    have hden := poleDivisor.denEqAeval X B j0Impl E HomogeneousStdElimFderivData Hc hE b hb0Impl
    rw [hden]
    set A := aeval (X.x ∘ X.T) Hc
    set β := aeval (fun i => X.x i / X.x b) (B j0Impl)
    set V := MilnorWood.eNNReal_2 (⇑(poleDivisor.submoduleInProof_574 X).D) u
    by_cases hdvd : q' ∣ MvPolynomial.map (algebraMap ℤ ℚ) HomogeneousStdElimFderivData
    · obtain ⟨r', hr'⟩ := hdvd
      have hAevalIdentity_231 : aeval (X.x ∘ X.T) HomogeneousStdElimFderivData = aeval (X.x ∘ X.T) q' * aeval (X.x ∘ X.T) r' := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ, hr', map_mul]
      have hValuationIdentity_28 : O.valuation (aeval (X.x ∘ X.T) r') ≤ 1 := by
        rw [O.valuation_le_one_iff, ← hFilterGtMvPolynomial]
        exact (hpmImpl _).1
      have hqv : O.valuation (aeval (X.x ∘ X.T) q' * V) ≤ 1 :=
        (O.valuation_le_one_iff _).mpr (hDivisorPoleDivisor u)
      have : aeval (X.x ∘ X.T) HomogeneousStdElimFderivData * A * (A * X.x b) ^ E * β * V =
          aeval (X.x ∘ X.T) q' * V * aeval (X.x ∘ X.T) r' * A * (A * X.x b) ^ E * β := by
        rw [hAevalIdentity_231]
        ring
      rw [this, map_mul, map_mul, map_mul, map_mul, map_mul, map_pow]
      calc _ ≤ 1 * 1 * 1 * 1 ^ E * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hqv hValuationIdentity_28) hA1)
              (pow_le_pow_left' (hAx b) _)) hβ
        _ = 1 := by simp
    · have hu1 : O.valuation (aeval (X.x ∘ X.T) HomogeneousStdElimFderivData) = 1 := by
        rw [← MvPolynomial.aeval_map_algebraMap ℚ]
        exact hIsLocalRingDistinct _ hdvd
      have hD : ∀ j y, IsIntegral (ring (X.x ∘ X.T)) y → X.D j y ∈ O := fun j y hy =>
        valuationAeval O hcont hu1 y hy j
      have hreg := poleDivisor.eNNRealMemValuationSubring X _ v R BbImpl hq hEqInProof_35.1 hR hB1 hOneBound_30 hD hunit
      by_cases hc : ∃ j, O.valuation (aeval (fun i => X.x i / X.x b) (B j)) = 1
      · have hvImpl : O.valuation V ≤ 1 := (O.valuation_le_one_iff _).mpr (hreg u (hsecImpl hc))
        rw [map_mul, map_mul, map_mul, map_mul, map_pow]
        calc _ ≤ 1 * 1 * 1 ^ E * 1 * 1 :=
              mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hValuationIdentity_31 hA1)
                (pow_le_pow_left' (hAx b) _)) hβ) hvImpl
          _ = 1 := by simp
      · push Not at hc
        have hLtOfMulLtMulLeftIdentity : O.valuation β < 1 := lt_of_le_of_ne hβ (hc j0Impl)
        have hValueNeZero : (A * X.x b) ^ E * β ≠ 0 := by
          have : (A * X.x b) ^ E * β = A ^ E * aeval X.x (B j0Impl) := by
            rw [poleDivisor.aevalIdentity_429 X B j0Impl E hE b hb0Impl]
            ring
          rw [this]
          exact mul_ne_zero (pow_ne_zero _ hA0Impl) hj0
        have hWithZeroIdentity_3 : O.valuation ((A * X.x b) ^ E * β) < 1 := by
          rw [map_mul, map_pow]
          calc _ ≤ 1 ^ E * O.valuation β := mul_le_mul' (pow_le_pow_left' (hAx b) _) le_rfl
            _ < 1 := by rw [one_pow, one_mul]; exact hLtOfMulLtMulLeftIdentity
        obtain ⟨u₀, minimalPeriodInProof, hle⟩ := hDivisorIdentity _ hValueNeZero hDifferentiableOn hWithZeroIdentity_3
        have h2 : O.valuation ((A * X.x b) ^ E * β * V) ≤ 1 := by
          refine (hle u).trans ?_
          rw [pow_one]
          exact (O.valuation_le_one_iff _).mpr (hreg u₀ minimalPeriodInProof)
        have : aeval (X.x ∘ X.T) HomogeneousStdElimFderivData * A * (A * X.x b) ^ E * β * V =
            aeval (X.x ∘ X.T) HomogeneousStdElimFderivData * A * ((A * X.x b) ^ E * β * V) := by ring
        rw [this, map_mul, map_mul]
        calc _ ≤ 1 * 1 * 1 := mul_le_mul' (mul_le_mul' hValuationIdentity_31 hA1) h2
          _ = 1 := by simp
  · intro l O hO
    obtain ⟨⟨-, hz⟩, hzlImpl, -⟩ := hO 0
    have inlInProof_57 : (X.x ∘ X.T) l ≠ 0 := by
      intro h
      exact (hind.transcendental l).ne_zero h
    have inlInProof_60 : 1 < O.valuation ((X.x ∘ X.T) l) := by
      rw [Function.update_self, map_inv₀] at hzlImpl
      exact (inv_lt_one₀ ((Valuation.pos_iff _).mpr inlInProof_57)).mp hzlImpl
    have hFixingSubgroupEqMemFixingSubgroup : ∀ k, O.valuation ((X.x ∘ X.T) k) ≤ O.valuation ((X.x ∘ X.T) l) := by
      intro k
      by_cases hk : k = l
      · rw [hk]
      have := hz k
      rw [Function.update_of_ne hk] at this
      exact ((O.valuation_le_one_iff _).mpr this).trans inlInProof_60.le
    obtain ⟨hDifferentiableOn, hDivisorPoleDivisor_2⟩ := (divisor X.n (poleDivisor.submoduleInProof_574 X) O).2.1 l hO
    set ElimInlCondition := O.valuation ((X.x ∘ X.T) l) with valuationInProof_105
    set N := G (g + 1) with hXIdentity_2
    have hMemValuationSubringIff_2 : 1 ≤ ElimInlCondition := inlInProof_60.le
    have hValuationIdentity_89 : O.valuation (aeval (X.x ∘ X.T) HomogeneousStdElimFderivData) ≤ ElimInlCondition ^ N :=
      poleDivisor.aevalBound O _ HomogeneousStdElimFderivData N hCone_21.1 ElimInlCondition hMemValuationSubringIff_2 hFixingSubgroupEqMemFixingSubgroup
    have hAB : O.valuation (aeval (X.x ∘ X.T) Hc) ≤ ElimInlCondition ^ N :=
      poleDivisor.aevalBound O _ Hc N hPowEqBy_133.1 ElimInlCondition hMemValuationSubringIff_2 hFixingSubgroupEqMemFixingSubgroup
    have hAx : ∀ k, O.valuation (aeval (X.x ∘ X.T) Hc * X.x k) ≤ ElimInlCondition ^ N := fun k =>
      hHc (poleDivisor.submoduleInProof_574 X) O (X.x k) (poleDivisor.algOfSize (hX k) (by omega))
        ElimInlCondition hMemValuationSubringIff_2 hFixingSubgroupEqMemFixingSubgroup
    have key := poleDivisor.sMemEval X B j0Impl E HomogeneousStdElimFderivData Hc hE O hDifferentiableOn (ElimInlCondition ^ N) hValuationIdentity_89 hAx ?_ m i f hf
    · rw [← O.valuation_le_one_iff, map_div₀, map_pow]
      refine div_le_one_of_le₀ (key.trans ?_) zero_le
      rw [← pow_mul, ← pow_mul, ← mul_assoc]
      refine pow_le_pow_right' hMemValuationSubringIff_2 ?_
      have := poleDivisor.sqrtLeExp hlift g E naturalInProof_39
      rw [← hXIdentity_2] at this
      exact Nat.mul_le_mul_right _ this
    · intro b u hb0Impl hbO hu0 _
      have hvol : O.valuation (X.addLeCard u) ≤ 1 := by
        rw [poleDivisor.matrixIdentity_147, O.valuation_le_one_iff]
        exact hDivisorPoleDivisor_2 u
      have hβ : O.valuation (aeval (fun i => X.x i / X.x b) (B j0Impl)) ≤ 1 := by
        have := poleDivisor.aevalBound O (fun i => X.x i / X.x b) (B j0Impl) _ le_rfl 1 le_rfl
          (fun i => (O.valuation_le_one_iff _).mpr (hbO i))
        rwa [one_pow] at this
      rw [poleDivisor.denEqAeval X B j0Impl E HomogeneousStdElimFderivData Hc hE b hb0Impl, map_mul, map_mul, map_mul, map_mul,
        map_pow]
      calc _ ≤ ElimInlCondition ^ N * ElimInlCondition ^ N * (ElimInlCondition ^ N) ^ E * 1 * 1 :=
            mul_le_mul' (mul_le_mul' (mul_le_mul' (mul_le_mul' hValuationIdentity_89 hAB)
              (pow_le_pow_left' (hAx b) _)) hβ) hvol
        _ = (ElimInlCondition ^ N) ^ (E + 2) := by rw [mul_one, mul_one, pow_add, mul_comm, sq]

end Arithmetic.Brody
