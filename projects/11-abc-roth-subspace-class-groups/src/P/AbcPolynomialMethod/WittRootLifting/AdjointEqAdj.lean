import P.AbcPolynomialMethod.WittRootLifting.WittVectorTeichmullerCoeffPos
import P.AbcPolynomialMethod.WittRootLifting.PrimeCharPCondition
import P.AbcPolynomialMethod.WittRootLifting.SubmoduleMemMap
import P.AbcPolynomialMethod.WittRootLifting.SumMemSubmodule
import P.AbcPolynomialMethod.WittRootLifting.WittVector

section

noncomputable section

namespace ExplicitBounds.elimIdentity_128

open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials Polynomial

section Roots

variable {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] {N : ℕ}

private theorem coeffIdentity_4 {R : Type} [CommRing R] (a : WittVector p R) (m : ℕ) :
    (a ^ m).coeff 0 = a.coeff 0 ^ m := by
  rw [← WittVector.constantCoeff_apply, map_pow, WittVector.constantCoeff_apply]

private abbrev wittVector_101 (i : Fin N) : WittVector p (Fin N → Ω) →+* WittVector p Ω :=
  WittVector.map (Pi.evalRingHom (fun _ : Fin N => Ω) i)

private abbrev wittVector_107 : WittVector p Ω →+* WittVector p (Fin N → Ω) :=
  WittVector.map (Pi.constRingHom (Fin N) Ω)

private theorem coeffEqProj (a : WittVector p (Fin N → Ω)) (j : ℕ) (i : Fin N) :
    a.coeff j i = (wittVector_101 i a).coeff j := by
  simp [WittVector.map_coeff]

private theorem aEqB_87 {a b : WittVector p (Fin N → Ω)}
    (h : ∀ i, wittVector_101 i a = wittVector_101 i b) : a = b :=
  WittVector.ext fun j => funext fun i => by rw [coeffEqProj, coeffEqProj, h]

private theorem wittVectorEqA_3 (i : Fin N) (a : WittVector p Ω) :
    wittVector_101 i (wittVector_107 a) = a :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem wittVectorIdentity_154 (i : Fin N) (f : Fin N → WittVector p Ω) :
    wittVector_101 i (WittVector.mk p fun j i => (f i).coeff j) = f i :=
  WittVector.ext fun j => by simp [WittVector.map_coeff]

private theorem wittVectorEqEval_7 (i : Fin N) (q : (WittVector p Ω)[X]) (t : WittVector p (Fin N → Ω)) :
    wittVector_101 i ((q.map wittVector_107).eval t) = q.eval (wittVector_101 i t) := by
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map]
  congr 1
  have : (wittVector_101 (p := p) (Ω := Ω) i).comp wittVector_107 = RingHom.id _ :=
    RingHom.ext (wittVectorEqA_3 i)
  rw [this, Polynomial.map_id]

private theorem wittVectorEqCoeff_8 {M : ℕ} (c : Fin (M + 1) → WittVector p Ω)
    (I : WittVector p (Fin N → Ω)) (i : Fin N) :
    (∑ j : Fin (M + 1), wittVector_107 (c j) * I ^ (j : ℕ)).coeff 0 i =
      ∑ j : Fin (M + 1), (c j).coeff 0 * I.coeff 0 i ^ (j : ℕ) := by
  rw [← WittVector.constantCoeff_apply, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_pow, Pi.mul_apply, Pi.pow_apply, WittVector.constantCoeff_apply,
    WittVector.constantCoeff_apply, WittVector.map_coeff]
  rfl

end Roots

private theorem sumEqZ {F : Type} [Field F] {M : ℕ} {t z : F} (c : Fin (M + 1) → F)
    (ht : t ≠ 0) (h : t ^ M * z = ∑ j : Fin (M + 1), c j * t ^ (M - j)) :
    ∑ j : Fin (M + 1), c j * t⁻¹ ^ (j : ℕ) = z := by
  apply mul_left_cancel₀ (pow_ne_zero M ht)
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_sub₀ _ ht (Nat.lt_succ_iff.1 j.2), inv_pow]
  ring

theorem adjointEqAdj (N M n k : ℕ) (hn : 0 < n) :
    ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type)
      [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
      (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : idealMvPowerSeries K fun _ : ζ => n) (y : Ω),
      (∀ i, (derivativeEval ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ submoduleDep p _ K 1 k →
      (∀ i, y = ev K _ (Z i) R) →
      (∑ i, derivativeEval ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ submoduleInProof_17 p K n x k' := by
  obtain ⟨c₂, hc₂⟩ := explicitBounds_83 N 2 n
  obtain ⟨c₄, hc₄⟩ := explicitBounds_83 1 (1 + M * c₂ + M * (N + 2)) n
  refine ⟨c₄ * k + 1, (N + 2 + 1) * (c₄ * k + 1), Nat.succ_pos _, ?_⟩
  intro p _ K _ _ η ζ Ω _ _ x ε Z a R y hw hx hZImpl aevalCoeff_5 hy
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have gen : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)) (l : ι),
      CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (F l) := fun F l => by
    rw [Nat.cast_one]; exact oneMulInProof K n F l
  obtain ⟨g, hg⟩ : ∃ g : (WittVector p Ω)[X], g = ∏ i, (X - C (ε i)) := ⟨_, rfl⟩
  have hgm : g.Monic := hg ▸ monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)
  have hCoeffLeN : g.natDegree = N := by
    rw [hg, natDegree_prod_of_monic _ _ fun i _ => monic_X_sub_C (ε i)]; simp
  obtain ⟨e, he⟩ : ∃ e : Fin N → Ω, e = fun i => (ε i).coeff 0 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → Ω, d = fun i => ((derivative g).eval (ε i)).coeff 0 := ⟨_, rfl⟩
  obtain ⟨v, hvImpl⟩ : ∃ v : Fin N → Ω, v = fun i => (derivativeEval ε i).coeff 0 := ⟨_, rfl⟩
  have hMulIdentity_28 : ∀ i, v i = d i * e i := fun i => by
    simp only [hvImpl, hd, he, derivativeEval, ← hg, WittVector.mul_coeff_zero]
  have hv0Impl : ∀ i, v i ≠ 0 := fun i => by rw [hvImpl]; exact hw i
  have hd0Impl : ∀ i, d i ≠ 0 := fun i => left_ne_zero_of_mul (hMulIdentity_28 i ▸ hv0Impl i)
  have he0 : ∀ i, e i ≠ 0 := fun i => right_ne_zero_of_mul (hMulIdentity_28 i ▸ hv0Impl i)
  obtain ⟨u₀, minimalPeriodInProof⟩ : ∃ u₀ : Fin N → Ω, u₀ = fun i => (v i)⁻¹ := ⟨_, rfl⟩
  have hvu : v * u₀ = 1 := funext fun i => by
    simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodInProof]; exact mul_inv_cancel₀ (hv0Impl i)
  have hcoefImpl : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (wittVector_107 (x l))) →
        ∀ m, CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) ((g.map wittVector_107).coeff m) := by
    intro ι F hF m
    rw [coeff_map]
    rcases lt_trichotomy m N with hm | hm | hm
    · obtain ⟨l, hl⟩ := hx m hm
      rw [← hg] at hl; rw [hl]; exact hF l
    · rw [hm, show g.coeff N = 1 from hCoeffLeN ▸ hgm.coeff_natDegree, map_one]
      simpa using (wittVector_76 K n F 1).mono (Nat.cast_nonneg 1)
    · rw [coeff_eq_zero_of_natDegree_lt (hCoeffLeN ▸ hm), map_zero]; exact wittVectorZeroCoeff K n F _
  have hWittVector_3 : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      (∀ l, CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (wittVector_107 (x l))) →
        ∀ m, CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (((derivative g).map wittVector_107).coeff m) := by
    intro ι F hF m
    rw [← derivative_map, coeff_derivative]
    have h1 : CoeffSubmoduleCondition_2 p K n F ((0 : ℕ) : ℝ) ((m : WittVector p (Fin N → Ω)) + 1) := by
      simpa using wittVector_76 K n F (m + 1)
    simpa using (hcoefImpl F hF (m + 1)).mul h1
  have hWittVectorEqNatDegreeMapLe : (g.map (wittVector_107 (N := N))).natDegree ≤ N := natDegree_map_le.trans hCoeffLeN.le
  have hDLeN : ((derivative g).map (wittVector_107 (N := N))).natDegree ≤ N :=
    natDegree_map_le.trans ((natDegree_derivative_le g).trans (by rw [hCoeffLeN]; exact Nat.sub_le N 1))
  have hWittVector : ∀ {ι : Type} (F : ι → WittVector p (Fin N → Ω)),
      CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) →
        (∀ l, CoeffSubmoduleCondition_2 p K n F ((1 : ℕ) : ℝ) (wittVector_107 (x l))) →
        CoeffSubmoduleCondition_2 p K n F ((N + 1) * 1 : ℕ)
          (((derivative g).map wittVector_107).eval (WittVector.teichmuller p e)) :=
    fun F heImpl hF => CoeffSubmoduleCondition_2.eval _ (hWittVector_3 F hF) heImpl hDLeN
  have hNatDegreeLeN : (((derivative g).map wittVector_107).eval (WittVector.teichmuller p e)).coeff 0 = d :=
    funext fun i => by
      rw [coeffEqProj, wittVectorEqEval_7]
      simp only [wittVector_101, WittVector.map_teichmuller, hd]
      exact ExplicitBounds.WittVectorSubfieldCarrier.evalIdentity_78 _ (by simp [WittVector.teichmuller_coeff_zero, he])
  have hΛ : (((derivative g).map wittVector_107).eval (WittVector.teichmuller p e) *
      WittVector.teichmuller p e).coeff 0 = v := by
    rw [WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i; exact (hMulIdentity_28 i).symm
  set F₁ : Option η → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p e) fun l => wittVector_107 (x l)
  set F₂ : Option (Option η) → WittVector p (Fin N → Ω) :=
    fun o => o.elim (WittVector.teichmuller p u₀) F₁
  have hWittVectorEqGen : CoeffSubmoduleCondition_2 p K n F₁ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₁ none
  have hWittVectorEqGen_2 : CoeffSubmoduleCondition_2 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p u₀) := gen F₂ none
  have hWittVectorEqGen_3 : CoeffSubmoduleCondition_2 p K n F₂ ((1 : ℕ) : ℝ) (WittVector.teichmuller p e) := gen F₂ (some none)
  have hGenIdentity_2 : ∀ l, CoeffSubmoduleCondition_2 p K n F₁ ((1 : ℕ) : ℝ) (wittVector_107 (x l)) := fun l => gen F₁ (some l)
  have hWittVectorEqCastOne : ∀ l, CoeffSubmoduleCondition_2 p K n F₂ ((1 : ℕ) : ℝ) (wittVector_107 (x l)) :=
    fun l => gen F₂ (some (some l))
  have hv₁ : CoeffSubmoduleCondition_2 p K n F₁ ((N + 2 : ℕ) : ℝ) (WittVector.teichmuller p v) := by
    have h := ((hWittVector F₁ hWittVectorEqGen hGenIdentity_2).mul hWittVectorEqGen).wittVectorTeichmuller_5
    rw [hΛ] at h
    exact h.mono (Nat.cast_le.2 (by omega))
  set submonoidInProof_6 := ((derivative g).map wittVector_107).eval (WittVector.teichmuller p e) *
    WittVector.teichmuller p u₀ with polynomialInProof_118
  have hI : CoeffSubmoduleCondition_2 p K n F₂ ((N + 2 : ℕ) : ℝ) submonoidInProof_6 :=
    ((hWittVector F₂ hWittVectorEqGen_3 hWittVectorEqCastOne).mul hWittVectorEqGen_2).mono (Nat.cast_le.2 (by omega))
  have hI0 : submonoidInProof_6.coeff 0 = fun i => (e i)⁻¹ := by
    rw [polynomialInProof_118, WittVector.mul_coeff_zero, hNatDegreeLeN, WittVector.teichmuller_coeff_zero]
    funext i
    simp only [Pi.mul_apply, minimalPeriodInProof]
    rw [hMulIdentity_28 i, mul_inv, ← mul_assoc, mul_inv_cancel₀ (hd0Impl i), one_mul]
  set wittVectorCoeff_6 : WittVector p (Fin N → Ω) := WittVector.mk p fun j i => (ε i).coeff j with hMatrixIdentity_4
  have hε0 : wittVectorCoeff_6.coeff 0 = e := by rw [hMatrixIdentity_4, WittVector.coeff_mk, he]
  have hDerivativeIdentity_5 : (((derivative g).map wittVector_107).eval wittVectorCoeff_6).coeff 0 = d := funext fun i => by
    rw [coeffEqProj, wittVectorEqEval_7, hMatrixIdentity_4, wittVectorIdentity_154, hd]
  have hInfinitePlace : CoeffSubmoduleCondition_2 p K n F₂ c₂ wittVectorCoeff_6 := by
    refine hc₂ p K _ _ F₂ (g.map wittVector_107) wittVectorCoeff_6 (e * u₀) hWittVectorEqNatDegreeMapLe
      (fun m => (hcoefImpl F₂ hWittVectorEqCastOne m).mono (by norm_num)) ?_ ?_ ?_ ?_
    · refine aEqB_87 fun i => ?_
      rw [wittVectorEqEval_7, hMatrixIdentity_4, wittVectorIdentity_154, map_zero, hg, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    · rw [derivative_map, hDerivativeIdentity_5]
      funext i
      simp only [Pi.mul_apply, Pi.one_apply, minimalPeriodInProof]
      rw [hMulIdentity_28 i, mul_inv, mul_comm (d i)⁻¹, ← mul_assoc, mul_inv_cancel₀ (he0 i), one_mul,
        inv_mul_cancel₀ (hd0Impl i)]
    · rw [hε0]; exact hWittVectorEqGen_3.mono (by norm_num)
    · rw [map_mul]; exact (hWittVectorEqGen_3.mul hWittVectorEqGen_2).mono (by norm_num)
  set subringZMod : ζ → WittVector p (Fin N → Ω) := fun w => WittVector.mk p fun j i => (Z i w).coeff j
    with hZModEqSubgroup
  have hZ0 : ∀ w, (∑ j : Fin (M + 1), wittVector_107 (x (a w j)) * submonoidInProof_6 ^ (j : ℕ)).coeff 0 =
      (subringZMod w).coeff 0 := fun w => by
    funext i
    rw [wittVectorEqCoeff_8, hI0]
    simp only [hZModEqSubgroup, WittVector.coeff_mk, he]
    have hz := congrArg WittVector.constantCoeff (hZImpl i w)
    simp only [map_mul, map_pow, map_sum, WittVector.constantCoeff_apply] at hz
    exact sumEqZ _ (by simpa [he] using he0 i) hz
  have hZc : ∀ w, CoeffSubmoduleCondition_2 p K n F₂ c₄ (subringZMod w) := fun w => by
    have hA : CoeffSubmoduleCondition_2 p K n F₂ (M * c₂ : ℕ) (wittVectorCoeff_6 ^ M) := hInfinitePlace.pow M
    have hB : CoeffSubmoduleCondition_2 p K n F₂ (1 + M * c₂ : ℕ)
        (-(∑ j : Fin (M + 1), wittVector_107 (x (a w j)) * wittVectorCoeff_6 ^ (M - j))) :=
      CoeffSubmoduleCondition_2.existsCharZeroIsAlgClosed <| sumMembership_45 _ _ fun j _ => ((hWittVectorEqCastOne _).mul (hInfinitePlace.pow (M - j))).mono
        (Nat.cast_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _))
    have hΨ : CoeffSubmoduleCondition_2 p K n F₂ (1 + M * (N + 2) : ℕ)
        (∑ j : Fin (M + 1), wittVector_107 (x (a w j)) * submonoidInProof_6 ^ (j : ℕ)) :=
      sumMembership_45 _ _ fun j _ => ((hWittVectorEqCastOne _).mul (hI.pow j)).mono (Nat.cast_le.2
        (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 j.2)) _))
    refine hc₄ p K _ _ F₂
      (C (wittVectorCoeff_6 ^ M) * X + C (-(∑ j : Fin (M + 1), wittVector_107 (x (a w j)) * wittVectorCoeff_6 ^ (M - j))))
      (subringZMod w) ((submonoidInProof_6 ^ M).coeff 0) natDegree_linear_le ?_ ?_ ?_ ?_ ?_
    · intro m
      rw [coeff_add, coeff_C_mul_X, coeff_C]
      refine CoeffSubmoduleCondition_2.add ?_ ?_
      · split_ifs
        · exact hA.mono (Nat.cast_le.2 ((Nat.le_add_left _ 1).trans (Nat.le_add_right _ _)))
        · exact wittVectorZeroCoeff K n F₂ _
      · split_ifs
        · exact hB.mono (Nat.cast_le.2 (Nat.le_add_right _ _))
        · exact wittVectorZeroCoeff K n F₂ _
    · refine aEqB_87 fun i => ?_
      rw [eval_add, eval_mul, eval_C, eval_X, eval_C]
      simp only [map_add, map_mul, map_pow, map_neg, map_sum, map_zero, hMatrixIdentity_4, hZModEqSubgroup, wittVectorIdentity_154,
        wittVectorEqA_3]
      rw [hZImpl i w, add_neg_cancel]
    · simp only [derivative_add, derivative_C_mul_X, derivative_C, add_zero, eval_C]
      rw [coeffIdentity_4, coeffIdentity_4, hI0, hε0, ← mul_pow]
      have h1 : (fun i => (e i)⁻¹) * e = 1 := funext fun i => inv_mul_cancel₀ (he0 i)
      rw [h1, one_pow]
    · rw [← hZ0 w]
      exact hΨ.wittVectorTeichmuller_5.mono
        (Nat.cast_le.2 (Nat.add_le_add_right (Nat.le_add_right 1 _) _))
    · exact (hI.pow M).wittVectorTeichmuller_5.mono (Nat.cast_le.2 (Nat.le_add_left _ _))
  have hSubringZModIdentity : ev K (fun _ : ζ => n) subringZMod R = fun _ => y := funext fun i => by
    change Pi.evalAlgHom K (fun _ => Ω) i (ev K _ subringZMod R) = y
    rw [hy i]
    unfold ev
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 1
  have hmem : (fun _ => y : Fin N → Ω) ∈ submoduleInProof_17 p K n F₂ ((c₄ * k + 1 : ℕ) : ℝ) := by
    have h := submoduleBound_62 hZc k (Submodule.mem_map_of_mem aevalCoeff_5)
    rw [AlgHom.toLinearMap_apply, hSubringZModIdentity] at h
    exact monotoneInProof_3 p K n F₂ (by push_cast; linarith) h
  have hclImpl := submoduleMemMap p K n (Option η) (Fin N → Ω) F₁ v u₀ (N + 2) (c₄ * k + 1) hn hvu hv₁ _
    hmem
  have hCoeffIdentity_4 : ∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0 := by
    intro j hj
    obtain ⟨l, hl⟩ := hx j hj
    refine ⟨l, ?_⟩
    have h : ∏ i, (X - C (e i)) = (∏ i, (X - C (ε i))).map WittVector.constantCoeff := by
      simp [Polynomial.map_prod, he]
    rw [h, coeff_map, hl, WittVector.constantCoeff_apply]
  have h1 : (∑ i, derivativeEval ε i ^ (c₄ * k + 1)).coeff 0 = ∑ i, v i ^ (c₄ * k + 1) := by
    rw [← WittVector.constantCoeff_apply, map_sum]
    simp only [map_pow, WittVector.constantCoeff_apply, hvImpl]
  rw [h1, sum_pow_char_pow (p := p), Finset.sum_mul]
  convert sumMemSubmodule_6 x e hn hCoeffIdentity_4 hclImpl using 2 with i
  simp only [Pi.mul_apply, Pi.pow_apply, pow_mul]

end ExplicitBounds.elimIdentity_128
