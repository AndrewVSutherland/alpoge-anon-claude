import P.AbcPolynomialMethod.SubspaceTheoremHeights.ProjectiveVarietiesGeneralTypeCase
section

noncomputable section
namespace ExplicitBounds.SubspaceTheorem
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem dimIdentity_17 {s : ℕ} (u : Fin s → Fin n → K) (c : Fin s → K) :
    dimInProof_4 (fun a => c a • u a) = (∏ a, c a) • dimInProof_4 u := by
  funext I
  simp only [dimInProof_4, Pi.smul_apply, smul_eq_mul]
  exact Matrix.det_mul_row c _

omit [NumberField K] in
theorem dimEqDet_2 {s : ℕ} (u : Fin s → Fin n → K) (P : Matrix (Fin s) (Fin s) K) :
    dimInProof_4 (fun b => ∑ a, P a b • u a) = P.det • dimInProof_4 u := by
  funext I
  simp only [dimInProof_4, Pi.smul_apply, smul_eq_mul]
  have e : (Matrix.of fun a b => (∑ c, P c b • u c) (cardOrderEmbOfFin n s I a)) =
      (Matrix.of fun a b => u b (cardOrderEmbOfFin n s I a)) * P := by
    ext a b
    simp [Matrix.mul_apply, Finset.sum_apply, mul_comm]
  rw [e, Matrix.det_mul, mul_comm]

omit [NumberField K] in
theorem dimIdentity_14 {R k : ℕ} (L : Fin R → Fin n → K) (m : Fin R → K) (J : Fin k → Fin R) :
    dimInProof_6 (fun r => m r • L r) J = (∏ a, m (J a)) • dimInProof_6 L J :=
  dimIdentity_17 (fun a => L (J a)) fun a => m (J a)

omit [NumberField K] in
theorem submoduleIdentity_42 {R k : ℕ} (L : Fin R → Fin n → K) {m : Fin R → K}
    (hm : ∀ r, m r ≠ 0) (om : Fin (n.choose k) → K) :
    submoduleInProof_107 (fun r => m r • L r) om = submoduleInProof_107 L om := by
  have hc : ∀ J : Fin k → Fin R, (∏ a, m (J a)) ≠ 0 := fun J =>
    Finset.prod_ne_zero_iff.mpr fun a _ => hm (J a)
  ext vMembership_5
  show (∀ J : Fin k → Fin R, dimInProof_6 (fun r => m r • L r) J ⬝ᵥ om = 0 →
      dimInProof_6 (fun r => m r • L r) J ⬝ᵥ vMembership_5 = 0) ↔
    ∀ J : Fin k → Fin R, dimInProof_6 L J ⬝ᵥ om = 0 → dimInProof_6 L J ⬝ᵥ vMembership_5 = 0
  simp only [dimIdentity_14, smul_dotProduct, smul_eq_mul, mul_eq_zero, hc, false_or]

omit [NumberField K] in
theorem submoduleIdentity_164 {R k : ℕ} (L : Fin R → Fin n → K) {c : K} (hc : c ≠ 0)
    (om : Fin (n.choose k) → K) : submoduleInProof_107 L (c • om) = submoduleInProof_107 L om := by
  ext vMembership_5
  show (∀ J : Fin k → Fin R, dimInProof_6 L J ⬝ᵥ (c • om) = 0 → dimInProof_6 L J ⬝ᵥ vMembership_5 = 0) ↔
    ∀ J : Fin k → Fin R, dimInProof_6 L J ⬝ᵥ om = 0 → dimInProof_6 L J ⬝ᵥ vMembership_5 = 0
  simp only [dotProduct_smul, smul_eq_mul, mul_eq_zero, hc, false_or]

theorem linearIndependentOfComp {R s : ℕ} (L : Fin R → Fin n → K) {T : Submodule K (Fin n → K)}
    (hs : Module.finrank K T = s) {u : Fin s → Fin n → K} (hu : ∀ a, u a ∈ T)
    (hli : LinearIndependent K u) (hbot : T ≠ ⊥) (htop : T ≠ ⊤)
    (hE : submoduleInProof_107 L (dimInProof_4 u) = Submodule.span K {dimInProof_4 u}) : ProjectiveVarietiesGeneralTypeCase L T := by
  subst hs
  refine ⟨hbot, htop, ?_⟩
  have linearIndependentInProof_54 : LinearIndependent K (fun a => (⟨u a, hu a⟩ : T)) :=
    LinearIndependent.of_comp T.subtype hli
  let e := basisOfLinearIndependentOfCardEqFinrank' _ linearIndependentInProof_54 (Fintype.card_fin _)
  let e' := Module.finBasisOfFinrankEq K T rfl
  have he : ∀ i, ((e i : T) : Fin n → K) = u i := fun i => by
    simp [e]
  have hcol : finrankInProof_2 T = fun j => ∑ i, e.toMatrix e' i j • u i := by
    funext j
    calc finrankInProof_2 T j = ((e' j : T) : Fin n → K) := rfl
      _ = ((∑ i, e.toMatrix e' i j • e i : T) : Fin n → K) := by
          rw [e.sum_toMatrix_smul_self e' j]
      _ = ∑ i, e.toMatrix e' i j • u i := by
          simp only [Submodule.coe_sum, Submodule.coe_smul, he]
  have hdetImpl : IsUnit (e.toMatrix e').det := by
    rw [← Module.Basis.det_apply]
    exact e.isUnit_det e'
  rw [hcol, dimEqDet_2, submoduleIdentity_164 L hdetImpl.ne_zero, hE,
    Submodule.span_singleton_smul_eq hdetImpl]

omit [NumberField K] in
theorem submoduleIdentity_174 (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) :
    Submodule.span K (Set.range (castLEInProof x k hk)) = maximalIdealMembership x k := by
  unfold maximalIdealMembership castLEInProof
  congr 1
  ext z
  simp only [Set.mem_range, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨Fin.castLE hk a, a.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, congrArg x (Fin.ext rfl)⟩

omit [NumberField K] in
theorem finrankEqK_2 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) {k : ℕ}
    (hk : k ≤ n) : Module.finrank K (maximalIdealMembership x k) = k := by
  have h := hli.comp _ (Fin.castLE_injective hk)
  rw [← submoduleIdentity_174 x hk, finrank_span_eq_card (b := castLEInProof x k hk) h, Fintype.card_fin]

omit [NumberField K] in
theorem submoduleSpanMonoLe (x : Fin n → Fin n → K) {k k' : ℕ} (h : k ≤ k') : maximalIdealMembership x k ≤ maximalIdealMembership x k' :=
  Submodule.span_mono (Set.image_mono fun j (hj : j.val < k) => lt_of_lt_of_le hj h)

omit [NumberField K] in
theorem botIdentity_13 (x : Fin n → Fin n → K) : maximalIdealMembership x 0 = ⊥ := by
  simp [maximalIdealMembership]

theorem topIdentity_15 {x : Fin n → Fin n → K} (hli : LinearIndependent K x) : maximalIdealMembership x n = ⊤ := by
  have e : x '' {j : Fin n | j.val < n} = Set.range x := by
    rw [← Set.image_univ]
    congr 1
    ext j
    simp [j.2]
  rw [maximalIdealMembership, e]
  exact hli.span_eq_top_of_card_eq_finrank' (by simp)

omit [NumberField K] in
theorem castLEMembership (x : Fin n → Fin n → K) {k : ℕ} (hk : k ≤ n) (a : Fin k) :
    castLEInProof x k hk a ∈ maximalIdealMembership x k := by
  rw [← submoduleIdentity_174 x hk]
  exact Submodule.subset_span (Set.mem_range_self a)

theorem castLEMembershipCastLEInjective {R : ℕ} (L : Fin R → Fin n → K) {x : Fin n → Fin n → K}
    (hli : LinearIndependent K x) {k : ℕ} (hk : k < n) (hk1Impl : 1 ≤ k)
    (hE : submoduleInProof_107 L (dimInProof_4 (castLEInProof x k hk.le)) =
      Submodule.span K {dimInProof_4 (castLEInProof x k hk.le)}) : ProjectiveVarietiesGeneralTypeCase L (maximalIdealMembership x k) := by
  have hfr := finrankEqK_2 hli hk.le
  refine linearIndependentOfComp L hfr (castLEMembership x hk.le)
    (hli.comp _ (Fin.castLE_injective hk.le)) ?_ ?_ hE
  · intro h0
    rw [h0, finrank_bot] at hfr
    omega
  · intro h0
    rw [h0, finrank_top, Module.finrank_fin_fun] at hfr
    omega

theorem logLeMul_4 {n mvPolynomialInProof : ℕ} (lam : Fin n → ℝ) (hlpImpl : ∀ j, 0 < lam j)
    (hlm : Monotone lam) (hOneLeMvPolynomial : 1 ≤ mvPolynomialInProof) (hMvPolynomialLeN : mvPolynomialInProof ≤ n) (hLamLeOne_2 : ∀ h : mvPolynomialInProof - 1 < n, lam ⟨mvPolynomialInProof - 1,
        h⟩ ≤ 1)
    {q : ℝ} (hq0Impl : 0 ≤ q)
    (hE : ∀ k (hk : k < n), mvPolynomialInProof ≤ k → Real.log (lam ⟨k, hk⟩ / lam ⟨k - 1, by omega⟩) < q) :
    ∑ j : Fin n, Real.log (lam j) ≤ q * ((n : ℝ) * ((n : ℝ) - 1) / 2) := by
  have differentiableOnEqExp : ∀ j (hj : j < n), Real.log (lam ⟨j, hj⟩) ≤ (j : ℝ) * q := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h1 : lam ⟨0, hj⟩ ≤ 1 := (hlm (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans (hLamLeOne_2 (by omega))
      simpa using Real.log_nonpos (hlpImpl _).le h1
    | succ j ih =>
      intro hj
      by_cases hjk : j + 1 < mvPolynomialInProof
      · have h1 : lam ⟨j + 1, hj⟩ ≤ 1 :=
          (hlm (Fin.mk_le_mk.mpr (by omega))).trans (hLamLeOne_2 (by omega))
        have h2 := Real.log_nonpos (hlpImpl _).le h1
        have h3 : 0 ≤ ((j + 1 : ℕ) : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq0Impl
        linarith
      · push_neg at hjk
        have h1 := hE (j + 1) hj hjk
        have h2 := ih (by omega)
        rw [Real.log_div (hlpImpl _).ne' (hlpImpl _).ne'] at h1
        have e : lam ⟨j + 1 - 1, by omega⟩ = lam ⟨j, by omega⟩ := rfl
        rw [e] at h1
        push_cast
        linarith
  have hSumBoundLePow : ∀ N : ℕ, (∑ i ∈ Finset.range N, (i : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring
  have h1 : ∑ j : Fin n, Real.log (lam j) ≤ ∑ j : Fin n, ((j : ℕ) : ℝ) * q :=
    Finset.sum_le_sum fun j _ => differentiableOnEqExp j.val j.isLt
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j => (j : ℝ)) n] at h1
  have h2 : ∑ i ∈ Finset.range n, (i : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    linarith [hSumBoundLePow n]
  rw [h2] at h1
  linarith

theorem powNonneg_3 (c₃ hComputableGt_3 hComputableGt_4 computableInProof_143 n R d t g : ℕ) (hn : 1 ≤ n) (hR : 1 ≤ R) {M : ℝ}
    (hM : M = ((c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((d : ℝ) + 1) *
      ((R : ℝ) ^ n + 1)) :
    0 ≤ M ∧ (hComputableGt_4 : ℝ) + 1 + R * (n + hComputableGt_4 + computableInProof_143) ≤ M ∧
      (g : ℝ) * M ≤ 8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1) * ((hComputableGt_3 : ℝ) * ((hComputableGt_4 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) ∧
      2 * ((t : ℝ) + 1) * ((n : ℝ) * (computableInProof_143 + hComputableGt_4 + 1) + (c₃ : ℝ) * ((hComputableGt_4 : ℝ) + 1)) ≤
        8 * n ^ 2 * (t + 1) * M * (g + 1) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hCardLeR : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have idealAbsNorm_16 : (R : ℝ) ≤ (R : ℝ) ^ n := le_self_pow₀ hCardLeR (by omega)
  have h3 : (0 : ℝ) ≤ c₃ := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ hComputableGt_3 := Nat.cast_nonneg _
  have hs : (0 : ℝ) ≤ hComputableGt_4 := Nat.cast_nonneg _
  have hp : (0 : ℝ) ≤ computableInProof_143 := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hrestImpl : (1 : ℝ) ≤ ((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
      (by linarith [pow_nonneg (Nat.cast_nonneg R : (0 : ℝ) ≤ R) n])
  have hMatrixDistinct : M = ((c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1) *
      (((n : ℝ) + R + 1) * ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1)) := by
    rw [hM]
    ring
  have f : ∀ a : ℝ, 0 ≤ a → a ≤ (c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1 → a * ((hComputableGt_4 : ℝ) + 1) ≤ M := by
    intro a ha hab
    have e2 : a * ((hComputableGt_4 : ℝ) + 1) ≤ ((c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hab (by linarith)
    have e3Impl : ((c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1) ≤ M := by
      rw [hMatrixDistinct]
      exact le_mul_of_one_le_right (by positivity) hrestImpl
    linarith
  have hM0Impl : ((c₃ : ℝ) + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1) ≤ M := f _ (by positivity) (by linarith)
  have hPowEqPowLtPowLeft_2 : (hComputableGt_3 : ℝ) * ((hComputableGt_4 : ℝ) + 1) ≤ M := f _ h7 (by linarith)
  have hMPos : 0 ≤ M := le_trans (by positivity) hM0Impl
  have hAddEqBy_4 : (hComputableGt_4 : ℝ) + 1 + R * (n + hComputableGt_4 + computableInProof_143) ≤ M := by
    have e1 : 0 ≤ ((hComputableGt_4 : ℝ) + 1) * ((computableInProof_143 : ℝ) + 1) * ((n : ℝ) + R + 1) * ((R : ℝ) + 1) -
        ((hComputableGt_4 : ℝ) + 1 + R * (n + hComputableGt_4 + computableInProof_143)) := by
      ring_nf
      positivity
    have g1 : ((computableInProof_143 : ℝ) + 1) * ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) ≤
        ((c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) := by
      have h1 : (0 : ℝ) ≤ ((hComputableGt_4 : ℝ) + 1) * ((n : ℝ) + R + 1) := by positivity
      have := mul_le_mul_of_nonneg_right (by linarith : (computableInProof_143 : ℝ) + 1 ≤ (c₃ : ℝ) + hComputableGt_3 + computableInProof_143 + 1) h1
      linarith
    have g2 : ((R : ℝ) + 1) ≤ ((d : ℝ) + 1) * ((R : ℝ) ^ n + 1) := by
      have : (0 : ℝ) ≤ (d : ℝ) * ((R : ℝ) ^ n + 1) := by positivity
      linarith
    have continuousLinearMapInProof := mul_le_mul g1 g2 (by positivity) (by positivity)
    rw [hM]
    linarith
  have h8Impl : (1 : ℝ) ≤ 8 * n ^ 2 * (t + 1) := by
    have : (1 : ℝ) ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ hnR) (by linarith)
    linarith
  have hMg : M * (g + 1) ≤ 8 * n ^ 2 * (t + 1) * (M * (g + 1)) :=
    le_mul_of_one_le_left (mul_nonneg hMPos (by linarith)) h8Impl
  have hP0 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M := by positivity
  have hP1 : 0 ≤ (n : ℝ) ^ 2 * ((t : ℝ) + 1) * M * g := by positivity
  refine ⟨hMPos, hAddEqBy_4, ?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_left (by linarith : (g : ℝ) ≤ g + 1) hMPos
    linarith
  · have e1 := mul_le_mul_of_nonneg_left hPowEqPowLtPowLeft_2
      (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) ^ 2 * ((t : ℝ) + 1))
    linarith
  · have i1Impl : (n : ℝ) * (computableInProof_143 + hComputableGt_4 + 1) + (c₃ : ℝ) * ((hComputableGt_4 : ℝ) + 1) ≤
        ((n : ℝ) + 1) * (((c₃ : ℝ) + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1)) := by
      have : 0 ≤ ((n : ℝ) + 1) * (((c₃ : ℝ) + computableInProof_143 + 1) * ((hComputableGt_4 : ℝ) + 1)) -
          ((n : ℝ) * (computableInProof_143 + hComputableGt_4 + 1) + (c₃ : ℝ) * ((hComputableGt_4 : ℝ) + 1)) := by
        ring_nf
        positivity
      linarith
    have i2Impl := mul_le_mul_of_nonneg_left hM0Impl (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    have i3Impl : (n : ℝ) + 1 ≤ 4 * n ^ 2 := by
      have : (n : ℝ) ≤ (n : ℝ) ^ 2 := le_self_pow₀ hnR two_ne_zero
      linarith
    have i4Impl := mul_le_mul_of_nonneg_right i3Impl hMPos
    have mulLePow_6 := mul_le_mul_of_nonneg_left (i1Impl.trans (i2Impl.trans i4Impl))
      (by positivity : (0 : ℝ) ≤ (t : ℝ) + 1)
    linarith

end ExplicitBounds.SubspaceTheorem
