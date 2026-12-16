module
public import P.DiophantineApplications.CurveDerivativeSizes.CorollariesCurvesCondition2

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic.V Arithmetic.V.EffectiveForm AbcStatement

private def matrixInProof_894 {R : Type*} [CommRing R] {m : ℕ}
    (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → R) :
    Matrix (Fin (m + 1) × Fin (m + 1) × Fin (m + 1)) (Fin (m + 1) × Fin (m + 1)) R :=
  Matrix.of fun r j => (if j.1 = r.1 then T j.2 r.2.1 r.2.2 else 0) +
    (if j.1 = r.2.1 then T r.1 j.2 r.2.2 else 0) - (if j.2 = r.2.2 then T r.1 r.2.1 j.1 else 0)

private lemma algebraMapIdentity_590 {L K : Type*} [Field L] [Field K] [Algebra L K] {m : ℕ}
    (ω : Fin (m + 1) → K) (T : Fin (m + 1) → Fin (m + 1) → Fin (m + 1) → L)
    (hmul : ∀ l l', ω l * ω l' = ∑ a, algebraMap L K (T l l' a) * ω a)
    (y : Fin (m + 1) × Fin (m + 1) → L) (v : Fin (m + 1) → K)
    (hvImpl : ∀ l, v l = ∑ b, algebraMap L K (y (l, b)) * ω b) (l l' : Fin (m + 1)) :
    v l * ω l' + ω l * v l' - ∑ c, algebraMap L K (T l l' c) * v c =
      ∑ a, algebraMap L K (Matrix.mulVec (matrixInProof_894 T) y (l, l', a)) * ω a := by
  have h1 : v l * ω l' = ∑ a, ∑ b, algebraMap L K (T b l' a) * algebraMap L K (y (l, b)) * ω a := by
    rw [hvImpl, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_assoc, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h2 : ω l * v l' = ∑ a, ∑ b, algebraMap L K (T l b a) * algebraMap L K (y (l', b)) * ω a := by
    rw [hvImpl, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_left_comm, hmul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have h3 : ∑ c, algebraMap L K (T l l' c) * v c =
      ∑ a, ∑ c, algebraMap L K (T l l' c) * algebraMap L K (y (c, a)) * ω a := by
    simp only [hvImpl, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring
  rw [h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.mulVec, dotProduct, matrixInProof_894, Matrix.of_apply, Fintype.sum_prod_type,
    add_mul, sub_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, map_sum, map_add, map_sub,
    map_mul, Finset.sum_mul]
  simp only [apply_ite (algebraMap L K), map_mul, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i =>
        if x = l then algebraMap L K (T i l' a) * algebraMap L K (y (x, i)) * ω a else 0),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun x i =>
        if x = l' then algebraMap L K (T l i a) * algebraMap L K (y (x, i)) * ω a else 0)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma injectiveNeZero {L ρ ι : Type*} [Field L] [Fintype ι]
    [DecidableEq ι] (M : Matrix ρ ι L) (h : ∀ y, Matrix.mulVec M y = 0 → y = 0) :
    ∃ σ : ι → ρ, (M.submatrix σ id).det ≠ 0 := by
  have hspanImpl : Submodule.span L (Set.range fun r => M r) = ⊤ := by
    by_contra hNeInProof
    obtain ⟨f, rEqZero, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeInProof)
    set y : ι → L := fun j => f fun j' => if j = j' then 1 else 0 with hy
    have hMulVecEqZero : Matrix.mulVec M y = 0 := by
      funext r
      have hr : f (M r) = 0 := hle (Submodule.subset_span ⟨r, rfl⟩)
      rw [LinearMap.pi_apply_eq_sum_univ] at hr
      simpa [Matrix.mulVec, dotProduct, hy, smul_eq_mul] using hr
    have hy0 := h y hMulVecEqZero
    apply rEqZero
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.pi_apply_eq_sum_univ]
    have : ∀ j, f (fun j' => if j = j' then (1 : L) else 0) = 0 := fun j => congrFun hy0 j
    simp [this]
  obtain ⟨b, hbsub, hbspanImpl, hElimIdentity_4⟩ := exists_linearIndependent L (Set.range fun r => M r)
  let B := Basis.mk hElimIdentity_4 (by rw [Subtype.range_coe, hbspanImpl, hspanImpl])
  let e0 := B.indexEquiv (Pi.basisFun L ι)
  have hmem : ∀ j, ((e0.symm j : b) : ι → L) ∈ Set.range fun r => M r :=
    fun j => hbsub (e0.symm j).2
  choose σ hσ using hmem
  refine ⟨σ, ?_⟩
  have hli : LinearIndependent L fun j => (M.submatrix σ id) j := by
    have heq : (fun j => (M.submatrix σ id) j) = (fun x : b => (x : ι → L)) ∘ e0.symm := by
      funext j k
      simp [Matrix.submatrix_apply, hσ j]
    rw [heq]
    exact hElimIdentity_4.comp _ e0.symm.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli)).ne_zero

section HyperbolicUniformPointsCondition
variable {F : Type} [Field F] [NumberField F]

private lemma abcStatementEqZero : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma heightLogHeightEq (x : F) : ht (-x) = ht x := by
  unfold ht
  rw [Height.logHeight₁_neg]

private lemma abcStatementLeLog_3 (x y : F) : ht (x + y) ≤ ht x + ht y + Real.log 2 := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have mapDomainEqDegree : ((Height.totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  have h := Height.logHeight₁_add_le x y
  rw [mapDomainEqDegree] at h
  unfold ht
  rw [div_le_iff₀ hF, add_mul, add_mul, div_mul_cancel₀ _ hF.ne', div_mul_cancel₀ _ hF.ne']
  linarith

private lemma logLeOne : Real.log 2 ≤ 1 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private lemma abcStatementLeLog_6 {ι : Type*} (s : Finset ι) (f : ι → F) (c : ℝ)
    (hf : ∀ x ∈ s, ht (f x) ≤ c) : ht (∑ x ∈ s, f x) ≤ s.card * (c + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [abcStatementEqZero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun x hx => hf x (Finset.mem_insert_of_mem hx)
    have := abcStatementLeLog_3 (f a) (∑ x ∈ s, f x)
    have := logLeOne
    push_cast
    linarith

private lemma derivativeLeAdd (p : F[X]) {e : ℕ} {H : ℝ} (hH : 0 ≤ H) (hp : p.natDegree ≤ e)
    (hph : ∀ j, ht (p.coeff j) ≤ H) (k : ℕ) : ht ((derivative p).coeff k) ≤ e * (H + 1) := by
  by_cases hk : k + 1 ≤ e
  · rw [coeff_derivative]
    have hsum : p.coeff (k + 1) * ((k : F) + 1) = ∑ _i ∈ Finset.range (k + 1), p.coeff (k + 1) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    rw [hsum]
    refine (abcStatementLeLog_6 _ _ H fun _ _ => hph _).trans ?_
    rw [Finset.card_range]
    have : ((k + 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast hk
    nlinarith
  · rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul, abcStatementEqZero]
    positivity

end HyperbolicUniformPointsCondition

section Bounds
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

omit [NumberField F] in
private lemma tableLeMul_2 (𝓑 : MatrixIsSymmHermiteHermiteData F K) {n : ℕ} (hd : ∀ l, 𝓑.d l ≤ n)
    (l l' a : Fin (𝓑.m + 1)) :
    (𝓑.table l l' a).natDegree ≤ 2 * n := by
  by_cases h : 𝓑.table l l' a = 0
  · simp [h]
  · have := 𝓑.hTableLeAdd l l' a h
    have := hd l
    have := hd l'
    omega

omit [NumberField F] in
private lemma matrixLeMul_20 (𝓑 : MatrixIsSymmHermiteHermiteData F K) {n : ℕ} (hd : ∀ l, 𝓑.d l ≤ n) (r j) :
    (matrixInProof_894 𝓑.table r j).natDegree ≤ 2 * n := by
  have h0 : ∀ (P : Prop) [Decidable P] (p : F[X]), p.natDegree ≤ 2 * n →
      (if P then p else 0).natDegree ≤ 2 * n := fun P _ p hp => by
    split_ifs
    · exact hp
    · simp
  simp only [matrixInProof_894, Matrix.of_apply]
  refine (natDegree_sub_le _ _).trans (max_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) <;>
    exact h0 _ _ (tableLeMul_2 𝓑 hd _ _ _)

private lemma matrixLeAdd_8 (𝓑 : MatrixIsSymmHermiteHermiteData F K) (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hT : ∀ l l' a j, ht ((𝓑.table l l' a).coeff j) ≤ H) (r j k) :
    ht ((matrixInProof_894 𝓑.table r j).coeff k) ≤ (2 * n + 3) * (1 + H) := by
  have h0 : ∀ (P : Prop) [Decidable P] (l l' a : Fin (𝓑.m + 1)),
      ht ((if P then 𝓑.table l l' a else 0).coeff k) ≤ H := fun P _ l l' a => by
    split_ifs
    · exact hT _ _ _ _
    · simpa [abcStatementEqZero] using hH
  simp only [matrixInProof_894, Matrix.of_apply, sub_eq_add_neg, coeff_add, coeff_neg]
  refine (abcStatementLeLog_3 _ _).trans ?_
  rw [heightLogHeightEq]
  have h2 := abcStatementLeLog_3 ((if j.1 = r.1 then 𝓑.table j.2 r.2.1 r.2.2 else 0).coeff k)
    ((if j.1 = r.2.1 then 𝓑.table r.1 j.2 r.2.2 else 0).coeff k)
  have h3 := h0 (j.1 = r.1) j.2 r.2.1 r.2.2
  have h4 := h0 (j.1 = r.2.1) r.1 j.2 r.2.2
  have h5 := h0 (j.2 = r.2.2) r.1 r.2.1 j.1
  have := logLeOne
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

private lemma addBound_614 {m n : ℕ} (hm : m ≤ n) :
    (m + 1) * (m + 1) * (2 * n) ≤ corollariesCurves_5 n := by
  unfold corollariesCurves_5
  have h1 : m + 1 ≤ n + 2 := by omega
  have h2 : 2 * n ≤ (n + 2) * (n + 2) := by nlinarith
  calc (m + 1) * (m + 1) * (2 * n) ≤ (n + 2) * (n + 2) * ((n + 2) * (n + 2)) := by gcongr
    _ = (n + 2) ^ 4 := by ring
    _ ≤ (n + 2) ^ 12 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma powLeAdd_32 {m n : ℕ} (hm : m ≤ n) {H : ℝ} (hH : 0 ≤ H) :
    ((((m + 1) * (m + 1) : ℕ) : ℝ) + ((2 * n : ℕ) : ℝ) + 2) ^ 4 * (1 + (2 * n + 3) * (1 + H)) ≤
      (corollariesCurves_5 n : ℝ) * (1 + H) := by
  unfold corollariesCurves_5
  push_cast
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast hm
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn0Impl : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h1 : ((m : ℝ) + 1) * (m + 1) + 2 * n + 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  have h2 : 1 + (2 * (n : ℝ) + 3) * (1 + H) ≤ ((n : ℝ) + 2) ^ 2 * (1 + H) := by
    have h4 : 1 ≤ ((n : ℝ) + 1) ^ 2 * (1 + H) :=
      one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith)
    nlinarith
  have h3 : 0 ≤ ((m : ℝ) + 1) * (m + 1) + 2 * n + 2 := by positivity
  calc ((m + 1 : ℝ) * (m + 1) + 2 * n + 2) ^ 4 * (1 + (2 * n + 3) * (1 + H))
      ≤ (((n : ℝ) + 2) ^ 2) ^ 4 * (((n : ℝ) + 2) ^ 2 * (1 + H)) := by gcongr
    _ = ((n : ℝ) + 2) ^ 10 * (1 + H) := by ring
    _ ≤ ((n : ℝ) + 2) ^ 12 * (1 + H) := by
      gcongr
      · linarith
      · norm_num

end Bounds

theorem algebraMapAeval_2 : CorollariesCurvesCondition_4 := by
  intro hUnivIdentity_20 skelInProof_2 F K _ _ _ _ 𝓑 n H hH hm hd hT
  obtain ⟨ψ, hψ⟩ : ∃ ψ : F[X] →+* F⟮𝓑.t⟯, ∀ p, algebraMap F⟮𝓑.t⟯ K (ψ p) = aeval 𝓑.t p :=
    ⟨(aeval (AdjoinSimple.gen F 𝓑.t)).toRingHom, fun p => by
      change algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = _
      rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]⟩
  set M := matrixInProof_894 𝓑.table with hM
  have hMulIdentity_236 : ∀ l l', 𝓑.ω l * 𝓑.ω l' =
      ∑ a, algebraMap F⟮𝓑.t⟯ K (ψ (𝓑.table l l' a)) * 𝓑.ω a := by
    intro l l'
    simp only [hψ]
    exact 𝓑.mul_eq l l'
  have hMatrixIdentity_25 : M.map ψ = matrixInProof_894 fun l l' a => ψ (𝓑.table l l' a) := by
    ext r j
    simp [hM, matrixInProof_894, apply_ite ψ]
  have hcoord : ∀ c : Fin (𝓑.m + 1) → F⟮𝓑.t⟯,
      ∑ b, algebraMap F⟮𝓑.t⟯ K (c b) * 𝓑.ω b = 0 → c = 0 := by
    intro c hc
    have := Fintype.linearIndependent_iff.1 𝓑.ω.linearIndependent c
      (by simpa [Algebra.smul_def] using hc)
    exact funext this
  have hinj : ∀ y, Matrix.mulVec (M.map ψ) y = 0 → y = 0 := by
    intro y hy
    have hv0Impl := hUnivIdentity_20 F K 𝓑 (fun l => ∑ b, algebraMap F⟮𝓑.t⟯ K (y (l, b)) * 𝓑.ω b) fun l l' => by
      have hk := algebraMapIdentity_590 (fun l => 𝓑.ω l) _ hMulIdentity_236 y _ (fun _ => rfl) l l'
      rw [← hMatrixIdentity_25, hy] at hk
      simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_eq_zero] at hk
      rw [hk]
      simp [hψ]
    funext ⟨l, b⟩
    exact congrFun (hcoord _ (congrFun hv0Impl l)) b
  obtain ⟨σ, hσ⟩ := injectiveNeZero (M.map ψ) hinj
  let e : Fin ((𝓑.m + 1) * (𝓑.m + 1)) ≃ Fin (𝓑.m + 1) × Fin (𝓑.m + 1) :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  let A : Matrix (Fin ((𝓑.m + 1) * (𝓑.m + 1))) (Fin ((𝓑.m + 1) * (𝓑.m + 1))) F[X] :=
    Matrix.of fun i j => M (σ (e i)) (e j)
  let rhs : Fin ((𝓑.m + 1) * (𝓑.m + 1)) → F[X] := fun i =>
    derivative (𝓑.table (σ (e i)).1 (σ (e i)).2.1 (σ (e i)).2.2)
  have hMatrix_20 : ∀ B : Matrix (Fin ((𝓑.m + 1) * (𝓑.m + 1))) (Fin ((𝓑.m + 1) * (𝓑.m + 1))) F[X],
      ψ B.det = (B.map ψ).det := fun B => by
    rw [RingHom.map_det]
    rfl
  have hq : A.det ≠ 0 := by
    intro h0
    apply hσ
    have : A.map ψ = ((M.map ψ).submatrix σ id).submatrix e e := by
      ext i j
      simp [A]
    rw [← Matrix.det_submatrix_equiv_self e, ← this, ← hMatrix_20, h0, map_zero]
  let y : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) → F⟮𝓑.t⟯ := fun j => 𝓑.ω.repr (𝓑.D (𝓑.ω j.1)) j.2
  have hAlgebraMapIdentity_70 : ∀ l, 𝓑.D (𝓑.ω l) = ∑ b, algebraMap F⟮𝓑.t⟯ K (y (l, b)) * 𝓑.ω b := fun l => by
    conv_lhs => rw [← 𝓑.ω.sum_repr (𝓑.D (𝓑.ω l))]
    simp [y, Algebra.smul_def]
  have hAevalIdentity_6 : ∀ tendstoGtAtTop, Matrix.mulVec (M.map ψ) y tendstoGtAtTop = ψ (derivative (𝓑.table tendstoGtAtTop.1 tendstoGtAtTop.2.1 tendstoGtAtTop.2.2)) := by
    rintro ⟨l, l', a⟩
    have hk := algebraMapIdentity_590 (fun l => 𝓑.ω l) _ hMulIdentity_236 y _ hAlgebraMapIdentity_70 l l'
    have hD : 𝓑.D (𝓑.ω l) * 𝓑.ω l' + 𝓑.ω l * 𝓑.D (𝓑.ω l') -
        ∑ c, algebraMap F⟮𝓑.t⟯ K (ψ (𝓑.table l l' c)) * 𝓑.D (𝓑.ω c) =
        ∑ a, algebraMap F⟮𝓑.t⟯ K (ψ (derivative (𝓑.table l l' a))) * 𝓑.ω a := by
      have h0 := congrArg 𝓑.D (𝓑.mul_eq l l')
      have h1 : ∀ a, 𝓑.D (aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a) =
          aeval 𝓑.t (𝓑.table l l' a) * 𝓑.D (𝓑.ω a) +
            aeval 𝓑.t (derivative (𝓑.table l l' a)) * 𝓑.ω a := fun a => by
        rw [Derivation.leibniz, Derivation.map_aeval, 𝓑.hOneIdentity, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          mul_one]
        ring
      rw [Derivation.leibniz, map_sum, Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib,
        smul_eq_mul, smul_eq_mul] at h0
      simp only [hψ]
      linear_combination h0
    rw [← hMatrixIdentity_25, hD] at hk
    have := hcoord (fun a => Matrix.mulVec (M.map ψ) y (l, l', a) - ψ (derivative (𝓑.table l l' a)))
      (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← hk, sub_self])
    exact sub_eq_zero.1 (congrFun this a)
  let Y : Fin ((𝓑.m + 1) * (𝓑.m + 1)) → F⟮𝓑.t⟯ := fun i => y (e i)
  have hMatrixEqRhs : Matrix.mulVec (A.map ψ) Y = fun i => ψ (rhs i) := by
    funext i
    rw [← hAevalIdentity_6 (σ (e i))]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, A, Matrix.of_apply, Y]
    exact e.sum_comp (fun j => ψ (M (σ (e i)) j) * y j)
  have hcrImpl : (A.map ψ).det • Y = (A.map ψ).cramer (fun i => ψ (rhs i)) := by
    rw [← hMatrixEqRhs, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  let c : Fin (𝓑.m + 1) → Fin (𝓑.m + 1) → F[X] := fun l b => (A.updateCol (e.symm (l, b)) rhs).det
  have hc : ∀ l b, ψ A.det * y (l, b) = ψ (c l b) := by
    intro l b
    have h := congrFun hcrImpl (e.symm (l, b))
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Y, Equiv.apply_symm_apply] at h
    rw [hMatrix_20, h, hMatrix_20, Matrix.map_updateCol]
    rfl
  have hHImpl : 0 ≤ (2 * n + 3 : ℝ) * (1 + H) := by positivity
  have hNatDegreeIdentity_29 : ∀ i j, (A i j).natDegree ≤ 2 * n := fun i j => matrixLeMul_20 𝓑 hd _ _
  have hCoeffIdentity_64 : ∀ i j k, ht ((A i j).coeff k) ≤ (2 * n + 3) * (1 + H) :=
    fun i j k => matrixLeAdd_8 𝓑 n hH hT _ _ _
  have hRhsIdentity : ∀ i, (rhs i).natDegree ≤ 2 * n := fun i =>
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans (tableLeMul_2 𝓑 hd _ _ _))
  have hRhsIdentity_2 : ∀ i k, ht ((rhs i).coeff k) ≤ (2 * n + 3) * (1 + H) := fun i k => by
    refine (derivativeLeAdd _ hH (tableLeMul_2 𝓑 hd _ _ _) (hT _ _ _) k).trans ?_
    push_cast
    nlinarith
  have hUpdateColIdentity_2 : ∀ i0 i j, ((A.updateCol i0 rhs) i j).natDegree ≤ 2 * n := fun i0 i j => by
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hRhsIdentity i
    · exact hNatDegreeIdentity_29 i j
  have hUpdateColIdentity_3 : ∀ i0 i j k, ht (((A.updateCol i0 rhs) i j).coeff k) ≤ (2 * n + 3) * (1 + H) :=
    fun i0 i j k => by
      rw [Matrix.updateCol_apply]
      split_ifs
      · exact hRhsIdentity_2 i k
      · exact hCoeffIdentity_64 i j k
  have hNatDegreeEqNatDegreeMulLe := addBound_614 hm
  have hTable := powLeAdd_32 hm hH
  obtain ⟨hNatDegreeStrictBound, coeffInProof_59, -⟩ := skelInProof_2 F _ (2 * n) A _ hHImpl hNatDegreeIdentity_29 hCoeffIdentity_64
  have hcb : ∀ l b, (c l b).natDegree ≤ corollariesCurves_5 n ∧
      ∀ j, ht ((c l b).coeff j) ≤ corollariesCurves_5 n * (1 + H) := fun l b => by
    obtain ⟨hd1Impl, hh1Impl, -⟩ := skelInProof_2 F _ (2 * n) (A.updateCol (e.symm (l, b)) rhs) _ hHImpl (hUpdateColIdentity_2 _)
      (hUpdateColIdentity_3 _)
    exact ⟨hd1Impl.trans hNatDegreeEqNatDegreeMulLe, fun j => (hh1Impl j).trans hTable⟩
  refine ⟨A.det, c, hq, hNatDegreeStrictBound.trans hNatDegreeEqNatDegreeMulLe, fun j => (coeffInProof_59 j).trans hTable, hcb, fun l => ?_⟩
  rw [hAlgebraMapIdentity_70, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hψ, ← hψ, ← mul_assoc, ← map_mul, hc]

end Corollaries.Curves
