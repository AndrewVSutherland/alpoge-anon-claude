module
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import P.GaloisGaussianGeometry.BaseGeometryExistence.RelEqPadicValInt
import P.Framework.ArakelovDegreeBounds.MapDegreeDefects.HasSumLogMulPadicValInt

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (ℓ : Nat.Primes)

open SubmoduleSystem SubmoduleSystem.Sub

section Cast
variable (R : Type) [CommRing R]
omit [Fintype ι] in
private theorem oneIdentity_8 [DecidableEq ι] : intMatrixCast R (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one
omit [Fintype ι] [Fintype μ] in
private theorem castIdentity_3 (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) :
    intMatrixCast R (s * t) = intMatrixCast R s * intMatrixCast R t :=
  Matrix.map_mul (f := Int.castRingHom R)
omit [Fintype ι] [Fintype κ] [Fintype μ] in
private theorem matrixIdentity_118 (s : Matrix ι κ ℤ) (t : Matrix ι μ ℤ) :
    intMatrixCast R (Matrix.fromCols s t) = Matrix.fromCols (intMatrixCast R s) (intMatrixCast R t) := by
  ext i (j | j) <;> rfl
omit [Fintype ι] [Fintype κ] in
private theorem matrixIdentity_140 {ι' κ' : Type} (s : Matrix κ ι ℤ) (t : Matrix κ' ι' ℤ) :
    intMatrixCast R (Matrix.fromBlocks s 0 0 t) = Matrix.fromBlocks (intMatrixCast R s) 0 0 (intMatrixCast R t) := by
  ext (i | i) (j | j) <;> simp [intMatrixCast]
end Cast

private theorem evalDistinctIdentity (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    rationalImage (s * t) S = rationalImage s (rationalImage t S) := by
  simp only [rationalImage, castIdentity_3, SubmoduleSystem.Sub.hIdentity]
private theorem equivIdentity_4 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} (U : ι → M.Sub Unit) :
    BinaryForms.piSubspace U = Finset.univ.inf fun j => (U j).comap (intMatrixCast K (matrixInProof_76 ℤ fun _ : Unit => j)) := by
  simp only [intMatrixCast, ← Int.coe_castRingHom, matrixIdentity_112, Finset.inf_univ_eq_iInf]
  rfl
private theorem subEqUniv {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {J : Type} [Fintype J] (X : J → M.Sub ι) :
    SubmoduleSystem.Sub.pi X = Finset.univ.inf fun j => (X j).comap (intMatrixCast K (matrixInProof_76 ℤ fun i : ι => (i, j))) := by
  rw [productSubmodulesEqUniv X]
  simp only [intMatrixCast, ← Int.coe_castRingHom, matrixIdentity_112]
private theorem matrixLeUniv_3 {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} [DecidableEq ι] (U : ι → M.Sub Unit)
    (j : ι) :
    (U j).map (matrixInProof_76 K fun _ : Unit => j).transpose ≤
      Finset.univ.inf fun k => (U k).comap (matrixInProof_76 K fun _ : Unit => k) := by
  rintro _ ⟨x, hx, rfl⟩
  refine infIff.2 fun k _ => comapSubmoduleIff_4.2 ?_
  by_cases h : k = j
  · subst h
    simpa [arithmeticActionEqSum, matrixInProof_76] using hx
  · simp only [arithmeticActionEqSum, matrixInProof_76, Matrix.transpose_apply, h, ite_false, _root_.zero_smul,
      Finset.sum_const_zero]
    exact (U k).1.zero_mem
private theorem grpOverEqInf {J : Type} (s : Finset J) (t : J → Matrix κ ι ℤ) (S : J → A.M.Sub κ) :
    A.realize ℓ (s.inf fun j => (S j).comap (intMatrixCast ℚ (t j))) =
      (A.pl ℓ).T.o.pow ι ⊓ s.inf fun j => (A.realize ℓ (S j)).comap (t j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty, Finset.inf_empty, inf_top_eq]
    exact (A.grpOverPrimes_2 ℓ).subIdentity_2 A.mass
  | insert j s hj ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_comm, A.realize_inf_comap, ih]
    ac_rfl
theorem subIdentity_2 : A.realize ℓ (⊤ : A.M.Sub ι) = (A.pl ℓ).T.o.pow ι :=
  (A.grpOverPrimes_2 ℓ).subIdentity_2 A.mass
theorem subEqBot : A.realize ℓ (⊥ : A.M.Sub ι) = ⊥ :=
  (A.grpOverPrimes_2 ℓ).subEqBot
theorem comapMatrixEq (S S' : A.M.Sub ι) : A.realize ℓ (S ⊓ S') = A.realize ℓ S ⊓ A.realize ℓ S' :=
  (A.grpOverPrimes_2 ℓ).comapMatrixEq S S'
theorem submoduleSystemIdentity_4 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.realize ℓ (restrictedKernel t S) = A.realize ℓ S ⊓ SubmoduleSystem.Sub.comap t ⊥ := by
  change A.realize ℓ (S ⊓ SubmoduleSystem.Sub.comap (intMatrixCast ℚ t) ⊥) = _
  rw [A.realize_inf_comap, subEqBot]
theorem grpOverEqSubmoduleSystem {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.realize ℓ (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = SubmoduleSystem.Sub.pi fun j => A.realize ℓ (S j) := by
  classical
  rw [subEqUniv, grpOverEqInf, productSubmodulesEqUniv]
  refine inf_eq_right.2 fun x hx => aevalMemSubmodule_3.2 fun p => ?_
  have hj := comapSubmoduleIff_4.mp ((infIff.mp hx) p.2 (Finset.mem_univ _))
  exact aevalMemSubmodule_3.1 ((A.isPure_and_localRank_eq_rank ℓ (S p.2)).1.2.1 hj) p.1
open Classical in
theorem grpOverEqUniv (U : ι → A.M.Sub Unit) : A.realize ℓ (BinaryForms.piSubspace U) =
    Finset.univ.inf fun j => (A.realize ℓ (U j)).comap fun (_ : Unit) i => if i = j then 1 else 0 := by
  rw [equivIdentity_4, grpOverEqInf]
  refine inf_eq_right.2 fun x hx => aevalMemSubmodule_3.2 fun j => ?_
  have hj := comapSubmoduleIff_4.mp ((infIff.mp hx) j (Finset.mem_univ j))
  exact aevalMemSubmodule_3.1 ((A.isPure_and_localRank_eq_rank ℓ (U j)).1.2.1 hj) ()
theorem grpOverIdentity_3 [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.realize ℓ (rationalImage t S) = (A.realize ℓ S).map t := by
  classical
  refine le_antisymm ?_ (A.map_realize_le ℓ t S)
  have hq : intMatrixCast ℚ s * intMatrixCast ℚ t = 1 := by
    rw [← castIdentity_3, h, oneIdentity_8]
  have hsub : (1 : Matrix κ κ ℚ) - intMatrixCast ℚ t * intMatrixCast ℚ s = intMatrixCast ℚ (1 - t * s) := by
    rw [show intMatrixCast ℚ (1 - t * s) = intMatrixCast ℚ 1 - intMatrixCast ℚ (t * s) from
      Matrix.map_sub _ (fun a b => Int.cast_sub a b) _ _, castIdentity_3,
      oneIdentity_8]
  have e : rationalImage t S = ((⊤ : A.M.Sub κ) ⊓ Sub.comap (intMatrixCast ℚ s) S) ⊓ Sub.comap (intMatrixCast ℚ (1 - t * s)) ⊥ := by
    change map (intMatrixCast ℚ t) S = _
    rw [comapSubmoduleIdentity_13 hq, hsub, top_inf_eq, inf_comm]
  rw [e, A.realize_inf_comap, A.realize_inf_comap, subEqBot, comapSubmoduleIdentity_13 h]
  exact le_inf inf_le_right (inf_le_left.trans inf_le_right)
theorem relEqENNReal_14 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) {ϑ : ℝ} (h : 0 ≤ ϑ) :
    (A.pl ℓ).T.rel ((A.realize ℓ S).map t) ((A.pl ℓ).T.scale ϑ ((A.realize ℓ S).map t)) =
      ENNReal.ofReal (ϑ * FiniteMassSubmoduleSystem.rank (rationalImage t S)) := by
  have hX := A.isPure_and_localRank_eq_rank ℓ S
  have hK := A.isPure_and_localRank_eq_rank ℓ (restrictedKernel t S)
  rw [submoduleSystemIdentity_4] at hK
  have e := EvalIdentityCastNeZeroCondition.relEqENNReal_11 t hX.1 hK.1 h
  rw [hK.2, hX.2, FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S, mul_add,
    ENNReal.ofReal_add (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _)) (mul_nonneg h (FiniteMassSubmoduleSystem.valueNonneg_5 _))] at e
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 e
theorem mulEqPadicValInt [DecidableEq ι] {p : Matrix ι ι ℤ} (hp : p.det ≠ 0) {t : Matrix ι κ ℤ} {S : A.M.Sub κ}
    (hS : rationalImage t S = ⊤) :
    A.localImageDefectENNReal ℓ (p * t) S = A.localImageDefectENNReal ℓ t S + (padicValInt ℓ p.det : ℕ) := by
  have hY : (A.realize ℓ S).map t ∈ (A.pl ℓ).T.C ι := (A.pl ℓ).T.map_mem_C t _ (A.isPure_and_localRank_eq_rank ℓ S).1.1
  have hS' : SubmoduleSystem.Sub.map (intMatrixCast ℚ t) S = ⊤ := hS
  have hle : (A.realize ℓ S).map t ≤ (A.pl ℓ).T.o.pow ι :=
    (A.map_realize_le ℓ t S).trans (by rw [hS', subIdentity_2])
  have hu : IsUnit (intMatrixCast ℚ p).det := by
    rw [show (intMatrixCast ℚ p).det = ((p.det : ℤ) : ℚ) from (RingHom.map_det (Int.castRingHom ℚ) p).symm]
    exact isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hp)
  have hptImpl : SubmoduleSystem.Sub.map (intMatrixCast ℚ (p * t)) S = ⊤ := by
    rw [castIdentity_3, ← SubmoduleSystem.Sub.hIdentity, hS']
    exact subEqTop_5 (Matrix.mul_nonsing_inv _ hu)
  unfold localImageDefectENNReal
  rw [hptImpl, hS', subIdentity_2, ← SubmoduleSystem.Sub.hIdentity, EvalIdentityCastNeZeroCondition.relIdentity_35 A ℓ hp hY hle, EvalIdentityCastNeZeroCondition.relEqPadicValInt A ℓ hp,
      add_comm]

theorem localImageDefectENNReal_eq_zero_of_leftInverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ t S = 0 := by
  change (A.pl ℓ).T.rel (A.realize ℓ (rationalImage t S)) ((A.realize ℓ S).map t) = 0
  rw [grpOverIdentity_3 ℓ h, MeasuredSubmoduleSystem.relEqZero_2]
theorem relEqEvalDistinct (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S + (A.pl ℓ).T.rel (A.realize ℓ (restrictedKernel s (rationalImage t S))) ((A.realize ℓ (restrictedKernel (s * t) S)).map t) =
      A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S := by
  have hK : (A.realize ℓ (restrictedKernel (s * t) S)).map t = (A.realize ℓ S).map t ⊓ SubmoduleSystem.Sub.comap s ⊥ := by
    rw [submoduleSystemIdentity_4, ← SubmoduleSystem.Sub.comapEqV, comapSubmoduleIdentity_2]
  have htX : (A.realize ℓ S).map t ≤ A.realize ℓ (rationalImage t S) := A.map_realize_le ℓ t S
  have hsY : (A.realize ℓ (rationalImage t S)).map s ≤ A.realize ℓ (rationalImage s (rationalImage t S)) := A.map_realize_le ℓ s _
  unfold localImageDefectENNReal
  rw [show SubmoduleSystem.Sub.map (intMatrixCast ℚ (s * t)) S = rationalImage s (rationalImage t S) from evalDistinctIdentity s t S, hK, ←
      SubmoduleSystem.Sub.hIdentity, submoduleSystemIdentity_4,
    (A.pl ℓ).T.rel_add (monoIdentity s htX) hsY, MeasuredSubmoduleSystem.relIdentity_8 _ s htX, add_assoc]
  congr 2
  exact MeasuredSubmoduleSystem.relIdentity_3 _ (le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_left))
    (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))))
theorem localImageDefectENNReal_mul_le (s : Matrix μ κ ℤ) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (s * t) S ≤ A.localImageDefectENNReal ℓ s (rationalImage t S) + A.localImageDefectENNReal ℓ t S :=
  le_self_add.trans_eq (relEqEvalDistinct ℓ s t S)
theorem localImageDefectENNReal_zsmul {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ (q • t) S = A.localImageDefectENNReal ℓ t S + ENNReal.ofReal (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (rationalImage t S)) := by
  classical
  have hc : intMatrixCast ℚ (q • t) = (q : ℚ) • intMatrixCast ℚ t := by
    ext i j
    simp [intMatrixCast]
  have hI : SubmoduleSystem.Sub.map (intMatrixCast ℚ (q • t)) S = SubmoduleSystem.Sub.map (intMatrixCast ℚ t) S := by
    refine le_antisymm (hc ▸ matrixLeS _ _ _) ?_
    conv_lhs => rw [← inv_smul_smul₀ (Int.cast_ne_zero.2 hq : (q : ℚ) ≠ 0) (intMatrixCast ℚ t), ← hc]
    exact matrixLeS _ _ _
  have hX : (A.realize ℓ S).map t ∈ (A.pl ℓ).T.C κ := (A.pl ℓ).T.map_mem_C t _ (A.isPure_and_localRank_eq_rank ℓ S).1.1
  have hm : (A.realize ℓ S).map (q • t) = (A.pl ℓ).T.scale (padicValInt ℓ q) ((A.realize ℓ S).map t) := by
    rw [← A.map_smul_eq_scale_padicValInt ℓ _ hX q hq, SubmoduleSystem.Sub.hIdentity, Matrix.smul_mul, Matrix.one_mul]
  unfold localImageDefectENNReal
  rw [hI, hm, (A.pl ℓ).T.rel_add ((A.pl ℓ).T.scale_le _ (Nat.cast_nonneg _) _ hX) (A.map_realize_le ℓ t S),
    relEqENNReal_14 ℓ t S (Nat.cast_nonneg _)]
theorem localImageDefectENNReal_blockDiagonal {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (t : Matrix κ ι ℤ) (t' : Matrix κ' ι' ℤ)
    (S : A.M.Sub ι) (S' : A.M.Sub ι') :
    A.localImageDefectENNReal ℓ (Matrix.fromBlocks t 0 0 t') (directSumSubspace S S') = A.localImageDefectENNReal ℓ t S + A.localImageDefectENNReal ℓ t' S' := by
  unfold localImageDefectENNReal
  rw [matrixIdentity_140, directSumSubmodulesIdentity_6, A.realize_directSum, A.realize_directSum, directSumSubmodulesIdentity_6, MeasuredSubmoduleSystem.relIdentity_13]
theorem submatrixIdentity_4 {ι' κ' : Type} [Fintype ι'] [Fintype κ'] (e : ι ≃ ι') (f : κ ≃ κ') (t : Matrix κ ι ℤ)
    (S : A.M.Sub ι) : A.localImageDefectENNReal ℓ (t.submatrix f.symm e.symm) (reindexSubspace e S) = A.localImageDefectENNReal ℓ t S := by
  classical
  have hP : ∀ {α β : Type} [Fintype α] [Fintype β] (g : α ≃ β), reindexMatrix ℤ g.symm * reindexMatrix ℤ g = 1 := by
    intro α β _ _ g
    ext a b
    simp [reindexMatrix, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  have hc : ∀ {α β : Type} (g : α ≃ β), intMatrixCast ℚ (reindexMatrix ℤ g) = reindexMatrix ℚ g := by
    intro α β g
    ext a b
    simp [intMatrixCast, reindexMatrix, apply_ite]
  have key : t.submatrix f.symm e.symm * reindexMatrix ℤ e = reindexMatrix ℤ f * t := by
    ext k i
    simp only [reindexMatrix, Matrix.mul_apply, Matrix.submatrix_apply, mul_ite, ite_mul, mul_one, one_mul,
      mul_zero, zero_mul]
    simp
    simp [← Equiv.eq_symm_apply]
  have hS : reindexSubspace e S = rationalImage (reindexMatrix ℤ e) S := by
    change SubmoduleSystem.Sub.map (reindexMatrix ℚ e) S = SubmoduleSystem.Sub.map (intMatrixCast ℚ (reindexMatrix ℤ e)) S
    rw [hc]
  unfold localImageDefectENNReal
  rw [show SubmoduleSystem.Sub.map (intMatrixCast ℚ (t.submatrix f.symm e.symm)) (reindexSubspace e S) = rationalImage (reindexMatrix ℤ f) (rationalImage t S)
      by
      rw [hS]
      change rationalImage _ (rationalImage (reindexMatrix ℤ e) S) = _
      rw [← evalDistinctIdentity, ← evalDistinctIdentity, key],
    hS, grpOverIdentity_3 ℓ (hP e) S, grpOverIdentity_3 ℓ (hP f) (rationalImage t
        S), SubmoduleSystem.Sub.hIdentity, key, ← SubmoduleSystem.Sub.hIdentity,
    MeasuredSubmoduleSystem.relIdentity_10 _ (hP f)]
theorem actIdentity_5 (g : renamingGroup MixedAlphabetIndex) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.localImageDefectENNReal ℓ t ((A.act.hom g).app ι S) = A.localImageDefectENNReal ℓ t S := by
  unfold localImageDefectENNReal
  have hC : ∀ {α : Type} [Fintype α] (X : A.M.Sub α), A.realize ℓ X ∈ (A.pl ℓ).T.C α :=
    fun X => (A.isPure_and_localRank_eq_rank ℓ X).1.1
  rw [← (A.act.hom g).app_map, ← A.localAct_realize, ← A.localAct_realize, ← (A.localAct ℓ).map g t _ (hC S),
    (A.localAct ℓ).rel g _ (hC _) _ ((A.pl ℓ).T.map_mem_C t _ (hC S))]
theorem matrixIdentity_86 [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localJoinDefect ℓ S S' = A.localImageDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (directSumSubspace S S') := by
  simp only [localJoinDefect, localImageDefect, directSumSubspace, matrixIdentity_118, oneIdentity_8, directSumSubmodulesIdentity,
    Sub.matrixEqS, A.realize_directSum]
theorem toRealIdentity (t : Matrix κ ι ℤ) (S : A.M.Sub ι) : A.localImageDefect ℓ t S = (A.localImageDefectENNReal ℓ t S).toReal :=
  rfl
theorem matrixDistinct {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) : A.localImageDefectENNReal ℓ t S ≠ ∞ :=
    fun htop => ENNReal.ne_top_of_tsum_ne_top h ℓ <| by
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.log_pos (mod_cast ℓ.2.one_lt))).ne']
theorem primesENNRealIdentity {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) : A.globalImageDefect t S = (A.globalImageDefectENNReal t S).toReal := by
  unfold ArithmeticGaussianGeometry.globalImageDefect ArithmeticGaussianGeometry.globalImageDefectENNReal
  rw [ENNReal.tsum_toReal_eq fun ℓ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (matrixDistinct ℓ h)]
  refine tsum_congr fun ℓ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), toRealIdentity]
theorem summableGtLog {t : Matrix κ ι ℤ} {S : A.M.Sub ι} (h : A.globalImageDefectENNReal t S ≠ ∞) :
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.localImageDefect ℓ t S :=
  (ENNReal.summable_toReal h).congr fun ℓ => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _), toRealIdentity]
theorem primesENNRealIdentity_2 {q : ℤ} (hq : q ≠ 0) (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.globalImageDefectENNReal (q • t) S = A.globalImageDefectENNReal t S + ENNReal.ofReal (FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)|) := by
  have hs : HasSum (fun ℓ : Nat.Primes => Real.log ℓ * (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (rationalImage t S)))
      (FiniteMassSubmoduleSystem.rank (rationalImage t S) * Real.log |(q : ℝ)|) := by
    convert (hasSum_log_mul_padicValInt q).mul_right (FiniteMassSubmoduleSystem.rank (rationalImage t S)) using 1
    · funext ℓ
      ring
    · ring
  have e : ∀ ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * A.localImageDefectENNReal ℓ (q • t) S =
      ENNReal.ofReal (Real.log ℓ) * A.localImageDefectENNReal ℓ t S +
        ENNReal.ofReal (Real.log ℓ * (padicValInt ℓ q * FiniteMassSubmoduleSystem.rank (rationalImage t S))) := fun ℓ => by
    rw [localImageDefectENNReal_zsmul ℓ hq, mul_add, ENNReal.ofReal_mul (Real.log_natCast_nonneg _)]
  unfold ArithmeticGaussianGeometry.globalImageDefectENNReal
  rw [tsum_congr e, ENNReal.tsum_add, ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => mul_nonneg
    (Real.log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (FiniteMassSubmoduleSystem.valueNonneg_5
        _))) hs.summable, hs.tsum_eq]

variable (P : Nat.Primes)
private theorem redBound_2 {t : Matrix κ ι ℤ} {S : A.M.Sub ι} {S' : A.M.Sub κ}
    (h : S.map (intMatrixCast ℚ t) ≤ S') : (A.red P S).map (intMatrixCast _ t) ≤ A.red P S' :=
  (A.map_red_le_and_rel_le P t S).1.trans ((A.red P).monotone h)
private theorem redEqUniv {J α : Type} [Fintype J] [Fintype α] [DecidableEq ι] (p : J → Matrix α ι ℤ)
    (i : J → Matrix ι α ℤ) (hs : ∑ j, i j * p j = 1) (U : J → A.M.Sub α)
    (hU : ∀ j, (U j).map (intMatrixCast ℚ (i j)) ≤ Finset.univ.inf fun k => (U k).comap (intMatrixCast ℚ (p k))) :
    A.red P (Finset.univ.inf fun j => (U j).comap (intMatrixCast ℚ (p j))) =
      Finset.univ.inf fun j => (A.red P (U j)).comap (intMatrixCast _ (p j)) := by
  refine le_antisymm (Finset.le_inf fun j _ => comapSubmoduleIff_3.1 (redBound_2 P
      (comapSubmoduleIff_3.2
    (Finset.inf_le (f := fun k => (U k).comap (intMatrixCast ℚ (p k))) (Finset.mem_univ j))))) ?_
  refine univLeB _ (fun j => intMatrixCast _ (i j)) ?_ fun j => redBound_2 P (hU j)
  have e := congrArg (Int.castRingHom (AlgebraicClosureZMod P)).mapMatrix hs
  simp only [map_sum, _root_.map_one] at e
  rw [← e]
  exact Finset.sum_congr rfl fun j _ => (castIdentity_3 _ (i j) (p j)).symm
theorem redEqTop : A.red P (⊤ : A.M.Sub ι) = ⊤ :=
  FiniteMassSubmoduleSystem.aEqB_4 le_top <| by
    rw [A.rank_red, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, A.toGaussianGeometry.mass, (A.res P).mass]
theorem redEqBot : A.red P (⊥ : A.M.Sub ι) = ⊥ :=
  (FiniteMassSubmoduleSystem.aEqB_4 bot_le <| by rw [A.rank_red, FiniteMassSubmoduleSystem.rank_bot, FiniteMassSubmoduleSystem.rank_bot]).symm
theorem redEqSupportMonomial (U : ι → A.M.Sub Unit) : A.red P (BinaryForms.piSubspace U) = BinaryForms.piSubspace fun j => A.red P (U j) := by
  classical
  rw [equivIdentity_4, equivIdentity_4,
    redEqUniv P _ (fun j => (matrixInProof_76 ℤ fun _ : Unit => j).transpose) (matrixEqOne_16 _ ι)]
  intro j
  simpa only [intMatrixCast, ← Int.coe_castRingHom, Matrix.transpose_map, matrixIdentity_112] using matrixLeUniv_3 U j
theorem redEqSubmoduleSystem {J : Type} [Fintype J] (S : J → A.M.Sub ι) :
    A.red P (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)) = SubmoduleSystem.Sub.pi fun j => A.red P (S j) := by
  classical
  rw [subEqUniv, subEqUniv,
    redEqUniv P _ (fun j => (matrixInProof_76 ℤ fun i : ι => (i, j)).transpose) (matrixEqOne_32 _ ι J)]
  intro j
  rw [← subEqUniv]
  simpa only [intMatrixCast, ← Int.coe_castRingHom, Matrix.transpose_map, matrixIdentity_112] using matrixLeProductSubmodules S j
theorem redBound (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    A.red P (S ⊓ S'.comap (intMatrixCast ℚ t)) ≤ A.red P S ⊓ (A.red P S').comap (intMatrixCast _ t) :=
  le_inf ((A.red P).monotone inf_le_left)
    (comapSubmoduleIff_3.1 (redBound_2 P (comapSubmoduleIff_3.2 inf_le_right)))
theorem redBound_5 (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (X : (A.res P).M.Sub ι) (h : A.localImageDefectENNReal P t S ≠ ∞) :
    RealValuedLattice.rankDistance (A.red P (rationalImage t S)) (X.map (intMatrixCast _ t) : (A.res P).M.Sub κ) +
      RealValuedLattice.rankDistance (A.red P (restrictedKernel t S)) (X ⊓ SubmoduleSystem.Sub.comap (intMatrixCast _ t) ⊥) ≤
    RealValuedLattice.rankDistance (A.red P S) X + 2 * A.localImageDefect P t S := by
  set c := intMatrixCast (AlgebraicClosureZMod P) t
  set T := A.red P S
  obtain ⟨hI, hrel⟩ := A.map_red_le_and_rel_le P t S
  have hIle : RealValuedLattice.rankDistance (A.red P (rationalImage t S)) (T.map c) ≤ A.localImageDefect P t S := by
    rw [FiniteMassSubmoduleSystem.subIdentity_3 hI, ← FiniteMassSubmoduleSystem.relEqSub hI, toRealIdentity]
    exact ENNReal.toReal_mono h hrel
  have hK : A.red P (restrictedKernel t S) ≤ T ⊓ SubmoduleSystem.Sub.comap c ⊥ := by
    refine le_inf ((A.red P).monotone inf_le_left) (comapSubmoduleIff_3.1 ?_)
    rw [← redEqBot (A := A) P]
    exact redBound_2 P (comapSubmoduleIff_3.2 inf_le_right)
  have hKle : RealValuedLattice.rankDistance (A.red P (restrictedKernel t S)) (T ⊓ SubmoduleSystem.Sub.comap c ⊥) ≤ A.localImageDefect P t S := by
    have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker (intMatrixCast ℚ t) S
    have := FiniteMassSubmoduleSystem.rank_eq_rank_map_add_rank_inf_ker c T
    have := A.rank_red P (rationalImage t S)
    have := A.rank_red P (restrictedKernel t S)
    have := A.rank_red P S
    rw [FiniteMassSubmoduleSystem.subIdentity_3 hI] at hIle
    rw [RealValuedLattice.supCommInfCommEq, FiniteMassSubmoduleSystem.subIdentity_3 hK]
    simp only [rationalImage, restrictedKernel] at *
    linarith
  linarith [FiniteMassSubmoduleSystem.subBound_17 c T X,
    RealValuedLattice.relBound_4 (A.red P (rationalImage t S)) (T.map c) (X.map c),
    RealValuedLattice.relBound_4 (A.red P (restrictedKernel t S)) (T ⊓ SubmoduleSystem.Sub.comap c ⊥) (X ⊓ SubmoduleSystem.Sub.comap c ⊥)]

end ArithmeticGaussianGeometry
end ArithmeticProofFramework
