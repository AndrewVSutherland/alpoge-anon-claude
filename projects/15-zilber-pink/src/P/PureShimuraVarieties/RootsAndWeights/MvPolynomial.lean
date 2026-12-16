import P.PureShimuraVarieties.RootsAndWeights.ColSmulMemIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem mvPolynomialIffEven {π : ℤ} {p : s} : p ∈ mvPolynomialInProof_6 s I π ↔ Even (primrecSucc I p.1 + π) := by simp [mvPolynomialInProof_6]
theorem mvPolynomialEqDiagonal (π : ℤ) : fderivEqAdd (mvPolynomialInProof_6 s I π) = diagonal fun p : s => -(-1 : ℂ) ^ (primrecSucc I p.1 + π) := congrArg _ (funext fun p => by
  simp only [mvPolynomialIffEven]
  split_ifs with h
  exacts [by rw [h.neg_one_zpow], by rw [(Int.not_even_iff_odd.1 h).neg_one_zpow, neg_neg]])
theorem mvPolynomialEqPrimrecSucc (π : ℤ) : fderivEqAdd (mvPolynomialInProof_6 s I π) * submoduleZMod_4 A ϖ s col v = (-1 : ℂ) ^ primrecSucc I v • (submoduleZMod_4 A ϖ s col v * fderivEqAdd (mvPolynomialInProof_6 s I π)) := by
  rw [mvPolynomialEqDiagonal, ← Matrix.mul_smul, ← diagonal_smul]
  refine diagonalEqSubmoduleZMod fun p q e => ?_
  rw [Pi.smul_apply, e, primrecSuccIdentity_7, smul_eq_mul, mul_neg, ← zpow_add₀ (by norm_num)]
  exact congrArg _ (matrixEqN ⟨-primrecSucc I v, by ring⟩)
section
variable {ι : Type} [Fintype ι] [DecidableEq ι] (U : Finset ι)
theorem mulEqOne_52 : fderivEqAdd U * fderivEqAdd U = 1 := by
  rw [fderivEqAdd, diagonal_mul_diagonal, ← diagonal_one]
  exact congrArg _ (funext fun p => by split_ifs <;> simp)
theorem diagonalConjTransposeApplyIteEq : (fderivEqAdd U)ᴴ = fderivEqAdd U := by
  rw [fderivEqAdd, diagonal_conjTranspose]
  exact congrArg _ (funext fun p => by simp [apply_ite star])
theorem iffDiagonalMulMulDiagonal {C : PrimrecConstCondition ι} (h : inlGtInr U * C = C * inlGtInr U) {p q : ι} (n : C p q ≠ 0) : p ∈ U ↔ q ∈ U := by
  have := congrFun₂ h p q
  simp only [inlGtInr, diagonal_mul, mul_diagonal] at this
  grind
end
theorem subgroupEquivCol_2 {C : PrimrecConstCondition s} (a : ∀ v, SubmoduleMatrixCondition A I v → C * submoduleZMod_4 A ϖ s col v = submoduleZMod_4 A ϖ s col v * C)
    (b : ∀ i ∈ I, C * matrixCardIdentity A ϖ s (Pi.single i 1) = matrixCardIdentity A ϖ s (Pi.single i 1) * C) : subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col I) C := fun _ m =>
  sub_eq_zero.1 (mulMemW_2 (W := ⊥) m (fun v h => sub_eq_zero.2 (a v h)) fun v h => sub_eq_zero.2 (b v h))
theorem subgroupEquivCol_3 (π : ℤ) : subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col I) (inlGtInr (mvPolynomialInProof_6 s I π)) :=
  subgroupEquivCol_2 (fun _ h => diagonalEqSubmoduleZMod fun p q e => by simp only [mvPolynomialIffEven, e, primrecSuccIdentity_7, h.primrecSucc, add_zero]) fun _ _ => ddImpl _ _
theorem submoduleZModCol (E : IntermediateField ℚ ℂ) : DiagonalMvPolynomialCondition E (submoduleZMod_4 A ϖ s col v) := fun p q => by
  rw [submoduleZMod_4, of_apply]
  split_ifs
  exacts [zpow_mem (neg_mem (one_mem _)) _, zero_mem _]
theorem submoduleZModIdentity_19 : (submoduleZMod_4 A ϖ s col v)ᴴ = (submoduleZMod_4 A ϖ s col v)ᵀ := Matrix.ext fun p q => by simp [submoduleZMod_4, mvPolynomialPolynomial_3, apply_ite star]
theorem diagonalEqSubmoduleZMod_2 {η : Fin r → ℂ} (n : ∀ i, η i ≠ 0) : (diagonal fun p : s => ∏ i, η i ^ p.1 i) * (submoduleZMod_4 A ϖ s col v)ᵀ =
    (∏ i, η i ^ v i) • ((submoduleZMod_4 A ϖ s col v)ᵀ * diagonal fun p : s => ∏ i, η i ^ p.1 i) := by
  refine transpose_injective ?_
  rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, ← Matrix.smul_mul, ← diagonal_smul]
  exact (diagonalEqSubmoduleZMod fun p q e => by simp [e, zpow_add₀ (n _), prod_mul_distrib, mul_comm]).symm
theorem submoduleZModIdentity_17 (μ : submoduleZMod_13 r) : submoduleZMod_4 A ϖ s col v * ringHomEqSupport (fun p : s => p.1 ⬝ᵥ μ) - ringHomEqSupport (fun p : s => p.1 ⬝ᵥ μ) * submoduleZMod_4 A ϖ s col v =
    (v ⬝ᵥ μ) • submoduleZMod_4 A ϖ s col v := by
  rw [← neg_sub, submoduleZModIdentity_7 (c := -(v ⬝ᵥ μ)) fun p q e => by simp [e]]
  simp [← Int.cast_smul_eq_zsmul ℂ]
theorem submoduleZModGt_19 {μ : submoduleZMod_13 r} (a : |v ⬝ᵥ μ| ≤ 1) (b : v ⬝ᵥ μ ≠ 0) : PpImpl (fun p : s => p.1 ⬝ᵥ μ) (submoduleZMod_4 A ϖ s col v) := fun p q n => by
  simp only [(ite_ne_right_iff.1 n).1, add_dotProduct, add_sub_cancel_left]
  rw [← sq_abs, le_antisymm a (Int.one_le_abs b), one_pow]
theorem subDistinct {μ : submoduleZMod_13 r} {Z : PrimrecConstCondition s} (m : Z ∈ ofRealIdentity_4 A ϖ s col I) (h : PpImpl (fun p : s => p.1 ⬝ᵥ μ) Z) {p q : s} (n : Z p q ≠ 0) :
    (q.1 - p.1) ⬝ᵥ μ ≠ 0 ∧ q.1 - p.1 ≠ 0 ∧ SubmoduleMatrixCondition A I (q.1 - p.1) := by
  have a : (q.1 - p.1) ⬝ᵥ μ ≠ 0 := fun z => by simpa [← sub_dotProduct, z] using h p q n
  have b : q.1 - p.1 ≠ 0 := fun z => a (by rw [z, zero_dotProduct])
  exact ⟨a, b, ((rep m).1 p q n).resolve_left b⟩

namespace submoduleInProof_90
variable (w : submoduleInProof_90 A ϖ s col)
include w
theorem subIdentity_107 {C : PrimrecConstCondition s} (h : C * matrixCardIdentity A ϖ s (Pi.single i 1) = matrixCardIdentity A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) :
    wt A ϖ p i = wt A ϖ q i ∧ (A *ᵥ (q.1 - p.1)) i = 0 := by
  have := mulDiagonalDiagonalMulEq h n
  exact ⟨by simpa using this, by simpa using (w.derivMemW p q).symm.trans (sub_eq_zero.2 this)⟩
theorem qEqP_4 {C : PrimrecConstCondition s} (h : ∀ i, C * matrixCardIdentity A ϖ s (Pi.single i 1) = matrixCardIdentity A ϖ s (Pi.single i 1) * C) {p q : s} (n : C p q ≠ 0) : q = p :=
  Subtype.ext (sub_eq_zero.1 (w.detEqZero (I := univ) (by simp) fun i _ => (w.subIdentity_107 (h i) n).2))
theorem aevalEqSpan (c : MaskCondition A I) {μ x : submoduleZMod_13 r} (a : ∃ j ∈ I, μ j ≠ 0) (h : ∀ v, SubmoduleMatrixCondition A I v → v ⬝ᵥ μ ≠ 0 → v ⬝ᵥ x = 0) : ∀ j ∈ I, x j = 0 := by
  classical
  have ratFuncEqTop : ∀ i ∈ I, ∀ v, SubmoduleMatrixCondition A I v → SubmoduleMatrixCondition A I (v + Pi.single i (-(A *ᵥ v) i)) := fun i m v b => w.singleInProof_10 m b.2 (by rw [b.1]; ring)
  have k := (c.2 {i ∈ I | ∃ v, SubmoduleMatrixCondition A I v ∧ v ⬝ᵥ μ ≠ 0 ∧ (A *ᵥ v) i ≠ 0} (filter_subset _ _) (a.imp fun j b => mem_filter.2
    ⟨b.1, _, w.singleInProof_3 b.1, by simpa using b.2, by simp [w.two]⟩) fun i b j m z => by
      obtain ⟨b, v, b1Impl, b2Impl, b3Impl⟩ := mem_filter.1 b
      rw [← congrFun₂ w.sym i j, transpose_apply] at z
      refine mem_filter.2 ⟨m, ?_⟩
      by_cases e : μ i = 0
      · by_cases q : (A *ᵥ v) j = 0
        exacts [⟨_, ratFuncEqTop i b v b1Impl, by simpa [e] using b2Impl, by simp [mulVec_add, q, z, b3Impl]⟩, ⟨v, b1Impl, b2Impl, q⟩]
      · exact ⟨_, w.singleInProof_3 b, by simpa using e, by simpa using z⟩).ge
  intro j m
  obtain ⟨-, v, b1Impl, b2Impl, b3Impl⟩ := mem_filter.1 (k m)
  by_cases e : μ j = 0
  · simpa [h v b1Impl b2Impl, b3Impl] using h _ (ratFuncEqTop j m v b1Impl) (by simpa [e] using b2Impl)
  · simpa using h _ (w.singleInProof_3 m) (by simpa using e)
theorem diagonalEqZero (c : MaskCondition A I) {d : s → ℂ} (h : subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col I) (diagonal d)) (a : i ∈ I)
    (z : ∑ p : s, (if wt A ϖ p i = 1 then d p else 0) = 0) : ∀ X ∈ ofRealIdentity_4 A ϖ s col I, (X * X * diagonal d).trace = 0 := by
  let W := ofRealIdentity_4 A ϖ s col I ⊓ ⨅ Z ∈ ofRealIdentity_4 A ϖ s col I, LinearMap.ker (traceLinearMap _ ℂ ℂ ∘ₗ LinearMap.mulRight ℂ (Z * diagonal d))
  have maxInProof_2 : ∀ X, X ∈ W ↔ X ∈ ofRealIdentity_4 A ϖ s col I ∧ ∀ Z ∈ ofRealIdentity_4 A ϖ s col I, (X * (Z * diagonal d)).trace = 0 := by simp [W, mul_assoc]
  refine fun X m => mul_assoc X X _ ▸ ((maxInProof_2 X).1 ((((w.smImpl c).min W inf_le_left fun Y b X m => ?_).resolve_left
    fun e => w.submoduleZModNeZero i (transpose_eq_zero.1 (e.le ((maxInProof_2 _).2 ⟨w.submoduleZModMemCol (w.singleInProof_3 a), fun Z m => ?_⟩)))).ge m)).2 X m
  · refine (maxInProof_2 _).2 ⟨w.lieSub Y b X m.1, fun Z k => ?_⟩
    have := ((maxInProof_2 X).1 m).2 _ (w.lieSub Z k Y b)
    simp only [sub_mul, mul_sub, trace_sub, mul_assoc, trace_mul_comm Y, h Y b] at this ⊢
    exact this
  obtain ⟨t, e⟩ := (rep m).2.2 (Pi.single i 1) (by simp)
  have : ((submoduleZMod_4 A ϖ s col (Pi.single i 1))ᵀ * (Z * diagonal d)).trace =
      ((submoduleZMod_4 A ϖ s col (Pi.single i 1))ᵀ * (t • submoduleZMod_4 A ϖ s col (Pi.single i 1) * diagonal d)).trace := by
    simp only [← e, trace, Matrix.diag, mul_apply (M := _ᵀ), mul_diagonal, transpose_apply, w.submoduleZModEqSingle, of_apply, sub_eq_iff_eq_add']
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp
  rw [this, Matrix.smul_mul, Matrix.mul_smul, ← h _ (idealMembership_3 (w.singleInProof_3 a)), trace_smul, trace_mul_comm, mul_assoc,
    (w.submoduleZModIdentity_11 (w.singleInProof_3 a)).1]
  simp [inlGtInr, z, -univ_eq_attach]
end submoduleInProof_90

theorem mvPolynomialInProof_3 : CanonicalHeightsImpl := by
  intro r A ϖ s col E η μ w hη valuationLePow
  have MvPolynomialIsHomogeneousCondition := fun I i (a : i ∈ I) => colMembership (A := A) (ϖ := ϖ) (s := s) (col := col) (w.singleInProof_3 a).2
  have hValuePos_3 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  refine ⟨w.smImpl w.con, fun C h => ⟨C ⟨0, w.z.1⟩ ⟨0, w.z.1⟩, ?_⟩, fun U C h => diagonalIdentity_2 fun p q n => by
    rw [w.qEqP_4 (fun i => h _ (MvPolynomialIsHomogeneousCondition _ i (mem_univ i)) (ddImpl _ _)) n], fun I I' β t i π => ⟨?_, fun o a X m => ?_⟩⟩
  · obtain ⟨d, rfl⟩ : ∃ d, C = diagonal d := ⟨_, (IsDiag.diagonal_diag fun p q n => by_contra fun z =>
      n (w.qEqP_4 (fun i => h _ (MvPolynomialIsHomogeneousCondition _ i (mem_univ i))) z).symm).symm⟩
    rw [smul_one_eq_diagonal, diagonal_apply_eq]
    refine congrArg _ (funext fun p => w.adjoinEqTop (P := fun m => ∀ a, d ⟨m, a⟩ = d ⟨0, w.z.1⟩) (fun _ => rfl) (fun m a i _ k b => ?_) _ p.2 _)
    have := congrFun₂ (h _ (idealMembership_3 (w.singleInProof_3 (mem_univ i)))) ⟨m, a⟩ ⟨_, b⟩
    rw [diagonal_mul, mul_diagonal, w.submoduleZModEqSingle, if_pos rfl, mul_one, one_mul] at this
    exact this ▸ k a
  swap
  · have c : ∀ (P : submoduleZMod_13 r → Prop) [DecidablePred P], (#{m ∈ s | P m} : ℂ) = ∑ p : s, if P p then 1 else 0 := fun P _ => by
      rw [sum_coe_sort s fun m => if P m then (1 : ℂ) else 0, sum_boole]
    generalize e : (#{m ∈ s | wt A ϖ m o = 1} : ℂ) = N
    generalize e' : (#{m ∈ s | Even (primrecSucc (I' i) m + π) ∧ wt A ϖ m o = 1} : ℂ) = N'
    have k : diagonal (fun p => N * (if p ∈ mvPolynomialInProof_6 s (I' i) π then 1 else 0) - N') = N • inlGtInr (mvPolynomialInProof_6 s (I' i) π) - N' • 1 := by
      rw [inlGtInr, ← diagonal_smul, smul_one_eq_diagonal, diagonal_sub]; rfl
    have := w.diagonalEqZero (d := fun p => N * (if p ∈ mvPolynomialInProof_6 s (I' i) π then 1 else 0) - N') (t.sub i).2
      (fun X m => by rw [k]; simp [sub_mul, mul_sub, subgroupEquivCol_3 π X m]) a (by
      refine Eq.trans ?_ (sub_eq_zero.2 (mul_comm N N'))
      nth_rw 2 [← e']
      nth_rw 3 [← e]
      rw [c, c, mul_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun p _ => by simp only [mvPolynomialIffEven]; grind) X m
    rw [k] at this
    simpa [mul_sub, sub_eq_zero, mul_comm] using this
  obtain ⟨le, cn⟩ := t.sub i
  obtain ⟨_, ⟨σ, rfl⟩, m0, nd⟩ := t.nd i
  have finrankEqLinearMap : DiagonalMvPolynomialCondition E (fderivEqAdd (mvPolynomialInProof_6 s (I' i) π)) := fun p q => by
    rw [fderivEqAdd, diagonal_apply]
    split_ifs
    exacts [neg_mem (one_mem _), one_mem _, zero_mem _]
  have aevalLeMul : ∀ d, fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) * diagonal d * fderivEqAdd (mvPolynomialInProof_6 s (I' i) π) = diagonal d := fun d => by
    rw [show fderivEqAdd _ * diagonal d = _ from ddImpl _ _, mul_assoc]
    exact (congrArg _ (mulEqOne_52 _)).trans (mul_one _)
  refine ⟨⟨⟨mulEqOne_52 _, finrankEqLinearMap, finrankEqLinearMap, by rw [diagonalConjTransposeApplyIteEq, aevalLeMul]⟩, fun _ => ddImpl _ _, fun X m => and_self_iff.2 (colLeP (P := .comap
    (LinearMap.mulRight ℂ (fderivEqAdd (mvPolynomialInProof_6 s (I' i) π)) ∘ₗ LinearMap.mulLeft ℂ (fderivEqAdd (mvPolynomialInProof_6 s (I' i) π))) (ofRealIdentity_4 A ϖ s col I)) (fun v a => ?_)
      (fun j a => (congrArg (· ∈ ofRealIdentity_4 A ϖ s col I) (aevalLeMul _)).mpr (MvPolynomialIsHomogeneousCondition _ j a)) m)⟩,
    ⟨w.smImpl cn, colLeP (fun v a => idealMembership_3 (a.mono le)) fun j a => MvPolynomialIsHomogeneousCondition _ j (le a), subgroupEquivCol_3 π⟩, fun τ X m pp c => sumBound m fun p q n => ?_,
    ⟨σ, fun W lw h Z m => ?_⟩, ?_⟩
  · show fderivEqAdd _ * submoduleZMod_4 A ϖ s col v * fderivEqAdd _ ∈ ofRealIdentity_4 A ϖ s col I
    rw [mvPolynomialEqPrimrecSucc, Matrix.smul_mul, mul_assoc, mulEqOne_52, mul_one]
    exact Submodule.smul_mem _ _ (idealMembership_3 a)
  · obtain ⟨a1, a2, a3⟩ := subDistinct m pp n
    have := iffDiagonalMulMulDiagonal _ c n
    rw [mvPolynomialIffEven, mvPolynomialIffEven, ← sub_add_cancel q.1 p.1, primrecSuccIdentity_7] at this
    exact ⟨a2, idealMembership_3 (t.subMembership i _ _ ⟨τ, rfl⟩ a3 a1 (by grind))⟩
  · convert comp (𝒟 := (fun v (p : s) => v ⬝ᵥ wt A ϖ p.1) '' {v | SubmoduleMatrixCondition A (I' i) v ∧ v ⬝ᵥ μ σ ≠ 0}) (Set.forall_mem_image.2 fun v a => ?_) m
      (fun p q => -((q.1 - p.1) ⬝ᵥ μ σ : ℤ)) fun p q p' q' n n' k => ?_ using 1
    · ext p q
      simp [ringHomEqSupport]; ring
    · have b := submoduleZModGt_19 (A := A) (ϖ := ϖ) (s := s) (col := col) (valuationLePow σ v (a.1.mono (subset_univ _))) a.2
      exact (congrArg (mvPolynomialInProof_2 · W) (w.submoduleZModIdentity_14 a.1)).mp ((h _ (idealMembership_3 a.1) b).colIdentity (h _ (w.submoduleZModMemCol a.1) fun p q n => by rw [← b q p n]; ring))
    · rw [nd _ _ ((rep (lw m)).1 p q n) ((rep (lw m)).1 p' q' n') fun j a => sub_eq_zero.1 (w.aevalEqSpan cn m0 (x := A *ᵥ _ - A *ᵥ _)
        (fun v b c => by rw [dotProduct_sub, ← w.derivMemW, ← w.derivMemW]; exact sub_eq_zero.2 (k _ ⟨v, ⟨b, c⟩, rfl⟩)) j a)]
  let g := (I' i).orderEmbOfFin rfl
  have g1 : ∀ a, g a ∈ I' i := orderEmbOfFin_mem _ _
  have g2 : ∀ j ∈ I' i, ∃ a, g a = j := fun j a => (range_orderEmbOfFin _ rfl).ge a
  have re := fun a => w.singleInProof_3 (g1 a)
  refine ⟨_, A.submatrix g g, fun a => submoduleZMod_4 A ϖ s col (Pi.single (g a) 1), fun a => -(η (g a) : ℂ)⁻¹, fun τ a => μ τ (g a), cn.1,
    by rw [transpose_submatrix, w.sym], (PosDef.of_dotProduct_mulVec_pos w.sym w.pos).submatrix g.injective, fun S ⟨a, b⟩ c => ?_,
    ⟨σ, fun z => ?_⟩, fun a => ⟨w.two _, w.submoduleZModNeZero _, submoduleZModCol E, ?_, fun τ => by rw [submoduleZModIdentity_17, single_dotProduct, one_mul], fun b =>
      ⟨fun n => ⟨w.neg _ _ (g.injective.ne n), ?_⟩, ?_⟩⟩, ⟨w.lieSub, fun a => w.natDegreeEqZeroLocus.1.2 _ (g1 a)⟩,
    fun W h => w.natDegreeEqZeroLocus.2 ⟨h.1, fun j a => let ⟨b, e⟩ := g2 j a; e ▸ h.2 b⟩⟩
  · classical
    have := (cn.2 {j ∈ I' i | ∃ a ∈ S, g a = j} (filter_subset _ _) ⟨_, mem_filter.2 ⟨g1 a, a, b, rfl⟩⟩ fun j u k v z => by
      obtain ⟨-, a, b, rfl⟩ := mem_filter.1 u
      obtain ⟨d, rfl⟩ := g2 k v
      exact mem_filter.2 ⟨v, d, c a b d z, rfl⟩).ge
    exact Set.eq_univ_of_forall fun a => let ⟨_, _, u, e⟩ := mem_filter.1 (this (g1 a)); g.injective e ▸ u
  · obtain ⟨j, a, b⟩ := m0
    obtain ⟨d, rfl⟩ := g2 j a
    exact b (congrFun z d)
  · rw [submoduleZModIdentity_19, diagonalEqSubmoduleZMod_2 hValuePos_3, smul_smul, prod_eq_single (g a) (fun j _ n => by simp [n]) (by simp)]
    simp [hValuePos_3]
  · have := w.neg _ _ (g.injective.ne n)
    have e : Pi.single (g a) 1 ⬝ᵥ A *ᵥ -Pi.single (g b) 1 = -A (g a) (g b) := by simp [mulVec_neg]
    have k := w.colIdentity (re a) (re b).existsCharZeroIsAlgClosed (by omega)
    rw [if_neg (by omega), zero_smul, sub_eq_zero] at k
    simp only [w.submoduleZModEqCol, Matrix.mul_smul, Matrix.smul_mul, k]
  · simp only [w.submoduleZModIdentity_14 (re b), w.submoduleZModIdentity, w.existsFderivContDiff, Int.cast_smul_eq_zsmul]
    simp

end PureShimura.MinusculeWeights
