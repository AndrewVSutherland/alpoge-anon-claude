import P.IntegralShimuraModels.IntegralLieConnections.RowMat
import P.IntegralShimuraModels.IntegralAffineCharts.TraceMulCycleLie
import P.InvariantKernelsAndNorms.RootOfUnityAverages.MatrixMulContinuousConst
import P.PureShimuraVarieties.DerivativeEstimates.LamNeZero

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open MonodromyFramework.AlgImpl (finsuppStrictBound memOfValuationLeOne_2 expIdentity shift mulVecSmulMulVecSubEq addIdentityMulVecNegEq xIdentity_16 yMemPts_2 ofRealIdentity_9 addIdentity_116)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n n' : ℕ} (c : LstSubgroupCondition μ n) {y : MatrixMvPolynomialCondition D.n ℝ} {x : MatrixMvPolynomialCondition D.n ℂ}

theorem valueEqZero_1458 (h : y ∈ D.X) {u z : MatrixMvPolynomialCondition D.n ℂ} (a : D.ofRealIdentity_2 y *ᵥ u = -I • u) (b : D.ofRealIdentity_2 y *ᵥ z = -I • z) : ad D.L ℂ u *ᵥ z = 0 :=
  finsuppStrictBound (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) memOfValuationLeOne_2 (expIdentity (yMemPts_2 h)) (shift a) b
theorem singleMulVecSingleOneEq (p : Fin K.N) : D.ofRealIdentity_2 D.y₀ *ᵥ K.Bᵀ p = -I • K.Bᵀ p := by
  have := MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulVecMulVecMemEq K.toMatrixIsOpenConvexIsConnectedData (Pi.single p 1)
  rwa [mulVec_single_one] at this
theorem gramEqDet (s : Fin K.N → μ.M) (a : μ.M) :
    ∑ p, s p * μ.ξ (K.Bᵀ p) a = ∑ i, (∑ p, s p * μ.ξ (K.Bᵀ p) (c.t i)) * c.δ i a := by
  simp only [c.ch _ a, mul_sum, sum_mul, mul_assoc]
  exact sum_comm
theorem sumIdentity_47 (c' : LstSubgroupCondition μ n') (j : Fin n') (a : μ.M) : c'.δ j a = ∑ i, c'.δ j (c.t i) * c.δ i a := by
  rw [c'.sp j a, gramEqDet c]
  simp only [← c'.sp]
theorem mapSumSumAddDistribEq (i j : Fin n) (a : μ.M) : c.δ i (c.δ j a) = c.δ j (c.δ i a) := by
  have e : ∀ i j a, c.δ i (c.δ j a) = ∑ p, c.δ i (c.δ j (μ.v p)) * μ.ξ (K.Bᵀ p) a +
      ∑ p, ∑ q, c.δ j (μ.v p) * c.δ i (μ.v q) * μ.ξ (K.Bᵀ q) (μ.ξ (K.Bᵀ p) a) := fun i j a => by
    rw [c.sp j a, map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    rw [Derivation.leibniz, c.sp i (μ.ξ _ _), smul_eq_mul, smul_eq_mul, mul_sum, add_comm, mul_comm]
    simp only [mul_assoc]
  have k : ∀ a, c.δ i (c.δ j a) - c.δ j (c.δ i a) =
      ∑ p, (c.δ i (c.δ j (μ.v p)) - c.δ j (c.δ i (μ.v p))) * μ.ξ (K.Bᵀ p) a := fun a => by
    rw [e i j a, e j i a, sum_comm]
    simp only [sub_mul, sum_sub_distrib]
    refine (congrArg (_ + · - _) (sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_)).trans (add_sub_add_right_eq_sub _ _ _)
    have := μ.colIdentity (K.Bᵀ p) (K.Bᵀ q) a
    rw [valueEqZero_1458 AutomorphicForms.P.mvPolynomialEqSum (singleMulVecSingleOneEq p) (singleMulVecSingleOneEq q), map_zero, Derivation.zero_apply, neg_zero, sub_eq_zero] at this
    rw [this, mul_comm (c.δ j _)]
  rw [← sub_eq_zero, k, gramEqDet c]
  simp [← k, c.dt, apply_ite (c.δ _)]

theorem chartAtEqFderiv : SubmoduleFiniteDimensionalCondition := fun D K μ n c => ⟨mapSumSumAddDistribEq c, fun n' c' B h k => by
  have smImpl : ∀ {k} {b r}, b ∈ B → r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} →
      b • r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a} := fun p q => Submodule.smul_mem _ (⟨_, p⟩ : B) q
  have mvPolynomialInProof_15 : ∀ i (b : μ.M) (r : MatrixMvPolynomialCondition D.n μ.M), c.δ i ∘ (b • r) = b • c.δ i ∘ r + c.δ i b • r := fun i b r =>
    funext fun l => by simp [mul_comm]
  have up : ∀ k i, ∀ r ∈ Submodule.span B {r | ∃ u a, u.length < k ∧ r = c.row u a},
      c.δ i ∘ r ∈ Submodule.span B {r | ∃ u a, u.length < k + 1 ∧ r = c.row u a} := fun k i r m => by
    induction m using Submodule.span_induction with
    | mem r a => obtain ⟨u, a, p, rfl⟩ := a; exact Submodule.subset_span ⟨i :: u, a, Nat.succ_lt_succ p, rfl⟩
    | zero => exact (congrArg (· ∈ _) (funext fun l => map_zero (c.δ i))).mpr (zero_mem _)
    | add r r' _ _ a b => exact (congrArg (· ∈ _) (funext fun l => map_add (c.δ i) _ _)).mpr (add_mem a b)
    | smul b r m a => exact (congrArg (· ∈ _) (mvPolynomialInProof_15 i b r)).mpr (add_mem (smImpl b.2 a) (smImpl ((h i).1 _ b.2)
        (Submodule.span_mono (by rintro _ ⟨u, a, p, e⟩; exact ⟨u, a, p.trans k.lt_succ_self, e⟩) m)))
  induction k with
  | zero => exact fun w b => (congrArg (· ∈ _) (funext fun l => by simp [LstSubgroupCondition.row, c.ch _ (c'.t b), mul_comm])).mpr (zero_mem _)
  | succ k ih =>
    intro w b
    refine (congrArg (· ∈ _) (funext fun l => ?_)).mpr (sum_mem (t := univ) fun i _ => smImpl ((h i).2 (w 0)).2 (add_mem
      (up k i _ (ih (fun j => w j.succ) b)) (sum_mem (t := univ) fun u : Fin k → Fin n => fun _ => sum_mem (t := univ) fun a _ =>
        smImpl ((h i).1 _ (B.mul_mem (B.prod_mem (t := univ) fun j _ => ((h (u j)).2 (w j.succ)).2) ((h a).2 b).1))
          (Submodule.subset_span ⟨List.ofFn u, a, by simp, rfl⟩))))
    rw [← (Fin.consEquiv fun _ => Fin n).sum_comp, Fintype.sum_prod_type, List.ofFn_succ, Pi.sub_apply, Finset.sum_apply,
      Finset.sum_apply, show c'.row (_ :: _) b l = c'.δ (w 0) (c'.row _ b l) from rfl, sumIdentity_47 c c', ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Function.comp_apply, map_sub, map_sum, smul_eq_mul,
      show ∀ u a, c.row (i :: u) a l = c.δ i (c.row u a l) from fun _ _ => rfl, fun x u a => (c.δ i).leibniz x (c.row u a l)]
    rw [sub_add, mul_sub, ← sum_sub_distrib, mul_sum]
    refine congrArg _ (sum_congr rfl fun u _ => ?_)
    rw [← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun a _ => by ring⟩

variable (μ y) in
def subringInProof_10 (a : μ.M) (z : ℂ) : Prop := a ∈ μ.O y ∧ μ.val y a = z
section
variable (hy : y ∈ D.X) {a a' : μ.M} {z z' : ℂ}
include hy
theorem subringInProof_10.add (h : subringInProof_10 μ y a z) (h' : subringInProof_10 μ y a' z') : subringInProof_10 μ y (a + a') (z + z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨add_mem h.1 h'.1, (e (⟨a, h.1⟩ + ⟨a', h'.1⟩)).symm.trans (by rw [map_add, e, e, h.2, h'.2])⟩
theorem subringInProof_10.mul (h : subringInProof_10 μ y a z) (h' : subringInProof_10 μ y a' z') : subringInProof_10 μ y (a * a') (z * z') :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨mul_mem h.1 h'.1, (e (⟨a, h.1⟩ * ⟨a', h'.1⟩)).symm.trans (by rw [map_mul, e, e, h.2, h'.2])⟩
theorem subringInProof_10.const (z : ℂ) : subringInProof_10 μ y (algebraMap ℂ μ.M z) z :=
  let ⟨ε, e⟩ := (μ.hom y hy).1
  ⟨algebraMap_mem _ z, (e (algebraMap ℂ _ z)).symm.trans (ε.commutes z)⟩
theorem subringInProof_10.aevalIff : subringInProof_10 μ y 0 0 := map_zero (algebraMap ℂ μ.M) ▸ subringInProof_10.const hy 0
theorem subringInProof_10.ackMembership : subringInProof_10 μ y 1 1 := map_one (algebraMap ℂ μ.M) ▸ subringInProof_10.const hy 1
theorem subringInProof_10.smul (s : ℂ) (h : subringInProof_10 μ y a z) : subringInProof_10 μ y (s • a) (s * z) := Algebra.smul_def s a ▸ (subringInProof_10.const hy s).mul hy h
theorem subringInProof_10.existsCharZeroIsAlgClosed (h : subringInProof_10 μ y a z) : subringInProof_10 μ y (-a) (-z) := by simpa using h.smul hy (-1)
theorem subringInProof_10.mprInProof {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, subringInProof_10 μ y (a i) (z i)) (s : Finset ι) :
    subringInProof_10 μ y (∑ i ∈ s, a i) (∑ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact subringInProof_10.aevalIff hy
  | cons i s m ih => rw [sum_cons, sum_cons]; exact (h i).add hy ih
theorem subringInProof_10.inlMemInr {ι : Type} {a : ι → μ.M} {z : ι → ℂ} (h : ∀ i, subringInProof_10 μ y (a i) (z i)) (s : Finset ι) :
    subringInProof_10 μ y (∏ i ∈ s, a i) (∏ i ∈ s, z i) := by
  induction s using Finset.cons_induction with
  | empty => exact subringInProof_10.ackMembership hy
  | cons i s m ih => rw [prod_cons, prod_cons]; exact (h i).mul hy ih
theorem subringInProof_10.sumEqZero_4 {ι : Type} [Fintype ι] {a b : ι → μ.M} (h : ∀ i, a i ∈ μ.O y ∧ subringInProof_10 μ y (b i) 0) : subringInProof_10 μ y (∑ i, a i * b i) 0 := by
  simpa using subringInProof_10.mprInProof hy (fun i => subringInProof_10.mul hy ⟨(h i).1, rfl⟩ (h i).2) univ
theorem subringMatrixMem (h : a ∈ μ.O y) (x : MatrixMvPolynomialCondition D.n ℂ) : μ.ξ x a ∈ μ.O y := ((μ.hom y hy).2.2.2 a h).2.1 x
theorem subringInProof_407 (x : MatrixMvPolynomialCondition D.n ℂ) (p : Fin K.N) : subringInProof_10 μ y (μ.ξ x (μ.v p)) ((K.A *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x) p) := by
  have mv : ∀ {ι κ : Type} [Fintype κ] {S : Matrix ι κ μ.M} {S' : Matrix ι κ ℂ} {u u'}, (∀ i j, subringInProof_10 μ y (S i j) (S' i j)) →
      (∀ j, subringInProof_10 μ y (u j) (u' j)) → ∀ i, subringInProof_10 μ y ((S *ᵥ u) i) ((S' *ᵥ u') i) := fun h h' i =>
    subringInProof_10.mprInProof hy (fun j => (h i j).mul hy (h' j)) univ
  have Z : ∀ i j, subringInProof_10 μ y (ad D.L μ.M (K.B.map (algebraMap ℂ μ.M) *ᵥ μ.v) i j) (ad D.L ℂ (D.co D.y₀ y) i j) := fun i j => by
    rw [← (K.bij.2 y hy).2.2, ad, ad, Matrix.sum_apply, Matrix.sum_apply]
    exact subringInProof_10.mprInProof hy (fun k => (mv (fun i j => subringInProof_10.const hy (K.B i j)) (μ.hom y hy).2.1 k).mul hy
      ((congrArg (subringInProof_10 μ y · _) (map_intCast (algebraMap ℂ μ.M) (D.L.c k i j))).mp (subringInProof_10.const hy _))) univ
  have ofRealIdentity := fun j => subringInProof_10.const (μ := μ) hy (x j)
  rw [congrFun (μ.nodeInProof x) p, Dt.e2, matrixMapNegEq, neg_sq, sub_eq_add_neg]
  simp only [add_mulVec, one_mulVec, neg_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
  exact mv (fun i j => subringInProof_10.const hy (K.A i j)) (fun j => ((ofRealIdentity j).add hy ((mv Z ofRealIdentity j).existsCharZeroIsAlgClosed hy)).add hy
    (subringInProof_10.mul hy (by simpa only [map_inv₀, map_ofNat] using subringInProof_10.const (μ := μ) hy 2⁻¹) (mv Z (mv Z ofRealIdentity) j))) p
end

theorem rowEqCoeff (w : List (Fin n)) (b : Fin n) (x : MatrixMvPolynomialCondition D.n ℂ) :
    c.row w b ⬝ᵥ (algebraMap ℂ μ.M ∘ x) = w.foldr (c.δ · ·) (μ.ξ x (c.t b)) := by
  induction w with
  | nil =>
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum]
    exact (sum_congr rfl fun k _ => by rw [map_smul, Derivation.smul_apply, Algebra.smul_def, mul_comm]; rfl).trans
      (sumMemSubmodule _ _ _).symm
  | cons i w ih =>
    rw [List.foldr_cons, ← ih, dotProduct, dotProduct, map_sum]
    exact sum_congr rfl fun k _ => by simp [LstSubgroupCondition.row, mul_comm]
variable {c}
theorem adjoinMembership_16 (r : c.CoeffEvalCondition y) (w : List (Fin n)) {a : μ.M} (h : a ∈ μ.O y) : w.foldr (c.δ · ·) a ∈ μ.O y := by
  induction w with
  | nil => exact h
  | cons i w ih => exact (r.2 i).2 _ ih
theorem monomialMemK (r : c.CoeffEvalCondition y) (w : List (Fin n)) (b : Fin n) (k : Fin D.n) : c.row w b k ∈ μ.O y :=
  adjoinMembership_16 r w (subringMatrixMem r.1 (r.2 b).1 _)
theorem subringFoldr (r : c.CoeffEvalCondition y) (w : List (Fin n)) (b : Fin n) (x : MatrixMvPolynomialCondition D.n ℂ) :
    subringInProof_10 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) ((μ.val y ∘ c.row w b) ⬝ᵥ x) :=
  rowEqCoeff c w b x ▸ subringInProof_10.mprInProof r.1 (fun k => subringInProof_10.mul r.1 ⟨monomialMemK r w b k, rfl⟩ (subringInProof_10.const r.1 (x k))) univ
theorem subringIff_32 (r : c.CoeffEvalCondition y) {k : ℕ} : c.ValuationNatAbsCondition y k x ↔ ∀ (w : List (Fin n)) b, w.length ≤ k →
    subringInProof_10 μ y (w.foldr (c.δ · ·) (μ.ξ x (c.t b))) 0 :=
  forall₃_congr fun w b _ => ⟨fun e => e ▸ subringFoldr r w b x, fun e => (subringFoldr r w b x).2.symm.trans e.2⟩

variable (ch : N.EqvSymCondition) (auImpl : N.SubfieldCountableCondition)
include ch auImpl
theorem iffLinearMapRange (hy : y ∈ D.X) : D.pm D.y₀ *ᵥ D.e2 (-D.co D.y₀ y) *ᵥ x = 0 ↔ D.pm y *ᵥ x = 0 := by
  have m := AutomorphicForms.P.chartMulIdentity ch auImpl hy
  have i := mul_nonsing_inv _ m.u
  have p := (((ch D).1 _ AutomorphicForms.P.mvPolynomialEqSum).2 y hy).1
  rw [← inv_eq_left_inv (MonodromyFramework.AlgImpl.mulEqOne_11 D.mem (p ▸ mulVecSmulMulVecSubEq D.mem _))]
  have k : ∀ u z, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D (AutomorphicForms.P.E D y *ᵥ u) z = MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D u ((AutomorphicForms.P.E D y)⁻¹ *ᵥ z) := fun u z => by
    conv_lhs => rw [← one_mulVec z, ← i, ← mulVec_mulVec, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulIdentity_136, MvPolynomialIsHomogeneousCondition.isKillingDistinct (AutomorphicForms.P.chartImpl ch auImpl hy).1.2 i]
    exact (toBilin'_apply' _ _ _).symm
  have nd : ∀ z, (∀ u, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D u z = 0) → z = 0 := fun z h => eq_zero_of_mulVec_eq_zero (detNeZero D.mem) (funext fun j =>
    (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (h _)))
  refine ⟨fun h => nd _ fun u => ?_, fun h => nd _ fun u => ?_⟩
  · rw [MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, ← mul_nonsing_inv_cancel_left _ (D.natDegreeNeEval_2 y) m.u, ← m.b, ← mulVec_mulVec, k, ← mulVec_mulVec,
      ← MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, h, map_zero]
  · rw [MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, ← k, mulVec_mulVec, ← m.a, ← mulVec_mulVec, ← MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, h, map_zero]
theorem valuationBound_4 (hy : y ∈ D.X) : (∀ a ∈ μ.O y, subringInProof_10 μ y (μ.ξ x a) 0) ↔ D.pm y *ᵥ x = 0 := by
  rw [← iffLinearMapRange ch auImpl hy, ← K.differentiableOnIdentity.2, ← mulVec_mulVec]
  refine ⟨fun h => by rw [funext fun p => (subringInProof_407 hy x p).2.symm.trans (h _ ((μ.hom y hy).2.1 p).1).2]; exact mulVec_zero _,
    fun h a m => ?_⟩
  have := K.op.2.2.2.1 (h.trans (mulVec_zero _).symm)
  rw [μ.ch]
  simpa only [mul_comm] using subringInProof_10.sumEqZero_4 hy fun p => ⟨subringMatrixMem hy m (K.Bᵀ p), (congrArg (subringInProof_10 μ y _) (congrFun this p)).mp (subringInProof_407 hy x p)⟩
theorem inlSubring (sp : SubmonoidCondition) (hy : y ∈ D.X) (h : ∀ z, D.ofRealIdentity_2 y *ᵥ z = -I • z → D.pm y *ᵥ D.e2 z *ᵥ x = 0) : CutOutInWeightContainsSpecial D x :=
  sp D x (.inl fun y' m => (iffLinearMapRange (D := AutomorphicForms.P.normLeC hy) ch auImpl ((AutomorphicForms.P.connectedComponentInEqCastGtEq hy).ge m)).1 (h _ (by
    change D.ofRealIdentity_2 y *ᵥ -D.co y y' = -I • -D.co y y'
    rw [← (((ch D).1 _ hy).2 y' m).1, mulVec_neg, smul_neg]; exact congrArg _ (mulVecSmulMulVecSubEq (yMemPts_2 hy) _))))

theorem supportMemIdeal (sp : SubmonoidCondition) : MvPolynomialSpanBoundCondition := fun D K μ n c => by
  have mulIdentity_5 : ∀ x y, D.ofRealIdentity_2 y *ᵥ x = 0 → D.pm y *ᵥ x = 0 := fun x y h => by simp [ofRealIdentity_9, h]
  have z : ∀ x, CutOutInWeightContainsSpecial D x → ∀ (w : List (Fin n)) a, w.foldr (c.δ · ·) (μ.ξ x a) = 0 := fun x h w a => by
    rw [μ.ch, sum_eq_zero fun p _ => mul_eq_zero_of_left (((μ.hom _ AutomorphicForms.P.mvPolynomialEqSum).2.2.2 _ (subringInProof_407 AutomorphicForms.P.mvPolynomialEqSum x p).1).2.2.2.2.1
      (eventually_mem_nhdsWithin.mono fun y hy => ((valuationBound_4 ch auImpl hy).2 (mulIdentity_5 x y (h y hy)) _ ((μ.hom y hy).2.1 p).1).2)) _]
    induction w with
    | nil => rfl
    | cons i w ih => rw [List.foldr_cons, ih, map_zero]
  refine ⟨fun x h w b => (rowEqCoeff c w b x).trans (z x h w _), fun y r => ?_⟩
  have hy := r.1
  have t := fun x b => subringMatrixMem hy (r.2 b).1 x
  have d := fun i => (r.2 i).2
  have ex : ∀ x, (∀ b, subringInProof_10 μ y (μ.ξ x (c.t b)) 0) → D.pm y *ᵥ x = 0 := fun x h => (valuationBound_4 ch auImpl hy).1 fun a m => by
    rw [c.ch]; simpa only [mul_comm] using subringInProof_10.sumEqZero_4 hy fun b => ⟨d b a m, h b⟩
  have colIdentity : ∀ x z b, μ.ξ (ad D.L ℂ z *ᵥ x) (c.t b) = ∑ i, c.δ i (μ.ξ z (c.t b)) * μ.ξ x (c.t i) +
      -∑ i, μ.ξ z (c.t i) * c.δ i (μ.ξ x (c.t b)) := fun x z b => by
    simp only [mul_comm (c.δ _ _), ← c.ch]
    linear_combination μ.colIdentity z x (c.t b)
  have s0 : ∀ x, c.ValuationNatAbsCondition y 1 x → D.pm y *ᵥ x = 0 ∧ ∀ z, D.pm y *ᵥ ad D.L ℂ z *ᵥ x = 0 := fun x h =>
    have h := (subringIff_32 r).1 h
    ⟨ex x fun b => h [] b zero_le_one, fun z => ex _ fun b => by
      simpa only [colIdentity, neg_zero, add_zero, List.foldr] using (subringInProof_10.sumEqZero_4 hy fun i => ⟨d i _ (t z b), h [] i zero_le_one⟩).add hy
        ((subringInProof_10.sumEqZero_4 hy fun i => ⟨t z i, h [i] b le_rfl⟩).existsCharZeroIsAlgClosed hy)⟩
  have k1Impl : ∀ x, (∀ b, subringInProof_10 μ y (μ.ξ x (c.t b)) 0 ∧ ∀ i, subringInProof_10 μ y (c.δ i (μ.ξ x (c.t b))) 0) → c.ValuationNatAbsCondition y 1 x := fun x h =>
    (subringIff_32 r).2 fun w b l => match w, l with
      | [], _ => (h b).1
      | [i], _ => (h b).2 i
  have one : ∀ x (s : ℂ), D.pm y *ᵥ x = 0 → (∀ z, D.pm y *ᵥ (ad D.L ℂ z *ᵥ x + s • z) = 0) → ∀ i b,
      subringInProof_10 μ y (c.δ i (μ.ξ x (c.t b)) + -(s • c.δ i (c.t b))) 0 := fun x s h h' i b => by
    rw [c.sp i (μ.ξ _ _), c.sp i (c.t b), smul_sum, ← sum_neg_distrib, ← sum_add_distrib]
    simp only [← mul_smul_comm, ← mul_neg, ← mul_add]
    refine subringInProof_10.sumEqZero_4 hy fun p => ⟨d i _ ((μ.hom y hy).2.1 p).1, ?_⟩
    have := ((valuationBound_4 ch auImpl hy).2 h _ (t (K.Bᵀ p) b)).add hy (((valuationBound_4 ch auImpl hy).2 (h' (K.Bᵀ p)) _ (r.2 b).1).existsCharZeroIsAlgClosed hy)
    rw [neg_zero, add_zero, map_add, map_smul, Derivation.add_apply, Derivation.smul_apply] at this
    exact (congrArg (subringInProof_10 μ y · 0) (by linear_combination μ.colIdentity (K.Bᵀ p) x (c.t b))).mpr this
  have cbImpl := expIdentity (yMemPts_2 hy)
  have mp : ∀ x, D.pm y *ᵥ D.natDegreeNeEval_2 y *ᵥ x = 0 := fun x => by
    rw [ofRealIdentity_9, addIdentityMulVecNegEq (yMemPts_2 hy), sub_eq_zero.2 (by rw [mulVec_smul, addIdentityMulVecNegEq (yMemPts_2 hy)]), smul_zero]
  have hEqZeroOfMulVecEqZeroIdentity : ∀ x z, D.pm y *ᵥ ad D.L ℂ z *ᵥ D.natDegreeNeEval_2 y *ᵥ x = 0 := fun x z => eq_zero_of_mulVec_eq_zero (detNeZero D.mem)
    (funext fun j => (single_one_dotProduct j _).symm.trans ((toBilin'_apply' _ _ _).symm.trans (by
      change MonodromyFramework.ExistsGtDetOneAddMulCommTheory.lamNeZero_2 D _ _ = 0
      rw [MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mapSmulMapSubEq, mulVecDotProductEq, map_neg, MonodromyFramework.ExistsGtDetOneAddMulCommTheory.mulIdentityOneMulVecEq, mulVec_mulVec, AutomorphicForms.P.differentiableOnIdentity hy (addIdentityMulVecNegEq (yMemPts_2 hy) x), zero_mulVec]
      simp)))
  refine ⟨fun x => ⟨⟨fun h => ex x fun b => (subringIff_32 r).1 h [] b le_rfl, fun h => (subringIff_32 r).2 fun w b l =>
    List.length_eq_zero_iff.1 (Nat.le_zero.1 l) ▸ (valuationBound_4 ch auImpl hy).2 h _ (r.2 b).1⟩, ⟨fun h => inlSubring ch auImpl sp hy fun u e => ?_,
      fun h w b l => ?_⟩, fun h => inlSubring ch auImpl sp hy fun u _ => ?_, fun h => (subringIff_32 r).2 fun w b _ =>
        (z x h w _).symm ▸ subringInProof_10.aevalIff hy⟩, fun i b => ?_⟩
  · obtain ⟨h0, h1⟩ := s0 x h
    have a0 : D.ofRealIdentity_2 y *ᵥ (x - D.natDegreeNeEval_2 y *ᵥ x) = 0 := by
      rw [ofRealIdentity_9, smul_eq_zero_iff_right (by simp), sub_eq_zero] at h0
      rw [mulVec_sub, addIdentityMulVecNegEq (yMemPts_2 hy), addIdentity_116, ← h0, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero, smul_neg, smul_smul, I_mul_I]
      simp
    have a1 : ad D.L ℂ u *ᵥ (x - D.natDegreeNeEval_2 y *ᵥ x) = 0 := by
      rw [← xIdentity_16 ((shift e _).trans (by rw [show ad D.L ℂ (comapIdentity y) *ᵥ _ = 0 from a0, mulVec_zero, zero_add])), mulVec_sub,
        mulVec_sub, h1, hEqZeroOfMulVecEqZeroIdentity, sub_zero]
    simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, mulIdentity_5 _ _ a0]
  · rw [← sub_add_cancel x (D.natDegreeNeEval_2 y *ᵥ x), dotProduct_add, ← (subringFoldr r w b _).2, z _ h, (subringInProof_10.aevalIff hy).2, zero_add]
    exact k1Impl _ (fun b => ⟨(valuationBound_4 ch auImpl hy).2 (mp x) _ (r.2 b).1, fun i => by
      simpa using one _ 0 (mp x) (fun z => by rw [zero_smul, add_zero, hEqZeroOfMulVecEqZeroIdentity]) i b⟩) w b l
  · obtain ⟨h0, h1⟩ := s0 x fun w b l => h w b (l.trans one_le_two)
    have h := (subringIff_32 r).1 h
    have h2 := (s0 _ (k1Impl (ad D.L ℂ u *ᵥ x) fun b => ⟨(valuationBound_4 ch auImpl hy).2 (h1 u) _ (r.2 b).1, fun j => by
      simp only [colIdentity, map_add, map_neg, map_sum, Derivation.leibniz, smul_eq_mul, sum_add_distrib,
        fun i => mul_comm (μ.ξ x (c.t i)), fun i => mul_comm (c.δ i (μ.ξ x (c.t b)))]
      simpa only [neg_zero, add_zero, List.foldr] using ((subringInProof_10.sumEqZero_4 hy fun i => ⟨d i _ (t u b), h [j] i one_le_two⟩).add hy
          (subringInProof_10.sumEqZero_4 hy fun i => ⟨d j _ (d i _ (t u b)), h [] i zero_le_two⟩)).add hy (((subringInProof_10.sumEqZero_4 hy fun i =>
            ⟨t u i, h [j, i] b le_rfl⟩).add hy (subringInProof_10.sumEqZero_4 hy fun i => ⟨d j _ (t u i), h [i] b one_le_two⟩)).existsCharZeroIsAlgClosed hy)⟩)).2 u
    simp only [Dt.e2, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, h0, h1, h2, smul_zero,
      add_zero]
  · have := (one (comapIdentity y) (-I) (mulIdentity_5 _ _ (funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (mulVecDotProductEq (comapIdentity y) (comapIdentity y)) k))) (fun z => by
      rw [mulVecDotProductEq, ofRealIdentity_9]
      simp only [Dt.ofRealIdentity_2, mulVec_add, mulVec_neg, mulVec_smul, cbImpl]
      match_scalars <;> ring_nf <;> simp) i b).add hy (subringInProof_10.smul hy (-I) (a := c.δ i (c.t b)) (z := if i = b then 1 else 0) (by
        rw [c.dt]; split_ifs; exacts [subringInProof_10.ackMembership hy, subringInProof_10.aevalIff hy]))
    rw [neg_add_cancel_right] at this
    exact (subringFoldr r [i] b _).2.symm.trans (this.2.trans (by split_ifs <;> simp))

end PureShimura.IntegralLieConnections.P
