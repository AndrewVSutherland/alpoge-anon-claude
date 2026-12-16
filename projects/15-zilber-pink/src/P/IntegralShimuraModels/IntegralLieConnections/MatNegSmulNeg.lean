import P.IntegralShimuraModels.IntegralLieConnections.DotMatrixMul
import P.IntegralShimuraModels.IntegralLieConnections.AndSelfMemNhdsWithin
import P.IntegralShimuraModels.IntegralAffineCharts.JacLie
import P.IntegralShimuraModels.IntegralLieConnections.MNePolynomial

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralLieConnections.P
open Matrix Finset Complex Filter Topology PureShimura.L
open GaloisActionOnPoints (HasDerivAtCondition)
open matrixInProof_3 (idealEqFinrank)
open GradedRingModels (AlgebraicNumbersImpl subgroupInProof SubgroupMatRangeMatData)
open MonodromyFramework.AlgImpl (yMemPts_2)
variable {D : Dt} {K : HasDerivAtCondition D} {μ : IdealMembershipIsOpenIsCompactData K} {n N : ℕ} {c : LstSubgroupCondition μ n} {y : MatrixMvPolynomialCondition D.n ℝ} {ι κ κ' : Type}
local notation "elimInProof_8" => algebraMap ℂ (IdealMembershipIsOpenIsCompactData.M μ)

variable (μ y) in
def SubringMatrixCondition_7 (S : Matrix ι κ μ.M) (S' : Matrix ι κ ℂ) : Prop := ∀ i j, subringInProof_10 μ y (S i j) (S' i j)
section
variable (hy : y ∈ D.X)
include hy
theorem SubringMatrixCondition_7.mul [Fintype κ] {S : Matrix ι κ μ.M} {S'} {T : Matrix κ κ' μ.M} {T'} (h : SubringMatrixCondition_7 μ y S S') (h' : SubringMatrixCondition_7 μ y T T') :
    SubringMatrixCondition_7 μ y (S * T) (S' * T') := fun i j => subringInProof_10.mprInProof hy (fun k => (h i k).mul hy (h' k j)) univ
theorem SubringMatrixCondition_7.const (S : Matrix ι κ ℂ) : SubringMatrixCondition_7 μ y (S.map elimInProof_8) S := fun i j => subringInProof_10.const hy (S i j)
theorem subringInProof_10.inlIdentity_2 [Fintype κ] {u v : κ → μ.M} {u' v'} (h : ∀ i, subringInProof_10 μ y (u i) (u' i)) (h' : ∀ i, subringInProof_10 μ y (v i) (v' i)) :
    subringInProof_10 μ y (u ⬝ᵥ v) (u' ⬝ᵥ v') := subringInProof_10.mprInProof hy (fun k => (h k).mul hy (h' k)) univ
theorem subringInProof_10.int (z : ℤ) : subringInProof_10 μ y z z := (congrArg (subringInProof_10 μ y · _) (map_intCast elimInProof_8 z)).mp (subringInProof_10.const hy _)
theorem SubringMatrixCondition_7.det {S : FlipCondition N μ.M} {S'} (h : SubringMatrixCondition_7 μ y S S') : subringInProof_10 μ y S.det S'.det := by
  rw [det_apply', det_apply']
  exact subringInProof_10.mprInProof hy (fun σ => (subringInProof_10.int hy _).mul hy (subringInProof_10.inlMemInr hy (fun i => h _ _) univ)) univ
theorem SubringMatrixCondition_7.continuousInProof_2 {s : Fin N → FlipCondition N μ.M} {s'} (h : ∀ i, SubringMatrixCondition_7 μ y (s i) (s' i)) {u u'} (h' : ∀ i, subringInProof_10 μ y (u i) (u' i)) :
    SubringMatrixCondition_7 μ y (continuousInProof_2 s u) (continuousInProof_2 s' u') := fun i j => by
  rw [IntegralLieConnections.continuousInProof_2, IntegralLieConnections.continuousInProof_2, Matrix.sum_apply, Matrix.sum_apply]
  exact subringInProof_10.mprInProof hy (fun k => (h' k).mul hy (h k i j)) univ
theorem SubringMatrixCondition_7.ackMembership : SubringMatrixCondition_7 μ y (1 : FlipCondition N μ.M) 1 := (congrArg (SubringMatrixCondition_7 μ y · 1) (Matrix.map_one _ (map_zero elimInProof_8) (map_one elimInProof_8))).mp (.const hy 1)
theorem SubringMatrixCondition_7.fderivIdentity {S : FlipCondition N μ.M} {S'} (h : SubringMatrixCondition_7 μ y S S') (d : S'.det ≠ 0) : IsUnit S.det ∧ SubringMatrixCondition_7 μ y S⁻¹ S'⁻¹ := by
  have e := h.det hy
  have u : IsUnit S.det := Ne.isUnit fun z => d (e.2.symm.trans (z ▸ (subringInProof_10.aevalIff hy).2))
  have m := inv_mem' (μ.O y).toSubring (mul_nonsing_inv S u) (fun i j => (h i j).1)
    (((μ.hom y hy).2.2.2 _ e.1).1 (e.2.trans_ne d))
  have := h.mul hy (T' := S⁻¹.map (μ.val y)) fun i j => ⟨m i j, rfl⟩
  rw [mul_nonsing_inv S u] at this
  rw [inv_eq_right_inv (Matrix.ext fun i j => (this i j).2.symm.trans (SubringMatrixCondition_7.ackMembership hy i j).2)]
  exact ⟨u, fun i j => ⟨m i j, rfl⟩⟩
theorem fEqG_4 {a a' : μ.M} (h : ∀ᶠ x in 𝓝[D.X] y, ∃ z, subringInProof_10 μ x a z ∧ subringInProof_10 μ x a' z) : a = a' := by
  have e : ∀ᶠ x in 𝓝[D.X] y, subringInProof_10 μ x (a + -a') 0 := (h.and self_mem_nhdsWithin).mono fun x ⟨⟨z, p, q⟩, m⟩ =>
    add_neg_cancel z ▸ p.add m (q.existsCharZeroIsAlgClosed m)
  exact add_neg_eq_zero.1 (((μ.hom y hy).2.2.2 _ (e.self_of_nhdsWithin hy).1).2.2.2.2.1 (e.mono fun x p => p.2))
theorem eventuallyAllSubringMem [Finite ι] {a : ι → μ.M} (h : ∀ i, a i ∈ μ.O y) : ∀ᶠ x in 𝓝[D.X] y, ∀ i, a i ∈ μ.O x :=
  eventually_all.2 fun i => ((μ.hom y hy).2.2.2 _ (h i)).2.2.1
theorem auxData : ∃ S : FlipCondition D.n μ.M, ∀ x ∈ D.X, SubringMatrixCondition_7 μ x S (AutomorphicForms.P.E D x) := by
  refine ⟨1 + ad D.L μ.M (K.B.map elimInProof_8 *ᵥ μ.v) + elimInProof_8 2⁻¹ • (ad D.L μ.M (K.B.map elimInProof_8 *ᵥ μ.v) * ad D.L μ.M (K.B.map elimInProof_8 *ᵥ μ.v)),
    fun x m i j => ?_⟩
  have Z : SubringMatrixCondition_7 μ x (ad D.L μ.M (K.B.map elimInProof_8 *ᵥ μ.v)) (ad D.L ℂ (K.B *ᵥ K.cd x)) :=
    SubringMatrixCondition_7.continuousInProof_2 m (fun k i j => subringInProof_10.int m _) fun k => subringInProof_10.inlIdentity_2 m (SubringMatrixCondition_7.const m K.B k) (μ.hom x m).2.1
  rw [AutomorphicForms.P.E, ← (K.bij.2 x m).2.2, Dt.e2, sq]
  exact ((SubringMatrixCondition_7.ackMembership m i j).add m (Z i j)).add m ((subringInProof_10.const m _).mul m (Z.mul m Z i j))
end
theorem valueEqZero_99 [Fintype ι] (a : ι → μ.M) : ∃ y ∈ D.X, ∀ i, a i ∈ μ.O y := by
  choose b b1Impl b2Impl b3Impl using fun i => (μ.hom _ AutomorphicForms.P.mvPolynomialEqSum).2.2.1 (a i)
  obtain ⟨x, p, m, q, r⟩ := ((not_eventually.1 (mt ((μ.hom _ AutomorphicForms.P.mvPolynomialEqSum).2.2.2 _ (prod_mem fun i (_ : i ∈ univ) => b1Impl i)).2.2.2.2.1
    (prod_ne_zero_iff.2 fun i _ => b2Impl i))).and_eventually (.and self_mem_nhdsWithin
      ((eventuallyAllSubringMem AutomorphicForms.P.mvPolynomialEqSum b1Impl).and (eventuallyAllSubringMem AutomorphicForms.P.mvPolynomialEqSum b3Impl)))).exists
  refine ⟨x, m, fun i => inv_mul_cancel_left₀ (b2Impl i) (a i) ▸ mul_mem (((μ.hom x m).2.2.2 _ (q i)).1 fun z => p ?_) (r i)⟩
  exact (subringInProof_10.inlMemInr m (fun i => ⟨q i, rfl⟩) univ).2.trans (prod_eq_zero (mem_univ i) z)
theorem aIdentity_109 {a a' : μ.M} (h : ∀ y ∈ D.X, a ∈ μ.O y → subringInProof_10 μ y a' (μ.val y a)) : a = a' :=
  let ⟨y, m, p⟩ := valueEqZero_99 fun _ : Unit => a
  fEqG_4 m (((eventuallyAllSubringMem m p).and self_mem_nhdsWithin).mono fun x q => ⟨_, ⟨q.1 (), rfl⟩, h x q.2 (q.1 ())⟩)
theorem aIdentityIsUnitEq {α : FlipCondition D.n ℚ} {π π' : μ.M ≃ₐ[ℂ] μ.M} (p : μ.SubalgebraAbsoluteValueCondition α π) (p' : μ.SubalgebraAbsoluteValueCondition α π') (a : μ.M) : π a = π' a :=
  aIdentity_109 fun y m o => have o' := ((p' a).2 y m).1.2 (((p a).2 y m).1.1 o)
    ⟨o', (((p' a).2 y m).2 o').trans (((p a).2 y m).2 o).symm⟩
theorem rowIdentity_5 {α : FlipCondition D.n ℚ} {π : μ.M ≃ₐ[ℂ] μ.M} (u : IsUnit (idealEqFinrank α).det) (p : μ.SubalgebraAbsoluteValueCondition α π) (h : ∀ b, π (c.t b) = c.t b)
    (w : List (Fin n)) (b : Fin n) : (π ∘ c.row w b) ᵥ* (idealEqFinrank α).map elimInProof_8 = c.row w b := by
  have e : (pull c u p).δ = c.δ := funext fun j => Derivation.ext fun a => by
    rw [sumIdentity_47 c]
    simp [fun i => (congrArg ((pull c u p).δ j) (h i)).symm.trans ((pull c u p).dt j i)]
  rw [← pullEqRow c u p]
  exact funext fun k => by rw [LstSubgroupCondition.row, e]; exact congrArg (fun z => w.foldr _ (μ.ξ _ z)) (h b)
theorem rowIdentity_3 {A : Type} [CommRing A] {P : RangeIsAlgClosedCondition A N n} {φ : A →+* μ.M} {𝓔} (h : Real c P φ 𝓔) (w : List (Fin n)) (b : Fin n) :
    (φ ∘ P.supportMemIdeal w b) ᵥ* 𝓔 = c.row w b := by
  induction w with
  | nil => exact (h.co b).2.2.1
  | cons i w ih =>
    refine Eq.trans ?_ ((addIdentity_342 ((c.δ i).restrictScalars ℤ) _ 𝓔).symm.trans (congrArg (c.δ i ∘ ·) ih))
    rw [show 𝓔.map ((c.δ i).restrictScalars ℤ) = _ from (h.co i).2.2.2, ← vecMul_vecMul, ← add_vecMul]
    exact congrArg (· ᵥ* 𝓔) (funext fun k => (map_add φ _ _).trans (congrArg₂ _ ((h.co i).2.1 _) (φ.map_vecMul _ _ k)))
theorem mulEqOne_19 {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) F, E * X = 1 := by
  obtain ⟨g, e⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.trans (Module.finrank_fin_fun F).symm))
  exact ⟨LinearMap.toMatrix' g, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, one_mulVec]; exact LinearMap.congr_fun e x⟩
theorem rankEqN {F : Type} [Field F] {m : ℕ} {E : Matrix (Fin N) (Fin m) F} {X : Matrix (Fin m) (Fin N) F} (h : E * X = 1) : E.rank = N :=
  le_antisymm (rank_le_height E) ((show N = (E * X).rank by rw [h, rank_one, Fintype.card_fin]).trans_le (rank_mul_le_left _ _))

theorem hptImpl (auImpl : PureShimura.N.SubfieldCountableCondition) (jt : MvPolynomialSpanBoundCondition) (r : c.CoeffEvalCondition y) {z : MatrixMvPolynomialCondition D.n ℂ} (h0 : ∀ b, (μ.val y ∘ c.row [] b) ⬝ᵥ z = 0)
    (h1 : ∀ i b, (μ.val y ∘ c.row [i] b) ⬝ᵥ z = if i = b then -1 else 0) : ∃ p, D.ofRealIdentity_2 y *ᵥ p = I • p ∧ ad D.L ℂ (-p) ^ 3 = 0 ∧
      PureShimura.N.IsUnitCondition D (D.e2 (-p)) ∧ D.e2 (-p) *ᵥ (-I • comapIdentity y) = -I • comapIdentity y + p ∧ CutOutInWeightContainsSpecial D (z - (-I • comapIdentity y + p)) := by
  obtain ⟨k, v⟩ := (jt D K μ n c).2 y r
  have e := MonodromyFramework.AlgImpl.addIdentityMulVecNegEq (yMemPts_2 r.1) (z - -I • comapIdentity y)
  have y0Impl : D.ofRealIdentity_2 y *ᵥ comapIdentity y = 0 := funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (mulVecDotProductEq (comapIdentity y) (comapIdentity y)) k)
  have q := (k (z - -I • comapIdentity y)).2.1.1 fun w b l => match w, l with
    | [], _ => by
      rw [dotProduct_sub, h0, dotProduct_smul, (k _).1.2 (by simp [MonodromyFramework.AlgImpl.ofRealIdentity_9, y0Impl]) [] b le_rfl, smul_zero, sub_zero]
    | [i], _ => by rw [dotProduct_sub, h1, dotProduct_smul, v]; split_ifs <;> simp
  generalize D.natDegreeNeEval_2 y *ᵥ (z - -I • comapIdentity y) = p at e q
  have e' : D.ofRealIdentity_2 y *ᵥ -p = I • -p := by rw [mulVec_neg, e, smul_neg]
  have c3Impl : ad D.L ℂ (-p) ^ 3 = 0 := ext_iff_mulVec.2 fun x => by
    rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, zero_mulVec]
    exact MonodromyFramework.AlgImpl.submoduleExpSym (E := (D.ofRealIdentity_2 y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (MonodromyFramework.AlgImpl.expIdentity (yMemPts_2 r.1)) (MonodromyFramework.AlgImpl.shift e') x
  have a : ad D.L ℂ (-p) *ᵥ (-I • comapIdentity y) = p := by
    rw [mulVec_smul, mulVecDotProductEq, show ad D.L ℂ (comapIdentity y) *ᵥ -p = _ from e', neg_smul_neg, smul_smul, I_mul_I, neg_smul_neg, one_smul]
  refine ⟨p, e, c3Impl, (auImpl D).1 _ c3Impl, ?_, by rwa [← sub_sub]⟩
  rw [Dt.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, a, matrixMapNegEq, neg_mulVec,
    show ad D.L ℂ p *ᵥ p = 0 from funext fun k => CharZero.eq_neg_self_iff.1 (congrFun (mulVecDotProductEq p p) k), neg_zero, smul_zero,
    add_zero]

variable {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ψ : T.F →+* μ.M} (prodEqZero : FrameCastCondition μ o m ψ) {x : T.X}
theorem injectiveInProof_4 : Function.Injective T.ι := IsFractionRing.injective _ _
theorem isFractionRingRingEquivOfRingEquivEq (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem matrixAlgebraMap (c : AlgebraicNumbersImpl) : T.matrixInProof_16 0 (algebraMap AlgebraicNumbersImpl T.R c) := fun s x => by simp
theorem fMembership_2 (i : m.κ) : m.z i ∈ T.aevalEqU m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem isUnitMat (g : T.G) : IsUnit (idealEqFinrank (o.mat g)).det := isUnit_det_of_right_inverse (B := idealEqFinrank (o.mat g⁻¹))
  ((Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one]; simp))
theorem subEqZeroMatrixMembershipEq {g : T.G} {π} (p : PbImpl g π) (h : g ∈ m.Γ) {a z} (v : Val m.Γ x a z) : π a = a := by
  obtain ⟨j, f, f1, f', f2, -, -, z0, e, -⟩ := v
  have := congrArg (T.ext (T.ρ g⁻¹).toRingEquiv) e
  rw [map_mul, isFractionRingRingEquivOfRingEquivEq, isFractionRingRingEquivOfRingEquivEq, ← p] at this
  exact T.φ.injective (mul_right_cancel₀ ((map_ne_zero_iff _ injectiveInProof_4).2 fun z => z0 (by rw [z, map_zero]))
    (((congrArg (fun s => _ * T.ι s) (f2 _ (inv_mem h)).symm).trans this).trans ((congrArg _ (f1 _ (inv_mem h))).trans e.symm)))
theorem existsVal_2 (a : subalgebraInProof_5 m n) (h : a.subalgebraInProof x) (b : Fin n) : ∃ z, Val m.Γ x (a.t b) z :=
  have z0 := left_ne_zero_of_mul ((map_mul _ _ _).symm.trans_ne h)
  ⟨_, 1, _, fMembership_2 _, _, fMembership_2 _, m.z1Impl _, m.z1Impl _, z0, by
    rw [(a.ht b).1, div_mul_cancel₀ _ ((map_ne_zero_iff _ injectiveInProof_4).2 fun z => z0 (by rw [z, map_zero]))], div_mul_cancel₀ _ z0⟩
include prodEqZero
theorem pullSubringEq (va : FiniteDimensionalFinrankCondition_2) {g : T.G} (h : g ∈ m.Γ) {π} (p : μ.SubalgebraAbsoluteValueCondition (o.mat g) π) {a z} (v : Val m.Γ x a z) : π (ψ a) = ψ a := by
  obtain ⟨π₀, q, -⟩ := (va T).2.1 g
  obtain ⟨π', p1, p2⟩ := prodEqZero.pull g π₀ q
  rw [aIdentityIsUnitEq p p1, ← p2, subEqZeroMatrixMembershipEq q h v]
variable {L : Subring T.F} (hL : ∀ f, f ∈ L ↔ ∃ z, Val m.Γ x f z)
include hL
theorem fMembership_12 (f : L) : ψ f ∈ μ.O (o.pr x) := let ⟨_, h⟩ := (hL _).1 f.2; ((prodEqZero.val _ _ _).1 (valInProof_2 h)).1
theorem mulEqOne_42 (va : FiniteDimensionalFinrankCondition_2) (f : L) (h : μ.val (o.pr x) (ψ f) ≠ 0) : f.1⁻¹ ∈ L := by
  obtain ⟨L', ε, a, b⟩ := (va T).1 m.Γ x
  obtain ⟨z, v⟩ := (hL _).1 f.2
  obtain ⟨p, e⟩ := (a _ _).1 v
  exact (hL _).2 ⟨_, (a _ _).2 ⟨b ⟨_, p⟩ (e.trans_ne (((prodEqZero.val _ _ _).1 (valInProof_2 v)).2 ▸ h)), rfl⟩⟩
theorem powerSeriesExpand [Fintype κ] (a : κ → μ.M) (h : ∀ j, a j ∈ μ.O (o.pr x) ∧ ∀ γ ∈ m.Γ, ∀ π, μ.SubalgebraAbsoluteValueCondition (o.mat γ) π → π (a j) = a j) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (g : Fin k → L) (f : Fin k → κ → L), LinearIndependent AlgebraicNumbersImpl z ∧
      (∃ i, μ.val (o.pr x) (ψ (g i)) ≠ 0) ∧ ∀ j, a j * ∑ i, z i • ψ (g i) = ∑ i, z i • ψ (f i j) := by
  classical
  have hy : o.pr x ∈ D.X := o.im.1.le ⟨x, rfl⟩
  have eSImpl : Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) = (Algebra.adjoin ℂ (L.map ψ : Set μ.M)).toSubmodule := by
    rw [Algebra.adjoin_eq_span, ← Set.ext hL]
    exact congrArg (fun s : Submonoid μ.M => Submodule.span ℂ (s : Set μ.M)) (Submonoid.closure_eq (L.map ψ).toSubmonoid).symm
  choose g g1 g2 continuousLinearMapInProof using fun j => prodEqZero.inv x (a j) (h j).1 (h j).2
  have go : ∀ j, g j ∈ μ.O (o.pr x) := fun j => (Submodule.span_le (p := (μ.O _).toSubmodule)).2
    (by rintro _ ⟨f, p, rfl⟩; exact fMembership_12 prodEqZero hL ⟨f, (hL f).2 p⟩) (g1 j)
  have s : ∀ j : Option κ, j.elim 1 a * ∏ i, g i ∈ Submodule.span ℂ (ψ '' {f | ∃ z, Val m.Γ x f z}) := fun j => by
    rw [eSImpl] at g1 continuousLinearMapInProof ⊢
    cases j with
    | none => exact Subalgebra.mul_mem _ (one_mem _) (Subalgebra.prod_mem _ fun i _ => g1 i)
    | some j =>
      rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc]
      exact Subalgebra.mul_mem _ (continuousLinearMapInProof j) (Subalgebra.prod_mem _ fun i _ => g1 i)
  choose r cf v e using fun j => Submodule.mem_span_set'.1 (s j)
  choose f f1 f2 using fun j l => (v j l).2
  have coeffEqSupport : ∀ q : AlgebraicNumbersImpl, ∃ f : L, ψ f = elimInProof_8 q := fun q => by
    obtain ⟨f, p⟩ := (T.rangeIff _).2 ⟨0, algebraMap AlgebraicNumbersImpl _ q, algebraMap AlgebraicNumbersImpl _ 1, matrixAlgebraMap _, matrixAlgebraMap _, rfl⟩
    have : ∀ x, Val m.Γ x f q := fun x => ⟨0, _, fun g _ => (T.ρ g).commutes q, _, fun g _ => (T.ρ g).commutes 1, matrixAlgebraMap _,
      matrixAlgebraMap _, by simp, by simp [p], by simp⟩
    refine ⟨⟨f, (hL f).2 ⟨_, this x⟩⟩, (aIdentity_109 fun y p _ => ?_).symm⟩
    obtain ⟨x, rfl⟩ := o.im.1.ge p
    exact (subringInProof_10.const (μ := μ) p _).2.symm ▸ (prodEqZero.val _ _ _).1 (valInProof_2 (this x))
  choose u hu using coeffEqSupport
  let W := Submodule.span AlgebraicNumbersImpl (Set.range fun p : Σ j, Fin (r j) => cf p.1 p.2)
  have : Module.Finite AlgebraicNumbersImpl W := .span_of_finite _ (Set.finite_range _)
  let β := Module.finBasis AlgebraicNumbersImpl W
  have q : ∀ j, j.elim 1 a * ∏ i, g i = ∑ i, (β i).1 • ψ (∑ l, u (β.repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩ i) *
      ⟨f j l, (hL _).2 (f1 j l)⟩ : L) := fun j => by
    simp only [← e, AddSubmonoidClass.coe_finset_sum, Subring.coe_mul, map_sum, map_mul, hu, f2, smul_sum, ← Algebra.smul_def,
      smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [← sum_smul]
    refine congrArg (· • _) ((congrArg Subtype.val (β.sum_repr ⟨cf j l, Submodule.subset_span ⟨⟨j, l⟩, rfl⟩⟩)).symm.trans ?_)
    rw [AddSubmonoidClass.coe_finset_sum]
    exact sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨_, _, _, fun i j => _, β.linearIndependent.map' W.subtype W.ker_subtype, not_forall.1 fun z => ?_,
    fun j => (congrArg _ ((q none).symm.trans (one_mul _))).trans (q (some j))⟩
  refine prod_ne_zero_iff.2 (fun i _ => g2 i) ((subringInProof_10.inlMemInr hy (fun i => ⟨go i, rfl⟩) univ).2.symm.trans ?_)
  rw [← one_mul (∏ i, g i), show 1 * ∏ i, g i = _ from q none]
  simpa using (subringInProof_10.mprInProof hy (fun i => subringInProof_10.smul hy (β i).1 ⟨fMembership_12 prodEqZero hL _, z i⟩) univ).2

end PureShimura.IntegralLieConnections.P
