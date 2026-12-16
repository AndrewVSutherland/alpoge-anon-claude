import P.SpecialClosureComplexity.AuxiliaryModularForms.SmulLeftAddLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.L PureShimura.SpecialClosureComplexity PureShimura.E.TraceCompCommExtIffMulVecTheory PureShimura.Top.U Module PureShimura.AdelicGaloisAction
open PureShimura.E.IsRegularIsAdicCompleteCondition hiding algebraMapIdentity_2 mapMatrixIdentity
open scoped PureShimura.E.IsRegularIsAdicCompleteCondition
open E (snocLast DualCondition subringInProof_13 canonicalHeights_3 subfieldInProof_2)
open W (PrimeMatrixCondition aevalIff_2)
variable {n m r : ℕ} {L : LieLattice n} {D₀ D : Dt} {ι : submoduleInProof_31 D₀ D} {K : Type} [Field K]
variable (L K) in
def isHomogeneousMemAlgebraMap : Subalgebra K (FlipCondition n K) := Subalgebra.centralizer K (prodGt L K)
theorem coefficientNormIffAddSubgroup {g : FlipCondition n K} : g ∈ isHomogeneousMemAlgebraMap L K ↔ ∀ X ∈ prodGt L K, g * X = X * g :=
  (Subalgebra.mem_centralizer_iff K).trans (forall₂_congr fun _ _ => eq_comm)
theorem mulOneMulAssocMem (x : MatrixMvPolynomialCondition n K) : ad L K x ∈ isHomogeneousMemAlgebraMap L K := coefficientNormIffAddSubgroup.2 fun _ c => (mvPolynomialIff_2.1 c x).symm
theorem addSubgroupMembership_8 {g g' : FlipCondition n K} (h : g ∈ isHomogeneousMemAlgebraMap L K) (i : g * g' = 1) : g' ∈ isHomogeneousMemAlgebraMap L K := coefficientNormIffAddSubgroup.2 fun X c => by
  rw [← mul_one (g' * X), ← i, ← mul_assoc, mul_assoc g', ← coefficientNormIffAddSubgroup.1 h X c, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]
variable [CharZero K]
theorem commuteMatrixMem {K' : Type} [Field K'] [CharZero K'] (f : K →+* K') {g : FlipCondition n K} (h : g ∈ isHomogeneousMemAlgebraMap L K) : g.map f ∈ isHomogeneousMemAlgebraMap L K' :=
  coefficientNormIffAddSubgroup.2 fun _ => commuteInProof_22 fun ω w => by rw [← mvPolynomialIdentity_44 f, ← Matrix.map_mul, ← Matrix.map_mul, coefficientNormIffAddSubgroup.1 h _ (mvPolynomialMemProdGt w)]
theorem mvPolynomialMembership_21 {g : FlipCondition n ℚ} (h : g ∈ isHomogeneousMemAlgebraMap L ℚ) : mvPolynomialInProof_5 K g ∈ isHomogeneousMemAlgebraMap L K := commuteMatrixMem (Rat.castHom K) h
theorem evalIff_10 {l : ℕ} [Fact l.Prime] {g : FlipCondition D.n ℚ_[l]} : ProjectiveVarietiesCondition_3 D g ↔ g ∈ isHomogeneousMemAlgebraMap D.L ℚ_[l] :=
  ⟨fun h => coefficientNormIffAddSubgroup.2 fun _ => commuteInProof_22 fun ω w => h ω (mvPolynomialIff_2.1 w), fun h _ w => coefficientNormIffAddSubgroup.1 h _ (mvPolynomialMemProdGt (mvPolynomialIff_2.2 w))⟩
theorem mulIff_10 {g : FlipCondition D.n ℚ} : g ∈ isHomogeneousMemAlgebraMap D.L ℚ ↔ ∀ ω ∈ W.TrdegOverCondition_2 D, g * ω = ω * g := coefficientNormIffAddSubgroup.trans (forall_congr' fun _ => mvPolynomialIff_2.imp .rfl)
theorem xEqZero_9 {J} (p : J ∈ pts L) {v : MatrixMvPolynomialCondition n K} (h : ∀ i, Pi.single i 1 ⬝ᵥ isKillingDistinct L K *ᵥ v = 0) : v = 0 :=
  eq_zero_of_mulVec_eq_zero (detNeZero p) (funext fun i => by simpa using h i)
variable (ι K) in
def evalFderiv : PrimrecConstCondition D₀.n D.n K := (isKillingDistinct D₀.L K)⁻¹ * (mvPolynomialInProof_5 K ι)ᵀ * isKillingDistinct D.L K
theorem evalFderivEqMvPolynomial (a v) : a ⬝ᵥ isKillingDistinct D₀.L K *ᵥ evalFderiv ι K *ᵥ v = (mvPolynomialInProof_5 K ι *ᵥ a) ⬝ᵥ isKillingDistinct D.L K *ᵥ v := by
  rw [evalFderiv, mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ (detNeZero D₀.mem).isUnit, Matrix.one_mul,
    ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
theorem evalFderivMemProdGt (h : Top.U.SubalgebraMatrixCondition_2 D₀.L D.L ι) {ω} (c : ω ∈ prodGt D.L K) : evalFderiv ι K * ω * mvPolynomialInProof_5 K ι ∈ prodGt D₀.L K :=
  mvPolynomialIff_2.2 fun x => ext_iff_mulVec.2 fun b => sub_eq_zero.1 (xEqZero_9 D₀.mem fun i => by
    simp only [← mulVec_mulVec]
    rw [mulVec_sub, dotProduct_sub, evalFderivEqMvPolynomial, (h.ofRealIdentity_3 K).colIdentity, polynomialIdentity_9 c, ← neg_neg (_ ⬝ᵥ _ *ᵥ ad D₀.L K x *ᵥ _), ← vecMulTransposeDotProductMulVecEq, evalFderivEqMvPolynomial,
      (h.ofRealIdentity_3 K).colIdentity, vecMulTransposeDotProductMulVecEq, neg_neg, sub_self])
structure submoduleZModEqCol (ι : submoduleInProof_31 D₀ D) where
  m : Fin D.n → ℕ
  O : ∀ j, Fin (m j) → FlipCondition D.n ℤ
  x : ∀ j, Fin (m j) → MatrixMvPolynomialCondition D₀.n ℤ
  J : PrimrecConstCondition D.n D₀.n ℤ
  j : AdelicGaloisAction.isAlgebraicIff J = ι
  o : ∀ j k, AdelicGaloisAction.isAlgebraicIff (O j k) ∈ prodGt D.L ℚ
  one : ∀ j, ∑ k, (O j k * J) *ᵥ x j k = Pi.single j 1
  varLocalHeight : Top.U.SubalgebraMatrixCondition_2 D₀.L D.L ι
theorem subgroupZModMemProdGt {z : FlipCondition D.n ℤ} (h : E.TrdegOverCondition_2 D ⊤ z) : AdelicGaloisAction.isAlgebraicIff z ∈ prodGt D.L ℚ := mvPolynomialIff_2.2 fun y => by
  have e : ∀ i, AdelicGaloisAction.isAlgebraicIff z * matrixInProof_14 D.L ℚ (Pi.single i 1) = matrixInProof_14 D.L ℚ (Pi.single i 1) * AdelicGaloisAction.isAlgebraicIff z := fun i => by
    have := congrArg (·.map (Int.castRingHom ℚ)) (ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans
      (((h (Pi.single i 1) trivial).2 b trivial).trans (mulVec_mulVec _ _ _)))
    simp only [Matrix.map_mul, algebraMapIdentity_2] at this
    rwa [show Int.castRingHom ℚ ∘ _ = _ from singleIdentity_25 i] at this
  rw [matrixIdentity_13, pi_eq_sum_univ' y]
  simp only [map_sum, map_smul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, e]
theorem submoduleMemSpanSet {X : ℕ} (b : PrimeMatrixCondition D₀ D ι 1 X)
    (h : ∀ a, zeroLocusGt a ∈ Submodule.span ℤ {v | ∃ z x, E.TrdegOverCondition_2 D ⊤ z ∧ v = SubgroupZModCondition.isAlgebraicIff z *ᵥ ι *ᵥ zeroLocusGt x}) : Nonempty (submoduleZModEqCol ι) := by
  choose m f g e using fun j => Submodule.mem_span_set'.1 (h (Pi.single j 1))
  choose z x c q using fun j k => (g j k).2
  obtain ⟨d, d0, d1, d2⟩ := b.1
  have hj : AdelicGaloisAction.isAlgebraicIff (ι.map Rat.num) = ι := Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.dvd_one.1 (d1.antisymm d0 ▸ d2 i j))
  refine ⟨⟨m, z, fun j k => f j k • x j k, _, hj, fun j k => subgroupZModMemProdGt (c j k), fun j => injectiveMatrix (Eq.trans ?_ (e j)), b.2.2.1⟩⟩
  refine (map_sum ((Int.castAddHom ℚ).compLeft _) _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rw [mulVec_smul, map_zsmul, q, ← mulVec_mulVec]
  exact congrArg _ ((castInProof _ _).trans (congrArg _ ((castInProof _ _).trans (congrArg (· *ᵥ _) hj))))
namespace submoduleZModEqCol
variable (t : submoduleZModEqCol ι)
def ex (R : Type) [CommRing R] : FlipCondition D₀.n R →ₗ[R] FlipCondition D.n R where
  toFun g := Matrix.of fun i j => (∑ k, (t.O j k * t.J).map (Int.castRingHom R) *ᵥ g *ᵥ (Int.castRingHom R ∘ t.x j k)) i
  map_add' g g' := Matrix.ext fun i j => by simp only [of_apply, add_mulVec, mulVec_add, Finset.sum_add_distrib, Pi.add_apply,
    Matrix.add_apply]
  map_smul' c g := Matrix.ext fun i j => by
    simp only [of_apply, smul_mulVec, mulVec_smul, ← Finset.smul_sum, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
theorem expIdentity_6 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : FlipCondition D₀.n R) : (t.ex R g).map f = t.ex R' (g.map f) :=
  Matrix.ext fun i j => by simp [ex, mulVec, dotProduct, mul_apply]
theorem rangeLePow {l : ℕ} [Fact l.Prime] (g : FlipCondition D₀.n ℚ_[l]) : ‖t.ex _ g‖ ≤ ‖g‖ := (normLeHouse (norm_nonneg g)).2 fun i j => by
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, Finset.sum_apply, mulVec, dotProduct, Finset.mul_sum]
  iterate 3 refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg g) fun _ _ => ?_
  exact (nlImpl (IsUltrametricDist.norm_intCast_le_one _ _) _).trans ((finrankEqProd (IsUltrametricDist.norm_intCast_le_one _ _) _).trans
    ((normLeHouse (norm_nonneg g)).1 le_rfl _ _))
theorem scalarColumnImage (g : FlipCondition D₀.n K) (j) : t.ex K g *ᵥ Pi.single j 1 =
    ∑ k, mvPolynomialInProof_5 K (AdelicGaloisAction.isAlgebraicIff (t.O j k)) *ᵥ mvPolynomialInProof_5 K ι *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) := by
  rw [mulVec_single_one]
  show ∑ k, (t.O j k * t.J).map (Int.castRingHom K) *ᵥ g *ᵥ (Int.castRingHom K ∘ t.x j k) = _
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.map_mul, ← mulVec_mulVec, ← congrArg (mvPolynomialInProof_5 K) t.j]
  have q : ∀ {a b : ℕ} (A : PrimrecConstCondition a b ℤ), mvPolynomialInProof_5 K (AdelicGaloisAction.isAlgebraicIff A) = A.map (Int.castRingHom K) := fun A => Matrix.ext fun _ _ => Rat.cast_intCast _
  rw [q, q]
theorem xEqN : t.ex K 1 = 1 := Matrix.ext fun i j => by
  have := congrArg (Int.castRingHom K) (congrFun (t.one j) i)
  simp only [ex, LinearMap.coe_mk, AddHom.coe_mk, of_apply, one_mulVec, ← mapMatrixIdentity, Finset.sum_apply, Function.comp_apply, map_sum] at this ⊢
  rw [this, one_apply, Pi.single_apply, apply_ite (Int.castRingHom K), map_one, map_zero]
include t in
theorem top {V : adjoinFiniteDimensional D.n K} (h : ∀ ω ∈ prodGt D.L ℚ, ∀ a, mvPolynomialInProof_5 K ω *ᵥ mvPolynomialInProof_5 K ι *ᵥ a ∈ V) (v : MatrixMvPolynomialCondition D.n K) : v ∈ V := by
  rw [pi_eq_sum_univ' v]
  refine sum_mem fun j _ => V.smul_mem _ ?_
  rw [← one_mulVec (Pi.single j 1), ← t.xEqN, scalarColumnImage]
  exact sum_mem fun k _ => h _ (t.o j k) _
include t in
theorem inj {A B : PrimrecConstCondition D.n r K} (h : ∀ ω ∈ prodGt D.L K, evalFderiv ι K * ω * A = evalFderiv ι K * ω * B) : A = B :=
  ext_iff_mulVec.2 fun v => sub_eq_zero.1 (xEqZero_9 D.mem fun i => t.top (V := LinearMap.ker
    ((dotProductBilin K K).flip (isKillingDistinct D.L K *ᵥ (A *ᵥ v - B *ᵥ v)))) (fun ω w a => show (mvPolynomialInProof_5 K ω *ᵥ mvPolynomialInProof_5 K ι *ᵥ a) ⬝ᵥ isKillingDistinct D.L K *ᵥ (A *ᵥ v - B *ᵥ v) = 0 by
      rw [traceIdentityMulAssocEq (mvPolynomialMemProdGt w), ← evalFderivEqMvPolynomial, mulVec_mulVec _ (evalFderiv ι K), mulVec_sub, mulVec_mulVec, h _ (mvPolynomialMemProdGt w), mulVec_mulVec, sub_self,
        mulVec_zero, dotProduct_zero]) _)
include t in
theorem toPIdentity {A B : FlipCondition D.n K} (a : A ∈ isHomogeneousMemAlgebraMap D.L K) (b : B ∈ isHomogeneousMemAlgebraMap D.L K) (e : A * mvPolynomialInProof_5 K ι = B * mvPolynomialInProof_5 K ι) : A = B :=
  ext_iff_mulVec.2 (t.top (V := LinearMap.eqLocus A.mulVecLin B.mulVecLin) fun ω w v => show A *ᵥ _ = B *ᵥ _ by
    rw [mulVec_mulVec, mulVec_mulVec _ B, coefficientNormIffAddSubgroup.1 a _ (mvPolynomialMemProdGt w), coefficientNormIffAddSubgroup.1 b _ (mvPolynomialMemProdGt w), ← mulVec_mulVec, ← mulVec_mulVec,
      mulVec_mulVec _ A, e, mulVec_mulVec _ B])
variable {g g' : FlipCondition D₀.n K} (h : g ∈ isHomogeneousMemAlgebraMap D₀.L K)
include h
theorem subMemSubmodule {ω} (c : ω ∈ prodGt D.L K) : evalFderiv ι K * ω * t.ex K g = g * (evalFderiv ι K * ω) := ext_of_mulVec_single fun j => by
  conv_rhs => rw [← one_mulVec (Pi.single j 1), ← t.xEqN]
  rw [← mulVec_mulVec, scalarColumnImage, scalarColumnImage, mulVec_sum, mulVec_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := coefficientNormIffAddSubgroup.1 h _ (evalFderivMemProdGt t.varLocalHeight (mul_mem c (mvPolynomialMemProdGt (t.o j k))))
  simp only [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_one] at this ⊢
  rw [this]
theorem mvPolynomialIdentity_84 : t.ex K g * mvPolynomialInProof_5 K ι = mvPolynomialInProof_5 K ι * g := t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.subMemSubmodule h c, Matrix.mul_assoc g, coefficientNormIffAddSubgroup.1 h _ (evalFderivMemProdGt t.varLocalHeight c), Matrix.mul_assoc]
theorem injMatrixMem : t.ex K g ∈ isHomogeneousMemAlgebraMap D.L K := coefficientNormIffAddSubgroup.2 fun X c' => t.inj fun ω c => by
  rw [← Matrix.mul_assoc, t.subMemSubmodule h c, ← Matrix.mul_assoc _ X, Matrix.mul_assoc _ ω, t.subMemSubmodule h (mul_mem c c')]
  simp only [Matrix.mul_assoc]
theorem expIdentity_7 {A} (a : A ∈ isHomogeneousMemAlgebraMap D.L K) (e : A * mvPolynomialInProof_5 K ι = mvPolynomialInProof_5 K ι * g) : t.ex K g = A := t.toPIdentity (t.injMatrixMem h) a ((t.mvPolynomialIdentity_84 h).trans e.symm)
theorem mulIdentity_46 (h' : g' ∈ isHomogeneousMemAlgebraMap D₀.L K) : t.ex K (g * g') = t.ex K g * t.ex K g' :=
  t.expIdentity_7 (mul_mem h h') (mul_mem (t.injMatrixMem h) (t.injMatrixMem h')) (by
    rw [Matrix.mul_assoc, t.mvPolynomialIdentity_84 h', ← Matrix.mul_assoc, t.mvPolynomialIdentity_84 h, Matrix.mul_assoc])
omit h in
theorem mvPolynomialIdentity_346 (x : MatrixMvPolynomialCondition D₀.n K) : t.ex K (ad D₀.L K x) = ad D.L K (mvPolynomialInProof_5 K ι *ᵥ x) := t.expIdentity_7 (mulOneMulAssocMem x) (mulOneMulAssocMem _) (t.varLocalHeight.ofRealIdentity_3 K x).symm
theorem mulEqOne_44 (a : MvPolynomialIsHomogeneousCondition D₀.L g) : MvPolynomialIsHomogeneousCondition D.L (t.ex K g) := t.top (V := LinearMap.eqLocus (LinearMap.mulLeft K (t.ex K g) ∘ₗ matrixInProof_14 D.L K)
  (LinearMap.mulRight K (t.ex K g) ∘ₗ matrixInProof_14 D.L K ∘ₗ (t.ex K g).mulVecLin)) fun ω w v =>
    show t.ex K g * ad D.L K _ = ad D.L K (t.ex K g *ᵥ _) * t.ex K g by
      have c := mvPolynomialMemProdGt (R := K) w
      rw [mulVec_mulVec _ (t.ex K g), coefficientNormIffAddSubgroup.1 (t.injMatrixMem h) _ c, ← mulVec_mulVec, polynomialEqCastHom c, polynomialEqCastHom c, ← mul_assoc, coefficientNormIffAddSubgroup.1 (t.injMatrixMem h) _ c,
        mulVec_mulVec, t.mvPolynomialIdentity_84 h, ← mulVec_mulVec, mul_assoc, mul_assoc, ← t.mvPolynomialIdentity_346, ← t.mvPolynomialIdentity_346, ← t.mulIdentity_46 h (mulOneMulAssocMem _),
        ← t.mulIdentity_46 (mulOneMulAssocMem _) h, a]
theorem expEqOne_4 (i : g * g' = 1) : t.ex K g * t.ex K g' = 1 := by rw [← t.mulIdentity_46 h (addSubgroupMembership_8 h i), i, xEqN]
omit h
theorem adjoinMembership_13 {a} (m : g ∈ Algebra.adjoin K {ad D₀.L K a}) : t.ex K g ∈ Algebra.adjoin K {ad D.L K (mvPolynomialInProof_5 K ι *ᵥ a)} := by
  have l : Algebra.adjoin K {ad D₀.L K a} ≤ isHomogeneousMemAlgebraMap D₀.L K := Algebra.adjoin_le (Set.singleton_subset_iff.2 (mulOneMulAssocMem a))
  induction m using Algebra.adjoin_induction with
  | mem g m => exact Algebra.subset_adjoin (m ▸ t.mvPolynomialIdentity_346 a)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, xEqN]; exact Subalgebra.smul_mem _ (one_mem _) c
  | add a b _ _ p q => rw [map_add]; exact add_mem p q
  | mul a b u v p q => rw [t.mulIdentity_46 (l u) (l v)]; exact mul_mem p q
theorem adjugateMatrix_5 {l : ℕ} [Fact l.Prime] {g : FlipCondition D₀.n ℚ_[l]} (h : g ∈ isHomogeneousMemAlgebraMap D₀.L ℚ_[l]) (a : adjugateMatrix D₀.L g) : adjugateMatrix D.L (t.ex _ g) :=
  adjugateMatrix_2 (t.mulEqOne_44 h a.1.2) (mul_eq_one_comm.1 (t.expEqOne_4 h (mulEqLie a.1).1)) ((normLeHouse one_pos.le).1 ((t.rangeLePow _).trans
    ((normLeHouse one_pos.le).2 a.2.1))) ((normLeHouse one_pos.le).1 ((t.rangeLePow _).trans ((normLeHouse one_pos.le).2 a.2.2)))
include t in
theorem cenImpl {ω} (w : ω ∈ W.TrdegOverCondition_2 D₀) : ∃ ω' ∈ W.TrdegOverCondition_2 D, ι * ω = ω' * ι := by
  have h : ω ∈ isHomogeneousMemAlgebraMap D₀.L ℚ := coefficientNormIffAddSubgroup.2 fun X c => mulIdentity_40 D₀.mem (mvPolynomialIff_2.2 w) c
  refine ⟨t.ex ℚ ω, t.top (V := LinearMap.eqLocus (LinearMap.mulLeft ℚ (t.ex ℚ ω) ∘ₗ matrixInProof_14 D.L ℚ)
    (LinearMap.mulRight ℚ (t.ex ℚ ω) ∘ₗ matrixInProof_14 D.L ℚ)) fun X c v => show _ * ad D.L ℚ _ = ad D.L ℚ _ * _ from ?_, (t.mvPolynomialIdentity_84 h).symm⟩
  rw [polynomialEqCastHom (mvPolynomialMemProdGt c), ← mul_assoc, coefficientNormIffAddSubgroup.1 (t.injMatrixMem h) _ (mvPolynomialMemProdGt c), mul_assoc, mul_assoc, ← t.mvPolynomialIdentity_346, ← t.mulIdentity_46 h (mulOneMulAssocMem _),
    ← t.mulIdentity_46 (mulOneMulAssocMem _) h, w]
end submoduleZModEqCol
omit [CharZero K]
theorem existsIsFractionRingAeval {α α' : FlipCondition D.n ℚ} (a : MvPolynomialIsHomogeneousCondition D.L α) (i : α * α' = 1) {x} (h : x ∈ D.X) (h' : aevalIff_2 α x ∈ D.X) : D.Hom D α :=
  ⟨a, fun y u => (connectedComponentIn_eq h').ge (hyConnectedComponentInMem (α := matrixInProof_4 α) (fun _ => (mapMatrixInProof_3 (Rat.castHom ℝ) a).pts
    ((mulIdentity_4 α α').symm.trans ((congrArg matrixInProof_4 i).trans matrixEqOne))) ((connectedComponentIn_eq h).le u))⟩
end PureShimura.E7
