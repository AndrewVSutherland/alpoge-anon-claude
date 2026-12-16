import P.PureShimuraVarieties.RootsAndWeights.GrindCartanMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimura.MinusculeWeights
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : submoduleZMod_13 r} {s : Finset (submoduleZMod_13 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : submoduleInProof_90 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem matrixIdentity_671 {η : Fin r → ℂ} (hValuePos_3 : ∀ i, η i ≠ 0) (m₀ : submoduleZMod_13 r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, subMemSubmodule A ϖ g m = {0} → matrixInProof_9 A ϖ s g x * matrixInProof_20 s g m = matrixInProof_20 s g m * x) ∧
    (∀ C, subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col (univ.image g)) C → C * matrixInProof_9 A ϖ s g x = matrixInProof_9 A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (PrimrecConstCondition s), (∀ X ∈ ofRealIdentity_4 A ϖ s col (univ.image g), mvPolynomialInProof_2 X W) → ∃ G', G' * matrixInProof_9 A ϖ s g x = 1 ∧ matrixInProof_2 W (matrixInProof_9 A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + derivationMvPolynomial g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + derivationMvPolynomial g k) i) →
      (matrixInProof_9 A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * matrixInProof_9 A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : submoduleZMod_13 r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (hValuePos_3 _), prod_mul_distrib]
  have nz : ∀ u : submoduleZMod_13 r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hValuePos_3 i)
  revert x
  refine submonoidMatrix_2 ?_ fun a b t x differentiableOnIdentity ⟨i1Impl, i2Impl, i3Impl, i4Impl⟩ => ?_
  · rw [matrixEqOne_53 w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [matrixInProof_2]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), matrixEqOne_53 w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [InrInlCondition_2] at differentiableOnIdentity
  obtain ⟨n1, n2Impl⟩ := mulIdentityEqZero (g := g) w differentiableOnIdentity
  rw [matrixIdentity_641 w c differentiableOnIdentity]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (i2Impl C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, mulIdentityEqMatrix w c u e ne, ← Matrix.mul_assoc, ← i1Impl m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := i3Impl W k
    refine ⟨_, ?_, g2.mul (mvPolynomialDvdAeval (k _ n1) n2Impl t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, n2Impl]
  have k := mulIdentityEqDiagonal (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (derivationMvPolynomial g b - derivationMvPolynomial g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + derivationMvPolynomial g b) i = (∏ i, η i ^ (m₀ + derivationMvPolynomial g a) i) * ∏ i, η i ^ (derivationMvPolynomial g b - derivationMvPolynomial g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (derivationMvPolynomial g b - derivationMvPolynomial g a)
  generalize ∏ i, η i ^ (derivationMvPolynomial g b - derivationMvPolynomial g a) i = κ at k k' z
  have := i4Impl (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, matrixIdentity_641 w c differentiableOnIdentity.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (matrixInProof_9 A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, mulIdentityIdentity, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, n2Impl, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem maxLeRange : RangeAlgebraMapCondition := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, infinitePlaceInProof_43⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have hValuePos_3 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : subMemSubmodule A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (castSuccIdentity_2 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, primrecSucc I' (m + (derivationMvPolynomial g b - derivationMvPolynomial g a)) = primrecSucc I' m := fun m a b => primrecSuccIdentity_7.trans (add_eq_left.2 (sum_eq_zero
    fun j u => subEqZero_13 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => infinitePlaceInProof_43 i) j v)))
  have o' : ∀ m k, primrecSucc I' (m + derivationMvPolynomial g k) = primrecSucc I' m := fun m k => by simpa [valueEqZero_434] using o m 0 k
  let U' : Finset s := {p | Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1 := by simp [U']
  have supportEqUpdate : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (primrecSucc I' m + π) ∧ subMemSubmodule A ϖ g m = {0}) ∧ subMemSubmodule A ϖ g p = {k} ∧ p.1 = m + derivationMvPolynomial g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (addIdentity_305 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (addIdentity_305 w c p.2 e 0).2⟩, e, by simp [valueEqZero_434]⟩
  have pB : ∀ m ∈ s, Even (primrecSucc I' m + π) → subMemSubmodule A ϖ g m = {0} → inlGtInr U' * matrixInProof_20 s g m = matrixInProof_20 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [inlGtInr, diagonal_mul, matrixInProof_20, of_apply]
    by_cases q : p.1 = m + derivationMvPolynomial g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (powIdentity_2 w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have padicIntDistinct : ∀ C, subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → subMemSubmodule A ϖ g p = subMemSubmodule A ϖ g q := fun C k p q z =>
    sumDotProductSingleDotProductEq fun i => (w.subIdentity_107 (k _ (colMembership (w.singleInProof_3 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have cUImpl : subgroupEquiv_3 (ofRealIdentity_4 A ϖ s col (univ.image g)) (inlGtInr U') := subgroupEquivCol w fun a b ne => (mulIdentityEqDiagonal fun p q e => by
    have := (addIff_12 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, addEqInsert w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (powIdentity_2 w c h₀ c₀ k).1⟩
  have fromBlocksIdentity : ∀ x : PrimrecConstCondition s, x.submatrix u u = (matrixInProof_20 s g m₀)ᵀ * x * matrixInProof_20 s g m₀ := fun x => Matrix.ext fun a b =>
    ((mBImpl w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (mBImpl w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => mvPolynomialIffEven.2 ((mU p).1 a).1, cUImpl, fun C k => diagonalIdentity_2 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    diagonalIdentity_2 fun p q z => ?_, matrixInProof_9 A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.subIdentity_107 (k _ (colMembership (w.singleInProof_3 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, sumDotProductSingleDotProductEq fun i => a _ (infinitePlaceInProof_43 i)]
    grind
  · refine (((w.smImpl cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (inlGtInr U'))) inf_le_left fun Y a Z b => ⟨w.lieSub Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * inlGtInr U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← cUImpl Y a, ← mul_assoc Z, show Z * inlGtInr U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (colMembership (w.singleInProof_3 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [singleEqDiagonal_3, inlGtInr, mU, e₀, c₀, s₀ _] at this
  · simp only [inlGtInr, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨k1Impl, m, a1, a2, a3, a4Impl⟩, l, m', b1Impl, b2Impl, b3Impl, b4Impl⟩ := And.intro (supportEqUpdate p z.1.1.1) (supportEqUpdate q z.2.1)
    have st : ∀ m ∈ s, subMemSubmodule A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [castSuccIdentity_2 w c a, e]
    simp only [a4Impl, b4Impl, add_dotProduct, singleton_injective (a3.symm.trans ((padicIntDistinct C k p q z.1.2).trans b3Impl)),
      iso _ ⟨σ, rfl⟩ m a1 m' b1Impl a2.1 b2Impl.1 (st m a1 a2.2) (st m' b1Impl b2Impl.2)]
  intro G
  have hDLeG : ∀ x, G x = matrixInProof_9 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, matrixInProof_9, map_apply, of_apply]
    split_ifs
    · refine (castSuccIdentity (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [hDLeG]
  refine ⟨by rw [fromBlocksIdentity, Matrix.mul_one, intermediateFieldPowerSeries w c h₀ c₀, matrixEqOne_53 w c], fun x x1 x2Impl powBoundInProof_2 powBoundInProof_8 => ?_⟩
  have aevalSubalgebraCoe : ∀ m ∈ s, Even (primrecSucc I' m + π) → subMemSubmodule A ϖ g m = {0} → x * matrixInProof_20 s g m = matrixInProof_20 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, inlGtInr, diagonal_transpose] at t
    have := congrArg (· * matrixInProof_20 s g m₀) (x2Impl (matrixInProof_20 s g m * (matrixInProof_20 s g m₀)ᵀ) (subgroupEquivCol w fun a' b' ne => by
      rw [← Matrix.mul_assoc, mulIdentityEqMatrix w c a e ne, Matrix.mul_assoc, ← mulIdentityIdentity, ← transpose_mul, mulIdentityEqMatrix w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (inlGtInr U'), pB m a b e, Matrix.mul_assoc (matrixInProof_20 s g m), inlGtInr, t] at this
    simpa only [fromBlocksIdentity, Matrix.mul_assoc, intermediateFieldPowerSeries w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine powBoundInProof_8 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← intermediateFieldPowerSeries w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := matrixInProof_20 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, aevalSubalgebraCoe _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (primrecSucc I' p.1 + π) ∧ subMemSubmodule A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1} := fun z => ⟨⟨_, (powIdentity_2 w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (powIdentity_2 w c z.2.1.2 z.2.2.2 z.1).2⟩
    have condInr : ∀ (a b : M) k l, a.1.1 + derivationMvPolynomial g k = b.1.1 + derivationMvPolynomial g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((powIdentity_2 w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (powIdentity_2 w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have valuePos_6 : ∀ p q : s, ¬ (Even (primrecSucc I' q.1 + π) ∧ #(subMemSubmodule A ϖ g q) = 1) → x p q = (1 : PrimrecConstCondition s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [inlGtInr, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (valuePos_6 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (primrecSucc I' p.1 + π) ∧ #(subMemSubmodule A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (valuePos_6 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (condInr _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, a4Impl⟩ := supportEqUpdate _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext a4Impl.symm)⟩⟩)] at powBoundInProof_2
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (aevalSubalgebraCoe _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (mBImpl w c b.2.1.2 b.2.2.2 x _ b.1)))).trans powBoundInProof_2
    simp [mul_apply, matrixInProof_20, e, condInr, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, p3Impl, primrecGtPair⟩ := matrixIdentity_671 w c hValuePos_3 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, p3Impl, fun y e => primrecGtPair _ ?_⟩
  · rw [inlGtInr, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, a4Impl⟩ := supportEqUpdate q a
      rw [show q = ⟨_, (powIdentity_2 w c a1 a2.2 k).1⟩ from Subtype.ext a4Impl, ← mBImpl w c a1 a2.2 x, ← mBImpl w c a1 a2.2 (matrixInProof_9 A ϖ s g _),
        p1 m a1 a2.2, aevalSubalgebraCoe m a1 a2.1 a2.2]
    · simp
  have hB : (matrixInProof_20 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + derivationMvPolynomial g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      matrixInProof_20 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, matrixInProof_20, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, fromBlocksIdentity yᵀ, Matrix.mul_assoc _ (matrixInProof_20 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (matrixInProof_20 s g m₀),
    ← aevalSubalgebraCoe _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    intermediateFieldPowerSeries w c h₀ c₀, Matrix.one_mul]

end PureShimura.MinusculeWeights
