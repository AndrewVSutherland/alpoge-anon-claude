import P.InvariantKernelsAndNorms.TraceFormEmbeddings.MulVecBilinMulVecInjective

set_option autoImplicit false
noncomputable section
namespace PureShimura.MulLeftRightNsmulMemTheory
open Matrix Finset PureShimura.L
open W (aevalIff_2 matrixInProof_6 TrdegOverCondition_2 IsStarProjectionCondition subgroupInProof_4 Pair DenMatrixCondition PrimeMatrixCondition matrixInProof_7)
open InvariantKernel (isAlgebraicIff submonoidInProof_4 CardSubMembershipCondition MatrixRankEvalDistinctSpanData matrixInProof_8 matrixZModIdentity CommuteIsHomogeneousCondition submonoidInProof_5)
open InvariantKernel.A FixedLocusForms FixedLocusForms.Bc
open FixedLocusForms.TraceFormEmbeddings hiding M
variable {D H H' : Dt} {m : ℕ} {ρ : Fin D.n → FlipCondition m ℚ} {ψ a f : FlipCondition m ℚ} {z : FlipCondition m ℝ} {t : Fin 2 → FlipCondition D.n ℚ} {e : Fin 2 → FlipCondition m ℚ}
  {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {φ' : Matrix (Fin H.n) (Fin H'.n) ℚ} {c y₀ : MatrixMvPolynomialCondition D.n ℝ} {y : MatrixMvPolynomialCondition H.n ℝ} {l α : FlipCondition D.n ℚ}
theorem powIdentityIdentity (i : Fin D.n) : powIdentity_18 ρ (Pi.single i 1) = ρ i := by simp [powIdentity_18]
theorem valuationEqOne_58 : subgroupInProof_8 (H := D) ρ a 1 = insert a (Set.range ρ) := by simp only [subgroupInProof_8, one_mulVec, powIdentityIdentity]
theorem matrixEqPowIdentity (x : MatrixMvPolynomialCondition H.n ℚ) : matrixZModIdentity ρ (matrixInProof_8 φ *ᵥ fun i => (x i : ℂ)) = up ℂ (powIdentity_18 ρ (φ *ᵥ x)) := (algebraMapEqSingle _).trans (by
  rw [show powIdentity_18 ρ (φ *ᵥ x) = _ from algebraMapEqSingle (Z := ℚ) (ρ := ρ) (φ := φ) x]
  simp only [map_sum, map_smul, Rat.cast_smul_eq_qsmul, xIdentity_30])
theorem stabIff {X : FlipCondition m ℂ} : X ∈ CommuteIsHomogeneousCondition ρ a φ ↔ ∀ s ∈ subgroupInProof_8 ρ a φ, Commute (up ℂ s) X :=
  ⟨fun h => Set.forall_mem_insert.2 ⟨h.1.symm, Set.forall_mem_range.2 fun _ => matrixEqPowIdentity (ρ := ρ) (φ := φ) _ ▸ (h.2 _).symm⟩,
    fun h => ⟨(h _ (.inl rfl)).symm, algebraMapMemW (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ X) (LinearMap.mulRight ℂ X))
      fun i => (h _ (.inr ⟨i, rfl⟩)).symm⟩⟩
theorem adjoinMembership (x : MatrixMvPolynomialCondition H.n ℚ) : powIdentity_18 ρ (φ *ᵥ x) ∈ Algebra.adjoin ℚ (subgroupInProof_8 ρ a φ) :=
  algebraMapMemW (Z := ℚ) (ρ := ρ) (φ := φ) (W := (Algebra.adjoin ℚ (subgroupInProof_8 ρ a φ)).toSubmodule) (fun j => Algebra.subset_adjoin (.inr ⟨j, rfl⟩)) x
theorem mvPolynomialGt (h : f ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a φ)) (x : MatrixMvPolynomialCondition H.n ℚ) : Commute f (powIdentity_18 ρ (φ *ᵥ x)) :=
  Algebra.commute_of_mem_adjoin_of_forall_mem_commute (adjoinMembership x) fun s k => (h s k).symm
theorem powIdentityMembership (p : Pair D m ρ ψ a z t e) (x : MatrixMvPolynomialCondition D.n ℚ) : powIdentity_18 ρ x ∈ B a :=
  Commute.sum_right univ (fun k => x k • ρ k) a fun k _ => Commute.smul_right (p.lie k k).2.2 _
theorem xEqZero (d : CardSubMembershipCondition ρ ψ a y₀ z t e) (k : ElimInrCondition_2 ρ ψ z y₀) (u : MatrixMulApplyCondition H D φ c) (hy : matrixInProof_4 φ *ᵥ y + c ∈ D.X)
    (h : ∀ b ∈ CommuteIsHomogeneousCondition ρ a φ, b * matrixInProof_8 f = matrixInProof_8 f * b) (U : submonoidInProof_5 ρ ψ a (matrixInProof_4 φ *ᵥ y + c) (φ * φ') f) :
    (∃ Ψ, modularFormInProof ψ a f (Algebra.adjoin ℚ (subgroupInProof_8 ρ a φ)) (Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a (φ * φ'))) ![LinearMap.range (powIdentity_18 ρ),
      LinearMap.range (powIdentity_18 ρ ∘ₗ (φ * φ').mulVecLin)] Ψ) ∧ B a = Algebra.adjoin ℚ (insert a (Set.range ρ)) ∧
    (∀ b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ y + c))) ∧
    ∀ x, powIdentity_18 ρ ((φ * φ') *ᵥ x) * f = 0 → x = 0 := by
  have p := d.pair.1
  have sk := atTopMemSubMembership p
  have k1Impl := vIdentityLiftExp p d.cut.existsMvPolynomialIdeal.2.2.2 k hy
  have le : ∀ {H : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}, Algebra.adjoin ℚ (subgroupInProof_8 ρ a φ) ≤ B a :=
    @fun _ _ => Algebra.adjoin_le (Set.insert_subset (Commute.refl a) (Set.range_subset_iff.2 fun _ => powIdentityMembership p _))
  have n1 := adjoinSubgroup p (matrixInj d.cut.existsMvPolynomialIdeal.1) (y := y₀) (by simpa [matrixEqOne] using d.cut.existsMvPolynomialIdeal.2.2.2) (by simpa [matrixEqOne] using k)
  have hcAnd : ∀ b, (∀ x ∈ Algebra.adjoin ℚ (subgroupInProof_8 (H := D) ρ a 1), Commute x b) → b ∈ Algebra.adjoin ℚ {a} := fun b r => d.hcAnd b
    (r a (Algebra.subset_adjoin (.inl rfl))).symm fun i => (r _ (Algebra.subset_adjoin (valuationEqOne_58.ge (.inr ⟨i, rfl⟩)))).symm
  have hS : B a = Algebra.adjoin ℚ (subgroupInProof_8 (H := D) ρ a 1) := le_antisymm (fun x r => xMemA n1 fun b s => mulIdentity_34 (Commute.symm r) (hcAnd b s)) le
  have cm : ∀ {H : Dt} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {b}, b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a φ) ↔ matrixInProof_8 b ∈ CommuteIsHomogeneousCondition ρ a φ :=
    (forall₂_congr fun s _ => ⟨fun r => Commute.map r (up ℂ), Commute.of_map injectiveInProof_40⟩).trans stabIff.symm
  have memSupportIffCoeffSum : ∀ {b}, f * b * f = b → matrixInProof_8 f * matrixInProof_8 b * matrixInProof_8 f = matrixInProof_8 b := fun r => by simpa only [map_mul] using! congrArg (up ℂ) r
  have iso : ∀ b ∈ Subalgebra.centralizer ℚ (subgroupInProof_8 ρ a (φ * φ')), f * b * f = b → Commute (up ℝ b) (continuousLinearMapProj_2 ρ (matrixInProof_4 φ *ᵥ y + c)) := fun b r s => by
    refine Commute.of_map (f := Complex.ofRealHom.mapMatrix) (Matrix.map_injective Complex.ofReal_injective) ?_
    have := U.iso _ (cm.1 r)
    rwa [memSupportIffCoeffSum s, show ∀ v, matrixZModIdentity ρ (comapIdentity v) = Complex.ofRealHom.mapMatrix (continuousLinearMapProj_2 ρ v) from fun v => Matrix.ext fun _ _ => by
      simp [matrixZModIdentity, continuousLinearMapProj_2, Fintype.linearCombination_apply, Matrix.sum_apply, comapIdentity, matrixInProof_6, matrixInProof_8], ← show _ = matrixInProof_8 b from mapMatrixIdentity_4 Complex.ofRealHom b] at this
  obtain ⟨Ψ, hΨ⟩ := U.ext
  have subalgebraMatrixGt := cm.2 U.powMemIdeal.2.2.1
  refine ⟨⟨Ψ, ⟨sk, iffEqNegOfAddEqZeroLeftEq p, d.pair.2, fun b r => ⟨hcAnd b (hS ▸ r), detIdentity_2 p.cm.2.2.2.1 (hcAnd b (hS ▸ r))⟩, hS ▸ n1⟩, ⟨le, fun x r =>
    r a (.inl rfl), fun s r => Commute.symm (le (Algebra.subset_adjoin r)), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, adjoinSubgroup p u hy k1Impl, fun b r => ⟨?_,
    (Commute.of_map injectiveInProof_40 (h _ (cm.1 fun s k => r s (Algebra.subset_adjoin k)))).symm⟩, ⟨U.powMemIdeal.1, sk.iff.2 U.powMemIdeal.2.1, subalgebraMatrixGt⟩, fun b r s k =>
    sk.mvPolynomialNeAeval ?_ (r s k), fun b r s b0Impl => ?_, fun g g1 g2 continuousLinearMapInProof subgroupInProof_2 decayLog => ?_⟩, valuationEqOne_58 (ρ := ρ) ▸ hS, iso, fun x r => funext fun i =>
    Rat.cast_eq_zero.1 (congrFun (U.powMemIdeal.2.2.2 (fun i => x i) (by simpa only [matrixEqPowIdentity, map_mul, map_zero] using! congrArg (up ℂ) r)) i)⟩
  · rintro _ ⟨x, rfl⟩; exact powIdentityMembership p _
  · rintro _ ⟨x, rfl⟩; exact powIdentityMembership p _
  · rintro _ (rfl | ⟨i, rfl⟩)
    exacts [r _ (Algebra.subset_adjoin (.inl rfl)), r _ (mulVec_mulVec _ φ φ' ▸ adjoinMembership (φ' *ᵥ Pi.single i 1) :)]
  · obtain rfl | ⟨i, rfl⟩ := k
    exacts [iffEqNegOfAddEqZeroLeftEq p, powIdentityIdentity_3 p _]
  · have := psImpl p k1Impl _ (commuteInProof_7 p (Commute.map (r a (.inl rfl)) (up ℝ)).symm (iso b r s)).symm
    rw [algebraMapDetEq, ← map_mul, traceEqAlgebraMap] at this
    exact Rat.cast_pos.1 (this.1.lt_of_ne' fun z => b0Impl (injectiveInProof_40 ((this.2 z).trans (map_zero _).symm)))
  obtain ⟨h1, h2, h3, h4, h5, h6Impl⟩ := hΨ g _ rfl (sk.aevalIdentity.2 g1) g2 (fun b r => (Submodule.span_le (p := LinearMap.eqLocus
    (LinearMap.mulRight ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (matrixInProof_8 f, matrixInProof_8 f)) (LinearMap.mulLeft ℂ g ∘ₗ LinearMap.mulLeftRight ℂ (matrixInProof_8 f, matrixInProof_8 f)))).2
    (by
      rintro _ ⟨b, r, rfl⟩
      simpa only [map_mul] using! (continuousLinearMapInProof _ (mul_mem (mul_mem subalgebraMatrixGt r) subalgebraMatrixGt) (by simp only [← mul_assoc, U.powMemIdeal.1, mul_assoc _ f f])).eq)
    (xMemSubmodule_5 (stabIff.1 r))) subgroupInProof_2 decayLog
  refine ⟨h1, h2, sk.aevalIdentity.1 h3, fun b r => h4 _ (cm.1 r), Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩ <;> rintro _ ⟨x, rfl⟩
  · obtain ⟨x', r⟩ := h5 (matrixInProof_8 1 *ᵥ fun i => x i)
    rw [matrixEqPowIdentity, one_mulVec] at r
    exact ⟨_, sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, powIdentityIdentity i⟩, rfl⟩), r⟩
  obtain ⟨x', r⟩ := h6Impl fun i => x i
  rw [matrixEqPowIdentity] at r
  exact ⟨_, algebraMapMemW (ρ := ρ) (φ := φ * φ') (fun i => by exact Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩) x', r⟩
theorem mulIdentity_504 (p : Pair D m ρ ψ a z t e) {h : FlipCondition D.n ℝ} {A : FlipCondition m ℝ} (u : Lift ρ ψ a h A) :
    ringHomEqSupport ψ A * A = 1 ∧ A * ringHomEqSupport ψ A = 1 ∧ ∀ v, A * continuousLinearMapProj_2 ρ v * ringHomEqSupport ψ A = continuousLinearMapProj_2 ρ (h *ᵥ v) :=
  have i := mul_eq_one_comm.1 ((atTopMemSubMembership p).aevalIdentity.1 u.1)
  ⟨(atTopMemSubMembership p).aevalIdentity.1 u.1, i, fun v => (congrArg (· * _) (u.2.2 v)).trans (by rw [mul_assoc, i, mul_one]; rfl)⟩
theorem commuteIff {A A' x y : FlipCondition m ℝ} (i : A' * A = 1) : Commute (A * x * A') (A * y * A') ↔ Commute x y := by
  simp only [Commute, SemiconjBy, mul_assoc, ← mul_assoc A' A, i, one_mul, (IsUnit.of_mul_eq_one_right _ i).mul_right_inj]
  simp only [← mul_assoc, (IsUnit.of_mul_eq_one _ i).mul_left_inj]
theorem existsMonicNatDegree (p : Pair D m ρ ψ a z t e) {i : Fin 2} (b : D.subsemiringDep D α) (h : l * α = α * t i) {A : FlipCondition m ℝ} (u : Lift ρ ψ a (matrixInProof_6 α) A)
    (v : MatrixMvPolynomialCondition D.n ℝ) : matrixInProof_4 l *ᵥ v = v ↔ Commute (A * up ℝ (e i) * ringHomEqSupport ψ A) (continuousLinearMapProj_2 ρ v) := by
  obtain ⟨v, rfl⟩ : ∃ w, matrixInProof_6 α *ᵥ w = v := ⟨_, (secEqProd b).symm.submatrixIdentity v⟩
  have k := (p.inv i).2.2.2.2.2.2
  rw [← (mulIdentity_504 p u).2.2, commuteIff (mulIdentity_504 p u).1, valuationStrictBound (show matrixInProof_4 l * matrixInProof_6 α = matrixInProof_6 α * matrixInProof_4 (t i) from (mulIdentity_4 l α).symm.trans (h ▸ mulIdentity_4 _ _))]
  refine (Function.LeftInverse.injective (secEqProd b).submatrixIdentity).eq_iff.trans ⟨fun r => (submoduleIff (U := LinearMap.eqLocus (t i).mulVecLin .id)
    (W := (submoduleInProof_70 _).toSubmodule.comap (continuousLinearMapProj_2 ρ))).2 (fun x s => show Commute _ (continuousLinearMapProj_2 ρ (isAdicCompleteIdeal x)) from mvPolynomialInProof_176 (ρ := ρ) x ▸
      (Commute.map ((k x).1 s) (up ℝ)).symm) (toRMemSubmodule.2 fun g => (matrixIdentity_24 g _ v).symm.trans (congrArg (g ∘ ·) r)), fun r =>
    vMemW_3 (S := {e i}) (W := LinearMap.eqLocus (matrixInProof_4 (t i)).mulVecLin .id) (by rintro _ rfl; exact r) fun x s =>
      (matrixIdentity_8 _ x).trans (congrArg isAdicCompleteIdeal ((k x).2 (s _ rfl).symm))⟩
theorem homogeneousComponentIdentity_3 {g g' L : FlipCondition D.n ℝ} (h : MvPolynomialIsHomogeneousCondition D.L g) (i : g * g' = 1) (k : MvPolynomialIsHomogeneousCondition D.L L) (j : L * L = 1)
    (s : ∀ v, L *ᵥ g *ᵥ v = g *ᵥ v ↔ L *ᵥ v = v) : g * L = L * g := by
  have o : ∀ v, L *ᵥ (1 + L) *ᵥ v = (1 + L) *ᵥ v := fun v => by rw [mulVec_mulVec, mul_add, mul_one, j, add_comm]
  have u : L * (g * (1 + L)) = g * (1 + L) := mulVec_injective (funext fun v => by simpa only [mulVec_mulVec] using (s _).2 (o v))
  have w := congrArg transpose (show L * (g' * (1 + L)) = g' * (1 + L) from mulVec_injective (funext fun v => by
    simpa only [mulVec_mulVec] using (s (g' *ᵥ (1 + L) *ᵥ v)).1 (by rw [valuationStrictBound (A' := 1) (B' := 1) (i.trans (one_mul 1).symm), one_mulVec,
      one_mulVec, o])))
  have k1Impl : Lᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * L := by rw [← congrArg (· * L) (k.isKillingDistinct j), mul_assoc, j, mul_one]
  have k2Impl : g'ᵀ * isKillingDistinct D.L ℝ = isKillingDistinct D.L ℝ * g := by
    rw [← congrArg (· * g) ((h.fderivIdentity i).isKillingDistinct (mul_eq_one_comm.1 i)), mul_assoc, mul_eq_one_comm.1 i, mul_one]
  simp only [transpose_mul, transpose_add, transpose_one] at w
  refine xEqY_4 two_pos (((isUnit_iff_isUnit_det _).2 (detNeZero (R := ℝ) D.mem).isUnit).mul_left_cancel ?_)
  simp only [two_smul]
  linear_combination (norm := noncomm_ring) w * isKillingDistinct D.L ℝ - isKillingDistinct D.L ℝ * u - (1 + Lᵀ) * g'ᵀ * k1Impl - (1 + Lᵀ) * k2Impl * (L - 1) - k1Impl * g * (L - 1)
theorem MatrixMulApplyCondition.finrankBound (u : MatrixMulApplyCondition H D φ c) {g : FlipCondition D.n ℝ} (h : MvPolynomialIsHomogeneousCondition D.L g) (i : Function.Injective g.mulVec) (k : ∀ v, ∃ w, matrixInProof_4 φ *ᵥ w = g *ᵥ matrixInProof_4 φ *ᵥ v)
    (gc : g *ᵥ c = c) {x x' : MatrixMvPolynomialCondition H.n ℝ} (p : x ∈ H.X) (p' : x' ∈ H.X) (e : g *ᵥ (matrixInProof_4 φ *ᵥ x + c) = matrixInProof_4 φ *ᵥ x' + c) :
    (g *ᵥ ·) '' ((matrixInProof_4 φ *ᵥ · + c) '' H.X) = (matrixInProof_4 φ *ᵥ · + c) '' H.X := by
  choose w hw using fun j => k (Pi.single j 1)
  have s := valuationStrictBound (show matrixInProof_4 φ * (of w)ᵀ = g * matrixInProof_4 φ from Matrix.ext fun i j => by
    simpa only [mulVec_mulVec, mulVec_single_one] using! congrFun (hw j) i)
  generalize (of w)ᵀ = g' at s
  have m : MvPolynomialIsHomogeneousCondition H.L g' := fun x => mulVec_injective (funext fun v => u.inj (by simp only [← mulVec_mulVec, ← u.hom, s, h.colIdentity]))
  obtain ⟨g'', j⟩ := (mulVec_injective_iff_isUnit.1 fun x y (r : g' *ᵥ x = g' *ᵥ y) => u.inj (i (by rw [← s, ← s, r]))).exists_right_inv
  rw [mulVec_add, gc, ← s] at e
  obtain rfl := u.inj (add_right_cancel e)
  simp only [Set.image_image, mulVec_add, gc, ← s]
  rw [← Set.image_image (matrixInProof_4 φ *ᵥ · + c), Set.Subset.antisymm (b := H.X) (Set.image_subset_iff.2 fun _ => GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIffMatrix m j p p') fun v r => ⟨g'' *ᵥ v,
    GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIffMatrix (m.fderivIdentity j) (mul_eq_one_comm.1 j) p' (by rwa [mulVec_mulVec, mul_eq_one_comm.1 j, one_mulVec]) r, by
      simp only [mulVec_mulVec, j, one_mulVec]⟩]
theorem coeffMemW {ι : Type} [Fintype ι] (r : ι → ℕ) {T : ℕ} (h : ∀ i, 0 < r i ∧ r i ≤ T) : ∃ q, 0 < q ∧ q ≤ T ^ Fintype.card ι ∧ ∀ i, r i ∣ q :=
  ⟨∏ i, r i, prod_pos fun i _ => (h i).1, prod_le_pow_card _ _ _ fun i _ => (h i).2, fun i => dvd_prod_of_mem r (mem_univ i)⟩
theorem totalDegreeEqElim {i j N : ℕ} {x : Matrix (Fin i) (Fin j) ℚ} (h : DenMatrixCondition N x) : ∃ r : ℕ, (0 < r ∧ r ≤ N) ∧ ∀ q, r ∣ q →
    ∃ y : Matrix (Fin i) (Fin j) ℤ, y.map Int.cast = q • x := by
  obtain ⟨r, tendstoGtAtTop, r1, k⟩ := denIffCastRingHom.1 h
  choose y hy using fun i j => Subring.mem_bot.1 (k i j)
  exact ⟨r, ⟨tendstoGtAtTop, r1⟩, fun _ ⟨s, e⟩ => ⟨s • of y, Matrix.ext fun _ _ => by simp [hy, e, mul_comm r, mul_assoc]⟩⟩
theorem isHomogeneousDvdCastRingHom {q : ℕ} (h : ∃ y : FlipCondition m ℤ, y.map Int.cast = q • f) : q • up ℝ f ∈ Λ m :=
  h.imp fun _ k => ((map_nsmul (up ℝ) q f).symm.trans (k ▸ Matrix.ext fun _ _ => Rat.cast_intCast _)).symm
theorem cardIdentity_2 {q : ℕ} (k : ∀ i, q • up ℝ (ρ i) ∈ Λ m) (h : ∃ y : Matrix _ _ ℤ, y.map Int.cast = q • φ) (i : Fin H.n) :
    q ^ 2 • up ℝ (powIdentity_18 ρ (φ *ᵥ Pi.single i 1)) ∈ Λ m := by
  obtain ⟨y, h⟩ := h
  rw [sq, mul_smul, ← map_nsmul (up ℝ) q, ← map_nsmul (powIdentity_18 ρ), ← smul_mulVec, ← h]
  simpa only [powIdentity_18, Fintype.linearCombination_apply, mulVec_single_one, map_sum, smul_sum, col_apply, map_apply, Int.cast_smul_eq_zsmul,
    map_zsmul, smul_comm q] using (Λ m).sum_mem (t := univ) fun j _ => zsmul_mem (k j) (y j i)

variable {J J' E g k u : FlipCondition m ℝ} (h : adjoinFiniteDimensional ψ)
include h
theorem trdegBound_4 (p : matrixInProof_9 ψ J) (e1 : E * E = E) (e2 : ringHomEqSupport ψ E = E) (a : Commute J k) (b : Commute J E) (c : Commute k E) :
    (ringHomEqSupport ψ (k * E) * (k * E)).trace ≤ (ringHomEqSupport ψ k * k).trace := by
  have := (p _ (a.sub_right (a.mul_right b))).1
  simp only [map_sub, h.mul, e2, mul_sub, sub_mul, trace_sub, mul_assoc, trace_mul_comm E, e1] at this ⊢
  linarith
variable (g1 : ringHomEqSupport ψ g * g = 1) (g2 : g * (1 - E) = 1 - E) (e2 : ringHomEqSupport ψ E = E)
include g1 g2 e2
theorem inlInProof_2 : g * E = E * g := by
  have := congrArg (ringHomEqSupport ψ) (show ringHomEqSupport ψ g * (1 - E) = 1 - E by rw [← g2, ← mul_assoc, g1, one_mul, g2])
  rw [h.mul, h.ddImpl, map_sub, h.ackMembership, e2] at this
  linear_combination (norm := noncomm_ring) this - g2
variable (b : Commute J E) (continuousLinearMapInProof : g * (J * E) = J' * E * g) (k1Impl : k * E = k) (k2Impl : E * k = k) (c' : Commute J' k)
include b continuousLinearMapInProof k1Impl k2Impl c'
theorem evalInProof : Commute J (ringHomEqSupport ψ g * k * g) := by
  have i := mul_eq_one_comm.1 g1
  have s := inlInProof_2 h g1 g2 e2
  refine (IsUnit.of_mul_eq_one _ i).mul_left_cancel ?_
  have e1 : ringHomEqSupport ψ g * k = E * ringHomEqSupport ψ g * k := by rw [← one_mul E, ← g1, mul_assoc _ g, s, ← mul_assoc, mul_assoc _ g, i, mul_one, mul_assoc, k2Impl]
  linear_combination (norm := noncomm_ring) g * J * e1 * g + continuousLinearMapInProof * ringHomEqSupport ψ g * k * g + J' * E * i * k * g + J' * k2Impl * g - J' * k1Impl * g +
    c'.eq * E * g - k * continuousLinearMapInProof + k * g * b.eq + k * s * J + k1Impl * g * J - i * k * g * J
theorem commuteGtMul (p : matrixInProof_9 ψ J) (c : Commute J k) {q N : ℕ} (inlInr_2 : 0 < N) (morSubalgebraEndGt : ∀ x ∈ Λ m, q • ringHomEqSupport ψ x ∈ Λ m) (eg : g = 1 + (q ^ 13 * N) • u)
    (hu : u ∈ Λ m) (hk : q • k ∈ Λ m) (l : 2 * (ringHomEqSupport ψ k * k).trace < q) : Commute k g := by
  have i := mul_eq_one_comm.1 g1
  have hAddMemIdentity : g ∈ Λ m := eg ▸ add_mem (one_mem _) (nsmul_mem hu _)
  have := xEqY_8 h p c (evalInProof h g1 g2 e2 b continuousLinearMapInProof k1Impl k2Impl c') (N := q ^ 9 * N) (by
    simp only [h.mul, h.ddImpl, mul_assoc, trace_mul_comm (ringHomEqSupport ψ g), i, mul_one, ← mul_assoc g, one_mul])
    (?_ : _ = _ • -(q • ringHomEqSupport ψ (q • k) * (q • ringHomEqSupport ψ u * q • k * g + q • (q • k * u))))
    (neg_mem (mul_mem (morSubalgebraEndGt _ hk) (add_mem (mul_mem (mul_mem (morSubalgebraEndGt _ hu) hk) hAddMemIdentity) (nsmul_mem (mul_mem hk hu) q))))
    (l.trans_le (Nat.cast_le.2 ((Nat.le_self_pow (by norm_num) q).trans (Nat.le_mul_of_pos_right _ inlInr_2))))
  · simpa only [← mul_assoc, i, one_mul] using! (congrArg (g * ·) this).symm
  rw [congrArg (ringHomEqSupport ψ) eg, map_add, h.ackMembership, add_mul, add_mul, one_mul, congrArg (k * ·) eg]
  simp only [map_nsmul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm]
  module

end PureShimura.MulLeftRightNsmulMemTheory
