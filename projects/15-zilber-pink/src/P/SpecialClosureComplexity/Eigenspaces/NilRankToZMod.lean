import P.SpecialClosureComplexity.Eigenspaces.MToLinPow
import P.SpecialClosureComplexity.Eigenspaces.PowMulPowEqOneFx

set_option autoImplicit false
noncomputable section
namespace PureShimura.GaloisRepresentations.A
open Matrix PureShimura.L PureShimura.E.IsRegularIsAdicCompleteCondition Module
open SpecialClosureComplexity (adjoinFiniteDimensional MvPolynomialCardCondition_2)
variable {n l : ℕ} [Fact l.Prime] {L : LieLattice n}

abbrev up : FlipCondition n ℤ_[l] →+* FlipCondition n ℚ_[l] := (algebraMap ℤ_[l] ℚ_[l]).mapMatrix
abbrev totalDegreeIffEval : FlipCondition n ℤ_[l] →+* FlipCondition n (ZMod l) := (PadicInt.toZMod (p := l)).mapMatrix
theorem injectiveInProof_26 : Function.Injective (up (n := n) (l := l)) := Matrix.map_injective Subtype.val_injective
theorem existsElimSingle {A : FlipCondition n ℚ_[l]} (h : ‖A‖ ≤ 1) : ∃ B, up B = A := ⟨of fun i j => ⟨A i j, normIffSubalgebra.1 h i j⟩, rfl⟩
theorem algebraMapEqX_5 {x : MatrixMvPolynomialCondition n ℚ_[l]} (h : ‖x‖ ≤ 1) : ∃ y : MatrixMvPolynomialCondition n ℤ_[l], (fun i => algebraMap ℤ_[l] ℚ_[l] (y i)) = x :=
  ⟨fun i => ⟨x i, (norm_le_pi_norm x i).trans h⟩, rfl⟩
theorem normGtAlgebraMap (y : MatrixMvPolynomialCondition n ℤ_[l]) : ‖fun i => algebraMap ℤ_[l] ℚ_[l] (y i)‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (y i).2
theorem padicIntIffAlgebraMap {z : ℤ_[l]} : PadicInt.toZMod z = 0 ↔ ‖algebraMap ℤ_[l] ℚ_[l] z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits]; rfl
theorem toFinsetIdentity_2 {A B : FlipCondition n ℤ_[l]} (h : ‖up A - up B‖ < 1) : totalDegreeIffEval A = totalDegreeIffEval B := by
  rw [← map_sub] at h
  rw [← sub_eq_zero, ← map_sub]
  exact Matrix.ext fun i j => padicIntIffAlgebraMap.2 ((normIff_3 one_pos).1 h i j)

omit [Fact l.Prime] in
theorem traceEqFinrank {K : Type} [Field K] {u : FlipCondition n K} (h : u * u = u) : (1 - u).trace = finrank K (LinearMap.ker (toLin' u)) := by
  rw [← trace_toLin'_eq]
  exact LinearMap.IsProj.trace ⟨fun x => show u *ᵥ (1 - u) *ᵥ x = 0 by rw [mulVec_mulVec, mul_sub, mul_one, h, sub_self, zero_mulVec],
    fun x m => show (1 - u) *ᵥ x = x by rw [sub_mulVec, one_mulVec, show u *ᵥ x = 0 from m, sub_zero]⟩
omit [Fact l.Prime] in
theorem finrankBound_38 {K : Type} [Field K] {Y : FlipCondition n K} {ρ : ℕ} (h : Y.charpoly.coeff ρ ≠ 0) : finrank K (LinearMap.ker (toLin' Y)) ≤ ρ :=
  (Submodule.finrank_mono (t := End.maxGenEigenspace (toLin' Y) 0) fun x m => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simpa using m⟩).trans
    ((LinearMap.finrank_maxGenEigenspace_zero_eq _).trans_le (Polynomial.natTrailingDegree_le_of_ne_zero (by rwa [charpoly_toLin'])))
theorem finrankStrictBound_13 (ln : n < l) {Y u : FlipCondition n ℤ_[l]} (id : u * u = u) {k ρ : ℕ} (a : totalDegreeIffEval Y ^ (k + 1) = totalDegreeIffEval u)
    (h : ∀ i ≤ ρ, (totalDegreeIffEval Y).charpoly.coeff i = 0) : ρ < finrank ℚ_[l] (LinearMap.ker (toLin' (up u))) := by
  have id' : totalDegreeIffEval u * totalDegreeIffEval u = totalDegreeIffEval u := by rw [← map_mul, id]
  have e1 := traceEqFinrank (u := up u) (by rw [← map_mul, id])
  have e2 := traceEqFinrank id'
  rw [← map_one up, ← map_sub, ← map_natCast (algebraMap ℤ_[l] ℚ_[l])] at e1
  rw [← map_one totalDegreeIffEval, ← map_sub] at e2
  have e3Impl := (AddMonoidHom.map_trace (PadicInt.toZMod (p := l)) (1 - u)).trans e2
  rw [Subtype.val_injective ((AddMonoidHom.map_trace (algebraMap ℤ_[l] ℚ_[l]) (1 - u)).trans e1), map_natCast,
    ZMod.natCast_eq_natCast_iff] at e3Impl
  rw [e3Impl.eq_of_lt_of_lt ((Submodule.finrank_le _).trans_lt (by simpa using ln)) ((Submodule.finrank_le _).trans_lt (by simpa using ln))]
  refine lt_of_lt_of_le ?_ (Submodule.finrank_mono (s := End.maxGenEigenspace (toLin' (totalDegreeIffEval Y)) 0) fun x m => ?_)
  · rw [LinearMap.finrank_maxGenEigenspace_zero_eq, charpoly_toLin']
    exact Polynomial.le_natTrailingDegree (charpoly_monic _).ne_zero fun i m => h i (Nat.lt_succ_iff.1 m)
  · obtain ⟨j, hj⟩ := (End.mem_maxGenEigenspace _ _ _).1 m
    rw [zero_smul, sub_zero] at hj
    rw [← IsIdempotentElem.pow_succ_eq j id', ← a, ← pow_mul, toLin'_pow]
    exact End.pow_map_zero_of_le (by nlinarith) hj

omit [Fact l.Prime] in
theorem isNilpotentInProof_20 {K : Type} [Field K] [CharZero K] {X H : FlipCondition n K} (h : X * H - H * X = X) : IsNilpotent X := by
  by_contra nn
  refine Set.infinite_of_injective_forall_mem (Nat.cast_injective (R := K)) (fun j => End.hasEigenvalue_of_hasEigenvector
    (x := X ^ j) ⟨End.mem_eigenspace_iff.2 ?_, fun z => nn ⟨j, z⟩⟩)
    (End.finite_hasEigenvalue (LinearMap.mulRight K H - LinearMap.mulLeft K H))
  show X ^ j * H - H * X ^ j = _
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, mul_assoc, eq_add_of_sub_eq h, mul_add, ← mul_assoc, eq_add_of_sub_eq ih, Nat.cast_succ, add_smul,
      one_smul, add_mul, smul_mul_assoc, mul_assoc]; abel

omit [Fact l.Prime] in
theorem mulEqY_4 {k : Type} [Field k] (u : (isKillingDistinct L k).det ≠ 0) {P : FlipCondition n k} (id : P * P = P) (mulBoundInProof : Pᵀ * isKillingDistinct L k = isKillingDistinct L k * P) {y : MatrixMvPolynomialCondition n k}
    (m : P *ᵥ y = y) (c : ad L k y * P = P * ad L k y) (nil : IsNilpotent (ad L k y)) : ∃ h, (ad L k y * P) *ᵥ h = y := by
  by_contra f
  have kf : ∀ x y, (P *ᵥ x) ⬝ᵥ isKillingDistinct L k *ᵥ y = x ⬝ᵥ isKillingDistinct L k *ᵥ P *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, mulBoundInProof]
  obtain ⟨φ, p, q⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range (ad L k y * P).mulVecLin) f inferInstance
  obtain ⟨z, hz⟩ : ∃ z, ∀ x, x ⬝ᵥ isKillingDistinct L k *ᵥ z = φ x := ⟨(isKillingDistinct L k)⁻¹ *ᵥ fun i => φ (Pi.single i 1), fun x => by
    rw [mulVec_mulVec, mul_nonsing_inv _ u.isUnit, one_mulVec]
    exact ((congrArg φ (pi_eq_sum_univ' x)).trans (by simp only [map_sum, map_smul]; rfl)).symm⟩
  have e : ad L k y *ᵥ P *ᵥ z = 0 := yEqZero_7 u fun x => by
    rw [← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, ← kf, mulVec_mulVec, ← c, hz]
    exact q.le ⟨_, ⟨x, rfl⟩, rfl⟩
  have e' := mulIdentity_3 (L := L) y (P *ᵥ z)
  rw [e, valueEqZero, eq_comm, sub_eq_zero] at e'
  refine p ?_
  rw [← hz, ← m, kf, traceIdentity]
  exact (isNilpotent_trace_of_isNilpotent (Commute.isNilpotent_mul_right e' nil)).eq_zero

variable {π : FlipCondition n ℚ_[l]} {V : adjoinFiniteDimensional n ℚ_[l]}
theorem mulIdentity_963 (u : (isKillingDistinct L ℚ_[l]).det ≠ 0) (h : diagonalFMembership L π V) {y : MatrixMvPolynomialCondition n ℚ_[l]} (m : ∀ x ∈ V, ad L ℚ_[l] y *ᵥ x ∈ V) :
    ad L ℚ_[l] y * π = π * ad L ℚ_[l] y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← xIdentity_50 h (m _ (aevalIdentityMembership_5 h x)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact yEqZero_7 u fun w => by
    rw [← vecMulTransposeDotProductMulVecEq_2 h, ← neg_eq_zero, ← vecMulTransposeDotProductMulVecEq, ← xIdentity_50 h (m _ (aevalIdentityMembership_5 h w)), vecMulTransposeDotProductMulVecEq_2 h, mulVec_sub π, xIdentity_50 h (aevalIdentityMembership_5 h x), sub_self,
      mulVec_zero, dotProduct_zero]

theorem isNilpotentDistinct (ln : n < l) (u1 : ‖(isKillingDistinct L ℚ_[l]).det‖ = 1) (h : diagonalFMembership L π V) {y : MatrixMvPolynomialCondition n ℚ_[l]} (m : y ∈ V) (n1 : ‖y‖ = 1) {k : ℕ}
    (t : ‖ad L ℚ_[l] y ^ (k + 1)‖ < 1) : ∃ x ∈ V, ∃ z ∈ V, ad L ℚ_[l] x *ᵥ z ≠ 0 ∧ IsNilpotent (ad L ℚ_[l] (ad L ℚ_[l] x *ᵥ z)) := by
  have c := mulIdentity_963 (norm_ne_zero_iff.1 (u1.trans_ne one_ne_zero)) h (h.2.2.2.2 y m)
  obtain ⟨x, valuationBound, casesZero, d⟩ : ∃ x ∈ V, ‖x‖ ≤ 1 ∧ ‖(ad L ℚ_[l] x - 1) *ᵥ y‖ < 1 := by
    have f := xIdentity_50 h m
    obtain ⟨P, rfl⟩ := existsElimSingle ((normIff zero_le_one).1 h.1)
    obtain ⟨y, rfl⟩ := algebraMapEqX_5 n1.le
    rw [← algebraMapIdentity_2] at c t
    obtain ⟨x, hx⟩ := mulEqY_4 (L := L) (P := totalDegreeIffEval P) (y := fun i => PadicInt.toZMod (y i)) (by
        rw [← mapMatrixIdentity_6 (PadicInt.toZMod (p := l)), ← RingHom.map_det, Ne, padicIntIffAlgebraMap, RingHom.map_det, mapMatrixIdentity_6, u1]; exact lt_irrefl 1)
      (by rw [← map_mul, injectiveInProof_26 ((map_mul _ _ _).trans h.2.1)]) (by
        have placeValuationIdentity : Pᵀ * isKillingDistinct L ℤ_[l] = isKillingDistinct L ℤ_[l] * P := injectiveInProof_26 (by rw [map_mul, map_mul, mapMatrixIdentity_6]; exact h.2.2.1)
        have := congrArg totalDegreeIffEval placeValuationIdentity
        rw [map_mul, map_mul, mapMatrixIdentity_6] at this
        exact this)
      (by rw [mapMatrixIdentity, show P *ᵥ y = y from funext fun i => Subtype.val_injective (congrFun ((mapMatrixIdentity _ P y).symm.trans f) i)])
      (by rw [← algebraMapIdentity_2, ← map_mul, ← map_mul, injectiveInProof_26 ((map_mul _ _ _).trans (c.trans (map_mul _ _ _).symm))])
      ⟨k + 1, by rw [← algebraMapIdentity_2, ← map_pow, toFinsetIdentity_2 (B := 0) (by rwa [map_zero, sub_zero, map_pow]), map_zero]⟩
    choose x' hx' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (x i)
    rw [← funext hx', ← algebraMapIdentity_2, ← map_mul, mapMatrixIdentity] at hx
    refine ⟨_, neg_mem (aevalIdentityMembership_5 h _), (norm_neg _).trans_le ((normBoundInProof_3 ((normIff zero_le_one).1 h.1) _).trans (normGtAlgebraMap x')), ?_⟩
    rw [sub_mulVec, one_mulVec, matrixMapNegEq, neg_mulVec, ← mulVecDotProductEq, mulVec_mulVec, ← algebraMapIdentity_2, ← map_mul, mapMatrixIdentity]
    exact (pi_norm_lt_iff one_pos).2 fun i => by
      rw [Pi.sub_apply, ← map_sub, ← padicIntIffAlgebraMap, map_sub, congrFun hx i, sub_self]
  have hColIdentityIdentity := (addGt_3 (L := L) x).trans casesZero
  obtain ⟨Q, hMulLeQ, mQ, countableAlgebraicNumbers, id, -, cl⟩ := mulEqCard (submatrixIdentity_3 hColIdentityIdentity E.IsRegularIsAdicCompleteCondition.matrixEqN)
  have sAImpl : ad L ℚ_[l] x - 1 ∈ adjoinLeSubmodule V := sub_mem (h.2.2.2.2 x valuationBound) (one_mem _)
  obtain ⟨z, hz⟩ : ∃ z, z = y - ((ad L ℚ_[l] x - 1) * Q) *ᵥ y := ⟨_, rfl⟩
  have z0 : z ≠ 0 := fun e => by
    rw [hz, sub_eq_zero, countableAlgebraicNumbers, ← mulVec_mulVec] at e
    exact (n1.symm.trans_le ((congrArg norm e).trans_le (normBoundInProof_3 hMulLeQ _))).not_gt d
  have zeroLocusGt := (cl z).1 (by rw [hz, mulVec_sub, mulVec_mulVec, id, sub_self])
  rw [map_sub, toLin'_one, ← End.one_eq_id, ← one_smul ℚ_[l] (1 : End _ _)] at zeroLocusGt
  exact ⟨x, valuationBound, z, hz ▸ sub_mem m (mul_mem sAImpl (mQ (adjoinLeSubmodule V).toSubmodule fun k => (adjoinLeSubmodule V).pow_mem sAImpl k) y m), fun e => (zeroLocusGt.mulEqDiagonal_2 (c := -1) (by simp [e]) z0).ne
    (by simp), n, isNilpotentInProof ln casesZero (zeroLocusGt.map ((Commute.refl _).sub_left ((Commute.one_left _).smul_left _)) (toLinInProof casesZero))⟩

theorem padicIntDistinct {d m : ℕ} {F : MvPolynomial (Fin d) ℤ_[l]} (hom : F.IsHomogeneous m) (m0 : m ≠ 0) (h : m < d) :
    ∃ c : Fin d → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ PadicInt.toZMod (MvPolynomial.eval c F) = 0 := by
  classical
  replace hom := hom.map (PadicInt.toZMod (p := l))
  have z0 : MvPolynomial.eval (0 : Fin d → ZMod l) (MvPolynomial.map (PadicInt.toZMod (p := l)) F) = 0 := by
    rw [MvPolynomial.eval_zero]; exact hom.coeff_eq_zero (d := 0) (by simpa using m0.symm)
  have natDegreeBound := char_dvd_card_solutions l (hom.totalDegree_le.trans_lt (h.trans_eq (Fintype.card_fin d).symm))
  obtain ⟨⟨c, hc⟩, c0⟩ := Fintype.exists_ne_of_one_lt_card ((Fact.out : l.Prime).one_lt.trans_le (Nat.le_of_dvd
    (Fintype.card_pos_iff.2 ⟨⟨0, z0⟩⟩) natDegreeBound)) ⟨0, z0⟩
  choose c' hc' using fun i => ZMod.ringHom_surjective (PadicInt.toZMod (p := l)) (c i)
  obtain rfl : (fun i => PadicInt.toZMod (c' i)) = c := funext hc'
  refine ⟨c', fun e => c0 (Subtype.ext e), Eq.trans ?_ hc⟩
  rw [MvPolynomial.eval_map]
  exact MvPolynomial.eval₂_comp _ _ _
theorem toLinInProof_3 {h x y : MatrixMvPolynomialCondition n ℚ_[l]} (n1 : ‖h‖ ≤ 1) (a : submoduleResidueField (toLin' (ad L ℚ_[l] h)) x) (b : submoduleResidueField (toLin' (ad L ℚ_[l] h)) y) :
    submoduleResidueField (toLin' (ad L ℚ_[l] h)) (ad L ℚ_[l] x *ᵥ y) := by simpa using toLinInProof_2 n1 (c := 0) (by simp) a (by simpa using b)

set_option maxHeartbeats 1000000 in
theorem finrankStrongInductionOn : DetDiagonalFMembershipCondition_2 := by
  rintro n L l _ ⟨J, hJImpl⟩ ln u1 π V h
  induction hd : finrank ℚ_[l] V using Nat.strong_induction_on generalizing π V with
  | _ d ih =>
  intro sumLeMul
  by_contra no
  have u := detNeZero (R := ℚ_[l]) hJImpl
  obtain ⟨V', hV'⟩ : ∃ V', V' = Submodule.span ℚ_[l] {w | ∃ a ∈ V, ∃ b ∈ V, w = ad L ℚ_[l] a *ᵥ b} := ⟨_, rfl⟩
  have le : V' ≤ V := hV' ▸ Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact h.2.2.2.2 a p b q)
  have colIdentity : ∀ a ∈ V, ∀ b ∈ V, ad L ℚ_[l] a *ᵥ b ∈ V' := fun a p b q => hV' ▸ Submodule.subset_span ⟨a, p, b, q, rfl⟩
  obtain ⟨P, rfl⟩ := existsElimSingle ((normIff zero_le_one).1 h.1)
  obtain ⟨j, hj⟩ : ∃ j : MatrixMvPolynomialCondition n ℤ_[l] →ₗ[ℤ_[l]] MatrixMvPolynomialCondition n ℚ_[l], ∀ x, j x = fun i => algebraMap ℤ_[l] ℚ_[l] (x i) :=
    ⟨(Algebra.linearMap ℤ_[l] ℚ_[l]).compLeft _, fun _ => rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : Submodule ℤ_[l] (MatrixMvPolynomialCondition n ℤ_[l]), ∀ x, x ∈ N ↔ j x ∈ V' := ⟨(V'.restrictScalars _).comap j, fun _ => Iff.rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : N →ₗ[ℤ_[l]] End ℤ_[l] (MatrixMvPolynomialCondition n ℤ_[l]), ∀ x, φ x = toLin' (ad L ℤ_[l] x.1 * P) :=
    ⟨(toLin' (R := ℤ_[l]) (m := Fin n) (n := Fin n)).toLinearMap ∘ₗ LinearMap.mulRight _ P ∘ₗ matrixInProof_14 L ℤ_[l] ∘ₗ N.subtype, fun _ => rfl⟩
  let b := finBasis ℤ_[l] N
  have ev : ∀ c i, MvPolynomial.eval c ((φ.polyCharpoly b).coeff i) = (ad L ℤ_[l] (b.equivFun.symm c).1 * P).charpoly.coeff i :=
    fun c i => by
    have := φ.polyCharpoly_coeff_eval b (b.equivFun.symm c) i
    rwa [hφ, charpoly_toLin', ← b.equivFun_apply, LinearEquiv.apply_symm_apply] at this
  have gen : ∀ c₀, ∃ c, finrank ℚ_[l] (LinearMap.ker (toLin' (ad L ℚ_[l] (j (b.equivFun.symm (c₀ + (l : ℤ_[l]) ^ 3 • c)).1) * up P))) ≤
      φ.nilRank := fun c₀ => by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero b (MvPolynomial.funext_set (fun i => Set.range fun t => c₀ i + (l : ℤ_[l]) ^ 3 * t)
      (fun i => Set.infinite_range_of_injective fun s t e => mul_left_cancel₀ (pow_ne_zero 3 (Nat.cast_ne_zero.2
        (Fact.out : l.Prime).ne_zero)) (add_left_cancel e)) fun x m => ?_)
    choose c hc using fun i => m i trivial
    obtain rfl : c₀ + (l : ℤ_[l]) ^ 3 • c = x := funext hc
    rw [map_zero, ev]
    refine by_contra fun k => (z c).not_ge (finrankBound_38 ?_)
    rw [hj, ← algebraMapIdentity_2, ← map_mul, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map]
    exact fun e => k (Subtype.val_injective e)
  have rk : finrank ℚ_[l] V' ≤ finrank ℤ_[l] N := (Submodule.finrank_mono (t := Submodule.span ℚ_[l] (Set.range fun i => j (b i).1))
    fun x m => by
      obtain ⟨k, hk⟩ := (evalEqZero_8 (l := l) ‖x‖ one_pos).exists
      obtain ⟨y, hy⟩ := algebraMapEqX_5 (x := (l : ℚ_[l]) ^ k • x) (by rw [norm_smul, norm_pow]; exact hk.le)
      rw [← hj] at hy
      have := congrArg (j ∘ₗ N.subtype) (b.sum_repr ⟨y, (hN y).2 (hy ▸ V'.smul_mem _ m)⟩)
      rw [map_sum] at this
      refine (Submodule.smul_mem_iff _ (pow_ne_zero k (analyticAtInProof (l := l)))).1 ((this.trans hy) ▸ sum_mem fun i _ => ?_)
      rw [map_smul]
      exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin _))
  have dg : n - φ.nilRank < finrank ℤ_[l] N := by
    obtain ⟨c, hc⟩ := gen 0
    have valuationBound := (hN _).1 (b.equivFun.symm (0 + (l : ℤ_[l]) ^ 3 • c)).2
    generalize j _ = x at hc valuationBound
    have e := (toLin' (ad L ℚ_[l] x * up P)).finrank_range_add_finrank_ker
    have lt := Submodule.finrank_lt_finrank_of_lt (s := LinearMap.range (toLin' (ad L ℚ_[l] x * up P))) (t := V') (lt_of_le_not_ge
      (by rintro _ ⟨w, rfl⟩; rw [toLin'_apply, ← mulVec_mulVec]; exact colIdentity x (le valuationBound) _ (aevalIdentityMembership_5 h w)) fun ge => by
        obtain ⟨w, hw⟩ := ge valuationBound
        rw [toLin'_apply, ← mulVec_mulVec] at hw
        refine no ⟨x, le valuationBound, _, aevalIdentityMembership_5 h w, fun z => ?_, hw.symm ▸ isNilpotentInProof_20 ((mulIdentity_3 x _).symm.trans (congrArg _ hw))⟩
        obtain ⟨a, p, q⟩ := sumLeMul
        refine q fun b' r => ?_
        obtain ⟨w', hw'⟩ := ge (colIdentity a p b' r)
        rw [← hw, z, valueEqZero, zero_mul, map_zero] at hw'
        exact hw'.symm)
    rw [finrank_fin_fun] at e
    have d0 : 0 < finrank ℤ_[l] N := (Nat.zero_le _).trans_lt (lt.trans_le rk)
    exact (Nat.sub_lt_iff_lt_add' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))).2
      (e.symm.trans_lt ((Nat.add_lt_add_of_lt_of_le (lt.trans_le rk) hc).trans_eq (add_comm _ _)))
  have hom := (φ.polyCharpoly_coeff_isHomogeneous b φ.nilRank (n - φ.nilRank) (by
    rw [finrank_fin_fun]; exact Nat.add_sub_cancel' (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _))))
  obtain ⟨c, c0, hc⟩ : ∃ c : _ → ℤ_[l], (fun i => PadicInt.toZMod (c i)) ≠ 0 ∧ (φ.nilRank = n ∨
      PadicInt.toZMod (MvPolynomial.eval c ((φ.polyCharpoly b).coeff φ.nilRank)) = 0) := by
    by_cases z : n - φ.nilRank = 0
    · exact ⟨1, fun e => one_ne_zero ((map_one _).symm.trans (congrFun e ⟨0, z ▸ dg⟩)), .inl (le_antisymm
        (φ.nilRank_le_finrank.trans_eq (finrank_fin_fun _)) (Nat.sub_eq_zero_iff_le.1 z))⟩
    exact (padicIntDistinct hom z dg).imp fun _ k => ⟨k.1, .inr k.2⟩
  obtain ⟨c', hc'⟩ := gen c
  rw [ev] at hc
  rw [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, map_add, map_smul] at hc'
  have lo := φ.nilRank_le_natTrailingDegree_charpoly (b.equivFun.symm c)
  rw [hφ, charpoly_toLin'] at lo
  obtain ⟨⟨w, toSubmoduleInProof_3⟩, hw⟩ : ∃ w, w = b.equivFun.symm c' := ⟨_, rfl⟩
  obtain ⟨⟨Y, divisorsImageInr⟩, hY⟩ : ∃ w, w = b.equivFun.symm c := ⟨_, rfl⟩
  rw [← hY] at hc hc' lo
  rw [← hw] at hc'
  have my := (hN Y).1 divisorsImageInr
  have n1 : ‖j Y‖ = 1 := le_antisymm (hj Y ▸ normGtAlgebraMap Y) (not_lt.1 fun lt => c0 (by
    rw [hj] at lt
    have hMulEqMulLtOfLtOneLeft := (pi_norm_lt_iff one_pos).1 lt
    choose t ht using fun i => (PadicInt.norm_lt_one_iff_dvd (Y i)).1 (hMulEqMulLtOfLtOneLeft i)
    obtain rfl : Y = (l : ℤ_[l]) • t := funext ht
    rw [map_smul, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], V'.smul_mem_iff analyticAtInProof] at my
    have := congrArg b.equivFun (show (l : ℤ_[l]) • (⟨t, (hN t).2 my⟩ : N) = _ from hY)
    rw [LinearEquiv.apply_symm_apply, map_smul] at this
    exact funext fun i => by simp [← this]))
  have mvPolynomialInProof_12 : up (ad L ℤ_[l] Y) = ad L ℚ_[l] (j Y) := hj Y ▸ algebraMapIdentity_2 _ Y
  generalize j Y = y at *
  have ny := (addGt_3 (L := L) y).trans n1.le
  have subIffAsIdeal := mulIdentity_963 u h (h.2.2.2.2 y (le my))
  obtain ⟨Q, hMulLeQ, mQ, countableAlgebraicNumbers, id, ⟨k, hk⟩, cl⟩ := mulEqCard ((nlImpl ny _).trans ny)
  have c2 : Commute (ad L ℚ_[l] y * ad L ℚ_[l] y) (up P) := Commute.mul_left subIffAsIdeal subIffAsIdeal
  have countablePolynomial : Commute Q (up P) := (mQ (nonUnitalSubalgebra (up P) 0).toSubmodule fun k => ⟨c2.pow_left k, mul_zero _⟩).1
  have subIsSymm : (ad L ℚ_[l] y * ad L ℚ_[l] y)ᵀ * isKillingDistinct L ℚ_[l] = isKillingDistinct L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) := by
    rw [transpose_mul, mul_assoc, mulIdentity_13, mul_neg, ← mul_assoc, mulIdentity_13, neg_mul, neg_neg, mul_assoc]
  have sQ : Qᵀ * isKillingDistinct L ℚ_[l] = isKillingDistinct L ℚ_[l] * Q := mQ (LinearMap.eqLocus (LinearMap.mulRight _ (isKillingDistinct L ℚ_[l]) ∘ₗ
    (transposeLinearEquiv _ _ _ _).toLinearMap) (LinearMap.mulLeft _ (isKillingDistinct L ℚ_[l]))) fun k =>
      show ((ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k)ᵀ * isKillingDistinct L ℚ_[l] = isKillingDistinct L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y) ^ k by
        rw [transpose_pow]
        exact (SemiconjBy.pow_right (a := isKillingDistinct L ℚ_[l]) (x := ad L ℚ_[l] y * ad L ℚ_[l] y) subIsSymm.symm k).eq.symm
  have hContinuousEqContinuousOfFinite : ∀ x, (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) *ᵥ x = 0 ↔ submoduleResidueField (toLin' (ad L ℚ_[l] y)) x := fun x => (cl x).trans (by
    rw [toLin'_mul]
    exact ⟨fun a => subringIdentity_3 (m := 2) (toLinInProof n1.le) (by rw [pow_two]; exact a), fun a => a.mul (Commute.refl _) (toLinInProof n1.le)⟩)
  have sU : (ad L ℚ_[l] y * ad L ℚ_[l] y * Q)ᵀ * isKillingDistinct L ℚ_[l] = isKillingDistinct L ℚ_[l] * (ad L ℚ_[l] y * ad L ℚ_[l] y * Q) := by
    rw [transpose_mul, mul_assoc, subIsSymm, ← mul_assoc, sQ, mul_assoc, ← countableAlgebraicNumbers]
  have cUImpl := c2.mul_left countablePolynomial
  obtain ⟨U, hU⟩ := existsElimSingle ((nlImpl ((nlImpl ny _).trans ny) Q).trans hMulLeQ)
  have k1Impl : ∀ x, ad L ℚ_[l] y *ᵥ x = 0 → up U *ᵥ x = 0 := fun x e => by
    rw [hU, countableAlgebraicNumbers, ← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero, mulVec_zero]
  have k2Impl : ∀ x, ad L ℚ_[l] y *ᵥ (ad L ℚ_[l] y * Q) *ᵥ x = up U *ᵥ x := fun x => by rw [hU, mulVec_mulVec, mul_assoc]
  have sz : ∀ x ∈ V, (ad L ℚ_[l] y * Q) *ᵥ x ∈ V := fun x m => by
    rw [← xIdentity_50 h m, mulVec_mulVec, (Commute.mul_left subIffAsIdeal countablePolynomial).eq, ← mulVec_mulVec]; exact aevalIdentityMembership_5 h _
  rw [← hU] at id hk hContinuousEqContinuousOfFinite sU cUImpl
  obtain ⟨E, hE⟩ : ∃ E : adjoinFiniteDimensional n ℚ_[l], ∀ x, x ∈ E ↔ x ∈ V ∧ up U *ᵥ x = 0 := ⟨V ⊓ LinearMap.ker (up U).mulVecLin, fun _ => Iff.rfl⟩
  have matrixSumApply : ∀ x ∈ V, x - up U *ᵥ x ∈ E := fun x m => (hE _).2 ⟨sub_mem m (k2Impl x ▸ h.2.2.2.2 y (le my) _ (sz x m)), by
    rw [mulVec_sub, mulVec_mulVec, id, sub_self]⟩
  by_cases all : V ≤ E
  · obtain ⟨k, hk⟩ := normLtOne_11 ln n1.le (hV' ▸ my) fun x m => (hContinuousEqContinuousOfFinite x).1 ((hE x).1 (all m)).2
    exact no (isNilpotentDistinct ln u1 h (le my) n1 hk)
  have MvPolynomialCardCondition_5 : E ≤ V := fun x m => ((hE x).1 m).1
  by_cases differentiableOnIdentity : ∃ x ∈ E, ¬ E ≤ kroneckerMapEqTrace L x
  · have c1 : Commute (1 - up U) (up P) := (Commute.one_left _).sub_left cUImpl
    obtain ⟨x, p, z, q, r⟩ := ih _ (hd ▸ Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge MvPolynomialCardCondition_5 all)) ((1 - up U) * up P) E
      ⟨(normIff zero_le_one).2 ((nlImpl (submatrixIdentity_3 PureShimura.E.IsRegularIsAdicCompleteCondition.matrixEqN (normIffSubalgebra.2 fun i j => (U i j).2)) _).trans ((normIff zero_le_one).1 h.1)),
        IsIdempotentElem.mul_of_commute c1 (IsIdempotentElem.one_sub id) h.2.1,
        by rw [transpose_mul, mul_assoc, transpose_sub, transpose_one, sub_mul, one_mul, sU, ← mul_one_sub, ← mul_assoc, h.2.2.1,
          mul_assoc, c1.eq], le_antisymm (by
          rintro _ ⟨x, rfl⟩
          rw [mulVecLin_apply, ← mulVec_mulVec, sub_mulVec, one_mulVec]; exact matrixSumApply _ (aevalIdentityMembership_5 h x)) fun x m => ⟨x, by
          rw [mulVecLin_apply, ← mulVec_mulVec, xIdentity_50 h (MvPolynomialCardCondition_5 m), sub_mulVec, one_mulVec, ((hE x).1 m).2, sub_zero]⟩,
        fun a p a' q => (hE _).2 ⟨h.2.2.2.2 a (MvPolynomialCardCondition_5 p) a' (MvPolynomialCardCondition_5 q), (hContinuousEqContinuousOfFinite _).2
          (toLinInProof_3 n1.le ((hContinuousEqContinuousOfFinite a).1 ((hE a).1 p).2) ((hContinuousEqContinuousOfFinite a').1 ((hE a').1 q).2))⟩⟩ rfl differentiableOnIdentity
    exact no ⟨x, MvPolynomialCardCondition_5 p, z, MvPolynomialCardCondition_5 q, r⟩
  push Not at differentiableOnIdentity
  have cardInProof_2 : V ⊓ kroneckerMapEqTrace L y = E := le_antisymm (fun x m => (hE x).2 ⟨m.1, k1Impl x m.2⟩) (le_inf MvPolynomialCardCondition_5 (differentiableOnIdentity y ((hE y).2 ⟨le my, k1Impl y (valueEqZero_5 y)⟩)))
  obtain ⟨v, ⟨hvImpl, ev⟩, -⟩ := mulVecLinLeNorm (b := 1) (le my) (add_mem (le my) (V.smul_of_tower_mem ((l : ℤ_[l]) ^ 3) (le ((hN w).1 toSubmoduleInProof_3)))) h.2.2.2.2
    le_rfl n1.le (cardInProof_2.symm ▸ differentiableOnIdentity) (fun x m => ⟨_, sz x m, (normBoundInProof_3 ((nlImpl ny Q).trans hMulLeQ) x).trans_eq (one_mul _).symm,
      k2Impl x ▸ (cardInProof_2.ge (matrixSumApply x m)).2⟩) (by
      rw [one_pow, one_mul, add_sub_cancel_left, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[l], norm_smul,
        Nat.cast_pow, norm_pow]
      exact mul_le_of_le_one_right (by positivity) (hj w ▸ normGtAlgebraMap w))
  have comapIffValuation := (subIffNonUnitalAlgebra (π' := 0) hvImpl fun x m => ⟨mulIdentity_963 u h (h.2.2.2.2 x m), mul_zero _⟩).2.1
  have le2Impl : finrank ℚ_[l] (LinearMap.ker (toLin' (up (U * P)))) ≤ φ.nilRank := ((finrankIdentity_12 (f := v) fun x _ e =>
    norm_le_zero_iff.1 ((normBoundInProof_72 hvImpl x).trans_eq (by rw [e, norm_zero]))).symm.trans_le (Submodule.finrank_mono (by
      rintro _ ⟨x, m, rfl⟩
      have := (ev.le ⟨_, cardInProof_2.ge ((hE _).2 ⟨aevalIdentityMembership_5 h x, (mulVec_mulVec _ _ _).trans (map_mul up U P ▸ m)⟩), rfl⟩).2
      rw [mulVecLin_apply, mulVec_mulVec, comapIffValuation, ← mulVec_mulVec] at this
      rw [LinearMap.mem_ker, toLin'_apply, ← mulVec_mulVec]
      exact iffAndCongrLeftMulVecMulVec.1 this))).trans hc'
  have powEqEquivPerm : U * P * (U * P) = U * P := injectiveInProof_26 (by
    simp only [map_mul]; exact IsIdempotentElem.mul_of_commute cUImpl id h.2.1)
  have a2 : totalDegreeIffEval (ad L ℤ_[l] Y * P) ^ (2 * k + 1 + 1) = totalDegreeIffEval (U * P) := by
    rw [← map_pow]
    refine toFinsetIdentity_2 ?_
    rw [map_pow, map_mul, map_mul, mvPolynomialInProof_12, Commute.mul_pow subIffAsIdeal, IsIdempotentElem.pow_succ_eq _ h.2.1, ← sub_mul,
      show 2 * k + 1 + 1 = 2 * (k + 1) from rfl, pow_mul, pow_two]
    exact (finrankEqProd ((normIff zero_le_one).1 h.1) _).trans_lt hk
  have co : ∀ i < φ.nilRank, (totalDegreeIffEval (ad L ℤ_[l] Y * P)).charpoly.coeff i = 0 := fun i m => by
    rw [RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (m.trans_le lo),
      map_zero]
  rcases hc with hc | hc
  · obtain ⟨x, p, q⟩ := SetLike.not_le_iff_exists.1 all
    have n0 : n ≠ 0 := by rintro rfl; exact q (Subsingleton.elim 0 x ▸ zero_mem E)
    have lt := finrankStrictBound_13 ln powEqEquivPerm a2 (ρ := n - 1) fun i m => co i (by omega)
    have := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (toLin' (up (U * P)))) (le_antisymm (Submodule.finrank_le _)
      (by rw [finrank_fin_fun]; exact (by omega : n ≤ n - 1 + 1).trans lt))
    exact q ((hE x).2 ⟨p, by rw [← xIdentity_50 h p, mulVec_mulVec, ← map_mul]; exact this.ge (x := x) trivial⟩)
  · exact (finrankStrictBound_13 ln powEqEquivPerm a2 fun i m => m.eq_or_lt.elim (fun e => by
      rw [e, RingHom.mapMatrix_apply, charpoly_map, Polynomial.coeff_map, hc]) (co i)).not_ge le2Impl

end PureShimura.GaloisRepresentations.A
