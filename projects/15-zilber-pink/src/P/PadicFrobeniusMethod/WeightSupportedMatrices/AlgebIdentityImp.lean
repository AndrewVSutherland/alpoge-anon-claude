import P.PadicFrobeniusMethod.WeightSupportedMatrices.PderivEqTotalDegree
set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition
open Matrix MvPowerSeries FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)

variable {n l p : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A : Type} [CommRing A]

theorem matrixLogIdentity_3 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : MatrixMvPolynomialCondition n A) :
    ad H.L A (matrixLog_2 p H μ A *ᵥ x) * matrixLog_2 p H μ A = (p : A) • matrixLog_2 p H μ A * ad H.L A x := by
  rw [matrixLog_2, ← diagonal_smul]
  refine (matrixMembership (μ := μ) _ _ _ (fun q i j e => ?_) x).symm
  have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
  rw [Pi.smul_apply, smul_eq_mul, ← pow_succ', ← pow_add]; congr 1; omega
theorem derivationSubmoduleIdentity_7 (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (x : MatrixMvPolynomialCondition n A) :
    derivationSubmodule p H μ A * ad H.L A (matrixLog_2 p H μ A *ᵥ x) = (p : A) • ad H.L A x * derivationSubmodule p H μ A := by
  ext i j
  simp only [derivationSubmodule, matrixLog_2, mul_diagonal, diagonal_mul, sumIdentity_18, mulVec_diagonal, Finset.mul_sum, Finset.sum_mul, Matrix.smul_apply,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases z : H.L.c q i j = 0
  · simp [z]
  have e : H.wt i ⬝ᵥ μ = H.wt q ⬝ᵥ μ + H.wt j ⬝ᵥ μ := by rw [H.grImpl q j i z, add_dotProduct]
  have : (p : A) ^ (1 - H.wt i ⬝ᵥ μ).toNat * p ^ (1 + H.wt q ⬝ᵥ μ).toNat = p * p ^ (1 - H.wt j ⬝ᵥ μ).toNat := by
    have := abs_le.1 (w i); have := abs_le.1 (w j); have := abs_le.1 (w q)
    rw [← pow_succ', ← pow_add]; congr 1; omega
  linear_combination (x q * H.L.c q i j) * this
theorem diagonalEqZero_3 (d : Derivation ℤ A A) (k : Fin n → ℕ) : (diagonal fun i => (p : A) ^ k i).map d = 0 := by
  ext i j
  rw [map_apply, diagonal_apply]
  split_ifs
  · rw [← Nat.cast_pow]; exact d.map_natCast _
  · exact map_zero d
theorem cardGtElim (G : TwoFamGenSymData H μ A) (d : Derivation ℤ A A) {Z : MatrixMvPolynomialCondition n A} (a : SubmoduleCondition H μ Λ Z) (b : SubmoduleCondition H μ Λ (d ∘ Z)) :
    (ex H Z).map d = ex H Z * ad H.L A (d ∘ Z) := by
  have h0 : d (Ring.inverse 2) = 0 := by
    have := congrArg d G.starIdentity
    rw [d.leibniz, d.map_one_eq_zero, show d 2 = 0 from d.map_natCast 2, smul_zero, zero_add, smul_eq_mul] at this
    rw [← one_mul (d _), ← G.starIdentity, mul_assoc, this, mul_zero]
  have h1 : (ex H Z).map d = (ad H.L A Z).map d + Ring.inverse (2 : A) • (ad H.L A Z * ad H.L A Z).map d := by
    ext i j
    simp [ex, sq, h0, one_apply, apply_ite d]
  have h2 := L.mulIdentity_3 (L := H.L) Z (d ∘ Z)
  rw [G.differentiableOnIdentity a b, L.valueEqZero, eq_comm, sub_eq_zero] at h2
  rw [h1, mulEqAdd_6, sumIdentityMulCommEq, ← h2, ← two_smul A, smul_smul, G.starIdentity, one_smul, ex, add_mul, add_mul, one_mul, smul_mul_assoc, sq,
    mul_assoc, G.triImpl a a b, smul_zero, add_zero]
theorem powIdentity_297 (d : KillKillData A) (k : ℕ) {a b c f g : A} (h0 : d a = 0) (h1 : d f = c * b * g) : d (a ^ k * f) = b * a ^ k * c * g := by
  rw [comapIdentity_11, powIdentity_99, h0, h1]; ring
theorem subsemiringDepMemOfEqOfMemMem {I : Ideal A} {v : MatrixMvPolynomialCondition n A} (M : FlipCondition n A) (i) (h : ∀ j, M i j ≠ 0 → v j ∈ I) : (M *ᵥ v) i ∈ I := by
  show ∑ j, M i j * v j ∈ I
  refine sum_mem fun j _ => ?_
  by_cases z : M i j = 0
  · simp [z]
  · exact I.mul_mem_left _ (h j z)

theorem algebIdentityImp : LiftBijectiveCondition := fun n l H s => (algebIdentity s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w A _ φ₀ G₀ h1 h2 h3 ⟨g₀, a₀, e₀⟩ => by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {c // H.wt c ⬝ᵥ μ = -1 ∧ H.wt c ∈ Λ}
  replace e := e.symm
  obtain ⟨φ, h, -⟩ := (finrankIdentityNeZero p m A φ₀ hp h1 h2).1
  have G : TwoFamGenSymData H μ (SubmoduleSystemMatrixCondition m A) := (hc.2 p μ hp cp w).2 _ _ (mvPolynomialIdentity_6 h1).2 (Ideal.mem_span_singleton_self _)
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
  have subringInProof_20 : IsAdicComplete (idealMvPowerSeries_5 (Fin m) A) (SubmoduleSystemMatrixCondition m A) := inferInstance
  have hLeTransIdentity_7 : ∀ i, (X i ^ (r + 1) : SubmoduleSystemMatrixCondition m A) ∈ idealMvPowerSeries_5 (Fin m) A := fun i => Ideal.pow_mem_of_mem _ (idealMembership_3 i) _ r.succ_pos
  have dX : ∀ i j, pderivEqTotalDegree i (X j : SubmoduleSystemMatrixCondition m A) = if i = j then 1 else 0 := fun i j => by
    rw [show pderivEqTotalDegree i (X j : SubmoduleSystemMatrixCondition m A) = _ from pderiv_X i j, Pi.single_apply]; simp only [eq_comm]
  have natStarIdentityGt : ∀ i j, pderivEqTotalDegree i (φ (X j)) = if i = j then ((r + 2 : ℕ) : SubmoduleSystemMatrixCondition m A) * X i ^ (r + 1) else 0 := fun i j => by
    rw [h.2.2.1, powIdentity_99, dX]
    split_ifs with z
    · subst z; simp
    · simp
  have polynomialDerivative_8 : ∀ i f, pderivEqTotalDegree i (φ f) = ((r + 2 : ℕ) : SubmoduleSystemMatrixCondition m A) * X i ^ (r + 1) * φ (pderivEqTotalDegree i f) := fun i f => by
    rw [sumIdentity_142 h hp _ (valueEqZero_137 i)]; simp only [natStarIdentityGt, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  let u : Fin m → MatrixMvPolynomialCondition n (SubmoduleSystemMatrixCondition m A) := fun i => Pi.single (e i).1 1
  have lieSubalgebraLieSpan : ∀ i, SubmoduleCondition H μ Λ (u i) := fun i c z => by
    obtain rfl : c = (e i).1 := by_contra fun y => z (Pi.single_eq_of_ne y _)
    exact (e i).2
  have du : ∀ i j c, pderivEqTotalDegree i (u j c) = 0 := fun i j c => by simp [u, Pi.single_apply, apply_ite (pderivEqTotalDegree i), valueEqZero_394]
  let Z : MatrixMvPolynomialCondition n (SubmoduleSystemMatrixCondition m A) := ∑ i, (X i : SubmoduleSystemMatrixCondition m A) • u i
  have locInProof_68 : SubmoduleCondition H μ Λ Z := fun c z => by
    obtain ⟨i, -, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((Finset.sum_apply c _ _).symm.trans_ne z)
    exact lieSubalgebraLieSpan i c (right_ne_zero_of_mul y)
  have derivationInProof_3 : ∀ i, pderivEqTotalDegree i ∘ Z = u i := fun i => funext fun c => by simp [Z, du, dX, comapIdentity_11]
  obtain ⟨g, hg⟩ : ∃ g, g = g₀.map C * ex H Z := ⟨_, rfl⟩
  have elimMono : DerivationSubmoduleDiagonalCondition H Λ g := hg ▸ addMemIsUnitNonsingInvIff (aevalIdentity_7 a₀ C) (G.submoduleIsUnitIffIsUnitDet locInProof_68)
  have dg : ∀ i, g.map (pderivEqTotalDegree i) = g * ad H.L _ (u i) := fun i => by
    rw [hg, mulEqAdd_6, cardGtElim G _ locInProof_68 (derivationInProof_3 i ▸ lieSubalgebraLieSpan i), derivationInProof_3, show (g₀.map C).map (pderivEqTotalDegree i) = 0 from Matrix.ext fun _ _ => valueEqZero_137 i _,
      zero_mul, zero_add, mul_assoc]
  set Q := matrixLog_2 (r + 2) H μ (SubmoduleSystemMatrixCondition m A) with hQ
  choose B hB using fun i => powIdentity_46 subringInProof_20 (fun v => (X i ^ (r + 1) : SubmoduleSystemMatrixCondition m A) • (g⁻¹ * Q) *ᵥ (φ ∘ v) - u i) fun k v v' z c => by
    rw [← Pi.sub_apply, sub_sub_sub_cancel_right, ← smul_sub, ← mulVec_sub]
    exact powMemO_2 (hLeTransIdentity_7 i) (subsemiringDepMemOfEqOfMemMem _ _ fun j _ => by simpa using powMembership_13 h hp (z j))
  have gBImpl : ∀ i, g *ᵥ (u i + B i) = (X i ^ (r + 1) : SubmoduleSystemMatrixCondition m A) • Q *ᵥ (φ ∘ B i) := fun i => by
    nth_rewrite 1 [← hB i]
    rw [add_sub_cancel, mulVec_smul, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet elimMono)]
  refine ⟨m, ⟨X, pderivEqTotalDegree, B, φ, derivationSubmodule _ H μ _ * g⟩, ⟨⟨mvPolynomialIdentity_6 h1, lift hp h2 h.2.2.1 h.2.2.2⟩,
    fun T _ I hI idealValuationSubring x τ hτ => etaleLam hp h2 h3.2 hI idealValuationSubring x τ hτ, dX, fun i c => not_imp_comm.1 fun z => ?_,
    fun i j c => ?_, ⟨e, ?_⟩, fun i => ?_, g, elimMono, rfl⟩, h, fun i => ⟨rfl, valueEqZero_137 i⟩, ?_⟩
  · refine isHausdorff subringInProof_20 fun k => ?_
    show B i c ∈ _
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [← hB i, Pi.sub_apply, show u i c = 0 from by_contra fun y => z (lieSubalgebraLieSpan i c y).2, sub_zero]
      refine powMemO_2 (hLeTransIdentity_7 i) (subsemiringDepMemOfEqOfMemMem _ _ fun j y => powMembership_13 h hp (ih j fun y' => z ?_))
      rw [hQ, matrixLog_2, mul_diagonal] at y
      simpa using add_mem ((isAlgebraicValuation elimMono).2 c j (left_ne_zero_of_mul y)) y'
  · show pderivEqTotalDegree i (B j c) - pderivEqTotalDegree j (B i c) = (ad H.L _ (B i) *ᵥ B j) c
    by_cases ijImpl : i = j
    · subst ijImpl
      have := congrFun (L.mulVecDotProductEq (L := H.L) (B i) (B i)) c
      rw [sub_self, ← one_mul ((ad H.L _ (B i) *ᵥ B i) c), ← G.starIdentity]
      rw [Pi.neg_apply] at this
      linear_combination -Ring.inverse (2 : SubmoduleSystemMatrixCondition m A) * this
    have D : ∀ i j, i ≠ j → g *ᵥ (ad H.L _ (u i) *ᵥ B j + pderivEqTotalDegree i ∘ B j) =
        (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : SubmoduleSystemMatrixCondition m A) : SubmoduleSystemMatrixCondition m A) • Q *ᵥ (φ ∘ pderivEqTotalDegree i ∘ B j) := fun i j ijImpl => by
      have := congrArg (pderivEqTotalDegree i ∘ ·) (gBImpl j)
      simp only [← mulVec_smul, hasDerivAtGt] at this
      rw [dg, show Q.map (pderivEqTotalDegree i) = 0 from diagonalEqZero_3 _ _, zero_mulVec, zero_add, ← mulVec_mulVec, ← mulVec_add, mulVec_add (ad _ _ _),
        G.differentiableOnIdentity (lieSubalgebraLieSpan i) (lieSubalgebraLieSpan j), zero_add] at this
      rwa [show pderivEqTotalDegree i ∘ (u j + B j) = pderivEqTotalDegree i ∘ B j from funext fun c => by simp [du],
        show pderivEqTotalDegree i ∘ ((X j ^ (r + 1) : SubmoduleSystemMatrixCondition m A) • φ ∘ B j) = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : SubmoduleSystemMatrixCondition m A) : SubmoduleSystemMatrixCondition m A) • φ ∘ pderivEqTotalDegree i ∘ B j
          from funext fun c => powIdentity_297 (pderivEqTotalDegree i) (r + 1) ((dX i j).trans (if_neg ijImpl)) (polynomialDerivative_8 i (B j c)), mulVec_smul] at this
    have E := L.MvPolynomialIsHomogeneousCondition.colIdentity elimMono.1.2 (u i + B i) (u j + B j)
    rw [gBImpl, gBImpl, L.matrixMapSmulEq, smul_mulVec, mulVec_smul, smul_smul, mulVec_mulVec _ _ Q, hQ, matrixLogIdentity_3 w, ← hQ, smul_mul_assoc,
      smul_mulVec, smul_smul, ← mulVec_mulVec, algebraMapIdentity_2, ringHomMapMulVecEq, L.addIdentity_2, add_mulVec, mulVec_add (ad _ _ _), mulVec_add (ad _ _ _),
      G.differentiableOnIdentity (lieSubalgebraLieSpan i) (lieSubalgebraLieSpan j), L.mulVecDotProductEq (B i) (u j)] at E
    let K : MatrixMvPolynomialCondition n (SubmoduleSystemMatrixCondition m A) := pderivEqTotalDegree i ∘ B j - pderivEqTotalDegree j ∘ B i - ad H.L _ (B i) *ᵥ B j
    have F : g *ᵥ K = (X i ^ (r + 1) * X j ^ (r + 1) * ((r + 2 : ℕ) : SubmoduleSystemMatrixCondition m A) : SubmoduleSystemMatrixCondition m A) • Q *ᵥ (φ ∘ K) := by
      rw [show φ ∘ K = φ ∘ pderivEqTotalDegree i ∘ B j - φ ∘ pderivEqTotalDegree j ∘ B i - φ ∘ (ad H.L _ (B i) *ᵥ B j) from funext fun c => by simp [K],
        mulVec_sub Q, mulVec_sub Q, smul_sub, smul_sub, ← D i j ijImpl, ← E, mul_comm (X i ^ _), ← D j i (Ne.symm ijImpl),
        ← mulVec_sub, ← mulVec_sub]
      congr 1
      simp only [K]; abel
    replace F := congrArg (g⁻¹ *ᵥ ·) F
    simp only [mulVec_smul, mulVec_mulVec, nonsing_inv_mul _ (analyticAtGtDet elimMono), one_mulVec] at F
    refine sub_eq_zero.1 (isHausdorff subringInProof_20 (x := K c) fun k => ?_)
    clear_value K
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      rw [F]
      exact powMemO_2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (hLeTransIdentity_7 i))) (subsemiringDepMemOfEqOfMemMem _ _ fun j _ => powMembership_13 h hp (ih j))
  · rw [isUnit_iff_constantCoeff, RingHom.map_det, show constantCoeff.mapMatrix _ = -1 from Matrix.ext fun i j => ?_]
    · exact (isUnit_iff_isUnit_det _).1 isUnit_one.neg
    show constantCoeff (B i (e j).1) = _
    rw [← hB i]
    clear * -
    by_cases z : i = j <;> simp [u, Pi.single_apply, one_apply, Subtype.val_inj, eq_comm, z]
  · show (derivationSubmodule _ H μ _ * g).map (pderivEqTotalDegree i) + derivationSubmodule _ H μ _ * g * ad H.L _ (B i) =
      ad H.L _ (∑ j, pderivEqTotalDegree i (φ (X j)) • φ ∘ B j) * (derivationSubmodule _ H μ _ * g)
    simp only [natStarIdentityGt, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [mulEqAdd_6, show (derivationSubmodule _ H μ _).map (pderivEqTotalDegree i) = 0 from diagonalEqZero_3 _ _, zero_mul, zero_add, dg, mul_assoc, ← mul_add, ← mul_add,
      ← L.addIdentity_2, elimMono.1.2, gBImpl, L.matrixMapSmulEq, L.matrixMapSmulEq, ← mul_assoc, ← mul_assoc, mul_smul_comm, hQ, derivationSubmoduleIdentity_7 w, mul_comm _ (X i ^ _),
      mul_smul, smul_mul_assoc _ (_ • _)]
  · show (derivationSubmodule _ H μ _ * g).map constantCoeff = G₀
    rw [e₀, hg, Matrix.map_mul, Matrix.map_mul, derivationSubmoduleIdentity, G.expIdentity_6, show constantCoeff ∘ Z = 0 from funext fun c => by simp [Z],
      show (g₀.map C).map constantCoeff = g₀ from Matrix.ext fun _ _ => constantCoeff_C _]
    simp [ex, L.valueEqZero]⟩

end PureShimura.PadicFrobenius.MvPowerSeriesSliceCondition
