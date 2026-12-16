import P.InvariantKernelsAndNorms.WeightFiltrations.TransitionMap
import P.InvariantKernelsAndNorms.WeightFiltrations.SubmoduleSubmoduleSubMembership

set_option autoImplicit false
noncomputable section
namespace PureShimura.AutomorphicForms.Y
open Matrix
open PureShimura.L (idealIdentity idealIdentityIdentity idealIdentityIdentity_2)
theorem submoduleSubmoduleLtSubring (red : SubmoduleIsHomogeneousCondition) (submoduleInProof_37 : F.RelBoundSubmoduleSubmoduleCondition) (cn : BasisAevalIdentityCondition) (subringInProof_501 : SubalgebraCastGtCondition) (bp : SubmoduleSubmoduleSubringCondition) (D : Dt) (M : ℕ) (U : CoeffConstantZeroCondition D.n) (y : MatrixMvPolynomialCondition D.n ℝ) (M0 : 0 < M)
    (h : D.SubSubmoduleCondition U y) : ∃ 𝒞 : Set D.IsCompactIndLinearIndependentYData, 𝒞.Finite ∧ (∀ x ∈ D.submoduleSubmodule U y, ∃ γ ∈ D.subMembership M, arithmeticAction γ '' D.submoduleSubmodule U y = D.submoduleSubmodule U y ∧
      ∃ a ∈ 𝒞, arithmeticAction γ x ∈ a.set) ∧ ∀ a ∈ 𝒞, a.K ⊆ D.submoduleSubmodule U y ∧ (∀ j, zeroLocusGt (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.subringInProof_4 M k f ∧ SubmoduleCondition a k f := by
  have auImpl := L.comapIdentityConnectedComponentIn
  have lv := L.canonicalHeights
  have mulVecLinArithmeticAction := L.injMatrix
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.subMembership 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.subMembership 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : memPts D.n, (matrixInProof_4 (algebraMapIffMul γ)).mulVec = arithmeticAction γ := fun γ => by
    rw [show matrixInProof_4 (algebraMapIffMul γ) = idealIdentity ℝ γ by ext; simp [matrixInProof_4, algebraMapIffMul]]; rfl
  have mapDomainEqDegree := fun γ : D.subMembership 3 => mulVecLinArithmeticAction D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 f3Impl using fun p : memPts D.n × D.subMembership 3 => bp D M p.1 c _ _ M0 c0 (mapDomainEqDegree p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, T2Impl, SpanBoundArithmeticActionCondition⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : memPts D.n × D.subMembership 3 | p.1 ∈ PP ∧ (arithmeticAction p.2.1 '' D.submoduleSubmodule U y ∩ {x | D.KillingFormToSubmoduleCondition p.1 c x}).Nonempty})
    (f := fun p => (p.1, arithmeticAction p.2.1 '' D.submoduleSubmodule U y, idealIdentity (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => submoduleInProof_37 D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, arithmeticActionImage auImpl (ib _ p.2.2) '' 𝒞 p, T2Impl.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := SpanBoundArithmeticActionCondition.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ arithmeticAction p.2.1 '' D.submoduleSubmodule U y = arithmeticAction γ '' D.submoduleSubmodule U y ∧ idealIdentity (ZMod M) p.2.1 = idealIdentity (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (arithmeticAction γ x) (by rw [← (mapDomainEqDegree p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, by rw [L.arithmeticActionIdentity, ← e1, ← L.arithmeticActionIdentity, inv_mul_cancel, L.arithmeticActionEqEval], _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := idealIdentityIdentity_2 (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (idealIdentityIdentity _).2, ← L.idealIdentityEqOne] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← arithmeticActionIdentity_4]
      exact (congrArg (D.subringInProof_7 · _ _) (subringExtIdentity auImpl (ib _ p.2.2) a _)).mpr (subringExtSubring auImpl (ib _ p.2.2) a _ (a.existsValuationSubringAlgebraMap.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨b1Impl, b2Impl, k, f, mvPolynomialInProof, hf, l⟩ := f3Impl p a ha
    refine ⟨?_, fun j => ?_, k, _, mvPolynomialInProof, ((subringInProof_501 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      idealInProof_40 auImpl cn subringInProof_501 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (mapDomainEqDegree p.2).2.1.ge (b1Impl hx)
      rwa [q, arithmeticActionIdentity_4, inv_mul_cancel, arithmeticActionEqX_3]
    · obtain ⟨x, hx, e⟩ := b2Impl j
      have : zeroLocusGt ((arithmeticActionImage auImpl (ib _ p.2.2) a).N j) = idealIdentity ℚ p.2.1⁻¹ *ᵥ zeroLocusGt (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (algebraMapIffMul p.2.1).mulVecLin x = idealIdentity ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (idealIdentityIdentity _).2, one_mulVec]
end PureShimura.AutomorphicForms.Y
namespace PureShimura.FixedLocusForms.MatrixPosDefCondition
open Matrix Complex PureShimura.L PureShimura.InvariantKernel PureShimura.InvariantKernel.A
open W (subgroupInProof_4 IsStarProjectionCondition PrimeMatrixCondition)
open AutomorphicForms.P (mvPolynomialEqSum)
open GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory (subalgebraMatrix)

variable {H D : Dt} {z : MatrixMvPolynomialCondition D.n ℝ} {q : ℝ} {x : MatrixMvPolynomialCondition H.n ℝ}
theorem matrixInProof_97.matrixInProof_21 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : matrixInProof_97 H D φ z q) (y : MatrixMvPolynomialCondition H.n ℝ) : matrixInProof_21 D.L (φ *ᵥ y + z) * φ = φ * matrixInProof_21 H.L y :=
  addIdentity_74 mulIdentity_156 (mulIdentity_90 _ (powIdentity_80 (h.addEqMul_13 y)))
theorem matrixInProof_97.matrixInProof_17 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : matrixInProof_97 H D φ z q) (y : MatrixMvPolynomialCondition H.n ℝ) :
    φᵀ * matrixInProof_17 D.L (φ *ᵥ y + z) * φ = q • matrixInProof_17 H.L y := by
  rw [L.matrixInProof_17, L.matrixInProof_17, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, h.matrixInProof_21, ← Matrix.mul_assoc, h.isKillingDistinct,
    smul_neg, smul_mul_assoc]
theorem matrixInProof_97.pNeNatDegree_2 {φ : Matrix (Fin D.n) (Fin H.n) ℝ} (h : matrixInProof_97 H D φ z q) (q0 : 0 < q) (m : φ *ᵥ x + z ∈ D.X) : x ∈ H.X := by
  have y0Impl := yMemPts (h.mem _ mvPolynomialEqSum)
  obtain ⟨b, k, e⟩ := (lieInProof_3 _ D.L _ y0Impl).1.surjOn ((connectedComponentInEqPtsEq (h.mem _ mvPolynomialEqSum)).ge m)
  obtain ⟨b, rfl⟩ := (((lieInProof_3 _ D.L _ y0Impl).2.2.2.2.2.2 b k).2.2 (LinearMap.range φ.mulVecLin)
    (by rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩; exact ⟨_, (mulVecMulVecCharZeroEq (h.hom u) v).symm⟩) (by rintro _ ⟨v, rfl⟩; exact ⟨_, (mulVecMulVecCharZeroEq (h.addEqMul_13 _) v).symm⟩)).1
    ⟨x - H.y₀, by rw [e, map_sub, add_sub_add_right_eq_sub]; rfl⟩
  rw [lieIdentity_4 y0Impl, mulVecLin_apply] at k
  have k' : b ∈ fromBlocksIdentity H.L H.y₀ := ⟨h.inj (by rw [← mulVecMulVecCharZeroEq (h.matrixInProof_21 _), mulVec_neg]; exact k.1), by
    have := (k.2.conjTranspose_mul_mul_same h.inj).smul (inv_pos.2 q0)
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ φ, mulIdentity_153 mulIdentity_156 (h.hom b), ← Matrix.mul_assoc,
      h.matrixInProof_17, smul_mul_assoc, inv_smul_smul₀ q0.ne'] at this⟩
  refine (isClosedIdentity H.mem).1.ge ⟨b, k', ((evalIff_5 k').2 (h.inj ?_)).symm⟩
  have := (evalIff_5 k).1 e.symm
  rwa [mulVec_add, mulVec_add, mulVecMulVecCharZeroEq (mulIdentity_153 mulIdentity_156 (h.hom b)), mulVecMulVecCharZeroEq (addIdentity_74 mulIdentity_156 (h.hom b)), sub_mulVec _ _ z, add_mulVec _ _ z, h.adjoinEqA,
    sub_zero, add_zero, add_left_inj] at this
theorem top (s : IsStarProjectionCondition H) {U : CoeffConstantZeroCondition H.n} (h : ∀ y ∈ H.X, y ∈ submoduleInProof_2 U) : U = ⊤ := by
  have a : GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.mvPolynomialIdentity_8 H ≤ submoduleInProof_2 (sInf {U | ∀ y ∈ H.X, y ∈ submoduleInProof_2 U}) := Submodule.span_le.2 fun y m => submoduleIff_9.2 fun _ k => k y m
  have b : ∀ V, (∀ y ∈ H.X, y ∈ submoduleInProof_2 V) → sInf {U | ∀ y ∈ H.X, y ∈ submoduleInProof_2 U} ≤ V := fun _ k => sInf_le k
  refine top_unique ((((s.2 _ fun x => b (Submodule.comap (ad H.L ℚ x).mulVecLin _) fun y m => submoduleIffMatrix.2
    (matrixIdentity_12 (L := H.L) x ▸ a (GaloisActionOnPoints.TraceZeroMulVecInjectiveTheory.idealIdentity_3 _ (Submodule.subset_span m)))).resolve_left fun e => s.1 ?_).ge).trans (b _ h))
  have := a (Submodule.subset_span mvPolynomialEqSum)
  rw [e] at this
  exact (submoduleIff (W := ⊥)).2 (by rintro _ rfl; exact funext fun _ => Rat.cast_zero) this
theorem aIdentity_55 {A A' : FlipCondition H.n ℚ} {M : ℕ} (e : A * A' = 1) (a : H.Hom H A) (a' : H.Hom H A') (c : ∀ i j, ∃ m : ℤ, (A - 1) i j = M * m)
    (c' : ∀ i j, ∃ m : ℤ, (A' - 1) i j = M * m) : ∃ γ ∈ H.subMembership M, isAlgebraicIff γ = A := by
  choose B b using c
  choose B' b' using c'
  let f : FlipCondition H.n ℤ →+* FlipCondition H.n ℚ := (Int.castRingHom ℚ).mapMatrix
  have i : Function.Injective f := Matrix.map_injective Int.cast_injective
  have t : ∀ (A : FlipCondition H.n ℚ) (B : FlipCondition H.n ℤ), (∀ i j, (A - 1) i j = M * B i j) → f (1 + (M : ℤ) • B) = A := fun A B b => by
    rw [map_add, map_one]
    exact (eq_add_of_sub_eq' (Matrix.ext fun i j => (b i j).trans (Int.cast_mul (M : ℤ) _).symm)).symm
  have u := i (by rw [map_mul, t A (of B) b, t A' (of B') b', e, map_one] : f ((1 + (M : ℤ) • of B) * (1 + (M : ℤ) • of B')) = f 1)
  let γ : memPts H.n := ⟨_, _, u, mul_eq_one_comm.1 u⟩
  have g : isAlgebraicIff γ = A := t A B b
  have g' : ∀ y, arithmeticAction γ y = matrixInProof_4 A *ᵥ y := fun y => by rw [← g, castIdentity]; rfl
  refine ⟨γ, Subgroup.subset_closure ⟨⟨fun x => i ?_, Set.Subset.antisymm (Set.image_subset_iff.2 fun y m => Set.mem_preimage.2 (Set.mem_of_eq_of_mem (g' y) (a.2 y m)))
    fun y m => ⟨_, a'.2 y m, (g' _).trans (show matrixInProof_4 A *ᵥ matrixInProof_4 A' *ᵥ y = y by
      rw [mulVec_mulVec, ← mulIdentity_4, e, matrixEqOne, one_mulVec])⟩⟩, fun i j => ⟨B i j, by
        rw [show γ.1 = 1 + (M : ℤ) • of B from rfl, add_sub_cancel_left]; rfl⟩⟩, g⟩
  rw [map_mul, map_mul, ← AutomorphicForms.Y.castRingHomIdentity_2, ← AutomorphicForms.Y.castRingHomIdentity_2, show f γ.1 = A from g, a.1, ← g]
  exact congrArg (ad H.L ℚ · * _) (funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) _ x i).symm)
theorem idealIdentityIdentity_6 {a b : ℕ} (φ : Matrix (Fin a) (Fin b) ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i j, (d : ℚ) * φ i j ∈ (⊥ : Subring ℚ) :=
  (Bc.denIffCastRingHom.1 ⟨∏ p : Fin a × Fin b, (φ p.1 p.2).den, Finset.prod_pos fun _ _ => Rat.pos _, le_rfl, fun i j =>
    Finset.dvd_prod_of_mem (fun p : Fin a × Fin b => (φ p.1 p.2).den) (Finset.mem_univ (i, j))⟩).imp fun _ h => ⟨h.1, h.2.2⟩
variable {φ : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem mulIdentity_44 (s : IsStarProjectionCondition H) (r : φ.rank = H.n) (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) : ∃ K, 0 < K ∧ ∀ γ ∈ D.subMembership K,
    arithmeticAction γ '' ((matrixInProof_4 φ).mulVec '' H.X) = (matrixInProof_4 φ).mulVec '' H.X → ∃ γ' ∈ H.subMembership 3, isAlgebraicIff γ * φ = φ * isAlgebraicIff γ' := by
  obtain ⟨ψ, i⟩ := mulEqOne_8 r
  obtain ⟨⟨d, d0, hd⟩, d', d1, hd'⟩ := idealIdentityIdentity_6 ψ, idealIdentityIdentity_6 φ
  have c : ∀ A B : FlipCondition H.n ℚ, φ * A = φ * B → A = B := fun A B k => by
    rw [← one_mul A, ← i, Matrix.mul_assoc, k, ← Matrix.mul_assoc, i, one_mul]
  have k : ∀ γ ∈ D.subMembership (3 * (d * d')), arithmeticAction γ '' ((matrixInProof_4 φ).mulVec '' H.X) = (matrixInProof_4 φ).mulVec '' H.X → isAlgebraicIff γ * φ = φ * (ψ * (isAlgebraicIff γ * φ)) ∧
      H.Hom H (ψ * (isAlgebraicIff γ * φ)) ∧ ∀ i j, ∃ m : ℤ, (ψ * (isAlgebraicIff γ * φ) - 1 : FlipCondition H.n ℚ) i j = (3 : ℕ) * m := fun γ m e => by
    obtain ⟨m1, prodEqMul⟩ := ((canonicalHeights D _).1 γ).1 m
    replace e : ∀ y ∈ H.X, ∃ x ∈ H.X, matrixInProof_4 φ *ᵥ x = matrixInProof_4 (isAlgebraicIff γ * φ) *ᵥ y := fun y p => by
      rw [mulIdentity_4, castIdentity, ← mulVec_mulVec]; exact e.le ⟨_, ⟨y, p, rfl⟩, rfl⟩
    have w : isAlgebraicIff γ * φ = φ * (ψ * (isAlgebraicIff γ * φ)) := mulVec_injective (funext fun v => by
      obtain ⟨u, -, p⟩ := (top s (U := ((⊤ : CoeffConstantZeroCondition H.n).map φ.mulVecLin).comap (isAlgebraicIff γ * φ).mulVecLin) fun y p => submoduleIffMatrix.2
        (submoduleIdentity_3 φ ▸ (e y p).imp fun _ t => ⟨yMemSubmodule, t.2⟩)).ge (Submodule.mem_top (x := v))
      rw [← mulVec_mulVec _ φ, ← mulVec_mulVec _ ψ, ← show φ *ᵥ u = (isAlgebraicIff γ * φ) *ᵥ v from p, mulVec_mulVec u ψ, i, one_mulVec])
    refine ⟨w, ⟨fun x => c _ _ ?_, fun y p => ?_⟩, fun i j => ?_⟩
    · rw [← subalgebraInProof_34 w (a x).symm, ← subalgebraInProof_34 (a _).symm w, ← mulVecMulVecCharZeroEq w]
      exact congrArg (· * φ) (idealIdentityIdentity_3 m1 _)
    · obtain ⟨x, hx, t⟩ := e y p
      change matrixInProof_4 _ *ᵥ y ∈ _
      rwa [mulIdentity_4, ← mulVec_mulVec, ← t, mulVec_mulVec, ← mulIdentity_4, ‹ψ * φ = 1›, matrixEqOne, one_mulVec]
    choose B b using prodEqMul
    obtain ⟨m, t⟩ := Subring.mem_bot.1 (sum_mem (t := Finset.univ) fun u _ => mul_mem (hd i u) (sum_mem (t := Finset.univ) fun v _ =>
      mul_mem (intCast_mem _ (B u v)) (hd' v j)))
    refine ⟨m, ?_⟩
    rw [t, ← ‹ψ * φ = 1›, ← Matrix.mul_sub, ← Matrix.one_mul φ, ← Matrix.mul_assoc, mul_one, ← Matrix.sub_mul, Matrix.one_mul]
    simp only [mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    rw [show (isAlgebraicIff γ - 1) u v = ((γ.1 - 1) u v : ℤ) by simp [isAlgebraicIff, one_apply], b]
    push_cast; ring
  refine ⟨3 * (d * d'), by positivity, fun γ m e => ?_⟩
  obtain ⟨⟨p1, p2, p3Impl⟩, r1, r2, addBound⟩ := k γ m e, k γ⁻¹ (inv_mem m) (by rw [← congrArg (arithmeticAction γ⁻¹ '' ·) e, ← arithmeticActionIdentity, inv_mul_cancel, arithmeticActionEqEval])
  obtain ⟨γ', g, t⟩ := aIdentity_55 (c _ _ (by rw [← subalgebraInProof_34 p1 r1, show isAlgebraicIff γ * isAlgebraicIff γ⁻¹ = 1 from (idealIdentityIdentity γ).1, mulIdentity_156])) p2 r2 p3Impl addBound
  exact ⟨γ', g, t ▸ p1⟩
variable {N X : ℕ} (s' : IsStarProjectionCondition H) (s : IsStarProjectionCondition D) (b : PrimeMatrixCondition H D φ N X)
include s' s b
theorem aEqZero_8 : matrixInProof_97 H D (matrixInProof_4 φ) 0 (D.n / H.n : ℕ) ∧ 0 < D.n / H.n ∧ ∀ A : FlipCondition D.n ℝ, (∀ T, subalgebraMatrix D T → A * T = T * A) → A * matrixInProof_4 φ = 0 → A = 0 := by
  obtain ⟨r, e, t, p, e1, -, S, k⟩ := cardIdentity s' s b
  have n0 := Bc.valuationIdentity_7 s
  have : NeZero D.n := ⟨n0.ne'⟩
  obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne one_ne_zero)
  have d : H.n ∣ D.n := ⟨_, (k _ (S i).pm).symm.trans (mul_comm _ _)⟩
  have h := fun x => (matrixIdentity_14 (α := φ) ⟨b.2.2.1, b.2.2.2.1⟩ x).symm
  obtain ⟨ψ, l⟩ := mulEqOne_8 b.2.1
  refine ⟨⟨h, by rw [valueEqZero, Matrix.zero_mul], fun y m => (add_zero (matrixInProof_4 φ *ᵥ y)).symm ▸ b.2.2.2.1 y m, Function.LeftInverse.injective
    (g := (matrixInProof_4 ψ).mulVec) fun v => by rw [mulVec_mulVec, ← mulIdentity_4, l, matrixEqOne, one_mulVec], mvPolynomialIdentity_4 fun u v => ?_⟩,
    Nat.div_pos (Nat.le_of_dvd n0 d) (Bc.valuationIdentity_7 s'), fun A c z => ?_⟩
  · have n1 : (H.n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Bc.valuationIdentity_7 s').ne'
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, smul_mulVec, dotProduct_smul, traceIdentity, traceIdentity,
      Nat.cast_div d n1, smul_eq_mul, div_mul_eq_mul_div, ← Bc.singleEqProdIdentity s' s b (subalgebraInProof_34 (h u) (h v)) fun P c => by
        rw [← mul_assoc, ← c, mul_assoc, ← c, mul_assoc], mul_div_cancel_left₀ _ n1]
  · rw [← mul_one A, ← e1, Finset.mul_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [← (S j).psImpl, ← Matrix.mul_assoc, ← Matrix.mul_assoc, c _ (p j).1, Matrix.mul_assoc _ A, z]; simp
end PureShimura.FixedLocusForms.MatrixPosDefCondition
