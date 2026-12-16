import P.PureShimuraBounds.ComplexityPropagation.OfNatLeMono
import P.PureShimuraVarieties.RootsAndWeights.MatrixIdentity
import P.PureShimuraBounds.PolydiscPointCounting.AckAckThree

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ComplexityBounds.TotalDegreeOneMemRangeSuccIffTheory
open PureShimura Matrix PureShimuraBounds.AckLeAckLtAckRightTheory Submodule
open PureShimura.Top (dualNumber)
open PureShimura.LT.M (InlCondition SchemeBranchSmoothCurveIntegralData injectiveIdentity matrixInProof_54 matrixIdentity_284 singleIdentity_76 singleIdentity_20)
attribute [local instance 100] LieRing.ofAssociativeRing
variable {F G : Sc} {R n r : ℕ} {L : LieLattice n} {ι σ τ : Type} [Fintype ι] [DecidableEq ι] {E : dualNumber} {h : ι → ℂ} {J : MatrixMvPolynomialCondition n ℝ}

theorem mvPolynomialInProof_15 [Fintype σ] [DecidableEq σ] (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (c : Fintype.card σ ≤ R) (ψ : τ → (σ → ℚ) →+ ℂ)
    (m : ∀ t s, IsAlgebraicSubringCondition R (ψ t (Pi.single s 1))) {x : σ → ℚ} (e : ∀ t, ψ t x = 0) :
    x ∈ span ℚ {y | (∀ t, ψ t y = 0) ∧ submoduleInProof_32 (F R) y} := by
  have z := (K.ForAllDataInProof.intermediateFieldSubalgebraGt_2 σ R (Set.range fun t s => ψ t (Pi.single s 1)) b c (by rintro _ ⟨t, rfl⟩ k; exact m t k.1)).1
  have U : ∀ y : σ → ℚ, (∀ l ∈ Set.range fun t s => ψ t (Pi.single s 1), l ⬝ᵥ (fun i => (y i : ℂ)) = 0) ↔ ∀ t, ψ t y = 0 :=
    fun y => Set.forall_mem_range.trans (forall_congr' fun t => Eq.congr_left (by
      conv_rhs => rw [pi_eq_sum_univ' y]
      simp only [map_sum, map_rat_smul, Rat.smul_def, dotProduct, mul_comm]))
  have d0 : ((∏ i, (x i).den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun i _ => (x i).den_nz)
  rw [← inv_smul_smul₀ d0 x]
  refine Submodule.smul_mem _ _ ((AddSubgroup.closure_le (span ℚ {y | (∀ t, ψ t y = 0) ∧ submoduleInProof_32 (F R) y}).toAddSubgroup).2
    (fun y a => subset_span (s := {y | (∀ t, ψ t y = 0) ∧ submoduleInProof_32 (F R) y}) ⟨(U y).1 a.1, fun i => ?_⟩)
    (z _ ((U _).2 fun t => by rw [map_rat_smul, e, smul_zero]) fun i => ?_))
  · have := (a.2 i).2
    rw [← Rat.coe_int_num_of_den_eq_one (a.2 i).1] at this ⊢
    exact subringInProof_14 (le_trans (by exact_mod_cast this) (Int.ofNat_le.2 (monotoneSubmoduleCompletion (F := F) g R (k := 1)))) (b2Impl (factorialBoundIdentity (F := F) g b))
  · obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem (fun i => (x i).den) (Finset.mem_univ i)
    rw [Pi.smul_apply, smul_eq_mul, e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, ← Int.cast_natCast, ← Int.cast_mul]
    exact Rat.den_intCast _
theorem valuationEqAeval (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) {q : ℚ} (h : IsAlgebraicSubringCondition R q) : ∃ z : ℤ, (z : ℚ) = R.factorial * q ∧ |z| ≤ F R := by
  have w := (K.ForAllDataInProof.denIsIntegral _ _ (algebraMapIff_2 (Rat.castHom ℂ) h)).2.2.2.2.2.2 _ rfl
  obtain ⟨t, e⟩ := Nat.dvd_factorial q.den_pos w.1
  refine ⟨t * q.num, by rw [e, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num]; push_cast; ring, ?_⟩
  rw [abs_mul, Nat.abs_cast]
  exact (mul_le_mul (Int.ofNat_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ e.symm))) w.2 (abs_nonneg _)
    (Int.natCast_nonneg _)).trans (by exact_mod_cast (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.traceEqZero (j := 0) b le_rfl) (ValInvImpTheory.powIdentity_2 le_rfl)).trans (monotoneSubmoduleCompletion (F := F) g R))
theorem mulMemMinpolyIdentity (ln : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) (c : n ≤ R) (e : injectiveIdentity E h ≃ₗ[ℚ] MatrixMvPolynomialCondition n ℚ) (s : ∀ k, subringInProof_5 R (e.symm (Pi.single k 1)).1) (N : injectiveIdentity E h)
    (m : subringInProof_5 R N.1) : submoduleInProof_32 (F R) (e N) := by
  let Θ := of fun (t : ι × ι) k => (e.symm (Pi.single k 1)).1 t.1 t.2
  have M : ∀ y : MatrixMvPolynomialCondition n ℚ, Θ *ᵥ (fun j => (y j : ℂ)) = fun t => (e.symm y).1 t.1 t.2 := fun y => funext fun t => by
    rw [← matrixIdentity_284 e y]; simp [Θ, matrixInProof_54, Fintype.linearCombination_apply, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v⟩ := (ln R _ _ Θ (fun t => N.1 t.1 t.2) ⊤ b ((Fintype.card_fin n).trans_le c) (fun t k => s k t.1 t.2)
    fun t => m t.1 t.2).2 (e N) ((M _).trans (by rw [e.symm_apply_apply]))
  rwa [← e.symm_apply_eq.1 (Subtype.ext (Matrix.ext fun p q => congrFun ((M y).symm.trans u) (p, q)) : e.symm y = N)]
theorem submoduleInProof_524 (ln : CardCondition_2 F) (b : ContainsSpecialLinearImpl R) (c : n ≤ R) (Q : InlCondition L J E ι) (s : ∀ k, subringInProof_5 R (Q.ρ (Pi.single k 1))) {x : MatrixMvPolynomialCondition n ℂ}
    (m : ∀ σ : valuationSubringArithmeticAction, subringInProof_5 R (Q.ρ (σ ∘ x))) : submoduleInProof_32 (F R) x := by
  let Θ := of fun (t : valuationSubringArithmeticAction × ι × ι) k => t.1 (Q.ρ (Pi.single k 1) t.2.1 t.2.2)
  have M : ∀ y, Θ *ᵥ y = fun t => t.1 (Q.ρ (t.1.symm ∘ y) t.2.1 t.2.2) := fun y => funext fun t => by
    rw [singleIdentity_20 Q.ρ (_ ∘ y)]; simp [Θ, Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  obtain ⟨y, u, v, -⟩ := ((ln R _ _ Θ (fun t => t.1 (Q.ρ (t.1.symm ∘ x) t.2.1 t.2.2)) ⊤ b ((Fintype.card_fin n).trans_le c)
    (fun t k => algebraMapIff_2 t.1.toRingHom (s k _ _)) fun t => algebraMapIff_2 t.1.toRingHom (m t.1.symm _ _)).1
      fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x (M x)
  have : y - x = 0 := Q.inj _ fun σ => Matrix.ext fun p q => by
    have := congrFun (M (y - x)) (σ.symm, p, q)
    rw [mulVec_sub, u, M, sub_self] at this
    exact (map_eq_zero σ.symm).1 this.symm
  rwa [← sub_eq_zero.1 this]
theorem submoduleInProof_640 (g : submoduleCompletion F) (submoduleEqM : GenNeBotCondition F) (s : submoduleInProof_25 R L) {A : ElimZeroCondition r} {U} (P : PureShimura.Lie.IntermediateFieldMatrixSubmoduleData L J E A U) (i) (h : submoduleInProof_32 R (P.e i)) :
    submoduleInProof_32 (F^[5] R) (P.f i) := fun k => by
  have t := LT.A.triImpl P
  have constantCoeffEqAdd : submoduleInProof_32 R (star (P.e i)) := fun k => algebraMapIff_2 (starRingEnd ℂ) (h k)
  have e : ad L ℂ (ad L ℂ (P.e i) *ᵥ star (P.e i)) *ᵥ P.e i = (P.c i * 2) • P.e i := by
    rw [(P.mem i).2.2, mulVec_smul, PureShimura.L.matrixMapSmulEq, smul_mulVec, mul_smul]; exact congrArg _ (t.evalIdentity_22 i)
  have a := (submoduleEqM _ _ (containsSpecialLinear_2 g s.1 3) ((Fintype.card_fin n).trans_le (s.2.1.trans (up g R 0 3)))).2 _ _ _
    (subringInProof_73 (F := F) g (s.mono (up g R 0 2)) (submoduleInProof_215 (F := F) g s h constantCoeffEqAdd)) (t.e0 i) e
  have : P.f i k = (P.c i * 2)⁻¹ * (star (P.e i) k + star (P.e i) k) := by
    rw [(P.mem i).2.2, Pi.smul_apply, smul_eq_mul, ← mul_two, mul_right_comm, inv_mul_cancel_left₀ (mul_ne_zero (t.coeffEqF i) two_ne_zero)]
  exact this ▸ subringMonoSubringCard (F := F) g (containsSpecialLinear_2 g s.1 4) (subringFderivIdentity a) (subringMono (subringMonoSubringCard_2 (F := F) g s.1 (constantCoeffEqAdd k) (constantCoeffEqAdd k)) (up g R 1 4))
section
variable [FiniteDimensional ℚ E] (g : submoduleCompletion F) (b : ContainsSpecialLinearImpl R) (c : Fintype.card ι ≤ R) (sh : submoduleInProof_32 R h) (κ : SchemeBranchSmoothCurveIntegralData E) (d : κ.d ≤ R) (a : submoduleInProof_32 R κ.a)
include g b c sh d a
theorem finrankLeSpan : Module.finrank ℚ (injectiveIdentity E h) ≤ F R ∧ ⊤ ≤ span ℚ {N : injectiveIdentity E h | subringInProof_5 (F^[5] R) N.1} := by
  let Φ : ((ι × ι) × Fin κ.d → ℚ) →+ Matrix ι ι ℂ := .mk' (fun y => of fun p q => ∑ k, (y ((p, q), k) : ℂ) * κ.a k)
    fun x y => Matrix.ext fun p q => by simp [add_mul, Finset.sum_add_distrib]
  have hMvPolynomialAeval : ∀ j y, submoduleInProof_32 (F^[j] R) y → subringInProof_5 (F (F^[j] R)) (Φ y) := fun j y s p q => sumMemMul (F := F) g (containsSpecialLinear_2 g b j)
    ((Finset.card_fin _).trans_le (d.trans (up g R 0 j))) (fun k => algebraMapIff_2 (Rat.castHom ℂ) (s ((p, q), k))) (a.mono (up g R 0 j))
  have on : ∀ N : injectiveIdentity E h, ∃ x, Φ x = N.1 := fun N => by
    choose q _ e using fun p p' => κ.exp (N.2.1 p p')
    exact ⟨fun s => q s.1.1 s.1.2 s.2, Matrix.ext e⟩
  have cs : Fintype.card ((ι × ι) × Fin κ.d) ≤ F R := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    exact (ValInvImpTheory.evalGtIdentity b (ValInvImpTheory.evalGtIdentity (j := 0) b c c) (ValInvImpTheory.powIdentity_2 d)).trans (monotoneSubmoduleCompletion (F := F) g R)
  let T : Option (ι × ι) → Matrix ι ι ℂ →+ ℂ := fun t => t.elim (traceAddMonoidHom ι ℂ) fun p =>
    .mk' (fun N => (Nᴴ * diagonal h + diagonal h * N) p.1 p.2) fun M N => by
      rw [conjTranspose_add, add_mul, mul_add, add_add_add_comm]; rfl
  refine ⟨(Submodule.finrank_mono (s := (injectiveIdentity E h).toSubmodule) (t := LinearMap.range Φ.toRatLinearMap) fun N m => on ⟨N, m⟩).trans
    ((LinearMap.finrank_range_le _).trans ((Module.finrank_fintype_fun_eq_card ℚ).trans_le cs)), fun N _ => ?_⟩
  obtain ⟨x, e⟩ := on N
  have l := mvPolynomialInProof_15 g (containsSpecialLinear_2 g b 3) (cs.trans (up g R 1 3)) (fun t => (T t).comp Φ) (fun t s => by
    have u := hMvPolynomialAeval 0 _ (submoduleSingle b s)
    have v := sh.mono (le1Impl (F := F) g R)
    rcases t with _ | p
    · exact subringMono (sumMembership_12 (F := F) g (factorialBoundIdentity (F := F) g b) (c.trans (le1Impl (F := F) g R)) fun i _ => u i i) (up g R 2 3)
    · show IsAlgebraicSubringCondition _ (((Φ (Pi.single s 1))ᴴ * diagonal h) p.1 p.2 + (diagonal h * Φ (Pi.single s 1)) p.1 p.2)
      rw [mul_diagonal, diagonal_mul]
      exact subringMonoSubringCard_2 (F := F) g (containsSpecialLinear_2 g b 2) (subringMonoSubringCard (F := F) g (factorialBoundIdentity (F := F) g b) (algebraMapIff_2 (starRingEnd ℂ) (u _ _)) (v _)) (subringMonoSubringCard (F := F) g (factorialBoundIdentity (F := F) g b) (v _) (u _ _)))
    (x := x) fun t => by
      rw [AddMonoidHom.comp_apply, e]
      rcases t with _ | p
      exacts [N.2.2.1, congrFun₂ N.2.2.2 p.1 p.2]
  obtain ⟨N', m, e'⟩ := (span_le (p := ((span ℚ {N : injectiveIdentity E h | subringInProof_5 (F^[5] R) N.1}).map (injectiveIdentity E h).toSubmodule.subtype).comap
    Φ.toRatLinearMap)).2 (fun y u => ⟨⟨Φ y, fun p q => show ∑ k, (y ((p, q), k) : ℂ) * κ.a k ∈ E from
      sum_mem fun k _ => mul_mem (SubfieldClass.ratCast_mem E _) (κ.mem k).1,
      u.1 none, Matrix.ext fun p q => u.1 (some (p, q))⟩, subset_span (hMvPolynomialAeval 4 y u.2), rfl⟩) l
  exact (Subtype.ext (e'.trans e) : N' = N) ▸ m
theorem submoduleIdentity_265 (ln : CardCondition_2 F) : ∃ (n : ℕ) (L : LieLattice n) (e : injectiveIdentity E h ≃ₗ[ℚ] MatrixMvPolynomialCondition n ℚ), (∀ x y, e ⁅x, y⁆ = ad L ℚ (e x) *ᵥ e y) ∧
    submoduleInProof_25 (F^[10] R) L ∧ ∀ k, subringInProof_5 (F^[10] R) (e.symm (Pi.single k 1)).1 := by
  obtain ⟨f, sp⟩ := finrankLeSpan g b c sh κ d a
  obtain ⟨β, s⟩ : ∃ β : Module.Basis (Fin (Module.finrank ℚ (injectiveIdentity E h))) ℚ (injectiveIdentity E h), ∀ k, subringInProof_5 (F^[5] R) (β k).1 :=
    ⟨(Module.Basis.ofSpan sp).reindex ((Module.Basis.ofSpan sp).indexEquiv (Module.finBasis ℚ _)), fun k => by
      rw [Module.Basis.reindex_apply]; exact Module.Basis.ofSpan_subset sp ⟨_, rfl⟩⟩
  have e1 : ∀ k, β.equivFun.symm (Pi.single k 1) = β k := fun k => by simp [Pi.single_apply]
  have m := fun i j => mulMemNonunits (F := F) g (containsSpecialLinear_2 g b 5) (c.trans (up g R 0 5)) (s i) (s j)
  choose t t1 t2 using fun p : _ × _ × _ => valuationEqAeval (F := F) g (containsSpecialLinear_2 g b 8) (mulMemMinpolyIdentity (F := F) ln (containsSpecialLinear_2 g b 7) (f.trans (up g R 1 7)) β.equivFun
    (fun k => (e1 k).symm ▸ (s k).mono (up g R 5 7)) ⁅β p.1, β p.2.2⁆ (fun i j => subringCardSubringMono (F := F) g (containsSpecialLinear_2 g b 6) (m _ _ i j) (m _ _ i j)) p.2.1)
  obtain ⟨L, e, he, cl, evalIdentity⟩ := singleIdentity_76 (LinearMap.mk₂ ℚ (fun x y : injectiveIdentity E h => ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
    (fun x y => (lie_skew x y).symm) (fun x y z => (lie_lie x y z).symm) β (Nat.cast_ne_zero.2 (F^[8] R).factorial_ne_zero) t t1
  refine ⟨_, L, e, he, ⟨containsSpecialLinear_2 g b 10, f.trans (up g R 1 10), fun i k j => cl i k j ▸ (t2 _).trans (Int.ofNat_le.2 (up g R 9 10))⟩,
    fun k p q => ?_⟩
  rw [evalIdentity]
  show IsAlgebraicSubringCondition _ (((F^[8] R).factorial : ℚ) • (β k).1 p q)
  rw [Rat.smul_def, Rat.cast_natCast, ← Int.cast_natCast]
  exact subringMonoSubringCard (F := F) g (containsSpecialLinear_2 g b 9) (subringInProof_14 ((Nat.abs_cast _).trans_le (Int.ofNat_le.2 ((ValInvImpTheory.traceEqZero (j := 0) (containsSpecialLinear_2 g b 8) le_rfl).trans (monotoneSubmoduleCompletion (F := F) g _))))
    (b2Impl (containsSpecialLinear_2 g b 9))) (subringMono (s k p q) (up g R 5 9))
end
theorem cardPosEquivFinOfCardEq (h : WithTopCondition F G) (ln : CardCondition_2 F) (submoduleEqM : GenNeBotCondition F) (kt : ProConditionCharPCondition F) (residueEqZero : LieRangeCondition F) : LieRangeCondition_2 G := fun D E r A P R s cm sp z differentiableOnIdentity => by
  have g := h.1
  obtain ⟨t, ne, Q, c, sh, subalgebraInProof_270⟩ := residueEqZero D E r A P R s cm sp differentiableOnIdentity
  obtain ⟨_, -, ⟨κ, d, a, -⟩, -⟩ := kt R E s.1 sp.1
  have p := ne.card_pos
  obtain ⟨Q', e1, e2⟩ := Q.blockDiagonalIdentity_7 (Fintype.equivFinOfCardEq (α := t × Fin 3) (n := t.card * 3 - 1 + 1) (by simp; omega)).symm
  have b := containsSpecialLinear_2 g s.1
  have c' : Fintype.card (Fin (t.card * 3 - 1 + 1)) ≤ F^[2] R := by
    rw [Fintype.card_fin, Nat.sub_add_cancel (by omega)]
    exact (ValInvImpTheory.evalGtIdentity (j := 0) (b 1) ((Fintype.card_coe t).ge.trans c) (b2Impl (b 1))).trans (monotoneSubmoduleCompletion (F := F) g _)
  have h' : submoduleInProof_32 (F R) Q'.h := e1 ▸ fun j => sh _
  have ρ' : ∀ k, subringInProof_5 (F R) (Q'.ρ (Pi.single k 1)) := fun k p q => by
    rw [e2, submatrix_apply, blockDiagonal_apply]; split_ifs; exacts [subalgebraInProof_270 k _ _, subringCard (b2Impl (b 1))]
  obtain ⟨n, L, e, he, sl, starIdentity_2⟩ := submoduleIdentity_265 g (b 2) c' (h'.mono (le1Impl (F := F) g _)) κ (d.trans (le1Impl (F := F) g _)) (a.mono (le1Impl (F := F) g _)) ln
  rw [← Function.iterate_add_apply] at sl starIdentity_2
  obtain ⟨α, pt, natDegreeEqQ, P', ⟨primeInProof, mu⟩, Q'', h2, impCastHomEq, k, v⟩ := Q'.matrixIdentity_818 cm (by omega) z e he
  have submoduleInProof_2 := fun x m => (submoduleInProof_524 (F := F) ln (b 12) sl.2.1 Q'' (x := x) (fun k => by
    rw [impCastHomEq, matrixInProof_54, Fintype.linearCombination_apply_single, one_smul]; exact starIdentity_2 k) m).mono (Function.iterate_succ_apply' F 12 R).ge
  have sα : subringInProof_5 (F^[13] R) α := fun i l => memLiftsLiftsIffCoeffLifts (Rat.castHom ℂ) Rat.cast_injective (submoduleInProof_2 (fun i => (α i l : ℂ)) (fun σ => by
    rw [show σ ∘ (fun i => (α i l : ℂ)) = Top.U.mvPolynomialInProof_5 ℂ α *ᵥ Pi.single l 1 from
      (funext fun _ => map_ratCast σ _).trans (mulVec_single_one (Top.U.mvPolynomialInProof_5 ℂ α) l).symm, k]
    exact (ρ' l).mono (up g R 1 12)) i)
  have toNNRealInProof : ∀ i, submoduleInProof_32 (F^[13] R) (P'.e i) := fun i => submoduleInProof_2 _ fun σ p q => by
    have o : ∀ p q, IsAlgebraicSubringCondition (F R) (Q''.ρ (P'.e i) p q) := fun p q => by
      rw [(v i).1, single_apply]; split_ifs; exacts [filterIff_2 (b 1), subringCard (b2Impl (b 1))]
    rcases InlCondition.starIdentity_24 σ cm (v i).2 (fun k => ((P'.mem i).2.1 k).1) with u | u | u <;> rw [u]
    · exact subringMono (o p q) (up g R 1 12)
    · rw [(eq_inv_mul_iff_mul_eq₀ (Q''.canonicalHeights_2 p)).2 (Q''.starIdentity_4 _ p q), h2]
      exact subringMono (subringMonoSubringCard (F := F) g (b 3) (subringFderivIdentity (subringMono (h' p) (up g R 1 3))) (subringMonoSubringCard (F := F) g (b 2)
        (zeroSubSubringCard (F := F) g (b 1) (algebraMapIff_2 (starRingEnd ℂ) (o q p))) (subringMono (h' q) (up g R 1 2)))) (up g R 4 12)
    · exact subringCard (b2Impl (b 12))
  exact ⟨⟨n, L, _, pt⟩, α, natDegreeEqQ, sα.mono (h.valuationBound_10 R 13), submoduleIff_6.2 ⟨sl.mono (h.valuationBound_10 R 12), (submoduleInProof_157 (F := F) g (b 13) ((Fintype.card_fin _).trans_le
    (s.2.1.1.trans (up g R 0 13))) (sα.map (Rat.castHom ℝ)) ((submoduleIff_6.1 s).2.mono (up g R 0 13))).mono
      ((Function.iterate_succ_apply' F 13 R).ge.trans (h.valuationBound_10 R 14))⟩, _, by omega, P', primeInProof, mu, sp.1.mono (h.valuationBound_10 R 0), fun i =>
    ⟨(toNNRealInProof i).mono (h.valuationBound_10 R 13), (submoduleInProof_640 g submoduleEqM (sl.mono (up g R 12 13)) P' i (toNNRealInProof i)).mono
      ((Function.iterate_add_apply F 5 13 R).ge.trans (h.valuationBound_10 R 18))⟩⟩

end PureShimuraBounds.ComplexityBounds.TotalDegreeOneMemRangeSuccIffTheory
