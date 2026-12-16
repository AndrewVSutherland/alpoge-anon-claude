import P.PureShimuraVarieties.AdelicGaloisAction.BaseSuppPowThree

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace PureShimura.FlipClosedCondition.K
open Matrix Polynomial PureShimura.L
open Lie (colIdentity IsUnitCondition)
open NormedSpace (exp)
open Lie Top Top.U
variable {D G H : Dt}

theorem singleIdentityMulOne : ColIdentityValuationPrimesCondition D D 1 := fun x h h' _ c e _ => by
  rw [singleIdentity_4] at c e
  rw [mul_one, one_mul] at e
  exact injectiveLieAlgebra D.mem e ▸ one_mulVec x ▸ c
theorem mulVecMulVecOneMulVec_2 (rtImpl : InjectiveMulVecCondition_2) {α β} (r : ColIdentityValuationPrimesCondition D G α) (l : SubalgebraMatrixCondition_2 G.L H.L β) (i : Function.Injective β.mulVec)
    (f : SubfieldWittVectorCondition H (LinearMap.range β.mulVecLin)) : ColIdentityValuationPrimesCondition D H (β * α) := fun x h h' a c e z => by
  obtain ⟨γ, u, k⟩ := rtImpl G H β l i f
  have l' : SubalgebraMatrixCondition_2 G.L H.L (idealEqFinrank β) := l.ofRealIdentity_3 ℂ
  have v : ∀ y, γ *ᵥ idealEqFinrank β *ᵥ y = y := fun y => by rw [mulVec_mulVec, u, one_mulVec]
  rw [castEqMatrix] at a c e z
  rw [← mulVec_mulVec] at a c
  refine r x h (γ *ᵥ h') (matrixMulAssoc_7 u (l' _).symm a) (v _ ▸ colIdentity_11 k c :) ?_ fun b w => ?_
  · simpa only [← Matrix.mul_assoc, k, Matrix.mul_assoc _ γ, u, mul_one, Matrix.one_mul] using congrArg (γ * ·) e
  rw [← v b, colIdentity, ← SubalgebraMatrixCondition_2.colIdentity k, show _ *ᵥ idealEqFinrank β *ᵥ b = 0 from z _ (by rw [← Matrix.mul_assoc, ← l', Matrix.mul_assoc, w, Matrix.mul_zero]),
    mulVec_zero]
theorem colIdentity_18 {m : ℕ} {F : Fin m → Dt} {ι π} (d : DsImpl D F ι π) {x y : MatrixMvPolynomialCondition D.n ℂ}
    (h : ∀ j, numberFieldHeight (colIdentity (F j).L ℂ) (idealEqFinrank (π j) *ᵥ x) (idealEqFinrank (π j) *ᵥ y)) : numberFieldHeight (colIdentity D.L ℂ) x y := by
  have o : ∀ i j, j ≠ i → ∀ v, idealEqFinrank (π i) *ᵥ idealEqFinrank (ι j) *ᵥ v = 0 := fun i j e v => by
    rw [mulVec_mulVec, ← castEqMatrix, d.killingFormEqZero i j e, idealEqFinrank, Matrix.map_zero _ Rat.cast_zero, zero_mulVec]
  have : ∀ s : Finset (Fin m), numberFieldHeight (colIdentity D.L ℂ) x (x + ∑ j ∈ s, idealEqFinrank (ι j) *ᵥ idealEqFinrank (π j) *ᵥ (y - x)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using .refl
    | insert i s n k =>
      have S : subringInProof_5 D.L (F i).L (idealEqFinrank (ι i)) (idealEqFinrank (π i)) := (d.smImpl i).ofRealIdentity_3 ℂ
      obtain ⟨c, e⟩ : ∃ c, x + ∑ j ∈ s, idealEqFinrank (ι j) *ᵥ idealEqFinrank (π j) *ᵥ (y - x) = idealEqFinrank (ι i) *ᵥ idealEqFinrank (π i) *ᵥ x + c := ⟨_, (add_sub_cancel _ _).symm⟩
      have z := congrArg (idealEqFinrank (π i) *ᵥ ·) e
      beta_reduce at z
      rw [mulVec_add, mulVec_add, mulVec_sum, Finset.sum_eq_zero fun j a => o i j (ne_of_mem_of_not_mem a n) _,
        mulVec_mulVec _ (idealEqFinrank (π i)), S.one, one_mulVec, add_right_inj] at z
      rw [Finset.sum_insert n, add_left_comm, e, ← add_assoc, ← mulVec_add, ← mulVec_add, sub_add_cancel]
      exact (e ▸ k :).trans (ofRealIdentity_17 (idealEqFinrank (ι i) *ᵥ · + c) (idealEqFinrank (ι i) *ᵥ ·) (fun _ _ => by rw [add_sub_add_right_eq_sub, mulVec_sub])
        (fun a b => by
          rw [colIdentity, colIdentity, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, mulVecDotProductEq _ c, valueEqZero_5, S.varLocalHeight.colIdentity]
          simp only [mulVec_mulVec _ (ad D.L ℂ c), S.algebraicIndependentElim c, ← z, valueEqZero, Matrix.mul_zero, zero_mulVec, neg_zero, add_zero]) (h i))
  have e : ∑ j, idealEqFinrank (ι j) * idealEqFinrank (π j) = 1 := by
    simp only [← castEqMatrix]
    exact (map_sum (Rat.castHom ℂ).mapMatrix _ _).symm.trans ((congrArg idealEqFinrank d.sum).trans singleIdentity_4)
  simpa only [supportEqOne e, add_sub_cancel] using this .univ

theorem canonicalHeights_20 (ext : PtsMatrixCondition_2) (sp : AdelicGaloisAction.MvPolynomialSubgroupCondition) : LiePtsConditionCondition_2 := fun hc fullEqSingle matrixEqAeval factorialBound up _ rtImpl aevalIdentity injectiveIdentity D tiImpl => by
  obtain ⟨m, F, π, a, b⟩ := Top.U.mulEqSubring hc D
  have notBallCountable : ∀ {G α}, KInProof D G α 0 → Function.Injective α.mulVec := fun l => (injective_iff_map_eq_zero (mulVecLin _)).2 fun x e => by
    obtain ⟨⟨U, c, u1, primrecGtUnpair⟩, -⟩ := sp D
    exact c.inf_eq_bot.le ⟨(primrecGtUnpair _ tiImpl.1.1).2.2 _ tiImpl trivial, (u1 x).2 (l.ker x e)⟩
  have one : ∀ j, ∃ G α E, KInProof (F j) G α 0 ∧ Function.Injective α.mulVec ∧ Nonempty (submoduleInProof_22 G E) ∧ SubmoduleColIdentityCondition G.L ∧ ColIdentityValuationPrimesCondition (F j) G α := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y⟩ := fullEqSingle _ _ _ (F j).mem (a j).1
    have x' := connectedComponentIn_subset _ _ x
    have J0Impl : J ≠ 0 := fun z => (a j).2.1 (yEqZero_6 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (F j).mem)))
    obtain ⟨σ, s⟩ := valueNeZero_34 P x' J0Impl
    by_cases t : Aᵀ = A ∧ 2 ≤ r
    · obtain ⟨n, L, φ, e1, e2, e3Impl, Q, f, e⟩ := ext _ _ _ x' _ _ _ P E cm cm le_rfl
      exact ⟨⟨n, L, _, e2⟩, _, E, matrixZeroMul hc (castInProof_21 e1) (injectiveCast e1.1) x (toREqCardIdentity φ ▸ e2) (toREqCardIdentity φ ▸ mem_connectedComponentIn e2),
        injectiveCast e1.1, ⟨submoduleInProof_286 (D := ⟨n, L, _, e2⟩) Q cm ⟨f, t.1, t.2, σ, e ▸ s⟩⟩, posOfNeZeroMem Q e2, 
        Matrix.mul_one (φ.map (Int.cast : ℤ → ℚ)) ▸ mulVecMulVecOneMulVec_2
          (H := ⟨n, L, _, e2⟩) rtImpl singleIdentityMulOne (castInProof_21 e1) (injectiveCast e1.1) ⟨subLinearMap (castInProof_21 e1), e3Impl.trans (Submodule.span_mono
            fun _ ⟨ω, v, p, q⟩ => ⟨ω, p, _, ⟨v, rfl⟩, q⟩)⟩⟩
    obtain ⟨G, α, l, i, p, q, k, z⟩ := injectiveIdentity ⟨_, _, J, x'⟩ E r A P cm J0Impl ((matrixEqAeval r A _ P.aevalIff_3.1 (Set.forall_mem_range.2 y)
      ⟨_, ⟨σ, rfl⟩, s⟩).resolve_right fun h => t (h.elim (fun h => (isSymmSubmatrixEq h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega)
        (·.elim (fun h => (isSymmSubmatrixEq h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega) fun h =>
          ⟨(isSymmSubmatrixEq h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩)))
    refine ⟨G, α, E, ⟨l.lie, l.cenImpl, fun y u => l.mem y ((connectedComponentIn_eq x).le u), fun v e y u => l.ker v e y
      ((connectedComponentIn_eq x).le u)⟩, i, p, q, fun v h h' g c e w => ?_⟩
    have l' : SubalgebraMatrixCondition_2 (F j).L G.L (idealEqFinrank α) := SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ l.lie
    obtain ⟨β, u⟩ := mvPolynomialEqT i
    replace u := (castEqMatrix _ _).symm.trans ((congrArg idealEqFinrank u).trans singleIdentity_4)
    obtain rfl := sub_eq_zero.1 (z (h' - idealEqFinrank α *ᵥ h) (by rw [subIdentity, Matrix.sub_mul, e, l', sub_self]) fun b o => by
      rw [colIdentity, subIdentity, sub_mulVec, show _ *ᵥ b = 0 from w b o, mulVecDotProductEq, mulVec_mulVec, o, zero_mulVec, neg_zero, sub_zero])
    exact aevalIdentity ⟨_, _, J, x'⟩ E r A P t v h (matrixMulAssoc_7 u (l' _).symm g) (matrixMulAssoc_7 u e (traceIdentity_13 c g).1) fun σ => let ⟨_, d, f⟩ := k σ
      (f v).symm.trans (.trans ⟨xMemK_2 d (derivationInProof_5 c), xMemK_2 d c⟩ (f h))
  choose G α E' l i p s r using one
  choose k hk using fun j => up _ _ (p j)
  obtain ⟨G₀, ι, ρ, d⟩ := existsLinearMapAddIdentity G
  obtain ⟨γ, g0Impl, g⟩ := d.linearIndependentIdentity (fun j => (a j).2.2.1) b l
  obtain ⟨F₀, ι', ρ', d'⟩ := existsLinearMapAddIdentity F
  obtain ⟨γ', g1, g'⟩ := d'.linearIndependentIdentity (fun j => (a j).2.2.1) b fun j => matrixZeroMul (α := 1) hc (fun x => by simp) (fun _ _ => by simp)
    (mem_connectedComponentIn (F j).mem) (by simpa [matrixEqOne] using (F j).mem) (by
      rw [matrixEqOne, one_mulVec]; exact mem_connectedComponentIn (F j).mem)
  simp only [mulVec_zero, Finset.sum_const_zero, Matrix.one_mul] at g g' g1
  choose τ t using fun j => show ∃ τ : Matrix (Fin D.n) (Fin (F j).n) ℚ, π j * τ = 1 from
    let ⟨f, e⟩ := (toLin' (π j)).exists_rightInverse_of_surjective
      (Submodule.eq_top_of_finrank_eq ((a j).2.2.2.trans (Module.finrank_fin_fun ℚ).symm))
    ⟨LinearMap.toMatrix' f, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', e, toLin'_one])⟩
  obtain ⟨β', u', k'⟩ := rtImpl D F₀ γ' g'.lie (notBallCountable g') ⟨subLinearMap g'.lie, fun v _ => supportEqOne d'.sum v ▸ sum_mem fun j _ =>
    Submodule.subset_span ⟨ι' j * ρ' j, fun z => by rw [Matrix.mul_assoc, (d'.smImpl j).continuousLinearMapProj, ← Matrix.mul_assoc, ← (d'.smImpl j).algebraicIndependentElim,
      Matrix.mul_assoc], _, ⟨τ j *ᵥ ρ' j *ᵥ v, rfl⟩, by
        rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ (ρ' j), g1, mulVec_mulVec _ (π j), t, one_mulVec]⟩⟩
  have tendstoGtAtTop : ColIdentityValuationPrimesCondition D G₀ γ := fun x h h' q c e z => by
    have v : ∀ y, β' *ᵥ idealEqFinrank γ' *ᵥ y = y := fun y => by rw [mulVec_mulVec, u', one_mulVec]
    refine v x ▸ v h ▸ colIdentity_11 k' (colIdentity_18 d' fun j => ?_)
    have S : subringInProof_5 G₀.L (G j).L (idealEqFinrank (ι j)) (idealEqFinrank (ρ j)) := (d.smImpl j).ofRealIdentity_3 ℂ
    have w : idealEqFinrank (ρ j) * idealEqFinrank γ = idealEqFinrank (α j) * idealEqFinrank (π j) := by rw [← castEqMatrix, g0Impl, castEqMatrix]
    have w' : idealEqFinrank (α j) *ᵥ idealEqFinrank (π j) *ᵥ x = idealEqFinrank (ρ j) *ᵥ idealEqFinrank γ *ᵥ x := by rw [mulVec_mulVec, mulVec_mulVec, w]
    rw [mulVec_mulVec, mulVec_mulVec, ← castEqMatrix, g1]
    refine r j _ _ (idealEqFinrank (ρ j) *ᵥ h') (w' ▸ matrixMulAssoc_7 S.one (S.algebraicIndependentElim _) q) (w' ▸ colIdentity_11 S.continuousLinearMapProj c) ?_ fun b o => ?_
    · have := congrArg (idealEqFinrank (ρ j) * · * idealEqFinrank (τ j)) e
      simp only [← Matrix.mul_assoc, S.continuousLinearMapProj h', w] at this
      rwa [Matrix.mul_assoc _ _ (idealEqFinrank γ), w, Matrix.mul_assoc (idealEqFinrank (α j)), (show SubalgebraMatrixCondition_2 D.L (F j).L (idealEqFinrank (π j)) from SubalgebraMatrixCondition_2.ofRealIdentity_3 ℂ (a j).2.2.1.1) h,
        Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← castEqMatrix (π j), t, singleIdentity_4, Matrix.mul_one,
        Matrix.mul_one] at this
    rw [← one_mulVec b, ← S.one, ← mulVec_mulVec, colIdentity, ← S.continuousLinearMapProj.colIdentity, show _ *ᵥ idealEqFinrank (ι j) *ᵥ b = 0 from z _ (by
      rw [S.inc, Matrix.mul_assoc, w, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (idealEqFinrank (α j)), o]; simp), mulVec_zero]
  classical
  obtain ⟨q, E, r1, r2, cm, sp, e⟩ := factorialBound (Finset.univ.image E') (G₀.n + ∑ j, k j) fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact (p j).some.cm
  obtain ⟨D', β, x, y, o, w⟩ := cardLeMinpoly cm (fun j => (d.smImpl j).hom (d.y0Impl j)) (fun j x => ⟨_, (d.smImpl j).productSubmodules x⟩) (fun x h y _ => by
    rw [xEqY_27 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    hk j E cm t.1 (le_trans (Nat.mul_le_mul_right _ (le_add_left
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)))) t.2)
  have c := matrixInProof_412 g x
  rw [mulVec_zero, add_zero] at c
  refine ⟨D', _, _, ⟨c.lie, fun y u => add_zero (matrixInProof_4 (β * γ) *ᵥ y) ▸ c.mem y u⟩, notBallCountable c, ⟨y, E, o, w, q, r1, r2, fun ν n1 n2Impl f f1 f2 =>
    sp ν n1 n2Impl f f1 (f2.trans (le_add_right (β.mulVecLin.finrank_range_le.trans_eq (Module.finrank_fin_fun ℚ))))⟩,
    fun v => ⟨_, mulVec_mulVec v β γ⟩, mulVecMulVecOneMulVec_2 rtImpl tendstoGtAtTop x.lie ((injective_iff_map_eq_zero β.mulVecLin).2 fun v (h : β *ᵥ v = 0) =>
      xEqY_27 d.sum fun j => (xEqZero_2 (G j).mem (ext_iff_mulVec.2 fun z => ?_)).trans (mulVec_zero _).symm) y⟩
  have b1Impl : ∀ u z, (β * ι j) *ᵥ ad (G j).L ℚ (ρ j *ᵥ u) *ᵥ z = ad D'.L ℚ (β *ᵥ u) *ᵥ (β * ι j) *ᵥ z := fun u z => by
    rw [mulVec_mulVec, Matrix.mul_assoc, ← (d.smImpl j).algebraicIndependentElim, ← Matrix.mul_assoc, x.lie, Matrix.mul_assoc, mulVec_mulVec]
  rcases (s j).2 (LinearMap.ker (β * ι j).mulVecLin) fun u z h => (((d.smImpl j).varLocalHeight.mul x.lie).colIdentity u z).trans (by
    rw [show _ *ᵥ z = 0 from h, mulVec_zero]) with n | n
  · exact (n.le ((b1Impl v z).trans (by rw [h, valueEqZero, zero_mulVec]))).trans (zero_mulVec z).symm
  refine ((a j).2.1 (MulVecNegTopTheory.injectiveMatrix_8 (LinearMap.ker_eq_bot.2 (i j)) ((add_zero _).symm.trans ((yEqZero_6 hc (xEqZero_2 (G j).mem
    (ext_iff_mulVec.2 fun z => (wMembership (W := ⊥) (fun u _ => ?_) z yMemSubmodule).trans (zero_mulVec z).symm))
      ((l j).mem _ (mem_connectedComponentIn (F j).mem))).trans (mulVec_zero _).symm)))).elim
  rw [← d.y0Impl, ← (d.smImpl j).productSubmodules u, ← matrixIdentity_8, ← (matrixInProof_486 (d.smImpl j).continuousLinearMapProj).colIdentity, x.ker _ ((mulVec_mulVec u β (ι j)).trans (n.ge trivial)) _
    (mem_connectedComponentIn G₀.mem), mulVec_zero]
  exact zero_mem _

end PureShimura.FlipClosedCondition.K
