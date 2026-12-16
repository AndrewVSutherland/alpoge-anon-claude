import P.SiegelModularVarieties.AnalyticDiscs.SubmoduleCondition
set_option autoImplicit false

noncomputable section
namespace SiegelModularVarieties.InrInlCondition
open Matrix Complex Filter Topology Metric SiegelModularVarieties.GaloisOrbitLemmas
open SiegelModularVarieties.SequenceOfBlowupsCondition (nonUnitalSubalgebra submoduleInProof_9 sym isTranscendenceBasisEqTrdeg submoduleInProof_11 submoduleInProof_13 castAddNatAdd castMatrix castMatrixMatrix ZModTailDistSigData inrIdentitySubmodule inrIdentity MvPolynomialSubgroupMemZeroLocusData)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev matrixInProof_73 (j : Bool) : nonUnitalSubalgebra g → nonUnitalSubalgebra (g + g) := Sum.map (supIdentity j) (supIdentity j)
theorem finSumFinEquivEqCond (j : Bool) (a : Fin g) : finSumFinEquiv.symm (supIdentity j a) = cond j (.inr a) (.inl a) := Equiv.symm_apply_apply _ _
theorem matrixEqCond (j : Bool) (p : nonUnitalSubalgebra g) : e2 g (matrixInProof_73 j p) = cond j (.inr p) (.inl p) := by
  cases j <;> cases p <;> simp [e2, finSumFinEquivEqCond]
theorem supIdentityIff {i j : Bool} {a b : Fin g} : supIdentity i a = supIdentity j b ↔ i = j ∧ a = b := by
  rw [supIdentity, supIdentity, Equiv.apply_eq_iff_eq]; cases i <;> cases j <;> simp
theorem xEqMatrix_2 (x : nonUnitalSubalgebra (g + g)) : ∃ j p, x = matrixInProof_73 j p := by
  rcases h : e2 g x with p | p
  exacts [⟨false, p, (e2 g).injective (h.trans (matrixEqCond false p).symm)⟩, ⟨true, p, (e2 g).injective (h.trans (matrixEqCond true p).symm)⟩]
section
variable {R : Type} [CommRing R]
theorem matrixIdentity_429 (a : Bool → matrixSymplecticGroup g R) (i j : Bool) (p q : nonUnitalSubalgebra g) : fromBlocksSubmatrix a (matrixInProof_73 i p) (matrixInProof_73 j q) = if i = j then a j p q else 0 := by
  rw [fromBlocksSubmatrix, submatrix_apply, matrixEqCond, matrixEqCond]; cases i <;> cases j <;> simp
theorem aEqB_57 {A B : matrixSymplecticGroup (g + g) R} (h : ∀ i j p q, A (matrixInProof_73 i p) (matrixInProof_73 j q) = B (matrixInProof_73 i p) (matrixInProof_73 j q)) : A = B := by
  ext x y
  obtain ⟨i, p, rfl⟩ := xEqMatrix_2 x
  obtain ⟨j, q, rfl⟩ := xEqMatrix_2 y
  exact h i j p q
def ofLinearMapToFun (g : ℕ) (R : Type) [CommRing R] : (Bool → matrixSymplecticGroup g R) →ₐ[R] matrixSymplecticGroup (g + g) R := .ofLinearMap
  { toFun := fromBlocksSubmatrix
    map_add' := fun a b => aEqB_57 fun i j p q => by simp only [Matrix.add_apply, matrixIdentity_429]; split_ifs <;> simp
    map_smul' := fun c a => aEqB_57 fun i j p q => by simp only [Matrix.smul_apply, matrixIdentity_429]; split_ifs <;> simp }
  (by simp [fromBlocksSubmatrix]) fun a b => by simp [fromBlocksSubmatrix, fromBlocks_multiply]
theorem fromBlocksTransposeMatrixIdentityGt (a : Bool → matrixSymplecticGroup g R) : (fromBlocksSubmatrix a)ᵀ = fromBlocksSubmatrix fun j => (a j)ᵀ := by simp [fromBlocksSubmatrix, fromBlocks_transpose]
theorem addIdentity_833 : fromBlocksSubmatrix (fun _ => J (Fin g) R) = J (Fin (g + g)) R := aEqB_57 fun i j p q => by
  rw [matrixIdentity_429]; cases p <;> cases q <;> by_cases h : i = j <;> simp [J, Matrix.one_apply, supIdentityIff, h]
theorem matrixMapApplyGt {R' : Type} [CommRing R'] (f : R → R') (h : f 0 = 0) (a : Bool → matrixSymplecticGroup g R) :
    (fromBlocksSubmatrix a).map f = fromBlocksSubmatrix fun j => (a j).map f := aEqB_57 fun i j p q => by
  simp only [Matrix.map_apply, matrixIdentity_429]; split_ifs <;> simp [h]
theorem mulIffEval (a b : Bool → matrixSymplecticGroup g R) : fromBlocksSubmatrix a * fromBlocksSubmatrix b = fromBlocksSubmatrix fun j => a j * b j := ((ofLinearMapToFun g R).map_mul a b).symm
end
def toFunSymplecticGroup (g : ℕ) : (Bool → submoduleAddSubmonoid g) →* submoduleAddSubmonoid (g + g) where
  toFun γ := ⟨fromBlocksSubmatrix fun j => (γ j).1, SymplecticGroup.mem_iff.2 (by
    rw [← addIdentity_833, fromBlocksTransposeMatrixIdentityGt, mulIffEval, mulIffEval]; exact congrArg fromBlocksSubmatrix (funext fun j => SymplecticGroup.mem_iff.1 (γ j).2))⟩
  map_one' := Subtype.ext (ofLinearMapToFun g ℤ).map_one
  map_mul' γ δ := Subtype.ext (mulIffEval (fun j => (γ j).1) fun j => (δ j).1).symm

theorem addIdentityMatrixIdentity : SupIdentityCondition := fun g => ⟨fun R _ => ⟨ofLinearMapToFun g R, fun _ => rfl, fromBlocksTransposeMatrixIdentityGt, addIdentity_833, matrixIdentity_429⟩, xEqMatrix_2, toFunSymplecticGroup g, fun _ => rfl⟩

def submoduleInProof_100 (g : ℕ) : submoduleInProof_9 g →ₗ[ℂ] Pt g where
  toFun := sym
  map_add' v w := by ext i j; simp only [sym, of_apply, Matrix.add_apply]; split_ifs <;> rfl
  map_smul' c w := by ext i j; simp only [sym, of_apply, Matrix.smul_apply]; split_ifs <;> rfl
theorem symIdentity_2 {τ : Pt g} (h : τ.IsSymm) : sym (isTranscendenceBasisEqTrdeg τ) = τ := by
  ext i j; simp only [sym, of_apply, isTranscendenceBasisEqTrdeg]; split_ifs; exacts [rfl, h.apply i j]
theorem fromBlocksPosDef_3 {A B : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) (hB : B.PosDef) : (fromBlocks A 0 0 B).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hB.1) fun x hx => ?_
  have a := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inl)
  have b := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ .inr)
  rw [star_trivial, fromBlocks_mulVec, dotProduct_block, zero_mulVec, zero_mulVec, add_zero, zero_add]
  by_cases h : x ∘ .inl = 0
  · exact add_pos_of_nonneg_of_pos a (hB.dotProduct_mulVec_pos fun h' => hx (funext (Sum.rec (congrFun h) (congrFun h'))))
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) b

theorem submoduleSym : CoefficientNormMvPolynomialCondition := by
  intro l1 j2Impl hValuationSubringGtPowerSeries _ g
  have subIsSymm := fun {g} v => ((j2Impl g).2.1 v).2
  have sd : ∀ v : Bool → submoduleInProof_9 g, sym (fromBlocksSym v) = _ := fun v => symIdentity_2 (((subIsSymm _).fromBlocks (by simp) (subIsSymm _)).submatrix _)
  have hs : ∀ v : Bool → submoduleInProof_9 g, (∀ j, v j ∈ submoduleInProof_11 g) → fromBlocksSym v ∈ submoduleInProof_11 (g + g) := fun v h => ⟨subIsSymm _, by
    have := (fromBlocksPosDef_3 (h false).2 (h true).2).submatrix finSumFinEquiv.symm.injective
    rw [sd, ← submatrix_map, fromBlocks_map]
    simpa using this⟩
  have jd : ∀ v : Bool → submoduleInProof_9 g, (∀ j, v j ∈ submoduleInProof_11 g) → castAddNatAdd (fromBlocksSym v) = fromBlocksSubmatrix fun j => castAddNatAdd (v j) := fun v h => by
    refine ((((l1 _).1 _ (hs v h)).2.2.2.2 _).1 ?_).symm
    have c := fun j => (((l1 _).1 _ (h j)).2.2.2.2 (castAddNatAdd (v j))).2 rfl
    unfold OfRealFromRowsCondition at c
    have e : fromRows (sym (fromBlocksSym v)) (1 : Pt (g + g)) = (fromBlocks (fromRows (sym (v false)) (1 : Pt g)) 0 0
        (fromRows (sym (v true)) (1 : Pt g))).submatrix (e2 g) finSumFinEquiv.symm := by
      ext x y
      obtain ⟨i, p, rfl⟩ := xEqMatrix_2 x
      rw [submatrix_apply, matrixEqCond, sd, ← submatrix_one_equiv finSumFinEquiv.symm, ← fromBlocks_one]
      cases i <;> cases p <;> simp only [Sum.map_inl, Sum.map_inr, fromRows_apply_inl, fromRows_apply_inr, submatrix_apply,
        finSumFinEquivEqCond] <;> rcases finSumFinEquiv.symm y with _ | _ <;> rfl
    rw [OfRealFromRowsCondition, e, matrixMapApplyGt _ ofReal_zero, fromBlocksSubmatrix, submatrix_mul_equiv, fromBlocks_multiply, c, c]
    ext x y
    simp only [submatrix_apply, Matrix.smul_apply]
    rcases e2 g x with _ | _ <;> rcases finSumFinEquiv.symm y with _ | _ <;> simp
  refine ⟨fun j => ⟨LinearMap.toContinuousLinearMap
      { toFun := symSubmatrix j
        map_add' := fun v w => congrArg (fun τ : Pt (g + g) => isTranscendenceBasisEqTrdeg (τ.submatrix (supIdentity j) (supIdentity j))) ((submoduleInProof_100 _).map_add v w)
        map_smul' := fun v w => congrArg (fun τ : Pt (g + g) => isTranscendenceBasisEqTrdeg (τ.submatrix (supIdentity j) (supIdentity j))) ((submoduleInProof_100 _).map_smul v w) },
      fun _ => rfl⟩, ⟨LinearMap.toContinuousLinearMap
      { toFun := fromBlocksSym
        map_add' := fun v w => funext fun p => ?_
        map_smul' := fun v w => funext fun p => ?_ }, fun _ => rfl⟩, fun j v h => ⟨subIsSymm _, ?_⟩,
    fun v => ⟨fun j => ?_, fun h => ⟨hs v h, jd v h, fun γ δ e => ?_, fun κ v' h' e j x => ?_⟩⟩⟩
  · have a : ∀ a b : submoduleInProof_9 g, sym (a + b) = sym a + sym b := (submoduleInProof_100 g).map_add
    simp only [fromBlocksSym, isTranscendenceBasisEqTrdeg, submatrix_apply, Pi.add_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · have a : ∀ b : submoduleInProof_9 g, sym (v • b) = v • sym b := (submoduleInProof_100 g).map_smul v
    simp only [fromBlocksSym, isTranscendenceBasisEqTrdeg, submatrix_apply, Pi.smul_apply, a]
    rcases finSumFinEquiv.symm p.1.1 with _ | _ <;> rcases finSumFinEquiv.symm p.1.2 with _ | _ <;> simp
  · rw [symSubmatrix, symIdentity_2 ((subIsSymm v).submatrix _)]
    exact h.2.submatrix fun a b e => (supIdentityIff.1 e).2
  · rw [symSubmatrix, sd, ← ((j2Impl g).2.1 (v j)).1]
    congr 1; ext a b; cases j <;> simp [finSumFinEquivEqCond]
  · obtain rfl : γ = toFunSymplecticGroup g δ := Subtype.ext e
    have a := fun j => ((j2Impl g).2.2.2 (δ j) _ (h j)).2.1
    have s : ∀ δ, castMatrix ℝ (toFunSymplecticGroup g δ) = fromBlocksSubmatrix fun j => castMatrix ℝ (δ j) := fun δ => matrixMapApplyGt Int.cast Int.cast_zero fun j => (δ j).1
    rw [← ((j2Impl _).2.1 (submoduleInProof_13 _ _)).1, (l1 _).2.1 ((j2Impl _).2.2.2 _ _ (hs v h)).2.1 (hs _ a) ?_, ((j2Impl _).2.1 _).1]
    refine (((hValuationSubringGtPowerSeries _).2.2 _).2 _ (hs v h)).trans (Eq.trans ?_ (jd _ a).symm)
    rw [castMatrixMatrix, ← map_inv, s, s, jd v h, mulIffEval, mulIffEval]
    exact congrArg fromBlocksSubmatrix (funext fun j => (((hValuationSubringGtPowerSeries _).2.2 _).2 _ (h j)).symm)
  · have q : ∀ v : Bool → submoduleInProof_9 g, (∀ j, v j ∈ submoduleInProof_11 g) → ∀ x y, (Sum.elim x y ∘ e2 g) ⬝ᵥ matrixInProof_17 (sym (fromBlocksSym v)) *ᵥ (Sum.elim x y ∘ e2 g) =
        x ⬝ᵥ matrixInProof_17 (sym (v false)) *ᵥ x + y ⬝ᵥ matrixInProof_17 (sym (v true)) *ᵥ y := fun v h x y => by
      rw [show matrixInProof_17 (sym (fromBlocksSym v)) = fromBlocksSubmatrix fun j => matrixInProof_17 (sym (v j)) from (congrArg₂ (fun a b => -(a * b)) addIdentity_833.symm (jd v h)).trans
        ((congrArg _ (mulIffEval _ _)).trans (map_neg (ofLinearMapToFun g ℝ) fun j => J (Fin g) ℝ * castAddNatAdd (v j)).symm), fromBlocksSubmatrix, submatrix_mulVec_equiv,
        comp_equiv_dotProduct_comp_equiv]
      simp [Function.comp_assoc, fromBlocks_mulVec]
    cases j
    · simpa [q v h, q v' h'] using e (Sum.elim x 0 ∘ e2 g)
    · simpa [q v h, q v' h'] using e (Sum.elim 0 x ∘ e2 g)

theorem injInjective_5 : LamSurjectiveCondition_2 := by
  intro j2Impl _ dbImpl g d e _ _ h S Γ H U
  obtain ⟨b1Impl, ⟨ι, hι⟩, -, b⟩ := dbImpl g
  choose π hπ using b1Impl
  have inj : Function.Injective (toFunSymplecticGroup g) := fun γ δ e => funext fun j => Subtype.ext (Matrix.ext fun p q => by
    simpa [toFunSymplecticGroup, matrixIdentity_429] using congrArg (fun a : submoduleAddSubmonoid (g + g) => a.1 (matrixInProof_73 j p) (matrixInProof_73 j q)) e)
  let E := (Subgroup.pi Set.univ Γ).equivMapOfInjective (toFunSymplecticGroup g) inj
  have hvImpl : ∀ {p : inrIdentitySubmodule (g + g) d e} {v : Bool → submoduleInProof_9 g}, (∀ j, (p.1, (v j, p.2.2)) ∈ S j) → ∀ j, v j ∈ submoduleInProof_11 g :=
    fun a j => (H j).2 _ (a j)
  refine ⟨_, fun j => (Pi.evalMonoidHom _ j).comp ((Subgroup.subtype _).comp E.symm.toMonoidHom),
    ⟨(H false).1.ne, fun p ⟨v, a, c⟩ => ⟨((H false).1.mem _ (c false)).1, fun γ _ => ((j2Impl _).2.2.2 γ _ (a ▸ ((b v).2 (hvImpl c)).1)).1⟩,
      ?_, fun finsuppStrictBound h0 => ?_, fun p ⟨v, a, c⟩ => ?_⟩, fun γ => congrArg (·.1.1) (E.apply_symm_apply γ).symm,
    fun j γ => (E.symm γ).2 j trivial, fun δ a => ⟨E ⟨δ, fun j _ => a j⟩, fun j => congrArg (·.1 j) (E.symm_apply_apply _)⟩⟩
  · rintro _ ⟨δ, a, rfl⟩ p ⟨v, c, c'⟩
    exact ⟨_, (congrArg _ c).trans (((b v).2 (hvImpl c')).2.2.1 _ δ rfl), fun j => (H j).1.intermediateFieldAlgebraicNumbers _ (a j trivial) _ (c' j)⟩
  · choose r tendstoGtAtTop B B1Impl B2Impl MatrixDetCondition using fun j => (H j).1.loc finsuppStrictBound h0
    have addBound_2 : ∀ j, ∀ σ ∈ B j, ContinuousAt (fun w => (σ w).2) finsuppStrictBound := fun j σ a =>
      ((B2Impl j σ a).1 finsuppStrictBound (mem_ball_self (tendstoGtAtTop j))).continuousAt.snd
    have fromBlocksIdentity : ∀ᶠ w in 𝓝 finsuppStrictBound, ∀ j, w ∈ ball finsuppStrictBound (r j) := eventually_all.2 fun j => ball_mem_nhds _ (tendstoGtAtTop j)
    have fin := Set.Finite.pi' B1Impl
    have ev : ∀ᶠ w in 𝓝 finsuppStrictBound, ∀ σ ∈ {σ : Bool → _ | ∀ j, σ j ∈ B j}, ∀ j,
        ((σ j w).2 = (σ false w).2 ↔ (σ j finsuppStrictBound).2 = (σ false finsuppStrictBound).2) :=
      (eventually_all_finite fin).2 fun σ a => eventually_all.2 fun j => by
        by_cases c : (σ j finsuppStrictBound).2 = (σ false finsuppStrictBound).2
        · obtain ⟨W, w1Impl, w2Impl⟩ := U (finsuppStrictBound, (σ false finsuppStrictBound).2) h0
          filter_upwards [fromBlocksIdentity, (continuousAt_id.prodMk (addBound_2 _ _ (a false))).preimage_mem_nhds w1Impl,
            (continuousAt_id.prodMk (addBound_2 _ _ (a j))).preimage_mem_nhds (c ▸ w1Impl)] with w x y z
          exact iff_of_true (Prod.ext_iff.1 (w2Impl ⟨z, j, _, (B2Impl j _ (a j)).2 w (x j)⟩
            ⟨y, false, _, (B2Impl _ _ (a false)).2 w (x false)⟩ rfl)).2 c
        · exact (((addBound_2 _ _ (a j)).ne_iff_eventually_ne (addBound_2 _ _ (a false))).1 c).mono fun w x => iff_of_false x c
    obtain ⟨s, s0, hs⟩ := Metric.mem_nhds_iff.1 (fromBlocksIdentity.and ev)
    refine ⟨s, s0, _, (fin.inter_of_left {σ | ∀ j, (σ j finsuppStrictBound).2 = (σ false finsuppStrictBound).2}).image
      fun σ w => (ι fun j => (σ j w).1, (σ false w).2), ?_, fun p ⟨v, a, c⟩ x => ?_⟩
    · rintro _ ⟨σ, ⟨a, c⟩, rfl⟩
      have analyticAtGtPolynomial := fun j w x => (B2Impl j _ (a j)).1 w ((hs x).1 j)
      refine ⟨fun w x => ((ι.analyticAt _).comp (AnalyticAt.pi fun j => analyticAt_fst.comp (analyticAtGtPolynomial j w x))).prod
        (analyticAt_snd.comp (analyticAtGtPolynomial false w x)), fun w x => ⟨_, hι _, fun j => ?_⟩⟩
      have := (B2Impl j _ (a j)).2 w ((hs x).1 j)
      rwa [← Prod.mk.eta (p := σ j w), ((hs x).2 σ a j).2 (c j)] at this
    · choose δ d1 σ d2 d3 using fun j => MatrixDetCondition j _ (c j) ((hs x).1 j)
      have u := fun j => congrArg Prod.snd (d3 j)
      refine ⟨toFunSymplecticGroup g δ, ⟨δ, fun j _ => d1 j, rfl⟩, _, ⟨σ, ⟨d2, fun j => ((hs x).2 σ d2 j).1 ((u j).symm.trans (u false))⟩, rfl⟩,
        Prod.ext (a.trans ?_) (u false)⟩
      refine Eq.trans (congrArg fromBlocksSym (funext fun j => congrArg Prod.fst (d3 j))) (Eq.trans ?_ (congrArg (submoduleInProof_13 _) (hι _).symm))
      exact (((b _).2 fun j => (H j).2 _ ((B2Impl j _ (d2 j)).2 _ ((hs x).1 j))).2.2.1 _ δ rfl).symm
  · choose W w1Impl w2Impl using fun j => (H j).1.inj _ (c j)
    have idealSpan : ∀ {p : inrIdentitySubmodule (g + g) d e} {v}, p.2.1 = fromBlocksSym v → ∀ j, π j p.2.1 = v j := fun {p v} a j => by rw [hπ, a, (b v).1]
    refine ⟨{q | ∀ j, (q.1, (π j q.2.1, q.2.2)) ∈ W j}, eventually_all.2 fun j => ContinuousAt.preimage_mem_nhds
      (f := fun q : inrIdentitySubmodule (g + g) d e => (q.1, (π j q.2.1, q.2.2))) (by fun_prop) (by rw [idealSpan a]; exact w1Impl j), ?_⟩
    rintro q ⟨⟨x, x1, x2Impl⟩, powBoundInProof_2⟩ q' ⟨⟨y, y1Impl, y2⟩, hRLeY⟩ e
    have u := fun j => w2Impl j ⟨x2Impl j, idealSpan x1 j ▸ powBoundInProof_2 j⟩ ⟨y2 j, idealSpan y1Impl j ▸ hRLeY j⟩ e
    exact Prod.ext e (Prod.ext (x1.trans ((congrArg fromBlocksSym (funext fun j => congrArg (·.2.1) (u j))).trans y1Impl.symm))
      (congrArg (·.2.2) (u false)))

end SiegelModularVarieties.InrInlCondition
