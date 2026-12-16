import P.MixedShimuraVarieties.JacobiForms.IsSaturated
import P.MixedShimuraVarieties.CutOutByForms.SEqMvPolynomial

set_option autoImplicit false
noncomputable section
namespace MixedShimura.mvPolynomialInProof_2
section
open Matrix Complex PureShimura PureShimura.L Set Module
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial UniformlyEncardCondition)
open SiegelModularVarieties.F (inrBound)
theorem iffSubmodule_5 {ι R : Type} [Fintype ι] [Field R] [CharZero R] {U : Submodule ℚ (ι → ℚ)} {y : ι → R} :
    y ∈ OptimalSubvarieties.submoduleInProof_88 R (U : Set (ι → ℚ)) ↔ ∀ φ : R →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  unfold OptimalSubvarieties.submoduleInProof_88
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h using Submodule.span_induction with
    | mem y h =>
      obtain ⟨x, h, rfl⟩ := h
      exact fun φ => (congrArg (· ∈ U) (funext fun i => ((mul_comm _ _).trans (φ.map_smul (x i) 1).symm).trans
        (congrArg φ (Rat.smul_one_eq_cast R _)))).mp (U.smul_mem (φ 1) h)
    | zero => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_zero)).mpr U.zero_mem
    | add y z _ _ hy hz => exact fun φ => (congrArg (· ∈ U) (funext fun i => φ.map_add _ _)).mpr (U.add_mem (hy φ) (hz φ))
    | smul c y _ hy => exact fun φ => hy (φ ∘ₗ LinearMap.mulLeft ℚ c)
  · classical
    have b := Basis.ofVectorSpace ℚ R
    rw [show y = ∑ k ∈ Finset.univ.biUnion fun i => (b.repr (y i)).support, b k • fun i => (b.repr (y i) k : R) from
      funext fun i => (b.linearCombination_repr (y i)).symm.trans ((Finsupp.sum_of_support_subset _
        (Finset.subset_biUnion_of_mem (fun i => (b.repr (y i)).support) (Finset.mem_univ i)) _ fun _ _ => by simp).trans
          (by simp [Rat.smul_def, mul_comm]))]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h (b.coord k), rfl⟩)
variable {n : ℕ} {D : Datum n} {μ₀ a x : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)} {γ : memPts n} {G : Submodule ℚ (Fin n ⊕ Fin n → ℚ)}
theorem countableSubmodule : Countable (Submodule ℚ (Fin n ⊕ Fin n → ℚ)) := Function.Surjective.countable
  (f := fun s : Finset (Fin n ⊕ Fin n → ℚ) => Submodule.span ℚ (s : Set (Fin n ⊕ Fin n → ℚ))) fun U => IsNoetherian.noetherian U
theorem existsSubmodule_46 (u : x ∈ hermitianDomain D μ₀) :
    ∃ G, submoduleInProof_49 D G ∧ x ∈ ringHomBound D μ₀ a G ∧ ∀ G', submoduleInProof_49 D G' → x ∈ ringHomBound D μ₀ a G' → ringHomBound D μ₀ a G ⊆ ringHomBound D μ₀ a G' :=
  ⟨sInf {G | submoduleInProof_49 D G ∧ x ∈ ringHomBound D μ₀ a G}, ⟨fun y v z w => Submodule.mem_sInf.2 fun _ h => h.1.1 y (sInf_le h v) z (sInf_le h w),
    fun s m => ⟨Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).1, Submodule.mem_sInf.2 fun _ h => (h.1.2 s m).2⟩⟩,
    ⟨u, iffSubmodule_5.2 fun φ => Submodule.mem_sInf.2 fun _ h => iffSubmodule_5.1 h.2.2 φ⟩,
    fun G' t m _ h => ⟨h.1, iffSubmodule_5.2 fun φ => Submodule.mem_sInf.1 (iffSubmodule_5.1 h.2 φ) G' ⟨t, m⟩⟩⟩
theorem submoduleIdentity_212 (h : valuationSubringArithmeticAction D μ₀ γ⁻¹) (u : submoduleInProof_49 D G) : ∃ G', submoduleInProof_49 D G' ∧ ac γ '' ringHomBound D μ₀ a G = ringHomBound D μ₀ a G' := by
  let L := (fromBlocks (1 : FlipCondition n ℚ) 0 0 (idealIdentity ℚ γ⁻¹)).mulVecLin
  have e : ∀ y, L y = Sum.elim (y ∘ .inl) (idealIdentity ℚ γ⁻¹ *ᵥ y ∘ .inr) := fun y => by simp [L, fromBlocks_mulVec]
  have k : ∀ μ, μ ∈ ringHomBound D μ₀ a (G.comap L) ↔ ac γ⁻¹ μ ∈ ringHomBound D μ₀ a G := fun μ =>
    and_congr ⟨h.zModIff, fun v => mulIdentityInvMulCancelEq γ⁻¹ μ ▸ h.mem' v⟩ (iffSubmodule_5.trans (.trans (forall_congr' fun φ => iff_of_eq (congrArg (· ∈ G)
      ((e _).trans (funext fun o => by
        cases o <;> simp [ac, mulVec, dotProduct, ← zsmul_eq_mul])))) iffSubmodule_5.symm))
  refine ⟨G.comap L, ⟨fun y v z w => ?_, fun s m => ⟨?_, ?_⟩⟩, Subset.antisymm (forall_mem_image.2 fun μ m =>
    (k _).2 ((mulIdentityInvMulCancelEq γ μ).symm ▸ m)) fun μ m => ⟨_, (k μ).1 m, mulIdentityInvMulCancelEq γ⁻¹ μ⟩⟩ <;> rw [Submodule.mem_comap, e]
  · simpa only [e, Sum.elim_comp_inl, Sum.elim_comp_inr, (h.mvPolynomialIsHomogeneous_2 ℚ).colIdentity] using u.1 _ v _ w
  · exact (congrArg (Sum.elim s · ∈ G) (mulVec_zero _)).mpr (u.2 s m).1
  · exact (congrArg (Sum.elim (fun _ => 0) · ∈ G) (funext fun i => Rat.cast_injective (α := ℂ) (congrFun
      ((ofRealEqIdealIdentity s).symm.trans (h.aevalEqU (sMembership_4 (Submodule.subset_span ⟨s, m, rfl⟩)))) i))).mpr (u.2 s m).2
variable (aut : SubfieldCountableCondition) (psImpl : ClosedFormsCondition) (p : μ₀ ∈ pts D)
include aut p
theorem autFromRows (u : submoduleInProof_49 D G) : SubmoduleMemPtsCondition D (ringHomBound D μ₀ a G) := fun s c x m => ⟨((aut _ D μ₀ p).2.1 x m.1).1 s (sMembership_4 c), by
  let j := (fromRows (0 : FlipCondition n ℂ) (1 : FlipCondition n ℂ)).mulVecLin
  have e : ∀ y, j y = Sum.elim (0 : MatrixMvPolynomialCondition n ℂ) y := fun y => by simp [j, fromRows_mulVec]
  rw [show Sum.elim a ((1 + ad D.L ℂ s) *ᵥ x) = Sum.elim a x + j (ad D.L ℂ s *ᵥ x) by
    rw [e, add_mulVec, one_mulVec]; ext o; cases o <;> simp]
  refine add_mem m.2 ((Submodule.span_le (p := Submodule.comap (j ∘ₗ toLin' (ad D.L ℂ s) ∘ₗ LinearMap.funLeft ℂ ℂ Sum.inr)
    (OptimalSubvarieties.submoduleInProof_88 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ m.2 :)
  rintro _ ⟨y, b, rfl⟩
  refine ((Submodule.span_le (p := Submodule.comap (j ∘ₗ (mulVecBilin ℂ ℂ).flip (ofRealIdentity_3 ℂ (y ∘ .inr)) ∘ₗ matrixInProof_14 D.L ℂ)
    (OptimalSubvarieties.submoduleInProof_88 ℂ (G : Set (Fin n ⊕ Fin n → ℚ))))).2 ?_ c :)
  rintro _ ⟨z, d, rfl⟩
  refine Submodule.subset_span ⟨_, u.1 _ (u.2 z d).2 y b, (((congrArg j (comapIdentityIdentity_18 z _)).trans (e _)).trans (funext fun o => ?_)).symm⟩
  cases o
  · exact ((congrArg (fun A => ((A *ᵥ _) _ : ℚ) : FlipCondition n ℚ → ℂ) valueEqZero).trans (by simp)).symm
  · rfl⟩
theorem submoduleIff_79 {S} : SubmoduleElimCondition_4 D μ₀ Γ a S ↔ ∃ G, submoduleInProof_49 D G ∧ (ringHomBound D μ₀ a G).Nonempty ∧ S = inrBound ac Γ (ringHomBound D μ₀ a G) :=
  exists_congr fun _ => and_assoc.symm.trans (and_congr_right fun u => by
    rw [← eqvEqInrBound (autFromRows aut p u)]
    exact and_congr_left fun e => e ▸ ⟨fun ⟨_, x, m, _⟩ => ⟨x, m⟩, fun ⟨x, m⟩ => ⟨x, x, m, eqvInProof_20 x⟩⟩)
include psImpl
theorem powLeAck (n1 : SiegelModularVarieties.F.submoduleMatrix) (n2Impl : SiegelModularVarieties.F.submoduleMatrix_16) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) {a₁ : MatrixMvPolynomialCondition n ℂ}
    (sp : ∀ Λ S, DimCondition D μ₀ Λ → SubmoduleElimCondition_4 D μ₀ Λ a₁ S → SiegelModularVarieties.F.Subvariety (hermitianDomain D μ₀) (forms D μ₀ Λ) S) {Γ₀ N} (a₀ : DimCondition D μ₀ Γ₀) (a : DimCondition D μ₀ Γ)
    (n0 : SiegelModularVarieties.F.EmptyClosedUnionDimData (hermitianDomain D μ₀) (forms D μ₀ Γ₀)) (g0Impl : SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.GeneralPositionImpl (hermitianDomain D μ₀) (forms D μ₀ Γ₀))
    (o : SiegelModularVarieties.F.ClosedConditionCondition_2 (hermitianDomain D μ₀) (forms D μ₀ Γ₀) (SubmoduleElimCondition_4 D μ₀ Γ₀ a₁))
    (d : IsGreatest (SiegelModularVarieties.F.chains (hermitianDomain D μ₀) (forms D μ₀ Γ₀) (hermitianDomain D μ₀)) N) :
    OptimalSubvarieties.ZilberPinkHolds (hermitianDomain D μ₀) (forms D μ₀ Γ) (SubmoduleElimCondition_4 D μ₀ Γ a₁) (Eqv D Γ) N := by
  obtain ⟨Λ, l, b, nm⟩ := (aut _ D μ₀ p).2.2 Γ Γ₀ a a₀
  have c := valuationIdentity_6 aut psImpl p a₀ b (l.trans inf_le_right) nm
  have c' := valuationIdentity_6 aut psImpl p a b (l.trans inf_le_left) nm
  have no := c.noeth n0.wf n0.bdd
  have mv : ∀ {G}, DimCondition D μ₀ G → ∀ S, SubmoduleElimCondition_4 D μ₀ Λ a₁ S → ∀ γ ∈ (⊤ : Subgroup G), SubmoduleElimCondition_4 D μ₀ Λ a₁ (ac γ.1 '' S) := fun g S h γ _ => by
    obtain ⟨U, u, t, rfl⟩ := (submoduleIff_79 aut p).1 h
    obtain ⟨U', u', e⟩ := submoduleIdentity_212 (a := a₁) (g.1 _ γ⁻¹.2) u
    refine (submoduleIff_79 aut p).2 ⟨U', u', e ▸ t.image _, e ▸ Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨_, ⟨δ, v, x, m, rfl⟩, rfl⟩
      exact ⟨_, nm _ (g.1 _ γ.2) δ v, _, ⟨x, m, rfl⟩, by rw [mulIdentity_233, mulIdentityInvMulCancelEq, mulIdentity_233]⟩
    · rintro _ ⟨δ, v, _, ⟨x, m, rfl⟩, rfl⟩
      exact ⟨_, ⟨_, nm _ (g.1 _ γ⁻¹.2) δ v, x, m, rfl⟩, by simp only [← mulIdentity_233]; simp [mul_assoc]⟩
  have up : ∀ {G}, Λ ≤ G → ∀ S', SubmoduleElimCondition_4 D μ₀ G a₁ S' ↔ ∃ S, SubmoduleElimCondition_4 D μ₀ Λ a₁ S ∧ S' = inrBound (fun γ : G => ac γ.1) ⊤ S := fun l S' => by
    simp only [submoduleIff_79 aut p, topIdentity_2]
    exact ⟨fun ⟨U, u, t, e⟩ => ⟨_, ⟨U, u, t, rfl⟩, e.trans (subsetAntisymmWInclusionEq l).symm⟩, fun ⟨_, ⟨U, u, t, e⟩, e'⟩ => ⟨U, u, t, by
      rw [e', e, subsetAntisymmWInclusionEq l]⟩⟩
  have := countableSubmodule (n := n)
  have s3Impl := SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.natDegreeEqZeroLocus (c.gen n1 no g0Impl) ((countable_range fun U => OptimalSubvarieties.isGaloisLeFinrank (Eqv D Λ) (ringHomBound D μ₀ a₁ U)).mono
      fun _ h => h.imp fun _ e => e.2.2.2.symm) (fun S => sp Λ S b) fun x u => by
    obtain ⟨U₀, u₀, m, lt⟩ := existsSubmodule_46 (a := a₁) u
    refine ⟨_, ⟨(submoduleIff_79 aut p).2 ⟨U₀, u₀, ⟨x, m⟩, rfl⟩, wSubsetInrBound m⟩, fun S ⟨h, v⟩ => ?_⟩
    obtain ⟨U, a, -, rfl⟩ := (submoduleIff_79 aut p).1 h
    obtain ⟨γ, v, y, t, e⟩ := v
    rintro _ ⟨δ, v', z, t', rfl⟩
    obtain ⟨U', a', e'⟩ := submoduleIdentity_212 (a := a₁) (b.1 _ (inv_mem v)) a
    obtain ⟨z, w, rfl⟩ := e'.ge (lt U' a' (e'.le ⟨y, t, e.symm⟩) t')
    exact ⟨δ * γ, mul_mem v' v, z, w, (mulIdentity_233 _ _ z).symm⟩
  obtain ⟨q1Impl, -, q3Impl, q4Impl, q5⟩ := aLePow _ _ (fun γ : Γ => ac γ.1) ⊤ _ _ _ _ (SubmoduleElimCondition_4 D μ₀ Γ a₁) no c'.act c'.arrGt c'.cl (mv a)
    (up (l.trans inf_le_left)) s3Impl
  have op := q5 (c.opt n1 no (mv a₀) (up (l.trans inf_le_right)) s3Impl o)
  have hl := fun W h => (((psImpl _ D μ₀ p Γ a).1 W).1 h).2
  have k : ∀ {x Y}, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ) Y → x ∈ Y → OptimalSubvarieties.isGaloisLeFinrank (Eqv D Γ) {x} ⊆ Y := fun c h q ⟨t, y, e⟩ =>
    (hl _ c).le ⟨t, y ▸ h, e⟩
  rw [SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.monotoneIdentity c.cl n1 no c.act c.arrGt (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.inrBoundSubsetX c.act subset_rfl), ← q3Impl] at d
  refine ⟨⟨fun x u => ⟨closedIffMvPolynomial.2 ⟨k ⟨∅, empty_subset _, by simp⟩ u, fun y v z => ?_⟩, ⟨_, x, rfl, comapAlgebraMap_2 (one_mem _) x⟩, fun Y Z y z h =>
    (h ⟨x, rfl, eqvInProof_20 x⟩).imp (k y) (k z)⟩, hl, q4Impl.1, d, q4Impl.2⟩, op, n2Impl _ _ _ _ q1Impl q4Impl op⟩
  obtain ⟨F, f1, f2, f3Impl⟩ := (psImpl _ D μ₀ p Γ a).2 y v {x} (singleton_subset_iff.2 u) (finite_singleton x) z
  exact ⟨F, f1, f2, fun t m => (k ⟨{F}, singleton_subset_iff.2 f1, rfl⟩ ⟨u, fun _ e => e ▸ f3Impl x rfl⟩ m).2 F rfl⟩

end
open Matrix PureShimura Set OptimalSubvarieties.JacobiForms
open SubmoduleFinAttributeCandData hiding up
open SiegelModularVarieties.F (isHomogeneousIdentity)
theorem ringHomDFunLike (A : SubmoduleFrameSubalgebraEmbGraphData) (lv : F.CanonicalHeightsImpl) (pd : AdelicGaloisAction.divisorsImageImage) : EqvConditionCondition := by
  rintro traceMemSpan l1 finsuppStrictBound emb autInProof aut psImpl grp valFderiv evalGt ta aevalLeMul submoduleEqAdjoin tendstoGtCoeff mod alg ⟨S, zp⟩ n D μ₀ Γ p a a₁ ha
  obtain ⟨n1, n2Impl, aLePow, kroneckerMapEqTrace, tr, mu⟩ : SiegelModularVarieties.F.submoduleMatrix ∧ SiegelModularVarieties.F.submoduleMatrix_16 ∧ SiegelModularVarieties.F.SubgroupClosedCondition ∧ SiegelModularVarieties.F.ModelClosedConditionCondition ∧ OptimalSubvarieties.BijOnClosedCondition ∧ OptimalSubvarieties.SubIsSymmCondition_2 :=
    ⟨A.G.f.submoduleMatrix_13, A.G.f.submoduleMatrix_71, A.G.f.conjInProof_32, A.G.f.coeffX_2, A.k.conjInProof_20, A.b.conjInProof_8⟩
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := subMembership (subMembership (subMembership (finsuppStrictBound g) (grp n D μ₀ p g r B 𝔲 e)) (subMembership (valFderiv g) (evalGt g)))
    (subMembership (subMembership (mod g) (subMembership (alg g) (zp g))) (mu g))
  have maxLeMaxRightMap := dvd_mul_right 3 M
  obtain ⟨⟨⟨finsuppStrictBound, Γ₀, gp⟩, valFderiv, evalGt⟩, ⟨mod, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.subIsSymm.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) maxLeMaxRightMap).1
  have gen := (finsuppStrictBound r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs).2
  replace valFderiv := valFderiv r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace evalGt := evalGt r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨⟨𝒯, minpolyIdentity⟩, par⟩ := mod r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 maxLeMaxRightMap B
  beta_reduce at valFderiv evalGt alg zp
  generalize intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen valFderiv evalGt minpolyIdentity par alg zp
  clear finsuppStrictBound mod mu bs h
  obtain ⟨l1, l2Impl⟩ := l1 g r B
  replace l1 := l1 𝔲 e.subIsSymm.1
  obtain ⟨d1, d2, d3, -⟩ := autInProof n D μ₀ p g r B 𝔲 e
  have no := (kroneckerMapEqTrace _ _ _ _ _ minpolyIdentity).1
  have m : ∀ μ ∈ hermitianDomain D μ₀, e.σ μ ∈ B.X r := fun μ u => ((e.pt μ _).1 ⟨u, rfl⟩).1
  have valuationLtOne_3 : ∀ μ ∈ hermitianDomain D μ₀, ∀ μ' ∈ hermitianDomain D μ₀, SiegelModularVarieties.IdealIndRenameBindData (θ (e.σ μ)) (θ (e.σ μ')) ↔ Eqv D Γ₀ μ μ' := fun μ u μ' v =>
    (par _ (m μ u) _ (m μ' v)).trans (gp.2.2 μ u μ' v).2
  have mvPolynomialBound_4 : ∀ 𝓕, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) 𝓕 (hermitianDomain D μ₀) := fun _ => ⟨∅, empty_subset _, by simp⟩
  have hl := fun W h => (((psImpl _ D μ₀ p Γ₀ gp.1).1 W).1 h).2
  have cl : ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (isHomogeneousIdentity fun μ => θ (e.σ μ)) W → SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ₀) W := fun W c =>
    ((psImpl _ D μ₀ p Γ₀ gp.1).1 W).2 ⟨valFderiv W c, Subset.antisymm (fun y ⟨x, u, q⟩ =>
      have v := (hl _ (mvPolynomialBound_4 _)).le ⟨x, computableGtSub c u, q⟩
      (ackMembershipMembership c (computableGtSub c u) v ((valuationLtOne_3 _ (computableGtSub c u) _ v).2 q)).2 u) fun x u => ⟨x, u, eqvInProof_20 x⟩⟩
  have ul : ∀ {W Z}, W ⊆ hermitianDomain D μ₀ → SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) Z → (∀ x ∈ W, e.σ x ∈ Z) → up (B.X r) θ e.σ W ⊆ Z :=
    fun s c h T ⟨t, x, u, q⟩ => (ackMembershipMembership c (m x (s u)) t q).2 (h x u)
  have mulNotMemNonunits : ∀ {W W'}, W ⊆ W' → up (B.X r) θ e.σ W ⊆ up (B.X r) θ e.σ W' := fun s T ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩
  obtain ⟨E₂, e₂, pr⟩ := pd B.E B.E
  obtain ⟨topIdentity_2, zp⟩ := zp _ (m a₁ ha)
  have uo : ∀ W ⊆ hermitianDomain D μ₀, SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity θ) (fixedFieldMemIcc (3 * M) (e.σ '' W)) → up (B.X r) θ e.σ W = fixedFieldMemIcc (3 * M) (e.σ '' W) := fun W s c =>
    Subset.antisymm (ul s c fun x t => xMembership ⟨x, t, rfl⟩) fun T t => by
      obtain ⟨γ, b, δ, b', _, ⟨x, y, rfl⟩, q⟩ := id t
      exact ⟨computableGtSub c t, x, y, (par _ (m x (s y)) _ (computableGtSub c t)).2 ⟨γ, b, δ, b', _, ((l2Impl _ _).2 (l1 _ (m x (s y))).2.1).1, q⟩⟩
  have sU : ∀ U, submoduleInProof_49 D U → (ringHomBound D μ₀ a₁ U).Nonempty → DifferentiableExpSubmoduleDimData (3 * M) 𝔲 (e.σ a₁) (up (B.X r) θ e.σ (ringHomBound D μ₀ a₁ U)) := fun U u v => by
    obtain ⟨𝔥, G, k1Impl, k2Impl⟩ := (aevalLeMul n D μ₀ p g r B 𝔲 e a₁ ha E₂ e₂ pr).1 U u v
    have : DifferentiableExpSubmoduleDimData (3 * M) 𝔲 (e.σ a₁) (fixedFieldMemIcc (3 * M) (e.σ '' ringHomBound D μ₀ a₁ U)) :=
      ⟨E₂, e₂, 𝔥, G, pr, (v.image _).mono fun _ => xMembership, k1Impl, by rw [k2Impl]⟩
    rwa [uo _ (fun _ x => x.1) (topIdentity_2.1 _ this).1]
  have totalDegreeIffEval : ∀ Z, DifferentiableExpSubmoduleDimData (3 * M) 𝔲 (e.σ a₁) Z → ∀ x ∈ hermitianDomain D μ₀, e.σ x ∈ Z → ∃ U, submoduleInProof_49 D U ∧ x ∈ ringHomBound D μ₀ a₁ U ∧ ∀ y ∈ ringHomBound D μ₀ a₁ U, e.σ y ∈ Z := by
    intro Z s x u v
    have c := computableGtSub (topIdentity_2.1 _ s).1
    obtain ⟨E', e', 𝔥, G, pderivCMul, -, k, rfl⟩ := s
    obtain ⟨γ, b, δ, b', z, t, q⟩ := v
    have i := OptimalSubvarieties.baseVarInProof_2 A.l b
    have i' := OptimalSubvarieties.baseVarInProof_3 A.l i
    obtain ⟨lieInProof_140, G', k', w⟩ := ta g r B 𝔲 E' e' 𝔥 G γ δ (subMembershipLePow lv _ maxLeMaxRightMap b') pderivCMul i k
    have x' : KeepKeepData B B e' lieInProof_140 G' (e.σ a₁) (e.σ x) := q ▸ (w _ z (c (xMembership t))).1 t
    obtain ⟨U, u', f⟩ := (aevalLeMul n D μ₀ p g r B 𝔲 e a₁ ha E' e' pderivCMul).2 lieInProof_140 G' k' x u x'
    refine ⟨U, u', f.ge ⟨u, x'⟩, fun y h => ?_⟩
    obtain ⟨_, -, -, mm, -⟩ := (traceMemSpan g r B).1 _ i' _ (subMembershipLePow lv _ maxLeMaxRightMap (inv_mem b'))
    have bkImpl : valuationStrictBound γ δ (valuationStrictBound γ⁻¹ δ⁻¹ (e.σ y)) = e.σ y := by simpa using subringEqNorm A i' δ⁻¹ (m y h.1)
    exact ⟨γ, b, δ, b', _, (w _ _ (mm _ (m y h.1)).1).2 (bkImpl.symm ▸ (f.le h).2), bkImpl.symm⟩
  have evalEqSuccAbove : existsSurjectiveMapRingHom D μ₀ ⊤ = hermitianDomain D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.submoduleIff_3.2 fun _ => trivial
  have logBound_4 : ringHomBound D μ₀ a₁ ⊤ = hermitianDomain D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => iffSubmodule_5.2 fun _ => trivial
  have hTMembership : submoduleInProof_49 D ⊤ := ⟨fun _ _ _ _ => trivial, fun _ _ => ⟨trivial, trivial⟩⟩
  have m0 : μ₀ ∈ existsSurjectiveMapRingHom D μ₀ ⊤ := evalEqSuccAbove.ge (mem_connectedComponentIn p)
  have sY := logBound_4 ▸ sU ⊤ hTMembership ⟨_, logBound_4.ge ha⟩
  have mvPolynomialEqAeval_2 := fun Λ Z b h => submoduleEqAdjoin _ D μ₀ p Λ Z b ((tendstoGtCoeff _ D μ₀ p Λ a₁ ha).1 Z h)
  have submoduleInProof_54 := fun {W} c => closedInProof_3 (topIdentity_2.1 _ sY).1 (evalGt W c)
  have mu := fun {W} c {x} => mvPolynomialIffEven m (evalGt W c) (p := x)
  have isUnitDet : ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ₀) W → {x ∈ hermitianDomain D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨computableGtSub c h, (mu c (computableGtSub c h)).2 h⟩⟩
  have := countableSubmodule (n := n)
  obtain ⟨q1Impl, -, q3Impl, q4Impl⟩ := tr _ _ _ (forms D μ₀ Γ₀) (SubmoduleElimCondition_4 D μ₀ Γ₀ a₁) _ _ _ (up (B.X r) θ e.σ) no topIdentity_2
    ⟨⊤, hTMembership.1, hTMembership.2, ⟨_, ha⟩, ((congrArg _ logBound_4).trans (hl _ (mvPolynomialBound_4 _))).symm⟩
    (fun W W₁ => by ext T; simp only [OptimalSubvarieties.JacobiForms.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [OptimalSubvarieties.JacobiForms.up]) ⟨fun W c => ⟨submoduleInProof_54 c, mulNotMemNonunits (computableGtSub c)⟩, fun W c W₁ c₁ e => by rw [← isUnitDet W c, e, isUnitDet W₁ c₁],
      fun W' c => ⟨_, cl _ (transitionMapImpl m c.1), closedMem m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (transitionMapImpl m (no.union _ _ (submoduleInProof_54 c) (submoduleInProof_54 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [isUnitDet W c, isUnitDet W₁ c₁] at this)
    (by simpa using cl _ (transitionMapImpl m no.empty)) fun Z => ⟨fun h => ⟨(mvPolynomialEqAeval_2 Γ₀ Z gp.1 h).1, by
      have c := computableGtSub (mvPolynomialEqAeval_2 Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      obtain ⟨_, t, t', -⟩ := t
      have s := sU U ⟨u, u'⟩ ⟨t, t'⟩
      rwa [Subset.antisymm (ul c (topIdentity_2.1 _ s).1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (valuationLtOne_3 _ q.1.1 _ (c v)).2 q.2⟩)
        (mulNotMemNonunits fun x v => ⟨x, v, eqvInProof_20 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (ringHomBound D μ₀ a₁ U)) ''
        {U | submoduleInProof_49 D U ∧ (ringHomBound D μ₀ a₁ U).Nonempty ∧ ringHomBound D μ₀ a₁ U ⊆ Z}) (topIdentity_2.1 _ s) ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (topIdentity_2.1 _ (sU U u.1 u.2.1)).1) fun T ⟨t, x, v, q⟩ => by
          obtain ⟨U, u, i, k⟩ := totalDegreeIffEval _ s x (computableGtSub c v) ((mu c (computableGtSub c v)).2 v)
          exact ⟨_, ⟨U, ⟨u, ⟨x, i⟩, fun y z => (mu c z.1).1 (k y z)⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t.mono l, Subset.antisymm (fun x v => (q ((mu c (computableGtSub c v)).2 v)).2.imp fun y z =>
        ⟨z.1, (valuationLtOne_3 _ z.1.1 _ (computableGtSub c v)).1 z.2⟩) fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine powLeAck aut psImpl p n1 n2Impl aLePow mvPolynomialEqAeval_2 gp.1 a q1Impl (fun V v 𝒵 z1Impl z2Impl u => ?_) (q4Impl fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨submoduleInProof_54 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (computableGtSub v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (transitionMapImpl m y)) (cl _ (transitionMapImpl m y')) fun x t => (s ((mu v.1 (computableGtSub v.1 t)).2 t)).imp
        (And.intro (computableGtSub v.1 t)) (And.intro (computableGtSub v.1 t))).imp (fun h => ul (computableGtSub v.1) y fun x t => (h t).2)
        fun h => ul (computableGtSub v.1) y' fun x t => (h t).2⟩ (z1Impl.image _) (forall_mem_image.2 fun Z z => submoduleInProof_54 (z2Impl Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (z2Impl Z z) (computableGtSub v.1 t)).1 (q ((mu v.1 (computableGtSub v.1 t)).2 t))⟩
  · obtain ⟨k1Impl, k2Impl, k3⟩ := d3 ⊤ (fun _ _ _ _ => trivial) _ m0
    have := alg _ _ ((l2Impl _ _).1 k1Impl).1 (k2Impl le_top)
    rw [k3, evalEqSuccAbove] at this
    rw [← uo _ subset_rfl this.1.1, d1, d2] at this
    rw [q3Impl, ← this.2, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ this.1).1

end MixedShimura.mvPolynomialInProof_2
