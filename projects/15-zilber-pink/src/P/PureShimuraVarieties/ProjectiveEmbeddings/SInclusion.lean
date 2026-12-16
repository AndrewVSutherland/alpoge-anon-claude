import P.PureShimuraVarieties.ProjectiveEmbeddings.SepAndCongrRight

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2
variable {D : Dt} {Γ : Subgroup (memPts D.n)}

theorem castInProof_45 {n : ℕ} (L : LieLattice n) (P) (α : FlipCondition n ℚ) (h : ∀ x, α * ad L ℚ x = ad L ℚ (α *ᵥ x) * α) :
    α.map (Rat.cast : ℚ → ℝ) *ᵥ P ∈ subringEqOver L L P :=
  ⟨⊤, α, ⟨fun _ _ _ _ => trivial, PureShimura.L.yMemSubmodule⟩, fun x _ y _ => by rw [mulVec_mulVec, h, mulVec_mulVec], rfl⟩
theorem finiteIccImage (n N : ℕ) : {U : CoeffConstantZeroCondition n | MatrixDerivationCondition U N}.Finite :=
  (((finite_Icc (fun _ => -(N : ℤ)) fun _ => (N : ℤ)).image (zeroLocusGt (n := n))).finite_subsets.image (Submodule.span ℚ)).subset
    fun U u => ⟨{x ∈ U | ∃ a : Fin n → ℤ, (x = fun i => (a i : ℚ)) ∧ ∀ i, |a i| ≤ N}, fun _ ⟨_, a, e, b⟩ =>
      ⟨a, ⟨fun i => (abs_le.1 (b i)).1, fun i => (abs_le.1 (b i)).2⟩, e.symm⟩,
      (Submodule.span_le.2 fun _ => And.left).antisymm u⟩
theorem isLeastMembership (v : padicAlgCl) (ar : DimCondition D.L D.y₀ Γ) (h : GroundNumberFieldCondition D.L D.y₀ Γ) (c : ArithmeticRelativeFormCarrier D.L D.y₀ Γ) (s d) :
    {S | ∃ J, c.TotalDegreeTopCondition s d J ∧ IsLeast {S | Special D.L D.y₀ Γ S ∧ J ∈ S} S}.Finite :=
  (h c s).elim fun e h => ((finiteIccImage D.n ((d + 1) ^ e)).image fun U => fixedFieldMemIcc Γ (existsSurjectiveMapRingHom D.L D.y₀ U)).subset fun _ ⟨J, a, b⟩ =>
    let ⟨_, g, U, i, j, k⟩ := h d J a
    ⟨U, j, (congrArg (fixedFieldMemIcc Γ) (submoduleSubmoduleIdentity ⟨arithmeticActionMembership v.lv ((maxIdentity v ar).g1 g) a.1, i.1⟩).2).trans
      ((congrFun (congrFun submoduleSubmoduleIdentity_5 _) _).symm.trans (k.unique b))⟩
theorem existsSubfieldIffUniv (v : padicAlgCl) (supportEqUpdate : SubMembershipIsFormCondition) (g : Γ ≤ D.subMembership 1) (c : ArithmeticRelativeFormCarrier D.L D.y₀ Γ) {y} (m : y ∈ D.X) : ∃ s, c.TotalDegreeTopCondition s 1 y := by
  classical
  obtain ⟨u, -, b⟩ := subfieldIff v supportEqUpdate g c
  exact ⟨Finset.univ.image fun p : _ × _ => u y p.1 / u y p.2, (b _ 1 y).2 ⟨m, ⊥, inferInstance, IntermediateField.finrank_bot.le,
    fun i j => IntermediateField.algebraMap_mem _ (⟨_, Subfield.subset_closure (Finset.mem_image_of_mem _ (Finset.mem_univ (j, i)))⟩ :
      Subfield.closure _)⟩⟩
theorem yMembership_29 {y} (h : D.FiniteDimensionalStarCondition y) {m : ℕ} (L' : LieLattice m) (P) : y ∈ submoduleSpanInProof_9 D.L L' P := by
  refine ⟨(⊤ : CoeffConstantZeroCondition m).prod (D.subDep y), fun a u b w => ⟨trivial, (L.subDep_2 h.1).2.1 _ u.2 _ w.2⟩, ?_, fun b u =>
    L.submoduleMembership_3 (W := ⊥) (fun a i z j => xEqZero_3.le (L.submoduleMembership (h.2.le (Submodule.subset_span ⟨a, i, z, j, rfl⟩)))) y
      (L.subDep_2 h.1).2.2 _ (L.submoduleMembership u.2)⟩
  rw [show (P, y) = (P, 0) + (0, y) by simp]
  refine add_mem ((L.submoduleIff (W := (Submodule.span ℝ _).comap (LinearMap.inl ℝ _ _))).2 (fun a _ => Submodule.subset_span ?_)
    L.yMemSubmodule) ((L.submoduleIff (W := (Submodule.span ℝ _).comap (LinearMap.inr ℝ _ _))).2 (fun a u => Submodule.subset_span ?_)
      (L.subDep_2 h.1).2.2)
  · exact ⟨(a, 0), ⟨trivial, zero_mem _⟩, Prod.ext rfl (funext fun _ => Rat.cast_zero.symm)⟩
  · exact ⟨(0, a), ⟨trivial, u⟩, Prod.ext (funext fun _ => Rat.cast_zero.symm) rfl⟩
theorem sInclusion_6 (v : padicAlgCl) (ar : DimCondition D.L D.y₀ Γ) {S} (s : Special D.L D.y₀ Γ S) {m : ℕ} (L' : LieLattice m) (P) :
    (dim D.L D.y₀ Γ S = 0 → S ⊆ submoduleSpanInProof_9 D.L L' P) ∧ MvPolynomialEvalCondition_8 D.L D.y₀ Γ (submoduleSpanInProof_9 D.L L' P) S := by
  have h := maxIdentity v ar
  unfold MvPolynomialEvalCondition_8 dim chains Subvariety
  rw [h.e]
  refine ⟨fun d y u => yMembership_29 (((v.lieClosure D).2.1 y (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.wSubsetX ((h.snd v).1 S s).1 u)).2
    (Nat.le_zero.1 ((h.dimBound_3 v s u).trans_eq d))) L' P, fun W w l y u => by_contra fun z => ?_⟩
  obtain ⟨U, a, rfl⟩ := h.chartAtIdentity_2 v s u
  obtain ⟨f, ⟨_, f1, -⟩, f2, f3Impl⟩ := (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.closedIffMvPolynomial.1 w).2 y a.1 z
  exact f2 (isClosed_singleton.closure_subset ((((v.ho D).2.1 f f1).1 y a.1).mono (fun _ t => t.1.1) |>.mem_closure
    ((v.lieClosure D).2.2 U y a) fun x t => f3Impl x (l ⟨yMembership_29 t.2 L' P, xInclusion _ _ t.1⟩)))

end PureShimura.ProjectiveEmbedding
