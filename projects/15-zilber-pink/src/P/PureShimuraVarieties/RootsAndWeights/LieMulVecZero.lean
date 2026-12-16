import P.PureShimuraVarieties.RootsAndWeights.ExtOfMulVecSingleToBilinApply
import P.PureShimuraVarieties.RootsAndWeights.StarMulVecLin

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.Top.U
open Matrix Module PureShimura.L
variable {m : ℕ} {D G H : Dt} {y z : MatrixMvPolynomialCondition D.n ℝ} {E : dualNumber}

theorem subDepIff_2 : D.aevalEqPolynomial (D.subDep z) = ⊥ ↔ ∀ φ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ (φ ∘ z) *ᵥ (ψ ∘ z) = 0 := by
  refine Submodule.span_eq_bot.trans ⟨fun h φ ψ => ?_, fun h => ?_⟩
  · have := toRMemSubmodule.1 (submoduleIff_9.2 fun _ => And.right : z ∈ submoduleInProof_2 (D.subDep z))
    exact h _ ⟨_, this φ, _, this ψ, rfl⟩
  · have a : ∀ x, (∀ ψ : ℝ →ₗ[ℚ] ℚ, ad D.L ℚ x *ᵥ (ψ ∘ z) = 0) →
        ∀ v ∈ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z), ad D.L ℚ x *ᵥ v = 0 := fun x b v c =>
      Submodule.span_le (p := LinearMap.ker (ad D.L ℚ x).mulVecLin).2 (Set.range_subset_iff.2 b) c
    have b := fun x c => a x fun ψ => by rw [mulVecDotProductEq, a _ (h ψ) x c, neg_zero]
    have c : D.subDep z ≤ Submodule.span ℚ (Set.range fun φ : ℝ →ₗ[ℚ] ℚ => φ ∘ z) :=
      sInf_le ⟨fun x u v w => (b x u v w).symm ▸ zero_mem _, toRMemSubmodule.2 fun φ => Submodule.subset_span ⟨φ, rfl⟩⟩
    rintro _ ⟨x, u, v, w, rfl⟩
    exact b x (c u) v (c w)
theorem matrixPolynomial {n : ℕ} (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ (0 : MatrixMvPolynomialCondition n ℝ) = 0 := funext fun _ => φ.map_zero
theorem aevalElim {κ : Type} {k : κ → ℕ} {β : ∀ i, Matrix (Fin (k i)) (Fin D.n) ℚ} (hy : y ∈ D.X)
    (h : ∀ x, (∀ i, β i *ᵥ x = 0) → ad D.L ℝ y *ᵥ isAdicCompleteIdeal x = 0) {v} (a : ∀ i, matrixInProof_4 (β i) *ᵥ ad D.L ℝ y *ᵥ v = 0) : ad D.L ℝ y *ᵥ v = 0 := by
  have : ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ v = 0 := wMembership (W := ⊥) (U := ⨅ i, LinearMap.ker (β i).mulVecLin)
    (fun x b => h x ((Submodule.mem_iInf _).1 b)) _ (toRMemSubmodule.2 fun φ => (Submodule.mem_iInf _).2 fun i =>
      (matrixIdentity_24 φ _ _).symm.trans (by rw [a, matrixPolynomial]))
  have b := mulVecLinApplyMulVecMulVecEq hy (x := ad D.L ℝ y *ᵥ v) ⟨v, rfl⟩
  rw [this, mulVec_zero] at b
  exact neg_eq_zero.1 b.symm
theorem matrixInProof_486 {n n' : ℕ} {L : LieLattice n} {L' : LieLattice n'} {α} (h : SubalgebraMatrixCondition_2 L L' α) : SubalgebraMatrixCondition_2 L L' (matrixInProof_4 α) := h.ofRealIdentity_3 ℝ
theorem matrixInProof_412 {α z β z'} (a : KInProof D G α z) (b : KInProof G H β z') : KInProof D H (β * α) (matrixInProof_4 β *ᵥ z + z') := by
  refine ⟨SubalgebraMatrixCondition_2.mul a.lie b.lie, ⟨?_, subDepIff_2.2 fun φ ψ => ?_⟩, fun y h => ?_, fun x e y h =>
    aevalElim (κ := Unit) (β := fun _ => α) h (fun x c => a.ker x (c ()) y h) fun _ => ?_⟩
  · rw [mulIdentity_4, ← Matrix.mul_assoc, addIdentity_2, Matrix.add_mul, b.cenImpl.1, add_zero, ← matrixInProof_486 b.lie, Matrix.mul_assoc, a.cenImpl.1,
      Matrix.mul_zero]
  · have c : ∀ (ψ : ℝ →ₗ[ℚ] ℚ) x, ad H.L ℚ (ψ ∘ z') *ᵥ β *ᵥ x = 0 := fun ψ x => by
      rw [← matrixIdentityMapNegEq, ← matrixIdentity_8, mulVec_mulVec, b.cenImpl.1, zero_mulVec, matrixPolynomial]
    have d : ∀ ψ : ℝ →ₗ[ℚ] ℚ, ψ ∘ (matrixInProof_4 β *ᵥ z + z') = β *ᵥ (ψ ∘ z) + ψ ∘ z' := fun ψ => by
      rw [← matrixIdentity_24]; exact funext fun _ => ψ.map_add _ _
    rw [d, d, addIdentity_2, add_mulVec, mulVec_add, mulVec_add, c, ← SubalgebraMatrixCondition_2.colIdentity b.lie, subDepIff_2.1 a.cenImpl.2, subDepIff_2.1 b.cenImpl.2, mulVecDotProductEq, c]
    simp
  · rw [mulIdentity_4, ← mulVec_mulVec, ← add_assoc, ← mulVec_add]
    exact b.mem _ (a.mem y h)
  · have := b.ker (α *ᵥ x) (by rwa [mulVec_mulVec]) _ (a.mem y h)
    rwa [← matrixIdentity_8, addIdentity_2, add_mulVec, mulVec_mulVec (isAdicCompleteIdeal x) (ad G.L ℝ z), a.cenImpl.1, zero_mulVec, add_zero, ← (matrixInProof_486 a.lie).colIdentity] at this
theorem matrixZeroMul (hc : Lie.PtsBijOnCondition) {α J} (h : SubalgebraMatrixCondition_2 D.L G.L α) (i : Function.Injective α.mulVec) (a : J ∈ D.X) (b : matrixInProof_4 α *ᵥ J ∈ pts G.L)
    (c : G.y₀ ∈ hermitianDomain G.L (matrixInProof_4 α *ᵥ J)) : KInProof D G α 0 := by
  refine ⟨h, ⟨by rw [valueEqZero, Matrix.zero_mul], subDepIff_2.2 fun φ ψ => by rw [matrixPolynomial ψ, mulVec_zero]⟩, fun y u => ?_, fun x e y _ => ?_⟩
  · rw [add_zero]
    exact (connectedComponentIn_eq c).le ((matrixInProof_486 h).zilberPinkConjectureEqToL hc b ((connectedComponentIn_eq a).le u))
  · rw [i (e.trans (mulVec_zero α).symm), show isAdicCompleteIdeal (0 : MatrixMvPolynomialCondition D.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
theorem subLinearMap {α} (h : SubalgebraMatrixCondition_2 G.L D.L α) : D.Sub (LinearMap.range α.mulVecLin) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, h.colIdentity x y⟩

namespace DsImpl
variable {F : Fin m → Dt} {ι : ∀ j, Matrix (Fin D.n) (Fin (F j).n) ℚ} {π : ∀ j, Matrix (Fin (F j).n) (Fin D.n) ℚ} (d : DsImpl D F ι π)
include d
theorem sSupInsert : ∑ j, matrixInProof_4 (ι j) * matrixInProof_4 (π j) = 1 := by
  simp only [← mulIdentity_4]
  exact (mvPolynomialIdentity_51 _).symm.trans (by rw [d.sum, mvPolynomialEqOne])
theorem degreeOfEqMinpoly (u : ∀ j, MatrixMvPolynomialCondition (F j).n ℝ) (i) : matrixInProof_4 (π i) *ᵥ ∑ j, matrixInProof_4 (ι j) *ᵥ u j = u i :=
  sumIdentity_131 (fun j => ((d.smImpl j).ofRealIdentity_3 ℝ).one) (fun i j e => by rw [← mvPolynomialIdentity_15, d.killingFormEqZero i j e, mvPolynomialEqZero_4]) u i
theorem zModIff : y ∈ D.X ↔ ∀ j, matrixInProof_4 (π j) *ᵥ y ∈ (F j).X := ⟨fun h j => ((d.smImpl j).hom (d.y0Impl j)).2 y h, fun h =>
  ((isPreconnected_univ_pi (s := fun j => (F j).X) fun _ => isPreconnected_connectedComponentIn).image
    (fun u => ∑ j, matrixInProof_4 (ι j) *ᵥ u j) (continuous_finsetSum _ fun j _ =>
      continuous_const.matrix_mulVec (continuous_apply j)).continuousOn).subset_connectedComponentIn
    ⟨_, fun j _ => (d.y0Impl j).symm ▸ mem_connectedComponentIn (F j).mem, supportEqOne d.sSupInsert D.y₀⟩ (by
      rintro _ ⟨u, a, rfl⟩
      exact yMemPts_3 (fun j => (d.smImpl j).ofRealIdentity_3 ℝ) d.sSupInsert fun j =>
        (congrArg (· ∈ pts (F j).L) (d.degreeOfEqMinpoly u j)).mpr (connectedComponentIn_subset _ _ (a j trivial)))
    ⟨_, fun j _ => h j, supportEqOne d.sSupInsert y⟩⟩
theorem linearIndependentIdentity {B : Fin m → Dt} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} {α : ∀ j, Matrix (Fin (F j).n) (Fin (B j).n) ℚ}
    {z : ∀ j, MatrixMvPolynomialCondition (F j).n ℝ} (h : ∀ j, G.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ isAdicCompleteIdeal x = 0)
    (a : ∀ j, KInProof (B j) (F j) (α j) (z j)) : ∃ γ, (∀ j, π j * γ = α j * ρ j) ∧ KInProof G D γ (∑ j, matrixInProof_4 (ι j) *ᵥ z j) := by
  have g : ∀ i, π i * ∑ j, ι j * (α j * ρ j) = α i * ρ i := fun i => ext_of_mulVec_single fun l => by
    rw [← mulVec_mulVec, sum_mulVec]
    simp only [← mulVec_mulVec _ (ι _)]
    exact sumIdentity_131 (fun j => (d.smImpl j).one) d.killingFormEqZero _ i
  refine ⟨_, g, ?_⟩
  have e := d.degreeOfEqMinpoly z
  generalize ∑ j, matrixInProof_4 (ι j) *ᵥ z j = ζ at e
  generalize ∑ j, ι j * (α j * ρ j) = γ at g
  refine ⟨fun x => xEqY_50 d.sum fun j => ?_, ⟨xEqY_50 d.sSupInsert fun j => ?_, subDepIff_2.2 fun φ ψ => xEqY_27 d.sum fun j => ?_⟩,
    fun y u => d.zModIff.2 fun j => ?_, fun x u y v => aevalElim v (fun x c => k x c y v) fun j => ?_⟩
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.smImpl j).continuousLinearMapProj, mulVec_mulVec, Matrix.mul_assoc _ (π j), g]
    exact SubalgebraMatrixCondition_2.mul (h j).1 (a j).lie x
  · rw [← Matrix.mul_assoc, matrixInProof_486 (d.smImpl j).continuousLinearMapProj, e, Matrix.mul_assoc, ← mulIdentity_4, g, mulIdentity_4, ← Matrix.mul_assoc, (a j).cenImpl.1,
      Matrix.zero_mul, Matrix.mul_zero]
  · rw [(d.smImpl j).continuousLinearMapProj.colIdentity, ← matrixIdentity_24, ← matrixIdentity_24, e, subDepIff_2.1 (a j).cenImpl.2, mulVec_zero]
  · rw [mulVec_add, e, mulVec_mulVec, ← mulIdentity_4, g, mulIdentity_4, ← mulVec_mulVec]
    exact (a j).mem _ ((h j).2 y u)
  · rw [(matrixInProof_486 (h j).1).colIdentity, matrixIdentity_8]
    exact (a j).ker _ (by rw [mulVec_mulVec, ← g, ← mulVec_mulVec, u, mulVec_zero]) _ ((h j).2 y v)
theorem natDegreeIdentity {U₀} {V : ∀ j, CoeffConstantZeroCondition (F j).n} (s : D.Sub U₀) (f : ∀ j, SubfieldWittVectorCondition (F j) (V j)) (h : ∀ j, ∀ x ∈ V j, ∃ u ∈ U₀, π j *ᵥ u = x) :
    SubfieldWittVectorCondition D U₀ := ⟨s, fun x _ => by
  rw [← supportEqOne d.sum x]
  refine sum_mem fun j _ => (Submodule.mem_comap (f := (ι j).mulVecLin) (x := π j *ᵥ x)).1
    (Submodule.span_le.2 ?_ ((f j).2 trivial))
  rintro _ ⟨ω, a, v, b, rfl⟩
  obtain ⟨u, c, rfl⟩ := h j v b
  refine Submodule.subset_span ⟨ι j * ω * π j, fun z => ?_, u, c, by simp [Matrix.mul_assoc]⟩
  rw [Matrix.mul_assoc, (d.smImpl j).continuousLinearMapProj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (d.smImpl j).algebraicIndependentElim,
    Matrix.mul_assoc (ι j), a, ← Matrix.mul_assoc (ι j)]⟩
theorem pre (cm : Lie.FiniteDimensionalStarCondition E) (h : ∀ j, ∃ p : submoduleInProof_22 (F j) E, p.ForAllDataInProof) : ∃ p : submoduleInProof_22 D E, p.ForAllDataInProof := by
  choose p hp using h
  choose Q q1Impl q2Impl using fun a : Σ j, Fin (p j).m => spanMembership_2 (J' := D.y₀) ((p a.1).P a.2) (d.smImpl a.1).varLocalHeight
    (by rw [← d.y0Impl]; exact (((d.smImpl a.1).ofRealIdentity_3 ℝ).algebraicIndependentElim _).symm)
    (fun i e => (((p a.1).P a.2).mem i).1 (by rw [← ((d.smImpl a.1).ofRealIdentity_3 ℂ).productSubmodules (((p a.1).P a.2).e i), e, mulVec_zero])) rfl
  let s := (finSigmaFinEquiv (n := fun j => (p j).m)).symm
  have c : ∀ a b : Σ j, Fin (p j).m, a ≠ b →
      ((p a.1).U a.2).map (ι a.1).mulVecLin ≤ D.cenImpl (((p b.1).U b.2).map (ι b.1).mulVecLin) := by
    rintro ⟨i, a⟩ ⟨j, b⟩ e _ ⟨u, hu, rfl⟩
    refine cenIff.2 ?_
    rintro _ ⟨v, hvImpl, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, (d.smImpl j).inc, ← mulVec_mulVec, ← mulVec_mulVec]
    by_cases t : i = j
    · subst t
      rw [(d.smImpl i).productSubmodules, cenIff.1 ((p i).sum.2 a b (fun t => e (t ▸ rfl)) hu) v hvImpl, mulVec_zero]
    · rw [mulVec_mulVec u, d.killingFormEqZero j i t, zero_mulVec, mulVec_zero, mulVec_zero]
  refine ⟨⟨_, _, _, _, fun k => Q (s k), cm, ⟨?_, fun i j e => c _ _ (s.injective.ne e)⟩, fun k => ?_⟩, fun k => ?_⟩
  · rw [s.iSup_comp (g := fun a => ((p a.1).U a.2).map (ι a.1).mulVecLin), iSup_sigma, eq_top_iff]
    intro x _
    rw [← supportEqOne d.sum x]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem j ?_
    exact (Submodule.map_iSup (ι j).mulVecLin (p j).U).le ⟨_, (p j).sum.1.ge trivial, rfl⟩
  · rw [q1Impl]
    exact ((p _).mulEqPow_2 _).imp_left (q2Impl _)
  · simp only [q1Impl]
    exact hp _ _
end DsImpl

theorem prodIdentity_2 : UpdateFielCondition := fun m F => by
  obtain ⟨D, ι, π, d⟩ := existsLinearMapAddIdentity F
  have p := sumIdentity_131 (fun j => (d.smImpl j).one) d.killingFormEqZero
  refine ⟨D, ι, fun j x => ⟨(d.smImpl j).varLocalHeight x, fun i e => ?_⟩, ⟨fun x y e => funext fun i => ?_, fun x => ⟨_, supportEqOne d.sum x⟩⟩,
    fun y => d.zModIff.trans (by simp only [d.degreeOfEqMinpoly]), fun E => d.pre⟩
  · rw [(d.smImpl j).inc, Matrix.mul_assoc, d.killingFormEqZero j i e, Matrix.mul_zero]
  · exact (p x i).symm.trans ((congrArg _ e).trans (p y i))
theorem cardLeMinpoly {B : Fin m → Dt} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin G.n) ℚ} (cm : Lie.FiniteDimensionalStarCondition E) (h : ∀ j, G.Hom (B j) (ρ j))
    (s : ∀ j, Function.Surjective (ρ j).mulVec) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ G.X, ad G.L ℝ y *ᵥ isAdicCompleteIdeal x = 0)
    (a : ∀ j, ∃ F α, KInProof (B j) F α 0 ∧ SubfieldWittVectorCondition F (LinearMap.range α.mulVecLin) ∧ ∃ p : submoduleInProof_22 F E, p.ForAllDataInProof) :
    ∃ D α, KInProof G D α 0 ∧ SubfieldWittVectorCondition D (LinearMap.range α.mulVecLin) ∧ ∃ p : submoduleInProof_22 D E, p.ForAllDataInProof := by
  choose F α a b c using a
  obtain ⟨D, ι, π, d⟩ := existsLinearMapAddIdentity F
  obtain ⟨γ, g, l⟩ := d.linearIndependentIdentity h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at l
  refine ⟨D, γ, l, d.natDegreeIdentity (subLinearMap l.lie) b ?_, d.pre cm c⟩
  rintro j _ ⟨x, rfl⟩
  obtain ⟨u, rfl⟩ := s j x
  exact ⟨_, ⟨u, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, g, mulVec_mulVec]⟩
end PureShimura.Top.U
