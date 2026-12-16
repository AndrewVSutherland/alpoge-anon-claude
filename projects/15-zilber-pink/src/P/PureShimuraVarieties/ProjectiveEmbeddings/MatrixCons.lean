import P.PureShimuraVarieties.ProjectiveEmbeddings.NofunRestrictTotalDegree
import P.PureShimuraVarieties.ProjectiveEmbeddings.Uniform

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition MvPolynomial
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX)
open SiegelModularVarieties.F (isHomogeneousIdentity ClosedConditionDimCondition)
open PureShimura.AutomorphicForms (adjoinEqA Bd)
variable {D' : Dt} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {δ r : ℕ}

variable (θ δ) in
def matrixCons (y : Fin r → MatrixMvPolynomialCondition D'.n ℝ) : Set (MatrixMvPolynomialCondition D'.n ℝ) := {p ∈ {p ∈ D'.X | matrixInProof_16 θ δ (Fin.cons p y : Fin (r + 1) → _)} |
  ¬ ClosedConditionDimCondition D'.X θ D'.lieMvPolynomial {p ∈ D'.X | matrixInProof_16 θ δ (Fin.cons p y : Fin (r + 1) → _)} p}
variable (v : padicAlgCl) (zp : ZilberPink) (fb : IdealMvPolynomialCondition_3) (B : D'.Base 3 θ 𝒯)
include v zp fb B
theorem adjoinEqTop (t : ℕ) : ∀ (D : Dt) (π : Fin r → MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D'.n ℝ) 𝓕, (∀ l, CoeffEvalCondition D D' (π l)) → subringInProof D (D.subMembership 3) 𝓕 →
    ∀ Z, SiegelModularVarieties.F.Subvariety D.X 𝓕 Z → ∃ Y c, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < SiegelModularVarieties.F.defect D.X 𝓕 D.subMembershipSubalgebra Z + t → FormsNcardCondition θ c (matrixCons θ δ fun l => π l x) := by
  induction t with
  | zero => exact fun D π 𝓕 _ a Z z => (a.existsMvPolynomialAeval v zp z).imp fun Y y => ⟨0, y.1, y.2.1, fun x u w k =>
      absurd (y.2.2 x u w) (by simpa using k)⟩
  | succ t ih =>
    intro D π 𝓕 p a Z z
    obtain ⟨E, e, h⟩ := pderivEqTotalDegree D D'
    have b := maxIdentity v (isIntegralDistinct v.lv ((v.ixImpl E).1 3 three_pos))
    have a' := subringInProof_30 v B
    have n0 : ¬ Z ⊆ ∅ := fun l => z.2.1.ne_empty (subset_empty_iff.1 l)
    have c0 := (v.n1 _ _ _ b.n).1 _ _ (closedInProof_9 h v (subMembership_8 h v) a a' b z.1 (V := D'.X) ⟨∅, empty_subset _, by simp⟩)
      (closedGt_2 v B b (δ := δ) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
        (Fin.cases (idealMemAdjoin v h).2 fun l => (p l).comp (idealMemAdjoin v h).1))
    have q : ∀ x y, (fun l => (Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)) :
        Fin (r + 1) → MatrixMvPolynomialCondition E.n ℝ → MatrixMvPolynomialCondition D'.n ℝ) l (elimBound_2 e x y)) = Fin.cons y fun l => π l x := fun x y =>
      funext (Fin.cases (elimBoundIdentity _ _) fun l => congrArg (π l) (elimBoundEqX _ _))
    by_contra H
    obtain ⟨W, l, w, k⟩ := maximalIdealIdentity v.n1 b.n (T := fun W => ∃ Y c, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 Y ∧ ¬ Z ⊆ Y ∧ ∀ x ∈ Z, x ∉ Y →
      (D.sd x : ℤ) < SiegelModularVarieties.F.defect D.X 𝓕 D.subMembershipSubalgebra Z + (t + 1 : ℕ) → FormsNcardCondition θ c (matrixCons θ δ (fun l => π l x) ∩ idealInProof e x W))
      ⟨∅, 0, a.n.empty, n0, fun _ _ _ _ => eqEmptyOrNonemptyElim fun _ u => u.2.elim⟩
      (fun _ _ _ ⟨Y, c, y1Impl, y2, hRLeY⟩ ⟨Y', c', z1Impl, z2Impl, powMemAddSubmonoid⟩ l => ⟨_, _, a.n.union _ _ y1Impl z1Impl,
        fun m => (z.2.2 _ _ y1Impl z1Impl m).elim y2 z2Impl, fun x u w k => ((hRLeY x u (not_or.1 w).1 k).mvPolynomialNeAeval_2 (powMemAddSubmonoid x u (not_or.1 w).2 k)).mono
          fun _ s => (l s.2).imp (And.intro s.1) (And.intro s.1)⟩) c0
      fun ⟨Y, c, y1Impl, y2, hRLeY⟩ => H ⟨Y, c, y1Impl, y2, fun x u w k => (hRLeY x u w k).mono fun y s => ⟨s, degreeIff.2 ⟨u, s.1.1⟩,
        (elimBoundIff h x y).2 ⟨wSubsetX z.1 u, s.1.1⟩, (congrArg (matrixInProof_16 θ δ) (q x y)).mpr s.1.2⟩⟩
    have finsuppStrictBound : ¬ W ⊆ ∅ := fun l => w.2.1.ne_empty (subset_empty_iff.1 l)
    obtain ⟨m, c, W', f1, f2, f3Impl, f4, f5⟩ := elimBoundMembership v B a h b w fb z fun x y u => (degreeIff.1 (l u).1).1
    have m0 : m ≠ 0 := fun o => k W' f1 f2 ⟨∅, c, a.n.empty, n0, fun x _ _ _ => (f5 o x).mono inter_subset_right⟩
    obtain ⟨Y, c', y1Impl, y2, hRLeY⟩ := ih E (fun l z => π l fun i => z (e (.inl i))) _ (fun l => (p l).comp (idealMemAdjoin v h).1) b W w
    refine k _ (b.n.union _ _ f1 y1Impl) (fun m => (w.2.2 _ _ f1 y1Impl m).elim f2 y2) ⟨∅, c', a.n.empty, n0, fun x _ _ d =>
      eqEmptyOrNonemptyElim fun y u => ?_⟩
    obtain ⟨F, g1, g2, continuousLinearMapInProof, subgroupInProof_2⟩ := f4 x y ⟨u.2.1, (not_or.1 u.2.2).1⟩
    have s := specialisesElim v B a h b w (Z := Z) (V := {p ∈ D'.X | matrixInProof_16 θ δ (Fin.cons p fun l => π l x : Fin (r + 1) → _)})
      (fun Y y1Impl y2 => by_contra fun hRLeY => k ∅ b.n.empty finsuppStrictBound ⟨Y, 0, y1Impl, hRLeY, fun x _ o _ =>
      eqEmptyOrNonemptyElim fun y u => (o (y2 x y u.2.1)).elim⟩) g1 g2 continuousLinearMapInProof (fun s i => ⟨wSubsetX g1.1 i,
        (congrArg (matrixInProof_16 θ δ) (q x s)).mp (l (continuousLinearMapInProof s i)).2.2⟩) (by omega) (by omega) u.1.2
    have := hRLeY _ u.2.1 (not_or.1 u.2.2).2 (by omega)
    simp only [elimBoundEqX] at this
    exact this.mono inter_subset_left
theorem evalEqZero_3 (δ r : ℕ) : ∃ c, ∀ y : Fin r → MatrixMvPolynomialCondition D'.n ℝ, (∀ l, y l ∈ D'.X) → FormsNcardCondition θ c (matrixCons θ δ y) := by
  obtain ⟨D, π, p, o⟩ := finrankEqSubmodule v D' r
  have a := maxIdentity v (isIntegralDistinct v.lv ((v.ixImpl D).1 3 three_pos))
  by_contra H
  obtain ⟨Z, -, z, k⟩ := maximalIdealIdentity v.n1 a.n (T := fun W => ∃ c, ∀ x ∈ W, FormsNcardCondition θ c (matrixCons θ δ fun l => π l x)) (V := D.X) ⟨0, nofun⟩
    (fun _ _ _ ⟨c, y⟩ ⟨c', z⟩ l => ⟨c + c', fun x u => (l u).elim (fun s => (y x s).le le_self_add) fun s => (z x s).le le_add_self⟩)
    ⟨∅, empty_subset _, by simp⟩ fun ⟨c, y⟩ => H ⟨c, fun s u => let ⟨x, i, j⟩ := o s u; j ▸ y x i⟩
  obtain ⟨Y, c, y1Impl, y2, hRLeY⟩ := adjoinEqTop v zp fb B (δ := δ) (D.n + 1) D π _ p a Z z
  refine k Y y1Impl y2 ⟨c, fun x u => hRLeY x u.1 u.2 ?_⟩
  obtain ⟨T, t⟩ := (a.snd v).2 Z z
  have := dimBound_4 v.n1 a.n t.1.2
  have : D.sd x ≤ D.n := (Nat.div_le_self _ _).trans ((Submodule.finrank_le _).trans (Module.finrank_fin_fun ℝ).le)
  rw [dimIdentity v.n1 a.n t]
  omega
theorem mvPolynomialLeFinrank (δ : ℕ) : ∃ c, ∀ V, CutOutInWeightImpl D'.X θ δ V → FormsNcardCondition θ c {p ∈ V | ¬ ClosedConditionDimCondition D'.X θ D'.lieMvPolynomial V p} := by
  obtain ⟨μ, h⟩ := isGaloisLeFinrank (X := D'.X) (θ := θ) δ
  choose c k using evalEqZero_3 v zp fb B δ
  refine ⟨(Finset.range (μ + 1)).sup c, fun V u => ?_⟩
  obtain ⟨r, l, y, a, rfl⟩ := h V u
  exact (k r y a).le (Finset.le_sup (Finset.mem_range_succ_iff.2 l))

end PureShimura.ProjectiveEmbedding
