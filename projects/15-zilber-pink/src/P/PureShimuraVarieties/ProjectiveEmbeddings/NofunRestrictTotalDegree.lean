import P.PureShimuraVarieties.ProjectiveEmbeddings.CenterInvariant
import P.PureShimuraVarieties.ProjectiveEmbeddings.CutOutInWeight2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition MvPolynomial
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX)
open SiegelModularVarieties.F (isHomogeneousIdentity ClosedConditionDimCondition)

section
variable {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {𝓕 : Set (A → ℂ)} {c c' δ : ℕ} {V V' : Set A}
theorem FormsNcardCondition.mono (h : FormsNcardCondition θ c V) (l : V' ⊆ V) : FormsNcardCondition θ c V' := fun S a => h S (a.trans l)
theorem FormsNcardCondition.le (h : FormsNcardCondition θ c V) (l : c ≤ c') : FormsNcardCondition θ c' V := fun S a b => (h S a b).trans l
theorem eqEmptyOrNonemptyElim (h : ∀ p ∈ V, FormsNcardCondition θ c V) : FormsNcardCondition θ c V := fun S a =>
  S.eq_empty_or_nonempty.elim (fun z _ => by simp [z]) fun ⟨p, u⟩ => h p (a u) S a
theorem FormsNcardCondition.mvPolynomialNeAeval_2 (h : FormsNcardCondition θ c V) (h' : FormsNcardCondition θ c' V') : FormsNcardCondition θ (c + c') (V ∪ V') := fun S a b => by
  classical
  rw [← Finset.card_filter_add_card_filter_not (s := S) (· ∈ V)]
  have k := fun (P : A → Prop) p (u : p ∈ S.filter P) q (w : q ∈ S.filter P) => b p (Finset.mem_filter.1 u).1 q (Finset.mem_filter.1 w).1
  exact add_le_add (h _ (fun _ u => (Finset.mem_filter.1 u).2) (k _))
    (h' _ (fun _ u => (a (Finset.mem_filter.1 u).1).resolve_left (Finset.mem_filter.1 u).2) (by convert k fun p => p ∉ V))
theorem maximalIdealIdentity (n1 : SiegelModularVarieties.F.submoduleMatrix) (n : SiegelModularVarieties.F.EmptyClosedUnionDimData X 𝓕) {T : Set A → Prop} (t0 : T ∅) (t1 : ∀ Y Z W, T Y → T Z → W ⊆ Y ∪ Z → T W)
    (v : SiegelModularVarieties.F.ClosedImpl X 𝓕 V) (h : ¬ T V) :
    ∃ W ⊆ V, SiegelModularVarieties.F.Subvariety X 𝓕 W ∧ ∀ W', SiegelModularVarieties.F.ClosedImpl X 𝓕 W' → ¬ W ⊆ W' → ¬ T (W \ W') := by
  obtain ⟨W, ⟨a, b, c⟩, m⟩ := n.wf {W | SiegelModularVarieties.F.ClosedImpl X 𝓕 W ∧ W ⊆ V ∧ ¬ T W} ⟨V, v, subset_rfl, h⟩ fun _ u => u.1
  have k : ∀ Y, SiegelModularVarieties.F.ClosedImpl X 𝓕 Y → ¬ W ⊆ Y → T (W ∩ Y) := fun Y y z => by_contra fun t =>
    z ((m ⟨(n1 _ _ _ n).1 W Y a y, inter_subset_left.trans b, t⟩ inter_subset_left).trans inter_subset_right)
  exact ⟨W, b, ⟨a, nonempty_iff_ne_empty.2 fun z => c (z ▸ t0), fun Y Z y z l => by_contra fun t => c (t1 _ _ _
    (k Y y (not_or.1 t).1) (k Z z (not_or.1 t).2) fun p u => (l u).imp (And.intro u) (And.intro u))⟩,
    fun Y y z t => c (t1 _ _ _ (k Y y z) t (inter_union_diff W Y).ge)⟩
variable (θ δ) in
def matrixInProof_16 {r : ℕ} (y : Fin r → A) : Prop :=
  ∀ P : Fin r → MvPolynomial κ ℂ, (∀ i, (P i).IsHomogeneous δ) → (of fun i l => eval (θ (y l)) (P i)).det = 0
theorem isGaloisLeFinrank [Fintype κ] (δ : ℕ) : ∃ μ : ℕ, ∀ V, CutOutInWeightImpl X θ δ V → ∃ r ≤ μ, ∃ y : Fin r → A, (∀ l, y l ∈ X) ∧
    V = {p ∈ X | matrixInProof_16 θ δ (Fin.cons p y : Fin (r + 1) → A)} := by
  refine ⟨Module.finrank ℂ (restrictTotalDegree κ ℂ δ), fun V ⟨T, t, e⟩ => ?_⟩
  have valuationLePow : Module.finrank ℂ (restrictTotalDegree κ ℂ δ) ∈ upperBounds {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ matrixInProof_16 θ δ y} := by
    rintro r ⟨y, -, d⟩
    obtain ⟨P, d⟩ := not_forall.1 d
    obtain ⟨p, d⟩ := Classical.not_imp.1 d
    simpa using (LinearIndependent.of_comp (v := fun i => (⟨P i, (mem_restrictTotalDegree _ _ _).2 (p i).totalDegree_le⟩ :
      restrictTotalDegree κ ℂ δ)) ((LinearMap.pi fun l => (aeval (θ (y l))).toLinearMap).comp (Submodule.subtype _))
      (linearIndependent_rows_of_det_ne_zero d)).fintype_card_le_finrank
  have m := Nat.sSup_mem (s := {r | ∃ y : Fin r → A, (∀ l, y l ∈ V) ∧ ¬ matrixInProof_16 θ δ y}) ⟨0, Fin.elim0, nofun, fun d => one_ne_zero (det_fin_zero.symm.trans (d Fin.elim0 nofun))⟩ ⟨_, valuationLePow⟩
  obtain ⟨y, a, d⟩ := id m
  refine ⟨_, valuationLePow m, y, fun l => (e.le (a l)).1, Subset.antisymm (fun p u => ⟨(e.le u).1, by_contra fun z =>
    (Nat.lt_succ_self _).not_ge (le_csSup ⟨_, valuationLePow⟩ ⟨_, Fin.cases u a, z⟩)⟩) fun p u => e.ge ⟨u.1, fun Q q => by_contra fun z =>
      d fun P w => ?_⟩⟩
  have := u.2 (Fin.cons Q P) (Fin.cases (t Q q) w)
  rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun l _ => by simp [(e.le (a l)).2 Q q], add_zero] at this
  exact (mul_eq_zero.1 this).resolve_left (by simpa using z)
end

variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {κ : Type} [Fintype κ] {θ : MatrixMvPolynomialCondition D'.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {𝓕 : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ)} {𝓖 : Set (MatrixMvPolynomialCondition E.n ℝ → ℂ)} {δ r : ℕ}
structure CoeffEvalCondition (D D' : Dt) (π : MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D'.n ℝ) : Prop where
  mem : ∀ x ∈ D.X, π x ∈ D'.X
  minpolyIdentity : ∀ f ∈ D'.castGtDet, (fun x => f (π x)) ∈ D.castGtDet
  eqv : ∀ γ ∈ D.subMembership 3, ∃ β ∈ D'.subMembership 3, ∀ x, π (arithmeticAction γ x) = arithmeticAction β (π x)
theorem CoeffEvalCondition.comp {π ρ} (a : CoeffEvalCondition D D' π) (b : CoeffEvalCondition E D ρ) : CoeffEvalCondition E D' fun z => π (ρ z) :=
  ⟨fun z u => a.mem _ (b.mem z u), fun f u => b.minpolyIdentity _ (a.minpolyIdentity f u), fun γ u =>
    let ⟨β, w, k⟩ := b.eqv γ u; (a.eqv β w).imp fun _ t => ⟨t.1, fun z => (congrArg π (k z)).trans (t.2 _)⟩⟩
variable (v : padicAlgCl)
include v
theorem idealMemAdjoin (h : SubgroupZModCondition_2 e) : CoeffEvalCondition E D (fun z i => z (e (.inl i))) ∧ CoeffEvalCondition E D' fun z i => z (e (.inr i)) := by
  refine ⟨⟨fun z u => ?_, fun _ => inlMembership h v.ch, fun γ u => ?_⟩, fun z u => ?_, fun _ => inrMembership h v.ch, fun γ u => ?_⟩
  · obtain ⟨x, y, rfl⟩ := uEqElimBound e z
    exact (elimBoundEqX x y).symm ▸ ((elimBoundIff h x y).1 u).1
  · obtain ⟨α, a, β, -, rfl⟩ := (subMembership_8 h v γ).1 u
    exact ⟨α, a, fun z => by obtain ⟨x, y, rfl⟩ := uEqElimBound e z; rw [arithmeticActionEqElimBound, elimBoundEqX, elimBoundEqX]⟩
  · obtain ⟨x, y, rfl⟩ := uEqElimBound e z
    exact (elimBoundIdentity x y).symm ▸ ((elimBoundIff h x y).1 u).2
  · obtain ⟨α, -, β, a, rfl⟩ := (subMembership_8 h v γ).1 u
    exact ⟨β, a, fun z => by obtain ⟨x, y, rfl⟩ := uEqElimBound e z; rw [arithmeticActionEqElimBound, elimBoundIdentity, elimBoundIdentity]⟩
theorem finrankEqSubmodule (D' : Dt) (r : ℕ) : ∃ (D : Dt) (π : Fin r → MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D'.n ℝ), (∀ l, CoeffEvalCondition D D' (π l)) ∧
    ∀ y : Fin r → MatrixMvPolynomialCondition D'.n ℝ, (∀ l, y l ∈ D'.X) → ∃ x ∈ D.X, (fun l => π l x) = y := by
  induction r with
  | zero => exact ⟨D', Fin.elim0, nofun, fun _ _ => ⟨_, algebraMapIdentity D', funext nofun⟩⟩
  | succ r ih =>
    obtain ⟨D, π, a, b⟩ := ih
    obtain ⟨E, e, h⟩ := pderivEqTotalDegree D D'
    refine ⟨E, Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)),
      Fin.cases (idealMemAdjoin v h).2 fun l => (a l).comp (idealMemAdjoin v h).1, fun y u => ?_⟩
    obtain ⟨x, w, k⟩ := b (fun l => y l.succ) fun l => u _
    exact ⟨_, (elimBoundIff h x _).2 ⟨w, u 0⟩, funext (Fin.cases (elimBoundIdentity _ _) fun l => (congrArg (π l) (elimBoundEqX _ _)).trans (congrFun k l))⟩
variable (B : D'.Base 3 θ 𝒯) (a : subringInProof D (D.subMembership 3) 𝓕)
include B a
theorem closedGt_2 {π : Fin r → MatrixMvPolynomialCondition D.n ℝ → MatrixMvPolynomialCondition D'.n ℝ} (p : ∀ l, CoeffEvalCondition D D' (π l)) :
    SiegelModularVarieties.F.ClosedImpl D.X 𝓕 {x ∈ D.X | matrixInProof_16 θ δ fun l => π l x} := by
  refine (a.cl _).2 ⟨closedIffMvPolynomial.2 ⟨fun _ u => u.1, fun x u n => ?_⟩, inrBoundIdentity.2 fun γ g x u => ⟨arithmeticActionMembership v.lv g u.1, fun P w => ?_⟩⟩
  · obtain ⟨P, d⟩ := not_forall.1 fun z => n ⟨u, z⟩
    obtain ⟨w, d⟩ := Classical.not_imp.1 d
    refine ⟨fun x => (of fun i l => eval (θ (π l x)) (P i)).det, ?_, d, fun y t => t.2 P w⟩
    simp only [det_apply', of_apply]
    exact sumIdentity_5 (R := minpolyIdentity D) fun s _ => mul_mem (minpolyIdentityMembership _) (prodDistinct (R := minpolyIdentity D) fun l _ => (p l).minpolyIdentity _ (mvPolynomialMemMinpolyIdentity B.differentiableAtGtTop _))
  · choose β b k using fun l => (p l).eqv γ g
    choose s _ t using fun l => (B.sep _ ((p l).mem x u.1) _ (arithmeticActionMembership v.lv (b l) ((p l).mem x u.1))).2 ⟨_, b l, rfl⟩
    simp only [k, t, fun i => mvPolynomialIdentity_11 (w i)]
    exact (det_mul_row (fun l => s l ^ δ) _).trans (mul_eq_zero_of_right _ (u.2 P w))
variable (h : SubgroupZModCondition_2 e) (b : subringInProof E (E.subMembership 3) 𝓖) {Z : Set (MatrixMvPolynomialCondition D.n ℝ)} {W : Set (MatrixMvPolynomialCondition E.n ℝ)} (w : SiegelModularVarieties.F.Subvariety E.X 𝓖 W)
include h b w
theorem elimBoundMembership (fb : IdealMvPolynomialCondition_3) (z : SiegelModularVarieties.F.Subvariety D.X 𝓕 Z) (l : ∀ x y, elimBound_2 e x y ∈ W → x ∈ Z) :
    ∃ (m c : ℕ) (W' : Set (MatrixMvPolynomialCondition E.n ℝ)), SiegelModularVarieties.F.ClosedImpl E.X 𝓖 W' ∧ ¬ W ⊆ W' ∧ SiegelModularVarieties.F.dim E.X 𝓖 W ≤ SiegelModularVarieties.F.dim D.X 𝓕 Z + m ∧
      (∀ x y, elimBound_2 e x y ∈ W \ W' → ∃ F, SiegelModularVarieties.F.Subvariety D'.X (isHomogeneousIdentity θ) F ∧ y ∈ F ∧ (∀ t ∈ F, elimBound_2 e x t ∈ W) ∧
        m ≤ SiegelModularVarieties.F.dim D'.X (isHomogeneousIdentity θ) F) ∧ (m = 0 → ∀ x, FormsNcardCondition θ c {y | elimBound_2 e x y ∈ W \ W'}) := by
  obtain ⟨_, η, 𝒰, B'⟩ := v.boundedDegreePolynomial D 3 three_pos dvd_rfl
  have e1 := a.e.symm.trans (subringInProof_30 v B').e
  have e2 := b.e.symm.trans (b.congr fun W => (v.baseEvalGt D D' E e h 3 _ _ η 𝒰 θ 𝒯 three_pos dvd_rfl B' B W).symm).e
  unfold SiegelModularVarieties.F.Subvariety at z w
  unfold SiegelModularVarieties.F.dim SiegelModularVarieties.F.chains SiegelModularVarieties.F.Subvariety
  rw [e1] at z ⊢
  rw [e2] at w ⊢
  exact fb _ _ _ _ _ _ _ _ (elimBound_2 e) η θ _ 𝒰 𝒯 B'.model B.model (uEqElimBound e) (fun x y => ⟨elimBoundIff h x y, elimBoundEqMul η θ⟩) Z W z w l
theorem specialisesElim {x y F V} (d : ∀ Y, SiegelModularVarieties.F.ClosedImpl D.X 𝓕 Y → (∀ x y, elimBound_2 e x y ∈ W → x ∈ Y) → Z ⊆ Y)
    (f : SiegelModularVarieties.F.Subvariety D'.X (isHomogeneousIdentity θ) F) (u : y ∈ F) (l : F ⊆ idealInProof e x W) (l' : F ⊆ V) (m : 1 ≤ SiegelModularVarieties.F.dim D'.X (isHomogeneousIdentity θ) F)
    (m' : SiegelModularVarieties.F.dim E.X 𝓖 W ≤ SiegelModularVarieties.F.dim D.X 𝓕 Z + SiegelModularVarieties.F.dim D'.X (isHomogeneousIdentity θ) F) (j : ¬ ClosedConditionDimCondition D'.X θ D'.lieMvPolynomial V y) :
    E.sd (elimBound_2 e x y) + SiegelModularVarieties.F.defect D.X 𝓕 D.subMembershipSubalgebra Z < D.sd x + SiegelModularVarieties.F.defect E.X 𝓖 E.subMembershipSubalgebra W := by
  have a' := subringInProof_30 v B
  obtain ⟨T, t⟩ := (b.snd v).2 W w
  obtain ⟨G, g, rfl, k⟩ := centerInvariant h v (subMembership_8 h v) a' b t.1.1 f (fun _ s => t.1.2 (l s)) u
  have i := a.natDegreeEqQ _ _ (L.submoduleSpanInduction (iffElimElimBound h g))
  have k1Impl := dimIdentity_3 (X := D.X) (𝓕 := 𝓕) (haveIConn (iffElimElimBound h g)) (d _ i.1.1 fun p q s => by
    obtain ⟨γ, c, z, o, s⟩ := t.1.2 s
    obtain ⟨α, c', β, -, rfl⟩ := (subMembership_8 h v γ).1 c
    obtain ⟨p', q', rfl⟩ := uEqElimBound e z
    rw [arithmeticActionEqElimBound] at s
    exact ⟨α, c', p', ⟨((elimBoundIff h _ _).1 o.1).1, submoduleIffElimBound.2 ⟨_, (congrArg (· ∈ submoduleInProof_2 G) (elimBoundIdentity_4 _ _ _ _)).mp o.2⟩⟩, ((elimBoundIff_2 _ _ _ _).1 s).1⟩)
  have n := (idealEqSubmoduleSubmodule h g).1
  obtain ⟨k2Impl, k3⟩ := (v.dimInProof_5 D' _ y).2 n
  have k4 := (v.addBound_3 D' _ y (L.submoduleIdentityMulVecLinApply n (L.submoduleSpanInduction (L.subDep_2 n.1)))).2.2.2.2.2.2.1
  rw [Dt.slice, L.integralBoundIdentity, inf_inf_distrib_right] at k4
  rw [Dt.slice, Dt.slice, k4] at k3
  have k5 := elimBoundLeMinpolyIdentity h g
  have o : ∀ p ∈ F, SiegelModularVarieties.F.dim D'.X (isHomogeneousIdentity θ) (D'.lieMvPolynomial p) = D'.sd p := fun p s =>
    (a'.natDegreeEqQ _ p (L.submoduleSpanInduction (L.subDep_2 (wSubsetX f.1 s)))).2
  have k6 : ¬ D'.minpolyIdentity (kroneckerMapEqTrace e G ⊔ D'.subDep y) y ≤ D'.sd y + SiegelModularVarieties.F.dim D'.X (isHomogeneousIdentity θ) F := fun z => j ⟨F, f, u, l', m, fun p s => by
    rw [o p s, o y u]
    exact ((a'.dimBound_3 v (haveIConn k2Impl) (lieSubset (fun _ c => And.intro c.1 (L.submoduleIff_2.2 le_sup_left c.2)) (k s))).trans
      (a'.natDegreeEqQ _ _ (L.submoduleSpanInduction k2Impl)).2.le).trans z⟩
  rw [dimIdentity v.n1 b.n t, (b.natDegreeEqQ _ _ (L.submoduleSpanInduction g)).2, minpolyIdentityIdentity_4 h g]
  rw [i.2] at k1Impl
  change SiegelModularVarieties.F.defect D.X 𝓕 D.subMembershipSubalgebra Z ≤ _ at k1Impl
  omega

end PureShimura.ProjectiveEmbedding
