import P.PureShimuraVarieties.ProjectiveEmbeddings.MaximalCondition
import P.PureShimuraVarieties.ProjectiveEmbeddings.NofunRestrictTotalDegree
import P.PureShimuraVarieties.ProjectiveEmbeddings.NumberFieldHeight

set_option autoImplicit false
noncomputable section
namespace PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial)
open PureShimura.AutomorphicForms (adjoinEqA)
open PureShimura.L (idealIdentity idealIdentityEqOne)

theorem existsEmptySubsetFiniteEmpty {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (n : SiegelModularVarieties.F.EmptyClosedUnionDimData X 𝓕) (h : SiegelModularVarieties.F.ClosedImpl X 𝓕 W) :
    ∃ T ⊆ 𝓕, T.Finite ∧ W = {τ ∈ X | ∀ f ∈ T, f τ = 0} := by
  obtain ⟨S, s, rfl⟩ := h
  obtain ⟨_, ⟨T, t, f, rfl⟩, m⟩ := n.wf {Y | ∃ T ⊆ S, T.Finite ∧ Y = {τ ∈ X | ∀ f ∈ T, f τ = 0}} ⟨_, ∅, empty_subset _, finite_empty, rfl⟩
    fun _ ⟨T, t, _, e⟩ => ⟨T, t.trans s, e⟩
  exact ⟨T, t.trans s, f, Subset.antisymm (fun _ u => ⟨u.1, fun g a => u.2 g (t a)⟩) fun τ u => ⟨u.1, fun g a =>
    (m ⟨insert g T, insert_subset a t, f.insert g, rfl⟩ (fun _ w => ⟨w.1, fun g' a' => w.2 g' (mem_insert_of_mem _ a')⟩) u).2 g (mem_insert ..)⟩⟩
theorem closedMemArithmeticAction (v : padicAlgCl) {E : Dt} {Δ} (a : DimCondition E.L E.y₀ Δ) {R} (c : SiegelModularVarieties.F.ClosedImpl E.X E.castGtDet R) (i : fixedFieldMemIcc (E.subMembership 3) R = R)
    {S : Set (memPts E.n)} (s : S ⊆ Δ) : SiegelModularVarieties.F.ClosedImpl E.X (coeffEqSign E Δ) (fixedFieldMemIcc Δ {z ∈ R | ∀ g ∈ S, arithmeticAction g z ∈ R}) := by
  obtain ⟨le, Λ, -, f1, f3Impl, nm⟩ := (v.ixImpl E).2 Δ a
  obtain ⟨T, t1, t2⟩ := submoduleZModEqAlg (Λ := Λ) (H := Δ) ⟨mt (Subgroup.relIndex_eq_zero_of_le_right le) f1.2.1⟩
  obtain ⟨c1, c2⟩ := closedIffMvPolynomial.1 c
  refine ((maxIdentity v a).cl _).2 ⟨closedIffMvPolynomial.2 ⟨fun _ ⟨g, u, z, w, e⟩ => e ▸ arithmeticActionMembership v.lv (le u) (c1 w.1), fun τ u n => ?_⟩,
    inrBoundIdentity.2 fun γ u _ ⟨g, u', z, w, e⟩ => ⟨_, mul_mem u u', z, w, by rw [e, mvPolynomialInProof_2.arithmeticActionIdentity]⟩⟩
  choose! f g1 g2 continuousLinearMapInProof using fun t (w : t ∈ T) => show ∃ f ∈ minpolyIdentity E, f (arithmeticAction t τ) ≠ 0 ∧ ∀ z ∈ R, (∀ g ∈ S, arithmeticAction g z ∈ R) → f z = 0 by
    have m := arithmeticActionMembership v.lv (le (t1 t w)) u
    by_cases o : arithmeticAction t τ ∈ R
    · obtain ⟨g, p, q⟩ : ∃ g ∈ S, arithmeticAction g (arithmeticAction t τ) ∉ R := by_contra fun z => n ⟨_, inv_mem (t1 t w), _,
        ⟨o, fun g p => by_contra fun q => z ⟨g, p, q⟩⟩, (mvPolynomialInProof_2.arithmeticActionIdentity_2 t τ).symm⟩
      obtain ⟨f, b, b', d⟩ := c2 _ (arithmeticActionMembership v.lv (le (s p)) m) q
      exact ⟨_, arithmeticActionMemMinpolyIdentity v.ho (a.1 g (s p)) b, b', fun z _ k => d _ (k g p)⟩
    · exact (c2 _ m o).imp fun f b => ⟨b.1, b.2.1, fun z k _ => b.2.2 z k⟩
  refine ⟨fun z => ∏ t ∈ T, f t (arithmeticAction t z), prodDistinct (R := minpolyIdentity E) fun t w => arithmeticActionMemMinpolyIdentity v.ho (a.1 t (t1 t w)) (g1 t w), Finset.prod_ne_zero_iff.2 g2, ?_⟩
  rintro _ ⟨g, w, z, k, rfl⟩
  obtain ⟨t, p, l, q, e⟩ := t2 _ (inv_mem w)
  refine Finset.prod_eq_zero p ?_
  rw [← mvPolynomialInProof_2.arithmeticActionIdentity, show t * g = l⁻¹ by rw [← inv_inv g, e, _root_.mul_inv_rev, mul_inv_cancel_left]]
  refine continuousLinearMapInProof t p _ (inrBoundIdentity.1 i _ (f3Impl.1 (inv_mem q)) z k.1) fun g' p' => ?_
  rw [← mvPolynomialInProof_2.arithmeticActionIdentity, ← inv_mul_cancel_right (g' * l⁻¹) g', mvPolynomialInProof_2.arithmeticActionIdentity]
  exact inrBoundIdentity.1 i _ (f3Impl.1 (nm _ (le (s p')) _ (inv_mem q))) _ (k.2 g' p')

theorem detMatrixMatrix : MaximalCondition := fun v detMatrix D Γ κ _ θ 𝒯 ar B N ι _ γ s => by
  obtain ⟨μ, hu⟩ := isGaloisLeFinrank (X := D.X) (θ := θ) N
  suffices ∀ r, ∃ C, ∀ y : Fin r → _, (∀ l, y l ∈ D.X) → ∀ Z, Z = {p ∈ D.X | matrixInProof_16 θ N (Fin.cons p y : Fin (r + 1) → _)} →
      MvPolynomialEvalCondition_9 D.L D.y₀ Γ C (fixedFieldMemIcc Γ (Z ∩ ⋂ q ∈ s, arithmeticAction (γ q).1 '' Z)) by
    choose C c using this
    refine ⟨(Finset.range (μ + 1)).sup C, fun Z z => ?_⟩
    obtain ⟨r, l, y, a, b⟩ := hu Z z
    exact (c r y a Z b).imp fun T t => ⟨fun f u => (t.1 f u).imp fun k w =>
      ⟨w.1.trans (Finset.le_sup (f := C) (Finset.mem_range.2 (Nat.lt_succ_of_le l))), w.2⟩, t.2⟩
  intro r
  obtain ⟨P, π, p1, p2⟩ := finrankEqSubmodule v D r
  obtain ⟨E, e, h⟩ := pderivEqTotalDegree P D
  have a3 := fun D => isIntegralDistinct v.lv ((v.ixImpl D).1 3 three_pos)
  obtain ⟨Δ, g, a⟩ := existsThreePosProd h v (a3 P) ar
  obtain ⟨R, c, i, m⟩ : ∃ R, SiegelModularVarieties.F.ClosedImpl E.X E.castGtDet R ∧ fixedFieldMemIcc (E.subMembership 3) R = R ∧ ∀ x ∈ P.X, ∀ p,
      elimBound_2 e x p ∈ R ↔ p ∈ D.X ∧ matrixInProof_16 θ N (Fin.cons p fun l => π l x : Fin (r + 1) → _) := by
    obtain ⟨c, i⟩ := ((maxIdentity v (a3 E)).cl _).1 (closedGt_2 (δ := N) v B (maxIdentity v (a3 E)) (π := Fin.cons (fun z i => z (e (.inr i))) fun l z => π l fun i => z (e (.inl i)))
      (Fin.cases (idealMemAdjoin v h).2 fun l => (p1 l).comp (idealMemAdjoin v h).1))
    refine ⟨_, c, i, fun x w p => and_congr ((elimBoundIff h x p).trans (and_iff_right w)) (iff_of_eq (congrArg (matrixInProof_16 θ N) (funext fun l => ?_)))⟩
    cases l using Fin.cases
    exacts [elimBoundIdentity (e := e) x p, congrArg (π _) (elimBoundEqX (e := e) x p)]
  obtain ⟨T, t1, t2, t3Impl⟩ := existsEmptySubsetFiniteEmpty (maxIdentity v a).n (closedMemArithmeticAction v a c i (S := (fun q => evalEqZero e 1 (γ q).1⁻¹) '' s)
    (forall_mem_image.2 fun q _ => (g _).2 ⟨1, one_mem _, _, inv_mem (γ q).2, rfl⟩))
  choose! k k1Impl using fun f (u : f ∈ T) => t1 u
  obtain ⟨C, hC⟩ := (t2.image k).bddAbove
  refine ⟨C, fun y u Z z => ?_⟩
  obtain ⟨x, w, rfl⟩ := p2 y u
  obtain ⟨Φ, b1Impl, b2Impl, b3Impl⟩ := detMatrix D
  have g0Impl : AutomorphicForms.cardEqT P x ≠ 0 := fun o => by
    obtain ⟨_, _, q⟩ := (v.nu P).1
    exact (q x w).not_gt (by simp [o])
  have j1Impl : P.castGt (idealIdentity ℂ 1) x = 1 := by
    have := (castGtDistinct v.fr (subgroupEquiv_2 v.lv (one_mem (P.subMembership 1))) w).2 (AutomorphicForms.kroneckerMapEqTrace P x)
    rw [mvPolynomialInProof_2.arithmeticActionEqEval, show AutomorphicForms.kroneckerMapEqTrace P x * adjoinEqA P 1 = _ from (congrArg _ idealIdentityEqOne).trans (mul_one _)] at this
    exact (left_eq_mul₀ (norm_ne_zero_iff.1 g0Impl)).1 this
  choose! F f1 f2 using fun f (u : f ∈ T) => (b3Impl Γ (maxIdentity v ar).g1 (k f)).2 (fun p => f (elimBound_2 e x p))
    (elimBoundMembership_2 h v.ch ((v.psImpl E Δ (maxIdentity v a).g1).1 (t1 u)) w).1 (fun β m p q => by
      have := (k1Impl f u).2.1 _ ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) _ ((elimBoundIff h x p).2 ⟨w, q⟩)
      rwa [arithmeticActionEqElimBound, mvPolynomialInProof_2.arithmeticActionEqEval, adjoinEqA, castInProof_6, castGtIdentity_3 h v.ch w q, j1Impl, one_mul] at this) ((k1Impl f u).2.2.elim fun C o => ⟨C / AutomorphicForms.cardEqT P x ^ k f, fun p q => by
      have := o _ ((elimBoundIff h x p).2 ⟨w, q⟩)
      rw [AutomorphicForms.cardEqT, AutomorphicForms.kroneckerMapEqTrace, elimBoundIdentity_12 h v.ch w q, show -star (elimBound_2 e _ _) = _ from elimBoundIdentity_5 _ _ fun t : ℂ => -star t, elimBoundIdentity_7 h, castGtIdentity_3 h v.ch w q, norm_mul,
        mul_pow, mul_comm (_ ^ k f), ← mul_assoc] at this
      exact (le_div_iff₀ (pow_pos ((norm_nonneg _).lt_of_ne' g0Impl) _)).2 this⟩)
  replace m : ∀ p, p ∈ Z ↔ elimBound_2 e x p ∈ R := fun p => by rw [z]; exact (m x w p).symm
  refine ⟨F '' T, forall_mem_image.2 fun f u => ⟨_, hC ⟨f, u, rfl⟩, f1 f u⟩, Set.ext fun p => Iff.trans ?_ ((Set.ext_iff.1 t3Impl (elimBound_2 e x p)).trans
    ((and_congr_left' ((elimBoundIff h x p).trans (and_iff_right w))).trans (and_congr_right fun q => ⟨fun o => forall_mem_image.2 fun f u G b => ?_,
      fun o f u => (f2 f u p q).symm.trans (o _ ⟨f, u, rfl⟩ _ (b1Impl p q))⟩)))⟩
  · refine ⟨fun ⟨β, o, p', q, r⟩ => ⟨_, (g _).2 ⟨1, one_mem _, β, o, rfl⟩, elimBound_2 e x p', ⟨(m _).1 q.1, forall_mem_image.2 fun j l => ?_⟩, by
      rw [arithmeticActionEqElimBound, mvPolynomialInProof_2.arithmeticActionEqEval, r]⟩, fun ⟨δ, o, z', q, r⟩ => ?_⟩
    · obtain ⟨t, l', rfl⟩ := mem_iInter₂.1 q.2 j l
      rwa [arithmeticActionEqElimBound, mvPolynomialInProof_2.arithmeticActionEqEval, mvPolynomialInProof_2.arithmeticActionIdentity_2, ← m]
    obtain ⟨α, oneMemPow, β, powBoundInProof, rfl⟩ := (g δ).1 o
    obtain ⟨x', p', rfl⟩ := uEqElimBound e z'
    rw [arithmeticActionEqElimBound, elimBoundIff_2] at r
    have n : ∀ t, elimBound_2 e x' t ∈ R → t ∈ Z := fun t l => (m t).2 (by
      simpa only [arithmeticActionEqElimBound, mvPolynomialInProof_2.arithmeticActionEqEval, ← r.1] using inrBoundIdentity.1 i _ ((subMembership_8 h v _).2 ⟨α, oneMemPow, 1, one_mem _, rfl⟩) _ l)
    exact ⟨β, powBoundInProof, p', ⟨n _ q.1, mem_iInter₂.2 fun j l => ⟨_, n _ (by simpa only [arithmeticActionEqElimBound, mvPolynomialInProof_2.arithmeticActionEqEval] using q.2 _ ⟨j, l, rfl⟩),
      mvPolynomialInProof_2.arithmeticActionIdentity_2 (γ j).1⁻¹ p'⟩⟩, r.2⟩
  · obtain ⟨t, -, l⟩ := b2Impl p G b
    rw [l Γ _ _ (f1 f u), f2 f u p q, o f u, mul_zero]

end PureShimura.ProjectiveEmbedding.LtRootMultiplicityIffIsRootIterateTheory
