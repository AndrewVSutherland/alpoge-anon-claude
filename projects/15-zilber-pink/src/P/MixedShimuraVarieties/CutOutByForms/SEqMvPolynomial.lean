import P.MixedShimuraVarieties.CutOutByForms.Forms
import P.MixedShimuraVarieties.CutOutByForms.DimSubfield
import P.MixedShimuraVarieties.CutOutByForms.TransitionMap

set_option autoImplicit false
noncomputable section
namespace MixedShimura.mvPolynomialInProof_2
open Matrix PureShimura Set OptimalSubvarieties.JacobiForms
open SubmoduleFinAttributeCandData hiding up
open SiegelModularVarieties.F (isHomogeneousIdentity)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem subMembership {P Q : ℕ → Prop} (h : SiegelModularVarieties.PrimesPminLogPminData P) (k : SiegelModularVarieties.PrimesPminLogPminData Q) : SiegelModularVarieties.PrimesPminLogPminData fun M => P M ∧ Q M :=
  let ⟨a, a0, h⟩ := h; let ⟨b, b0Impl, k⟩ := k
  ⟨a * b, mul_pos a0 b0Impl, fun M m d => ⟨h M m (dvd_of_mul_right_dvd d), k M m (dvd_of_mul_left_dvd d)⟩⟩
theorem mulEqDiagonal (n1 : SiegelModularVarieties.F.submoduleMatrix) (n2Impl : SiegelModularVarieties.F.submoduleMatrix_16) (aLePow : SiegelModularVarieties.F.SubgroupClosedCondition) (kroneckerMapEqTrace : SiegelModularVarieties.F.ModelClosedConditionCondition) (tr : OptimalSubvarieties.BijOnClosedCondition) (mu : OptimalSubvarieties.SubIsSymmCondition_2) : SubmoduleMatrixBinaryPolynomial := by
  rintro - - l1 finsuppStrictBound emb autInProof aut psImpl grp valFderiv evalGt mvPolynomialEqAeval_2 elimEqZero_2 mod alg ⟨S, zp⟩ n D μ₀ Γ p a
  obtain ⟨g, r, B, 𝔲, ⟨e⟩⟩ := emb n D μ₀ p
  obtain ⟨M, M0, h⟩ := subMembership (subMembership (subMembership (finsuppStrictBound g) (grp n D μ₀ p g r B 𝔲 e)) (subMembership (valFderiv g) (evalGt g)))
    (subMembership (subMembership (subMembership (elimEqZero_2 S g) (mod g)) (subMembership (alg g) (zp g))) (mu g))
  have maxLeMaxRightMap := dvd_mul_right 3 M
  obtain ⟨⟨⟨finsuppStrictBound, Γ₀, gp⟩, valFderiv, evalGt⟩, ⟨⟨elimEqZero_2, mod⟩, alg, zp⟩, mu⟩ := h _ (mul_pos three_pos M0) (dvd_mul_left M 3)
  obtain ⟨𝒟⟩ := mu r 𝔲 e.subIsSymm.1
  have bs := ((S.C B.D).base _ (mul_pos three_pos M0) maxLeMaxRightMap).1
  have gen := (finsuppStrictBound r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs).2
  replace valFderiv := valFderiv r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs n D μ₀ e Γ₀ p gp
  replace evalGt := evalGt r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs n D μ₀ e Γ₀ p gp
  obtain ⟨_, -, elimEqZero_2⟩ := elimEqZero_2 r 𝔲 𝒟 maxLeMaxRightMap B
  obtain ⟨⟨𝒯, minpolyIdentity⟩, par⟩ := mod r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs
  replace alg := alg r 𝔲 𝒟 maxLeMaxRightMap B _ _ _ bs
  replace zp := zp r 𝔲 𝒟 maxLeMaxRightMap B
  beta_reduce at valFderiv evalGt alg zp
  generalize intermediateFieldIdentity 𝒟.θ ((S.C B.D).θ (3 * M)) = θ at gen valFderiv evalGt elimEqZero_2 minpolyIdentity par alg zp
  clear finsuppStrictBound mod mu bs h
  obtain ⟨l1, l2Impl⟩ := l1 g r B
  replace l1 := l1 𝔲 e.subIsSymm.1
  obtain ⟨d1, d2, d3, mulLePow⟩ := autInProof n D μ₀ p g r B 𝔲 e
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
  have spanUniv_9 : ∀ U, EmbeddingDimAddSubgroupToOverData D U → ∀ μ ∈ existsSurjectiveMapRingHom D μ₀ U, up (B.X r) θ e.σ (existsSurjectiveMapRingHom D μ₀ U) = fixedFieldMemIcc (3 * M) (submoduleSubmodule (e.lieSubalgebraLieSpan U) (e.σ μ)) := fun U u μ v => by
    obtain ⟨k1Impl, k2Impl, k3⟩ := d3 U u.1 μ v
    have c := (elimEqZero_2.sub _ ⟨_, _, k1Impl, k2Impl u.2, rfl⟩).1.1
    refine Subset.antisymm (ul (fun _ x => x.1) c fun x t => xMembership (k3.ge ⟨x, t, rfl⟩)) fun T t => ?_
    obtain ⟨γ, b, δ, b', _, z, q⟩ := id t
    obtain ⟨x, y, rfl⟩ := k3.le z
    exact ⟨computableGtSub c t, x, y, (par _ (m x y.1) _ (computableGtSub c t)).2 ⟨γ, b, δ, b', _, ((l2Impl _ _).2 (l1 _ (m x y.1)).2.1).1, q⟩⟩
  have sU : ∀ U, EmbeddingDimAddSubgroupToOverData D U → (existsSurjectiveMapRingHom D μ₀ U).Nonempty → subMembershipSubalgebra (3 * M) 𝔲 (up (B.X r) θ e.σ (existsSurjectiveMapRingHom D μ₀ U)) := fun U u ⟨μ, v⟩ =>
    ⟨_, _, (d3 U u.1 μ v).1, (d3 U u.1 μ v).2.1 u.2, spanUniv_9 U u μ v⟩
  have evalEqSuccAbove : existsSurjectiveMapRingHom D μ₀ ⊤ = hermitianDomain D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.submoduleIff_3.2 fun _ => trivial
  have hTMembership : EmbeddingDimAddSubgroupToOverData D ⊤ := ⟨fun _ _ _ _ => trivial, le_top⟩
  have m0 : μ₀ ∈ existsSurjectiveMapRingHom D μ₀ ⊤ := evalEqSuccAbove.ge (mem_connectedComponentIn p)
  have sY := evalEqSuccAbove ▸ sU ⊤ hTMembership ⟨_, m0⟩
  have submoduleInProof_54 := fun {W} c => closedInProof_3 (elimEqZero_2.sub _ sY).1.1 (evalGt W c)
  have mu := fun {W} c {x} => mvPolynomialIffEven m (evalGt W c) (p := x)
  have isUnitDet : ∀ W, SiegelModularVarieties.F.ClosedImpl (hermitianDomain D μ₀) (forms D μ₀ Γ₀) W → {x ∈ hermitianDomain D μ₀ | e.σ x ∈ up (B.X r) θ e.σ W} = W := fun W c =>
    Set.ext fun x => ⟨fun h => (mu c h.1).1 h.2, fun h => ⟨computableGtSub c h, (mu c (computableGtSub c h)).2 h⟩⟩
  have := @logLeFinrank
  have : Countable (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have : Countable (SiegelModularVarieties.Lie (g + r)) := (Function.Surjective.countable (f := fun s : Finset (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ) =>
    LieSubalgebra.lieSpan ℚ _ (Submodule.span ℚ (s : Set (SiegelModularVarieties.matrixSymplecticGroup (g + r) ℚ)))) fun U => (IsNoetherian.noetherian U.toSubmodule).imp
      fun s h => by simp only [h]; exact U.lieSpan_eq)
  obtain ⟨q1Impl, -, q3Impl, q4Impl⟩ := tr _ _ _ (forms D μ₀ Γ₀) (Special D μ₀ Γ₀) _ _ _ (up (B.X r) θ e.σ) no
    (SubdomainZilberPink.DiffContDiffOnDifferentiableOnData.natDegreeEqZeroLocus (subMembershipSubalgebra := subMembershipSubalgebra (3 * M) 𝔲) (fun V v 𝒵 => gen V 𝒵 v) ((countable_range fun l : B.L r => fixedFieldMemIcc (3 * M) {z | IntegralIdentityLogCondition l z}).mono (by
      rintro _ ⟨l, x, h, -, rfl⟩; exact ⟨l, congrArg _ (Set.ext ((l2Impl l x).1 h).2).symm⟩)) (fun S h => (elimEqZero_2.sub S h).1) fun x u => ⟨_, elimEqZero_2.least x u⟩)
    ⟨⊤, hTMembership.1, le_top, ⟨_, m0⟩, by rw [evalEqSuccAbove, hl _ (mvPolynomialBound_4 _)]⟩
    (fun W W₁ => by ext T; simp only [OptimalSubvarieties.JacobiForms.up, mem_union, mem_ofPred_eq, or_and_right, exists_or, and_or_left])
    (by simp [OptimalSubvarieties.JacobiForms.up]) ⟨fun W c => ⟨submoduleInProof_54 c, mulNotMemNonunits (computableGtSub c)⟩, fun W c W₁ c₁ e => by rw [← isUnitDet W c, e, isUnitDet W₁ c₁],
      fun W' c => ⟨_, cl _ (transitionMapImpl m c.1), closedMem m c.1 c.2⟩⟩
    (fun W W₁ c c₁ => by
      have := cl _ (transitionMapImpl m (no.union _ _ (submoduleInProof_54 c) (submoduleInProof_54 c₁)))
      simp only [mem_union, and_or_left, ofPred_or] at this
      rwa [isUnitDet W c, isUnitDet W₁ c₁] at this)
    (by simpa using cl _ (transitionMapImpl m no.empty)) fun Z => ⟨fun h => ⟨(mvPolynomialEqAeval_2 _ D μ₀ p Γ₀ Z gp.1 h).1, by
      have c := computableGtSub (mvPolynomialEqAeval_2 _ D μ₀ p Γ₀ Z gp.1 h).1
      obtain ⟨U, u, u', t, rfl⟩ := h
      have s := sU U ⟨u, u'⟩ t
      rwa [Subset.antisymm (ul c (elimEqZero_2.sub _ s).1.1 fun x v => v.elim fun y q => ⟨m x (c v), y, q.1, (valuationLtOne_3 _ q.1.1 _ (c v)).2 q.2⟩)
        (mulNotMemNonunits fun x v => ⟨x, v, eqvInProof_20 x⟩)]⟩, fun ⟨c, s⟩ => by
      obtain ⟨_, ⟨U, ⟨u, t, l⟩, rfl⟩, q⟩ := gen _ ((fun U => up (B.X r) θ e.σ (existsSurjectiveMapRingHom D μ₀ U)) ''
        {U | EmbeddingDimAddSubgroupToOverData D U ∧ (existsSurjectiveMapRingHom D μ₀ U).Nonempty ∧ existsSurjectiveMapRingHom D μ₀ U ⊆ Z}) (elimEqZero_2.sub _ s).1 ((to_countable _).image _)
        (forall_mem_image.2 fun U u => (elimEqZero_2.sub _ (sU U u.1 u.2.1)).1.1) fun T ⟨t, x, v, q⟩ => by
          have w := l1 _ (m x (computableGtSub c v))
          obtain ⟨U, u, u', k⟩ := mulLePow _ x (computableGtSub c v) w.1 le_sup_right
          have i := k.ge ⟨computableGtSub c v, (((l2Impl _ _).1 w.1).2 _).2 w.1⟩
          exact ⟨_, ⟨U, ⟨⟨u, u'⟩, ⟨x, i⟩, fun y z => (mu c z.1).1 ((elimEqZero_2.least _ (m x (computableGtSub c v))).2 ⟨s, (mu c (computableGtSub c v)).2 v⟩
            (xMembership (k.le z).2))⟩, rfl⟩, t, x, i, q⟩
      exact ⟨U, u.1, u.2, t, Subset.antisymm (fun x v => (q ((mu c (computableGtSub c v)).2 v)).2.imp fun y z => ⟨z.1, (valuationLtOne_3 _ z.1.1 _ (computableGtSub c v)).1 z.2⟩)
        fun x ⟨y, z, w⟩ => (hl _ c).le ⟨y, l z, w⟩⟩⟩
  refine fin aut psImpl p n1 n2Impl aLePow mvPolynomialEqAeval_2 gp.1 a q1Impl (fun V v 𝒵 z1Impl z2Impl u => ?_) (q4Impl fun V v _ => zp V v) ?_
  · obtain ⟨_, ⟨Z, z, rfl⟩, q⟩ := gen _ (up (B.X r) θ e.σ '' 𝒵) ⟨submoduleInProof_54 v.1, v.2.1.elim fun x t => ⟨_, (mu v.1 (computableGtSub v.1 t)).2 t⟩,
      fun Y Y' y y' s => (v.2.2 _ _ (cl _ (transitionMapImpl m y)) (cl _ (transitionMapImpl m y')) fun x t => (s ((mu v.1 (computableGtSub v.1 t)).2 t)).imp
        (And.intro (computableGtSub v.1 t)) (And.intro (computableGtSub v.1 t))).imp (fun h => ul (computableGtSub v.1) y fun x t => (h t).2)
        fun h => ul (computableGtSub v.1) y' fun x t => (h t).2⟩ (z1Impl.image _) (forall_mem_image.2 fun Z z => submoduleInProof_54 (z2Impl Z z))
      fun T ⟨t, x, w, q⟩ => let ⟨Z, z, i⟩ := u w; ⟨_, ⟨Z, z, rfl⟩, t, x, i, q⟩
    exact ⟨Z, z, fun x t => (mu (z2Impl Z z) (computableGtSub v.1 t)).1 (q ((mu v.1 (computableGtSub v.1 t)).2 t))⟩
  · have := (alg _ _ ((l2Impl _ _).1 (d3 ⊤ hTMembership.1 _ m0).1).1 ((d3 ⊤ hTMembership.1 _ m0).2.1 le_top)).2
    rw [← spanUniv_9 ⊤ hTMembership _ m0, evalEqSuccAbove, d1, d2] at this
    rw [q3Impl, ← this, Nat.add_sub_cancel]
    exact ((n1 _ _ _ no).2.2.2.2 _ (elimEqZero_2.sub _ sY).1).1
theorem sEqMvPolynomial (a : SubmoduleFrameSubalgebraEmbGraphData) : SubmoduleMatrixBinaryPolynomial := mulEqDiagonal a.G.f.submoduleMatrix_13 a.G.f.submoduleMatrix_71 a.G.f.conjInProof_32 a.G.f.coeffX_2 a.k.conjInProof_20 a.b.conjInProof_8

end MixedShimura.mvPolynomialInProof_2
