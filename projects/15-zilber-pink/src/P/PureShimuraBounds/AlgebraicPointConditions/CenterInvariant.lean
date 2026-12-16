import P.PureShimuraBounds.AlgebraicPointConditions.DimIsLeast
import P.MixedShimuraVarieties.JacobiForms.Pull

set_option autoImplicit false
noncomputable section
namespace PureShimura.LinearIndependentEvalCondition
open Matrix Set PureShimura.mvPolynomialInProof_2 PureShimura.AdelicGaloisAction PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition Module
open SubdomainZilberPink.DiffContDiffOnDifferentiableOnData (closedIffMvPolynomial wSubsetX)
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} {x : MatrixMvPolynomialCondition D.n ℝ} {y : MatrixMvPolynomialCondition D'.n ℝ} {G : CoeffConstantZeroCondition E.n}

variable (e) in
def integrableGtNorm (G : CoeffConstantZeroCondition E.n) : CoeffConstantZeroCondition D.n := (G.comap (toFunElimBound ℚ e)).map (LinearMap.fst ℚ _ _)
variable (e) in
def kroneckerMapEqTrace (G : CoeffConstantZeroCondition E.n) : CoeffConstantZeroCondition D'.n := (G.comap (toFunElimBound ℚ e)).comap (LinearMap.inr ℚ _ _)
theorem iffElim {a} : a ∈ integrableGtNorm e G ↔ ∃ b, elimBound_2 e a b ∈ G := ⟨fun ⟨p, u, k⟩ => ⟨p.2, k ▸ u⟩, fun ⟨b, u⟩ => ⟨(a, b), u, rfl⟩⟩
theorem iffAndCongrLeftMulVecMulVec {b} : b ∈ kroneckerMapEqTrace e G ↔ elimBound_2 e 0 b ∈ G := Iff.rfl
theorem elimBoundIdentity_10 (φ : ℝ →ₗ[ℚ] ℚ) : φ ∘ elimBound_2 e x y = elimBound_2 e (φ ∘ x) (φ ∘ y) := elimBoundIdentity_5 x y φ
theorem submoduleIffElimBound_2 : y ∈ submoduleInProof_2 (kroneckerMapEqTrace e G) ↔ elimBound_2 e 0 y ∈ submoduleInProof_2 G := by
  simp only [L.toRMemSubmodule, elimBoundIdentity_10, iffAndCongrLeftMulVecMulVec]
  exact forall_congr' fun φ => by rw [show φ ∘ (0 : MatrixMvPolynomialCondition D.n ℝ) = 0 from funext fun _ => φ.map_zero]
theorem submoduleIffElimBound : x ∈ submoduleInProof_2 (integrableGtNorm e G) ↔ ∃ y, elimBound_2 e x y ∈ submoduleInProof_2 G := by
  refine ⟨fun u => ?_, fun ⟨y, u⟩ => L.toRMemSubmodule.2 fun φ => iffElim.2 ⟨_, elimBoundIdentity_10 φ ▸ L.toRMemSubmodule.1 u φ⟩⟩
  obtain ⟨p, a, b⟩ := (L.submoduleIff (W := ((submoduleInProof_2 G).comap (toFunElimBound ℝ e)).map (LinearMap.fst ℝ _ _))).2 (fun a u =>
    let ⟨b, u⟩ := iffElim.1 u; ⟨(isAdicCompleteIdeal a, isAdicCompleteIdeal b), (congrArg (· ∈ submoduleInProof_2 G) (elimBoundIdentity_11 a b)).mp (L.submoduleMembership u), rfl⟩) u
  exact ⟨p.2, b ▸ a⟩
variable (e) in
def idealInProof (x : MatrixMvPolynomialCondition D.n ℝ) (W : Set (MatrixMvPolynomialCondition E.n ℝ)) : Set (MatrixMvPolynomialCondition D'.n ℝ) := {y | elimBound_2 e x y ∈ W}
variable (e) in
def powBoundCastInjective (Z : Set (MatrixMvPolynomialCondition D.n ℝ)) (V : Set (MatrixMvPolynomialCondition D'.n ℝ)) : Set (MatrixMvPolynomialCondition E.n ℝ) := {z | ∃ x ∈ Z, ∃ y ∈ V, z = elimBound_2 e x y}
theorem degreeIff {Z V} : elimBound_2 e x y ∈ powBoundCastInjective e Z V ↔ x ∈ Z ∧ y ∈ V :=
  ⟨fun ⟨_, a, _, b, k⟩ => let ⟨c, d⟩ := (elimBoundIff_2 _ _ _ _).1 k; ⟨c ▸ a, d ▸ b⟩, fun u => ⟨_, u.1, _, u.2, rfl⟩⟩
variable (e) in
def memPts_3 : memPts D.n × memPts D'.n →* memPts E.n :=
  MonoidHom.mk' (fun p => evalEqZero e p.1 p.2) fun p q => Units.ext (map_mul (bkImpl ℤ e) (p.1.1, p.2.1) (q.1.1, q.2.1))
variable (e) in
def EquivMapOfInjectiveCondition (Γ : Subgroup (memPts D.n)) (Γ' : Subgroup (memPts D'.n)) (Δ : Subgroup (memPts E.n)) : Prop :=
  ∀ γ, γ ∈ Δ ↔ ∃ α ∈ Γ, ∃ β ∈ Γ', γ = evalEqZero e α β

variable (h : SubgroupZModCondition_2 e)
include h
theorem iffElimElimBound (a : E.IntegralIdentityLogCondition G (elimBound_2 e x y)) : D.IntegralIdentityLogCondition (integrableGtNorm e G) x :=
  ⟨((elimBoundIff h x y).1 a.1).1, fun _ u _ v => let ⟨_, u⟩ := iffElim.1 u; let ⟨_, v⟩ := iffElim.1 v
    iffElim.2 ⟨_, (congrArg (· ∈ G) (elimBoundIdentity_2 h _ _ _ _)).mp (a.2.1 _ u _ v)⟩, submoduleIffElimBound.2 ⟨y, a.2.2⟩⟩
theorem idealEqSubmoduleSubmodule (a : E.IntegralIdentityLogCondition G (elimBound_2 e x y)) : D'.SubSubmoduleCondition (kroneckerMapEqTrace e G) y ∧ idealInProof e x (E.submoduleSubmodule G (elimBound_2 e x y)) = D'.submoduleSubmodule (kroneckerMapEqTrace e G) y := by
  obtain ⟨b, c⟩ := (elimBoundIff h x y).1 a.1
  refine ⟨⟨c, fun s u t v => ?_, fun s u => submoduleIffElimBound_2.2 ?_⟩, Set.ext fun t => and_congr ((elimBoundIff h x t).trans (and_iff_right b)) ?_⟩
  · have := a.2.1 _ (iffAndCongrLeftMulVecMulVec.1 u) _ (iffAndCongrLeftMulVecMulVec.1 v)
    rwa [elimBoundIdentity_2 h, mulVec_zero] at this
  · have : ad E.L ℝ _ *ᵥ _ ∈ _ := L.lieSub_2 a.2.1 _ a.2.2 _ (submoduleIffElimBound_2.1 (L.submoduleMembership u))
    rwa [elimBoundIdentity_2 h, mulVec_zero] at this
  · rw [elimBoundIdentity_4, sub_self, submoduleIffElimBound_2]
theorem elimBoundIff_3 {a b} : elimBound_2 e a b ∈ E.pp (elimBound_2 e x y) ↔ a ∈ D.pp x ∧ b ∈ D'.pp y := by
  refine ⟨fun ⟨z, k⟩ => ?_, fun ⟨⟨s, u⟩, t, v⟩ => ⟨elimBound_2 e s t, u ▸ v ▸ elimBoundIdentity_2 h _ _ _ _⟩⟩
  obtain ⟨s, t, rfl⟩ := uEqElimBound e z
  obtain ⟨u, v⟩ := (elimBoundIff_2 _ _ _ _).1 ((elimBoundIdentity_2 h _ _ _ _).symm.trans k)
  exact ⟨⟨s, u⟩, t, v⟩
theorem minpolyIdentityIdentity_4 (a : E.IntegralIdentityLogCondition G (elimBound_2 e x y)) : E.minpolyIdentity G (elimBound_2 e x y) = D.minpolyIdentity (integrableGtNorm e G) x + D'.minpolyIdentity (kroneckerMapEqTrace e G) y := by
  let Q := (submoduleInProof_2 G ⊓ E.pp (elimBound_2 e x y)).comap (toFunElimBound ℝ e)
  have q : finrank ℝ ↥(submoduleInProof_2 G ⊓ E.pp (elimBound_2 e x y)) = finrank ℝ Q := by
    rw [← Submodule.map_comap_eq_of_surjective (f := toFunElimBound ℝ e) (fun z => let ⟨s, t, k⟩ := uEqElimBound e z; ⟨(s, t), k.symm⟩)
      (submoduleInProof_2 G ⊓ E.pp (elimBound_2 e x y))]
    exact (Submodule.equivMapOfInjective _ (fun p q k => Prod.ext ((elimBoundIff_2 _ _ _ _).1 k).1 ((elimBoundIff_2 _ _ _ _).1 k).2) Q).finrank_eq.symm
  have r := ((LinearMap.fst ℝ _ _).domRestrict Q).finrank_range_add_finrank_ker
  have r1 : Q.map (LinearMap.fst ℝ _ _) = submoduleInProof_2 (integrableGtNorm e G) ⊓ D.pp x := by
    refine le_antisymm (fun _ ⟨p, u, k⟩ => k ▸ ⟨submoduleIffElimBound.2 ⟨_, u.1⟩, ((elimBoundIff_3 h).1 u.2).1⟩) fun s u => ?_
    obtain ⟨t, v⟩ := submoduleIffElimBound.1 u.1
    have w : ad E.L ℝ _ *ᵥ ad E.L ℝ _ *ᵥ _ ∈ _ := L.lieSub_2 a.2.1 _ a.2.2 _ (L.lieSub_2 a.2.1 _ a.2.2 _ v)
    rw [elimBoundIdentity_2 h, elimBoundIdentity_2 h, L.mulVecLinApplyMulVecMulVecEq (iffElimElimBound h a).1 u.2] at w
    exact neg_mem_iff.1 ⟨(_, _), ⟨w, (elimBoundIff_3 h).2 ⟨neg_mem u.2, _, rfl⟩⟩, rfl⟩
  have r2 : Q ⊓ LinearMap.ker (LinearMap.fst ℝ _ _) = (submoduleInProof_2 (kroneckerMapEqTrace e G) ⊓ D'.pp y).map (LinearMap.inr ℝ _ _) := by
    refine le_antisymm (fun ⟨s, t⟩ u => ?_) fun _ ⟨t, u, k⟩ => k ▸ ⟨⟨submoduleIffElimBound_2.1 u.1, (elimBoundIff_3 h).2 ⟨zero_mem _, u.2⟩⟩, rfl⟩
    obtain rfl : s = 0 := u.2
    exact ⟨t, ⟨submoduleIffElimBound_2.2 u.1.1, ((elimBoundIff_3 h).1 u.1.2).2⟩, rfl⟩
  rw [LinearMap.range_domRestrict, r1, LinearMap.ker_domRestrict, ← Submodule.finrank_map_subtype_eq Q,
    Submodule.map_comap_subtype, r2, ← (Submodule.equivMapOfInjective _ LinearMap.inr_injective _).finrank_eq, ← q,
    L.finrankEqMinpolyIdentity (L.submoduleSpanInduction a), L.finrankEqMinpolyIdentity (L.submoduleSpanInduction (iffElimElimBound h a)), L.finrankEqMinpolyIdentity (idealEqSubmoduleSubmodule h a).1] at r
  omega
theorem elimBoundLeMinpolyIdentity (a : E.IntegralIdentityLogCondition G (elimBound_2 e x y)) : E.sd (elimBound_2 e x y) ≤ D.sd x + D'.minpolyIdentity (kroneckerMapEqTrace e G ⊓ D'.subDep y) y := by
  obtain ⟨b, c⟩ := (elimBoundIff h x y).1 a.1
  have k : E.subDep (elimBound_2 e x y) ≤ ((D.subDep x).prod (D'.subDep y)).map (toFunElimBound ℚ e) := subDepLeU ⟨a.1, by
    rintro _ ⟨p, u, rfl⟩ _ ⟨q, v, rfl⟩
    exact ⟨(_, _), ⟨(L.subDep_2 b).2.1 _ u.1 _ v.1, (L.subDep_2 c).2.1 _ u.2 _ v.2⟩, (elimBoundIdentity_2 h _ _ _ _).symm⟩,
    L.toRMemSubmodule.2 fun φ => ⟨(_, _), ⟨L.toRMemSubmodule.1 (L.subDep_2 b).2.2 φ, L.toRMemSubmodule.1 (L.subDep_2 c).2.2 φ⟩, (elimBoundIdentity_10 φ).symm⟩⟩
  have k' : ∀ s t, elimBound_2 e s t ∈ E.subDep (elimBound_2 e x y) → s ∈ D.subDep x ∧ t ∈ D'.subDep y := fun s t u =>
    let ⟨_, v, w⟩ := k u; let ⟨w1Impl, w2Impl⟩ := (elimBoundIff_2 _ _ _ _).1 w; ⟨w1Impl ▸ v.1, w2Impl ▸ v.2⟩
  exact (minpolyIdentityIdentity_4 h (L.subDep_2 a.1)).le.trans (add_le_add (minpolyIdentityLeFinrank fun s u => (iffElim.1 u).elim fun t w => (k' s t w).1)
    (minpolyIdentityLeFinrank fun t u => ⟨subDepLeU a u, (k' 0 t u).2⟩))

variable {Γ : Subgroup (memPts D.n)} {Γ' : Subgroup (memPts D'.n)} {Δ : Subgroup (memPts E.n)} (v : padicAlgCl)
include v
theorem subMembership_8 : EquivMapOfInjectiveCondition e (D.subMembership 3) (D'.subMembership 3) (E.subMembership 3) := subMembershipIff_2 h v.lv dvd_rfl
theorem existsThreePosProd (a : DimCondition D.L D.y₀ Γ) (a' : DimCondition D'.L D'.y₀ Γ') : ∃ Δ, EquivMapOfInjectiveCondition e Γ Γ' Δ ∧ DimCondition E.L E.y₀ Δ := by
  obtain ⟨a, T, t, b⟩ := a
  obtain ⟨a', T', t', b'⟩ := a'
  obtain ⟨-, R, r, c⟩ := isIntegralDistinct v.lv ((v.ixImpl E).1 3 three_pos)
  refine ⟨(Γ.prod Γ').map (memPts_3 e), fun γ => ⟨fun ⟨p, u, k⟩ => ⟨_, u.1, _, u.2, k.symm⟩, fun ⟨α, u, β, w, k⟩ =>
    ⟨(α, β), ⟨u, w⟩, k.symm⟩⟩, fun _ ⟨p, u, k⟩ => k ▸ (iffElimBoundMapMul h _ _).2 ⟨a _ u.1, a' _ u.2⟩, _,
    r.image2 (fun s p => s * memPts_3 e p) (t.prod t'), fun γ g => ?_⟩
  obtain ⟨s, u, k⟩ := c γ g
  obtain ⟨α, m, β, m', k⟩ := (subMembership_8 h v _).1 k
  obtain ⟨i, w, l⟩ := b α (subgroupEquiv_2 v.lv m)
  obtain ⟨i', w', l'⟩ := b' β (subgroupEquiv_2 v.lv m')
  refine ⟨_, ⟨s, u, (i, i'), ⟨w, w'⟩, rfl⟩, (i, i')⁻¹ * (α, β), ⟨l, l'⟩, ?_⟩
  rw [map_mul, map_inv, _root_.mul_inv_rev, mul_assoc, k]
  rfl

variable {𝓕 : Set (MatrixMvPolynomialCondition D.n ℝ → ℂ)} {𝓕' : Set (MatrixMvPolynomialCondition D'.n ℝ → ℂ)} {𝓖 : Set (MatrixMvPolynomialCondition E.n ℝ → ℂ)} (g : EquivMapOfInjectiveCondition e Γ Γ' Δ)
  (a : subringInProof D Γ 𝓕) (a' : subringInProof D' Γ' 𝓕') (b : subringInProof E Δ 𝓖) {W : Set (MatrixMvPolynomialCondition E.n ℝ)} {Z : Set (MatrixMvPolynomialCondition D.n ℝ)} {V : Set (MatrixMvPolynomialCondition D'.n ℝ)}
include g a' b
theorem closedIdeal (w : SiegelModularVarieties.F.ClosedImpl E.X 𝓖 W) (u : x ∈ D.X) : SiegelModularVarieties.F.ClosedImpl D'.X 𝓕' (idealInProof e x W) := by
  obtain ⟨c, d⟩ := closedIffMvPolynomial.1 ((b.cl W).1 w).1
  refine (a'.cl _).2 ⟨closedIffMvPolynomial.2 ⟨fun y t => ((elimBoundIff h x y).1 (c t)).2, fun y t n => ?_⟩, inrBoundIdentity.2 fun β m y t => ?_⟩
  · obtain ⟨f, f1, f2, f3Impl⟩ := d _ ((elimBoundIff h x y).2 ⟨u, t⟩) n
    exact ⟨_, elimBoundMembership_2 h v.ch f1 u, f2, fun s k => f3Impl _ k⟩
  · have := b.fderivIdentity w ((g _).2 ⟨1, one_mem _, β, m, rfl⟩) t
    rwa [arithmeticActionEqElimBound, arithmeticActionEqEval] at this
theorem centerInvariant (s : Special E.L E.y₀ Δ W) (f : SiegelModularVarieties.F.Subvariety D'.X 𝓕' V) (l : V ⊆ idealInProof e x W) (u : y ∈ V) :
    ∃ G, E.IntegralIdentityLogCondition G (elimBound_2 e x y) ∧ W = fixedFieldMemIcc Δ (E.submoduleSubmodule G (elimBound_2 e x y)) ∧ V ⊆ fixedFieldMemIcc Γ' (D'.submoduleSubmodule (kroneckerMapEqTrace e G) y) := by
  obtain ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, z⟩ := a'.gen V f _ ((to_countable {G | ∃ t, E.IntegralIdentityLogCondition G (elimBound_2 e x t) ∧
    W = fixedFieldMemIcc Δ (E.submoduleSubmodule G (elimBound_2 e x t))}).image fun G => fixedFieldMemIcc Γ' (idealInProof e x (existsSurjectiveMapRingHom E.L E.y₀ G))) (by
      rintro _ ⟨G, ⟨t, m, -⟩, rfl⟩
      simp only [(submoduleSubmoduleIdentity m).2, (idealEqSubmoduleSubmodule h m).2]
      exact (a'.natDegreeEqQ _ _ (idealEqSubmoduleSubmodule h m).1).1.1) fun t w =>
    let ⟨G, m, k⟩ := b.chartAtIdentity_2 v s (l w); ⟨_, ⟨G, ⟨t, m, k⟩, rfl⟩, xInclusion _ _ ⟨m.1, m.2.2⟩⟩
  obtain ⟨β, i, r, w, rfl⟩ := z u
  have j := (g _).2 ⟨1, one_mem _, β, i, rfl⟩
  obtain ⟨G', c, d⟩ := subIdentity_15 v.lv (b.g1 j) m.2.1
  have o : ∀ r, elimBound_2 e x r ∈ existsSurjectiveMapRingHom E.L E.y₀ G → elimBound_2 e x (arithmeticAction β r) ∈ existsSurjectiveMapRingHom E.L E.y₀ G' := fun r w =>
    d.le ⟨_, w, by rw [arithmeticActionEqElimBound, arithmeticActionEqEval]⟩
  have m' : E.IntegralIdentityLogCondition G' (elimBound_2 e x (arithmeticAction β r)) := ⟨(o r w).1, c, (o r w).2⟩
  refine ⟨G', m', by rw [k, ← (submoduleSubmoduleIdentity m').2, ← d, arithmeticActionIdentity_20 j, (submoduleSubmoduleIdentity m).2], z.trans ?_⟩
  rw [← (idealEqSubmoduleSubmodule h m').2, ← (submoduleSubmoduleIdentity m').2]
  exact (arithmeticActionIdentity_20 i _).ge.trans (lieSubset fun _ ⟨r, w, k⟩ => k ▸ o r w)
include a
theorem closedInProof_9 (z : SiegelModularVarieties.F.ClosedImpl D.X 𝓕 Z) (w : SiegelModularVarieties.F.ClosedImpl D'.X 𝓕' V) : SiegelModularVarieties.F.ClosedImpl E.X 𝓖 (powBoundCastInjective e Z V) := by
  obtain ⟨c, d⟩ := closedIffMvPolynomial.1 ((a.cl Z).1 z).1
  obtain ⟨c', d'⟩ := closedIffMvPolynomial.1 ((a'.cl V).1 w).1
  refine (b.cl _).2 ⟨closedIffMvPolynomial.2 ⟨fun _ ⟨x, s, y, t, k⟩ => k ▸ (elimBoundIff h x y).2 ⟨c s, c' t⟩, fun p t n => ?_⟩,
    inrBoundIdentity.2 fun γ m _ ⟨x, s, y, t, k⟩ => ?_⟩
  · obtain ⟨x, y, rfl⟩ := uEqElimBound e p
    rcases not_and_or.1 (mt degreeIff.2 n) with n | n
    · obtain ⟨f, f1, f2, f3Impl⟩ := d x ((elimBoundIff h x y).1 t).1 n
      exact ⟨_, inlMembership h v.ch f1, by rwa [elimBoundEqX], fun _ ⟨r, s, _, _, k⟩ => by rw [k, elimBoundEqX]; exact f3Impl r s⟩
    · obtain ⟨f, f1, f2, f3Impl⟩ := d' y ((elimBoundIff h x y).1 t).2 n
      exact ⟨_, inrMembership h v.ch f1, by rwa [elimBoundIdentity], fun _ ⟨_, _, r, s, k⟩ => by rw [k, elimBoundIdentity]; exact f3Impl r s⟩
  · obtain ⟨α, i, β, j, rfl⟩ := (g γ).1 m
    exact ⟨_, a.fderivIdentity z i s, _, a'.fderivIdentity w j t, k ▸ arithmeticActionEqElimBound _ _ _ _⟩

end PureShimura.LinearIndependentEvalCondition
