import P.MixedShimuraVarieties.MixedCaseAssembly.InfinitePlace
import P.MixedShimuraVarieties.MixedLieSubalgebras.SubgroupMembership

set_option autoImplicit false
noncomputable section
namespace MixedShimura.J
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.N.AddEqOfEqSubTransposePowTheory PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData MixedShimura.N Metric MvPolynomial
open SiegelModularVarieties (Pt IdealIndRenameBindData MvPolynomialMetricCondition)
open OptimalSubvarieties (boundedDegreeMembership elimBoxEq)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (mvPolynomialEqAeval wittVectorIdentity)
variable {g r M : ℕ} {B : SubmoduleFinAttributeCandData g} {α α' β : Type}

def b1Impl (T : Pt (g + g + (r + r))) : Pt (g + r) := T.submatrix (elimBoxEq g r g r ∘ .inl) (elimBoxEq g r g r ∘ .inl)
def b2Impl (T : Pt (g + g + (r + r))) : Pt (g + r) := T.submatrix (elimBoxEq g r g r ∘ .inr) (elimBoxEq g r g r ∘ .inr)
theorem sIdentity_50 (s T : Pt (g + r)) : b1Impl (boundedDegreeMembership s T) = s := by ext i j; simp [boundedDegreeMembership, b1Impl]
theorem tIdentity_15 (s T : Pt (g + r)) : b2Impl (boundedDegreeMembership s T) = T := by ext i j; simp [boundedDegreeMembership, b2Impl]
def toFunMapAdd_44 : (Pt (g + r) × Pt (g + r)) →ₗ[ℂ] Pt (g + g + (r + r)) where
  toFun p := boundedDegreeMembership p.1 p.2
  map_add' p q := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (elimBoxEq g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g r g r).surjective j <;> simp [boundedDegreeMembership]
  map_smul' c p := by
    ext i j
    obtain ⟨i | i, rfl⟩ := (elimBoxEq g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g r g r).surjective j <;> simp [boundedDegreeMembership]
open Classical in
def artinLSeries_22 (θ : Pt (g + r) → α → ℂ) (T : Pt (g + g + (r + r))) (o : Option (α × α)) : ℂ :=
  o.elim (if T = boundedDegreeMembership (b1Impl T) (b2Impl T) then 0 else 1) fun i => θ (b1Impl T) i.1 * θ (b2Impl T) i.2
theorem linearMapFunLeftMem {θ : Pt (g + r) → α → ℂ} {𝔊 matrixInProof_963} (h : coreInProof_2 θ 𝔊) (h' : coreInProof_2 θ matrixInProof_963) : coreInProof_2 (artinLSeries_22 θ) {T | ∃ s ∈ 𝔊, ∃ p ∈ matrixInProof_963, T = boundedDegreeMembership s p} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, Λ', A', tagInProof_10, setInProof_7, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, toFunMapAdd_44 ∘ₗ (Λ ∘ₗ f).prod (Λ' ∘ₗ f'), sumIdentity_86 (A ∘ₗ f) (A' ∘ₗ f'), Sum.elim c₀ tagInProof_10,
    {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ setInProof_7}, max c c', fun q o => o.elim 0 fun i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨⟨fun ζ z i j => ?_, fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun ζ => (IsSymm.fromBlocks (h.subIsSymm _) transpose_zero (h'.subIsSymm _)).submatrix _, fun ζ u ζ' v e => ?_, fun ζ m => ?_, fun ζ => ?_,
      fun q m o => o.rec (zero_mem _) fun i => mul_mem (closureInProof_3 _ h.analyticAtGtPolynomial (fun _ m => m.1) q m i.1) (closureInProof_3 _ h'.analyticAtGtPolynomial (fun _ m => m.2) q m i.2)⟩,
    ?_⟩
  · have u := h.int.1 (f ζ) fun _ => z _
    have v := h'.int.1 (f' ζ) fun _ => z _
    change boundedDegreeMembership (Λ (f ζ)) (Λ' (f' ζ)) i j ∈ _
    obtain ⟨i | i, rfl⟩ := (elimBoxEq g r g r).surjective i <;> obtain ⟨j | j, rfl⟩ := (elimBoxEq g r g r).surjective j <;>
      simp only [boundedDegreeMembership, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    exacts [u i j, zero_mem _, zero_mem _, v i j]
  · obtain ⟨e1, e2⟩ := sIdentity_15 e
    exact funext (Fin.addCases (congrFun (h.inj (funext fun k => congrFun u (.inl k)) (funext fun k => congrFun v (.inl k)) e1))
      (congrFun (h'.inj (funext fun k => congrFun u (.inr k)) (funext fun k => congrFun v (.inr k)) e2)))
  · obtain ⟨u1, primrecGtUnpair⟩ := h.box _ m.1
    obtain ⟨v1, v2⟩ := h'.box _ m.2
    exact ⟨funext (Sum.rec (congrFun u1) (congrFun v1)), Fin.addCases (fun j => ⟨(primrecGtUnpair j).1, (primrecGtUnpair j).2.trans (le_max_left _ _)⟩)
      fun j => ⟨(v2 j).1, (v2 j).2.trans (le_max_right _ _)⟩⟩
  · obtain ⟨u, u0, u1⟩ := h.par (f ζ)
    obtain ⟨v, v0, v1⟩ := h'.par (f' ζ)
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun o => ?_⟩
    change artinLSeries_22 θ (boundedDegreeMembership (Λ (f ζ)) (Λ' (f' ζ))) o = _
    rw [artinLSeries_22, sIdentity_50, tIdentity_15, if_pos rfl, u1, v1]
    exact o.rec (mul_zero _).symm fun i => mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, congrArg₂ boundedDegreeMembership (congrArg Λ e1) (congrArg Λ' e2)⟩
section
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (q : AdelicGaloisAction.SubgroupZModCondition_2 e)
include q
theorem commuteInProof_46 {a b x y x' y'} (u : ComapIdentitySubmoduleCondition E (bkImpl ℂ e (a, b)) (elimBound_2 e x x') (elimBound_2 e y y')) : ComapIdentitySubmoduleCondition D a x y ∧ ComapIdentitySubmoduleCondition D' b x' y' := by
  have v := u.2
  rw [elimBoundIdentity_16 q, comapIdentityEqElimBound, comapIdentityEqElimBound, elimBoundIdentity_3, elimBoundIdentity_4, elimBoundIdentity_3, elimBoundIff_2] at v
  exact ⟨⟨((elimBoundIff q _ _).1 u.1).1, v.1⟩, ((elimBoundIff q _ _).1 u.1).2, v.2⟩
theorem commuteEqElimBound (auImpl : N.SubfieldCountableCondition) {θ : MatrixMvPolynomialCondition D.n ℝ → α → ℂ} {θ' : MatrixMvPolynomialCondition D'.n ℝ → α' → ℂ} {𝔊 matrixInProof_963} (h : commuteInProof θ 𝔊) (h' : commuteInProof θ' matrixInProof_963) :
    commuteInProof (AdelicGaloisAction.intermediateFieldIdentity e θ θ') {y | ∃ a ∈ 𝔊, ∃ b ∈ matrixInProof_963, y = elimBound_2 e a b} := by
  obtain ⟨K, κ, _, x₀, G, Z, A, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₁, G', Z', A', setInProof_7, c', F', h', s'⟩ := h'
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  obtain ⟨b, b0Impl, b1Impl, b2Impl⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b := ⟨max 0 (max c c'), by simp, by simp, by simp⟩
  have m0 := (elimBoundIff q _ _).2 ⟨h.mem, h'.mem⟩
  have t := fun ζ m ζ' m' => elimBound_8 q (h.box ζ m).2.2.2 (h'.box ζ' m').2.2.2
  have valuationLtOne_3 := fun ζ m ζ' m' => wittVectorIdentity auImpl m0 (mapMulMkMulMk q (h.aut _) (h'.aut _)) (t ζ m ζ' m')
  refine ⟨K + K', κ ⊕ κ', inferInstance, elimBound_2 e x₀ x₁, fun ζ => bkImpl ℂ e (G (f ζ), G' (f' ζ)), toFunElimBound ℂ e ∘ₗ (Z ∘ₗ f).prod (Z' ∘ₗ f'),
    sumIdentity_86 (A ∘ₗ f) (A' ∘ₗ f'), {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ setInProof_7}, b, fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2,
    ⟨m0, ⟨fun ζ z => elimBound_6 (P := (· ∈ (⊥ : Subring ℂ))) (h.int.1 _ fun _ => z _) (h'.int.1 _ fun _ => z _),
      fun ζ z => Sum.rec (h.int.2 _ fun _ => z _) (h'.int.2 _ fun _ => z _)⟩,
      fun _ _ ζ p => submonoidGt_3 (h.pm _ _ _ fun _ => p _) (h'.pm _ _ _ fun _ => p _), fun ζ => mapMulMkMulMk q (h.aut _) (h'.aut _),
      fun ζ t e => ?_, fun ζ m => ?_, fun p m => ?_, fun q m i => mul_mem (closureInProof_3 _ h.analyticAtGtPolynomial (fun _ m => m.1) q m i.1)
        (closureInProof_3 _ h'.analyticAtGtPolynomial (fun _ m => m.2) q m i.2)⟩, ?_⟩
  · change _ = E.e2 (elimBound_2 _ (Z (f t)) (Z' (f' t))) * _
    rw [elimBoundIdentity_7 q, ← map_mul, Prod.mk_mul_mk, ← h.add _ _ (funext fun k => congrFun e (.inl k)),
      ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add]
  · obtain ⟨u1, primrecGtUnpair, wittVector, -⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2
    rw [valuationLtOne_3 _ m.1 _ m.2]
    refine ⟨Fin.addCases (fun j => ⟨(u1 j).1, (u1 j).2.trans b1Impl⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans b2Impl⟩,
      Sum.rec (fun k => (primrecGtUnpair k).trans b1Impl) fun k => (v2 k).trans b2Impl, ?_, t _ m.1 _ m.2⟩
    change ‖elimBound_2 e (Z (f ζ)) (Z' (f' ζ)) + (2 * I) • comapIdentity (elimBound_2 e _ _)‖ ≤ b
    rw [comapIdentityEqElimBound, elimBoundIdentity_13, elimBoundIdentity_8]
    exact (pi_norm_le_iff_of_nonneg b0Impl).2 (elimBound_6 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans (wittVector.trans b1Impl))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans b2Impl))
  · rw [valuationLtOne_3 _ m.1 _ m.2]
    filter_upwards [f.continuous_of_finiteDimensional.continuousAt.eventually (h.loc _ m.1),
      f'.continuous_of_finiteDimensional.continuousAt.eventually (h'.loc _ m.2)] with ζ u v
    refine ⟨fun w => funext (Fin.addCases (congrFun (u.1 (commuteInProof_46 q w).1)) (congrFun (v.1 (commuteInProof_46 q w).2))), fun y w => ?_⟩
    obtain ⟨y, y', rfl⟩ := uEqElimBound e y
    obtain ⟨u, u0, u1⟩ := u.2 _ (commuteInProof_46 q w).1
    obtain ⟨v, v0, v1⟩ := v.2 _ (commuteInProof_46 q w).2
    refine ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩
    rw [AdelicGaloisAction.intermediateFieldIdentity, elimBoundEqX, elimBoundIdentity, u1, v1]
    exact mul_mul_mul_comm _ _ _ _
  · rintro _ ⟨p, m, p', m', rfl⟩
    obtain ⟨ζ, z, rfl⟩ := s m
    obtain ⟨ζ', z', rfl⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z'⟩, by simp only [e1, e2]; exact valuationLtOne_3 _ z _ z'⟩
end

def MvPolynomialTotalDegreeCondition (Θ : B.P r → α → ℂ) (β : Type) (δ : ℕ) (ε : ℝ) (𝔊 : Set (B.P r)) : Prop := ∃ C : ℝ, ∀ (N : ℕ) (F : Finset (B.P r))
  (l : B.P r → B.L r) (f : β → MvPolynomial α ℂ), 1 ≤ N → (∀ k, ∃ e ≤ δ, (f k).IsHomogeneous e) →
    (∀ p ∈ F, p ∈ 𝔊 ∧ IntegralIdentityLogCondition (l p) p ∧ TotalDegreeCondition (l p) N ∧ ∀ k, eval (Θ p) (f k) = 0) → C * (N : ℝ) ^ ε < F.card →
    ∃ p ∈ F, ∃ p' ∈ F, p ∈ submoduleSubmodule (l p') p' ∧ ∃ x : ℂ → B.P r, MetricBallCondition x ∧ x 0 = p ∧ (∀ t ∈ ball (0 : ℂ) 1, ∀ k, eval (Θ (x t)) (f k) = 0) ∧
      ∀ k, SubSubmoduleCondition k p → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ submoduleSubmodule k p) → MvPolynomialMetricCondition (1 + minpolyIdentity (k ⊓ l p') p) fun t => contDiffAtEqFderiv (x t)
variable {Θ : B.P r → α → ℂ} {δ : ℕ} {ε c : ℝ}
theorem MvPolynomialTotalDegreeCondition.valuationIdentity_6 {n : Type} [Finite n] {𝔊 : n → Set (B.P r)} (h : ∀ i, MvPolynomialTotalDegreeCondition Θ β δ ε (𝔊 i)) {matrixInProof_963 : Set (B.P r)}
    (hc : ∀ p ∈ matrixInProof_963, ∃ i, p ∈ 𝔊 i) : MvPolynomialTotalDegreeCondition Θ β δ ε matrixInProof_963 := by
  have := Fintype.ofFinite n
  choose C hC using h
  refine ⟨∑ i, C i, fun N F l f n1 hf hF hc' => ?_⟩
  obtain ⟨i, F', u, v, w⟩ := OptimalSubvarieties.N.logPos_2 C (fun i p => p ∈ 𝔊 i) (fun p m => hc p (hF p m).1) hc'
  obtain ⟨p, m, p', m', k⟩ := hC i N F' l f n1 hf (fun p m => ⟨v p m, (hF p (u m)).2⟩) w
  exact ⟨p, u m, p', u m', k⟩
def mvPowerSeries (PP : Finset (memPts B.D.n)) (c : ℝ) (p : B.P r) : Prop := OptimalSubvarieties.MorGtSubmoduleCondition c p.1 ∧ ∃ P ∈ PP, B.D.KillingFormToSubmoduleCondition P c p.2
variable {B₂ : SubmoduleFinAttributeCandData (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
def jjImpl (s p : B.P r) : B₂.P (r + r) := (boundedDegreeMembership s.1 p.1, AdelicGaloisAction.degreeOfEqMinpoly e s.2 p.2)
variable {e} [Fintype α] [Fintype β] (a : SubmoduleFrameSubalgebraEmbGraphData) (b : LieCanonicalHeightsAddBoundGraphData) (l1 : LieMinpolyIdentityCondition) (l2Impl : MinpolyIdentityIsOpenCondition) (hc : 0 < c) (hε : 0 < ε)
include hc hε
theorem toSubtypeValuationIdentity (ltMinMin : MemPtsSubgroupZModCondition) (cn : BaseMvPolynomialCondition) {θ : MatrixMvPolynomialCondition B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    MvPolynomialTotalDegreeCondition (r := r) (intermediateFieldIdentity (OptimalSubvarieties.co M) θ) β δ ε {p | mvPowerSeries PP c p} := by
  choose c' F u v w using fun P => ltMinMin g r B P c hc
  have := fun P => (v P).to_subtype
  exact MvPolynomialTotalDegreeCondition.valuationIdentity_6 (fun i : Σ P : PP, F P => show MvPolynomialTotalDegreeCondition _ _ _ _ {p | KillingFormToSubmoduleCondition i.2.1.1 i.2.1.2 (c' i.1) p} from
    cn g r B M δ α β θ 𝒯 _ _ _ ε hM h3 hθ (u _) hε) fun p ⟨m, P, k, m'⟩ => let ⟨q, s, t⟩ := w P p m m'; ⟨⟨⟨P, k⟩, q, s⟩, t⟩
include a b l1 l2Impl
theorem filterMembership_4 {𝔊} (h : MatrixSuccCondition Θ 𝔊) (P : memPts B.E.n) : MvPolynomialTotalDegreeCondition Θ β δ ε {p ∈ 𝔊 | OptimalSubvarieties.MorGtSubmoduleCondition c p.1 ∧ B.E.KillingFormToSubmoduleCondition P c (B.filterInProof_4 p)} := by
  obtain ⟨C₁, e, c1, hd⟩ := existsFilter_5 (r := r) a b P hc
  obtain ⟨m, hm⟩ : ∃ m, ∀ U (T : SiegelModularVarieties.Pt (g + r)), OptimalSubvarieties.bMemV U T < m ∧ OptimalSubvarieties.rNeDistBound U T < m := ⟨_ + _ + 1, fun U T =>
    ⟨Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_self_add), Nat.lt_succ_of_le ((Submodule.finrank_le _).trans le_add_self)⟩⟩
  obtain ⟨C, hC⟩ := NormedAddCommGroupNormedSpace_2.valuationIdentity_6 (fun i : Fin m × Fin m => logLeFinrank (β := β) (δ := δ) a b h
    hc (show 0 < ε / (e + 2 : ℕ) by positivity) (i.1, i.2)) (matrixInProof_963 := {q | q.1 ∈ 𝔊}) fun q h => ⟨(⟨_, (hm _ _).1⟩, ⟨_, (hm _ _).2⟩), h, rfl⟩
  refine ⟨C * C₁ ^ (ε / (e + 2 : ℕ)), fun N F l f n1 hf hF hcard => ?_⟩
  obtain ⟨_, hp, p', hp', Y, v, q, x, d, r1, r2, addBound, rfl, zMod_4, hboundaryEq, hideal, baseInProof_2⟩ := hC ⟨f, hf⟩ (C₁ * N ^ (e + 2)) F l
    (one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ (Nat.one_le_cast.2 n1))) (fun p m =>
      let ⟨u1, primrecGtUnpair, wittVector, u4⟩ := hF p m
      ⟨u1.1, u4, u1.2.1, primrecGtUnpair, hd N _ p n1 u1.2.1 u1.2.2 primrecGtUnpair wittVector⟩) (by
      rwa [Real.mul_rpow (by linarith) (by positivity), ← Real.rpow_natCast N, ← Real.rpow_mul N.cast_nonneg,
        mul_div_cancel₀ _ (by positivity), ← mul_assoc])
  obtain ⟨t1, t2⟩ := minpolyIdentityGt a b l1 l2Impl r1 r2 addBound zMod_4 hboundaryEq hideal fun t m => (baseInProof_2 t m).2
  exact ⟨_, hp, p', hp', ((((l1 g r B).2 _ _).1 (hF p' hp').2.1).2 _).2 (((((l1 g r B).2 _ _).1 r2).2 _).1 t1), x, addBound, rfl,
    fun t m => (baseInProof_2 t m).1, t2⟩
theorem chartSubgroupEq (ltMinMin : MemPtsSubgroupZModCondition) (conjInProof_23 : SubgroupZModMemPtsCondition_2) (q : AdelicGaloisAction.SubgroupZModCondition_2 e) {θ : MatrixMvPolynomialCondition B.D.n ℝ → α → ℂ} {𝒯} (hM : 0 < M) (h3 : 3 ∣ M) (hθ : B.D.Base M θ 𝒯) (PP) :
    MvPolynomialTotalDegreeCondition (intermediateFieldIdentity (artinLSeries_22 (OptimalSubvarieties.co M)) (AdelicGaloisAction.intermediateFieldIdentity e θ θ)) β δ ε {z | ∃ s p : B.P r, mvPowerSeries PP c s ∧ mvPowerSeries PP c p ∧ z = jjImpl e s p} := by
  obtain ⟨n, _, 𝔊, g1, g2⟩ := insertLeSpan (g := g) (r := r) a.G.chartImpl a.G.prodLeNorm hM hc
  choose n' i' matrixInProof_963 continuousLinearMapInProof subgroupInProof_2 using commuteMembership b.aut b.fixedFieldMemIcc hM b.slice b.valuationLePow b.hsRange h3 hθ
  choose 𝒞 s1 s2 using fun P => b.existsSubmoduleDual B.D P c hc
  choose Q c' q1Impl q2Impl using fun P P' => conjInProof_23 _ _ _ e q P P' c hc
  choose c₂ F u v w using fun P P' => ltMinMin _ (r + r) B₂ (Q P P') _ (lt_min hc (q1Impl P P'))
  have := fun P => (s1 P).to_subtype
  have := fun P P' => (v P P').to_subtype
  refine MvPolynomialTotalDegreeCondition.valuationIdentity_6 (fun i : (n × n) × Σ P : PP × PP, ((Σ a : 𝒞 P.1, n' a) × Σ a : 𝒞 P.2, n' a) × F P.1 P.2 =>
    filterMembership_4 a b l1 l2Impl (u i.2.1.1 i.2.1.2) hε (algebraicIndependentAlgebraic b.aut b.fixedFieldMemIcc (linearMapFunLeftMem (g1 i.1.1) (g1 i.1.2))
      (commuteEqElimBound q b.aut (continuousLinearMapInProof _ i.2.2.1.1.2) (continuousLinearMapInProof _ i.2.2.1.2.2)) hc) i.2.2.2.1.1) ?_
  rintro _ ⟨s, p, ⟨m, P, k, t⟩, ⟨m', P', k', t'⟩, rfl⟩
  obtain ⟨⟨i, u1⟩, i₂, primrecGtUnpair⟩ := And.intro (g2 _ m) (g2 _ m')
  obtain ⟨⟨d, wittVector, u4⟩, d', hNLeT_2, hSupportEqSumLeCardNsmul⟩ := And.intro (s2 P _ t) (s2 P' _ t')
  obtain ⟨⟨j, hAddEqProd⟩, j', hIsUnitEqFrame⟩ := And.intro (subgroupInProof_2 d _ u4) (subgroupInProof_2 d' _ hSupportEqSumLeCardNsmul)
  have m₂ := ((a.l.lieCondition g r g r).1 _ _).2.1 c m m'
  obtain ⟨y, χ, y'⟩ := q2Impl P P' _ _ t t'
  have c0 := lt_min hc (q1Impl P P')
  obtain ⟨o, oneMemPow, powBoundInProof⟩ := w P P' (jjImpl e s p) ⟨m₂.1, (a.G.f.submoduleCondition_5 _).2.1 _ _ _ c0 (min_le_left _ _) m₂.2.1, m₂.2.2⟩
    ⟨y, χ, (a.G.f.conjInProof_19 _ Unit _ _ χ (q1Impl P P') y').1 _ c0 (min_le_right _ _)⟩
  exact ⟨((i, i₂), ⟨(⟨P, k⟩, ⟨P', k'⟩), (⟨⟨d, wittVector⟩, j⟩, ⟨⟨d', hNLeT_2⟩, j'⟩), ⟨o, oneMemPow⟩⟩), ⟨⟨_, u1, _, primrecGtUnpair, rfl⟩, ⟨_, hAddEqProd, _, hIsUnitEqFrame, rfl⟩, m₂⟩, powBoundInProof.1, powBoundInProof.2.2⟩
end MixedShimura.J
