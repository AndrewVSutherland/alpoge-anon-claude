import P.MixedShimuraVarieties.MixedShimuraData.SubgroupZModSpanIdentityDerivation
import P.MixedShimuraVarieties.LieAlgebraLifts.StarIdentity
import P.MixedShimuraVarieties.LieAlgebraLifts.ResBox
import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv

set_option autoImplicit false
noncomputable section
namespace MixedShimura.N
open Matrix Complex Filter Topology PureShimura PureShimura.N PureShimura.N.AddEqOfEqSubTransposePowTheory PureShimura.AdelicGaloisAction.RangeIsAlgClosedCondition SubmoduleFinAttributeCandData
open SiegelModularVarieties (Pt IdealIndRenameBindData pNeEval)
open SiegelModularVarieties.CountImpl (ofRealIdentity_5)
open PureShimura.N.EventuallyNhdsIffBallGermTheory (subalgebraInProof_41 mvPolynomialEqAeval)

section
variable {D D' E : Dt} {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : AdelicGaloisAction.SubgroupZModCondition_2 e) {a : FlipCondition D.n ℂ} {b : FlipCondition D'.n ℂ}
theorem submonoidGt_3 {X : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {a : X → FlipCondition D.n ℂ} {b : X → FlipCondition D'.n ℂ} (u : submonoidInProof_3 𝓡 a) (v : submonoidInProof_3 𝓡 b) :
    submonoidInProof_3 𝓡 fun x => bkImpl ℂ e (a x, b x) := fun i j => by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> obtain ⟨j | j, rfl⟩ := e.surjective j <;> simp only [fromBlocksIdentity_9]
  exacts [u i j, zero_mem _, zero_mem _, v i j]
theorem elimBound_6 {α : Type} {x : MatrixMvPolynomialCondition D.n α} {x' : MatrixMvPolynomialCondition D'.n α} {P : α → Prop} (u : ∀ i, P (x i)) (v : ∀ i, P (x' i)) (i : Fin E.n) :
    P (elimBound_2 e x x' i) := by
  obtain ⟨i | i, rfl⟩ := e.surjective i <;> rw [elimBoundEqElim]
  exacts [u i, v i]
include h
theorem mapMulMkMulMk (u : IsUnitCondition D a) (v : IsUnitCondition D' b) : IsUnitCondition E (bkImpl ℂ e (a, b)) := ⟨by rw [detIdentity_19]; exact u.1.mul v.1, fun z => by
  obtain ⟨x, x', rfl⟩ := uEqElimBound e z
  rw [elimBoundIdentity_3, elimBoundIdentity_6 h, elimBoundIdentity_6 h, ← map_mul, ← map_mul, Prod.mk_mul_mk, Prod.mk_mul_mk, u.2, v.2]⟩
theorem elimBound_8 {x y x' y'} (u : ComapIdentitySubmoduleCondition D a x y) (v : ComapIdentitySubmoduleCondition D' b x' y') : ComapIdentitySubmoduleCondition E (bkImpl ℂ e (a, b)) (elimBound_2 e x x') (elimBound_2 e y y') :=
  ⟨(elimBoundIff h _ _).2 ⟨u.1, v.1⟩, by rw [elimBoundIdentity_16 h, comapIdentityEqElimBound, comapIdentityEqElimBound, elimBoundIdentity_3, elimBoundIdentity_4, elimBoundIdentity_3, u.2, v.2]⟩
end

variable {g r K : ℕ} {B : SubmoduleFinAttributeCandData g} {α α' κ κ' : Type}
def elimInrSumIdentity : Pt (g + r) →ₗ[ℂ] Pt g := ⟨⟨OptimalSubvarieties.rankLeMinpoly, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def elimInr_21 {G : ℕ} : Pt G →ₗ[ℂ] OptimalSubvarieties.AlgebraicNumbersCondition G → ℂ := ⟨⟨OptimalSubvarieties.padicIntIffValuation, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def sumIdentity_86 {V : Type} [AddCommGroup V] [Module ℂ V] (A : V →ₗ[ℂ] κ → ℂ) (A' : V →ₗ[ℂ] κ' → ℂ) : V →ₗ[ℂ] κ ⊕ κ' → ℂ :=
  ⟨⟨fun x => Sum.elim (A x) (A' x), fun x y => funext (Sum.rec (congrFun (A.map_add x y)) (congrFun (A'.map_add x y)))⟩,
    fun c x => funext (Sum.rec (congrFun (A.map_smul c x)) (congrFun (A'.map_smul c x)))⟩
theorem filterMembership {x : B.P r} (h : x ∈ B.X r) : B.filterInProof_4 x ∈ B.E.X := (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.1 h.1.2, h.2⟩

structure contDiffOnInProof_3 (Θ : B.P r → α → ℂ) (X : (Fin K → ℂ) → B.P r) (Λ : (Fin K → ℂ) →ₗ[ℂ] Pt (g + r)) (z₀ : MatrixMvPolynomialCondition B.E.n ℝ)
    (G : (Fin K → ℂ) → FlipCondition B.E.n ℂ) (Z : (Fin K → ℂ) →ₗ[ℂ] MatrixMvPolynomialCondition B.E.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (addSubgroupLam : (Fin K → ℂ) → Prop)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : z₀ ∈ B.E.X
  fst : ∀ ζ, (X ζ).1 = Λ ζ
  int : (∀ ζ, SubringMatrixCondition_6 ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ MvPolynomialSubgroupCondition_17 Z ∧ MvPolynomialSubgroupCondition_17 A
  pm : ∀ (σ : Type) ζ, ElimSubmonoidCondition (subalgebraInProof_41 σ) ζ → submonoidInProof_3 (subalgebraInProof_41 σ) (fun x => G (ζ x)) ∧ divisorsImageImage (subalgebraInProof_41 σ) fun x => addSubgroupLam (ζ x)
  aut : ∀ ζ, IsUnitCondition B.E (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = B.E.e2 (Z s) * G ζ ∧ (addSubgroupLam ζ → addSubgroupLam (ζ + s))
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • comapIdentity (B.filterInProof_4 (X ζ))‖ ≤ c ∧ addSubgroupLam ζ
  constantCoeffEqAlgebraMap : ∀ ζ : ℂ → Fin K → ℂ, AnalyticAt ℂ ζ 0 → ζ 0 ∈ 𝔉 → AnalyticAt ℂ (fun s => contDiffAtEqFderiv (X (ζ s))) 0 ∧ ∀ᶠ s in 𝓝 0,
    X (ζ s) ∈ B.X r ∧ ComapIdentitySubmoduleCondition B.E (G (ζ s)) z₀ (B.filterInProof_4 (X (ζ s))) ∧ IdealIndRenameBindData (F (ofRealIdentity_5 (ζ s))) (Θ (X (ζ s))) ∧
      (addSubgroupLam (ζ s) → X (ζ s) = X (ζ 0) → ζ s = ζ 0)
  analyticAtGtPolynomial : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉), ElimSubmonoidCondition (subalgebraInProof_14 q) F
def MatrixSuccCondition (Θ : B.P r → α → ℂ) (𝔊 : Set (B.P r)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ X Λ z₀ G Z A addSubgroupLam 𝔉 c F,
  contDiffOnInProof_3 (K := K) (κ := κ) Θ X Λ z₀ G Z A addSubgroupLam 𝔉 c F ∧ 𝔊 ⊆ X '' 𝔉

theorem closureInProof_3 {K' : ℕ} (e : Fin K' → Fin K) {𝔉 : Set (Fin K → ℂ)} {setInProof_7 : Set (Fin K' → ℂ)} {F : (Fin K' → ℂ) → α → ℂ}
    (h : ∀ q ∈ closure (ofRealIdentity_5 '' setInProof_7), ElimSubmonoidCondition (subalgebraInProof_14 q) F) (s : ∀ ζ ∈ 𝔉, ζ ∘ e ∈ setInProof_7) : ∀ q ∈ closure (ofRealIdentity_5 '' 𝔉),
      ElimSubmonoidCondition (subalgebraInProof_14 q) fun q => F (q ∘ e) := fun q hq i => by
  have a : ∀ q, AnalyticAt ℂ (fun q : Fin K → ℂ => q ∘ e) q := fun q => subalgebraIffAnalyticAt.1 fun j => subalgebraIffAnalyticAt.2 analyticAt_id (e j)
  exact AnalyticAt.comp (g := fun q => F q i) (h _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (a q).continuousAt) hq
    (Set.forall_mem_image.2 fun ζ m => ⟨_, s ζ m, rfl⟩)) i) (a q)

theorem algebraicIndependentAlgebraic (auImpl : N.SubfieldCountableCondition) (fixedFieldMemIcc : N.NumberFieldSubmoduleCondition) {θ : Pt (g + r) → α → ℂ} {θ' : MatrixMvPolynomialCondition B.D.n ℝ → α' → ℂ} {𝔊 matrixInProof_963} (h : coreInProof_2 θ 𝔊) (h' : commuteInProof θ' matrixInProof_963)
    {c₁ : ℝ} (hc : 0 < c₁) : MatrixSuccCondition (intermediateFieldIdentity θ θ') {x : B.P r | x.1 ∈ 𝔊 ∧ x.2 ∈ matrixInProof_963 ∧ OptimalSubvarieties.MorGtSubmoduleCondition c₁ x.1} := by
  obtain ⟨K, κ, _, Λ, A, c₀, 𝔉, c, F, h, s⟩ := h
  obtain ⟨K', κ', _, x₀, G, Z, A', setInProof_7, c', F', h', s'⟩ := h'
  obtain ⟨n, ν⟩ := isUnitIffEval B.singleIdentity_6
  obtain ⟨C, hC⟩ := ν.valuationLePow c₁ hc
  obtain ⟨τ₀, t₀, -⟩ := B.singleIdentity_6.2.2.2.2.1.2.2 (EventuallyNhdsIffBallGermTheory.y0Impl (D := B.DsImpl))
  obtain ⟨b, b0Impl, b1Impl, b2Impl, b3Impl, b4Impl⟩ : ∃ b : ℝ, 0 ≤ b ∧ c ≤ b ∧ c' ≤ b ∧ C ≤ b ∧ ‖c₀‖ ≤ b :=
    ⟨max (max 0 c) (max (max c' C) ‖c₀‖), by simp, by simp, by simp, by simp, by simp⟩
  let f : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.castAdd K')
  let f' : (Fin (K + K') → ℂ) →ₗ[ℂ] _ := LinearMap.funLeft ℂ ℂ (Fin.natAdd K)
  refine ⟨K + K', κ ⊕ κ', inferInstance, fun ζ => (Λ (f ζ), mvPolynomialEqAeval (G (f' ζ)) x₀), Λ ∘ₗ f, elimBound_2 B.e (B.π τ₀) x₀,
    fun ζ => bkImpl ℂ B.e (B.DsImpl.e2 (n (elimInrSumIdentity (Λ (f ζ)) - τ₀)), G (f' ζ)), toFunElimBound ℂ B.e ∘ₗ (n ∘ₗ elimInrSumIdentity ∘ₗ Λ ∘ₗ f).prod (Z ∘ₗ f'),
    sumIdentity_86 (A ∘ₗ f) (A' ∘ₗ f'), fun ζ => A (f ζ) = c₀, {ζ | f ζ ∈ 𝔉 ∧ f' ζ ∈ setInProof_7 ∧ OptimalSubvarieties.MorGtSubmoduleCondition c₁ (Λ (f ζ))}, b,
    fun q i => F (q ∘ Fin.castAdd K') i.1 * F' (q ∘ Fin.natAdd K) i.2, ⟨(elimBoundIff B.prodIdentity_2 _ _).2 ⟨ν.mem _ t₀, h'.mem⟩, fun _ => rfl,
      ⟨fun ζ z => h.int.1 _ fun _ => z _, fun ζ z => elimBound_6 (P := (· ∈ (⊥ : Subring ℂ))) (ν.int _ ((h.subIsSymm _).submatrix _)
        fun _ _ => h.int.1 _ (fun _ => z _) _ _) (h'.int.1 _ fun _ => z _), fun ζ z => Sum.rec (h.int.2 _ fun _ => z _)
          (h'.int.2 _ fun _ => z _)⟩, fun σ ζ p => ⟨submonoidGt_3 (ElimSubmonoidCondition.e2 ?_) (h'.pm _ _ _ fun _ => p _), κ, inferInstance,
      fun x k => A (f (ζ x)) k - c₀ k, fun k => sub_mem (piApplyEqSumUnivProdIdentityGt p (A ∘ₗ f) k) (ElimSubmonoidCondition.const c₀ k), fun x => by
        simp only [sub_eq_zero, funext_iff]⟩, fun ζ => mapMulMkMulMk B.prodIdentity_2 ((auImpl _).1 _ (ν.nil _)) (h'.aut _), fun ζ t e => ?_,
      fun ζ m => ?_, fun ζ a m => ?_, fun q m i => mul_mem (closureInProof_3 _ h.analyticAtGtPolynomial (fun _ m => m.1) q m i.1)
        (closureInProof_3 _ h'.analyticAtGtPolynomial (fun _ m => m.2.1) q m i.2)⟩, fun x ⟨m, m', m''⟩ => ?_⟩
  · simp only [map_sub]
    exact fun k => sub_mem (piApplyEqSumUnivProdIdentityGt p (n ∘ₗ elimInrSumIdentity ∘ₗ Λ ∘ₗ f) k) (ElimSubmonoidCondition.const (n τ₀) k)
  · have e1 : A (f t) = 0 := funext fun k => congrFun e (.inl k)
    refine ⟨?_, fun u => by simp only [map_add, e1, add_zero]; exact u⟩
    change _ = B.E.e2 (elimBound_2 B.e (n (elimInrSumIdentity (Λ (f t)))) (Z (f' t))) * _
    rw [elimBoundIdentity_7 B.prodIdentity_2, ← map_mul, Prod.mk_mul_mk, ← ν.add, ← h'.add _ _ (funext fun k => congrFun e (.inr k)), map_add, map_add,
      map_add, map_add, add_comm (elimInrSumIdentity _), add_sub_assoc]
  · obtain ⟨u1, primrecGtUnpair⟩ := h.box _ m.1
    obtain ⟨v1, v2, v3, -⟩ := h'.box _ m.2.1
    refine ⟨Fin.addCases (fun j => ⟨(primrecGtUnpair j).1, (primrecGtUnpair j).2.trans b1Impl⟩) fun j => ⟨(v1 j).1, (v1 j).2.trans b2Impl⟩, Sum.rec
      (fun k => ((congrArg norm (congrFun u1 k)).trans_le (norm_le_pi_norm c₀ k)).trans b4Impl) fun k => (v2 k).trans b2Impl, ?_, u1⟩
    change ‖elimBound_2 B.e (n (elimInrSumIdentity (Λ (f ζ)))) (Z (f' ζ)) + (2 * I) • comapIdentity (elimBound_2 B.e _ _)‖ ≤ b
    rw [comapIdentityEqElimBound, elimBoundIdentity_13, elimBoundIdentity_8]
    exact (pi_norm_le_iff_of_nonneg b0Impl).2 (elimBound_6 (P := (‖·‖ ≤ b)) (fun i => (norm_le_pi_norm _ i).trans ((hC _ m.2.2.2.1).trans b3Impl))
      fun i => (norm_le_pi_norm _ i).trans (v3.trans b2Impl))
  · have p := subalgebraIffAnalyticAt.2 a
    have p1 := piApplyEqSumUnivProdIdentityGt p (elimInr_21 ∘ₗ Λ ∘ₗ f)
    obtain ⟨d1, d2⟩ := EventuallyNhdsIffBallGermTheory.constantCoeffEqAlgebraMap auImpl h'.mem fixedFieldMemIcc (h'.pm _ _ _ (piApplyEqSumUnivProdIdentityGt p f')) (fun _ => h'.aut _) (h'.box _ m.2.1).2.2.2
    refine ⟨subalgebraIffAnalyticAt.1 (Sum.rec p1 (subalgebraIffAnalyticAt.2 d1)), ?_⟩
    filter_upwards [d2, (subalgebraIffAnalyticAt.1 (piApplyEqSumUnivProdIdentityGt p f')).continuousAt.eventually (h'.loc _ m.2.1), eventually_all.2 fun i =>
      Metric.tendsto_nhds.1 (AnalyticAt.continuousAt (p1 i)) _ (show 0 < c₁ * c₁ / (g + 1) by positivity)] with t d3 mulLePow valuationIdentity_8
    have valueEqZero_18 : OptimalSubvarieties.rankLeMinpoly (Λ (f (ζ t))) ∈ pNeEval g := ⟨(h.subIsSymm _).submatrix _, SiegelModularVarieties.CountImpl.posDefInProof_11 (mul_pos hc hc) (subIffLeExp hc m.2.2.2.1)
      ((h.subIsSymm _).submatrix _) fun i j => (dist_eq_norm _ _).symm.trans_lt (valuationIdentity_8 (_, _))⟩
    obtain ⟨u, u0, u1⟩ := h.par (f (ζ t))
    obtain ⟨v, v0, v1⟩ := mulLePow.2 _ d3
    refine ⟨⟨⟨h.subIsSymm _, valueEqZero_18⟩, d3.1⟩, elimBound_8 B.prodIdentity_2 (ν.tr _ t₀ _ valueEqZero_18) d3, ⟨u * v, mul_ne_zero u0 v0, funext fun i => ?_⟩, fun k e =>
      funext (Fin.addCases (congrFun (h.inj k (h.box _ m.1).1 (congrArg Prod.fst e))) (congrFun (mulLePow.1 ?_)))⟩
    · rw [intermediateFieldIdentity, u1, v1]
      exact mul_mul_mul_comm _ _ _ _
    · rw [← show mvPolynomialEqAeval _ _ = mvPolynomialEqAeval _ _ from congrArg Prod.snd e]
      exact d3
  · obtain ⟨ζ, z, e⟩ := s m
    obtain ⟨ζ', z', e'⟩ := s' m'
    have e1 : f (Fin.addCases ζ ζ') = ζ := funext fun j => by simp [f]
    have e2 : f' (Fin.addCases ζ ζ') = ζ' := funext fun j => by simp [f']
    exact ⟨Fin.addCases ζ ζ', ⟨e1.symm ▸ z, e2.symm ▸ z', by rwa [e1, e]⟩, by simp only [e1, e2]; exact Prod.ext e e'⟩
end MixedShimura.N
