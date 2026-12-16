import P.MixedShimuraVarieties.JacobiForms.IsSaturated
import P.MixedShimuraVarieties.JacobiForms.ToCMulVecLin
import P.MixedShimuraVarieties.LieAlgebraLifts.MkMulMkReindexAlgEquiv
import P.MixedShimuraVarieties.MixedSiegelBounds.ToColsToBlocksFromBlocks

set_option autoImplicit false
noncomputable section
namespace MixedShimura.C2Impl
open Matrix Complex PureShimura PureShimura.L MixedShimura.S MixedShimura.L MixedShimura.EqTsubOfAddEqFromColsZeroTheory SubmoduleFinAttributeCandData OptimalSubvarieties.LT.ReindexApplyFromBlocksTheory
open AdelicGaloisAction.RangeIsAlgClosedCondition (elimBound_2 elimBoundIdentity_8 elimBoundIdentity_13 elimBoundIdentity_5 elimBoundIff_2 elimBoundEqZero elimBoundIdentity_3)
open SiegelModularVarieties (Pt matrixSymplecticGroup)
open OptimalSubvarieties (analyticAtIdentity coeffMembership LowLieCondition rootMultiplicityEqD boundedDegreeMembership)
open OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3 (addIdentity_98 subIdentity_20 matrixSmulApplyEq iffMatrixOneApply lowIff_2 aIdentity_17)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem xMemW {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem mulVecIff {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ OptimalSubvarieties.submoduleInProof_88 ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := submoduleIff_3 (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => xMemW (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => xMemW (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (xMemW (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (xMemW (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : Datum n} {μ₀ μ ν : MatrixMvPolynomialCondition n ℂ} {B : SubmoduleFinAttributeCandData g} {𝔲 : OptimalSubvarieties.Sub r} (e : RankMatrixCondition D μ₀ r B 𝔲)
  {P : Matrix (Fin B.DsImpl.n) (Fin n) ℚ} {E₂ : Dt} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def subringInProof_35 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] matrixSymplecticGroup ((g + g) + (r + r)) ℚ where
  toFun x := rootMultiplicityEqD (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [addIdentity_98, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [matrixSmulApplyEq, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def subalgebraInProof_37 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] MatrixMvPolynomialCondition E₂.n ℚ where
  toFun x := elimBound_2 e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [elimBoundIdentity_8, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [elimBoundIdentity_13, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev b2Impl (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem lieDefMulIdentityEq_2 (x y : Fin n ⊕ Fin n → ℚ) : subringInProof_35 e (b2Impl D x y) = ⁅subringInProof_35 e x, subringInProof_35 e y⁆ :=
  (congrArg₂ rootMultiplicityEqD ((e.colIdentity _).2.2 _) ((e.colIdentity _).2.2 _)).trans (by rw [← subIdentity_20, ← mulIdentity_100, ← mulIdentity_100]; rfl)

variable (a : SubmoduleFrameSubalgebraEmbGraphData)
include a
theorem existsProjectiveExistsDualEqOne_2 : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ hermitianDomain D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = analyticAtIdentity (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, k1Impl, k2Impl⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← castHomIdentity_2, mulVec_smul, mul_smul, show I • mvPolynomialInProof_5 ℂ e.α *ᵥ μ = _ from k1Impl.symm]
    exact funext fun i => by simp [φ, comapIdentity]
  · rw [← piEqSumUnivMapSumEq_2, map_smul, show (2 * I) • ofRealIdentity e.ρ μ = _ from k2Impl.symm, (a.l.extInProof_9 g r _ k.1).2.2.1, mvPolynomialMatrixEq]
    refine ⟨_, _, congrFun₂ (congrArg₂ analyticAtIdentity ?_ (Matrix.ext fun i j => by simp [φ, OptimalSubvarieties.matrixInProof_12])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem oneLtLog {w d x y z : MatrixMvPolynomialCondition n ℚ} {c : ℚ} (w2Impl : e.α *ᵥ w = 0) (submoduleExpSym : ∃ v S, e.ρ w = analyticAtIdentity (-1) 0 v S) (q : ∃ v S, e.ρ d = analyticAtIdentity c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, submoduleExpSym⟩ := submoduleExpSym
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.extInProof_7 g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = analyticAtIdentity 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = analyticAtIdentity 0 0 (v + t • v) (S + t • (OptimalSubvarieties.bkImpl v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.colIdentity w).2.2, q, submoduleExpSym, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SiegelModularVarieties.SubringIsHomogeneousOneData]) (by simp [SiegelModularVarieties.SubringIsHomogeneousOneData]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, submoduleExpSym, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, mulVecMulVecColIdentityEq, w2Impl, valueEqZero, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show OptimalSubvarieties.bkImpl v₀ 0 = 0 by simp [OptimalSubvarieties.bkImpl], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem subEqA_2 (subIsSymm : OptimalSubvarieties.ThetaGaloisOrbits.IsSymmSubCondition 𝔲) {T : Pt (g + r)} (h : T ∈ OptimalSubvarieties.detEqUniv g r) {A} (u : A ∈ OptimalSubvarieties.detNeAlgebraMap g 𝔲) :
    ∃ Z ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (OptimalSubvarieties.grImpl Z - OptimalSubvarieties.grImpl T).map φ = A := by
  have M := a.l.extInProof_7 g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨z1Impl, z2Impl, powMemAddSubmonoid, finCasesExacts, -⟩ := (a.l.extInProof_8 g r).2.1 _ h.2 (OptimalSubvarieties.morGt T) (OptimalSubvarieties.ssImpl T + mvPolynomialInProof_5 ℂ S)
    (((a.l.extInProof_8 g r).1 T h).2.1.add ((subIsSymm S s).map _))
  generalize OptimalSubvarieties.mvPolynomialEqAeval _ _ _ = Z at z1Impl z2Impl powMemAddSubmonoid finCasesExacts
  replace z2Impl : OptimalSubvarieties.rankLeMinpoly Z = OptimalSubvarieties.rankLeMinpoly T := z2Impl
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (OptimalSubvarieties.grImpl Z - OptimalSubvarieties.grImpl T).map φ = analyticAtIdentity 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.extInProof_9 g r _ z1Impl).2.2.1, (a.l.extInProof_9 g r _ h).2.2.1, z2Impl, powMemAddSubmonoid, finCasesExacts, sub_eq_add_neg (analyticAtIdentity _ _ _ _), ← neg_one_smul ℂ (analyticAtIdentity _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, mvPolynomialMatrixEq, ← mvPolynomialIdentity_39]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨z1Impl, OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem aevalDistinct {T T' Z Z' : Pt (g + r)} (h : boundedDegreeMembership T T' ∈ OptimalSubvarieties.detEqUniv _ _) (h' : boundedDegreeMembership Z Z' ∈ OptimalSubvarieties.detEqUniv _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (OptimalSubvarieties.grImpl (boundedDegreeMembership Z Z') - OptimalSubvarieties.grImpl (boundedDegreeMembership T T')).map φ = rootMultiplicityEqD ((OptimalSubvarieties.grImpl Z - OptimalSubvarieties.grImpl T).map φ) ((OptimalSubvarieties.grImpl Z' - OptimalSubvarieties.grImpl T').map φ) := by
  rw [addIffEq a.l.extInProof_9 _ _ h, addIffEq a.l.extInProof_9 _ _ h', subIdentity_20, surjectiveMapApplyEq _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = coeffMembership (e.ρ x))
include p
theorem linearIndependentIdentity {x y t w : MatrixMvPolynomialCondition n ℚ} {c : ℚ} (w2Impl : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = analyticAtIdentity (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ OptimalSubvarieties.low ℚ g j = c • OptimalSubvarieties.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨k1Impl, k2Impl⟩ := (mvPolynomialIff_8 e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [mvPolynomialEqA, mulVec_sub, sub_eq_zero] at k1Impl k2Impl
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.extInProof_7 g r).2.1 ℚ _ (-c)).1 ⟨(e.colIdentity (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (coeffMembershipEqB a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, k1Impl, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := oneLtLog e a w2Impl.1 w2Impl.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, k2Impl, sub_sub_cancel, sub_self]))
variable (q : AdelicGaloisAction.SubgroupZModCondition_2 (E := E₂) e₂)
include q
theorem subalgebraIdentity_32 (x y : Fin n ⊕ Fin n → ℚ) : subalgebraInProof_37 e P e₂ (b2Impl D x y) = ad E₂.L ℚ (subalgebraInProof_37 e P e₂ x) *ᵥ subalgebraInProof_37 e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, mulIdentity_414 e a p, mulVec_mulVec]
  (congrArg₂ (elimBound_2 e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (elimBoundIdentity_3 _ _ (_, _))).symm
theorem starIdentity {𝔥} {G : CoeffConstantZeroCondition E₂.n} (m : μ ∈ hermitianDomain D μ₀) (m' : ν ∈ hermitianDomain D μ₀) : KeepKeepData B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, LowLieCondition A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, subringInProof_35 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ subalgebraInProof_37 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, k1Impl, k2Impl⟩ := comapIdentityIdentity_21 e a p m
  obtain ⟨l, l1, l2Impl⟩ := comapIdentityIdentity_21 e a p m'
  have b := ((a.l.lieCondition g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : OptimalSubvarieties.grImpl (boundedDegreeMembership (e.σ μ).1 (e.σ ν).1) ∈ OptimalSubvarieties.integralBound 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, subringInProof_35 e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [addIffEq a.l.extInProof_9 _ _ b, k1Impl, l1, ← matrixSmulApplyEq, Submodule.smul_mem_iff _ (by simp)]
    exact OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.trans (forall_congr' fun φ => by rw [surjectiveMapApplyEq _ φ.map_zero, piEqSumUnivMapSumEq_2, piEqSumUnivMapSumEq_2]; rfl)
  have h2 : AdelicGaloisAction.degreeOfEqMinpoly e₂ (B.filterInProof_4 (e.σ μ)) (B.filterInProof_4 (e.σ ν)) ∈ submoduleInProof_2 G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, subalgebraInProof_37 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.comapIdentityIffSubmodule, show comapIdentity (AdelicGaloisAction.degreeOfEqMinpoly e₂ _ _) = elimBound_2 e₂ (comapIdentity _) (comapIdentity _) from elimBoundIdentity_5 _ _ ofReal, k2Impl, l2Impl, ← elimBoundIdentity_13,
      Submodule.smul_mem_iff _ I_ne_zero, toCMemIntegralBound]
    exact forall_congr' fun φ => by rw [show φ ∘ elimBound_2 e₂ _ _ = elimBound_2 e₂ (φ ∘ _) (φ ∘ _) from elimBoundIdentity_5 _ _ φ, castHomIdentity_2, castHomIdentity_2]; rfl
  have x : ∀ z ∈ B.X r, B.filterInProof_4 z ∈ B.E.X := fun z k => (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem ackMembership {G} (m : μ ∈ hermitianDomain D μ₀) (t : submoduleInProof_49 D G) (ne : (ringHomBound D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, IsSaturatedImpl 𝔲 𝔥 ∧ {z | KeepKeepData B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' ringHomBound D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.extInProof_3 (g + g) (r + r)).2.1
  have M := (a.l.lieCondition g r g r).1
  let 𝔨 : SiegelModularVarieties.Lie ((g + g) + (r + r)) := { G.map (subringInProof_35 e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, lieDefMulIdentityEq_2 e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, LowLieCondition A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ hermitianDomain D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, subringInProof_35 e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (comapIdentityIdentity_21 e a p m).1
    have l := (comapIdentityIdentity_21 e a p m').1
    exact (((starIdentity e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.prodIdentity_2.2.1 _ _).2 ⟨B.singleIdentity_6.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, yMemSubmodule⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (subringInProof_35 e)).map (subalgebraInProof_37 e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.2 fun φ =>
      ⟨?_, OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.subIsSymm.2 _).1 (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.subIsSymm.2 _).1 (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [aevalDistinct a h.1 b, d, d']
    exact congrArg₂ rootMultiplicityEqD (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : CoeffConstantZeroCondition n), ∀ y ∈ (⊤ : CoeffConstantZeroCondition n), ad D.L ℚ x *ᵥ y ∈ (⊤ : CoeffConstantZeroCondition n) := fun _ _ _ _ => trivial
    have m' : μ ∈ existsSurjectiveMapRingHom D μ₀ ⊤ := ⟨m, toCMemIntegralBound.2 fun _ => trivial⟩
    have o := subIffColIdentity e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.2 fun φ => by
      obtain ⟨x, -, k⟩ := (OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 h.1.2.2 φ).1
      rw [addIffEq a.l.extInProof_9 _ _ h.1.1, surjectiveMapApplyEq _ φ.map_zero] at k
      exact (iffLieSubalgebraLieSpanLe e s).2 ⟨_, trivial, (aIdentity_17 k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, toRMemSubmodule.2 fun φ => by
      obtain ⟨x, -, k⟩ := toRMemSubmodule.1 h.2.2.2 φ
      exact (mulVecLinIdentity e p).ge ⟨_, trivial, ((elimBoundIff_2 ..).1 (k.trans (elimBoundIdentity_5 _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, mulVecIff.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, x2Impl⟩, powBoundInProof_2⟩, y, ⟨y1Impl, hRLeY⟩, y2⟩ := ((starIdentity e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := existsProjectiveExistsDualEqOne_2 e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := mulVecIff.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (subringInProof_35 e (x - y))).1 (by rw [map_sub, x2Impl]; exact sub_mem powBoundInProof_2 hRLeY)
    have g1 := add_mem (sub_mem x1 y1Impl) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine xMemW (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (linearIndependentIdentity e a p (k μ m) (aIdentity_17 x2Impl).1 ((elimBoundIff_2 ..).1 y2).1 ((lowIff_2 d).1 l).1 rfl rfl rfl) i
    · exact congrFun (linearIndependentIdentity e a p (k μ₁ b) (aIdentity_17 x2Impl).2 ((elimBoundIff_2 ..).1 y2).2 ((lowIff_2 d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (starIdentity e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, mulVecIff.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨mulVecIff.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (xMemW (lieDefMulIdentityEq_2 e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, subalgebraIdentity_32 e a p q x y⟩

theorem pNeNatDegree_2 {𝔥} {G₂ : CoeffConstantZeroCondition E₂.n} (s : IsSaturatedImpl 𝔲 𝔥) (m : μ ∈ hermitianDomain D μ₀) (m' : ν ∈ hermitianDomain D μ₀) (h : KeepKeepData B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, submoduleInProof_49 D G ∧ ringHomBound D μ₀ μ G = {μ' ∈ hermitianDomain D μ₀ | KeepKeepData B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (subringInProof_35 e) ⊓ G₂.comap (subalgebraInProof_37 e P e₂), ⟨fun x u y v => ⟨(xMemW (lieDefMulIdentityEq_2 e x y) (𝔥.lie_mem u.1 v.1) :),
    (xMemW (subalgebraIdentity_32 e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      mulVecIff.trans ((starIdentity e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.subIsSymm.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.extInProof_7 g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (mvPolynomialIff_8 e (R := ℚ)).2 ⟨B.singleIdentity_6.1 (by rw [mvPolynomialEqA, p, z, coeffMembershipEqB a, map_zero]), valueEqZero_759 e (k := 1) (D.low b)⟩
  have k := (comapIdentityIdentity_21 e a p m).1.1
  have l := (comapIdentityIdentity_21 e a p m').1.1
  have o : ∀ T ∈ OptimalSubvarieties.detEqUniv g r, T ∈ OptimalSubvarieties.submoduleSubmodule (OptimalSubvarieties.detNeAlgebraMap g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, z1Impl, φ, z2Impl⟩ := subEqA_2 a e.subIsSymm.1 k c
  obtain ⟨Z', hTopIdentity_15, φ', hInter_65⟩ := subEqA_2 a e.subIsSymm.1 l c
  have s1 := s _ _ h.1 _ z1Impl _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ hTopIdentity_15
  have t1 := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := OptimalSubvarieties.LieSubmoduleSubmoduleCondition_3.toCMemIntegralBound.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [aevalDistinct a h.1.1 s1.1, z2Impl, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [aevalDistinct a h.1.1 s2.1, hInter_65, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (xMemW ((congrArg₂ (elimBound_2 e₂) h0 (mulVec_zero (H e P))).trans elimBoundEqZero) G₂.zero_mem :)⟩,
    t2, (xMemW ((congrArg₂ (elimBound_2 e₂) (mulVec_zero (H e P)) h0).trans elimBoundEqZero) G₂.zero_mem :)⟩

omit e p q in
theorem ackMembership_3 : SubgroupZModSubmoduleCondition_2 := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := coeffMembershipIdentity_5 e a
  ⟨fun _ => ackMembership e a p q m, fun _ _ s _ => pNeNatDegree_2 e a p q s m⟩

end MixedShimura.C2Impl
