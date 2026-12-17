import P.IntegralShimuraModels.IntegralAffineCharts.Push

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.addSubgroupToAffine
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData IsLocalRing
open Subring (inclusion)
open IntegralLieConnections (subsemiringDep addSubgroupLam)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : valuationSubringInProof p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.CardSubMembershipCondition v M R} {δ' : W.CardSubMembershipCondition v M' R'} {a : EtaleCoordinates v C s M} {b : EtaleCoordinates v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem isUnitEqResidue (tendstoGtCompletion : AddSubmonoidProjCondition) (P : W.PrimeSubgroupEquivEtaleLamToData N v) (h : SrcCompatAevalIffTgtData a δ ι) : ∃ x y E, a.subringInProof_3 x y E :=
  let ⟨_, y, t⟩ := δ.pt; let ⟨x, _, E, u⟩ := on tendstoGtCompletion P h t; ⟨x, y, E, u⟩
theorem finrankBound_12 (A : W.FinFiniteDimensionalAlgebraicData H N) (h : SrcCompatAevalIffTgtData a δ ι) {x} (t : a.subringInProof_3 x y E) : ∃ k ∈ ChevalleyGroups.G H ⊤ (⊤ : Subring ℂ), E = k * W.E₀ := by
  obtain ⟨u, rfl⟩ := (h.on _ _ _).1 t
  exact ((A.fr δ.j y _ (Pt.finrankBound u δ.mulMemToSubmodule.le)).2.1 _ (IntegralLieConnections.subsemiringDep_20 δ.iso (comapIffValuation_3 v (x.comp ι)))).2
theorem transitionMapImpl (A : W.FinFiniteDimensionalAlgebraicData H N) (P : W.PrimeSubgroupEquivEtaleLamToData N v) (primeCoprimeIffNotDvd : StdHomogeneousCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) (elimBound_3 : EtaleCoordinatesOverCondition) (h : SrcCompatAevalIffTgtData a δ ι) : ∃ c ∈ W.etaleCoordinates_2 v 3, ∃ j : c.R ≃+* a.R,
    ∀ M' (δ' : W.CardSubMembershipCondition v M' R) b ι' (e : a.R →+* EtaleCoordinates.R b), SrcCompatAevalIffTgtData b δ' ι' → δ'.subringInProof_5 δ (.id R) → e.comp ι = ι' → ReadCondition b c (e.comp j.toRingHom) := by
  obtain ⟨δ₃, ⟨e, g, u⟩, -, k⟩ := (primeCoprimeIffNotDvd _ _ _ _ W _ H _ A p v P M R δ).1
  obtain ⟨c, j, h₃⟩ := isAdicCompleteInProof _ _ _ _ W _ H _ A p v P 3 R δ₃ _ ι h.cp
  refine ⟨c, zModIff h₃, j.symm, ?_⟩
  rintro M' δ' b _ η h' ⟨e', g', u'⟩ rfl
  refine statement_eq_proof_type A P elimBound_3 h' h₃ (specCommRingCat_9 := .id R) ⟨e.trans e', g.trans g', fun r => (u r).trans (u' _)⟩ (fun x y t => (k _ y).2 fun r => ?_)
    (RingHom.ext fun r => congrArg η (j.symm_apply_apply _))
  exact (congrArg (fun z => W.subringInProof_10 y r (x z : ℂ)) (u' r)).mpr (t ⟨r.1, _⟩)

theorem coeffEqConstantCoeff (tendstoGtCompletion : AddSubmonoidProjCondition) (isRegularPos : SubmoduleConditionIdealCondition) (pt : SubmoduleCondition_6) (commuteIff : SubmoduleMatrixSubringCondition) (primeCoprimeIffNotDvd : StdHomogeneousCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) (elimBound_3 : EtaleCoordinatesOverCondition) : MvPolynomialAlgebraicNumbers := by
  intro D C s K W l H N A p hp v P 𝒢 _
  have T := primeCoprimeIffNotDvd _ _ _ _ W _ H _ A p v P
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro a ⟨R, _, δ, ι, h⟩ x
    exact (((T 3 R δ).2.1 (x.comp ι)).1 rfl).imp fun _ => existsSubring_17 h
  · rintro M a ⟨R, _, δ, ι, h⟩
    haveI := δ.grImpl.2.2
    exact ⟨(RingEquiv.ofBijective _ ((tendstoGtCompletion p _ R _ hp.out δ.grImpl).2 _ ι h.cp).2.2.1).symm.toMulEquiv.isDomain _, isUnitEqResidue tendstoGtCompletion P h⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    obtain ⟨c, m, j, k⟩ := transitionMapImpl A P primeCoprimeIffNotDvd isAdicCompleteInProof elimBound_3 h
    exact ⟨δ.mulMemToSubmodule.idealMembership_2.1.2.imp fun M' e => ⟨e, δ.isRelPrimeBind.coprime_dvd_left ⟨3, e.trans (mul_comm _ _)⟩⟩, c, m, j,
      k M δ a ι (.id _) h ⟨rfl, rfl, fun _ => rfl⟩ rfl⟩
  · rintro σ σ' M y₀ subtypeInProof_4 u₀ f e m₀ a ⟨R, _, δ, ι, h⟩
    obtain ⟨δ', smImpl, k'⟩ := (T M R δ).2.2.1 σ _ _ _ (supportEqUpdate f e) m₀
    obtain ⟨b, j', h'⟩ := isAdicCompleteInProof _ _ _ _ W _ H _ A p v P M R δ' _ ι h.cp
    obtain ⟨c, m, j, k⟩ := transitionMapImpl A P primeCoprimeIffNotDvd isAdicCompleteInProof elimBound_3 h'
    exact ⟨b, zModIff h', j'.symm, ⟨c, m, j, k M δ' b _ (.id _) h' ⟨rfl, rfl, fun _ => rfl⟩ rfl,
      k M δ a ι j'.symm.toRingHom h smImpl (RingHom.ext fun r => j'.symm_apply_apply _)⟩, fun x y E y' u t m c => existsSubring_17 h'
        (k' _ _ y y' u (relativeInequalityAt h t) (fun r => (e _).trans (congrArg (fun z => σ (x z)) (j'.symm_apply_apply _))) m c)⟩
  · rintro M M' a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ x y E x' y' E' t t'
    obtain ⟨k, m, rfl⟩ := finrankBound_12 A h t
    obtain ⟨k', m', rfl⟩ := finrankBound_12 A h' t'
    obtain ⟨g, u, e⟩ := emptyMembership m
    exact ⟨_, mul_mem m' u, by rw [← Matrix.mul_assoc, mul_assoc, mul_eq_one_comm.1 e, mul_one]⟩
  · rintro σ σ' f e a ⟨R, _, δ, ι, h⟩ b ⟨R', _, δ', ι', h'⟩ d α β x x₁ y y' u u₁ E E₁ E' E₁' k hk t t₁ m m₁ prodEqZero r r₁ w
    have c : ∀ {T : Type} [CommRing T] (g : FlipCondition s.N T) (z : T →+* v.V), g.map (comapIffValuation_3 v (σ'.comp z)) = (g.map (comapIffValuation_3 v z)).map σ :=
      fun g z => Matrix.ext fun _ _ => e _
    rw [((h.on _ _ _).1 t).2, ((h'.on _ _ _).1 t₁).2] at w
    rw [((h.on _ _ _).1 r).2, ((h'.on _ _ _).1 r₁).2, RingHom.comp_assoc ι, RingHom.comp_assoc ι', c, c]
    exact (commuteIff _ _ _ _ W _ H _ A δ.j δ'.j σ d α β y y' u u₁ (aevalEqU A.fin.1 hp.out.ne_zero P.pr.2.2.1 P.pr.2.2.2 (supportEqUpdate f e)) hk m m₁ prodEqZero).2.2.2 _ _ k
      (δ.mulMemToSubmodule.le.trans (relativeInequalityAt h t).le) (δ'.mulMemToSubmodule.le.trans (relativeInequalityAt h' t₁).le) w
  · rintro M a ⟨R, _, δ, ι, h⟩ c ⟨R', _, δ', ι', h'⟩ η g x y E o t
    have pMemIdeal : ∀ x y, (∃ E, c.subringInProof_3 x y E) → δ.PointOfChartSpecialization ((x.comp η).comp ι) y := fun x y ⟨E, u⟩ => by
      obtain ⟨_, _, -, w, -⟩ := o.2.2.2 x y E u
      exact relativeInequalityAt h (adjoinIff y ▸ w)
    obtain ⟨x₀, y₀, E₀, t₀⟩ := isUnitEqResidue tendstoGtCompletion P h'
    obtain ⟨σ, supportEqUpdate, e⟩ := (isRegularPos p v.V _ R' _ hp.out v.lt P.pr.2.2.1 δ'.grImpl (x.comp ι')).2 _ ι' x₀ x h'.cp
    have k : ∀ (S : Subring W.F) (μ : S →+* c.R) (b : S) (q : AlgebraicNumbersImpl), b.1 = algebraMap _ _ q → W.Pt y₀ ((comapIffValuation_3 v x₀).comp μ) →
        (x (μ b) : ℂ) = σ q := fun S μ b q hb u => (e _ (isAlgebraicInProof_18 hb μ)).trans (congrArg σ ((u b).toPIdentity (hb ▸ A.algebraMapMemSubring u.zModIff q)))
    have t := relativeInequalityAt h t
    obtain ⟨y₁, famZMod_33, u, mk, cg⟩ := (δ.mulMemToSubmodule.distIdentity_6 σ).1 fun q m => (k _ ((η.comp ι).comp δ.lam) ⟨_, m⟩ q rfl (pMemIdeal _ _ ⟨_, t₀⟩)).symm.trans
      ((t ⟨_, m⟩).toPIdentity (A.algebraMapMemSubring t.zModIff q))
    have pt := fun j => (pt _ _ _ _ W _ H _ A j).2.2 v.V M
    obtain ⟨y', t'⟩ := (pt _ _ ((comapIffValuation_3 v (x.comp ι')).comp δ'.lam) δ'.mulMemToSubmodule).1 fun b q hb =>
      have := (δ'.mulMemToSubmodule.distIdentity_6 σ).2 (.inr supportEqUpdate) _ b.2 _ _ _ q mk cg (hb ▸ A.algebraMapMemSubring (C.wf _ _ _ _ mk).1 q)
      (k _ (ι'.comp δ'.lam) b q hb (relativeInequalityAt h' t₀)).trans (this.toPIdentity (hb ▸ A.algebraMapMemSubring this.1 q))
    exact existsSubring_17 h' (((pt _ _ _ δ'.mulMemToSubmodule).2 _ _ t').2 (((pt _ _ _ δ.mulMemToSubmodule).2 _ _ (pMemIdeal x y' (existsSubring_17 h' t'))).1 t))

end PureShimura.IntegralAffineCharts.addSubgroupToAffine
