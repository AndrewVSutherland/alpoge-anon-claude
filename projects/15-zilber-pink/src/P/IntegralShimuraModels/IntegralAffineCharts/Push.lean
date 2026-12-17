import P.IntegralShimuraModels.IntegralAffineCharts.UY
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft
import P.IntegralShimuraModels.IntegralAffineCharts.SumGt

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.addSubgroupToAffine
open Matrix MvPolynomial NumberField PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData IsLocalRing
open Subring (inclusion)
open IntegralLieConnections (subsemiringDep addSubgroupLam)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {W : DetIdentityAlgAlgebraicNumbersToData D C s K} {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} {p : ℕ} [hp : Fact p.Prime] {v : valuationSubringInProof p}
  {M M' d : ℕ} {R R' : Type} [CommRing R] [CommRing R'] {δ : W.CardSubMembershipCondition v M R} {δ' : W.CardSubMembershipCondition v M' R'} {a : EtaleCoordinates v C s M} {b : EtaleCoordinates v C s M'}
  {ι : R →+* a.R} {ι' : R' →+* b.R} {y : MatrixMvPolynomialCondition D.n ℝ} {α : FlipCondition D.n ℚ} {j : Fin W.n} {i : Fin (C.r 3)} {E : Matrix (Fin s.N) (Fin D.n) ℂ}

theorem zModIff (h : SrcCompatAevalIffTgtData a δ ι) : a ∈ W.etaleCoordinates_2 v M := ⟨R, _, δ, ι, h⟩
theorem relativeInequalityAt (h : SrcCompatAevalIffTgtData a δ ι) {x} (t : a.subringInProof_3 x y E) : δ.PointOfChartSpecialization (x.comp ι) y := ((h.on _ _ _).1 t).1
theorem existsSubring_17 (h : SrcCompatAevalIffTgtData a δ ι) {x : a.R →+* v.V} (t : δ.PointOfChartSpecialization (x.comp ι) y) : ∃ E, a.subringInProof_3 x y E := ⟨_, (h.on _ _ _).2 ⟨t, rfl⟩⟩
theorem lift (tendstoGtCompletion : AddSubmonoidProjCondition) (h : SrcCompatAevalIffTgtData a δ ι) {T : Type} [CommRing T] (c : subgroupEquiv_3 p T) (f : R →+* T) : ∃! f' : a.R →+* T, f'.comp ι = f :=
  ((tendstoGtCompletion p _ R _ hp.out δ.grImpl).2 _ ι h.cp).2.2.2.2.1 T f c
theorem submoduleEqM (tendstoGtCompletion : AddSubmonoidProjCondition) (h : SrcCompatAevalIffTgtData a δ ι) {T : Type} [CommRing T] (c : subgroupEquiv_3 p T) {f f' : a.R →+* T} (e : f.comp ι = f'.comp ι) : f = f' :=
  (lift tendstoGtCompletion h c _).unique e rfl
theorem on (tendstoGtCompletion : AddSubmonoidProjCondition) (P : W.PrimeSubgroupEquivEtaleLamToData N v) (h : SrcCompatAevalIffTgtData a δ ι) {x₀} (t : δ.PointOfChartSpecialization x₀ y) : ∃ x, x.comp ι = x₀ ∧ ∃ E, a.subringInProof_3 x y E := by
  obtain ⟨x, rfl, -⟩ := lift tendstoGtCompletion h P.pr.2.2.1 x₀
  exact ⟨x, rfl, existsSubring_17 h t⟩
omit hp in
def push (δ : W.CardSubMembershipCondition v M R) (η : R →+* R') (grImpl : submoduleCompletion p (η ∘ δ.φ ∘ (W.P δ.j).t)) (x : R' →+* v.V) (t : δ.PointOfChartSpecialization (x.comp η) y) : W.CardSubMembershipCondition v M R' :=
  ⟨δ.j, δ.S, δ.mulMemToSubmodule, δ.isRelPrimeBind, η.comp δ.lam, δ.g.map η, grImpl, IntegralLieConnections.subsemiringDep_20 δ.iso η, x, y, t⟩
omit hp in
theorem sLeT_3 {O} {S T : Subring W.F} (o : W.submoduleInProof_28 O M i S) (z : W.toSubringIff (W.Z O i) ≤ T) (l : S ≤ W.toSubringIff T) : S ≤ T := by
  obtain ⟨-, -, k, -, mvPolynomialInProof, condInrFilterGt, op⟩ := o
  obtain ⟨n, u⟩ := op 1 (one_mem _)
  have := mulEqOne_34 (z (IsIntegral.of_pow n.succ_pos (mul_one (k ^ (n + 1)) ▸ u)))
    (isIntegralSBoundLe (sup_le l ((le_sup_left.trans (sBound_4.trans z)).trans sBound_4)) condInrFilterGt)
  exact fun a m => (op a m).elim fun _ u => aMemT_2 mvPolynomialInProof this (z u)
omit hp in
theorem sLeSubring_2 {S : Subring W.F} {ε : S →+* v.V} (t : W.Pt y (comapIffValuation_3 v ε)) : S ≤ W.subringInProof_34 y v.V.toSubring := fun a m =>
  (subringIff_4 t.zModIff).2 ⟨_, (ε _).2, t ⟨a, m⟩⟩
omit hp in
theorem vEqZero (residueEqZero_2 : EtaleValuationSubringCondition) {𝒢} (ok : W.IsAlgClosedSubringCondition_2 N 𝒢) (ε : W.S j →+* v.V) : ∃ (R : Type) (_ : CommRing R) (φ : W.S j →+* R) (g : FlipCondition s.N R)
    (x : R →+* v.V), φ.Etale ∧ subsemiringDep (W.P j) W.𝒬 φ g ∧ x.comp φ = ε := by
  haveI := isAlgClosedResidueField v.V
  obtain ⟨a, -, φ, g, z, h, e⟩ := ok.2.2 j _ ((residue v.V).comp ε)
  obtain ⟨x, u, -⟩ := (residueEqZero_2 _ _ φ h.etaleLam.1).1 v.V ε z e
  exact ⟨_, _, φ, g, x, h.etaleLam.1, h.etaleLam.2, u.1⟩
theorem isRelPrimeBind (P : W.PrimeSubgroupEquivEtaleLamToData N v) (c : M.Coprime p) : PrimesPminLogPminData (3 * M) ∧ (3 * M).Coprime p :=
  ⟨⟨Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => hp.out.ne_one (by simpa [e] using c)), dvd_mul_right _ _⟩,
    .mul_left ((hp.out.coprime_iff_not_dvd.2 fun u => P.pr.2.1 (u.mul_right N)).symm) c⟩
variable (A : W.FinFiniteDimensionalAlgebraicData H N)
include A
omit hp
theorem subringBound_13 (m : y ∈ D.X) {O} : coeffEqSupport W.F O ≤ W.subringInProof_34 y O := powLeAdd_2 fun c u => (subringIff_4 m).2 ⟨_, u, A.algebraMapMemSubring m c⟩
theorem toSubringLeSubring (c : HasDerivAtCondition v C i y) : W.toSubringIff (W.Z v.V.toSubring i) ≤ W.subringInProof_34 y v.V.toSubring := fun a m =>
  have e := polynomialIdentityEqResidue_2 c.1 ⟨a, ((A.reg y c.1 i).1 c.2.1).2 (sBoundIsIntegralLe (supLeSupRightIsFormLe le_top) m)⟩
  (subringIff_4 c.1).2 ⟨_, e.int (fun _ u => (subringIff_4 c.1).1 (sBound_2 (subringBound_13 A c.1) (fun l => (subringIff_4 c.1).2 ⟨_, c.2.2.1 l, A.subringInProof_66 c.1 c.2.1 l⟩) u)) m, e⟩
theorem etaleInProof_6 (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (δ : W.CardSubMembershipCondition v M R) : δ.φ.Etale := ((mvPolynomialEval_4 _ _ _ (A.etaleLam δ.j).1).2.2.2.1 R δ.φ).1.1 δ.grImpl.1
theorem lamEtale (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (δ : W.CardSubMembershipCondition v M R) : δ.lam.Etale :=
  ((mvPolynomialEval_4 _ _ _ (((mvPolynomialEval_4 _ _ _ (A.etaleLam δ.j).1).2.2.2.1 _ _).1.2 δ.mulMemToSubmodule.etaleLam)).2.2.2.1 R δ.lam).1.1 δ.grImpl.1
theorem toPIdentitySubringEq {ε : W.S j →+* ℂ} (t : W.Pt y ε) {l} {c : W.S j} (e : c.1 = W.f (W.i j) l) : ε c = C.θ 3 y l / C.θ 3 y (W.i j) :=
  (t c).toPIdentity (e ▸ A.subringInProof_66 t.zModIff (A.intermediateFieldNeZero_5 t.zModIff t.le) l)
theorem aMemT_4 (T : Subring (W.S j)) (k : ∀ a, ⟨_, A.setoidBoundLeRflMem a⟩ ∈ T) (f : ∀ l, ⟨_, A.setoidBoundLeRflMem_2 l⟩ ∈ T)
    (u : ∀ a ∈ T, ∀ b, a * b = 1 → a = N ∨ a = ⟨_, A.evalBoundValuationSubringMem j⟩ → b ∈ T) (a : W.S j) : a ∈ T := by
  have k' : ∀ a, W.κ a ∈ T.map (W.S j).subtype := fun a => ⟨_, k a, rfl⟩
  have f' : ∀ l, W.f (W.i j) l ∈ T.map (W.S j).subtype := fun l => ⟨_, f l, rfl⟩
  obtain ⟨c, m, e⟩ := evalBoundInProof_2 k' f' (W.U j)
  obtain rfl : c = ⟨_, A.evalBoundValuationSubringMem j⟩ := Subtype.ext e
  obtain ⟨c, m, e⟩ := A.setoidBound.2 ⟨⟨k', f'⟩, ⟨⟨_, (A.setoidBound.1 le_rfl).2.1⟩, u N (natCast_mem _ _) _
    (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne'))) (.inl rfl), rfl⟩, ⟨_, (A.setoidBound.1 le_rfl).2.2⟩,
    u _ m _ (Subtype.ext (mul_inv_cancel₀ (A.gen j).2.1)) (.inr rfl), rfl⟩ a.2
  exact Subtype.ext e ▸ m
variable (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include P
theorem mulLeCast (c : 𝓞 K) : ∃ z : ℤ, ∀ y (w : v.V), W.subringInProof_10 y (W.κ c) w → (p : v.V) ∣ w - z := by
  by_cases m : ((c : K) : ℂ) ∈ v.V
  · obtain ⟨z, u⟩ := P.pr.2.2.2 _ (c : K).2 m
    exact ⟨z, fun y w e => ⟨⟨_, u⟩, Subtype.ext ((congrArg (· - (z : ℂ)) (e.toPIdentity (A.lamBound_11 e.1 c))).trans
      (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 P.pr.1.ne_zero)).symm)⟩⟩
  · exact ⟨0, fun y w e => (m (e.toPIdentity (A.lamBound_11 e.1 c) ▸ w.2)).elim⟩
include hp
theorem mk (tendstoGtCompletion : AddSubmonoidProjCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) (δ : W.CardSubMembershipCondition v M R) : ∃ a ι, SrcCompatAevalIffTgtData a δ ι := by
  obtain ⟨Q, _, ι, c⟩ := (tendstoGtCompletion p _ R _ hp.out δ.grImpl).1
  obtain ⟨a, e, h⟩ := isAdicCompleteInProof _ _ _ _ W _ H _ A p v P M R δ Q ι c
  exact ⟨a, _, h⟩
theorem overIdentity_2 (tendstoGtCompletion : AddSubmonoidProjCondition) (elimBound_3 : EtaleCoordinatesOverCondition) (h : SrcCompatAevalIffTgtData a δ ι) (h' : SrcCompatAevalIffTgtData b δ' ι') {specCommRingCat_9} (m : δ.EncPrimrecCondition δ' α specCommRingCat_9) {x : a.R →+* v.V} {x' : b.R →+* v.V}
    (e : (x.comp ι).comp specCommRingCat_9 = x'.comp ι') : ∃ η c, x.comp η = x' ∧ Over a b η c α := by
  obtain ⟨⟨η, u, -⟩, k⟩ := elimBound_3 _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' specCommRingCat_9 h'
  obtain ⟨c, o⟩ := (k η u).1 α m
  exact ⟨η, c, submoduleEqM tendstoGtCompletion h' P.pr.2.2.1 (by rw [RingHom.comp_assoc, u]; exact e), o⟩
theorem statement_eq_proof_type (elimBound_3 : EtaleCoordinatesOverCondition) (h : SrcCompatAevalIffTgtData a δ ι) (h' : SrcCompatAevalIffTgtData b δ' ι') {specCommRingCat_9} (m : δ.subringInProof_5 δ' specCommRingCat_9) (k : ∀ x y, δ.PointOfChartSpecialization x y → δ'.PointOfChartSpecialization (x.comp specCommRingCat_9) y)
    {η : b.R →+* a.R} (e : η.comp ι' = ι.comp specCommRingCat_9) : ReadCondition a b η :=
  ((elimBound_3 _ _ _ _ W _ H _ A p v P M R δ a ι h M' R' δ' b ι' specCommRingCat_9 h').2 η e).2 m k

end PureShimura.IntegralAffineCharts.addSubgroupToAffine
