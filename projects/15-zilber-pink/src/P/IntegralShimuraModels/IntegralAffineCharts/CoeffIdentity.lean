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
  (A : W.FinFiniteDimensionalAlgebraicData H N) (P : W.PrimeSubgroupEquivEtaleLamToData N v)
include A P

theorem detLog (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (primeCoprimeIffNotDvd : StdHomogeneousCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) (elimBound_3 : EtaleCoordinatesOverCondition) (h : SrcCompatAevalIffTgtData a δ ι) (r : a.R) (n : ¬ (p : a.R) ∣ r) :
    ∃ a' ∈ W.etaleCoordinates_2 v M, ∃ η, IsOpenIsConnectedCondition a a' r η := by
  obtain ⟨r₀, e⟩ := h.cp.2.2.1 r
  have grImpl := submoduleCompletionAlgebraMap mvPolynomialEval_4 δ.grImpl (a := r₀) fun u => n (by simpa using e.add (natDegreeBound ι u))
  set specCommRingCat_9 := algebraMap R (Localization.Away r₀) with e₀
  obtain ⟨x, y, t, -⟩ := (primeCoprimeIffNotDvd _ _ _ _ W _ H _ A p v P M R δ).2.2.2 _ specCommRingCat_9 grImpl 1 fun u =>
    ((Ideal.Quotient.isDomain_iff_prime _).1 grImpl.2.2).ne_top ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_singleton.2 u))
  obtain ⟨a', ι', h'⟩ := mk A P tendstoGtCompletion isAdicCompleteInProof (push δ specCommRingCat_9 grImpl x t)
  obtain ⟨η, e', -⟩ := lift tendstoGtCompletion h a'.tendstoGtCompletion (ι'.comp specCommRingCat_9)
  have c : ∀ q, η (ι q) = ι' (specCommRingCat_9 q) := RingHom.congr_fun e'
  have d := c r₀ ▸ uniformBounds η e
  refine ⟨a', zModIff h', η, statement_eq_proof_type A P elimBound_3 h' h (specCommRingCat_9 := specCommRingCat_9) ⟨rfl, rfl, fun _ => rfl⟩ (fun _ _ t => t) e',
    matrixSubfield a'.tendstoGtCompletion ((IsLocalization.Away.algebraMap_isUnit r₀).map ι') d, fun q => ?_, fun q u => ?_, fun x y E u => ?_, fun T _ f k u => ?_⟩
  · obtain ⟨q₁, e₁⟩ := h'.cp.2.2.1 q
    obtain ⟨k, q₀, e₂⟩ := IsLocalization.Away.surj r₀ q₁
    refine ⟨ι q₀, k, ?_⟩
    convert ((d.trans (sub_dvd_pow_sub_pow _ _ k)).mul_right q).add (e₁.mul_left (ι' (specCommRingCat_9 r₀) ^ k)) using 1
    rw [c, e₀, ← e₂, map_mul, map_pow]; ring
  · obtain ⟨q₀, e₁⟩ := h.cp.2.2.1 q
    simpa using e₁.add (natDegreeBound ι (((mvPolynomialEval_4 _ R _ δ.grImpl.1).2.2.2.1 _ specCommRingCat_9).2 p (algebraMapLocalization_3 r₀) δ.grImpl grImpl q₀ (h'.cp.2.2.2 _
      (by simpa [c] using u.sub (uniformBounds η e₁)))))
  · have := (h.on _ _ _).1 u
    rw [RingHom.comp_assoc, e'] at this
    exact (h'.on _ _ _).2 this
  · have u₀ : IsUnit ((f.comp ι) r₀) := matrixSubfield k u (dvd_sub_comm.1 (uniformBounds f e))
    obtain ⟨f', e₁, hXEqInjectiveMatrix⟩ := lift tendstoGtCompletion h' k (IsLocalization.Away.lift r₀ u₀)
    refine ⟨f', submoduleEqM tendstoGtCompletion h k ?_, fun g u => hXEqInjectiveMatrix g (IsLocalization.ringHom_ext (Submonoid.powers r₀) ?_)⟩
    · rw [RingHom.comp_assoc, e', ← RingHom.comp_assoc, e₁, IsLocalization.Away.lift_comp]
    · rw [IsLocalization.Away.lift_comp, RingHom.comp_assoc, ← e', ← RingHom.comp_assoc, u]
theorem subringIdentity_48 (tendstoGtCompletion : AddSubmonoidProjCondition) (regSubMembership : SubringSubMembershipCondition) (new : SubringCoprimeCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) {φ : W.S j →+* R} {g} (etaleLam : φ.Etale) (is : subsemiringDep (W.P j) W.𝒬 φ g) {x : R →+* v.V}
    (t : W.Pt y (comapIffValuation_3 v (x.comp φ))) : ∃ a ∈ W.etaleCoordinates_2 v 3, ∃ (ψ : R →+* a.R) (x' : a.R →+* v.V), x'.comp ψ = x ∧ (∀ r, ∃ r₀, (p : a.R) ∣ r - ψ r₀) ∧
      (∀ ξ y E, a.subringInProof_3 ξ y E ↔ W.Pt y ((comapIffValuation_3 v (ξ.comp ψ)).comp φ) ∧ E = g.map (comapIffValuation_3 v (ξ.comp ψ)) * W.E j y) ∧
      ∀ b, a.t b = ψ (φ ((W.P j).t b)) ∧ addSubgroupLam (W.P j) (ψ.comp φ) (g.map ψ) (a.d b) (a.A b) := by
  obtain ⟨Q, _, δ, η, x', rfl, eSImpl, eg, c, rfl, t', k⟩ := (new _ _ _ _ W _ H _ A p v P).2.1 3 j _ (regSubMembership _ _ _ _ W _ H _ A p v P j).1 _ y R φ g x
    (isRelPrimeBind P (Nat.coprime_one_left p)).2 t etaleLam is rfl
  have c' : ∀ r : δ.S, δ.lam r = η (φ ⟨r, eSImpl.le r.2⟩) := fun r => (c ⟨r, _⟩).symm
  obtain ⟨a, ι, h⟩ := mk A P tendstoGtCompletion isAdicCompleteInProof δ
  obtain ⟨z, rfl, -⟩ := on tendstoGtCompletion P h t'
  refine ⟨a, zModIff h, ι.comp η, z, rfl, fun r => ?_, fun ξ y E => (h.on ξ y E).trans (and_congr ⟨fun t r => ?_, fun t r => ?_⟩ (by rw [eg]; rfl)),
    fun b => ?_⟩
  · obtain ⟨q, e⟩ := h.cp.2.2.1 r
    obtain ⟨_, m, e'⟩ := k q
    obtain ⟨r₀, rfl⟩ := (sup_le le_rfl fun _ ⟨r, e⟩ => ⟨_, (c' r).symm.trans e⟩ : η.range ⊔ δ.lam.range ≤ η.range) m
    exact ⟨r₀, by simpa using e.add (uniformBounds ι e')⟩
  · exact (congrArg (fun z => W.subringInProof_10 y r (ξ (ι z) : ℂ)) (c r)).mpr (t ⟨r.1, _⟩)
  · exact (congrArg (fun z => W.subringInProof_10 y r (ξ (ι z) : ℂ)) (c' r)).mpr (t ⟨r.1, _⟩)
  · have := h.t b
    rwa [← show η.comp φ = δ.φ from RingHom.ext c, eg] at this
theorem subringMembership (sat : IsAlgClosedIntermediateField) (h : SrcCompatAevalIffTgtData a δ ι) {f} (co : OverSpecOpensData a i f) : ∃ h : (a.R ⧸ Ideal.span {(p : a.R)})ˣ,
    h.1 ∈ Subring.closure (Set.range fun j => Ideal.Quotient.mk _ (f j)) ∧
      (Subring.closure (insert h⁻¹.1 (Set.range fun j => Ideal.Quotient.mk _ (f j)))).subtype.Etale := by
  obtain ⟨s1, -, s3Impl, -⟩ := sat _ _ _ _ W _ H _ A p v P M R δ a ι h
  obtain ⟨F, etaleLam, iooCarrier⟩ := a.etaleLam
  set π := Ideal.Quotient.mk (Ideal.span {(p : a.R)})
  let ψ := π.comp (ι.comp δ.φ)
  let f₀ : _ → W.S δ.j := fun l => ⟨_, A.setoidBoundLeRflMem_2 l⟩
  let κ := W.κ.codRestrict (W.S δ.j) A.setoidBoundLeRflMem
  have r : ∀ l, π (f l) * ψ (f₀ i) = ψ (f₀ l) := fun l => (map_mul π _ _).symm.trans (congrArg π ((s3Impl f₀ fun _ => rfl).2 i f co l))
  have w1Impl := (r (W.i δ.j)).trans ((congrArg ψ (Subtype.ext (div_self (A.valueNeZero_12 _)))).trans (map_one ψ))
  have m : ∀ l, π (f l) ∈ Subring.closure (Set.range fun j => π (f j)) := fun l => Subring.subset_closure ⟨l, rfl⟩
  have toSubmoduleInProof_3 := m (W.i δ.j)
  generalize π (f (W.i δ.j)) = w at w1Impl toSubmoduleInProof_3
  have fl : ∀ l, π (f l) = w * ψ (f₀ l) := fun l => by rw [← r l]; linear_combination (-π (f l)) * w1Impl
  have mulLeCast : ∀ b (T : Subring _), ψ (κ b) ∈ T := fun b T => by
    obtain ⟨z, u⟩ := mulLeCast A P b
    have : (p : a.R) ∣ ι (δ.φ (κ b)) - z := by_contra fun n => by
      obtain ⟨x, y, E, t, k⟩ := s1 _ n
      rw [map_sub, map_intCast] at k
      exact zModMembership v (isUnit_of_dvd_unit (u y _ ((relativeInequalityAt h t).finrankBound δ.mulMemToSubmodule.le (κ b))) k)
    exact ((Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 this)).trans (map_intCast π z)).symm ▸ intCast_mem T z
  obtain ⟨e, sc⟩ := A.submoduleMemSubring δ.j
  let h₀ : W.S δ.j := ⟨_, A.evalBoundValuationSubringMem δ.j⟩
  have mU : w ^ e * ψ h₀ ∈ Subring.closure (Set.range fun j => π (f j)) := by
    rw [show h₀ = eval₂ κ f₀ (W.U δ.j) from Subtype.ext (eval₂_comp_left (W.S δ.j).subtype κ f₀ _).symm, eval₂_comp_left, ← sc]
    exact eval₂_mem (fun _ _ => mulLeCast _ _) fun l => (fl l ▸ m l :)
  obtain ⟨-, n', h'⟩ := (A.setoidBound (j := δ.j)).1 le_rfl
  have n1 : (N : a.R ⧸ _) * ψ ⟨_, n'⟩ = 1 := by
    rw [← map_natCast ψ, ← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 A.fin.2.2.1.ne')))
  have h1 : ψ h₀ * ψ ⟨_, h'⟩ = 1 := by rw [← map_mul, ← map_one ψ]; exact congrArg ψ (Subtype.ext (mul_inv_cancel₀ (A.gen _).2.1))
  have e1 : N * w * (w ^ e * ψ h₀) * ψ (⟨_, n'⟩ * f₀ i ^ (e + 1) * ⟨_, h'⟩) = 1 := by
    have := congrArg (· ^ (e + 1)) w1Impl
    simp only [map_mul, map_pow, one_pow] at this ⊢
    exact Eq.trans (by ring) ((congrArg₂ (· * ·) (congrArg₂ (· * ·) n1 h1) this).trans (by simp))
  refine ⟨Units.mkOfMulEqOne _ _ e1, mul_mem (mul_mem (natCast_mem _ _) toSubmoduleInProof_3) mU, ?_⟩
  have le := Subring.closure_mono (Set.subset_insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j)))
  have lieLeNorm : ∀ c c' b, c * c' = N * w * (w ^ e * ψ h₀) → c' ∈ Subring.closure (Set.range fun j => π (f j)) → c * b = 1 →
      b ∈ Subring.closure (insert (Units.mkOfMulEqOne _ _ e1)⁻¹.1 (Set.range fun j => π (f j))) := fun c c' b u k o => by
    convert mul_mem (le k) (Subring.subset_closure (Set.mem_insert _ _)) using 1
    rw [← u, mul_assoc] at e1
    exact left_inv_eq_right_inv ((mul_comm _ _).trans o) e1
  refine subringClosure_2 (i := map (Int.castRingHom (ZMod p))) (ψ := ψ) (map_surjective _ ZMod.intCast_surjective) (ringHom_ext' (RingHom.ext_int _ _) fun b => ?_)
    (A.etaleLam δ.j).1 etaleLam w1Impl (le toSubmoduleInProof_3) (fun q => Subring.mem_comap.1 (aMemT_4 A _ (fun b => Subring.mem_comap.2 (mulLeCast b _)) (fun l => ?_) (fun c _ b o u => ?_) q)) fun T u u' => Subring.closure_le.2
      (Set.insert_subset (u' _) (Set.range_subset_iff.2 fun l => (fl l).symm ▸ mul_mem u (u' _)))
  · simp only [RingHom.comp_apply, map_X, iooCarrier, eval₂Hom_X', (h.t b).1, ψ]
  · exact Subring.mem_comap.2 (r l ▸ mul_mem (le (m l)) (lieLeNorm w (N * _) _ (by ring) (mul_mem (natCast_mem _ _) mU) w1Impl) :)
  · have o := (map_mul ψ _ _).symm.trans ((congrArg ψ o).trans (map_one ψ))
    rcases u with rfl | rfl
    · exact lieLeNorm _ (w * _) _ (by rw [map_natCast]; ring) (mul_mem toSubmoduleInProof_3 mU) o
    · exact lieLeNorm (ψ h₀) (N * w ^ (e + 1)) _ (by ring) (mul_mem (natCast_mem _ _) (pow_mem toSubmoduleInProof_3 _)) o
omit A P

theorem coeffIdentity_3 (conn : IntegralLieConnections.ClosureIsPreconnectedCondition) (aevalEqPolynomial : SubmoduleAnalyticOnNhdCondition) (mvPolynomialEval_4 : IsNoetherianRingFiniteTypeCondition) (tendstoGtCompletion : AddSubmonoidProjCondition) (residueEqZero_2 : EtaleValuationSubringCondition) (regSubMembership : SubringSubMembershipCondition) (primeCoprimeIffNotDvd : StdHomogeneousCondition) (new : SubringCoprimeCondition) (isAdicCompleteInProof : EtaleCoordinatesToRingHomCondition) (elimBound_3 : EtaleCoordinatesOverCondition)
    (sat : IsAlgClosedIntermediateField) : C2Impl := by
  intro D C s K W l H N A p hp v P 𝒢 ok
  refine ⟨?_, fun g m x y E t => ?_, fun e i y e0 c k => ?_, ?_⟩
  · rintro M a ⟨R, _, δ, ι, h⟩
    exact detLog A P mvPolynomialEval_4 tendstoGtCompletion primeCoprimeIffNotDvd isAdicCompleteInProof elimBound_3 h
  · obtain ⟨j, φ, g₀, h⟩ := ok.2.1 g m
    obtain ⟨a, u, ψ, x', e, k, o, c⟩ := subringIdentity_48 A P tendstoGtCompletion regSubMembership new isAdicCompleteInProof h.etaleLam.1 h.etaleLam.2 (x := x) ((h.on _ _ _).1 t).1
    have etaleLam : ∀ b, ψ (g.t b) = a.t b := fun b => by rw [(c b).1, (h.t b).1]
    refine ⟨a, u, ψ, x', e, fun b => ⟨etaleLam b, congrFun (((conn s _ _ (W.P j) (ψ.comp φ) (A.etaleLam j).2.1 (subfieldInProof_18 (A.etaleLam j).2.2.1 (ψ.comp φ)) _
      (IntegralLieConnections.ringHomMapMatrix_2 h.etaleLam.2.1 ψ)).1 _ (c b).2.1).unique (sumGt_5 (h.t b).2 ψ fun r => ?_) (c b).2)⟩, k, fun ξ y E => (o ξ y E).trans (h.on _ _ _).symm⟩
    have z : SubmoduleSubalgebraMonoConditionData g.t := (funext fun b => (h.t b).1 : g.t = φ ∘ _) ▸ ((mvPolynomialEval_4 _ _ _ (A.etaleLam j).1).2.2.2.1 _ φ).1.2 h.etaleLam.1
    have := ((aevalEqPolynomial _ _ _ z).2 g.d g.dt).2 _ ψ ((a.d b).toLinearMap.toAddMonoidHom.comp ψ.toAddMonoidHom) (fun r r' => by
      simp [mul_comm]) r
    simpa [etaleLam, a.dt] using this
  · haveI := isAlgClosedResidueField v.V
    haveI := (CharP.charP_iff_prime_eq_zero hp.out).2 (residueEqZero_3 v)
    obtain ⟨j, ε, t⟩ := (new _ _ _ _ W _ H _ A p v P).1 y ⟨i, c⟩
    have q : ∀ l, residue _ (⟨_, c.2.2.1 l⟩ : v.V) ^ p ^ e = residue _ ⟨_, c.2.2.1 l⟩ := fun l => by
      rw [← map_pow, ← sub_eq_zero, ← map_sub]; exact isLocalRingIffValuation.2 (k l)
    have n := A.intermediateFieldNeZero_5 t.zModIff t.le
    have r : ∀ l, residue _ (ε ⟨_, A.setoidBoundLeRflMem_2 l⟩) * residue _ (⟨_, c.2.2.1 (W.i j)⟩ : v.V) = residue _ (⟨_, c.2.2.1 l⟩ : v.V) := fun l =>
      (map_mul _ _ _).symm.trans (congrArg _ (Subtype.ext ((congrArg (· * _) (toPIdentitySubringEq A t (c := ⟨_, A.setoidBoundLeRflMem_2 l⟩) rfl)).trans (div_mul_div_cancel₀ n))))
    obtain ⟨R, _, φ, g, z, etaleLam, is, ez, subringInProof_8⟩ := A.mvPolynomialIff_4 j p e hp.out e0 _ ((residue _).comp ε) (aMemT_4 A (RingHom.eqLocus ((iterateFrobenius _ p e).comp
      ((residue _).comp ε)) ((residue _).comp ε)) (fun b => by
        obtain ⟨z, u⟩ := mulLeCast A P b
        have := (residueIdentity_3 (u y _ (t ⟨_, A.setoidBoundLeRflMem b⟩))).trans (map_intCast _ z)
        exact (congrArg (iterateFrobenius _ p e) this).trans ((map_intCast _ z).trans this.symm)) (fun l => by
        have := q l
        rw [← r l, mul_pow, q] at this
        exact mul_right_cancel₀ (right_ne_zero_of_mul (r i ▸ residueIffSubmonoidEnd.2 (by simp [c.2.1]))) this) fun a u b o _ =>
      left_inv_eq_right_inv (a := residue _ (ε a)) ((congrArg (_ * ·) u.symm).trans (by rw [← map_mul, mul_comm, o, map_one]))
        (by rw [RingHom.comp_apply, ← map_mul, ← map_mul, o, map_one, map_one]))
    obtain ⟨x, ⟨rfl, rfl⟩, -⟩ := (residueEqZero_2 _ _ φ etaleLam).1 v.V ε z ez
    obtain ⟨a, u, ψ, x', rfl, w, o, -⟩ := subringIdentity_48 A P tendstoGtCompletion regSubMembership new isAdicCompleteInProof etaleLam is t
    refine ⟨a, u, x', _, (o _ _ _).2 ⟨t, rfl⟩, fun f => (isLocalRingIffValuation (a := x' f ^ p ^ e - x' f)).1 ?_⟩
    obtain ⟨r₀, w⟩ := w f
    rw [map_sub, map_pow, residueIdentity_3 (uniformBounds x' w)]
    exact sub_eq_zero.2 (subringInProof_8 r₀)
  · rintro M a ⟨R, _, δ, ι, h⟩ i f
    exact subringMembership A P sat h

end PureShimura.IntegralAffineCharts.addSubgroupToAffine
