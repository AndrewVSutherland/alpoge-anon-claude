import P.IntegralShimuraModels.IntegralAffineCharts.CompAevalEqEtale
import P.IntegralShimuraModels.IntegralAffineCharts.InclusionLeSupLeft

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.B2Impl
open Matrix PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData Filter Topology
open IntegralLieConnections (RangeIsAlgClosedCondition matrixSubmoduleZMod subsemiringDep addSubgroupLam subfieldInProof_2 continuousInProof_2 ClosureIsPreconnectedCondition SubfieldCondition_2)
theorem sumIdentityMatrix {A A' B F : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing F] {N n : ℕ} {P : RangeIsAlgClosedCondition A N n} {P' : RangeIsAlgClosedCondition A' N n}
    {φ : A →+* B} {φ' : A' →+* B} (ψ : B →+* F) (i : Function.Injective ψ) {d d'} {c : FlipCondition N B} (u : IsUnit c)
    (e : ∀ k b, ψ (d k b) = d' k (ψ b)) (h : P.EncPrimrecCondition (ψ.comp φ) P' (ψ.comp φ') d' (c.map ψ)) : P.EncPrimrecCondition φ P' φ' d c := by
  have ad : ∀ x, (P'.ad φ' x).map ψ = P'.ad (ψ.comp φ') (ψ ∘ x) := fun x => sumIdentity_106 ψ x fun i => (P'.c i).map φ'
  refine ⟨fun k => ⟨fun a => i ((e _ _).trans ((h.ext k).1 a)), fun a => i ((e _ _).trans (((h.ext k).2 a).trans (by simp [e])))⟩,
    ⟨u, fun x => Matrix.map_injective i ?_⟩, i.comp_left ?_, fun k => Matrix.map_injective i ?_, Matrix.map_injective i ?_⟩ <;>
    beta_reduce
  · rw [Matrix.map_mul, Matrix.map_mul, ad, mapMatrixIdentity, ← h.lie.2]
    exact congrArg _ (sumIdentity_106 ψ x fun i => (P.c i).map φ)
  · rw [mapMatrixIdentity, ad, show ψ ∘ (_ - _) = ψ ∘ _ - ψ ∘ _ from funext fun _ => map_sub ψ _ _, mapMatrixIdentity]
    exact h.linearMapIff
  · rw [Matrix.map_add _ (map_add ψ), Matrix.map_mul, Matrix.map_mul, RangeIsAlgClosedCondition.isIntegralToSubring, sumIdentity_106,
      show (c.map (d k)).map ψ = (c.map ψ).map (d' k) from Matrix.ext fun _ _ => e _ _]
    simp only [e]
    exact h.flat k
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact h.jac.trans (congrArg (· * _) (Matrix.ext fun _ _ => (e _ _).symm))

theorem elimBound_3 (de : SubmoduleAnalyticOnNhdCondition) (ez : IsNoetherianRingFiniteTypeCondition) (cl : AddSubmonoidProjCondition) (co : ClosureIsPreconnectedCondition) (finsuppAntidiagIffDegree : SubfieldCondition_2) : EtaleCoordinatesOverCondition := by
  intro D C s K W l H N A p _ v V M R _ δ a ι h M' R' _ δ' b ι' specCommRingCat_9 h'
  refine ⟨((cl p _ _ _ Fact.out δ'.grImpl).2 _ ι' h'.cp).2.2.2.2.1 _ _ a.tendstoGtCompletion, fun η e => ?_⟩
  have e' : ∀ r, η (ι' r) = ι (specCommRingCat_9 r) := DFunLike.congr_fun e
  obtain ⟨d', a', b'⟩ := algebraMapIdentity δ' de co A
  have c' : ∀ d, addSubgroupLam (W.P δ'.j) ((ι.comp specCommRingCat_9).comp δ'.φ) (δ'.g.map (ι.comp specCommRingCat_9)) d (∑ j, d (η (b.t j)) • fun c => η (b.A j c)) :=
    fun d => (b'.cn _ _ _).2 (Finset.sum_congr rfl fun j _ => by simp only [(h'.t j).1, (b'.hasImpl h' j).1, Function.comp_def, e']; rfl)
  have ex : ∀ x : a.R →+* v.V, (x.comp η).comp ι' = (x.comp ι).comp specCommRingCat_9 := fun x => congrArg x.comp e
  refine ⟨fun α ⟨⟨d, k⟩, m1, prodEqMul⟩ => ?_, fun ⟨j, g, q⟩ w => ?_⟩
  · choose m0 m1 using m1
    let φ' : W.S δ'.j →+* δ.S := ((W.π α : W.F →+* W.F).comp (W.S δ'.j).subtype).codRestrict δ.S fun x => m0 ⟨x, δ'.mulMemToSubmodule.le x.2⟩
    have f : (ι.comp specCommRingCat_9).comp δ'.φ = (ι.comp δ.lam).comp φ' := RingHom.ext fun x => congrArg ι (m1 ⟨x, δ'.mulMemToSubmodule.le x.2⟩)
    obtain ⟨⟨d₁, u₁⟩, k₁⟩ := de _ _ _ (CardSubMembershipCondition.etaleLam ez A δ).2.2
    obtain ⟨r1, r2⟩ := A.hk δ.j δ'.j d α k
    let c : FlipCondition s.N δ.S := of fun x y => ⟨_, (prodEqMul x y).2⟩
    have u : IsUnit c := .of_mul_eq_one (of fun x y => ⟨_, (prodEqMul x y).1⟩) (Matrix.map_injective δ.S.subtype_injective
      (Matrix.map_mul.trans ((mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 r1.lie.1)).trans (map_one δ.S.subtype.mapMatrix).symm)))
    have g := mapMatrixMulIdentity ι δ.iso.1
    have g' := mapMatrixMulIdentity (ι.comp specCommRingCat_9) δ'.iso.1
    rw [f] at g' c'
    have gi := (isUnit_iff_isUnit_det _).1 g.1
    obtain ⟨oneMemPow, powBoundInProof, oneBound⟩ := finsuppAntidiagIffDegree s _ _ _ _ _ _ _ φ' d₁ c (ι.comp δ.lam) _ _ (subfieldInProof_18 (ι.comp δ.φ) (A.etaleLam δ.j).2.2.1)
      (sumIdentityMatrix δ.S.subtype δ.S.subtype_injective u (fun i x => (((k₁ d₁ u₁).2 _ _ _ (toLinearMapToAddMonoidHom δ.S.subtype (W.d δ.j i)) x).trans (by
        have : ∀ j, W.d δ.j i ((W.P δ.j).t j).1 = if i = j then 1 else 0 := fun j => by
          rw [← (A.etaleLam δ.j).2.2.2.1, ((A.etaleLam δ.j).2.1.dt i j).1, apply_ite Subtype.val]; rfl
        simp [this])).symm) r1) g g'
    refine ⟨((g'.1.mul (u.map (ι.comp δ.lam).mapMatrix)).mul (isUnit_nonsing_inv_iff.2 g.1)).unit,
      fun i => oneBound _ _ _ (h.t i).2 (c' _) ((k₁ d₁ u₁).2 _ _ _ (toLinearMapToAddMonoidHom (ι.comp δ.lam) (a.d i))), oneMemPow, powBoundInProof, fun x y E n => ?_⟩
    obtain ⟨t, rfl⟩ := (h.on x y E).1 n
    have t' : δ'.PointOfChartSpecialization ((x.comp η).comp ι') (algebraicIndependentEqZero α y) := fun z => (A.pull d α k y t.zModIff _ _).1
      ((congrArg (fun r => W.subringInProof_10 y (W.π α z) (x r)) ((e' _).trans (congrArg ι (m1 z)))).mpr (t ⟨_, m0 z⟩))
    obtain ⟨c₀, s1, s2⟩ := r2 y t.zModIff (δ.mulMemToSubmodule.le.trans t.le) (δ'.mulMemToSubmodule.le.trans t'.le)
    refine ⟨_, _, n, (h'.on _ _ _).2 ⟨t', rfl⟩, ?_⟩
    rw [Nat.cast_one, one_smul, Matrix.mul_assoc, s2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ex,
      show c₀ = (c.map (ι.comp δ.lam)).map (comapIffValuation_3 v x) from Matrix.ext fun i j => (s1 i j).toPIdentity (t (c i j))]
    have := congrArg (·.map (comapIffValuation_3 v x)) (nonsing_inv_mul_cancel_right _ (δ'.g.map (ι.comp specCommRingCat_9) * c.map (ι.comp δ.lam)) gi)
    beta_reduce at this
    rw [Matrix.map_mul, Matrix.map_mul (L := δ'.g.map (ι.comp specCommRingCat_9))] at this
    exact congrArg (· * W.E δ.j y) this.symm
  · obtain ⟨j', S', hFinrankIdentity_34, hPt_2, mvPolynomialInProof_1020, g', hClsIdentity, generalTypeIff, pt'⟩ := δ'
    obtain rfl : j' = δ.j := j
    have t : ∀ i, η (b.t i) = a.t i := fun i => by rw [(h'.t i).1, (h.t i).1, e', q]
    have k : ∀ i, a.A i = ∑ j, a.d i (η (b.t j)) • fun c => η (b.A j c) := fun i =>
      ((co s _ _ _ _ (A.etaleLam δ.j).2.1 (subfieldInProof_18 (ι.comp δ.φ) (A.etaleLam δ.j).2.2.1) _ (mapMatrixMulIdentity ι δ.iso.1)).1 _ (h.t i).2.1).unique (h.t i).2 (by
        rw [← g, show ι.comp (δ.lam.comp _) = (ι.comp specCommRingCat_9).comp (mvPolynomialInProof_1020.comp (Subring.inclusion hFinrankIdentity_34.le)) from
          RingHom.ext fun x => congrArg ι (q x).symm]
        exact c' (a.d i))
    refine ⟨fun i => ⟨t i, fun c => by rw [k i]; simp only [t, a.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]⟩, fun i => ?_, fun c c' z => one_apply_ne fun y => (y ▸ z).false,
      fun x => by simp, fun x y E n => ⟨E, E, n, ?_, by rw [singleIdentity_4]; simp [Matrix.map_one]⟩⟩
    · rw [← k, Units.val_one, one_mul, mul_one, add_eq_right]
      ext x y
      simp [one_apply, apply_ite (a.d i)]
    · obtain ⟨t, rfl⟩ := (h.on x y E).1 n
      rw [adjoinIff, h'.on, ex]
      exact ⟨w _ _ t, congrArg (fun g => Matrix.map g _ * _) g.symm⟩

end PureShimura.IntegralAffineCharts.B2Impl
