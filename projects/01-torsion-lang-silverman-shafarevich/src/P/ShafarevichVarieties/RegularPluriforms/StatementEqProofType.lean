import P.ShafarevichVarieties.RegularPluriforms.TangentTangentSmoothHypersurfaces
import P.ShafarevichVarieties.AffinePatches.OfMapIsHomogeneous

set_option autoImplicit false
noncomputable section
open MvPolynomial hiding funext
namespace ProjectiveVarieties.B.MatrixMvPolynomialCondition_3
open ProjectiveVarieties.DeriveCompLinearMapTheory hiding sMemEval norm algebraMapEqT_3
theorem nz {N : ℕ} {A K : Type} [CommRing A] [Field K] {ψ : A →+* K} {z : Fin N → K} {f : AddSubmonoidSubmoduleCarrier N A} (h : eval₂ ψ z f ≠ 0) : f ≠ 0 := fun e => h (by rw [e, eval₂_zero])
section
variable {σ : DepTauCardDepData} {A k J J' : Type} [CommRing A] [Field k] (P P₂ : GenData σ A) (φ : A →+* k) (x : Fin σ.N' → k)
theorem statement_eq_proof_type (o : CramerGeneratesSolutionsGlobalData) [Fintype J'] {G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A} (evalEqZero_3 : IsHomogeneousGenCondition (σ.r * σ.n) σ.d' 0 0 G')
    (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧ ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (hom₂ : ∀ β, (P₂.h β).IsHomogeneous σ.e ∧ (P₂.u β).IsHomogeneous σ.e ∧ ∀ i, P₂.ψ β i (σ.l β i) = P₂.h β ∧ ∀ j, (P₂.ψ β i j).IsHomogeneous σ.e) (on : subringInProof_3 (gen G') φ x)
    (V : ∀ (f : AddSubmonoidSubmoduleCarrier σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, subringInProof_3 (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, P.h β ≠ 0 → eval₂ φ x (P.h β) ≠ 0) (evalInProof_35 : ∀ β, P₂.h β ≠ 0 → eval₂ φ x (P₂.h β) ≠ 0)
    (subInProof_11 : ∀ β β', P.h β ≠ 0 → P₂.h β' ≠ 0 → ∀ w : Fin σ.r × Fin σ.n → _, (∀ a j, natDegreeBound φ x (w a) (G' j) = 0) → P₂.natDegreeIdentity φ β' x w = P.natDegreeIdentity φ β x w) : SubringGenCondition_3 G' P P₂ := by
  intro K _ ψ z aevalMembership β β' h h' w hw
  have cr := o.cramer
  obtain ⟨ι, κ, g, -, h4⟩ := evalEqZero_3.2.1 K ψ z aevalMembership
  rw [eval₂_mul, mul_ne_zero_iff] at h4
  obtain ⟨μ₀, -, h9Impl, -⟩ := hInlGt.fieldIdentity (Matrix.of fun r s => eval₂ ψ z (pderiv s (G' (ι r)))) κ
    (fun h0 => h4.2 ((RingHom.map_det (eval₂Hom ψ z) _).trans h0)) rfl (fun j s => eval₂ ψ z (detEqUpdate (G' ∘ ι) κ j (X s))) _ h4.2
    (fun j => funext fun r => (evalIdentity_188 ψ z cr (G' ∘ ι) κ j (G' (ι r))).trans
      ((congrArg (eval₂ ψ z) ((cr _ _ A (G' ∘ ι) κ j).2.1 r)).trans (eval₂_zero _ _)))
    fun j i hi => by
      rw [(cr _ _ A (G' ∘ ι) κ j).2.2.1 i hi]
      split_ifs
      exacts [rfl, eval₂_zero _ _]
  refine matrixIdentity_5 (fun μ => ?_) fun a => (h9Impl (w a)).2 (funext fun r => hw a _ (Ideal.subset_span ⟨ι r, rfl⟩))
  obtain ⟨_, _, can⟩ := evalEqZero_3.2.2
  obtain ⟨v, _, v1, v2, -⟩ := can.2 k φ x on.1 on.2
  have e := subInProof_11 β β' (nz h) (nz h') (fun a i => eval₂ φ x (detEqUpdate (G' ∘ ι) κ ((μ₀ ∘ μ) a) (X i))) fun a j => (evalIdentity_188 φ x cr _ κ _ _).trans
    (Eq.trans (congrArg (eval₂ φ x) (congrArg Matrix.det (Matrix.ext fun r q => by cases r using Fin.cases <;> rfl)))
      (((((o.gen _ A J' G').1 k φ x).2 on).2 _ v ⟨v1, v2⟩).2.2 (Fin.cons j ι) (Fin.cons (μ₀ (μ a)) κ)))
  have closedBallMembership := fun β => ackBoundIsHomogeneous_2 P β (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => evalEqZero_3.1 _) (hom β).1 (hom β).2.1 fun i => ((hom β).2.2 i).2
  have hOfMap_2 := ackBoundIsHomogeneous_2 P₂ β' (G' ∘ ι) κ (μ₀ ∘ μ) cr (fun i => evalEqZero_3.1 _) (hom₂ β').1 (hom₂ β').2.1 fun i => ((hom₂ β').2.2 i).2
  refine (evalIdentity_262 P₂ ψ β' z (G' ∘ ι) κ (μ₀ ∘ μ) cr).trans (Eq.trans ?_ (evalIdentity_262 P ψ β z (G' ∘ ι) κ (μ₀ ∘ μ) cr).symm)
  rw [evalIdentity_262 P₂ φ β' x _ _ _ cr, evalIdentity_262 P φ β x _ _ _ cr, div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ (evalInProof_35 β' (nz h')))
    (by rw [eval₂_pow]; exact pow_ne_zero _ (val β (nz h))), ← eval₂_mul, ← eval₂_mul, ← sub_eq_zero, ← eval₂_sub] at e
  rw [div_eq_div_iff (by rw [eval₂_pow]; exact pow_ne_zero _ h') (by rw [eval₂_pow]; exact pow_ne_zero _ h), ← eval₂_mul, ← eval₂_mul,
    ← sub_eq_zero, ← eval₂_sub]
  exact V _ _ ((hOfMap_2.mul ((hom β).1.pow _)).sub ((closedBallMembership β).mul ((hom₂ β').1.pow _))) e K ψ z aevalMembership
theorem sMemEval (o : CramerGeneratesSolutionsGlobalData) [Fintype J] {G : J → AddSubmonoidSubmoduleCarrier σ.N A} {G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A} {y : Fin σ.r → Fin σ.N → k} {d : ℕ} (hG : ∀ j, (G j).IsHomogeneous d)
    (hom : ∀ β, (P.h β).IsHomogeneous σ.e ∧ (P.u β).IsHomogeneous σ.e ∧ ∀ i, P.ψ β i (σ.l β i) = P.h β ∧ ∀ j, (P.ψ β i j).IsHomogeneous σ.e)
    (evalEqFderiv : ∀ (K : Type) [Field K] (ψ : A →+* K) z, subringInProof_3 (gen G') ψ z → ∃ β, eval₂ ψ z (P.h β) ≠ 0)
    (V : ∀ (f : AddSubmonoidSubmoduleCarrier σ.N' A) t, f.IsHomogeneous t → eval₂ φ x f = 0 → ∀ (K : Type) [Field K] (ψ : A →+* K) z, subringInProof_3 (gen G') ψ z → eval₂ ψ z f = 0)
    (val : ∀ β, P.h β ≠ 0 → eval₂ φ x (P.h β) ≠ 0 ∧ ∀ i, P.mvPolynomialEqAeval φ β x i = (y i (σ.l β i))⁻¹ • y i) (hy : ∀ i j, eval₂ φ (y i) (G j) = 0) (sf : SubringGenCondition_3 G' P P) : IsHomogeneousPtsSubringGenData G G' P := by
  have one : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i, eval₂ ψ z (P.h β) ≠ 0 → P.mvPolynomialEqAeval ψ β z i (σ.l β i) = 1 := fun ψ z β i h => by
    rw [GenData.mvPolynomialEqAeval, ((hom β).2.2 i).1, div_self h]
  have ev : ∀ {K : Type} [Field K] (ψ : A →+* K) z β i j, eval₂ ψ z (P.h β) ≠ 0 →
      eval₂ ψ z (aeval (P.ψ β i) (G j)) = eval₂ ψ z (P.h β) ^ d * eval₂ ψ (P.mvPolynomialEqAeval ψ β z i) (G j) := fun ψ z β i j h => by
    rw [← powerSeries.submoduleMemSubring ψ _ _ (hG j)]
    refine (eval₂Hom_bind₁ ψ z (P.ψ β i) (G j)).trans (congrArg (eval₂ ψ · (G j)) (funext fun t => ?_))
    exact (mul_div_cancel₀ _ h).symm
  refine ⟨hom, fun K _ ψ z aevalMembership => ⟨evalEqFderiv K ψ z aevalMembership, fun β h => ⟨fun i => ((o.gen _ A J G).1 K ψ _).1.2
    ⟨fun e => one_ne_zero ((one ψ z β i h).symm.trans (congrFun e _)), fun j => ?_⟩, fun β' h' => ⟨fun i => ⟨P.mvPolynomialEqAeval ψ β' z i (σ.l β i), funext fun j => ?_⟩,
      sf K ψ z aevalMembership β β' h h'⟩⟩⟩⟩
  · refine (mul_eq_zero.1 ((ev ψ z β i j h).symm.trans (V _ _ ((hG j).aeval _ ((hom β).2.2 i).2) ?_ K ψ z aevalMembership))).resolve_left (pow_ne_zero _ h)
    rw [ev φ x β i j (val β (nz h)).1, (val β (nz h)).2, powerSeries.submoduleMemSubring φ _ _ (hG j), hy, mul_zero, mul_zero]
  · have e : ∀ {K : Type} [Field K] (ψ : A →+* K) z, eval₂ ψ z (P.h β) ≠ 0 → eval₂ ψ z (P.h β') ≠ 0 →
        (eval₂ ψ z (P.ψ β' i j * P.h β - P.ψ β' i (σ.l β i) * P.ψ β i j) = 0 ↔ P.mvPolynomialEqAeval ψ β' z i j = P.mvPolynomialEqAeval ψ β' z i (σ.l β i) * P.mvPolynomialEqAeval ψ β z i j) :=
      fun ψ z a b => by
        rw [eval₂_sub, eval₂_mul, eval₂_mul, sub_eq_zero, GenData.mvPolynomialEqAeval, GenData.mvPolynomialEqAeval, GenData.mvPolynomialEqAeval, div_mul_eq_mul_div, div_left_inj' b, ← mul_div_assoc,
          eq_div_iff a]
    refine (e ψ z h h').1 (V _ _ (((((hom β').2.2 i).2 j).mul (hom β).1).sub ((((hom β').2.2 i).2 _).mul (((hom β).2.2 i).2 j)))
      ((e φ x (val β (nz h)).1 (val β' (nz h')).1).2 ?_) K ψ z aevalMembership)
    have t := one φ x β i (val β (nz h)).1
    simp only [(val β (nz h)).2, (val β' (nz h')).2, Pi.smul_apply, smul_eq_mul] at t ⊢
    linear_combination -((y i (σ.l β' i))⁻¹ * y i j) * t
end
variable {k E L J : Type} [Field k] [Field E] [Field L] [Algebra E L] [Algebra k L] {σ : DepTauCardDepData} {p : ℕ} {G' : J → AddSubmonoidSubmoduleCarrier σ.N' E} {P : GenData σ E}
  {x : Fin σ.r → Fin σ.N → L} {D : Fin p ⊕ Fin σ.r × Fin σ.n → Derivation k L L} {ω : L} {z : Fin σ.N' → L} (h : DerivationSpecIdentityFilterData G' P x D ω z)
include h
theorem evalIff {c : Fin σ.N'} (hc : z c ≠ 0) : DerivationSpecIdentityFilterData G' P x D ω ((z c)⁻¹ • z) := by
  have c0 : (z c)⁻¹ ≠ 0 := inv_ne_zero hc
  have sc : ∀ {f : AddSubmonoidSubmoduleCarrier σ.N' E} {d}, f.IsHomogeneous d → aeval ((z c)⁻¹ • z) f = (z c)⁻¹ ^ d * aeval z f := powerSeries.submoduleMemSubring (algebraMap E L) _ z
  have q : ∀ {f : AddSubmonoidSubmoduleCarrier σ.N' E} β, f.IsHomogeneous σ.e → aeval ((z c)⁻¹ • z) f / aeval ((z c)⁻¹ • z) (P.h β) = aeval z f / aeval z (P.h β) := fun β t => by
    rw [sc t, sc (h.hom β).1, mul_div_mul_left _ _ (pow_ne_zero _ c0)]
  refine ⟨h.evalEqZero_3, ⟨smul_ne_zero c0 h.specIdentity.1, fun f d t => ?_⟩, ?_, h.pos, h.hom, h.cover, fun β n => ?_⟩
  · rw [sc t, mul_eq_zero_iff_left (pow_ne_zero _ c0)]
    exact h.specIdentity.2 f d t
  · simp only [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ c0]
    exact h.top
  · rw [show P.mvPolynomialEqAeval (algebraMap E L) β ((z c)⁻¹ • z) = P.mvPolynomialEqAeval (algebraMap E L) β z from funext fun i => funext fun j => q β (((h.hom β).2.2 i).2 j),
      q β (h.hom β).2.1, sc (h.hom β).1]
    exact ⟨mul_ne_zero (pow_ne_zero _ c0) (h.val β n).1, (h.val β n).2⟩
theorem algebraMapEqT_3 (o : CramerGeneratesSolutionsGlobalData) [CharZero E] [Fintype J] {c : Fin σ.N'} (zc : z c = 1) {η : Fin σ.r × Fin σ.n → L} (powBoundCastInjective : IsTranscendenceBasis E η)
    (kill : ∀ u e, D (.inr u) (algebraMap E L e) = 0) (du : ∀ u v : Fin σ.r × Fin σ.n, D (.inr u) (η v) = if u = v then 1 else 0)
    (w : Fin σ.r × Fin σ.n → Fin σ.N' → L) (hw : ∀ a j, natDegreeBound (algebraMap E L) z (w a) (G' j) = 0) :
    ∃ t, ∀ (P : GenData σ E) x, DerivationSpecIdentityFilterData G' P x D ω z → ∀ β, P.h β ≠ 0 → P.natDegreeIdentity (algebraMap E L) β z w = t := by
  choose D' hD using fun u => aevalEqPolynomial (w := w u - w u c • z) o h.evalEqZero_3.1 h.specIdentity zc (by simp [zc]) h.top fun j => by
    rw [subEqEval_2 _ _ _ _ (h.evalEqZero_3.1 j), hw, (subringGen o h.evalEqZero_3.1 h.specIdentity).2 _ (Ideal.subset_span ⟨j, rfl⟩), mul_zero, mul_zero, sub_zero]
  refine ⟨ω * (Matrix.of fun u v : Fin σ.r × Fin σ.n => D' u (η v)).det, fun P x h β n => ?_⟩
  rw [← (h.val β n).2.2, mul_assoc, mul_comm (Matrix.det _), ← Matrix.det_mul, evalIdentity_11]
  refine congrArg (fun M : Matrix _ _ L => _ * M.det) (Matrix.ext fun u v => Eq.trans ?_ (DeriveCompLinearMapTheory.exp o powBoundCastInjective (fun u => up (D (.inr u)) (kill u)) du (D' u) _))
  rw [GenData.mvPolynomialEqAeval, Derivation.leibniz_div, differentialEqAevalAeval _ (hD u), differentialEqAevalAeval _ (hD u), subEqEval_2 _ _ _ _ (h.hom β).1, subEqEval_2 _ _ _ _ (((h.hom β).2.2 _).2 _)]
  simp only [Matrix.of_apply, smul_eq_mul]
  ring
end ProjectiveVarieties.B.MatrixMvPolynomialCondition_3

namespace ProjectiveVarieties.B
open MatrixMvPolynomialCondition_3 in
theorem ringHomCharZeroMap : RingsProductRootAdaptData → ProjectiveVarietiesCondition_33 := by
  intro rangeLeStar k E L J _ _ _ _ _ _ _ _ _ n r m p κ τ δ y A₀ η D ω hb _ ga N d N' d' q e' q' l S G x x₂ G' P P₂ z₀ pMemIdeal hp₀ hq₀
  have o := rangeLeStar.toCramerGeneratesSolutionsGlobalData
  have := RingHom.charZero (algebraMap k ℂ)
  have := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨c, hc⟩ := Function.ne_iff.1 hp₀.specIdentity.1
  obtain ⟨z, zc, hp, hq⟩ : ∃ z : Fin N' → L, z c = 1 ∧ DerivationSpecIdentityFilterData G' P x D ω z ∧ DerivationSpecIdentityFilterData G' P₂ x₂ D ω z := ⟨_, inv_mul_cancel₀ hc, evalIff hp₀ hc, evalIff hq₀ hc⟩
  clear hp₀ hq₀
  have subInProof_11 := algebraMapEqT_3 hp o zc ga.basis (fun u t => by
    rw [((o.smoothHypersurfaces k L).2.2 E).2 p τ δ hb.basis hb.dual]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ((ga.dual (.inr u) (.inl i)).trans (ite_eq_right Sum.inr_ne_inl)))
    fun u v => (ga.dual (.inr u) (.inr v)).trans (if_congr Sum.inr_injective.eq_iff rfl rfl)
  obtain ⟨T₁, f₁, h₁⟩ := o.hMap_13 _ _ _ _ _ E _ G' hp.evalEqZero_3
  obtain ⟨T₂, f₂, h₂⟩ := hPowEqLtOfLtOfLe.nz (fun J _ F f h => (o.sat N' E (gen F)).2.2.2.2.1 f fun k _ φ x t => h k φ x (((o.gen _ E J F).1 k φ x).1.1 t))
    (F₀ := G') (H₀ := P.h) fun K _ φ w t => hp.cover K φ w (((o.gen _ E _ G').1 K φ w).1.2 t)
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A τ₁ y₁ G₁ hScIdentity P₁ P₃ _ sub _ _ g1 g2 continuousLinearMapInProof subgroupInProof_2 => ?_⟩
  have i : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have s : T₁ ∪ T₂ ⊆ Set.range (A.val : A →+* E) := fun t m => ⟨⟨t, sub m⟩, rfl⟩
  generalize (A.val : A →+* E) = ι at i s g1 g2 continuousLinearMapInProof subgroupInProof_2
  have evalEqZero_3 := h₁ A ι hScIdentity i (Set.subset_union_left.trans s) g2
  subst g1 g2 continuousLinearMapInProof subgroupInProof_2
  have on := DeriveCompLinearMapTheory.subringGen o hp.evalEqZero_3.1 hp.specIdentity
  have idealMvPolynomial : ∀ {f : AddSubmonoidSubmoduleCarrier N' A}, f ≠ 0 → map ι f ≠ 0 := fun h e => h (map_injective ι i (e.trans (map_zero _).symm))
  have hm : ∀ (Q : GenData ⟨N, n, d, N', d', r, q, e', l, S⟩ A) x, DerivationSpecIdentityFilterData (toAffinePoint ι hScIdentity) (Q.toAffinePoint ι) x D ω z → ∀ β, (Q.h β).IsHomogeneous e' ∧ (Q.u β).IsHomogeneous e' ∧
      ∀ i, Q.ψ β i (l β i) = Q.h β ∧ ∀ j, (Q.ψ β i j).IsHomogeneous e' := fun Q _ hp β => ⟨.of_map i (hp.hom β).1, .of_map i (hp.hom β).2.1,
    fun t => ⟨map_injective ι i ((hp.hom β).2.2 t).1, fun j => .of_map i (((hp.hom β).2.2 t).2 j)⟩⟩
  have V := fun f t (hf : IsHomogeneous f t) (u : eval₂ ((algebraMap E L).comp ι) z f = 0) =>
    rangeLeStar.evalEqZero_6 _ _ A E _ ι hScIdentity f i evalEqZero_3.2.1 ((hp.specIdentity.2 _ t (hf.map ι)).2 ((eval₂_map ι z _ f).trans u))
  have sf : ∀ (Q : GenData ⟨N, n, d, N', d', r, q, e', l, S⟩ A) x, DerivationSpecIdentityFilterData (toAffinePoint ι hScIdentity) (Q.toAffinePoint ι) x D ω z → SubringGenCondition_3 hScIdentity P₁ Q := fun Q x' hq =>
    statement_eq_proof_type P₁ Q ((algebraMap E L).comp ι) z o evalEqZero_3 (hm _ _ hp) (hm _ _ hq)
      (((o.gen _ A _ hScIdentity).1 L _ z).1.2 ⟨on.1, fun j => (eval₂_map ι z _ _).symm.trans (on.2 _ (Ideal.subset_span ⟨j, rfl⟩))⟩) V
      (fun β t => (eval₂_map ι z _ _).symm.trans_ne (hp.val β (idealMvPolynomial t)).1) (fun β t => (eval₂_map ι z _ _).symm.trans_ne (hq.val β (idealMvPolynomial t)).1) fun β β' t t' w hw =>
        (subInProof_11 w fun u j => (DeriveCompLinearMapTheory.derivativeIdentity_4 _ z _ ι _).trans (hw u j)).elim fun _ ht =>
          ((DeriveCompLinearMapTheory.ringHomIdentity _ β' z Q ι w).symm.trans (ht _ _ hq β' (idealMvPolynomial t'))).trans ((DeriveCompLinearMapTheory.ringHomIdentity _ β z P₁ ι w).symm.trans (ht _ _ hp β (idealMvPolynomial t))).symm
  exact ⟨evalEqZero_3, sMemEval P₁ ((algebraMap E L).comp ι) z o (y := x) (fun j => .of_map i (pMemIdeal.evalEqZero_3.1 j)) (hm _ _ hp)
    (fun K _ ψ w t => h₂ A ι i (Set.subset_union_right.trans s) hScIdentity P₁.h (fun _ => rfl) (fun _ => rfl) K ψ w (((o.gen _ A _ hScIdentity).1 K ψ w).1.1 t)) V
    (fun β u => ⟨(eval₂_map ι z _ _).symm.trans_ne (hp.val β (idealMvPolynomial u)).1, fun t => (congrFun (DeriveCompLinearMapTheory.ringHomIdentity_2 _ β z P₁ ι) t).symm.trans ((hp.val β (idealMvPolynomial u)).2.1 t)⟩)
    (fun t j => (eval₂_map ι _ _ _).symm.trans ((pMemIdeal.on t).2 _ (Ideal.subset_span ⟨j, rfl⟩))) (sf _ _ hp), sf _ _ hq⟩
end ProjectiveVarieties.B
