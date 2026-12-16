import P.SpecialClosureComplexity.AdicGaloisRepresentations.SpectrumLagrange
import P.SpecialClosureComplexity.AdicGaloisRepresentations.SubgroupZModSubalgebraCondition
import P.SpecialClosureComplexity.Eigenspaces.KerEqMaximalIdealIsKilling
import P.SpecialClosureComplexity.AdicGaloisRepresentations.FiniteSpectrumCommuteOfMemAdjoinSingletonOfCommute

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomialImpl.subringInProof_7
open Matrix PureShimura.L PureShimura.LT.A.K PureShimura.GaloisRepresentations.B1Impl
open Algebra (adjoin)
open W (submoduleSubgroup_2 constantCoeffEqAdd G)
open SpecialClosureComplexity.R (integralBoundLeLinearMap qParamIff integralBoundMembership)

section
variable {n : ℕ} {L : LieLattice n} {J : MatrixMvPolynomialCondition n ℝ} (hJImpl : J ∈ pts L) {S H Z : subringInProof_5 n ℂ} {a b z : MatrixMvPolynomialCondition n ℂ}
include hJImpl
theorem snd (s : submoduleSubgroup_2 L S) : ∀ x ∈ S, (∀ y ∈ S, subalgebraInProof_15 L x y = 0) → x = 0 := fun x m h =>
  have := s.isKillingDistinct
  congrArg Subtype.val (mulEqZero (F := ℂ) (L := constantCoeffEqAdd s.1) (M := G L ℂ) (x := ⟨x, m⟩)
    (fun _ k => Subtype.ext (xEqZero_2 hJImpl (mulVec_injective (funext fun v => (k v).trans (zero_mulVec v).symm)))) fun y =>
    (LieModule.traceForm_apply_apply ..).trans ((congrArg (LinearMap.trace ℂ (MatrixMvPolynomialCondition n ℂ)) (LinearMap.ext fun v =>
      mulVec_mulVec v (ad L ℂ x) (ad L ℂ y.1))).trans ((trace_toLin'_eq _).trans ((traceIdentity x y.1).symm.trans (h _ y.2)))))
variable (d : matrixInProof_16 (ad L ℂ a)) (measureInProof_2 : a ∈ H) (valuationBound : ∀ b ∈ H, (spectrum ℂ (ad L ℂ b)).ncard ≤ (spectrum ℂ (ad L ℂ a)).ncard)
include d measureInProof_2 valuationBound
theorem detNeSingle (s : submoduleSubgroup_2 L S) (l : S ≤ H) (h : Lie.Sub L H) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : b ∈ S) (k : ad L ℂ a *ᵥ b = 0) :
    ad L ℂ b ∈ adjoin ℂ {ad L ℂ a} := by
  obtain ⟨t, ⟨-, t1⟩, t2, t3Impl⟩ := isNilpotentEqZero hJImpl (I := ⊤) (fun _ _ _ => trivial) d le_top measureInProof_2 valuationBound (h a measureInProof_2) b (Submodule.mem_sup_left (l m)) k
  replace t1 : ad L ℂ t ∈ adjoin ℂ {ad L ℂ a} := t1
  obtain ⟨u, u1, primrecGtUnpair⟩ := mulEqSubring (z := b - t) s.1 (snd hJImpl s) fun w q => by
    rw [subIdentity, sub_mulVec]; exact sub_mem (s.1 b m w q) (adjoinLeSubmodule t1 N w q)
  obtain rfl := snd hJImpl s u u1 fun w q => by
    have := (primrecGtUnpair w q).1
    rwa [map_sub, LinearMap.sub_apply, mulIdentityNegZeroEq, t3Impl w (Submodule.mem_sup_left (l q)), zero_sub, neg_eq_zero] at this
  rw [sub_zero] at primrecGtUnpair
  rwa [sub_eq_zero.1 (xEqZero_9 hJImpl (x := b - t) fun y => ?_)]
  obtain ⟨v, v1, v2⟩ := s.subMemQ_2 (P := ⊤) (Q := LinearMap.ker (subalgebraInProof_15 L (b - t))) le_top (fun x q w _ => neg_eq_zero.1 (by
    rw [← mulIdentity_83, valueEqZero_82 (primrecGtUnpair x q).2, map_zero, LinearMap.zero_apply])) (m := y) trivial
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at v2
  refine v2.trans (mulIdentityAckMonoRight (W := addSubgroupLam L S) d (fun y q => iffSubmoduleMemIInf_4.2 fun x r => ?_) (by
    rw [mulVec_sub, k, valueEqZero_82 (valueEqZero_130 hJImpl t1 (valueEqZero_5 a)), sub_self]) (fun y q r => (mulIdentityNegZeroEq _ _).trans (valueEqZero_214 (valueEqZero_82 (by
      rw [subIdentity, sub_mulVec, iffSubmoduleMemIInf_4.1 q b m, valueEqZero_130 hJImpl t1 r, sub_self])) t2)) v (iffSubmoduleMemIInf_4.2 v1))
  have := iffSubmoduleMemIInf_4.1 q _ (N x r)
  rwa [mulIdentity_3, sub_mulVec, ← mulVec_mulVec, iffSubmoduleMemIInf_4.1 q x r, mulVec_zero, zero_sub, neg_eq_zero, ← mulVec_mulVec] at this
theorem adjoinEqA (c : ∀ x ∈ Z, ad L ℂ a *ᵥ x = 0 ∧ ∀ y ∈ Z, ad L ℂ x *ᵥ y = 0) (m : z ∈ Z) (totalDegreeEqElim : matrixInProof_16 (ad L ℂ z))
    (h : ∀ (w w' : MatrixMvPolynomialCondition n ℂ) (ω ω' : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] ℂ), w ≠ 0 → w' ≠ 0 → (∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w) →
      (∀ x ∈ Z, ad L ℂ x *ᵥ w' = ω' x • w') → (∀ x ∈ Z ⊓ H, ω x = ω' x) → ω z = ω' z) : ad L ℂ z ∈ adjoin ℂ {ad L ℂ a} := by
  have t : ∀ (μ ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ∃ w, ∃ ω : MatrixMvPolynomialCondition n ℂ →ₗ[ℂ] ℂ, w ≠ 0 ∧
      ad L ℂ a *ᵥ w = μ • w ∧ ω z = ν ∧ ∀ x ∈ Z, ad L ℂ x *ᵥ w = ω x • w := fun μ ν v o p q => by
    obtain ⟨w, ⟨w1Impl, w2Impl⟩, finsuppStrictBound, submoduleExpSym⟩ := evalGt_6 (𝒜 := ad L ℂ '' Z) (by rintro _ ⟨x, r, rfl⟩ _ ⟨y, s, rfl⟩; exact commuteInProof_25 ((c x r).2 y s))
      ((ad L ℂ a).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ μ) ⊓ (ad L ℂ z).mulVecLin.eqLocus (LinearMap.lsmul ℂ _ ν))
      ((Submodule.ne_bot_iff _).2 ⟨v, ⟨p, q⟩, o⟩) (by
        rintro _ ⟨x, r, rfl⟩ y ⟨s, s'⟩
        exact ⟨(comapValuation (commuteInProof_25 (c x r).1) y).trans ((congrArg _ s).trans (mulVec_smul ..)),
          (comapValuation (commuteInProof_25 ((c z m).2 x r)) y).trans ((congrArg _ s').trans (mulVec_smul ..))⟩)
    obtain ⟨i, submoduleInProof_20⟩ := Function.ne_iff.1 finsuppStrictBound
    have e : ∀ x (μ : ℂ), ad L ℂ x *ᵥ w = μ • w → ((w i)⁻¹ • LinearMap.proj i ∘ₗ (evalFinrankIdentity L).flip w) x = μ := fun x μ r =>
      (congrArg ((w i)⁻¹ * · i) r).trans ((congrArg ((w i)⁻¹ * ·) (mul_comm μ (w i))).trans (inv_mul_cancel_left₀ submoduleInProof_20 μ))
    exact ⟨w, _, finsuppStrictBound, w1Impl, e z ν w2Impl, fun x r => (submoduleExpSym _ ⟨x, r, rfl⟩).elim fun μ s => (e x μ s).symm ▸ s⟩
  have : ∀ μ : ℂ, ∃ ν' : ℂ, ∀ (ν : ℂ) v, v ≠ 0 → ad L ℂ a *ᵥ v = μ • v → ad L ℂ z *ᵥ v = ν • v → ν = ν' := fun μ => by
    by_cases k : ∃ (ν : ℂ) (v : _), v ≠ 0 ∧ ad L ℂ a *ᵥ v = μ • v ∧ ad L ℂ z *ᵥ v = ν • v
    swap
    · exact ⟨0, fun ν v o p q => (k ⟨ν, v, o, p, q⟩).elim⟩
    obtain ⟨ν', v', o', p', q'⟩ := k
    refine ⟨ν', fun ν v o p q => ?_⟩
    obtain ⟨w, ω, finsuppStrictBound, w1Impl, rfl, w2Impl⟩ := t μ ν v o p q
    obtain ⟨w', ω', hNormIdentity_3, hSuccIdentity, rfl, hConstMulIdentity⟩ := t μ ν' v' o' p' q'
    refine h w w' ω ω' finsuppStrictBound hNormIdentity_3 w2Impl hConstMulIdentity fun x r => ?_
    obtain ⟨s, ⟨-, s1⟩, s2⟩ := sMemEval hJImpl (I := ⊤) (fun _ _ _ => trivial) d le_top measureInProof_2 valuationBound r.2 (c x r.1).1
    obtain ⟨ψ, f⟩ := existsCast (show ad L ℂ s ∈ adjoin ℂ {ad L ℂ a} from s1)
    have e : ∀ w (ν : ℂ), w ≠ 0 → ad L ℂ a *ᵥ w = μ • w → ad L ℂ x *ᵥ w = ν • w → ν = ψ μ := fun w ν o p q => by
      have : ad L ℂ (x - s) *ᵥ w = (ν - ψ μ) • w := by rw [subIdentity, sub_mulVec, q, f μ w p, sub_smul]
      exact sub_eq_zero.1 ((smul_eq_zero.1 (this.symm.trans (valueEqZero_348 s2 this))).resolve_right o)
    exact (e w _ finsuppStrictBound w1Impl (w2Impl x r.1)).trans (e w' _ hNormIdentity_3 hSuccIdentity (hConstMulIdentity x r.1)).symm
  choose ψ f using this
  obtain ⟨M, p, q⟩ := existsAdjoinCast (ad L ℂ a) ψ
  rwa [sub_eq_zero.1 (mEqZero (M := ad L ℂ z - M) d totalDegreeEqElim (commuteInProof_25 (c z m).1).symm fun μ ν v r s => ?_)]
  obtain rfl | o := eq_or_ne v 0
  · exact mulVec_zero _
  · rw [sub_mulVec, s, q μ v r, f μ ν v o r s, sub_self]
end
theorem xMemIntegralBound_3 {D : Dt} {y} {V 𝔰 : subringInProof_5 D.n ℂ} {a c} (hu : IntegralBoundSubDepCondition y V) (constantCoeffEqAdd : Lie.Sub D.L V) (e : 𝔰 = integralBound (D.aevalEqPolynomial (D.subDep y)) ⊓ (V ⊔ integralBound (zzImpl y)))
    (k : SubColIdentityCondition D.L 𝔰) (l : 𝔰 ≤ V) (m : D.subDep y = zzImpl y ⊔ D.aevalEqPolynomial (D.subDep y)) (z : integralBound (zzImpl y) ≤ Submodule.span ℂ {z ∈ integralBound (zzImpl y) | Zd c (ad D.L ℂ z)})
    (measureInProof_2 : a ∈ V) (d : matrixInProof_16 (ad D.L ℂ a)) (valuationBound : ∀ b ∈ V, (spectrum ℂ (ad D.L ℂ b)).ncard ≤ (spectrum ℂ (ad D.L ℂ a)).ncard) :
    ∃ 𝔱 ≤ 𝔰, (∀ x ∈ 𝔰, CommuteIsHomogeneousCondition D.L x 𝔱 → x ∈ 𝔱) ∧ ∀ s ∈ 𝔱 ⊔ integralBound (zzImpl y), ad D.L ℂ s ∈ adjoin ℂ {ad D.L ℂ a} := by
  have c : ∀ x ∈ integralBound (D.subDep y), ∀ w ∈ integralBound (zzImpl y), ad D.L ℂ x *ᵥ w = 0 := fun x p w q => (integralBoundLeLinearMap (S := ⊥)).2
    (fun _ r => (congrArg _ ((Submodule.mem_bot ℚ).1 r)).trans (map_zero _)) (integralBoundMembership (V := D.subDep y) (W := zzImpl y) (W' := ⊥) (fun x p w q => cenIff.1 q.2 x p) x p w q)
  have isHomogeneousDvdCastRingHom : integralBound (zzImpl y) ≤ integralBound (D.subDep y) := integralBoundLeLinearMap.2 fun _ r => qParamIff r.1
  obtain ⟨w, w1Impl, s, s1, rfl⟩ := Submodule.mem_sup.1 ((integralBoundLeLinearMap (S := integralBound (zzImpl y) ⊔ integralBound (D.aevalEqPolynomial (D.subDep y)))).2 (fun x p => by
    obtain ⟨w, w1Impl, s, s1, rfl⟩ := Submodule.mem_sup.1 (m.le p)
    exact map_add (LT.linearMapCompLeft D.n) w s ▸ Submodule.add_mem_sup (qParamIff w1Impl) (qParamIff s1)) (hu.1 measureInProof_2))
  have s2 : s ∈ 𝔰 := e.ge ⟨s1, add_sub_cancel_left w s ▸ sub_mem (Submodule.mem_sup_left measureInProof_2) (Submodule.mem_sup_right w1Impl)⟩
  have r : ∀ x ∈ 𝔰, ad D.L ℂ (w + s) *ᵥ x = ad D.L ℂ s *ᵥ x := fun x p => by
    rw [addIdentity_2, add_mulVec, valueEqZero_82 (c x (hu.1 (l p)) w w1Impl), zero_add]
  refine ⟨𝔰 ⊓ LinearMap.ker (ad D.L ℂ (w + s)).mulVecLin, inf_le_left, fun x p q => ⟨p, (r x p).trans (valueEqZero_82 (q s ⟨s2,
    (r s s2).trans (valueEqZero_5 s)⟩))⟩, fun _ p => sup_le (c := (adjoin ℂ {ad D.L ℂ (w + s)}).toSubmodule.comap (matrixInProof_14 D.L ℂ)) (fun b p =>
      detNeSingle D.mem d measureInProof_2 valuationBound (W.submoduleSubgroup_4 k) l constantCoeffEqAdd (fun x q => (r x q).symm ▸ k.1 s s2 x q) p.1 p.2) (z.trans (Submodule.span_le.2 fun b p =>
        adjoinEqA D.mem d measureInProof_2 valuationBound (fun x q => ⟨c _ (hu.1 measureInProof_2) x q, c x (isHomogeneousDvdCastRingHom q)⟩) p.1 (matrixInProof_204 (minpolySeparable p.2)) fun v v' ω ω' o o' f f' g => ?_)) p⟩
  have := hu.2 2 ![1, -1] ![v, v'] ![ω, ω'] (Fin.forall_fin_two.2 ⟨⟨o, f⟩, o', f'⟩) (fun x q => by
    obtain ⟨u, u1, t, t1, rfl⟩ := Submodule.mem_sup.1 q.2
    simp [-map_add, g _ ⟨q.1, add_mem u1 (l (e.ge ⟨t1, add_sub_cancel_left u t ▸ sub_mem (Submodule.mem_sup_right q.1)
      (Submodule.mem_sup_left u1)⟩))⟩]) b p.1
  simpa [add_neg_eq_zero] using this

end PureShimura.BinaryPolynomialImpl.subringInProof_7
