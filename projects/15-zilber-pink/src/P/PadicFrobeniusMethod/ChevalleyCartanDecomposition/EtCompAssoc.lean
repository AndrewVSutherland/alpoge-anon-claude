import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.GSpanSingletonLeSpanSingleton
import P.PadicFrobeniusMethod.ChevalleyCartanDecomposition.CanonicalHeights

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
open Matrix PadicFrobenius PadicFrobenius.FrobeniusMatrices
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
open Lie (IsUnitCondition)
open ChevalleyGroups (G submoduleInProof_7 StdIsUnitSepData)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ : ChevalleyGroups.LtImpl l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : FlipCondition n A}
variable {T : Type} [CommRing T] {i : A →+* B} {φ : A →+* A} {ψ : B →+* B} {χ : T →+* T}

theorem pm (f : A →+* B) : idealValuationSubring p A ≤ (idealValuationSubring p B).comap f := (Ideal.span_singleton_le_iff_mem _).2 (by
  rw [Ideal.mem_comap, map_natCast]; exact Ideal.mem_span_singleton_self _)
theorem primrecGtEncode (z : (p : B) = 0) (f : A →+* B) : ∀ a ∈ idealValuationSubring p A, f a = 0 := fun a g => by simpa [idealValuationSubring, z] using pm f g
theorem ringHomInProof : EtaleIdealCondition p (RingHom.id A) := ⟨.id _, .of_bijective Function.bijective_id, rfl⟩
theorem ringHomEtale {i' : B →+* T} (h : EtaleIdealCondition p i) (h' : EtaleIdealCondition p i') : EtaleIdealCondition p (i'.comp i) :=
  let ⟨f, a, b⟩ := h; let ⟨f', a', b'⟩ := h'
  ⟨f'.comp f, RingHom.Etale.stableUnderComposition f f' a a', by
    rw [RingHom.comp_assoc, b, ← RingHom.comp_assoc, b', RingHom.comp_assoc]⟩
theorem liftEqEval_2 (l : Lift p φ) (i : A →+* B) (x) : mk (idealValuationSubring p B) (i (φ x)) = mk _ (i x) ^ p := by
  rw [← map_pow, ← map_pow, Ideal.Quotient.eq, ← map_sub]; exact pm i (l x)
theorem zIdentity_72 (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (P : IsRegularIsAdicCompleteCondition p B) (e : EtaleIdealCondition p i) (Q : IsRegularIsAdicCompleteCondition p T) {z z' : B →+* T} (h : z.comp i = z'.comp i)
    (h' : (mk (idealValuationSubring p T)).comp z = (mk _).comp z') : z = z' :=
  (el p _ _ T i hp P e _ Q.2 (Ideal.mem_span_singleton_self _) (z'.comp i) ((mk _).comp z') rfl).unique ⟨h', h⟩ ⟨rfl, rfl⟩
theorem zIdentityRingHomEq (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (P : IsRegularIsAdicCompleteCondition p B) (e : EtaleIdealCondition p i) (Q : IsRegularIsAdicCompleteCondition p T) (l : Lift p ψ) (l' : Lift p χ)
    (c : ψ.comp i = i.comp φ) {z : B →+* T} (c' : χ.comp (z.comp i) = (z.comp i).comp φ) : χ.comp z = z.comp ψ :=
  zIdentity_72 el hp P e Q (c'.trans (congrArg z.comp c).symm)
    (RingHom.ext fun x => (liftEqEval_2 l' (RingHom.id T) (z x)).trans (liftEqEval_2 l z x).symm)
theorem liftIdentity_32 (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (P : IsRegularIsAdicCompleteCondition p B) (e : EtaleIdealCondition p i) (l : Lift p φ) : ∃ ψ, Lift p ψ ∧ ψ.comp i = i.comp φ :=
  let ⟨ψ, ⟨a, b⟩, _⟩ := el p _ _ B i hp P e _ P.2 (Ideal.mem_span_singleton_self _) (i.comp φ) ((canonicalHeights_5 hp spanEqZero_18).comp (mk _))
    (RingHom.ext fun x => (liftEqEval_2 l i x).symm)
  ⟨ψ, fun x => Ideal.Quotient.eq.1 ((DFunLike.congr_fun a x).trans (map_pow (mk _) x p).symm), b⟩
theorem up (ex : SubmonoidSubmoduleCondition) (P : IsRegularIsAdicCompleteCondition p A) {f : A ⧸ idealValuationSubring p A →+* T} (e : f.Etale) (singleMembership : f.Finite) : ∃ (B : Type) (_ : CommRing B) (i : A →+* B)
    (q : B →+* T) (r : T →+* B ⧸ idealValuationSubring p B), IsRegularIsAdicCompleteCondition p B ∧ EtaleIdealCondition p i ∧ i.Finite ∧ Function.Surjective q ∧ q.comp i = f.comp (mk _) ∧
      r.comp q = mk _ := by
  obtain ⟨B, _, i, q, Q, s, k, c⟩ := ex p A T f P.1 e
  let E : (B ⧸ idealValuationSubring p B) ≃+* T := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  have aevalIff_2 : E.symm.toRingHom.comp q = mk _ := RingHom.ext fun x => E.symm_apply_apply (mk _ x)
  have t : (E.symm.toRingHom.comp f).comp (mk _) = (mk _).comp i := by rw [RingHom.comp_assoc, ← c, ← RingHom.comp_assoc, aevalIff_2]
  exact ⟨B, _, i, q, _, Q, ⟨_, RingHom.Etale.stableUnderComposition _ _ e (.of_bijective E.symm.bijective), t⟩, toAlgebraSpan i P.2 Q.2
    (t ▸ ((RingHom.Finite.of_surjective _ E.symm.surjective).comp singleMembership).comp (.of_surjective _ Ideal.Quotient.mk_surjective)), s, c, aevalIff_2⟩

structure addSubgroupInProof (p : ℕ) (H : SingleSubmoduleSpanCoprimeData n l) (Λ : ChevalleyGroups.LtImpl l) (φ : A →+* A) (u : FlipCondition n A) (j k : ℕ) (i : A →+* B) (ψ : B →+* B) (h : FlipCondition n B) :
    Prop where
  pad : IsRegularIsAdicCompleteCondition p B
  etaleLam : EtaleIdealCondition p i
  fin : i.Finite
  natDegreeEqQ : Lift p ψ
  mvPolynomialNeAeval : ψ.comp i = i.comp φ
  aut : DerivationSubmoduleDiagonalCondition H Λ h
  one : affineHeightIdeal p j h 1
  eq : affineHeightIdeal p k (h.map ψ * u.map i) h
  surjectiveMulVec : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 →
    ∃ f' : B →+* F, f'.comp i = f ∧ h.map f' ∈ G H ⊤ (⊤ : Subring F)
  un : ∀ (T : Type) [CommRing T] χ (y : A →+* T) ε, IsRegularIsAdicCompleteCondition p T → Lift p χ → χ.comp y = y.comp φ → DerivationSubmoduleDiagonalCondition H Λ ε → affineHeightIdeal p j ε 1 →
    affineHeightIdeal p k (ε.map χ * u.map y) ε → ∃! z : B →+* T, z.comp i = y ∧ affineHeightIdeal p k (h.map z) ε
theorem oneIdentity_15 (f : A →+* B) : (1 : FlipCondition n A).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
theorem addSubgroupInProof.comp (el : IdealIsAdicCompleteCondition) (hp : p.Prime) {u h u' h'} {i' : B →+* T} (a : addSubgroupInProof p H Λ φ u 0 k i ψ h) (b : addSubgroupInProof p H Λ ψ u' k (k + 1) i' χ h')
    (e : u' * h = h.map ψ * u.map i) : addSubgroupInProof p H Λ φ u 0 (k + 1) (i'.comp i) χ (h' * h.map i') := by
  have t : ∀ {S : Type} [CommRing S] {χ : S →+* S} {z : B →+* S} (ε : FlipCondition n S), χ.comp z = z.comp ψ →
      (ε * h.map z).map χ * u.map (z.comp i) = ε.map χ * u'.map z * h.map z := fun {S} _ χ z ε c => by
    have : (h.map z).map χ = (h.map ψ).map z := Matrix.ext fun _ _ => DFunLike.congr_fun c _
    rw [Matrix.map_mul, mul_assoc, mul_assoc, ← Matrix.map_mul (f := z), e, Matrix.map_mul, this]; rfl
  refine ⟨b.pad, ringHomEtale a.etaleLam b.etaleLam, b.fin.comp a.fin, b.natDegreeEqQ, (congrArg (·.comp i) b.mvPolynomialNeAeval).trans (congrArg i'.comp a.mvPolynomialNeAeval),
    addMemIsUnitNonsingInvIff b.aut (aevalIdentity_7 a.aut _), idealMemSpanSingleton, t h' b.mvPolynomialNeAeval ▸ mulEqLinearMap b.eq spanIffG_3, fun F _ _ f z => ?_, fun S _ χ y ε P l c v _ w => ?_⟩
  · obtain ⟨f, rfl, x⟩ := a.surjectiveMulVec F f z
    obtain ⟨f, rfl, x'⟩ := b.surjectiveMulVec F f z
    exact ⟨f, rfl, by rw [Matrix.map_mul]; exact mul_mem x' x⟩
  obtain ⟨z, ⟨rfl, z2Impl⟩, elimMvPolynomial⟩ := a.un S χ y ε P l c v idealMemSpanSingleton (idealSpanSingletonLeSpanSingleton k.le_succ w)
  have c' := zIdentityRingHomEq el hp a.pad a.etaleLam P a.natDegreeEqQ l a.mvPolynomialNeAeval c
  have az := aevalIdentity_7 a.aut z
  obtain ⟨ε, v', rfl⟩ : ∃ ε', DerivationSubmoduleDiagonalCondition H Λ ε' ∧ ε' * h.map z = ε := ⟨_, addMemIsUnitNonsingInvIff v (isAlgebraicValuation az), nonsing_inv_mul_cancel_right _ _ (analyticAtGtDet az)⟩
  rw [t ε c'] at w
  obtain ⟨z', ⟨y1Impl, y2⟩, hLogBound_4⟩ := b.un S χ z ε P l c' v' (mulNonsingInvCancelRightMatrix (analyticAtGtDet az) (by rw [one_mul]; exact spanIffG z2Impl)) (mulNonsingInvCancelRightMatrix (analyticAtGtDet az) w)
  refine ⟨z', ⟨congrArg (·.comp i) y1Impl, by rw [Matrix.map_mul]; exact mulEqLinearMap y2 (y1Impl ▸ spanIffG_3)⟩, fun kInProof_2 ⟨x1, x2Impl⟩ => ?_⟩
  rw [Matrix.map_mul] at x2Impl
  have o := mulEqLinearMap (sumIdentity_24 b.one kInProof_2) (spanIffG_3 (g := (h.map i').map kInProof_2))
  rw [oneIdentity_15, one_mul] at o
  obtain rfl : kInProof_2.comp i' = z := elimMvPolynomial _ ⟨x1, gInProof_2 (spanIffG o) (idealSpanSingletonLeSpanSingleton k.le_succ x2Impl)⟩
  exact hLogBound_4 _ ⟨rfl, mulNonsingInvCancelRightMatrix (analyticAtGtDet az) x2Impl⟩

def subIsSymm (p k c : ℕ) (v : FlipCondition n A) : FlipCondition n A := (c : A) • 1 + (p : A) ^ k • v
theorem matrixOneApplyEq_2 (v : FlipCondition n A) (f : A →+* B) : (subIsSymm p k c v).map f = subIsSymm p k c (v.map f) := Matrix.ext fun a b => by
  simp [subIsSymm, one_apply, apply_ite f]
theorem addIff_43 (r : IsRegular (p : A)) : affineHeightIdeal p (k + 1) (subIsSymm p k c g) (subIsSymm p k c g') ↔ g.map (mk (idealValuationSubring p A)) = g'.map (mk _) := by
  refine (forall₂_congr fun a b => ?_).trans Matrix.ext_iff
  rw [subIsSymm, subIsSymm, add_sub_add_left_eq_sub, ← smul_sub]
  exact (spanIff_3 r).trans Ideal.Quotient.eq.symm
theorem rel (ex : SubmonoidSubmoduleCondition) (el : IdealIsAdicCompleteCondition) (hp : p.Prime) (γ : StdIsUnitSepData H A) (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ) {ι : Type} [Finite ι]
    (e : ∀ (T : Type) [CommRing T], FlipCondition n T → ι → FlipCondition n T)
    (nat : ∀ (T T' : Type) [CommRing T] [CommRing T'] (f : T →+* T') v s, e T' (v.map f) s = (e T v s).map f)
    {u u₀ u₁ w : FlipCondition n A} (mvPolynomialEqDet : u₀ * u₁ = 1)
    (st : ∀ (T : Type) [CommRing T] (y : A →+* T) v, (p : T) = 0 → (∀ s, e T v s = 0) → ∀ s, e T (v * u₀.map y + w.map y) s = 0)
    (ms : ∀ (T : Type) [CommRing T] (y : A →+* T) v, affineHeightIdeal p (k + 1) (subIsSymm p k c v * u.map y) (subIsSymm p k c (v * u₀.map y + w.map y)))
    (xa : ∀ (T : Type) [CommRing T] (v : FlipCondition n T), StdIsUnitSepData H T → IsRegularIsAdicCompleteCondition p T →
      (DerivationSubmoduleDiagonalCondition H Λ ((subIsSymm p k c v).map (mk (span {(p : T) ^ (k + 1)}))) ↔ ∀ s, e _ (v.map (mk (idealValuationSubring p T))) s = 0))
    (one : ∀ (T : Type) [CommRing T], affineHeightIdeal p k 1 ((c : T) • (1 : FlipCondition n T)))
    (surjectiveMulVec : ∀ (F : Type) [Field F] [IsAlgClosed F] (f : A →+* F), (p : F) = 0 → ∃ v, (∀ s, e F v s = 0) ∧
      v.map (· ^ p) * u₀.map f + w.map f = v ∧ subIsSymm p k c v ∈ G H ⊤ (⊤ : Subring F)) :
    ∃ (B : Type) (_ : CommRing B) (i : A →+* B) (ψ : B →+* B) (h : FlipCondition n B), addSubgroupInProof p H Λ φ u k (k + 1) i ψ h := by
  obtain ⟨B₀, _, f, h₀, etaleLam, singleMembership, x0, e0, un⟩ := existsMatrixEtale hp spanEqZero_18 e nat (u := u₀.map (mk _)) (u' := u₁.map (mk _)) (w := w.map (mk _))
    (by rw [← Matrix.map_mul, mvPolynomialEqDet, oneIdentity_15]) fun T _ y v => st T (y.comp (mk _)) v (valueEqZero_749 spanEqZero_18 y)
  obtain ⟨B, _, i, q, r, Q, et', hSubalgebraEqIffFg, sq, submoduleMatrix_20, aevalIff_2⟩ := up ex P etaleLam singleMembership
  obtain ⟨ψ, submoduleInProof_684, actionInProof_13⟩ := liftIdentity_32 el hp Q et' l
  obtain ⟨v, rfl⟩ : ∃ v : FlipCondition n B, v.map q = h₀ := by
    choose t ht using fun a b => sq (h₀ a b)
    exact ⟨of t, Matrix.ext ht⟩
  have subIffIdeal : v.map (mk (idealValuationSubring p B)) = (v.map q).map r := by rw [← aevalIff_2]; rfl
  obtain ⟨h, decreasingByInProof, hh⟩ := existsSpanIdeal (γ.map i) Q ((xa B v (γ.map i) Q).2 fun s => by rw [subIffIdeal, nat, x0, Matrix.map_zero _ (map_zero _)])
  have kkImpl : ∀ {T : Type} [CommRing T] {χ : T →+* T} (y : A →+* T) {ε x : FlipCondition n T}, IsRegularIsAdicCompleteCondition p T → Lift p χ → affineHeightIdeal p (k + 1) ε (subIsSymm p k c x) →
      (affineHeightIdeal p (k + 1) (ε.map χ * u.map y) ε ↔ (x.map (mk (idealValuationSubring p T))).map (· ^ p) * u₀.map ((mk _).comp y) + w.map ((mk _).comp y) =
        x.map (mk _)) := fun {T} _ χ y ε x P l a => by
    have b := gInProof_2 (mulEqLinearMap (matrixOneApplyEq_2 x χ ▸ sumIdentity_24 a χ) spanIffG_3) (ms T y _)
    have : (x.map χ).map (mk (idealValuationSubring p T)) = (x.map (mk (idealValuationSubring p T))).map (· ^ p) := Matrix.ext fun _ _ => liftEqEval_2 l (RingHom.id T) _
    rw [spanIff_2, spanIff_2.1 b, spanIff_2.1 a, ← spanIff_2, addIff_43 P.1, Matrix.map_add _ (map_add _), Matrix.map_mul, this]; rfl
  refine ⟨B, _, i, ψ, h, Q, et', hSubalgebraEqIffFg, submoduleInProof_684, actionInProof_13, decreasingByInProof, gInProof_2 (idealSpanSingletonLeSpanSingleton k.le_succ hh) (gInProof_2 (adjugateIdentity_2.2 ⟨v, rfl⟩) (spanIffG (one B))),
    (kkImpl i Q submoduleInProof_684 hh).2 ?_, fun F _ _ y z => ?_, fun T _ χ y ε Q' l' _ a o b => ?_⟩
  · have := uEqSubmodule (u := u₀) (w := w) (y := f.comp (mk _)) e0 r
    rwa [← submoduleMatrix_20, ← RingHom.comp_assoc, aevalIff_2, ← subIffIdeal] at this
  · obtain ⟨x, x1, x2Impl, powBoundInProof_2⟩ := surjectiveMulVec F y z
    obtain ⟨s, ⟨s1, s2⟩, -⟩ := un F (Ideal.Quotient.lift _ y (primrecGtEncode z y)) x x1 x2Impl
    exact ⟨s.comp q, by rw [RingHom.comp_assoc, submoduleMatrix_20, ← RingHom.comp_assoc, s1]; rfl,
      by rw [matrixSubEqZeroEq hh z, matrixOneApplyEq_2]; exact (congrArg (subIsSymm p k c) s2).symm ▸ powBoundInProof_2⟩
  obtain ⟨x, rfl⟩ : ∃ x, ε = subIsSymm p k c x := adjugateIdentity_2.1 (gInProof_2 o (one T))
  obtain ⟨s, ⟨s1, s2⟩, injectiveIdentity⟩ := un _ (Ideal.quotientMap _ y (pm y)) _ ((xa T x (γ.map y) Q').1 (aevalIdentity_7 a _)) ((kkImpl y Q' l' spanIffG_3).1 b)
  obtain ⟨z, ⟨z1Impl, z2Impl⟩, elimMvPolynomial⟩ := el p _ _ T i hp Q et' _ Q'.2 (Ideal.mem_span_singleton_self _) y (s.comp q)
    (by rw [RingHom.comp_assoc, submoduleMatrix_20, ← RingHom.comp_assoc, s1]; rfl)
  have t : ∀ z : B →+* T, affineHeightIdeal p (k + 1) (h.map z) (subIsSymm p k c x) ↔ v.map ((mk (idealValuationSubring p T)).comp z) = x.map (mk _) := fun z => by
    rw [spanIff_2, spanIff_2.1 (sumIdentity_24 hh z), ← spanIff_2, matrixOneApplyEq_2, addIff_43 Q'.1]; rfl
  refine ⟨z, ⟨z2Impl, (t z).2 (by rw [z1Impl]; exact s2)⟩, fun z' ⟨y1Impl, y2⟩ => elimMvPolynomial _ ⟨?_, y1Impl⟩⟩
  have m : ((Ideal.quotientMap _ z' (pm z')).comp r).comp q = (mk (idealValuationSubring p T)).comp z' := by rw [RingHom.comp_assoc, aevalIff_2]; rfl
  rw [← m, injectiveIdentity ((Ideal.quotientMap _ z' (pm z')).comp r) ⟨Ideal.Quotient.ringHom_ext ?_, (congrArg (fun f : B →+* _ => v.map f) m).trans ((t z').1 y2)⟩]
  rw [RingHom.comp_assoc, ← submoduleMatrix_20, ← RingHom.comp_assoc, m, RingHom.comp_assoc, y1Impl]; rfl

end PureShimura.PadicEtaleCharts.GMemOfEqOfMemTheory
