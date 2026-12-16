import P.IntegralShimuraModels.IntegralAffineCharts.MatMultiset

set_option autoImplicit false
noncomputable section
namespace PureShimura.IntegralAffineCharts.logLeSubmodule
open PureShimura.matrixInProof_3 DetIdentityAlgAlgebraicNumbersToData Subring
open GradedRingModels (subgroupInProof SubgroupMatRangeMatData Is)
open GradedRingModels.subgroupInProof (injectiveInProof_4 isFractionRingRingEquivOfRingEquivEq smulInvSmulMulIdentityEq mulIdentity_26 fIdentity_3 totalDegreeLeC diagonalIdentity matrixInProof_130 matrixAlgebraMap matrixGam gamEqMonomial gamEqF gEqZero_2 fIdentity_2 subgroupRingAut)
open IntegralLieConnections (Val)
open MBImpl (MatrixZModCondition)
variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {s : DepTauCardDepData} {K : dualNumber} {T : subgroupInProof} {o : SubgroupMatRangeMatData T D} {m : T.AlgebraicNumbersMatrixIntermediate} {ε : m.κ ≃ Fin (C.r 3)} {W : DetIdentityAlgAlgebraicNumbersToData D C s K}
  {ψ : W.F ≃+* T.F} {f f' z : T.R} {j j' M : ℕ} {g : T.G} {x : T.X} {a b : W.F} {i : Fin (C.r 3)} {e : T.R →+* W.F}
  {V : ValuationSubring ℂ} {A : Subgroup T.G} {y : MatrixMvPolynomialCondition D.n ℝ}

section
open TensorProduct
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B'] {f : A →+* B} {g : A' →+* B'} (p : A →+* A') (q : B →+* B')
  (c : g.comp p = q.comp f) (ex : ∀ (X : Type) [CommRing X] (u : A' →+* X) (v : B →+* X), u.comp p = v.comp f →
    ∃ w : B' →+* X, w.comp g = u ∧ w.comp q = v) (un : ∀ w : B' →+* B', w.comp g = g → w.comp q = q → w = .id _)
include c ex un
theorem push (h : f.Etale ∧ f.Finite) : g.Etale ∧ g.Finite := by
  let := f.toAlgebra; let := p.toAlgebra; let := g.toAlgebra; let := (g.comp p).toAlgebra
  have : IsScalarTower A A' B' := .of_algebraMap_eq' rfl
  have : Algebra.Etale A B := h.1
  have : Module.Finite A B := h.2
  let l : A' ⊗[A] B →ₐ[A'] B' := Algebra.TensorProduct.lift (Algebra.ofId _ _) ⟨q, fun a => (RingHom.congr_fun c a).symm⟩ fun _ _ => .all _ _
  have e : ∀ a b, l (a ⊗ₜ b) = g a * q b := fun _ _ => rfl
  obtain ⟨w, a, b⟩ := ex (A' ⊗[A] B) _ _ Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap
  replace a : ∀ x, w (g x) = x ⊗ₜ 1 := RingHom.congr_fun a
  replace b : ∀ x, w (q x) = 1 ⊗ₜ x := RingHom.congr_fun b
  let E : A' ⊗[A] B ≃ₐ[A'] B' := .ofBijective l ⟨Function.LeftInverse.injective (g := w) fun x => x.inductionOn (motive := fun x => w (l x) = x)
    (fun x y => by simp [e, a, b]) fun x y r s => by rw [map_add, map_add, r, s], Function.RightInverse.surjective (g := w)
    (RingHom.congr_fun (un (l.toRingHom.comp w) (RingHom.ext fun x => by simp [e, a]) (RingHom.ext fun x => by simp [e, b])))⟩
  exact ⟨Algebra.Etale.of_equiv E, Module.Finite.equiv E.toLinearEquiv⟩
theorem etaleInProof_12 {a : A} (i : IsUnit (p a)) (h : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) :
    g.Etale ∧ g.Finite := by
  have i' : IsUnit (q (f a)) := (RingHom.congr_fun c a : g _ = q _) ▸ i.map g
  have r : (Localization.awayMap f a).comp (algebraMap _ _) = (algebraMap _ _).comp f := RingHom.ext (distLeAdd.T.localizationEqAlgebraMap f a)
  have r1 := IsLocalization.Away.lift_comp (S := Localization.Away a) a i
  have r2 := IsLocalization.Away.lift_comp (S := Localization.Away (f a)) (f a) i'
  refine push (IsLocalization.Away.lift a i) (IsLocalization.Away.lift (f a) i') (IsLocalization.ringHom_ext (.powers a) ?_)
    (fun X _ u v k => ?_) (fun w u v => un w u (by rw [← r2, ← RingHom.comp_assoc, v])) h
  · rw [RingHom.comp_assoc, RingHom.comp_assoc, r, r1, ← RingHom.comp_assoc, r2, c]
  · obtain ⟨w, b, b'⟩ := ex X u (v.comp (algebraMap _ _)) (by rw [RingHom.comp_assoc, ← r, ← RingHom.comp_assoc, ← k, RingHom.comp_assoc, r1])
    exact ⟨w, b, IsLocalization.ringHom_ext (.powers (f a)) (by rw [RingHom.comp_assoc, r2, b'])⟩
omit c ex un
theorem inclusionEtale_4 {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} (p : A →+* Z) (q : B →+* Y) (sp : Function.Surjective p)
    (sq : Function.Surjective q) (subringInProof_19 : Z ≤ Y) (c : ∀ a, (q (f a)).1 = p a) (ker : ∀ (X : Type) [CommRing X] (w : B →+* X),
      (∀ a, p a = 1 → w (f a) = 1) → RingHom.ker q ≤ RingHom.ker w) (hz : h ∈ Z) (n : h ≠ 0) (e : S = subringInProof_25 Z h hz) (e' : S' = subringInProof_25 Y h (subringInProof_19 hz))
    (l : S ≤ S') (logDetEqMax : Z ≤ S) (hu : IsUnit (inclusion logDetEqMax ⟨h, hz⟩)) {a : A} (i : IsUnit (((inclusion logDetEqMax).comp p) a))
    (E : (Localization.awayMap f a).Etale ∧ (Localization.awayMap f a).Finite) : (inclusion l).Etale ∧ (inclusion l).Finite := by
  have spanUniv_3 : Y ≤ S' := e' ▸ sLeSubring _
  let := (inclusion logDetEqMax).toAlgebra
  let := (inclusion spanUniv_3).toAlgebra
  have := letIInProof_27 hz n e logDetEqMax
  have := letIInProof_27 _ n e' spanUniv_3
  refine etaleInProof_12 _ ((inclusion spanUniv_3).comp q) (RingHom.ext fun a => Subtype.ext (c a).symm) (fun X _ u w r => ?_) (fun w _ r =>
    IsLocalization.ringHom_ext (.powers (⟨h, subringInProof_19 hz⟩ : Y)) (RingHom.ext (sq.forall.2 (RingHom.congr_fun r)))) i E
  replace r : ∀ a, u (inclusion logDetEqMax (p a)) = w (f a) := RingHom.congr_fun r
  have k := ker X w fun a k => by rw [← r, k, map_one, map_one]
  obtain ⟨w₀, e₀⟩ : ∃ w₀ : Y →+* X, ∀ b, w₀ (q b) = w b := ⟨q.liftOfSurjective sq ⟨w, k⟩, q.liftOfRightInverse_comp_apply _ _ ⟨w, k⟩⟩
  have e₁ : ∀ a, w₀ (inclusion subringInProof_19 a) = u (inclusion logDetEqMax a) := sp.forall.2 fun a => by
    rw [r, ← e₀]; exact congrArg w₀ (Subtype.ext (c a).symm)
  obtain ⟨w₁, r'⟩ := inclusionIdentity (subringInProof_19 hz) n e' spanUniv_3 w₀ ((e₁ ⟨_, hz⟩ : w₀ ⟨_, subringInProof_19 hz⟩ = _).symm ▸ hu.map u)
  exact ⟨w₁, IsLocalization.ringHom_ext (.powers (⟨h, hz⟩ : Z)) (RingHom.ext fun a => (RingHom.congr_fun r' (inclusion subringInProof_19 a)).trans (e₁ a)),
    RingHom.ext fun b => (RingHom.congr_fun r' (q b)).trans (e₀ b)⟩
theorem inclusionEtale_5 {F : Type} [Field F] {Z Y S S' : Subring F} {h : F} {P Q : Subring A} (e : A →+* F) (le : P ≤ Q)
    (p : ∀ a, a ∈ Z ↔ ∃ b ∈ P, e b = a) (q : ∀ a, a ∈ Y ↔ ∃ b ∈ Q, e b = a) (subringInProof_19 : Z ≤ Y) (ker : ∀ (X : Type) [CommRing X] (w : Q →+* X),
      (∀ a k, e a = 1 → w ⟨a, le k⟩ = 1) → ∀ b : Q, e b = 0 → w b = 0) (hz : h ∈ Z) (n : h ≠ 0) (r : S = subringInProof_25 Z h hz)
    (r' : S' = subringInProof_25 Y h (subringInProof_19 hz)) (l : S ≤ S') (u : P →+* S) (v : ∀ a, (u a).1 = e a) {a : P} (i : IsUnit (u a))
    (E : (Localization.awayMap (inclusion le) a).Etale ∧ (Localization.awayMap (inclusion le) a).Finite) :
    (inclusion l).Etale ∧ (inclusion l).Finite :=
  inclusionEtale_4 (e.restrict P Z fun a k => (p _).2 ⟨a, k, rfl⟩) (e.restrict Q Y fun a k => (q _).2 ⟨a, k, rfl⟩)
    (fun a => let ⟨b, k, w⟩ := (p _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) (fun a => let ⟨b, k, w⟩ := (q _).1 a.2; ⟨⟨b, k⟩, Subtype.ext w⟩) subringInProof_19
    (fun _ => rfl) (fun X _ w k b c => ker X w (fun a c c' => k ⟨a, c⟩ (Subtype.ext c')) b (congrArg Subtype.val c)) hz n r r' l
    (r ▸ sLeSubring _) (.of_mul_eq_one ⟨_, r ▸ subringMembership_10 hz⟩ (Subtype.ext (mul_inv_cancel₀ n))) ((congrArg IsUnit (Subtype.ext (v a))).mp i) E
end
open MvPolynomial NumberField
theorem toSubringMembership_10 (h : ∀ (a : 𝓞 K) (c : AlgebraicNumbersImpl), c.1 = (a : K) → W.κ a = algebraMap _ _ c) (a : 𝓞 K) : W.κ a ∈ coeffEqSupport W.F V.toSubring := by
  have k : IsIntegral ℤ ((a : K) : ℂ) := a.isIntegral_coe.map K.val.toRingHom.toIntAlgHom
  obtain ⟨w, r⟩ := IsIntegrallyClosed.isIntegral_iff.1 (k.tower_top (A := V))
  rw [h a ⟨_, mem_algebraicClosure_iff'.2 k.tower_top⟩ rfl]
  exact supportedMembership ((congrArg (· ∈ V) r).mp w.2)
theorem completionEqU {N : ℕ} (n : V.valuation N = 1) : (N : W.F)⁻¹ ∈ coeffEqSupport W.F V.toSubring :=
  ⟨(N : AlgebraicNumbersImpl)⁻¹, (V.valuation_le_one_iff _).1 (by simp [n]), by simp⟩
theorem mvPolynomialIdentity_25 (c : m.κ →₀ ℕ) : (∏ l ∈ c.support, (⟨_, m.lamMembership V l⟩ : m.A V ⊤) ^ c l).1 = m.optionEquivLeftEqZero c := by simp; rfl
theorem finrankBound_38 (h : MatrixIffCondition ψ (m.z (ε.symm i)) e) {X : Type} [CommRing X] (w : m.B V A →+* X) (k) (r : w ⟨m.z (ε.symm i), k⟩ = 1)
    (b : m.B V A) (u : e b = 0) : w b = 0 := by
  obtain ⟨N, b', d, r'⟩ := evalDistinct_2 (fun _ => GradedRingModels.subgroupInProof.AlgebraicNumbersMatrixIntermediate.gamMembership) ⟨_, k⟩ (m.z1Impl _) b
  obtain rfl : b' = 0 := Subtype.ext (injectiveInProof_4 (((h.iff d).2 ((r' _ (e.comp (Subring.subtype _)) (h.ackMembership (m.z1Impl _))).trans u)).symm.trans (by simp)))
  rw [← r' _ w r, map_zero]
theorem etaleLam (t : periodPair_4 o m ε W ψ) {l N : ℕ} {H : SubgroupZModCondition.SingleSubmoduleSpanCoprimeData s.N l} (fin : PrimrecPrimrecRelCondition (FinFiniteDimensionalAlgebraicData.fin (W := W) (H := H) (N := N)))
    (gen : PrimrecPrimrecRelCondition (FinFiniteDimensionalAlgebraicData.gen (W := W) (H := H) (N := N))) (v : PrimesPminLogPminData M) (n : V.valuation N = 1) (L : MatrixZModCondition (D' := D) o 1 M A) (E : m.Et V A) :
    W.Et V.toSubring M := fun j => by
  obtain ⟨g1, g2, -, T₀, hT, natDegreeBound⟩ := gen j
  obtain ⟨le, E⟩ := E
  have sl : ∀ {S}, W.S j ≤ S ↔ ((∀ a, W.κ a ∈ S) ∧ ∀ l, W.f (W.i j) l ∈ S) ∧ (N : W.F)⁻¹ ∈ S ∧ (W.h (W.i j) j 1)⁻¹ ∈ S := by
    intro S
    rw [g1, closure_le]
    simp only [Set.union_subset_iff, Set.range_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  have s0 := sl.1 le_rfl
  generalize W.i j = i at *
  have natDegreeBound : ∀ l, l = i ∨ l ∈ T₀ → X l ∣ W.U j := fun l k => k.elim (fun k => k ▸ (dvd_mul_right _ _).trans natDegreeBound) fun k =>
    ((Finset.dvd_prod_of_mem _ k).mul_left _).trans natDegreeBound
  obtain ⟨e, h⟩ := inlEqOne (i := i) t fun k => let ⟨_, u⟩ := natDegreeBound _ (.inl rfl); g2 (by simp [DetIdentityAlgAlgebraicNumbersToData.h, u, k])
  have zeroLocusGt : coeffEqSupport W.F V.toSubring ≤ W.Z V.toSubring i := le_sup_left
  have mulLeCast : ∀ a, W.κ a ∈ W.Z V.toSubring i := fun a => zeroLocusGt (toSubringMembership_10 fin.2.2.2 a)
  have hz : W.h i j 1 ∈ W.Z V.toSubring i := evalBoundInProof_2 mulLeCast leSupRightSubsetClosureMem _
  have subringInProof_19 : W.Z V.toSubring i ≤ W.B V.toSubring M i := fun a u => let ⟨_, f, p, _, r⟩ := matrixEqA_5 t h u; r ▸ toSubringValuationBound t h v L f (le p)
  have logDetEqMax : W.Z V.toSubring i ≤ W.S j ⊔ coeffEqSupport W.F V.toSubring := sBound_2 le_sup_right fun l => le_sup_left (a := W.S j) (s0.1.2 l)
  have mulBoundInProof : W.S j ≤ subringInProof_25 _ _ hz := sl.2 ⟨⟨fun a => sLeSubring _ (mulLeCast a), fun l => sLeSubring _ (leSupRightSubsetClosureMem l)⟩,
    sLeSubring _ (zeroLocusGt (completionEqU n)), subringMembership_10 _⟩
  have e1 := le_antisymm (sup_le mulBoundInProof (zeroLocusGt.trans (sLeSubring hz))) (subringBound _ g2 logDetEqMax (le_sup_left (a := W.S j) s0.2.2))
  have e2 := le_antisymm (sup_le (fun _ k => (mulBoundInProof k).imp fun _ => @subringInProof_19 _) (sLeSubring (subringInProof_19 hz)))
    (subringBound _ g2 le_sup_right (le_sup_left (a := W.S j) s0.2.2))
  obtain ⟨p, epImpl⟩ : ∃ p : m.A V ⊤ →+* ↥(W.S j ⊔ coeffEqSupport W.F V.toSubring), ∀ a, (p a).1 = e a :=
    ⟨e.restrict _ _ fun a k => logDetEqMax (toSubringMembership_6 t h a k), fun _ => rfl⟩
  obtain ⟨c, k, u⟩ := aevalIdentity_3 t hT i (m.A V ⊤).subtype Subtype.val_injective (⟨_, m.lamMembership V ·⟩) (fun _ => rfl) p fun l k => by
    obtain ⟨P, r⟩ := natDegreeBound l k
    refine .of_mul_eq_one ⟨_, mul_mem (logDetEqMax (evalBoundInProof_2 mulLeCast leSupRightSubsetClosureMem P)) (le_sup_left (a := W.S j) s0.2.2)⟩ (Subtype.ext ?_)
    rw [Subring.coe_mul, epImpl, injRangeIdentityEq t h, ← mul_assoc, Subring.coe_one, mul_inv_eq_one₀ g2, DetIdentityAlgAlgebraicNumbersToData.h, r, eval₂_mul, eval₂_X]; rfl
  refine ⟨sup_le_sup_left (zeroLocusGt.trans subringInProof_19) _, inclusionEtale_5 e le
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := matrixEqA_5 t h k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ toSubringMembership_6 t h f b⟩)
    (fun _ => ⟨fun k => let ⟨_, f, b, _, r⟩ := toSubringMatrix t h v L k; ⟨f, b, r⟩, fun ⟨f, b, r⟩ => r ▸ toSubringValuationBound t h v L f b⟩) subringInProof_19
    (fun X _ w r => finrankBound_38 h w _ (r _ (m.lamMembership V _) (h.ackMembership (m.z1Impl _)))) hz g2 e1 e2 _ p epImpl ?_ (E c k _ (mvPolynomialIdentity_25 c))⟩
  rw [map_prod]
  exact IsUnit.prod_iff.2 fun l k => by rw [map_pow]; exact (u l k).pow _
theorem mulLeAck : BallEncardCondition := fun _ _ _ _ _ o _ _ _ _ _ H N t fin gen =>
  ⟨fun M v => let ⟨_, L⟩ := existsSubMembershipMat o M; etaleLam (V := ⊤) (H := H) t fin gen v (((⊤ : ValuationSubring ℂ).valuation_eq_one_iff ⟨N, trivial⟩).1
    (.of_mul_eq_one ⟨(N : ℂ)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 fin.2.2.1.ne'))))) L (subringSubMembership t.is.1 v L).valuationMembership,
    fun _ _ _ => etaleLam (H := H) t fin gen⟩

end PureShimura.IntegralAffineCharts.logLeSubmodule
