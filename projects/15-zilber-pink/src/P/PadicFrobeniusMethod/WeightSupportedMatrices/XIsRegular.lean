import P.PadicFrobeniusMethod.FrobeniusLiftConnections.SubmoduleSubmonoidEnd
import P.PadicFrobeniusMethod.FrobeniusDeformations.RelativeInequalityAt
import P.PadicFrobeniusMethod.WeightSupportedMatrices.StdSubmonoid

set_option autoImplicit false
noncomputable section
namespace PureShimura.PadicFrobenius.Y
open Matrix FrobeniusMatrices submoduleInProof_18 MvPowerSeries
open SubgroupZModCondition (SingleSubmoduleSpanCoprimeData)
variable {n l m m' p N : ℕ} {H : SingleSubmoduleSpanCoprimeData n l} {μ : Fin l → ℤ} {Λ Λ' : ChevalleyGroups.LtImpl l} {A B R R' : Type} [CommRing A] [CommRing B] [CommRing R]
  [CommRing R'] {a : HasDerivAtCondition n m R} {a' : HasDerivAtCondition n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A} {Y Y' g k k' G G' Γ : FlipCondition n A}
  {φ : A →+* A} {ψ : B →+* B} {S : Subring A}
theorem kerRange_2 (h2 : IsUnit (2 : A)) (τ : A →+* B) {S' : Subring B} (hA : ∀ a ∈ S, τ a ∈ S') (le : Λ ≤ Λ') (h : g ∈ ChevalleyGroups.G H Λ S) :
    g.map τ ∈ ChevalleyGroups.G H Λ' S' :=
  (sup_le (ChevalleyGroups.maxBound fun ν u a b => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixEqUnits τ ν u).symm ▸ ChevalleyGroups.gMembership (ChevalleyGroups.submonoidSubsetClosureMem ν (hA _ a) (hA _ b))))
    (ChevalleyGroups.monotoneLe fun i a b x c => Submonoid.mem_comap.2 ((ChevalleyGroups.mapMatrixIdentity_3 τ h2 i x).symm ▸ ChevalleyGroups.leSupRightMvPolynomialMem a (le b) (hA _ c))) :
    ChevalleyGroups.T H S ⊔ ChevalleyGroups.U H S Λ ≤ (ChevalleyGroups.G H Λ' S').comap (τ.mapMatrix : FlipCondition n A →+* FlipCondition n B)) h
theorem diagonalZeroMem (h : g ∈ ChevalleyGroups.G H Λ S) : submoduleAddSubmonoid H Λ g := by
  have one : submoduleAddSubmonoid H Λ (1 : FlipCondition n A) := diagonalInProof_2 Λ.zero_mem _
  let M : Submonoid (FlipCondition n A) := ⟨⟨{g | submoduleAddSubmonoid H Λ g}, fun a b => submoduleAddSubmonoid.mul a b fun _ s _ t => Λ.add_mem s t⟩, one⟩
  refine (sup_le (ChevalleyGroups.maxBound fun ν u _ _ => diagonalInProof_2 Λ.zero_mem _) (ChevalleyGroups.monotoneLe fun i _ b x _ => ?_) : _ ≤ M) h
  have s : submoduleAddSubmonoid H Λ (ad H.L A (Pi.single i 1)) := submoduleInProof_32.ad fun j e => by
    by_cases c : j = i
    · exact c ▸ b
    · exact (e (Pi.single_eq_of_ne c _)).elim
  exact (one.add (s.smul _)).add (submoduleAddSubmonoid.smul (M.pow_mem s 2) _)
theorem adjoinEqTop_5 (h : DerivationSubmoduleDiagonalCondition H Λ g) : DerivationSubmoduleDiagonalCondition H ⊤ g := ⟨h.1, fun _ _ _ => trivial⟩
theorem submoduleInProof_169 (h : submoduleInProof_38 p H μ Λ G) : submoduleInProof_38 p H μ ⊤ G := let ⟨g, a, b⟩ := h; ⟨g, adjoinEqTop_5 a, b⟩
theorem mvPolynomialInProof_224 (h : mvPolynomialInProof_6 p H Λ N Γ) : mvPolynomialInProof_6 p H ⊤ N Γ := ⟨h.1, h.2.1, fun _ _ _ => trivial⟩
theorem finiteDimensionalNeIsIntegral (h : DerivationSubmoduleDiagonalCondition H Λ g) : g * g⁻¹ = 1 := mul_nonsing_inv _ (analyticAtGtDet h)
theorem coeffGt (h : DerivationSubmoduleDiagonalCondition H Λ g) : g⁻¹ * g = 1 := nonsing_inv_mul _ (analyticAtGtDet h)
theorem ofRealIdentity_4 (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) (g : FlipCondition n A) : (g.map τ).map ψ = (g.map φ).map τ :=
  Matrix.ext fun i j => RingHom.congr_fun e (g i j)
theorem mvPolynomialInProof_41 (h : CommuteIsHomogeneousCondition φ G G' k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : CommuteIsHomogeneousCondition ψ (G.map τ) (G'.map τ) (k.map τ) := by
  rw [CommuteIsHomogeneousCondition, ofRealIdentity_4 τ e, ← Matrix.map_mul, ← Matrix.map_mul, h]
theorem comapIdentity_4 (h : submoduleInProof_38 p H μ Λ G) (τ : A →+* B) : submoduleInProof_38 p H μ Λ (G.map τ) :=
  let ⟨_, a, b⟩ := h; ⟨_, aevalIdentity_7 a τ, by rw [b, Matrix.map_mul, derivationSubmoduleIdentity]⟩
theorem matrixMapMulEq (τ : A →+* B) (c : A) (g : FlipCondition n A) : (c • g).map τ = τ c • g.map τ := Matrix.ext fun _ _ => map_mul τ _ _
theorem matrixEqOne_4 (τ : A →+* B) : (1 : FlipCondition n A).map τ = 1 := map_one τ.mapMatrix
theorem mvPolynomialInProof_73 (h : mvPolynomialInProof_6 p H Λ N Γ) (τ : A →+* B) : mvPolynomialInProof_6 p H Λ N (Γ.map τ) :=
  ⟨fun v => by simpa using mulIdentity_161 τ h.1 v, let ⟨_, e⟩ := h.2.1; ⟨_, by rw [← Matrix.map_mul, e, matrixMapMulEq, matrixEqOne_4, map_pow, map_natCast]⟩,
    submoduleAddSubmonoid.map (H := H) (S := Λ) h.2.2 τ⟩
theorem isRegularDet (r : IsRegular (p : A)) (h : mvPolynomialInProof_6 p H Λ N Γ) : IsRegular Γ.det := by
  obtain ⟨Γ', e⟩ := h.2.1
  have := congrArg det e
  rw [det_mul, det_smul, det_one, mul_one] at this
  exact (isRegular_mul_iff.1 (this ▸ (r.pow _).pow _)).1
theorem ringHomCompAssoc_2 (h : repEqZero p H a φ x G) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : repEqZero p H a ψ (τ.comp x) (G.map τ) := by
  obtain ⟨Y, t, rfl⟩ := h
  exact ⟨_, by rw [← RingHom.comp_assoc x τ ψ, e]; exact idealSpan_5 τ t (idealBound_4 τ), Matrix.map_mul⟩
theorem famInProof_31 (h : FamImpl p H μ Λ a φ G x k) (τ : A →+* B) (e : ψ.comp τ = τ.comp φ) : FamImpl p H μ Λ a ψ (G.map τ) (τ.comp x) (k.map τ) :=
  let ⟨a, b, _, c, d⟩ := h; ⟨aevalIdentity_7 a τ, kerRange b τ, _, ringHomCompAssoc_2 c τ e, mvPolynomialInProof_41 d τ e⟩
theorem powIdentity_84 {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) (N : ℕ) : (ψ ^ N : B →+* B).comp τ = τ.comp (φ ^ N : A →+* A) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [pow_succ, pow_succ, RingHom.mul_def, RingHom.mul_def, RingHom.comp_assoc, e, ← RingHom.comp_assoc, ih]; rfl
theorem succMatrixEq {τ : A →+* B} (e : ψ.comp τ = τ.comp φ) : (constInProof φ G Γ N).map τ = constInProof ψ (G.map τ) (Γ.map τ) N := by
  have : ∀ N, (submonoidCharZero φ G N).map τ = submonoidCharZero ψ (G.map τ) N := fun N => by
    induction N with
    | zero => exact matrixEqOne_4 τ
    | succ N ih => rw [submonoidCharZero, submonoidCharZero, Matrix.map_mul, ← ih, ofRealIdentity_4 τ e]
  rw [constInProof, constInProof, Matrix.map_mul, this, ofRealIdentity_4 τ (powIdentity_84 e N)]
theorem ringHomMapDetGt {J : Ideal B} (τ : A →+* B) (h : distLeAdd (Ideal.span {π}) x x') (e : τ π ∈ J) : distLeAdd J (τ.comp x) (τ.comp x') := fun f => by
  obtain ⟨c, u⟩ := Ideal.mem_span_singleton'.1 (h f)
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_sub, ← u, map_mul]
  exact J.mul_mem_left _ e
theorem comapIdentity (psImpl : PrimeLiftCondition) (hp : p.Prime) {ψ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A} (w : LiftDerivationConditionCondition p φ ψ) : φ.comp constantCoeff = constantCoeff.comp ψ :=
  ((psImpl p m A φ hp w.1 w.2.1).2.2.2.2.1 A ⊥ inferInstance φ 0 fun _ => zero_mem _).unique ⟨rfl, fun i => by simp⟩
    ⟨RingHom.ext fun a => congrArg constantCoeff (w.2.2.2 a), fun i => by simp [w.2.2.1, hp.ne_zero]⟩
theorem integralBound (psImpl : PrimeLiftCondition) (hp : p.Prime) {ψ : SubmoduleSystemMatrixCondition m A →+* SubmoduleSystemMatrixCondition m A} (w : LiftDerivationConditionCondition p φ ψ) :
    ψ.comp (MvPowerSeries.map φ) = (MvPowerSeries.map φ).comp ψ :=
  have z := (psImpl p m A φ hp w.1 w.2.1).2.2.2.2
  (z.1 _ _ z.2.1 (C.comp (φ.comp φ)) (fun i => X i ^ p) fun i => Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) _ hp.pos).unique
    ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩ ⟨RingHom.ext fun a => by simp [w.2.2.2], fun i => by simp [w.2.2.1]⟩
theorem isOpenMemTarget (psImpl : PrimeLiftCondition) (hp : p.Prime) (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ) {J : Ideal B} {u v : SubmoduleSystemMatrixCondition m A →+* B} (c : u.comp C = v.comp C)
    (hu : ∀ i, u (X i) ∈ J) (hvImpl : ∀ i, v (X i) ∈ J) : distLeAdd J u v := fun f => Ideal.Quotient.eq.1 (RingHom.congr_fun
  (((psImpl p m A φ hp P l).2.2.2.2.1 _ ⊥ inferInstance ((Ideal.Quotient.mk J).comp (v.comp C)) 0 fun _ => zero_mem _).unique
    (y₁ := (Ideal.Quotient.mk J).comp v) (y₂ := (Ideal.Quotient.mk J).comp u) ⟨rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hvImpl i)⟩
    ⟨c ▸ rfl, fun i => Ideal.Quotient.eq_zero_iff_mem.2 (hu i)⟩) f)
section
variable (hp : p.Prime) {σ : R →+* R} (natDegreeEqQ : Lift p σ) (s : Function.Surjective σ)
include natDegreeEqQ s
theorem perfectFieldResidueField (c : R) : ∃ u v, c = u ^ p + p * v := by
  obtain ⟨u, rfl⟩ := s c
  obtain ⟨v, e⟩ := Ideal.mem_span_singleton.1 (natDegreeEqQ u)
  exact ⟨u, v, by rw [← e, add_sub_cancel]⟩
theorem rangeIdentity_7 (P : IsRegularIsAdicCompleteCondition p A) (d : Derivation ℤ A A) (j : R →+* A) (c : R) : d (j c) = 0 := isHausdorff P.2 fun k => by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    obtain ⟨u, v, rfl⟩ := perfectFieldResidueField natDegreeEqQ s c
    have m := Ideal.mem_span_singleton_self (p : A)
    rw [map_add, map_pow, map_mul, map_natCast, map_add, d.leibniz_pow, d.leibniz, d.map_natCast, smul_zero, add_zero, pow_succ',
      nsmul_eq_mul, smul_eq_mul, smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul m (Ideal.mul_mem_left _ _ (ih u))) (Ideal.mul_mem_mul m (ih v))
include hp in
theorem supportIdentity_10 (hs : ∀ z, (∀ k, π ^ k ∣ z) → z = 0) (q : π ∣ p) (h : distLeAdd (Ideal.span {π}) x x') : x' = x :=
  RingHom.ext fun c => sub_eq_zero.1 (hs _ fun k => by
    induction k generalizing c with
    | zero => simp
    | succ k ih =>
      obtain ⟨u, v, rfl⟩ := perfectFieldResidueField natDegreeEqQ s c
      have e : x' (u ^ p + p * v) - x (u ^ p + p * v) =
          (∑ i ∈ Finset.range p, x' u ^ i * x u ^ (p - 1 - i)) * (x' u - x u) + p * (x' v - x v) := by
        rw [(Commute.all _ _).geom_sum₂_mul]; simp only [map_add, map_pow, map_mul, map_natCast]; ring
      rw [e, pow_succ']
      exact dvd_add (mul_dvd_mul ((dvd_geom_sum₂_iff_of_dvd_sub (Ideal.mem_span_singleton.1 (h u))).2 (q.mul_right _)) (ih u))
        (mul_dvd_mul q (ih v)))
end
variable (K : submoduleSubmonoidEnd p H μ Λ) (o : a.SubringLamCondition p H μ Λ)
include K o
theorem toPIdentity (d : RangeIsAlgClosedCondition p I π) (m : distLeAdd (Ideal.span {π}) x x') (m' : distLeAdd (Ideal.span {π}) x x'') (t : PrimrecPrimrecRelCondition H a I x x' Y)
    (t' : PrimrecPrimrecRelCondition H a I x x'' Y') (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * Γ)) (f' : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y' * Γ)) (r : IsRegular Γ.det) : x' = x'' ∧ Y = Y' := by
  have m₃ := matrixInProof_85 (negSubNegMem m) m'
  obtain ⟨⟨Z, z, -⟩, -⟩ := K.ty _ _ a o A I π _ _ d m₃
  obtain ⟨u, c⟩ := K.ty _ _ a o A I π _ _ d m
  obtain rfl := (K.ty _ _ a o A I π _ _ d m').1.unique t' ((c Y t).2.2.2 _ _ m₃ z)
  obtain rfl := K.normLePadicAlgCl o d m₃ z (aIdentityAddMem f (det_mul Y Γ ▸ (analyticAtGtDet (c Y t).1).isRegular.mul r) (Matrix.mul_assoc Z Y Γ ▸ f'))
  exact ⟨rfl, u.unique t t'⟩
theorem existsIdealSpan_3 (d : RangeIsAlgClosedCondition p I π) (x : R →+* A) {Z} (u : DerivationSubmoduleDiagonalCondition H Λ k) (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k) (z : SubmoduleCondition H μ Λ Z) (h : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (ex H (π • Z) * Γ)) :
    ∃ x' Y, distLeAdd (Ideal.span {π}) x x' ∧ PrimrecPrimrecRelCondition H a I x x' Y ∧ AddSubgroupMonoEqZeroOfNegEqZeroOf H μ (Y * k⁻¹ * Γ) := by
  have E := K.valuationLtOne A I d.2.2.1 d.2.2.2.1
  have lo : ∀ {Z}, SubmoduleCondition H μ Λ Z → DerivationSubmoduleDiagonalCondition H Λ (ex H (π • Z)) := fun z => E.submoduleIsUnitIffIsUnitDet fun i e => z i (right_ne_zero_of_mul e)
  obtain ⟨g1, g2⟩ := K.idealIdentity _ _ a o A I π x d
  obtain ⟨Z₁, ⟨z1Impl, f1⟩, -⟩ := g2 _ (addMemIsUnitNonsingInvIff (lo z) u) fun i j c => Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((by
    rw [Matrix.map_mul, E.expIdentity_6, show Ideal.Quotient.mk (Ideal.span {π}) ∘ (π • Z) = 0 from funext fun i =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)),
      show ex H (0 : MatrixMvPolynomialCondition n (A ⧸ Ideal.span {π})) = 1 by simp [ex, L.valueEqZero], Matrix.one_mul]
    exact kerRange f _ : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ ((ex H (π • Z) * k).map (Ideal.Quotient.mk (Ideal.span {π})))) i j c))
  obtain ⟨x', ⟨m, Y, t, f2⟩, -⟩ := g1 Z₁ z1Impl
  refine ⟨x', Y, m, t, ?_⟩
  have := mulEqSubmodule (mulEqSubmodule f2 (insertDistinct f1 (analyticAtGtDet (addMemIsUnitNonsingInvIff (addMemIsUnitNonsingInvIff (lo z) u) (lo z1Impl))))) h
  rwa [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Y, finiteDimensionalNeIsIntegral (lo z1Impl), Matrix.mul_one,
    ← Matrix.mul_assoc, Matrix.mul_assoc (Y * k⁻¹), coeffGt (lo z), Matrix.mul_one] at this
variable (K' : submoduleSubmonoidEnd p H μ Λ') (o' : a'.SubringLamCondition p H μ Λ') {η : R' →+* R} {k₀ : FlipCondition n R} (u : DerivationSubmoduleDiagonalCondition H Λ' k₀)
  (fl : ∀ i, MvPowerSeriesLiftCondition H a a' (a.d i) (.id R) η k₀⁻¹)
include K' o' u fl
theorem pull (d : RangeIsAlgClosedCondition p I π) (m : distLeAdd (Ideal.span {π}) x x') (t : PrimrecPrimrecRelCondition H a I x x' Y) :
    PrimrecPrimrecRelCondition H a' I (x.comp η) (x'.comp η) ((k₀.map x')⁻¹ * Y * k₀.map x) := by
  obtain ⟨⟨Y', t', -⟩, -⟩ := K'.ty _ _ a' o' A I π (x.comp η) (x'.comp η) d fun f => m (η f)
  rwa [← evalIff_3 (analyticAtGtDet u), ← K.nat _ _ a o A _ _ a' Λ' η _ o' fl I π x x' Y Y' d m t t', Matrix.mul_assoc, ← Matrix.map_mul, coeffGt u,
    matrixEqOne_4, Matrix.mul_one]
theorem famInProof_21 {G₀} (f : AddSubgroupMonoEqZeroOfNegEqZeroOf H μ k₀) (b : repEqZero p H a' a.φ η G₀) (c : CommuteIsHomogeneousCondition a.φ G₀ a.G k₀) (le : Λ ≤ Λ') (P : IsRegularIsAdicCompleteCondition p A) (l : Lift p φ)
    (h : FamImpl p H μ Λ a φ G x k) : FamImpl p H μ Λ' a' φ G (x.comp η) (k * k₀.map x) := by
  obtain ⟨h1, h2, _, ⟨Y, t, rfl⟩, h3⟩ := h
  obtain ⟨Y₀, t₀, rfl⟩ := b
  have d := factorialMemIdeal K.hp.1 K.hp.2 P
  have s₀ := idealSpan_5 x t₀ (idealBound_4 x)
  have s := pull K o K' o' u fl d t.1 t
  refine ⟨addMemIsUnitNonsingInvIff ⟨h1.1, fun i j e => le (h1.2 i j e)⟩ (aevalIdentity_7 u x), mulEqSubmodule h2 (kerRange f x), _,
    ⟨_, ((K'.ty _ _ a' o' A _ _ _ _ d s₀.1).2 _ s₀).2.2.2 _ _ s.1 s, rfl⟩, ?_⟩
  have e : a.G.map x * k₀.map x = k₀.map (x.comp a.φ) * (Y₀.map x * a'.G.map (x.comp η)) := by
    rw [← Matrix.map_mul, c, Matrix.map_mul, Matrix.map_mul]; rfl
  rw [CommuteIsHomogeneousCondition, ← Matrix.mul_assoc, h3, Matrix.map_mul, show (k₀.map x).map φ = k₀.map (φ.comp x) from rfl]
  simp only [Matrix.mul_assoc]
  rw [mul_nonsing_inv_cancel_left _ _ (analyticAtGtDet (aevalIdentity_7 u _)), e]

end PureShimura.PadicFrobenius.Y
