import P.SiegelThetaBounds.ThetaMapImages.IsConnectedCondition
import P.SiegelThetaBounds.IntegralClosureBounds.Star
import P.SiegelThetaBounds.ThetaMapImages.NatCastMemPowMem
import P.SiegelThetaBounds.ThetaNullValues.SubmoduleZMod
import P.SiegelThetaBounds.ThetaNullValues.ConstGood
import P.SiegelThetaBounds.ThetaCharacteristics.RangeRestrictFieldEquivUnionAssoc
import P.IntegralShimuraModels.HeckeFrobenius.IsAlgebraic
import P.SiegelThetaBounds.ThetaMapImages.SpanBoundSubmodule
import P.SiegelThetaBounds.ThetaCharacteristics.PowBoundOneBound

set_option autoImplicit false
noncomputable section
namespace PureShimura.H.U
open Matrix Complex SiegelModularVarieties.IntegralClosureBounds SiegelModularVarieties.GaloisOrbitLemmas.CardBallCondition
open MvPolynomial (aeval eval monomial)
open SiegelModularVarieties.F (totalDegreeEqAeval)
open SiegelModularVarieties.GaloisOrbitLemmas (SubringValuationCondition IsAlgebraicValuationCondition natDegreeNeEval_2)
open scoped IntermediateField

section
variable {L κ σ : Type} [Field L]
theorem valuationLeH [CharZero L] (F : Subfield L) {s : Set L} (h : s ⊆ F) {a : L} (ha : a ∈ IntermediateField.adjoin ℚ s) : a ∈ F :=
  (IntermediateField.adjoin_le_iff (T := F.toIntermediateField fun q => SubfieldClass.ratCast_mem F q)).2 h ha
theorem logLeFinrank [CharZero L] [Fintype σ] {T : σ → L} (b : IsTranscendenceBasis ℚ T) : Countable L := by
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := b.isAlgebraic_field
  have toXInProof : Countable (submoduleMatrix_5 T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  exact Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (submoduleMatrix_5 T) L).trans (max_le Cardinal.mk_le_aleph0 le_rfl))
theorem addMemIoc (A : Subring L) {x : κ → L} {N Y : ℕ} (h : ∀ i, N * x i ∈ A) {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ Y) : N ^ Y * aeval x f ∈ A := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, Finset.mul_sum]
  refine sum_mem fun μ hμ => ?_
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((MvPolynomial.le_totalDegree hμ).trans hf)
  rw [pow_add, mul_mul_mul_comm, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  exact mul_mem (mul_mem (pow_mem (natCast_mem _ N) _) (intCast_mem _ _))
    (prod_mem fun i _ => mul_pow (N : L) _ _ ▸ pow_mem (h i) _)
theorem monicEqNatDegree {x : κ → L} {p : Polynomial (MvPolynomial κ ℤ)} (hp : p.Monic) {a : L} (e : p.eval₂ (mvPolynomialInProof_8 x) a = 0) (s : L) :
    ∃ q : Polynomial L, q.Monic ∧ q.natDegree = p.natDegree ∧ q.eval (s * a) = 0 ∧
      ∀ k < q.natDegree, q.coeff k = s * aeval x (p.coeff k) * s ^ (q.natDegree - (k + 1)) := by
  refine ⟨(p.map (mvPolynomialInProof_8 x)).scaleRoots s, (Polynomial.monic_scaleRoots_iff s).2 (hp.map _),
    by rw [Polynomial.natDegree_scaleRoots, hp.natDegree_map],
    by rw [Polynomial.scaleRoots_eval_mul, Polynomial.eval_map, e, mul_zero], fun k h => ?_⟩
  rw [Polynomial.natDegree_scaleRoots] at h ⊢
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_lt h
  rw [Polynomial.coeff_scaleRoots, Polynomial.coeff_map, hr, show k + r + 1 - k = r + 1 by omega,
    show k + r + 1 - (k + 1) = r by omega]
  show aeval x (p.coeff k) * _ = _
  ring
theorem powMemSubring_6 {x : κ → L} {T : σ → L} {N : ℕ} (h : ∀ i, N * x i ∈ subringInProof_15 T) {a : L} (ha : a ∈ subringInProof_15 x) : ∃ k, N ^ k * a ∈ subringInProof_15 T := by
  obtain ⟨p, hp, e⟩ := subringIffIsIntegralElem.1 ha
  obtain ⟨q, q1Impl, q2Impl, q3Impl, q4Impl⟩ := monicEqNatDegree hp e ((N : L) ^ ∑ k ∈ Finset.range p.natDegree, (p.coeff k).totalDegree)
  refine ⟨_, aMembership_12 q1Impl (fun k => ?_) q3Impl⟩
  rcases lt_trichotomy k q.natDegree with c | rfl | c
  · rw [q4Impl k c]
    exact mul_mem (addMemIoc _ h (Finset.single_le_sum (f := fun k => (p.coeff k).totalDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (q2Impl ▸ c)))) (pow_mem (pow_mem (natCast_mem _ N) _) _)
  · rw [q1Impl.coeff_natDegree]; exact one_mem _
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt c]; exact zero_mem _
theorem subringBound_11 {x : κ → L} {T : σ → L} (h : ∀ i, x i ∈ subringInProof_12 T) : subringInProof_15 x ≤ subringInProof_12 T :=
  fun _ ha => aMemO_2.2 fun O h1 h2 => aMemO.1 ha O fun i => aMemO_2.1 (h i) O h1 h2
theorem isAlgebraicInProof_19 [CharZero L] {x : κ → L} (h : ∀ i, IsAlgebraic ℚ (x i)) {a : L} (ha : a ∈ subringInProof_15 x) : IsAlgebraic ℚ a :=
  IsIntegral.isAlgebraic ((isIntegralIffPolynomial (algebraMap ℚ L)).2 fun O c => aMemO.1 ha O fun i => (isIntegralIffPolynomial _).1 (h i).isIntegral O c)
theorem hsfImpl [CharZero L] [Fintype κ] {m X Y Z N : ℕ} {S : Fin m → ℂ} {T : σ → L} {ξ : Fin m → L} {ev : subringInProof_12 T →+* ℂ}
    (h : ModelInProof S X Z T ξ ev N) (e : κ → Fin m) {f : MvPolynomial κ ℤ} (hf : submoduleInProof_10 f Y (2 ^ Y)) :
    HsImpl T (N ^ Y * aeval (fun c => ξ (e c)) f) (X * Y) (2 ^ (X * Y + (Y + X * Y))) := by
  refine ⟨addMemIoc _ (fun c => (h.hs (e c)).1) (subgroupInProof_6.valuationEqOne_3 _ f _ _ hf).1, fun φ ρ h1 h2 => ?_⟩
  have a1 := fun c => SiegelModularVarieties.GaloisOrbitLemmas.I.mulMemAMembershipMem h (e c)
  have := hf _ _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ h1)) fun c => SiegelModularVarieties.GaloisOrbitLemmas.I.normLePow_5 h φ h1 h2 (e c)
  rw [algebraMapInProof_2 φ (pow_mem (natCast_mem _ N) _) (aevalMemAdjoin _ a1 f), valuationEqUnder φ (natCast_mem _ N), mvPolynomialIdentity_3 φ a1, padicValNatIdentity,
    norm_mul, norm_pow, Complex.norm_natCast, pow_add, pow_add, pow_mul, pow_mul, mul_assoc, mul_assoc, ← mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ N.cast_nonneg (by exact_mod_cast h.le) _) this (norm_nonneg _) (by positivity)
theorem mvPolynomialEqAeval_25 [CharZero L] [IsAlgClosed L] {T : σ → L} (b : IsTranscendenceBasis ℚ T) {x x' : κ → L}
    (hT : ∀ i, ∃ P : MvPolynomial κ ℤ, aeval x P = T i ∧ aeval x' P = T i)
    (h : ∀ P : MvPolynomial κ ℤ, aeval x P = 0 ↔ aeval x' P = 0) : ∃ (τ : L ≃ₐ[submoduleMatrix_5 T] L) (E : IntermediateField (submoduleMatrix_5 T) L),
      (∀ P : MvPolynomial κ ℤ, τ (aeval x P) = aeval x' P ∧ aeval x P ∈ E) ∧
        ∀ a ∈ E, ∃ P Q : MvPolynomial κ ℤ, a = aeval x P / aeval x Q := by
  have al : Algebra.IsAlgebraic (submoduleMatrix_5 T) L := b.isAlgebraic_field
  have := RingHom.ker_isPrime (mvPolynomialInProof_8 x)
  let F := FractionRing (MvPolynomial κ ℤ ⧸ RingHom.ker (mvPolynomialInProof_8 x))
  have i1Impl := RingHom.kerLift_injective (mvPolynomialInProof_8 x)
  have i2Impl := RingHom.lift_injective_of_ker_le_ideal (RingHom.ker (mvPolynomialInProof_8 x)) (f := mvPolynomialInProof_8 x') (fun P => (h P).1) fun P => (h P).2
  obtain ⟨α, e1⟩ : ∃ α : F →+* L, ∀ P, α (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x P :=
    ⟨IsFractionRing.lift i1Impl, fun P => IsFractionRing.lift_algebraMap i1Impl _⟩
  obtain ⟨β, e2⟩ : ∃ β : F →+* L, ∀ P, β (algebraMap _ F (Ideal.Quotient.mk _ P)) = aeval x' P :=
    ⟨IsFractionRing.lift i2Impl, fun P => IsFractionRing.lift_algebraMap i2Impl _⟩
  have hK : ∀ y : submoduleMatrix_5 T, (y : L) ∈ α.fieldRange := fun y => valuationLeH _ (by
    rintro _ ⟨i, rfl⟩
    obtain ⟨P, e, -⟩ := hT i
    exact ⟨_, (e1 P).trans e⟩) y.2
  obtain ⟨ψ, e⟩ := submoduleInProof_66.ext F L L α β (fun a => (isIntegralIffPolynomial α).2 fun O c => (isIntegralIffPolynomial (algebraMap (submoduleMatrix_5 T) L)).1
    (al.isAlgebraic a).isIntegral O fun y => by obtain ⟨z, e⟩ := hK y; exact (congrArg (· ∈ O) e).mp (c z))
    (((RingHom.injective_iff_ker_eq_bot α).1 α.injective).trans_le bot_le)
  have e3Impl : ∀ P, ψ (aeval x P) = aeval x' P := fun P => by rw [← e1, ← e2, ← e]; rfl
  refine ⟨.ofBijective ⟨ψ, fun y => valuationLeH (ψ.eqLocusField (RingHom.id L)) ?_ y.2⟩ (Algebra.IsAlgebraic.algHom_bijective _),
    α.fieldRange.toIntermediateField hK, fun P => ⟨e3Impl P, _, e1 P⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨P, a, c⟩ := hT i
    exact (congrArg ψ a.symm).trans ((e3Impl P).trans c)
  · rintro _ ⟨z, rfl⟩
    obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial κ ℤ ⧸ RingHom.ker (mvPolynomialInProof_8 x)) z
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact ⟨P, Q, by rw [map_div₀, e1, e1]⟩
end

variable {D : Dt} {C : D.BaseBaseIsAlgebraicYData} {ζ : ℂ} {m m₀ l Y : ℕ} {I : CardZModCondition C m} {Λ : Ls C ζ m₀ l Y} {L : Type} [Field L] [CharZero L]
  {G : subgroupInProof_3 Λ L} {ξ : Fin m → L}
theorem eqLocusFieldRingHomEq (z : IsIntegralSubgroupCondition C ζ) {s : ℂ ≃+* ℂ} (h : s ζ = ζ) : s (C.ζ 3) = C.ζ 3 :=
  valuationLeH ((s : ℂ →+* ℂ).eqLocusField (RingHom.id ℂ)) (Set.singleton_subset_iff.2 h) z.2
theorem pNeNatDegree (ok : G.SubringLamCondition I ξ) : ∃ p, MonicNatDegreeCondition_2 p Y ∧ ∀ j a, p.eval₂ (mvPolynomialInProof_8 fun c => ξ (I.u j c)) (G.U j a) = 0 := by
  obtain ⟨p, s, h⟩ := Λ.small I.c₀
  refine ⟨p, s, fun j a => G.j.injective ?_⟩
  obtain ⟨x1, x2Impl, powBoundInProof_2⟩ := ok.1.2 j
  have e : G.j.comp (mvPolynomialInProof_8 fun c => ξ (I.u j c)) = mvPolynomialInProof_8 (totalDegreeEqAeval (C.θ 3) I.c₀ (G.x j)) :=
    MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun c => by simpa [mvPolynomialInProof_8] using powBoundInProof_2 c
  rw [Polynomial.hom_eval₂, map_zero, ok.2 j a, e]
  exact h _ x1 x2Impl a
theorem fMembershipMem (ok : G.SubringLamCondition I ξ) (j : Bool) (a : Λ.A) : G.U j a ∈ subringInProof_15 ξ := by
  obtain ⟨p, s, e⟩ := pNeNatDegree ok
  exact aMemO.2 fun O h => aMemO.1 (subringIffIsIntegralElem.2 ⟨p, s.1, e j a⟩) O fun c => h _
theorem subringMembership_18 {x : Bool → MatrixMvPolynomialCondition D.n ℝ} {S : Fin m → ℂ} (h : RelativeInequalityAt I ζ x S) (j : Bool) (a : Λ.A) : Λ.U I.c₀ (x j) a ∈ subringInProof_15 S :=
  fMembershipMem (G := ⟨fun j => Λ.U I.c₀ (x j), RingHom.id ℂ, x⟩) ⟨h, fun _ _ => rfl⟩ j a
theorem existsUniformPointsOverSpec (uniformPoints_3 : SubringSpanBoundCondition) (z : IsIntegralSubgroupCondition C ζ) (ok : G.SubringLamCondition I ξ) {s : ℂ ≃+* ℂ} (fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i)) (j : Bool) :
    ∃ g, ∀ a, s (G.j (G.U j a)) = G.j (Λ.mapDomainEqDegree g (G.U j) a) := by
  obtain ⟨x1, x2Impl, powBoundInProof_2⟩ := ok.1.2 j
  have e := fx I.ζ
  rw [show G.j (ξ I.ζ) = ζ from ok.1.1] at e
  obtain ⟨u, mk⟩ := uniformPoints_3 D C ζ z s I.c₀ _ x1 _ x1 x2Impl e fun c => by rw [← powBoundInProof_2 c]; exact fx _
  obtain ⟨g, -, h⟩ := Λ.overSpec s _ _ u e mk
  exact ⟨g, fun a => by rw [ok.2 j a, Ls.mapDomainEqDegree, ok.2 j]; exact h I.c₀ a.1 a.2⟩
theorem impGt {E F : Type} [CommRing E] [CommRing F] (φ : E →+* F) {X X' : ℕ} {y : Fin m → E} (h : Is I X y) (hX : X ≤ X') :
    Is I X' fun i => φ (y i) := by
  obtain ⟨⟨T, a, A, b, c, d⟩, e, f⟩ := h
  exact ⟨⟨T, a, A, b.trans hX, c, fun j => by simpa using congrArg φ (d j)⟩, fun t => ⟨(e t).1.imp fun c h => by
    simpa using congrArg φ h, fun c => by simpa using congrArg φ ((e t).2 c)⟩, fun t T a => by simpa using congrArg φ (f t T a)⟩
theorem natDegreeScaleRoots {y : MatrixMvPolynomialCondition D.n ℝ} {A B : ℝ} (h : MatrixDerivationCondition D y A) (e : A ≤ B) : MatrixDerivationCondition D y B :=
  let ⟨U, X, a, b, c, d, f⟩ := h; ⟨U, X, a, b, c, d, f.trans e⟩

end PureShimura.H.U
