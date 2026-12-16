import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletionContainsSpecial
import P.MixedShimuraVarieties.CutOutByForms.RangeIdentityPderivIdentity
import P.MixedShimuraVarieties.CutOutByForms.AckAckSuccSucc
import P.MixedShimuraVarieties.CutOutByForms.PtrHp

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q
open Matrix PureShimura MixedShimura MixedShimura.SubmoduleFinAttributeCandData Set MvPolynomial MixedShimuraBounds.CharZeroSubmoduleCondition
open OptimalSubvarieties.JacobiForms (computableGtSub ackMembershipMembership oneNeZeroOneSmul closedInProof_2 valueNeZero_41)
open PureShimuraBounds.B.NcardLeNcardElimNoneTheory (isPullbackSpec topEqAlg)
open PureShimuraBounds (ContainsSpecialLinearImpl A submoduleCompletion ElimCardValuationSubringCondition)
open SiegelModularVarieties (IdealIndRenameBindData)
open SiegelModularVarieties.F (isHomogeneousIdentity)
open SiegelOptimalBounds (E)
theorem rBound_3 (k R : ℕ) : R ≤ A k R := monotoneIterateOfIdLeLtAckRightLe_2 (m := 0) k.zero_le R
attribute [local irreducible] SiegelOptimalBounds.E PureShimuraBounds.A
section
variable {n R R' : ℕ} {D : Datum n} {μ₀ : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)} {P κ : Type} [Fintype κ] {X Z : Set P} {Θ : P → κ → ℂ}
  {𝒯 : Finset (Finset κ)} {subMembershipSubalgebra : Set P → Prop} {σ : MatrixMvPolynomialCondition n ℂ → P}
theorem closedEqInrBound (fx : SiegelOptimalBounds.subgroupRingAut) (psImpl : ClosedFormsCondition) (p : μ₀ ∈ MixedShimura.pts D) (a : MixedShimura.DimCondition D μ₀ Γ) (minpolyIdentity : SiegelModularVarieties.F.ModelInProof X Θ 𝒯) (s0 : SiegelModularVarieties.F.ClosedConditionIsLeastCondition X (isHomogeneousIdentity Θ) subMembershipSubalgebra)
    (mp : submoduleInProof_31 D μ₀ Γ X Θ subMembershipSubalgebra σ) {c} (totalDegreeIffEval : MvPolynomialIsHomogeneousCondition_2 D μ₀ Γ X Θ σ c) (up : mvPolynomialInProof_6 D μ₀ Γ X Θ σ c) :
    ∀ V, SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) V → SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) (inrBound X Θ σ V) ∧
      isPullbackSpec (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) σ (inrBound X Θ σ V) = V ∧ ∀ W, OptimalWithin D.numberFieldEqOne μ₀ Γ V W →
        ∃ W', SiegelModularVarieties.F.Optimal X (isHomogeneousIdentity Θ) subMembershipSubalgebra (inrBound X Θ σ V) W' ∧ isPullbackSpec (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) σ W' = W := by
  have no := (fx.coeffX_2 _ _ _ _ _ minpolyIdentity).1
  have hl := fun W h => (((psImpl _ D.numberFieldEqOne μ₀ p Γ a).1 W).1 h).2
  have key : ∀ W ⊆ MixedShimura.hermitianDomain D.numberFieldEqOne μ₀, OptimalSubvarieties.isGaloisLeFinrank (Eqv D.numberFieldEqOne Γ) W ⊆ W → isPullbackSpec (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) σ (inrBound X Θ σ W) = W := fun W s h =>
    Subset.antisymm (fun x ⟨u, _, y, v, q⟩ => h ⟨y, v, eqvIffCast.2 ((mp.sep y (s v) x u).1 q)⟩)
      fun x u => ⟨s u, mp.mem (s u), x, u, oneNeZeroOneSmul _⟩
  have grpOverEqSpan := fun W h => key W (computableGtSub h) (hl W h).le
  have mvPolynomialBound_4 : CutOutInWeight D.numberFieldEqOne μ₀ Γ 0 (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) := ⟨∅, empty_subset _, by simp⟩
  have sp : ∀ S, MixedShimura.Special D.numberFieldEqOne μ₀ Γ S → S ⊆ MixedShimura.hermitianDomain D.numberFieldEqOne μ₀ ∧ isPullbackSpec (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) σ (inrBound X Θ σ S) = S := by
    rintro _ ⟨U, -, -, -, rfl⟩
    have s : OptimalSubvarieties.isGaloisLeFinrank (Eqv D.numberFieldEqOne Γ) (MixedShimura.existsSurjectiveMapRingHom D.numberFieldEqOne μ₀ U) ⊆ MixedShimura.hermitianDomain D.numberFieldEqOne μ₀ := fun x ⟨y, v, q⟩ => (hl _ (countableSubfield_2 mvPolynomialBound_4)).le ⟨y, v.1, q⟩
    refine ⟨s, key _ s fun x ⟨y, ⟨z, v, q⟩, q'⟩ => ⟨z, v, ?_⟩⟩
    obtain ⟨γ, u, rfl⟩ := eqvIffCast.1 q
    obtain ⟨γ', u', rfl⟩ := eqvIffCast.1 q'
    exact eqvIffCast.2 ⟨γ' * γ, mul_mem u' u, (MixedShimura.mvPolynomialInProof_2.mulIdentity_233 _ _ _).symm⟩
  have sc : ∀ Y, SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ) Y → SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) (inrBound X Θ σ Y) := fun Y y =>
    closedInProof_2 (fun _ h => h.1) fun q u n => by
      by_cases s : q ∈ inrBound X Θ σ (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀)
      · obtain ⟨-, x, v, w⟩ := s
        obtain ⟨F, f, f1, f2⟩ := valueNeZero_41 y v fun h => n ⟨u, x, h, w⟩
        obtain ⟨δ, f'⟩ := gBound f
        have k : CutOutInWeight D.numberFieldEqOne μ₀ Γ δ _ := ⟨{F}, singleton_subset_iff.2 f', rfl⟩
        have c := closedUniv (totalDegreeIffEval _ _ k)
        have o : Y ⊆ {p ∈ MixedShimura.hermitianDomain D.numberFieldEqOne μ₀ | ∀ f ∈ ({F} : Set _), f p = 0} := fun z i => ⟨computableGtSub y i, by rintro _ rfl; exact f1 z i⟩
        exact (valueNeZero_41 c u fun h => f2 (((grpOverEqSpan _ (countableSubfield_2 k)).le ⟨v, (ackMembershipMembership c (mp.mem v) u w).1 h⟩).2 F rfl)).imp fun G g =>
          ⟨g.1, fun t h => g.2.1 t (mulNotMemNonunits o h), g.2.2⟩
      · exact (valueNeZero_41 (closedUniv (totalDegreeIffEval _ _ mvPolynomialBound_4)) u s).imp fun G g => ⟨g.1, fun t h => g.2.1 t (mulNotMemNonunits (computableGtSub y) h), g.2.2⟩
  have mulIdentity_9 : ∀ Z, SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) Z → ∃ δ, CutOutInWeight D.numberFieldEqOne μ₀ Γ δ (isPullbackSpec (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) σ Z) := fun Z z =>
    (existsUniv no z).elim fun _ k => ⟨_, up _ _ k⟩
  intro V v
  have i := topEqAlg (X := MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (τ := σ) (submoduleResidueField := SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀) (MixedShimura.forms D.numberFieldEqOne μ₀ Γ))
    (submoduleAddSubmonoid := MixedShimura.Special D.numberFieldEqOne μ₀ Γ) (subgroupInProof_128 := SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ)) (csInfEq := subMembershipSubalgebra) (S := inrBound X Θ σ (MixedShimura.hermitianDomain D.numberFieldEqOne μ₀))
    (fun Z z => (mulIdentity_9 Z z).elim fun _ => countableSubfield_2) (fun Y y => ⟨_, sc Y y, mulNotMemNonunits (computableGtSub y), grpOverEqSpan Y y⟩)
    (fun Z Z' z z' s h q u => let ⟨t, x, v, w⟩ := s u
      (ackMembershipMembership z' (mp.mem v) t w).2 (h ⟨v, (ackMembershipMembership z (mp.mem v) t w).1 u⟩).2) no.empty no.union
    (fun Y => ⟨fun y => ⟨_, mp.mvPolynomialEqAeval_2.1 Y y, mulNotMemNonunits (sp Y y).1, (sp Y y).2.symm⟩, fun ⟨T, t1, t2, e⟩ => by
      obtain ⟨S, s, rfl⟩ := mp.mvPolynomialEqAeval_2.2 T t2 t1
      rwa [e, (sp S s).2]⟩)
    (mp.mvPolynomialEqAeval_2.1 _ ⟨⊤, fun _ _ _ _ => trivial, le_top, ⟨μ₀, evalEqSuccAbove.ge (mem_connectedComponentIn p)⟩, by rw [evalEqSuccAbove, hl _ (countableSubfield_2 mvPolynomialBound_4)]⟩)
    (fun T t => (s0.1 T t).1) s0.2 (fx.submoduleMatrix_13 _ _ _ no).2.2.2.1 (sc V v) (mulNotMemNonunits (computableGtSub v))
  rw [grpOverEqSpan V v] at i
  exact ⟨sc V v, grpOverEqSpan V v, fun W w => i w⟩
theorem mvPolynomialOfNatLe {S : (κ → ℂ) → Prop} (h : ElimCardValuationSubringCondition R S) (l : R ≤ R') : ElimCardValuationSubringCondition R' S := fun w x w' x' e => h w x w' x' fun P Q u v =>
  e P Q ⟨u.1.trans l, fun m => impOfNatLe_2 (u.2 m) l⟩ ⟨v.1.trans l, fun m => impOfNatLe_2 (v.2 m) l⟩
omit [Fintype κ] in
theorem TotalDegreeCondition.up {f : MvPolynomial κ ℤ} (h : TotalDegreeCondition R f) (l : R ≤ R') : TotalDegreeCondition R' f := ⟨h.1.trans l, fun m => (h.2 m).trans (Int.ofNat_le.2 l)⟩
theorem AlgImpl.up {η : ℂ} (h : AlgImpl R η) (l : R ≤ R') : AlgImpl R' η := h.imp fun _ u => ⟨u.1, u.2.1.up l, u.2.2⟩
omit [Fintype κ] in
theorem mulNeZeroSmulSmul_2 {x y z : κ → ℂ} (h : IdealIndRenameBindData x y) (h' : IdealIndRenameBindData y z) : IdealIndRenameBindData x z := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨t * s, mul_ne_zero t0 s0, smul_smul _ _ _⟩
omit [Fintype κ] in
theorem pMemZ_2 (z : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) Z) {p x} (m : p ∈ X) (e : IdealIndRenameBindData (Θ p) x)
    (h : ∀ f : MvPolynomial κ ℂ, (∀ y, (∃ q ∈ Z, IdealIndRenameBindData (Θ q) y) → eval y f = 0) → eval x f = 0) : p ∈ Z := by_contra fun u => by
  obtain ⟨_, ⟨k, f, hk, -, rfl⟩, f1, f2⟩ := valueNeZero_41 z m u
  exact f2 ((MixedSiegelBounds.P.evalIff_18 hk e).1 (h f fun y ⟨q, v, w⟩ => (MixedSiegelBounds.P.evalIff_18 hk w).2 (f1 q v)))
theorem matrixAckMembership (zeroLocusGt : DifferentiableCondition_2) (b : ContainsSpecialLinearImpl R) (k : Fintype.card κ ≤ R) (m : MapsTo σ (MixedShimura.hermitianDomain D μ₀) X) (z : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) Z) (d : subalgebraInProof_5 Θ R Z)
    (l : A 20 R ≤ R') : CutOutOverIntegers D μ₀ (fun μ => Θ (σ μ)) R' (isPullbackSpec (MixedShimura.hermitianDomain D μ₀) σ Z) := by
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (zeroLocusGt κ R b k).2 _ d
  refine ⟨η, a.up l, 𝓔, fun f u => (e1 f u).up l, Set.ext fun μ => and_congr_right fun u => ⟨?_, fun h => ?_⟩⟩
  · rintro h f v x ⟨_, rfl, w⟩
    exact (e2 x).2 (fun f t => t x ⟨_, h, w⟩) f v
  · exact pMemZ_2 z (m u) (oneNeZeroOneSmul _) ((e2 _).1 fun f v => h f v _ ⟨μ, rfl, oneNeZeroOneSmul _⟩)
theorem withLpEqStar (zeroLocusGt : DifferentiableCondition_2) (b : ContainsSpecialLinearImpl R) (k : Fintype.card κ ≤ R) (d : subalgebraInProof_5 Θ R (inrBound X Θ σ (MixedShimura.hermitianDomain D μ₀))) {V}
    (v : CutOutOverIntegers D μ₀ (fun μ => Θ (σ μ)) R' V) (l : R' ≤ R) : subalgebraInProof_5 Θ (A 9 R) (inrBound X Θ σ V) := by
  obtain ⟨η, a, 𝓔, e1, rfl⟩ := v
  rintro w x w' x' e ⟨p, ⟨m, μ, u, q⟩, t⟩
  obtain ⟨p', ⟨m', ν, u', q'⟩, t'⟩ := mvPolynomialOfNatLe d (rBound_3 9 R) w x w' x' e ⟨p, ⟨m, μ, u.1, q⟩, t⟩
  have := (zeroLocusGt κ R b k).1 η 𝓔 (a.up l) (fun f u => (e1 f u).up l) w x w' x' e fun f i s s0 =>
    u.2 f i _ ⟨μ, rfl, mulNeZeroSmulSmul_2 (mulNeZeroSmulSmul_2 q t) ⟨s, s0, rfl⟩⟩
  refine ⟨p', ⟨m', ν, ⟨u', ?_⟩, q'⟩, t'⟩
  rintro f i _ ⟨_, rfl, s, s0, rfl⟩
  obtain ⟨s', s1, rfl⟩ := mulNeZeroSmulSmul_2 q' t'
  have := this f i (s * s'⁻¹) (mul_ne_zero s0 (inv_ne_zero s1))
  rwa [mul_smul, inv_smul_smul₀ s1] at this
theorem existsMvPolynomialAeval_2 (zeroLocusGt : DifferentiableCondition_2) (b : ContainsSpecialLinearImpl R) (k : Fintype.card κ + 1 ≤ R) (m : MapsTo σ (MixedShimura.hermitianDomain D μ₀) X) (minpolyIdentity : SiegelModularVarieties.F.ModelInProof X Θ 𝒯)
    (z : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity Θ) (inrBound X Θ σ (MixedShimura.hermitianDomain D μ₀))) (d : subalgebraInProof_5 Θ R (inrBound X Θ σ (MixedShimura.hermitianDomain D μ₀))) (l : A 20 R ≤ R') :
    ∃ ζ, AlgImpl R' ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, TotalDegreeCondition R' P) ∧ coneImpl (fun μ => Θ (σ μ)) (MixedShimura.hermitianDomain D μ₀) =
      {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0} := by
  classical
  obtain ⟨η, a, 𝓔, e1, e2⟩ := (zeroLocusGt κ R b (by omega)).2 _ d
  have ev : ∀ (x : κ → ℂ) i (T : Finset κ), aeval (fun o : Option κ => o.elim η x)
      (MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j) : MvPolynomial (Option κ) ℤ) = x i * ∏ j ∈ T, x j := fun x i T => by simp
  refine ⟨η, a.up l, 𝓔, {f | ∃ i, ∃ T ∈ 𝒯, f = MvPolynomial.X (some i) * ∏ j ∈ T, MvPolynomial.X (some j)}, ?_, Set.ext fun x => ⟨?_, ?_⟩⟩
  · rintro f (u | ⟨i, T, -, rfl⟩)
    · exact (e1 f u).up l
    refine TotalDegreeCondition.up (R := Fintype.card κ + 1) ⟨(totalDegree_mul _ _).trans ?_, fun m => ?_⟩ (k.trans ((rBound_3 20 R).trans l))
    · have := totalDegree_finset_prod (R := ℤ) T fun j => MvPolynomial.X (some j)
      simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one] at this ⊢
      have := T.card_le_univ
      omega
    · simp only [MvPolynomial.X]
      rw [← monomial_sum_one, monomial_mul, coeff_monomial]
      split_ifs <;> simp <;> positivity
  · rintro ⟨μ, u, s, s0, rfl⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (minpolyIdentity.ne _ (m u))
    obtain ⟨T, t1, t2⟩ := minpolyIdentity.aevalIdentity_3 _ (m u)
    refine ⟨(e2 _).2 fun f t => t _ ⟨_, ⟨m u, μ, u, oneNeZeroOneSmul _⟩, s, s0, rfl⟩, _, ⟨i, T, t1, rfl⟩, ?_⟩
    rw [ev]
    exact mul_ne_zero (mul_ne_zero s0 hi) (Finset.prod_ne_zero_iff.2 fun j v => mul_ne_zero s0 (Finset.prod_ne_zero_iff.1 t2 j v))
  · rintro ⟨h, _, ⟨i, T, t, rfl⟩, u⟩
    rw [ev, mul_ne_zero_iff] at u
    obtain ⟨p, v, w⟩ := minpolyIdentity.image x (Function.ne_iff.2 ⟨i, u.1⟩) ⟨T, t, u.2⟩ fun k f hk o =>
      (e2 x).1 h f fun y ⟨q, v, w⟩ => (MixedSiegelBounds.P.evalIff_18 hk w).2 (o q v.1)
    obtain ⟨-, μ, m', q⟩ := pMemZ_2 z v w ((e2 x).1 h)
    exact ⟨μ, m', mulNeZeroSmulSmul_2 q w⟩
end
theorem expLeS {F : ℕ → ℕ} (g : submoduleCompletion F) (hF : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 23 R) {s Q : ℕ} (h : Q ≤ F^[12] (s + 65536)) (δ : ℕ) :
    F^[9] (δ + Q) ≤ ackermannBound (δ + s) := by
  have t : δ + s + 65536 + (9 + 13) ≤ ack 26 (δ + s) := by
    refine le_trans ?_ (LeOfAddRightLeOfNatLeTheory.ackBound_6 3 (δ + s) 23)
    have := Nat.lt_two_pow_self (n := δ + s)
    rw [ack_three, add_assoc (δ + s) 23 3, pow_add]
    omega
  refine le_trans ?_ (((LeOfAddRightLeOfNatLeTheory.fin g hF (Nat.le_add_left _ (δ + s)) (9 + 13)).trans (ack_le_ack (by norm_num) t)).trans (ack_succ_succ 25 _).ge)
  rw [Function.iterate_add_apply]
  exact g.mono.iterate 9 (LeOfAddRightLeOfNatLeTheory.L.ad g (x := δ + s + 65536) (i := 0) (j := 12) (show δ ≤ δ + s + 65536 by omega)
    (h.trans (g.mono.iterate 12 (by omega))))

def ContainsSpecialLinearSubCondition_8 (F : ℕ → ℕ) : Prop := ValuationSubringIsTranscendenc fun _ D μ₀ => ∀ R N, ContainsSpecialLinearImpl R → MatrixDerivationCondition D R → 0 < N → N ≤ R → ∃ (g r : ℕ) (B : SubmoduleFinAttributeCandData g) (𝔲 : OptimalSubvarieties.Sub r)
  (e : RankMatrixCondition D μ₀ r B 𝔲), AevalIffMatrixCondition e (F R) ∧ ∀ M Λ, MixedSiegelBounds.subringInProof 9 g M → (F R).factorial ∣ M → e.SubgroupSubMembershipCondition M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
theorem inlInrSubMembership (fx : SiegelOptimalBounds.subgroupRingAut) (psImpl : ClosedFormsCondition) (l1 : LieMinpolyIdentityCondition) (autInProof : IsAlgClosedDenCondition) (zeroLocusGt : DifferentiableCondition_2) (opt : IdealMvPolynomialCondition_18) (lm : SubringBaseCondition_2) (pderivIdentity_3 : SubmoduleSymCondition_2) {F : ℕ → ℕ} {S : EvenAevalIdentityValuationData} (grImpl : submoduleCompletion F)
    (hF : ∀ R, ContainsSpecialLinearImpl R → F R ≤ ack 23 R) (nm : PureShimuraBounds.ExplicitInequalitiesImpl F S) (emb : ContainsSpecialLinearSubCondition_8 F) (grp : FactorialCardCarrierCondition F) (sumMemMap : SubringConstantFamilyCondition F S) (hx : submoduleZModIdentity F S) (rat : MvPolynomialAnalyticOnNhdCondition F S)
    (starIdentityLie : SubmoduleSpanCondition_15 F) : Heights := fun n D μ₀ N s h₀ h₁ inlInr_2 AnalyticAtCondition_3 => by
  have lt := rStrictBound grImpl
  obtain ⟨g, r, B, 𝔲, e, s1, subMembership⟩ := emb n D μ₀ h₀ (s + 65536) N (Nat.le_add_left _ _) (LeOfAddRightLeOfNatLeTheory.cardDistinct h₁ (Nat.le_add_right _ _)) inlInr_2 (by omega)
  have tendstoGtAtTop := (lt (s + 65536)).le
  generalize hR : F (s + 65536) = R at s1 tendstoGtAtTop subMembership
  obtain ⟨M, hM⟩ : ∃ M, M = N * (E 9 (g + 65536) + F R).factorial := ⟨_, rfl⟩
  have m0 : 0 < M := (Nat.mul_pos inlInr_2 (Nat.factorial_pos _)).trans_eq hM.symm
  have lv : ∀ k ≤ 9, MixedSiegelBounds.subringInProof k g M := fun k l => ⟨m0,
    ((Nat.factorial_dvd_factorial ((SiegelOptimalBounds.monotoneNatOfLeSuccXBoundLe l _).trans (Nat.le_add_right _ _))).mul_left N).trans hM.symm.dvd⟩
  have dimInProof_3 := lv 9 le_rfl
  have maxLeMaxRightMap : 3 ∣ M := dimInProof_3.aDvdM (by norm_num) (SiegelOptimalBounds.cardLeMinpoly 9 (by omega))
  have natDegreeBound : N * (F R).factorial ∣ M := (mul_dvd_mul_left N (Nat.factorial_dvd_factorial (Nat.le_add_left _ _))).trans hM.symm.dvd
  obtain ⟨Λ, gp, i1Impl⟩ := grp n D μ₀ h₀ g r B 𝔲 e R s1 M m0 ((dvd_mul_left _ N).trans natDegreeBound)
  have mulBoundInProof_3 := SiegelOptimalBounds.rBound 95 M
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Fintype.card (OptimalSubvarieties.elimAddCases g r M × Fin ((S.C B.D).r M)) + 1 + (E 95 M + R) := ⟨_, rfl⟩
  have subalgebraInProof_21 : Q ≤ F^[12] (s + 65536) := by
    have hClsIdentity := s1.2.1
    have c0 : ∀ {y}, y ≤ s + 65536 → LeOfAddRightLeOfNatLeTheory.L F (s + 65536) 0 y := id
    have c1 : ∀ {y}, y ≤ R → LeOfAddRightLeOfNatLeTheory.L F (s + 65536) 1 y := fun h => h.trans hR.ge
    have elimInProof_8 : LeOfAddRightLeOfNatLeTheory.L F (s + 65536) 6 M := hM ▸ (c0 (by omega)).evalGtIdentity grImpl (LeOfAddRightLeOfNatLeTheory.L.maxFactorial grImpl (LeOfAddRightLeOfNatLeTheory.L.ad grImpl (i := 3)
      (ackBoundPowBound grImpl (Nat.le_add_left _ g) ((c1 (show g ≤ R by omega)).ad grImpl (c0 (Nat.le_add_left _ _)))) ((c1 le_rfl).up grImpl)))
    have a2 : LeOfAddRightLeOfNatLeTheory.L F (s + 65536) 8 (E 95 M + R) := LeOfAddRightLeOfNatLeTheory.L.ad grImpl (i := 7) (ackBoundPowBound grImpl dimInProof_3.arithmeticAllDegreesForm_3 elimInProof_8) (c1 le_rfl)
    have ar := c1 (show r ≤ R by omega)
    have elimMono := c1 (show g ≤ R by omega)
    have o := c0 (show 1 ≤ s + 65536 by omega)
    refine le_trans ?_ ((((((ar.evalGtIdentity grImpl ar).ad grImpl o).evalGtIdentity grImpl (elimInProof_8.evalIdentity_4 grImpl (elimMono.ad grImpl elimMono))).evalGtIdentity grImpl (a2.up grImpl)).ad grImpl o).ad grImpl a2)
    rw [hQ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.succ_le_succ (Nat.mul_le_mul (LeOfAddRightLeOfNatLeTheory.cardLePow_10 _ _ _)
      (nm.nm _ M _ (castLeMatrix s1.2.2.1.1 (Nat.le_add_left _ _)) ⟨m0, maxLeMaxRightMap, by omega⟩).r)) _
  have singleMembership := fun δ {i} (l : i ≤ 9) => (powBoundInProof_28 grImpl l (δ + Q)).trans (expLeS grImpl hF subalgebraInProof_21 δ)
  have sq := fun y (l : Q ≤ y) => LeOfAddRightLeOfNatLeTheory.starIdentity_2 s1 (show R ≤ y by omega)
  replace hx := fun y (l : Q ≤ y) => hx g r M y B dimInProof_3 ⟨by omega, (sq y l).2.1⟩ (sq y l).2.2.1
  have factorialBoundIdentity := fun y (l : Q ≤ y) => show ContainsSpecialLinearImpl y from (sq y l).2.2.1.1.1
  have L := lm g M (lv 7 (by norm_num)) r B _ _ _ ((S.C B.D).base M m0 maxLeMaxRightMap).1
  obtain ⟨topIdentity_2, mp, du⟩ := pderivIdentity_3 n D μ₀ h₀ g r B 𝔲 e M _ _ Λ L gp
  obtain ⟨totalDegreeIffEval, up⟩ := du _ (sumMemMap n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) dimInProof_3 (by omega) gp)
  replace rat := rat n D μ₀ h₀ g r B 𝔲 e Q M Λ (sq Q le_rfl) dimInProof_3 (by omega) gp
  obtain ⟨𝒯, minpolyIdentity⟩ := L.mod
  have sep := L.sep
  have alg := L.alg
  dsimp only at hx
  generalize intermediateFieldIdentity (OptimalSubvarieties.co M) ((S.C B.D).θ M) = Θ at *
  have op := closedEqInrBound fx psImpl h₀ gp.1 minpolyIdentity topIdentity_2 mp totalDegreeIffEval up
  have no := (fx.coeffX_2 _ _ _ _ _ minpolyIdentity).1
  have le : ∀ y i, y ≤ F^[i] y := fun y i => powBoundInProof_28 (m := 0) (n := i) grImpl (Nat.zero_le _) y
  have a3 : ∀ y i, A 20 (F^[i] y) ≤ F^[3 + i] y := fun y i =>
    ((monotoneIterateOfIdLeLtAckRightLe_2 (by norm_num) _).trans (powBoundInProof_22 grImpl 3 _)).trans (Function.iterate_add_apply F 3 i y).ge
  have hU : ∀ y ≥ Q, ∀ U : CoeffConstantZeroCondition n, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) → U ≤ Submodule.span ℚ {x ∈ U | matrixInProof_38 y x} →
      SiegelModularVarieties.F.ClosedImpl (B.X r) (isHomogeneousIdentity Θ) (inrBound (B.X r) Θ e.σ (existsSurjectiveMapRingHom D μ₀ U)) ∧ subalgebraInProof_5 Θ (F^[2] y) (inrBound (B.X r) Θ e.σ (existsSurjectiveMapRingHom D μ₀ U)) := fun y l U u v => by
    rcases (existsSurjectiveMapRingHom D μ₀ U).eq_empty_or_nonempty with z | ⟨μ, m⟩
    · rw [show inrBound (B.X r) Θ e.σ (existsSurjectiveMapRingHom D μ₀ U) = ∅ from eq_empty_of_forall_notMem fun _ ⟨_, _, t, _⟩ => z.le t]
      exact ⟨no.empty, fun _ _ _ _ _ ⟨_, t, _⟩ => t.elim⟩
    obtain ⟨ad, -, vAddRingChar⟩ := (autInProof n D μ₀ h₀ g r B 𝔲 e).2.2.1 U u μ m
    have c := (alg _ _ (((l1 g r B).2 _ _).1 ad).1).1.1
    rw [show inrBound (B.X r) Θ e.σ (existsSurjectiveMapRingHom D μ₀ U) = fixedFieldMemIcc M (submoduleSubmodule (e.lieSubalgebraLieSpan U) (e.σ μ)) from Subset.antisymm
      (fun p ⟨a, ν, b, q⟩ => lieSubset (singleton_subset_iff.2 (vAddRingChar.ge ⟨ν, b, rfl⟩)) ((sep _ (mp.mem b.1) _ a).1 q)) fun p a => by
        have pXImpl := computableGtSub c a
        obtain ⟨γ, c1, δ, c2, p₀, c3Impl, ofNatCond⟩ := a
        obtain ⟨ν, b, rfl⟩ := vAddRingChar.le c3Impl
        exact ⟨pXImpl, ν, b, (sep _ (mp.mem b.1) _ pXImpl).2 ⟨γ, c1, δ, c2, _, rfl, ofNatCond⟩⟩]
    exact ⟨c, (hx (F y) (l.trans (lt y).le)).1 _ _ ad (starIdentityLie n D μ₀ h₀ g r B 𝔲 e y U (sq y l) u v ⟨μ, m⟩)⟩
  have hT := fun y (l : Q ≤ y) => hU y l ⊤ (fun _ _ _ _ => trivial) fun x _ => by
    rw [pi_eq_sum_univ' x]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨trivial, fun j => ?_⟩)
    rw [Pi.single_apply]
    split_ifs <;> simp <;> omega
  simp only [evalEqSuccAbove] at hT
  have pairIdentity := fun {i} (l : i ≤ 9) => singleMembership 0 l
  simp only [zero_add] at pairIdentity
  have f1 : F Q ≤ ackermannBound s := pairIdentity (i := 1) (by norm_num)
  refine ⟨Λ, _, inferInstance, fun μ => Θ (e.σ μ), LeOfAddRightLeOfNatLeTheory.comapDistinct i1Impl ((grImpl.mono (by omega)).trans f1), 
    subMembership M Λ dimInProof_3 ((Nat.factorial_dvd_factorial (lt R).le).trans ((dvd_mul_left _ N).trans natDegreeBound)) gp,
    ⟨le_trans (by omega) ((lt Q).le.trans f1), fun μ₁ m => ?_, ?_, fun μ m μ' m' h => ?_, fun V v => ?_,
      existsMvPolynomialAeval_2 zeroLocusGt (factorialBoundIdentity _ (le Q 2)) (le_trans (by omega) (le Q 2)) mp.mem minpolyIdentity (hT Q le_rfl).1 (hT Q le_rfl).2 ((a3 Q 2).trans (pairIdentity (by norm_num)))⟩,
    fun ω U u v => ?_, fun Γ l a V b v c => ?_⟩
  · obtain ⟨k, k1Impl, χ, f, k2Impl, k3⟩ := rat μ₁ m
    exact ⟨k, k1Impl.trans f1, χ, f, fun i => ⟨LeOfAddRightLeOfNatLeTheory.ht (k2Impl i).1 f1, (k2Impl i).2⟩, k3⟩
  · rintro ⟨μ, m, t, t0, z⟩
    exact minpolyIdentity.ne _ (mp.mem m) ((smul_eq_zero_iff_right t0).1 z.symm)
  · obtain ⟨_, rfl, q⟩ := h.ge ⟨μ', rfl, oneNeZeroOneSmul _⟩
    exact (mp.sep _ m _ m').1 q
  · obtain ⟨c1, c2, -⟩ := op V (opt n D μ₀ h₀ Λ Λ V le_rfl gp.1 gp.1 v).1
    refine ⟨{f | ∀ y, (∃ q ∈ inrBound (B.X r) Θ e.σ V, IdealIndRenameBindData (Θ q) y) → eval y f = 0}, c2.symm.trans (Set.ext fun μ => and_congr_right fun u =>
      ⟨?_, fun h => pMemZ_2 c1 (mp.mem u) (oneNeZeroOneSmul _) fun f t => h f t _ ⟨μ, rfl, oneNeZeroOneSmul _⟩⟩)⟩
    rintro h f t x ⟨_, rfl, w⟩
    exact t x ⟨_, h, w⟩
  · have q := (Nat.le_add_left Q ω).trans (le _ 2)
    obtain ⟨c1, c2⟩ := hU (ω + Q) (Nat.le_add_left _ _) U u (v.trans (Submodule.span_mono fun _ t => ⟨t.1, LeOfAddRightLeOfNatLeTheory.ht t.2 (Nat.le_add_right _ _)⟩))
    convert matrixAckMembership zeroLocusGt (factorialBoundIdentity _ q) (by omega) mp.mem c1 c2 ((a3 _ 2).trans (singleMembership ω (by norm_num))) using 1
    refine Set.ext fun μ => ⟨?_, fun ⟨m, _, ν, t, w⟩ => let ⟨γ, i, z⟩ := (mp.sep _ t.1 _ m).1 w; ⟨γ, i, ν, t, z⟩⟩
    rintro ⟨γ, i, ν, t, rfl⟩
    have m := MixedShimura.mvPolynomialInProof_2.valuationSubringArithmeticAction.zModIff (γ := γ) (gp.1.1 γ i) t.1
    exact ⟨m, mp.mem m, ν, t, (mp.sep _ t.1 _ m).2 ⟨γ, i, rfl⟩⟩
  · obtain ⟨v', o⟩ := opt n D μ₀ h₀ Λ Γ V l gp.1 a v
    obtain ⟨c1, -, c3Impl⟩ := op V v'
    have q := fun i => (Nat.le_add_left Q b).trans (le _ i)
    have q2Impl := q 2
    have q4Impl := q 4
    obtain ⟨d1, d2, d3⟩ := (hx _ (q 3)).2 _ c1 (mvPolynomialOfNatLe (withLpEqStar zeroLocusGt (factorialBoundIdentity _ q2Impl) (by omega) (hT _ (Nat.le_add_left Q b)).2 c
      ((Nat.le_add_right b Q).trans (le _ 2))) ((grImpl.le _).trans (powBoundInProof_66 grImpl le_rfl)))
    have u4 : F (F^[3] (b + Q)) ≤ F^[4] (b + Q) := powBoundInProof_66 grImpl le_rfl
    have i : {W | OptimalWithin D μ₀ Γ V W} ⊆ (fun 𝒮 => isPullbackSpec (MixedShimura.hermitianDomain D μ₀) e.σ (Set.sUnion 𝒮)) ''
        𝒫 {W | SiegelModularVarieties.F.Optimal (B.X r) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M ⊥) (inrBound (B.X r) Θ e.σ V) W} := fun W w => by
      obtain ⟨𝒲, w1Impl, rfl⟩ := o W w
      refine ⟨{W' | SiegelModularVarieties.F.Optimal (B.X r) (isHomogeneousIdentity Θ) (subMembershipSubalgebra M ⊥) (inrBound (B.X r) Θ e.σ V) W' ∧ isPullbackSpec (MixedShimura.hermitianDomain D μ₀) e.σ W' ∈ 𝒲}, fun _ t => t.1,
        Subset.antisymm (fun μ ⟨m, W', t, z⟩ => ⟨_, t.2, m, z⟩) fun μ ⟨W₀, t, z⟩ => ?_⟩
      obtain ⟨W', t1, rfl⟩ := c3Impl W₀ (w1Impl W₀ t)
      exact ⟨z.1, W', ⟨t1, t⟩, z.2⟩
    refine ⟨(d1.powerset.image _).subset i, (ncard_le_ncard i (d1.powerset.image _)).trans ((ncard_image_le d1.powerset).trans ?_), fun W w => ?_⟩
    · rw [ncard_powerset _ d1]
      exact le_trans (LeOfAddRightLeOfNatLeTheory.L.evalIdentity_4 grImpl (x := b + Q) (i := 0) (j := 4) (show 2 ≤ b + Q by omega) (d2.trans u4)) (singleMembership b (by norm_num))
    obtain ⟨𝒮, t, rfl⟩ := i w
    refine matrixAckMembership zeroLocusGt (factorialBoundIdentity _ q4Impl) (by omega) mp.mem ?_ (fun w x w' x' z ⟨p, ⟨W', t1, t2⟩, t3Impl⟩ =>
      let ⟨p', univPiFinset, ltOfLeOfNeSubAddCancel⟩ := mvPolynomialOfNatLe (d3 W' (t t1)) u4 w x w' x' z ⟨p, t2, t3Impl⟩; ⟨p', ⟨W', t1, univPiFinset⟩, ltOfLeOfNeSubAddCancel⟩) ((a3 _ 4).trans (singleMembership b (by norm_num)))
    have f := d1.subset t
    clear w
    induction 𝒮, f using Set.Finite.induction_on with
    | empty => rw [sUnion_empty]; exact no.empty
    | insert _ _ ih => rw [sUnion_insert]; exact no.union _ _ (t (mem_insert _ _)).1.1 (ih fun _ u => t (mem_insert_of_mem _ u))
end MixedShimuraBounds.Q
