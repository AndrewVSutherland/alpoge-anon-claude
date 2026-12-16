import P.MixedShimuraVarieties.CutOutByForms.MatrixSubmoduleCompletionCondition
import P.MixedShimuraVarieties.CutOutByForms.SubmoduleCompletion
import P.MixedShimuraVarieties.CutOutByForms.IsPullbackSpec
import P.MixedShimuraVarieties.CutOutByForms.FinSuccEquivDim
import P.MixedShimuraVarieties.CutOutByForms.Forms
import P.MixedShimuraVarieties.CutOutByForms.TransitionMap

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.CharZeroSubmoduleCondition
open Matrix PureShimura MixedShimura Set MvPolynomial
open OptimalSubvarieties.JacobiForms (computableGtSub ackMembershipMembership oneNeZeroOneSmul closedInProof_2 valueNeZero_41)
open PureShimuraBounds.B.NcardLeNcardElimNoneTheory (isPullbackSpec topEqAlg)
open SiegelOptimalBounds (MvPolynomialEvalCondition_5 SubfieldWittVectorCondition Le integralBoundEqMin)
open MixedSiegelBounds.A (univInProof_2 univInProof_10 univCard kkImpl)
open SiegelModularVarieties.F (isHomogeneousIdentity)

section
variable {P κ : Type} {X Y : Set P} {θ : P → κ → ℂ} {b : ℕ}
theorem closedUniv (h : MvPolynomialEvalCondition_5 X θ univ b Y) : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Y := by
  obtain ⟨𝒢, a, rfl⟩ := h
  exact ⟨(fun P τ => eval (θ τ) P) '' 𝒢, image_subset_iff.2 fun P m => let ⟨⟨k, _, u⟩, v⟩ := a P m; ⟨k, P, u, v, rfl⟩,
    Set.ext fun σ => and_congr_right fun _ => by rw [forall_mem_image]⟩
theorem existsUniv (no : SiegelModularVarieties.F.EmptyClosedUnionDimData X (isHomogeneousIdentity θ)) (h : SiegelModularVarieties.F.ClosedImpl X (isHomogeneousIdentity θ) Y) : ∃ b, MvPolynomialEvalCondition_5 X θ univ b Y := by
  obtain ⟨Z, ⟨⟨b, c⟩, l⟩, m⟩ := no.wf {Z | (∃ b, MvPolynomialEvalCondition_5 X θ univ b Z) ∧ Y ⊆ Z} ⟨X, ⟨0, ∅, by simp, by simp⟩, computableGtSub h⟩
    fun Z z => z.1.elim fun _ => closedUniv
  refine ⟨b, (l.antisymm fun σ u => by_contra fun n => ?_) ▸ c⟩
  obtain ⟨_, ⟨e, Q, p, q, rfl⟩, w, v⟩ := valueNeZero_41 h (computableGtSub (closedUniv c) u) n
  have k : MvPolynomialEvalCondition_5 X θ univ (max b e) {τ ∈ X | ∀ P ∈ ({Q} : Set _), eval (θ τ) P = 0} :=
    ⟨{Q}, by rintro _ rfl; exact ⟨⟨e, le_max_right b e, p⟩, q⟩, rfl⟩
  exact v ((m ⟨⟨_, univInProof_10 (univInProof_2 c (le_max_left b e)) k⟩, fun x y => ⟨l y, computableGtSub h y, by rintro _ rfl; exact w x y⟩⟩
    inter_subset_left u).2.2 Q rfl)
end

variable {n δ : ℕ} {D : Datum n} {μ₀ μ μ' : MatrixMvPolynomialCondition n ℂ} {Γ : Subgroup (memPts n)} {V : Set (MatrixMvPolynomialCondition n ℂ)}
theorem eqvIffCast : Eqv D.numberFieldEqOne Γ μ μ' ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ :=
  ⟨fun ⟨γ, u, s, v, e⟩ => ⟨γ, u, by
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (forall_mem_image.2 fun x v => by
      rw [show x = 0 from v]; exact funext fun _ => Rat.cast_zero) v, PureShimura.L.valueEqZero, add_zero, mul_one] at e⟩,
    fun ⟨_, u, e⟩ => e ▸ MixedShimura.mvPolynomialInProof_2.comapAlgebraMap_2 u μ⟩
theorem gBound {F} (h : F ∈ MixedShimura.forms D μ₀ Γ) : ∃ δ, F ∈ formsLe D μ₀ Γ δ :=
  let ⟨k, s, f, a, b⟩ := h
  ⟨k + ∑ χ ∈ s, ∑ i, ((χ i).num.natAbs + (χ i).den), k, Nat.le_add_right _ _, s, f, fun χ u => ⟨fun i => by
    have := (Finset.single_le_sum (f := fun i => (χ i).num.natAbs + (χ i).den) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Finset.single_le_sum (f := fun χ : MatrixMvPolynomialCondition n ℚ => ∑ i, ((χ i).num.natAbs + (χ i).den)) (fun _ _ => Nat.zero_le _) u)
    exact ⟨le_add_left (le_of_add_le_left this), le_add_left (le_of_add_le_right this)⟩, a χ u⟩, b⟩
theorem countableSubfield_2 (h : CutOutInWeight D μ₀ Γ δ V) : SiegelModularVarieties.F.ClosedImpl (MixedShimura.hermitianDomain D μ₀) (MixedShimura.forms D μ₀ Γ) V := h.imp fun _ u =>
  ⟨fun _ v => let ⟨k, _, s, f, a, b⟩ := u.1 v; ⟨k, s, f, fun χ u => (a χ u).2, b⟩, u.2⟩
theorem evalEqSuccAbove : MixedShimura.existsSurjectiveMapRingHom D μ₀ ⊤ = MixedShimura.hermitianDomain D μ₀ := sep_eq_self_iff_mem_true.2 fun _ _ => PureShimura.L.submoduleIff_3.2 fun _ => trivial
theorem mulNotMemNonunits {P κ : Type} {X : Set P} {Θ : P → κ → ℂ} {σ : MatrixMvPolynomialCondition n ℂ → P} {W W'} (s : W ⊆ W') : inrBound X Θ σ W ⊆ inrBound X Θ σ W' :=
  fun _ ⟨t, x, u, q⟩ => ⟨t, x, s u, q⟩

theorem rangeIdentityPderivIdentity (fx : SiegelOptimalBounds.subgroupRingAut) (psImpl : ClosedFormsCondition) : ModelSubmoduleCondition_7 := by
  intro n D μ₀ p Γ P κ _ X Θ 𝒯 subMembershipSubalgebra σ b c c' a minpolyIdentity s0 mp bbImpl cardFactorial _ le totalDegreeIffEval up mvPolynomialLeFinrank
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
  refine fun V v => ⟨grpOverEqSpan V v ▸ mulIdentity_9 _ (sc V v), fun δ k => ?_⟩
  obtain ⟨f1, f2, f3Impl⟩ := mvPolynomialLeFinrank _ _ (totalDegreeIffEval _ _ k)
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
  have powBoundCastInjective : 65536 ≤ c' (c δ) + b := le_add_left bbImpl
  have h : Fintype.card κ ≤ c' (c δ) + b := le_add_left cardFactorial
  have nb : (c' (c δ) + b + 2) ^ kkImpl (Fintype.card κ) ≤ PureShimuraBounds.A 1 (c' (c δ) + b) := (integralBoundEqMin powBoundCastInjective (Le.pow (Le.add (Le.subInProof_2 le_rfl) Le.ackBound)
    (Le.mul (Le.pow Le.ackBound (Le.mul (Le.add (Le.subInProof_2 h) Le.ackBound) (Le.add (Le.subInProof_2 h) Le.ackBound))) (Le.pow (Le.add (Le.subInProof_2 h) Le.ackBound)
      Le.ackBound)))).trans (ackBound_13 (by omega) (by omega))
  refine ⟨(f1.image _).subset i, (ncard_le_ncard i (f1.image _)).trans ((ncard_image_le f1).trans (f2.trans
    (((Nat.le_add_right _ b).trans (lt_ack_right 6 _).le).trans (le _)))), fun Y y => ?_⟩
  obtain ⟨W, u, rfl⟩ := i y
  exact ⟨_, up _ W (univInProof_2 (univCard fx minpolyIdentity u.1 (by omega) (MixedSiegelBounds.A.MvPolynomialUnivCondition.mono (f3Impl W u) (by omega))) nb), ⟨y.1, subset_rfl⟩, fun _ v _ => v.2⟩
end MixedShimuraBounds.CharZeroSubmoduleCondition
