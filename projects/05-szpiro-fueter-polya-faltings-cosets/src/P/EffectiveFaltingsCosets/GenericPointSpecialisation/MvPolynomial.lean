module
public import P.EffectiveFaltingsCosets.SubvarietyHeightBounds.GroupConditionCondition
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.RestrictScalarsSpecialises
public import P.EffectiveFaltingsCosets.AdditionLawLogForms.CardinalLeTrdeg

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

namespace CharZeroMvPolynomialCondition

def mvPolynomialInProof_225 (ω : LogForms ρ) {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] (o : Fin (r + 1))
    (x : Fin (r + 1) → L) : Derivation E L L →ₗ[L] (Fin ω.g → L) where
  toFun D a := ω.value a o x D
  map_add' D D' := by funext a; simp [LogForms.value, mul_add, Finset.sum_add_distrib]
  map_smul' c D := by funext a; simp [LogForms.value, Finset.mul_sum, mul_left_comm]

theorem algebraMapMemSubmodule_6 {K M κ : Type} [Field K] [Field M] [Algebra K M] {g : ℕ} (e : κ → Fin g → K)
    {v : Fin g → K} (hvImpl : v ∈ Submodule.span K (Set.range e)) :
    (fun a => algebraMap K M (v a)) ∈ Submodule.span M (Set.range fun j a => algebraMap K M (e j a)) := by
  let f : (Fin g → K) →ₗ[K] (Fin g → M) := LinearMap.pi fun a => (Algebra.linearMap K M).comp (LinearMap.proj a)
  have h1 : f v ∈ (Submodule.span K (Set.range e)).map f := Submodule.mem_map_of_mem hvImpl
  rw [Submodule.map_span, ← Set.range_comp] at h1
  exact Submodule.span_le_restrictScalars K M _ h1

theorem valueMemSubmodule (ω : LogForms ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (hgen : IntermediateField.adjoin E (Set.range ξ) = ⊤) {m : ℕ}
    (e : Fin m → Fin ω.g → E)
    (he : ∀ D : Derivation E K K,
      (fun a => ω.value a o ξ D) ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)))
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.value a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  obtain ⟨n, y, hy⟩ := FiniteOfAlgebraicIndependentOreTheory.existsIsTranscendenceBasis_2 (C := K) hgen
  obtain ⟨bas, hbas⟩ := FiniteOfAlgebraicIndependentOreTheory.matrixIdentity_42 (C := K) (K := K) hy
  letI : Algebra K M := j.toRingHom.toAlgebra
  haveI : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have hexpImpl := algebraMapIdentity_77 (M := M) hy (fun i => bas i) hbas D
  have hsum : (fun a => ω.value a o (fun l => j (ξ l)) D) =
      ∑ i, D (j (y i)) • fun a => algebraMap K M (ω.value a o ξ (bas i)) := by
    funext a
    simp only [LogForms.value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => aevalIdentity_21 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ i, D (j (y i)) * algebraMap K M (bas i (ξ l)) := fun l => hexpImpl (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have := algebraMapMemSubmodule_6 (M := M) _ (he (bas i))
  simpa [← IsScalarTower.algebraMap_apply] using this

end CharZeroMvPolynomialCondition

namespace LogForms.GroupLaw
variable {ω : LogForms ρ} {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra k K] [Algebra E K]
  [IsScalarTower k E K]

theorem specialisesToAlgHom (G : ω.GroupLaw) (hρ : Homogeneous ρ) {P : G.Point K} {p : G.Point E}
    (h : P.Specialises E p) : P.Specialises E (G.map hρ (IsScalarTower.toAlgHom k E K) p) := by
  intro q e hq h0
  have hm := G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k E K) (Point.repInProof p)
  obtain ⟨u, -, hrep⟩ := hm.existsAlgebraMapRange (Point.repInProof (G.map hρ (IsScalarTower.toAlgHom k E K) p))
  rw [hrep, CharZeroMvPolynomialCondition.aevalEqAlgebraMap_2 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K) (p.1.rep l)) q = algebraMap E K (aeval p.1.rep q) :=
    CharZeroMvPolynomialCondition.aevalIdentity_21 (Algebra.ofId E K) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem toAlgHomEqT (G : ω.GroupLaw) (hρ : Homogeneous ρ) (t : G.Point E) :
    G.map hρ (IsScalarTower.toAlgHom k E E) t = t := by
  have h1 := G.hIdentity hρ (IsScalarTower.toAlgHom k E E) (IsScalarTower.toAlgHom k E E) t
  have h2 : (IsScalarTower.toAlgHom k E E).comp (IsScalarTower.toAlgHom k E E) = IsScalarTower.toAlgHom k E E := by
    ext; simp
  rw [h2] at h1
  exact G.injectiveRingHom hρ _ h1

end LogForms.GroupLaw

theorem hconstHaveI : CharZeroMvPolynomialCondition := by
  intro k _ _ r ι ρ hρ ω G hspImpl E K _ _ _ _ _ _ _ o ξ P hξ hP hgen hconst p q s hp hq hs
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨m, e, he⟩ := hconst
  have hELeK : ∀ D : Derivation E K K, (fun a => ω.value a o ξ D) ∈
      Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := fun D => (he _).1 ⟨D, trivial, rfl⟩
  let U := Submodule.span E (Set.range e)
  let containsSpecialLinear_16 := Module.finBasis E U
  let u : Fin (Module.finrank E U) → Fin ω.g → E := fun j => (containsSpecialLinear_16 j : Fin ω.g → E)
  have hu : LinearIndependent E u := containsSpecialLinear_16.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have heuImpl : ∀ j, e j ∈ Submodule.span E (Set.range u) := fun j => by
    have hj : e j ∈ U := Submodule.subset_span ⟨j, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨containsSpecialLinear_16.repr ⟨e j, hj⟩, ?_⟩
    have := congrArg Subtype.val (containsSpecialLinear_16.sum_repr ⟨e j, hj⟩)
    rw [Submodule.coe_sum] at this
    simpa only [Submodule.coe_smul] using this
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := CharZeroMvPolynomialCondition.existsInjectiveTensorProduct k E K K
  have logHeightInProof_11 : P.Specialises E P := fun _ _ _ h => h
  have hPs := G.specialisesToAlgHom hρ hs
  have S1 := G.restrictScalarsSpecialises hρ i i' hi logHeightInProof_11 hPs
  have S2Impl := G.restrictScalarsSpecialises hρ i i' hi hp hq
  obtain ⟨b, δ, x, hNatDegreeBound_3, hx, traceInProof_6, hxc, -⟩ := S1.exists_etaleChart hρ
  have hxtop : IntermediateField.adjoin E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← hgen]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin E (Set.range x)
    let algebraMapIdentity_13 : Fin (r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    let fractionRingSubring : Fin (r + 1) → F := fun l => algebraMap E F ((-s).1.rep l)
    have hPx : (P - G.map hρ (IsScalarTower.toAlgHom k E K) s).SrcCompatAevalIffTgtData fun l => (F.val.restrictScalars k) (algebraMapIdentity_13 l) := hx
    have hsy : (G.map hρ (IsScalarTower.toAlgHom k E K) (-s)).SrcCompatAevalIffTgtData fun l => (F.val.restrictScalars k) (fractionRingSubring l) :=
      G.pointGtHIdentityGt hρ (IsScalarTower.toAlgHom k E K) (LogForms.Point.repInProof (-s))
    obtain ⟨z, hz, -⟩ := G.subGt_3 (F.val.restrictScalars k) Subtype.val_injective
      (F.val.restrictScalars k) algebraMapIdentity_13 fractionRingSubring hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨c, -, hFromSpecIdentity_2⟩ := hz.existsAlgebraMapRange hP
    have ho : c * ((z o : F) : K) = 1 := by
      have := congrFun hFromSpecIdentity_2 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have hcF : c ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun hFromSpecIdentity_2 l]
    exact mul_mem hcF (z l).2
  have hTrdegEqBy : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤ Algebra.trdeg E K := by
    let L := IntermediateField.adjoin E (Set.range δ)
    let derivationMvPolynomial_13 : Fin (r + 1) → L := fun l => ⟨δ l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
    have hMvPolynomialIdentity_30 : IntermediateField.adjoin E (Set.range derivationMvPolynomial_13) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have hAlgebraMapLeT : ω.AevalCondition b derivationMvPolynomial_13 := ⟨traceInProof_6.1, Subtype.ext traceInProof_6.2.1, fun i => Subtype.val_injective
      ((CharZeroMvPolynomialCondition.aevalIdentity_21 (L.val.restrictScalars k) derivationMvPolynomial_13 (ρ i)).symm.trans (traceInProof_6.2.2 i))⟩
    let W := CharZeroMvPolynomialCondition.mvPolynomialInProof_225 (E := E) ω b derivationMvPolynomial_13
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := hspImpl L b derivationMvPolynomial_13 hAlgebraMapLeT (D.restrictScalars k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact FiniteOfAlgebraicIndependentOreTheory.valueEqZero_34 D (S := Set.range derivationMvPolynomial_13)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, hMvPolynomialIdentity_30 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin E (Set.range derivationMvPolynomial_13)))
    have hSubmoduleBound_3 : Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (e j a)) ≤
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) :=
      Submodule.span_le.2 (Set.range_subset_iff.2 fun j => CharZeroMvPolynomialCondition.algebraMapMemSubmodule_6 u (heuImpl j))
    have hc : ∀ j : K →ₐ[E] K₂, ω.AevalCondition o fun l => j (ξ l) := fun j =>
      ⟨hξ.1, by simp [hξ.2.1], fun i =>
        (CharZeroMvPolynomialCondition.aevalIdentity_21 (j.restrictScalars k) ξ (ρ i)).trans (by rw [hξ.2.2 i, map_zero])⟩
    have hmemL : ∀ D, (fun a => algebraMap L K₂ (W D a)) ∈
        Submodule.span K₂ (Set.range fun j a => algebraMap E K₂ (u j a)) := by
      intro D
      obtain ⟨D₂, hPowBound_75⟩ := FiniteOfAlgebraicIndependentOreTheory.algebraMapIdentity_16 (C := L) (K := K₂) D
      have hQ1Impl := G.pointGtHIdentityGt hρ (i.restrictScalars k) hP
      have hQ2Impl := G.pointGtHIdentityGt hρ (i'.restrictScalars k) hP
      have periodPair : (fun a => algebraMap L K₂ (W D a)) =
          (fun a => ω.value a o (fun l => i (ξ l)) D₂) - fun a => ω.value a o (fun l => i' (ξ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (G.invariant K₂ _ _ _ _ δ o o b hQ1Impl hQ2Impl hNatDegreeBound_3 (hc i) (hc i') traceInProof_6 a (D₂.restrictScalars k))
        simp only [W, CharZeroMvPolynomialCondition.mvPolynomialInProof_225, LinearMap.coe_mk, AddHom.coe_mk, LogForms.value, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (CharZeroMvPolynomialCondition.aevalIdentity_21 (L.val.restrictScalars k) derivationMvPolynomial_13 _).symm
        · exact (hPowBound_75 (derivationMvPolynomial_13 l)).symm
      rw [periodPair]
      exact hSubmoduleBound_3 (Submodule.sub_mem _ (CharZeroMvPolynomialCondition.valueMemSubmodule ω o ξ hgen e hELeK i D₂)
        (CharZeroMvPolynomialCondition.valueMemSubmodule ω o ξ hgen e hELeK i' D₂))
    have h1 := CharZeroMvPolynomialCondition.trdegLeR (M := K₂) hMvPolynomialIdentity_30 W hW u hmemL
    have h2 := CharZeroMvPolynomialCondition.cardinalLeTrdeg_3 hgen (CharZeroMvPolynomialCondition.mvPolynomialInProof_225 (E := E) ω o ξ) u hu
      fun j => by
        obtain ⟨D, -, hD⟩ := (he _).2 (CharZeroMvPolynomialCondition.algebraMapMemSubmodule_6 (M := K) e (containsSpecialLinear_16 j).2)
        exact ⟨D, hD⟩
    exact h1.trans h2
  have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
      Algebra.trdeg E (IntermediateField.adjoin E (Set.range x)) := by
    rw [hxtop, IntermediateField.topEquiv.trdeg_eq]; exact hTrdegEqBy
  have NumberFieldIndepConditionCondition := S1.specialisesInProof_2 hNatDegreeBound_3 hx traceInProof_6.2.1 hxc.2.1 ht
  have NumberFieldFinrankCondition_7 := G.toAlgHomSpecialises hρ (NumberFieldIndepConditionCondition.trans S2Impl) (-s)
  simpa only [map_neg, G.toAlgHomEqT hρ, sub_neg_eq_add, sub_add_cancel] using NumberFieldFinrankCondition_7

end Corollaries.LogCotangent
