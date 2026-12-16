import P.ShafarevichVarieties.EffectiveVarietyCounts.GaugeEffectiveData
import P.ShafarevichVarieties.ComputableSearch.NPderiv

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ProjectiveVarieties.E
attribute [local irreducible] adjugateEqPerm Pt TotalDegreeMatrixCondition matrixInProof_24 MatrixPderivGtNotAndCases Dt PrimrecPrimrecRelCondition EncPrimrecCondition

theorem effectiveData_6 : EffectiveData → ProjectiveVarietiesCondition_40 := by
  intro o Γ J _ _ t N G hN hG n d m e hn hd hm he
  have K : SchemeBranchSmoothCurveIntegralData := o.toLogPairUnpairMoreSearchData.toSchemeBranchSmoothCurveIntegralData
  have y := fractionRingSubring K hN
  obtain ⟨s, sg⟩ := o.effectiveInProof_3.2 Γ J t N G hN hG
  constructor
  · have a1 := nodeInProof K y (Φ := fun a x => x ∈ {x | Pt (G a) x}) fun Δ σ c x hx => zModIff K (pYImpl K c y) (S := fun b => {x | Pt (G (σ b)) x}) (pS K c s) hx
    have a2 := o.effectiveInProof_4.2.2 Γ (fun _ => Fin 2) (addIdentity_270 K Γ) N e (fun a q => ¬ ((∀ x ∈ {x | Pt (G a) x}, eval x (q 0 * q 1) = 0) →
      (∀ x ∈ {x | Pt (G a) x}, eval x (q 0) = 0) ∨ ∀ x ∈ {x | Pt (G a) x}, eval x (q 1) = 0)) hN he fun Δ σ q c hq => by
        have q0 := CardMvPolynomialCondition_2.morSelGt K (G := q) hq (supportEqUpdate Δ (0 : Fin 2))
        have q1Impl := CardMvPolynomialCondition_2.morSelGt K (G := q) hq (supportEqUpdate Δ (1 : Fin 2))
        have v := fun f hf => CardMvPolynomialCondition_2.valuationBound_4 K (pYImpl K c y) (S := fun b => {x | Pt (G (σ b)) x}) (pS K c s) (f := f) hf
        exact notAevalOneNeZero K (integrableGtNorm K (v _ (mulGt_14 K q0 q1Impl)) (tautoIffDefGt K (v _ q0) (v _ q1Impl)))
    exact continuousAtGt (analyticAtGtPolynomial K a1 (notAevalOneNeZero K a2)) fun a => and_congr Iff.rfl ⟨fun H ⟨q, u, v⟩ => v (H (q 0) (q 1) (u 0) (u 1)),
      fun H p q u v => by_contra fun w => H ⟨![p, q], Fin.forall_fin_two.2 ⟨u, v⟩, w⟩⟩
  have n1 : PrimrecPredEncCondition Γ fun a => n a + 1 := addGt_3 K hn (coeffEqSupport 1)
  have hc : PrimrecPredEncCondition Γ fun a => N a - (n a + 1) := subGt_4 K hN n1
  have hb : PrimrecPredEncCondition Γ fun a => e a + m a * ((N a - (n a + 1)) * (d a - 1)) := addGt_3 K he (mulGt_19 K hm (mulGt_19 K hc (subGt_4 K hd (coeffEqSupport 1))))
  have hE : PrimrecPredEncCondition Γ fun a => e a + m a * (n a + 1) := addGt_3 K he (mulGt_19 K hm n1)
  have tA := derivationGt K t hc
  have tB := derivationGt K y hc
  have nInProof_4 := submoduleZMod_12 K y tA
  have addBoundGt := fractionRingSubring K n1
  have hM := euclideanSpace.mulIdentity_5 K (Γ := Γ) (G := fun a (u : (Fin (N a - (n a + 1)) → J a) × (Fin (N a - (n a + 1)) → Fin (N a))) => adjugateEqPerm (G a) u.1 u.2)
    fun _ σ c _ hu => (CardMvPolynomialCondition_2.natDegreeEqEval K c (G := fun a => elimInProof_7 (N a - (n a + 1)) (G a)) (sg _ hc) (CardMvPolynomialCondition_2.inrGt K (J := fun b => J (σ b)) hu :) :)
  have a := o.effectiveInProof_4.2.2 Γ _ (submoduleZMod_12 K addBoundGt nInProof_4) N _ (fun a q => (∀ r, (q r).IsHomogeneous (e a + m a * ((N a - (n a + 1)) * (d a - 1))) ∧
      ∀ v : (Fin (N a) × (Fin (N a - (n a + 1)) → J a)) × (Fin (N a - (n a + 1)) → Fin (N a)), ∀ x ∈ {x | Pt (G a) x},
        x v.1.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, r.2)) * eval x (adjugateEqPerm (G a) v.1.2 v.2) ^ m a =
          x r.2.1 ^ (e a + m a * (n a + 1)) * eval x (q (r.1, v.1)) * eval x (adjugateEqPerm (G a) r.2.2 v.2) ^ m a) ∧
      ∃ (x : Fin (N a) → ℂ) (u : _) (w : Fin (n a) → Fin (N a) → ℂ), x ∈ {x | Pt (G a) x} ∧ (∀ b j, ∑ i, eval x (pderiv i (G a j)) * w b i = 0) ∧
        ∀ c : Fin (n a + 1) → ℂ, ∑ i, c i * eval x (q (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (q (i, u))) * w b j = 0) → c = 0)
    hN hb fun Δ σ q c hq => by
      refine analyticAtGtPolynomial K (algebraicIndependentElim K (pYImpl K c (submoduleZMod_12 K addBoundGt nInProof_4)) fun Θ τ c' r hr => ?_) (hcoordEach.ex K (pYImpl K c y) (pYImpl K c addBoundGt) (pYImpl K c (fractionRingSubring K hn)) (pYImpl K c t)
        (g := fun b => G (σ b)) (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := G) hG) (S := fun b => {x | Pt (G (σ b)) x}) (pS K c s) (pYImpl K c nInProof_4) (h := q) hq)
      have k := renameEqCoeff K c c'
      have p := euclideanSpace.mulIdentity_5 K (Γ := Θ) (G := fun z u => q (τ z) ((r z).1, u)) fun _ _ l _ hu =>
        (CardMvPolynomialCondition_2.natDegreeEqEval K (renameEqCoeff K c' l) (G := q) hq (derivationSubmodule K (sumInProof K l (derivationMatrixGt K hr).1 :) hu :) :)
      exact analyticAtGtPolynomial K ((o.effectiveInProof_4.1 Θ _ (pYImpl K k y)).2 (fun _ => Set.univ) (fun z => q (τ z) (r z)) _ (CardMvPolynomialCondition_2.univMembership_4 K Θ) (CardMvPolynomialCondition_2.natDegreeEqEval K c' (G := q) hq hr :) (oneLtValuation K k hb :)).2.2.1
        (hcoordEach.existsCastSubmatrix K (pYImpl K k y) (pYImpl K k tA) (pYImpl K k tB) (S := fun b => {x | Pt (G (σ (τ b))) x}) (pS K k s) (h := fun z u => q (τ z) ((r z).1, u))
          (M := fun z u => adjugateEqPerm (G (σ (τ z))) u.1 u.2) p (CardMvPolynomialCondition_2.morMvPolynomialGt K k (G := fun a u => adjugateEqPerm (G a) (Prod.fst u) (Prod.snd u)) hM :) (oneLtValuation K k hE :) (oneLtValuation K k hm :)
          (derivationMatrixGt K hr).2)
  have g : ∀ a (h : Fin (N a) × (Fin (N a - (n a + 1)) → J a) → AddSubmonoidSubmoduleCarrier (N a) ℂ) u u' κ x, eval x (linearIndependentIdentity (n a) (m a) (e a) (G a) h u u' κ) = 0 ↔
      x u'.1 ^ (e a + m a * (n a + 1)) * eval x (h u) * eval x (adjugateEqPerm (G a) u'.2 κ) ^ m a =
        x u.1 ^ (e a + m a * (n a + 1)) * eval x (h u') * eval x (adjugateEqPerm (G a) u.2 κ) ^ m a := fun a h u u' κ x => by
    simp only [linearIndependentIdentity, map_sub, map_mul, map_pow, eval_X, sub_eq_zero]
  refine continuousAtGt a fun a => ⟨?_, ?_⟩
  · rintro ⟨h, u, v⟩
    exact ⟨fun r => h r.1 r.2, fun r => (u r.1 r.2).1.totalDegree_le, fun r => ⟨(u r.1 r.2).1, fun w x p =>
      (g a (h r.1) r.2 w.1 w.2 x).1 ((u r.1 r.2).2 w.1 w.2 x p)⟩, v⟩
  · rintro ⟨q, -, u, v⟩
    exact ⟨fun i r => q (i, r), fun i r => ⟨(u (i, r)).1, fun r' κ x p => (g a (fun r => q (i, r)) r r' κ x).2 ((u (i, r)).2 (r', κ) x p)⟩, v⟩
end ProjectiveVarieties.C
