import P.SpecialClosureComplexity.AuxiliaryModularForms.MemSubtypeFinSigmaFinEquiv
import P.SpecialClosureComplexity.AuxiliaryModularForms.AddIdentityLie
import P.PureShimuraVarieties.DerivativeEstimates.BijDifferentiableOn

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace PureShimura.AuxiliaryModularForms.A
open Matrix Module Topology
open AutomorphicForms.P (pullIff)

theorem degreeEqValuation (lieCondition_2 : mvPolynomialInProof_2.BaseConditionMinpolyIdentity) {D : Dt} (C : D.BaseBaseIsAlgebraicYData) (c : MonodromyFramework.MatrixIsOpenConvexIsConnectedData D) {U y} (n : D.SubSubmoduleCondition U y) : ∃ T : Submodule ℂ (Fin c.N → ℂ),
    finrank ℂ T = D.minpolyIdentity U y ∧ ∀ g, D.OpensDifferentiableAtToMulData g → (∀ x ∈ D.submoduleSubmodule U y, g x = 0) → ∀ v ∈ T, fderiv ℂ (fun v => g (c.pt v)) (c.cd y) v = 0 := by
  have b := (C.base 3 three_pos dvd_rfl).1
  obtain ⟨r, Φ, tendstoGtAtTop, e, m, d, i⟩ := lieCondition_2 D 3 _ _ _ three_pos dvd_rfl b U y n
  have B := Metric.ball_mem_nhds (0 : Fin (D.minpolyIdentity U y) → ℂ) tendstoGtAtTop
  have ψ : HasFDerivAt (fun w => c.cd (Φ w)) (fderiv ℂ (fun w => c.cd (Φ w)) 0) 0 := (differentiableAt_pi.2 fun p =>
    (d (c.cd · p) ((pullIff c).2 ((differentiable_apply p).differentiableOn.congr fun v h =>
      congrFun (c.bij.1 v h).2 p))).differentiableAt B).hasFDerivAt
  generalize fderiv ℂ (fun w => c.cd (Φ w)) 0 = T at ψ
  have k : ∀ g, D.OpensDifferentiableAtToMulData g → HasFDerivAt (fun w => g (Φ w)) ((fderiv ℂ (fun v => g (c.pt v)) (c.cd y)).comp T) 0 := fun g h =>
    (HasFDerivAt.comp (g := fun v => g (c.pt v)) 0 (by rw [e]; exact (((pullIff c).1 h).differentiableAt
      (c.op.1.mem_nhds (c.bij.2 y n.1).1)).hasFDerivAt) ψ).congr_of_eventuallyEq (Filter.mem_of_superset B fun w a =>
        congrArg g (c.bij.2 _ (m w a).1).2.1.symm)
  refine ⟨T.toLinearMap.range, (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun v z => ?_)).trans
    (finrank_fin_fun ℂ), ?_⟩
  · let L : (Fin (D.minpolyIdentity U y + 1) → ℂ) →L[ℂ] Fin (D.minpolyIdentity U y) → ℂ := .pi fun p => .proj p.succ
    have := ((hasFDerivAt_apply (𝕜 := ℂ) 0 0).const_add (1 : ℂ)).smul (HasFDerivAt.comp (0 : Fin (D.minpolyIdentity U y + 1) → ℂ)
      (hasFDerivAt_pi.2 fun j => k _ (b.differentiableAtGtTop j).1) L.hasFDerivAt)
    refine congrArg Fin.tail (i 1 one_ne_zero (a₁ := Fin.cons 0 v) (a₂ := 0) ((DFunLike.congr_fun this.fderiv _).trans
      (.trans (funext fun j => ?_) (map_zero _).symm)))
    simp [show L (Fin.cons 0 v) = v from rfl, show T v = 0 from z]
  rintro g h z _ ⟨v, rfl⟩
  exact DFunLike.congr_fun ((k g h).unique ((hasFDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq
    (Filter.mem_of_superset B fun w a => z _ (m w a)))) v

theorem aevalNeElim {S : EvenAevalIdentityValuationData} (lieCondition_2 : mvPolynomialInProof_2.BaseConditionMinpolyIdentity) (addBound_2 : MonodromyFramework.BasisDifferentiableCondition) (addBound_3 : F.LieSubmoduleCondition) (dimInProof_3 : F.LieSubmoduleSubmoduleCondition) (autInProof_2 : IsDomainSubmoduleCondition) : UltrafilterDerivationCondition S := fun _ =>
  ⟨0, fun D Γ M w Ξ Y s 𝔇 β h x δ _ ch dl _ U y₀ n _ => by
  classical
  obtain ⟨c, -⟩ := addBound_2 D
  obtain ⟨ω, hω⟩ := existsBij c L.lieInProof_3 L.lieInProof_6 ch.analyticAtLeTrans.1
  have ho := fun r => ((autInProof_2 D M w).2.1 r).1
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Prop, ∀ m, P m ↔ ∃ (g : Fin m → subringPadicAlgCl D M w) (j : Fin m → mvPolynomialSubring_2 D), (∀ a, (∃ k, g a ∈ submoduleInProof_9 M w Γ k) ∧
      ∀ y ∈ D.submoduleSubmodule U y₀, instMulIdentityCard (g a) y = 0) ∧ ∃ y ∈ D.submoduleSubmodule U y₀, instMulIdentityCard (of fun a b => δ (j b) (g a)).det y ≠ 0 := ⟨_, fun _ => .rfl⟩
  have valuationLePow : ∀ m, P m → m + D.minpolyIdentity U y₀ ≤ W.existsFderivContDiff D := fun m p => by
    obtain ⟨g, j, g1, y, u, z⟩ := (hP m).1 p
    obtain ⟨n', e⟩ := (dimInProof_3 D U y₀ n).1 y u
    obtain ⟨T, t1, t2⟩ := degreeEqValuation lieCondition_2 (S.C D) c n'
    have := (show LinearIndependent ℂ fun a => (⟨(fderiv ℂ (fun v => instMulIdentityCard (g a) (c.pt v)) (c.cd y)).toLinearMap,
      (Submodule.mem_dualAnnihilator _).2 (t2 _ (ho _) fun x v => (g1 a).2 x ⟨v.1, sub_add_sub_cancel x y y₀ ▸ add_mem v.2 u.2⟩)⟩ :
        T.dualAnnihilator) from Fintype.linearIndependent_iff.2 fun a o => by
      rw [difPosCastEq u.1, AlgHom.map_det] at z
      refine congrFun (eq_zero_of_vecMul_eq_zero z (funext fun b => ?_))
      choose k hk using fun a => (g1 a).1
      have o' : ∑ i, a i • (Fin.cons (k i * instMulIdentityCard (g i) y) fun p => W.pderivEqTotalDegree D (β p) (instMulIdentityCard (g i)) y : mvPolynomialSubring_2 D → ℂ) = 0 := funext
        (Fin.cases (by simp [fun i => (g1 i).2 y u]) fun p => by
          simpa [← hω, fun i => fderivIdentity_36 c u.1 (ω p) (((pullIff c).1 (ho (g i))).differentiableAt
            (c.op.1.mem_nhds (c.bij.2 y u.1).1))] using congrArg (·.1 (ω p)) o)
      have := congrArg (fun v => h y * cramer (of fun j => (Fin.cons (s y j) fun p => W.pderivEqTotalDegree D (β p) (s · j) y : mvPolynomialSubring_2 D → ℂ))ᵀ v (j b)) o'
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, mul_zero, Finset.mul_sum,
        smul_eq_mul] at this
      refine (Finset.sum_congr rfl fun i _ => ?_).trans this
      rw [mul_left_comm, cramer_transpose_apply]
      exact congrArg _ ((difPosCastEq u.1 _).symm.trans ((dl (j b)).2 _ _ (Submodule.span_mono (by
        exact fun _ ⟨f, p, q⟩ => ⟨f, ⟨p.1, fun γ o => p.2 γ (ch.subMembership.1.2.2.1 o)⟩, q⟩) (hk i)) y u.1))).fintype_card_le_finrank
    have := Subspace.finrank_add_finrank_dualAnnihilator_eq T
    have := (linearIndependentIdentity_3 c L.lieInProof_3 L.lieInProof_6 ch.analyticAtLeTrans.1 hω).2
    simp only [Fintype.card_fin, finrank_fin_fun] at *
    omega
  obtain ⟨m, p, q⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun m => ¬ P m) (not_not.2 ((hP 0).2 ⟨default, default,
    fun a => a.elim0, y₀, ⟨n.1, sub_self y₀ ▸ zero_mem _⟩, by rw [difPosCastEq n.1]; simp⟩)) ⟨W.existsFderivContDiff D + 1, fun p => by have := valuationLePow _ p; omega⟩
  obtain ⟨g, j, g1, y, u, z⟩ := (hP m).1 (not_not.1 p)
  refine ⟨Finset.univ.image j, (Nat.add_le_add_right (Finset.card_image_le.trans_eq (Finset.card_fin m)) _).trans
    (valuationLePow m (not_not.1 p)), fun k g₀ a b i => ((addBound_3 D U y₀ n).2.2.2.2.2.2.2.1 _ _ (ho _) (ho _) fun y u => by_contra fun o =>
      q ((hP _).2 ⟨Fin.cons g₀ g, Fin.cons i j, Fin.cases ⟨⟨k, a⟩, fun y u => (b y u).1⟩ g1, y, u, fun z => o ?_⟩)).resolve_right
        fun o => z (o y u)⟩
  rw [difPosCastEq u.1, det_succ_row_zero, Fin.sum_univ_succ, map_add, map_sum, Finset.sum_eq_zero fun l _ => by
    rw [map_mul, map_mul, mul_assoc]
    exact mul_eq_zero_of_right _ (mul_eq_zero_of_left ((difPosCastEq u.1 _).symm.trans
      ((b y u).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)))) _), add_zero, Fin.val_zero, pow_zero, one_mul, map_mul] at z
  rw [difPosCastEq u.1, difPosCastEq u.1]
  exact z⟩

end PureShimura.AuxiliaryModularForms.A
