import P.ShafarevichVarieties.DerivationsAtValuations.RingsPatchesGlobalData
import P.ShafarevichVarieties.AlternantForms.CardFactorialFinsuppMembershipMap

set_option autoImplicit false

noncomputable section

open MvPolynomial SmoothHypersurfaces Topology

namespace ProjectiveVarieties
namespace MemFinsuppAntidiagAndCongrRightTheory
variable {N : ℕ} {A B K J J' : Type} [CommRing A] [CommRing B] [Field K] (φ : A →+* B) (ψ : B →+* K)

theorem genIdentity_22 (G : J → AddSubmonoidSubmoduleCarrier N A) : gen (toAffinePoint φ G) = (gen G).map (map φ : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N B) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem subringIff_14 (G : J → AddSubmonoidSubmoduleCarrier N A) (x : Fin N → K) : subringInProof_3 (gen (toAffinePoint φ G)) ψ x ↔ subringInProof_3 (gen G) (ψ.comp φ) x := by
  rw [genIdentity_22]
  refine and_congr_right' ⟨fun h f m => (eval₂_map φ x ψ f).symm.trans (h _ (Ideal.mem_map_of_mem _ m)), fun h f m => ?_⟩
  have l : (gen G).map (map φ : AddSubmonoidSubmoduleCarrier N A →+* AddSubmonoidSubmoduleCarrier N B) ≤ RingHom.ker (eval₂Hom ψ x) :=
    Ideal.map_le_iff_le_comap.2 fun g q => (eval₂_map φ x ψ g).trans (h g q)
  exact l m

theorem tangentIff (G : J → AddSubmonoidSubmoduleCarrier N A) (x w : Fin N → K) (h : w ∈ tangent (gen (toAffinePoint φ G)) ψ x) : w ∈ tangent (gen G) (ψ.comp φ) x := fun f m => by
  have := h (map φ f) ((genIdentity_22 φ G).ge (Ideal.mem_map_of_mem _ m))
  simpa only [pderiv_map, eval₂_map] using this

variable {σ : DepTauCardDepData} (P : GenData σ A)

theorem ringHomIdentity_2 (β : Fin σ.q) (x : Fin σ.N' → K) (i : Fin σ.r) : (P.toAffinePoint φ).mvPolynomialEqAeval ψ β x i = P.mvPolynomialEqAeval (ψ.comp φ) β x i :=
  funext fun j => by simp only [GenData.mvPolynomialEqAeval, GenData.toAffinePoint, eval₂_map]

theorem ringHomIdentity (β : Fin σ.q) (x : Fin σ.N' → K) (w : Fin σ.r × Fin σ.n → Fin σ.N' → K) :
    (P.toAffinePoint φ).natDegreeIdentity ψ β x w = P.natDegreeIdentity (ψ.comp φ) β x w := by
  simp only [GenData.natDegreeIdentity, GenData.toAffinePoint, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map]

theorem evalPts {G : J → AddSubmonoidSubmoduleCarrier σ.N A} {G' : J' → AddSubmonoidSubmoduleCarrier σ.N' A} (h : IsHomogeneousPtsSubringGenData G G' P) : IsHomogeneousPtsSubringGenData (toAffinePoint φ G) (toAffinePoint φ G') (P.toAffinePoint φ) := by
  refine ⟨fun β => ⟨(h.hom β).1.map φ, (h.hom β).2.1.map φ, fun i => ⟨congrArg (map φ) ((h.hom β).2.2 i).1, fun j => (((h.hom β).2.2 i).2 j).map φ⟩⟩,
    fun K _ ψ x o => ?_⟩
  have e : ∀ β, eval₂ ψ x ((P.toAffinePoint φ).h β) = eval₂ (ψ.comp φ) x (P.h β) := fun β => eval₂_map φ x ψ _
  obtain ⟨a, b⟩ := h.pts K (ψ.comp φ) x ((subringIff_14 φ ψ G' x).1 o)
  simp only [e, ringHomIdentity_2, ringHomIdentity, subringIff_14]
  exact ⟨a, fun β n => ⟨(b β n).1, fun β' n' => ⟨((b β n).2 β' n').1, fun w t => ((b β n).2 β' n').2 w fun c => tangentIff φ ψ G' x _ (t c)⟩⟩⟩

theorem zeroMulIsHomogeneousOne {n d a b : ℕ} {G : J → AddSubmonoidSubmoduleCarrier N A} (h : IsHomogeneousGenCondition n d a b G) : IsHomogeneousGenCondition n d 0 0 G := by
  obtain ⟨e, γ, -, c⟩ := h.2.2
  refine ⟨h.1, h.2.1, 0, fun _ _ => 1, fun _ _ => ?_, fun K _ ψ x n z => ?_⟩
  · rw [Nat.zero_mul]
    exact isHomogeneous_one _ _
  · obtain ⟨w, -, i, s, -⟩ := c K ψ x n z
    exact ⟨w, 1, i, s, one_ne_zero, fun l S => by simp⟩

theorem coeffIdentityEqCoeff {k : Type} [CommRing k] [Algebra k A] (D : Derivation k A A) (F : AddSubmonoidSubmoduleCarrier N A) (α : Fin N →₀ ℕ) : (coeffIdentity_6 D F).coeff α = D (F.coeff α) := by
  simp only [coeffIdentity_6, coeff_sum, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

end MemFinsuppAntidiagAndCongrRightTheory

theorem coeffMapFinsuppMembershipMap : CramerGeneratesSolutionsGlobalData → ArithmeticAbelianHeightsCondition_5 := by
  intro o p k A J J' _ _ _ _ _ _ U Φ hU hΦ
  have holo : ∀ (N : ℕ) (f : AddSubmonoidSubmoduleCarrier N A), AnalyticOnNhdCoeffCondition U fun y => map (Φ y : A →+* ℂ) f := by
    intro N f α
    simp only [coeff_map]
    exact hΦ _
  refine ⟨fun N n d a b G hG => ⟨MemFinsuppAntidiagAndCongrRightTheory.zeroMulIsHomogeneousOne hG, TendstoFilterCondition.finsuppMembership o.toInrGtFlowData G U (fun y => (Φ y : A →+* ℂ)) hG hU hΦ, fun q δ c y v hvImpl => ?_⟩,
    fun σ G G' P h h' hP => ⟨TendstoFilterCondition.finsuppMembership o.toInrGtFlowData G U (fun y => (Φ y : A →+* ℂ)) h hU hΦ, TendstoFilterCondition.finsuppMembership o.toInrGtFlowData G' U (fun y => (Φ y : A →+* ℂ)) h' hU hΦ,
      fun β => ⟨holo _ _, holo _ _, fun _ _ => holo _ _⟩, fun y _ => MemFinsuppAntidiagAndCongrRightTheory.evalPts _ P hP⟩⟩
  funext j
  ext α
  simp only [elimGt, differentiableOnGtFderiv, toAffinePoint, coeff_sum, coeff_monomial, coeff_map, Finset.sum_apply, Pi.smul_apply, coeff_smul, smul_eq_mul,
    MemFinsuppAntidiagAndCongrRightTheory.coeffIdentityEqCoeff, RingHom.coe_coe]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact hvImpl _
  · have h0 : (G j).coeff α = 0 := by
      refine (hG.1 j).coeff_eq_zero fun hdegImpl => hα ?_
      rw [finsuppAntidiagUniv, Finset.mem_finsuppAntidiag]
      exact ⟨(Finsupp.degree_eq_sum α).symm.trans hdegImpl, Finset.subset_univ _⟩
    simp [h0]

end ProjectiveVarieties
