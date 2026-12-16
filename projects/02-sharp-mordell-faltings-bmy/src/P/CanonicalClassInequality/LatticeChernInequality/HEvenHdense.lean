import P.CanonicalClassInequality.LatticeChernInequality.Count
import P.CanonicalClassInequality.LatticeChernInequality.StatementEqProofType
import P.CurvesOverFunctionFields.AutomorphismAge.EtaleCoordinatesRing

noncomputable section

namespace Arithmetic.Parshin.LatticeChernInequality

open Module FunctionFieldCurves IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem hEvenHdense : FilterConditionCondition_3 := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, submoduleEqZero_2 hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, pairIdentity, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have specInProof : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun pairIdentity ⟨z, hz⟩
  have submoduleInProof_166 : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v hvImpl => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 hvImpl
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [specInProof z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v hvImpl => by
    obtain ⟨z, hz, e⟩ := dec v hvImpl.1
    rwa [e, LinearMap.mem_ker.1 hvImpl.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, specInProof z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ submoduleInProof_166, by simp [f1]⟩
  have hU := degreeInProof hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨q1Impl, q2Impl⟩ := (hA.degree Ω K x hx W K K).parEqShift _ f _ hU
  obtain ⟨q3Impl, q4Impl⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 q1Impl (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have isHomogeneousIdentity := hM L Ω K t x ht hx B hB M (fun p => (adjoinRootMaximalIdeal (expLen p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have lamBinEntropy : ∀ v, v ∈ zModIff p.1.valuationSubring 1 (G : Set W) ↔ expLen p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [ringHomIffBind, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * adjoinRootMaximalIdeal (expLen p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.algebraMapLeOne_2 _) a, ← symEq (q1Impl.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, hvImpl, rfl, e⟩ := ((hA.norm K W K p.1).realInProof_16 _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v hvImpl
        exact ⟨z, hz, e' ▸ (lamBinEntropy v).2 (e.trans_le h)⟩
      · have := valuationBound_37 (ν := expLen p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a submoduleInProof_166) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, specInProof z hz]] at this
        exact this.trans ((lamBinEntropy _).1 h)
    obtain ⟨a, a0, ha⟩ := cDistinct_5 (q1Impl.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : FieldPointAbsoluteValueStrictData Ω x => logLeNatAbs (adjoinRootMaximalIdeal (expLen p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => logLeNatAbs (adjoinRootMaximalIdeal (expLen p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [logInvEq]
  rw [e2, (hA.mean Ω K x hx).vInProof.smul _ _ q3Impl] at isHomogeneousIdentity
  have e3Impl := (hc.step A w M hS).1.right hB (ringHomBound K t)
  rw [map_sub, map_sub] at e3Impl
  rw [ker, e1, q4Impl, arithmeticInProof_9] at q2Impl
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end Arithmetic.Parshin.LatticeChernInequality
