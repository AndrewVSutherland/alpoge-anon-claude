import P.AbcPolynomialMethod.NumberFieldAtomBounds.NumberFieldPrimeCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.DepTotalDegree
import P.AbcPolynomialMethod.NumberFieldAtomBounds.Subfield
import P.AbcPolynomialMethod.NumberFieldAtomBounds.CastNeZeroNeZero
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm
  Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2 modularFormCard
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

variable [CardNatAbsCondition]

def CardPrimeCondition_8 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    (∀ c, (ρ c).totalDegree ≤ k) →
    ∀ (i : Fin s) (B : ProjectiveVarietiesCondition (fun _ : κ => n)) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (DA : ℝ),
      3 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 B → A ∈ submoduleDep p _ _ 1 DA → k * asIdealEqP p 1 B + DA < N →
      DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (singleIdentityLeD κ n i ⊓ natAddZeta κ n)
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n
          (ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (evalWittVector p n ρ) (monomial B 1)) * A)

def CardPrimeCondition_3 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (gg : ℝ) (E : ℕ) (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (DA : ℝ),
      0 ≤ gg → (gg + 3 * intermediateFieldInProof_2 k s) * N < E → A ∈ submoduleDep p _ _ 1 DA → k * (E : ℝ) + DA < N →
      DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl)
        (singleIdentityLeD κ n i ⊓ .atom (.t (.inl ()) {.inr (.inr (.inl (i, ())))} (gg + intermediateFieldInProof_2 k s)))
        (supIdentity (κ := κ) (φ := Unit) (s := s) p n (grpOver p _ _ (X (pl i))) ^ E * A)

def CardPrimeCondition_7 : Prop := PrimeDepCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι) (N : ℝ),
    ∀ (i : Fin s) (C : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n))
        (A : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s)) (ElimCardValuationSubringCondition DA : ℝ),
      0 < (i : ℕ) → C ∈ submoduleDep p _ _ 1 ElimCardValuationSubringCondition → A ∈ submoduleDep p _ _ 1 DA → ElimCardValuationSubringCondition + DA < N →
      ∃ S : Finset (ProjectiveVarietiesCondition (fun _ : ι => n)), (∀ J ∈ S, asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N ∧
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              submoduleDep p _ _ 1 ElimCardValuationSubringCondition ∧
          ∀ i' : Fin s, i' < i → subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) ∈
              submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N)) ∧
        DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (singleIdentityLeD κ n i)
            (supIdentity (κ := κ) (φ := Unit) (s := s) p n C * A -
          ∑ J ∈ S, subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := n) p i)
                (monomial J 1) * A)

def CardPrimeCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
      (g : ℕ → ℕ)
    (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι Unit s k) (N : ℝ),
    MaxSubgroupCondition x (fun j _ => g j) τ γ → (∀ i, (ρ i).totalDegree ≤ k) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    ∀ (i : Fin s) (P : Fin (maxInProof_6 k s (i + 1) N) → idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => n)),
      (∀ a, P a ∈ submoduleSubfield_8 p n k (evalWittVector p n ρ) τ γ (fun j (_ : Unit) => grpOver p _ _ (X (pl j)) ^ g j) i) →
      ∀ R : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit n s),
          R ∈ submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) (intermediateFieldIoc k s (i + 1) * N) →
        R ∈ submoduleDep p _ _ 1 (intermediateFieldIoc_2 k s (i + 1) * N) →
        DepSubmoduleDepCondition p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (subgroupElim κ n x i)
          ((∏ a, supIdentity (κ := κ) (φ := Unit) (s := s) p n (P a)) * R)

def ArithmeticAllDegreesFormCondition_40 : Prop := PrimeDepCondition_4 → CardPrimeCondition_2 → PrimeMvPolynomialCondition_14 → CardPrimeCondition_8 → CardPrimeCondition_3 → CardPrimeCondition_7 → CardPrimeCondition

def CardPrimeCondition_4 : Prop := PrimeDepCondition_7 → PrimeDepCondition_4 → PrimeDepCondition_8 CardNatAbsCondition.normLePow →
    ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (x : CardZModCondition ι Unit s k) (N : ℝ) (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℝ)
    (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCondition_3 x dq →
    E.RulesSumCondition (subgroupElim_2 ι κ Unit n s k x) (evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N
        (valuesInProof (s := s) (k := k) n z ρ pl)) dp (1 / (CardNatAbsCondition.sz k : ℝ)) →
    ∀ i : Fin s, evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N (valuesInProof (s := s) (k := k) n z ρ pl) (submoduleSubgroup_2 κ n i)
        (subgroupElim κ n x i) ≤ arithmeticConstantTuple k s i / CardNatAbsCondition.sz k

def CardPrimeCondition_5 : Prop := PrimeDepCondition_7 → PrimeDepCondition_12 → PrimeDepCondition_4 → PrimeDepCondition_8 CardNatAbsCondition.normLePow → CardPrimeCondition →
    CardPrimeCondition_4 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → toAffinePoint_2 ι κ Unit n s k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → WittVectorSubfieldCarrier p) (ρ : κ → MvPolynomial ι (WittVectorSubfieldCarrier p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : CardZModCondition ι Unit s k) (N : ℝ)
    (dp : elimInProof_6 ι s (traceEnd ι n s k) → subgroupInProof ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    CardNatAbsCondition.sz k < p → (CardNatAbsCondition.sz k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → FilterExpCondition_3 x dq →
    E.RulesSumCondition (subgroupElim_2 ι κ Unit n s k x) (evalSubmoduleSubfield p (subgroupInProof_11 ι κ Unit n s) N
        (valuesInProof (s := s) (k := k) n z ρ pl)) dp (1 / (CardNatAbsCondition.sz k : ℝ)) →
    MaxSubgroupCondition x (fun j _ => g j) τ γ → SubmoduleSubfieldSubfieldCondition p n s k z ρ pl g τ γ

def RulesConditionSubgroupElimCondition : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ) (x : CardZModCondition ι Unit s k),
  RulesCondition (subgroupElim_2 ι κ Unit n s k x)

def NumberFieldCardCondition_5 : Prop := NumberFieldMvPolynomialCondition_24 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type)
    [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k →
        toAffinePoint_2 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : CardZModCondition ι Unit s k),
    (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ normFinrank (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * CardNatAbsCondition.sz k : ℕ) : ℝ) *
        (varLocalHeight (y l) - e l * Real.log q) ≤ J) →
    (∀ i, TotalDegreeCoeffCondition k ((Q + 1) * CardNatAbsCondition.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) →
        MaxSubgroupCondition x (fun j _ => g j) τ γ →
    AdmLogSmallMachineData (subgroupElim_2 ι κ Unit n s k x) Q J q M (elimTraceEnd (s := s) (k := k) n y ρ pl)
      (elimTraceEnd_3 (s := s) (k := k) n e pl)

end Arithmetic.ConstantTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

open Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2.CardPrimeCondition_8 in
theorem transLeSubgroup [CardNatAbsCondition] : CardPrimeCondition_8 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N hρ i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (subgroupInProof ι κ Unit s)) l, 0 ≤ valuationLtOne_2 T l := fun T l => by
    unfold valuationLtOne_2; split_ifs <;> norm_num
  rw [← subfieldEqSupIdentity (s := s) p ρ B, mulEqSupport_2 _ _ A
      (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a)]
  set G := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (subfieldInProof_53 κ n p) (monomial B 1) with hG
  set σ := ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_58 κ n) (subfieldSubgroup_2 (n := n) s p ρ) with hσ
  set y := valuesInProof (s := s) (k := k) n z ρ pl with hy
  have hdegImpl : ∀ a ∈ G.support, asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a = asIdealEqP p 1 B :=
      fun a ha => by
    have e1 : asIdealEqP p (1 : κ → ℝ) B = asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valuationLtOne_2]
    rw [e1, finsuppIdentity_12 (p := p) (dep := depInProof_58 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppIdentity_12 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B,
          finsuppIdentity_37 p B a ha]
  have hOT : ∀ S : Finset (ProjectiveVarietiesCondition (depInProof_58 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup (s := s) p hn hk ρ hρ a
      rw [hdegImpl a (hS ha)] at h1
      have h2 := mulMemDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupport_4.2 fun b hb => (depIffSupport.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a),
      G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inl ()))
          (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldInProof_2 k s * N) := by
    have h0 : y (.inl ()) = 0 := funext fun l => Function.iterate_fixed (map_zero _) _
    rw [h0, depIdentity_9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Impl := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_2 (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDep_7 p (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p)
        (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := Unit) (s := s) κ)) (intermediateFieldInProof_2 k s * N) :=
      depIffSupport_5.2 fun b hb => ha2Impl.trans_le (depIffSupport_3.1 h1 b hb)
    have h3 := mulMemDep_6 h2 (depIffSupport_3.2 fun b _ => degreeNonneg (hω _) b : A ∈ submoduleDep_3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecInProof : ∀ g : ι → Fin (traceEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a),
        G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
          (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldInProof_2 k s * N) := by
    intro g
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
    have hsplit : asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a =
        asIdealEqP p (valuationLtOne_2 (univFilter_23 κ)) a + asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a := by
      rw [← addIdentity_111]; congr 1; funext toAffinePoint
      rcases toAffinePoint with ⟨b, c⟩; cases b <;> simp [valuationLtOne_2, univFilter_23, univFilter_24]
    have hE : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_24 κ)) a := by
      have := hdegImpl a ha1Impl; push Not at ha2Impl; linarith
    have h1 := subgroupSubfield_2 (p := p) (s := s) hn z ρ pl i g a
    have h2 : σ (monomial a 1) ∈ submoduleDep_4 (subgroupInProof_11 ι κ Unit n s) (ResidueGeometry.PrimeFieldClosure p) (y (.inr (.inr (i, g))))
        (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := Unit) κ i)) (2 * intermediateFieldInProof_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupport_5.2 fun b hb => hE.trans_le (depIffSupport_3.1 h1 b hb))
    have h3 := mulMemDep_5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold DepSubmoduleDepCondition
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N y (singleIdentityLeD κ n i) ⊔ submoduleDep_8 p (subgroupInProof_11 ι κ Unit n s) N y (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_,
      ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleIdentityLeD
  refine qMemSubmoduleDep_7 p _ N y _ _ (hspecInProof _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecInProof _

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 valueNonneg_21) in
theorem supIdentitySubfield [CardNatAbsCondition] : CardPrimeCondition_7 := by
  intro _h ι κ _ _ n s k _ _ hn _ _ p _ z ρ pl N i C A ElimCardValuationSubringCondition DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModIdentity_7 : supIdentity (κ := κ) (φ := Unit) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support,
        subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
              (monomial J 1) := by
    rw [← RenameXSupportMonomialSubsetTheory.inlGt_2 (κ := κ) (φ := Unit) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomialSubsetTheory.pointSubmodule_3 (ι := ι) (κ := κ) (φ := Unit) (m := m) (p := p) i,
      aevalIdentity_10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt]
  have hdegImpl : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        submoduleDep p _ _ 1 ElimCardValuationSubringCondition := by
    intro J
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s)) zero_le_one
      (RenameXSupportMonomialSubsetTheory.depUniv (p := p) i) (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hB
    rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hH
    exact qMemDep_2 (fun _ => le_rfl) (by
        simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulMemDep hB hH)
  have hoff : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1), asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
            (monomial J 1) ∈
        submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N) := by
    intro J hJImpl i' hi'
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s)) le_rfl
      (RenameXSupportMonomialSubsetTheory.depPointSubmodule (p := p) hi') (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) (subgroupInProof_10 κ i') i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt] at hB
    exact qMemDep_2 (fun _ => le_rfl)
      (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJImpl)
          (mulMemDep hB hH)
  refine ⟨(isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
      (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
    fun J hJImpl => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJImpl).2
    exact ⟨hJ', hdegImpl J, hoff J hJ'⟩
  ·
    have hsplit : supIdentity (κ := κ) (φ := Unit) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A =
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A := by
      rw [hZModIdentity_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support
            (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        submoduleDep_5 p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupport_4.2 fun a ha =>
          (depIffSupport.1 (mulMemDep (hdegImpl J) hA) a ha).trans_lt hN
    have hptImpl : ∀ g : ι → Fin (traceEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := Unit) (n := m + 1) p i)
                (monomial J 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p)
            (valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
          (valuationLtOne_2 (subgroupInProof_10 κ i)) (2 * intermediateFieldInProof_2 k s * N) := by
      intro g
      refine Submodule.sum_mem _ fun J hJImpl => ?_
      have hJ' : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJImpl).2
      have hI := RenameXSupportMonomialSubsetTheory.monomialMemDep (MvPolynomialEvalCondition_2.CardPrimeCondition_7.addBound_177 (ι := ι) (κ := κ) (s := s))
        (MvPolynomialEvalCondition_2.CardPrimeCondition_7.depInl (p := p) i _ (MvPolynomialEvalCondition_2.CardPrimeCondition_7.valuesInProof_2 (m + 1) z ρ pl i g)) hJ'
      have := mulMemDep_5 (valueNonneg_21 _) hI
          (subfieldSubgroup (κ := κ) (φ := Unit) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleIdentityLeD
    refine MvPolynomialEvalCondition_2.CardPrimeCondition_7.qMemSubmoduleDep_7 _ _ (hptImpl _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptImpl _

end Arithmetic.ConstantTuple.RuleSystem.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.RuleSystem.Over
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.MvPolynomialEvalCondition_2
  ConstantTuple.PlaceImpl ConstantTuple.ContainsSpecialLinearNumberField
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

section uniformMordellCountSharpEqRoot
variable {L V : Type} [DecidableEq L] {p : ℕ} [Fact p.Prime] {dep : L → ℕ} {N : ℝ}
  {y : V → L → WittVectorSubfieldCarrier p}

variable (p dep N y) in
private def submoduleSubfield_18 (w : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)) :
    Submodule (ResidueGeometry.PrimeFieldClosure p) (idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) :=
  (submoduleDep_8 p dep N y w).map (submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N).subtype

private theorem submoduleSubfieldIffDep_2 {w : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep} :
    Q ∈ submoduleSubfield_18 p dep N y w ↔ DepSubmoduleDepCondition p dep N y w Q :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨x.2, hx⟩, fun ⟨h, hx⟩ => ⟨⟨Q, h⟩, hx, rfl⟩⟩

private theorem submoduleSubfieldIdentity_3 (w w' : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)) :
    submoduleSubfield_18 p dep N y (w ⊓ w') = submoduleSubfield_18 p dep N y w ⊔ submoduleSubfield_18 p dep N y w' :=
  Submodule.map_sup _ _ _

private theorem qMemSubmoduleSubfield {w : ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V)}
    {l : List (ArithmeticProofFramework.PrimePowerModules.submoduleInProof_6 (IhCases L V))}
    {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep} (h : Q ∈ submoduleSubfield_18 p dep N y w)
    (hl : ∀ x ∈ l, Q ∈ submoduleSubfield_18 p dep N y x) :
    Q ∈ submoduleSubfield_18 p dep N y (.submoduleInProof_45 w l) := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := submoduleSubfieldIffDep_2.1 (hl x List.mem_cons_self)
    obtain ⟨h0, h3⟩ := submoduleSubfieldIffDep_2.1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
    exact submoduleSubfieldIffDep_2.2 ⟨h1, h2, h3⟩

private theorem qMemSubmoduleSubfield_3 {v : V} {T : Finset L} {θ : ℝ} {Q : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep}
    (h : Q ∈ submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N)
    (hQ : Q ∈ submoduleDep_4 dep (ResidueGeometry.PrimeFieldClosure p) (y v) (valuationLtOne_2 T) (θ * N)) :
    Q ∈ submoduleSubfield_18 p dep N y (.atom (.t v T θ)) :=
  submoduleSubfieldIffDep_2.2 ⟨h, hQ⟩
end uniformMordellCountSharpEqRoot

private theorem depEqCoeff_3 {L : Type} {dep : L → ℕ} {p : ℕ} [Fact p.Prime]
    (y : Pt p L (ResidueGeometry.PrimeFieldClosure p)) (l : L)
    (h : 0 < dep l) : algebraicIndependentEqZero dep (ResidueGeometry.PrimeFieldClosure p) y (X (bottomImpl l h)) =
        C ((y l).coeff 0) + X (bottomImpl l h) := by
  rw [algebraicIndependentEqZero, ev, aeval_X]
  show ((Pt.map (C : ResidueGeometry.PrimeFieldClosure p →+* idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) dep) y + aevalIdentity p dep (ResidueGeometry.PrimeFieldClosure p) :
      Pt p L _) l).coeff 0 = _
  rw [Pi.add_apply, WittVector.add_coeff_zero, aevalIdentityEqBottom l h]
  rfl

private theorem coeffIdentity_96 {p : ℕ} [Fact p.Prime] {w : WittVectorSubfieldCarrier p}
    (hw : WittVector.frobenius w = w) (j : ℕ) :
    w.coeff 0 ^ p ^ j = w.coeff 0 := by
  induction j with
  | zero => rw [pow_zero, pow_one]
  | succ j ih => rw [pow_succ, pow_mul, ih, ← WittVector.coeff_frobenius_charP, hw]

theorem oneLeCastInl [CardNatAbsCondition] : CardPrimeCondition_3 := by
  intro _ ι κ _ _ n s k _ _ hn hnk _ p _ z ρ pl N i gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have hm0 : 0 < subgroupInProof_11 ι κ Unit (m + 1) s (.inl (pl i)) := Nat.succ_pos m
  have h0 : 0 < subgroupInProof_11 ι κ Unit (m + 1) s (.inr (.inr (.inl (i, ())))) := Nat.one_pos
  have toFunFinsupp : supIdentity (κ := κ) (φ := Unit) (s := s) p (m + 1) (grpOver p _ _ (X (pl i))) =
      X (bottomImpl _ hm0) ^ p ^ m := by
    rw [grpOver, aeval_X, map_pow, aevalIdentityEqBottom (pl i) (Nat.succ_pos m), Nat.add_sub_cancel]
    exact congrArg (· ^ p ^ m) (rename_X _ _)
  rw [toFunFinsupp]
  have logDetGt := fun ω j => depMembership_13 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := ω) hm0 rfl j
  have hDepMembershipIdentity := fun ω j => depMembership_13 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipIdentity
  have hBottomEqBy : (X (bottomImpl _ h0) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) ∈ submoduleDep p _ _ 1 k := by
    have := SigDepTheory.qMemSubmoduleDep (hDepMembershipIdentity 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have hBottomEqBy_2 : (X (bottomImpl _ hm0) ^ p ^ m : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) ∈ submoduleDep p _ _
      1 k := by
    have := SigDepTheory.qMemSubmoduleDep (logDetGt 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  have iU : ∀ g : ι → Fin (traceEnd ι (m + 1) s k + 1), algebraicIndependentEqZero (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p)
      (valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))))
      (X (bottomImpl _ hm0) ^ p ^ m - X (bottomImpl _ h0)) ∈ submoduleDep_3 p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i)) 1 := fun g => by
    have subringInProof_57 : valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g))) (.inl (pl i)) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) := by
      show (⇑WittVector.frobenius)^[m + 1 - (m + 1)] _ = _
      rw [Nat.sub_self]
      rfl
    have submoduleZMod_12 : valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inr (.inr (i, g)))
        (.inr (.inr (.inl (i, ())))) =
        ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) :=
      Function.iterate_fixed (map_natCast _ _) _
    have hw : WittVector.frobenius ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) = ((g (pl i) : ℕ) : WittVectorSubfieldCarrier p) :=
        map_natCast _ _
    rw [map_sub, map_pow, depEqCoeff_3, depEqCoeff_3, subringInProof_57, submoduleZMod_12, add_pow_char_pow, ← map_pow,
        coeffIdentity_96 hw,
      add_sub_add_left_eq_sub]
    have h1 := SigDepTheory.qMemSubmoduleDep_5 (logDetGt (valuationLtOne_2 (subgroupInProof_10 κ i)) 1)
    have h2 := SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity (valuationLtOne_2 (subgroupInProof_10 κ i)) 1)
    rw [pow_one, Nat.cast_one, one_mul, valuationLtOne_2, ite_eq_left (by simp [subgroupInProof_10])] at h1 h2
    exact Submodule.sub_mem _ h1 h2
  have y0Impl : valuesInProof (s := s) (k := k) (m + 1) z ρ pl (.inl ()) = 0 :=
    funext fun _ => Function.iterate_fixed (map_zero _) _
  generalize (X (bottomImpl _ hm0) ^ p ^ m : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) =
      U at hBottomEqBy_2 iU ⊢
  generalize (X (bottomImpl _ h0) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ Unit (m + 1) s)) = π at hDepMembershipIdentity hBottomEqBy iU ⊢
  refine submoduleSubfieldIffDep_2.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submoduleSubfieldIdentity_3, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ Unit (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
    SigDepTheory.qMemSubmoduleDep_3 (mulMemDep (mulMemDep (powMemDep hBottomEqBy j)
        (powMemDep (Submodule.sub_mem _ hBottomEqBy_2 hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldInProof_2 k s) * N < j
  · refine Submodule.mem_sup_right (qMemSubmoduleSubfield_3 hOT ?_)
    rw [y0Impl, depIdentity_9, mul_assoc]
    refine SigDepTheory.mulMemSubmoduleDep (SigDepTheory.valueNonneg_21 _)
      (SigDepTheory.qMemSubmoduleDep_2 (SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity _ j)) ?_) _
    rwa [valuationLtOne_2, ite_eq_left (Finset.mem_singleton_self _), mul_one]
  · have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submoduleSubfield_18 p _ N
        (valuesInProof (s := s) (k := k) (m + 1) z ρ pl)
        (.atom (.t (.inr (.inr (i, g))) (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s))) := fun g =>
      qMemSubmoduleSubfield_3 hOT (powMemSubmoduleDep (SigDepTheory.valueNonneg_21 _) (iU g) (by
        rw [Nat.cast_sub hjE]
        linarith) _ _)
    refine Submodule.mem_sup_left (qMemSubmoduleSubfield (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow _

end Arithmetic.ConstantTuple.RuleSystem.Over

end

end
