import P.AbcPolynomialMethod.NullSpaceVanishing.CardMvPoCondition
import P.AbcPolynomialMethod.NullSpaceVanishing.DepWeight
import P.AbcPolynomialMethod.NullSpaceVanishing.Bottom
import P.AbcPolynomialMethod.NullSpaceVanishing.DepHJ

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstantTuple.SizedImpl
open ArithmeticProofFramework ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials MvPolynomial
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6 finrankInProof)

private theorem qMemSubmoduleSubmodule {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : submoduleDep_5 p dep (ResidueGeometry.PrimeFieldClosure p) N} (x₀ : submoduleInProof_6 (IhCases ι V)) (l : List (submoduleInProof_6 (IhCases ι V)))
    (h0 : q ∈ submoduleSubmodule_3 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ submoduleSubmodule_3 p dep N y w) : q ∈ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ submoduleSubmodule_3 p dep N y a ⊓ submoduleSubmodule_3 p dep N y (submoduleInProof_6.submoduleInProof_45 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw => hl w (List.mem_cons_of_mem _ hw)⟩

private theorem depthLeMin {ι κ φ : Type} {m s : ℕ} : ∀ t, subgroupInProof_11 ι κ φ (m + 1) s t ≤ m + 1 := by
  intro t
  unfold subgroupInProof_11
  split <;> omega

open OfDvdSumNonposTheory in
theorem sizedSupLeSupRight : CardMvPolynomialCondition_6 := by
  intro hcongInProof_6 ι κ φ _ _ _ n s k _ _ _ hn hnk _ z ρ u p _ N y' hρ hcong i B A DA hB hA hBN
  classical
  have hk : 1 ≤ k := hn.trans_le hnk
  have hω : ∀ (T : Finset (subgroupInProof ι κ φ s)) l, 0 ≤ valuationLtOne_2 T l := fun T l => by unfold valuationLtOne_2; split_ifs <;> norm_num
  have hmodImpl : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ n s l] := fun v l =>
    ((hcong v l).symm).of_dvd (pow_dvd_pow _ (addBound_32 hn l))
  rw [← subfieldEqSupIdentity_2 p ρ B, mulEqSupport_2 _ _ A (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_12 κ)) a)]
  set G := ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : κ => n) (sinInProof κ n p) (monomial B 1) with hG
  set σ := ev (ResidueGeometry.PrimeFieldClosure p) (depInProof_75 κ n) (subfieldSubgroup_3 (n := n) φ s p ρ) with hσ
  have hdegImpl : ∀ a ∈ G.support, asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a = asIdealEqP p 1 B := fun a ha => by
    have e1 : asIdealEqP p (1 : κ → ℝ) B = asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset κ)) B := by
      congr 1; funext l; simp [valuationLtOne_2]
    rw [e1, finsuppIdentity_92 (p := p) (dep := depInProof_75 κ n) (n := n) (fun _ => le_rfl) _ a,
      finsuppIdentity_92 (p := p) (dep := fun _ : κ => n) (n := n) (fun _ => le_rfl) _ B, finsuppIdentity_63 p B a ha]
  have hOT : ∀ S : Finset (ProjectiveVarietiesCondition (depInProof_75 κ n)), S ⊆ G.support →
      ∑ a ∈ S, G.coeff a • σ (monomial a 1) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) N :=
    fun S hS => Submodule.sum_mem _ fun a ha => by
      have h1 := subfieldSubfieldSubgroup_3 (φ := φ) (s := s) p hn hk ρ hρ a
      rw [hdegImpl a (hS ha)] at h1
      have h2 := mulMemDep (Submodule.smul_mem _ (G.coeff a) h1) hA
      exact depIffSupport_4.2 fun b hb => (depIffSupport.1 h2 b hb).trans_lt hBN
  have hY : ∑ a ∈ G.support.filter (fun a => intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
      submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y' (.inl ())))
        (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldInProof_2 k s * N) := by
    refine hcongInProof_6 p (subgroupInProof_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) (y' (.inl ())) _ _ (intermediateFieldInProof_2 k s * N)
      (fun l _ => hmodImpl _ l) subset_rfl ?_
    have h0 : wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inl ())) = 0 :=
      funext fun l => by simp [wittVector_2, eisensteinSeriesUpperHalfPlane]
    rw [h0, depIdentity_9]
    refine Submodule.sum_mem _ fun a ha => ?_
    have ha2Impl := (Finset.mem_filter.1 ha).2
    have h1 := subfieldSubfieldSubgroup_4 (φ := φ) (s := s) p hn ρ a
    have h2 : σ (monomial a 1) ∈ submoduleDep_7 p (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
        (valuationLtOne_2 (subgroupInProof_29 (ι := ι) (φ := φ) (s := s) κ)) (intermediateFieldInProof_2 k s * N) :=
      depIffSupport_5.2 fun b hb => ha2Impl.trans_le (depIffSupport_3.1 h1 b hb)
    have h3 := mulMemDep_6 h2 (depIffSupport_3.2 fun b _ => degreeNonneg (hω _) b : A ∈ submoduleDep_3 p _ _ _ 0)
    rw [add_zero] at h3
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  have hspecInProof : ∀ g : ι → Fin (traceEnd ι n s k + 1),
      ∑ a ∈ G.support.filter (fun a => ¬ intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (univFilter_12 κ)) a), G.coeff a • σ (monomial a 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (y' (.inr (.inr (i, g)))))
          (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldInProof_2 k s * N) := by
    intro g
    refine hcongInProof_6 p (subgroupInProof_11 ι κ φ n s) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))) (y' (.inr (.inr (i, g)))) _ _
      (2 * intermediateFieldInProof_2 k s * N) (fun l _ => hmodImpl _ l) subset_rfl ?_
    refine Submodule.sum_mem _ fun a ha => ?_
    obtain ⟨ha1Impl, ha2Impl⟩ := Finset.mem_filter.1 ha
    have hsplit : asIdealEqP p (valuationLtOne_2 (Finset.univ : Finset (Bool × κ))) a =
        asIdealEqP p (valuationLtOne_2 (univFilter_12 κ)) a + asIdealEqP p (valuationLtOne_2 (EsImpl κ)) a := by
      rw [← addIdentity_540]; congr 1; funext toAffinePoint
      rcases toAffinePoint with ⟨b, c⟩; cases b <;> simp [valuationLtOne_2, univFilter_12, EsImpl]
    have hE : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p (valuationLtOne_2 (EsImpl κ)) a := by
      have := hdegImpl a ha1Impl; push_neg at ha2Impl; linarith
    have h1 := subgroupSubfield_3 (p := p) (φ := φ) (s := s) hn z ρ u i g a
    have h2 : σ (monomial a 1) ∈ submoduleDep_4 (subgroupInProof_11 ι κ φ n s) (ResidueGeometry.PrimeFieldClosure p)
        (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (eisensteinSeriesUpperHalfPlane (s := s) (k := k) n z ρ u (.inr (.inr (i, g)))))
        (valuationLtOne_2 (subgroupInProof_10 (ι := ι) (φ := φ) κ i)) (2 * intermediateFieldInProof_2 k s * N) :=
      Submodule.mem_comap.2 (depIffSupport_5.2 fun b hb => hE.trans_le (depIffSupport_3.1 h1 b hb))
    have h3 := mulMemDep_5 (hω _) h2 A
    rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h3
  unfold SupportRangeCondition
  refine ⟨add_mem (hOT _ (Finset.filter_subset _ _)) (hOT _ (Finset.filter_subset _ _)), ?_⟩
  show _ ∈ submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (singleIdentityLeD κ n i) ⊔ submoduleSubmodule_3 p (subgroupInProof_11 ι κ φ n s) N y' (natAddZeta κ n)
  refine Submodule.mem_sup.2 ⟨⟨_, hOT _ (Finset.filter_subset _ _)⟩, ?_, ⟨_, hOT _ (Finset.filter_subset _ _)⟩, hY, rfl⟩
  unfold singleIdentityLeD
  refine qMemDep_11 p _ N y' _ _ (hspecInProof _) fun x hx => ?_
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hx
  exact hspecInProof g

section
open ContainsSpecialLinearNumberField
open PlaceImpl GeometryPlace

theorem sizedSupLeSupRight_2 : CardMvPolynomialCondition_7 := by
  intro h1f ι κ φ _ _ _ n s k _ _ _ ofNatCond ofNatCond_2 _ z ρ u p _ N y' hu hy i f gg E A DA _ hE hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : (1 : ℝ) ≤ k := Nat.one_le_cast.2 (by omega)
  have idealIdentity_2 : ∀ v l, eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u v l ≡ y' v l [ZMOD (p : ℤ) ^ subgroupInProof_11 ι κ φ (m + 1) s l] :=
    fun v l => (hy v l).symm.of_dvd (pow_dvd_pow _ (by unfold subgroupInProof_11; split <;> omega))
  have logDetGt := (mvPolynomialCastRingHom ι κ φ (m + 1) s k (fun _ => 0) u p ofNatCond (fun _ => by simp) hu).1 i i.2 f
  have iU := fun y : subgroupInProof ι κ φ s → ℤ => subgroupMemSubmoduleDep (p := p) (m := m) (T := subgroupInProof_10 (ι := ι) (φ := φ) κ i)
    (fun l => by simp [subgroupInProof_10]) y (u i f)
  generalize supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) (grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u i f))) = U
    at logDetGt iU ⊢
  have h0 : 0 < subgroupInProof_11 ι κ φ (m + 1) s (.inr (.inr (.inl (i, f)))) := Nat.one_pos
  have hSubfieldIdentity_8 := fun y => depIdentity_35 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) y _ h0
  have hDepMembershipIdentity := fun ω j => depMembership_13 (p := p) (K := ResidueGeometry.PrimeFieldClosure p) (ω := ω) (m := 0) h0 rfl j
  simp only [pow_zero, pow_one] at hDepMembershipIdentity
  generalize (X (bottomImpl _ h0) : idealMvPowerSeries (ResidueGeometry.PrimeFieldClosure p) (subgroupInProof_11 ι κ φ (m + 1) s)) = π at hSubfieldIdentity_8 hDepMembershipIdentity
  have hBottomEqBy : π ∈ submoduleDep p _ _ 1 k := by
    have := SigDepTheory.qMemSubmoduleDep (hDepMembershipIdentity 1 1)
    rw [pow_one] at this
    exact depBound_3 (by simpa using hk) this
  refine submoduleSubfieldIffDep.1 ?_
  have toFunFinsupp : U ^ E = (π + (U - π)) ^ E := by rw [add_sub_cancel]
  rw [submoduleSubfieldIdentity_2, toFunFinsupp, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun j hj => ?_
  have hjE : j ≤ E := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hOT : π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDep_5 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
    SigDepTheory.qMemSubmoduleDep_3 (mulMemDep (mulMemDep (powMemDep hBottomEqBy j) (powMemDep (Submodule.sub_mem _ logDetGt hBottomEqBy) _)) hA) (by
      rw [Nat.cast_sub hjE]
      linarith)
  by_cases hj' : (gg + intermediateFieldInProof_2 k s) * N < j
  · refine Submodule.mem_sup_right (submoduleSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealIdentity_2 (.inl ()) l) subset_rfl ?_⟩)
    have e : wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) (eisensteinSeriesUpperHalfPlane (κ := κ) (s := s) (k := k) (m + 1) z ρ u (.inl ())) = 0 :=
      funext fun _ => Int.cast_zero
    show π ^ j * (U - π) ^ (E - j) * A ∈ _
    rw [e, depIdentity_9, mul_assoc]
    refine SigDepTheory.mulMemSubmoduleDep (SigDepTheory.valueNonneg_21 _)
      (SigDepTheory.qMemSubmoduleDep_2 (SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity _ j)) ?_) _
    rwa [valuationLtOne_2, if_pos (Finset.mem_singleton_self _), mul_one]
  · have idx : ∀ y : subgroupInProof ι κ φ s → ℤ, y (.inr (.inr (.inl (i, f)))) = eval (fun l => y (.inl l)) (u i f) →
        π ^ j * (U - π) ^ (E - j) * A ∈ submoduleDep_4 (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p (ResidueGeometry.PrimeFieldClosure p) y)
          (valuationLtOne_2 (subgroupInProof_10 κ i)) (2 * intermediateFieldInProof_2 k s * N) := fun y e => by
      have h1 := SigDepTheory.qMemSubmoduleDep_5 (hDepMembershipIdentity (valuationLtOne_2 (subgroupInProof_10 κ i)) 1)
      rw [pow_one, Nat.cast_one, one_mul, valuationLtOne_2, if_pos (by simp [subgroupInProof_10])] at h1
      refine powMemSubmoduleDep (SigDepTheory.valueNonneg_21 _) ?_ ?_ _ _
      · rw [map_sub, hSubfieldIdentity_8, ← sub_sub, e]
        exact Submodule.sub_mem _ (iU y) h1
      · rw [Nat.cast_sub hjE]
        linarith
    have normLePow : ∀ g, π ^ j * (U - π) ^ (E - j) * A ∈ submoduleSubfield p (subgroupInProof_11 ι κ φ (m + 1) s) N y'
        (.atom (.t (.inr (.inr (i, g))) (subgroupInProof_10 κ i) (2 * intermediateFieldInProof_2 k s))) := fun g =>
      submoduleSubfieldIffDep.2 ⟨hOT, h1f p _ _ _ _ _ _ (fun l _ => idealIdentity_2 (.inr (.inr (i, g))) l) subset_rfl
        (idx _ (by simp only [eisensteinSeriesUpperHalfPlane]))⟩
    refine Submodule.mem_sup_left (qMemSubmoduleSubfield_2 (normLePow _) fun w hw => ?_)
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact normLePow g

end

open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory (qMemDep_2 valueNonneg_21) in
theorem hcongSupIdentity : CardMvPolynomialCondition_8 := by
  intro hcongInProof_5 ι κ φ _ _ _ n s k _ _ _ hn _ _ z ρ u p _ N y' hcong i C A ElimCardValuationSubringCondition DA _ hC hA hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  classical
  have hZModIdentity_7 : supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) C =
      ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support,
        subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
          ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) := by
    rw [← RenameXSupportMonomialSubsetTheory.inlGt_2 (κ := κ) (φ := φ) (m := m) (s := s) (p := p) C,
      ← RenameXSupportMonomialSubsetTheory.pointSubmodule_3 (ι := ι) (κ := κ) (φ := φ) (m := m) (p := p) i,
      aevalIdentity_10 _ _ _ (Finset.Subset.refl _)]
    exact Finset.sum_congr rfl fun J _ => by rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt]
  have hdegImpl : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1),
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDep p _ _ 1 ElimCardValuationSubringCondition := by
    intro J
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s)) zero_le_one
      (RenameXSupportMonomialSubsetTheory.depUniv (p := p) i) (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) Finset.univ i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt, ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hB
    rw [ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials.SupportMonomialSubsetWeightTheory.univEqOne] at hH
    exact qMemDep_2 (fun _ => le_rfl) (by simp only [Int.cast_one, one_mul, sub_add_cancel, le_refl])
      (mulMemDep hB hH)
  have hoff : ∀ J : ProjectiveVarietiesCondition (fun _ : ι => m + 1), asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N → ∀ i' : Fin s, i' < i →
      subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
        ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) ∈
        submoduleDep p _ _ (valuationLtOne_2 (subgroupInProof_10 κ i')) (2 * intermediateFieldInProof_2 k s * N) := by
    intro J hJImpl i' hi'
    have hB := RenameXSupportMonomialSubsetTheory.depMembership_18 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s)) le_rfl
      (RenameXSupportMonomialSubsetTheory.depPointSubmodule (p := p) hi') (depMembership J hC)
    have hH := RenameXSupportMonomialSubsetTheory.monomialMemDep_2 (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s))
      (RenameXSupportMonomialSubsetTheory.depInProof_42 (p := p) (subgroupInProof_10 κ i') i) J 1
    rw [RenameXSupportMonomialSubsetTheory.pointSubmoduleGt] at hB
    exact qMemDep_2 (fun _ => le_rfl) (by simp only [Int.cast_zero, Int.cast_one, zero_mul, one_mul, zero_add]; exact hJImpl)
      (mulMemDep hB hH)
  refine ⟨(isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
    fun J hJImpl => ?_, ?_⟩
  · have hJ' := (Finset.mem_filter.1 hJImpl).2
    exact ⟨hJ', hdegImpl J, hoff J hJ'⟩
  ·
    have hsplit : supIdentity (κ := κ) (φ := φ) (s := s) p (m + 1) C * A -
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A =
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A := by
      rw [hZModIdentity_7, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
        (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support (fun J => asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N)]
      exact add_sub_cancel_left _ _
    rw [hsplit]
    have hOT : ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDep_5 p (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) N :=
      Submodule.sum_mem _ fun J _ => depIffSupport_4.2 fun a ha => (depIffSupport.1 (mulMemDep (hdegImpl J) hA) a ha).trans_lt hN
    have hptImpl : ∀ g : ι → Fin (traceEnd ι (m + 1) s k + 1),
        ∑ J ∈ (isRelPrimeBind p (fun _ : ι => m + 1) (ResidueGeometry.PrimeFieldClosure p) C).support.filter
            (fun J => ¬ asIdealEqP p 1 J ≤ 2 * intermediateFieldInProof_2 k s * N),
          subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) *
            ev (ResidueGeometry.PrimeFieldClosure p) (fun _ : ι => m + 1) (totalDegreeLeAeval (κ := κ) (φ := φ) (n := m + 1) p i) (monomial J 1) * A ∈
        submoduleDep_4 (subgroupInProof_11 ι κ φ (m + 1) s) (ResidueGeometry.PrimeFieldClosure p) (wittVector_2 p _ (y' (.inr (.inr (i, g))))) (valuationLtOne_2 (subgroupInProof_10 κ i))
          (2 * intermediateFieldInProof_2 k s * N) := by
      intro g
      have hy : ∀ l, y' (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) ≡
          y' (.inr (.inr (i, g))) (.inl l) [ZMOD (p : ℤ) ^ (m + 1)] := by
        intro l
        have h1 := hcong (.inr (.inr (i, g))) (.inl l)
        have h2 := hcong (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l)))))
        have e : eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
            eisensteinSeriesUpperHalfPlane (s := s) (k := k) (m + 1) z ρ u (.inr (.inr (i, g))) (.inl l) := by
          simp [eisensteinSeriesUpperHalfPlane]
        rw [e] at h2
        exact h2.trans h1.symm
      refine Submodule.sum_mem _ fun J hJImpl => ?_
      have hJ' : 2 * intermediateFieldInProof_2 k s * N < asIdealEqP p 1 J := not_le.1 (Finset.mem_filter.1 hJImpl).2
      have hI := RenameXSupportMonomialSubsetTheory.monomialMemDep (depthLeMin (ι := ι) (κ := κ) (φ := φ) (s := s))
        (RenameXSupportMonomialSubsetTheory.depInl (p := p) i _ hy) hJ'
      have := mulMemDep_5 (valueNonneg_21 _) hI (subfieldSubgroup (κ := κ) (φ := φ) p i (D p (ResidueGeometry.PrimeFieldClosure p) J C) * A)
      convert this using 1
      ring
    refine ⟨hOT, ?_⟩
    unfold singleIdentityLeD
    refine qMemSubmoduleSubmodule _ _ (hptImpl _) fun w hw => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
    exact hptImpl g

end Arithmetic.ConstantTuple.SizedImpl
