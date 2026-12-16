import P.AbcPolynomialMethod.Specialization.MaxFieldWideLeafData
import P.AbcPolynomialMethod.WittCoordinatePolynomials.ElimInr
import P.AbcPolynomialMethod.GrowthSteps.Common

open MvPolynomial
noncomputable section
namespace ExplicitBounds.NumberFieldAbc.GrowthSteps
open Arithmetic ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open Arithmetic.WittCoordinateVanishing (factorialInProof_5)

private theorem mulLePow_39 (x y : ℕ) : 4 * (x * y) ≤ (x + y) ^ 2 := by
  zify
  nlinarith [sq_nonneg ((x : ℤ) - y)]

private theorem factorialBound_18 {a s m k : ℕ} (h : s + (m + 1) ≤ a) :
    factorialInProof_5 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1) ≤ arithmeticInProof a k := by
  obtain ⟨A, hA⟩ : ∃ A, A = a + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (s + 1) * m := ⟨_, rfl⟩
  have hA2 : 2 ≤ A := by omega
  have hr : s + 1 ≤ a := by omega
  have hm : m + 1 ≤ a := by omega
  have hsq : a * a + 2 ≤ A ^ 2 := by
    have : a * a + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have hak : a * k + 2 ≤ A ^ 2 := by
    have : a * k + 2 ≤ (a + k + 2) ^ 2 := by nlinarith
    rwa [← hA] at this
  have h1 : (s + 1) * (m + 1) + 2 ≤ A ^ 2 :=
    (Nat.add_le_add_right (Nat.mul_le_mul hr hm) 2).trans hsq
  have hmkImpl : (m + 1) * k ≤ a * k := Nat.mul_le_mul_right k hm
  have h2 : (m + 1) * k + 1 ≤ A ^ 2 := by omega
  have h4 : (m + 1) * k + 1 + 1 ≤ A ^ 2 := by omega
  have htA : t ≤ A ^ 2 := by
    have : t ≤ a * a := ht ▸ Nat.mul_le_mul hr (by omega)
    omega
  have h3 : t.factorial ≤ (A ^ 2) ^ t := (Nat.factorial_le_pow t).trans (Nat.pow_le_pow_left htA t)
  have h5 : ((m + 1) * k + 1 + 1) ^ t ≤ (A ^ 2) ^ t := Nat.pow_le_pow_left h4 t
  have hprodImpl : factorialInProof_5 (s + 1) m ((m + 1) * k + 1) ≤ A ^ (4 + 4 * t) := by
    unfold factorialInProof_5
    rw [← ht]
    calc ((s + 1) * (m + 1) + 2) * ((m + 1) * k + 1) * t.factorial * ((m + 1) * k + 1 + 1) ^ t
        ≤ A ^ 2 * A ^ 2 * (A ^ 2) ^ t * (A ^ 2) ^ t :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h5
      _ = A ^ (4 + 4 * t) := by ring
  have haddImpl : 2 * (s + 1) * (m + 1) ≤ A ^ (4 + 4 * t) := by
    have h6Impl : A ^ 4 ≤ A ^ (4 + 4 * t) := Nat.pow_le_pow_right (by omega) (by omega)
    have h7 : 2 * A ^ 2 ≤ A ^ 2 * A ^ 2 := Nat.mul_le_mul_right _ (by omega)
    have h8Impl : 2 * (s + 1) * (m + 1) ≤ 2 * A ^ 2 := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left 2 (by omega)
    calc 2 * (s + 1) * (m + 1) ≤ A ^ 2 * A ^ 2 := h8Impl.trans h7
      _ = A ^ 4 := by ring
      _ ≤ A ^ (4 + 4 * t) := h6Impl
  have hexpImpl : 5 + 4 * t ≤ (a + 10) ^ 2 := by
    have h9Impl := mulLePow_39 (s + 1) m
    have h10Impl : (s + 1 + m) ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h11Impl : a ^ 2 + 5 ≤ (a + 10) ^ 2 := by nlinarith
    rw [ht]
    omega
  calc factorialInProof_5 (s + 1) m ((m + 1) * k + 1) + 2 * (s + 1) * (m + 1)
      ≤ 2 * A ^ (4 + 4 * t) := by omega
    _ ≤ A * A ^ (4 + 4 * t) := Nat.mul_le_mul_right _ hA2
    _ = A ^ (5 + 4 * t) := by ring
    _ ≤ A ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) hexpImpl
    _ = arithmeticInProof a k := by rw [hA]; rfl

private theorem powBoundInProof_435 {a : ℕ} {G : ℕ → ℕ} (hG : MonotoneCondition a G) (b : ℕ) : G b ≤ G^[9] b := by
  have hidImpl : id ≤ G := fun x => by
    have h1 : a + x + 2 ≤ (a + x + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
    have h2 : arithmeticInProof a x ≤ G x := hG.2 x
    unfold arithmeticInProof at h2
    change x ≤ G x
    omega
  rw [Function.iterate_succ_apply]
  exact Function.id_le_iterate_of_id_le hidImpl 8 (G b)

private theorem renameMemSubmoduleDep_2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {γ : ℝ} {A : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n σ} (hA : A ∈ submoduleDep_2
        p _ K 1 γ) :
    rename (WittVectorCharPTheory.elimInr_11 n e) A ∈ submoduleDep_2 p _ K 1 γ := by
  refine depIffSupport_2.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := WittVectorCharPTheory.bEqFinsupp he hb
  rw [WittVectorCharPTheory.finsuppIdentity_23, Pi.one_comp]
  exact depIffSupport_2.1 hA a ha

private theorem pullMemIdealDep {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {σ ι : Type}
    {e : σ → ι} (he : Function.Injective e) {c : ℝ} {A R : SharpInequalityReduction.ExplicitBoundsCarrier_2 K n σ} (hR : R ∈
        idealDep p c A) :
    SharpInequalityReduction.preimageImpl p K n e R ∈ idealDep p c (SharpInequalityReduction.preimageImpl p K n e A) := by
  have hle : idealDep p c A ≤ (idealDep p c (SharpInequalityReduction.preimageImpl p K n e A)).comap (SharpInequalityReduction.preimageImpl p K n
      e).toRingHom := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨I, hI, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      WittVectorCharPTheory.pullEqFinsupp p K he]
    refine Ideal.subset_span ⟨_, ?_, rfl⟩
    rw [WittVectorCharPTheory.finsuppIdentity_23, Pi.one_comp]
    exact hI
  exact hle hR

theorem clearElim : TaylorExpansionCondition := by
  intro clear elim a G G' hstepImpl s n k hsn hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set κ := factorialInProof_5 (s + 1) m ((m + 1) * k + 1) with hLogIdentity_6
  refine ⟨κ + 2 * (s + 1) * (m + 1),
    (factorialBound_18 hsn).trans
      ((hstepImpl.1.2 k).trans ((powBoundInProof_435 hstepImpl.1 k).trans (hstepImpl.2 k))),
    fun p _ hp K _ _ _ Q hAevalGtElim realInProof_53 => ?_⟩
  classical
  obtain ⟨Qs, hClear, hclImpl⟩ := clear p K (Fin s) (m + 1) k Q hn realInProof_53
  have algebraMapInProof_167 : ev K _ (WittVectorMonotoneTheory.commonInProof p K s (m + 1)) Qs = Q := by
    have h1 := hclImpl (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (Fin s)) 1 (aevalIdentity p _ K)
    simp only [mul_one, WittVector.one_coeff_zero, one_pow, one_mul, depEqQ] at h1
    exact h1
  have hQsNeMapZero : Qs ≠ 0 := fun h => hAevalGtElim (by rw [← algebraMapInProof_167, h, map_zero])
  have he : Function.Injective (finSuccEquiv s).symm := (finSuccEquiv s).symm.injective
  have heImpl : Function.Injective (finSuccEquiv s) := (finSuccEquiv s).injective
  have hback :
      SharpInequalityReduction.preimageImpl p K (m + 1) (finSuccEquiv s) (SharpInequalityReduction.preimageImpl p K (m + 1) (finSuccEquiv
          s).symm Qs) = Qs := by
    rw [WittVectorCharPTheory.pullEqRename, WittVectorCharPTheory.pullEqRename, rename_rename]
    convert rename_id_apply Qs
    funext v
    exact Subtype.ext (Prod.ext (by simp [WittVectorCharPTheory.elimInr_11]) rfl)
  have hPolynomialIdentity_5 : SharpInequalityReduction.preimageImpl p K (m + 1) (finSuccEquiv s).symm Qs ≠ 0 := fun h0 =>
    hQsNeMapZero (by rw [← hback, h0, map_zero])
  have hPullEqBy_2 : SharpInequalityReduction.preimageImpl p K (m + 1) (finSuccEquiv s).symm Qs ∈ submoduleDep_2 p _ K 1 (((m + 1) * k :
      ℕ) : ℝ) := by
    rw [WittVectorCharPTheory.pullEqRename]
    exact renameMemSubmoduleDep_2 he hClear
  obtain ⟨h', δ, hAlgebraMapDistinct_2, hTwistIdentity, hMulBound_30, hElim_4⟩ := elim p K (s + 1) m ((m + 1) * k + 1)
    (SharpInequalityReduction.preimageImpl p K (m + 1) (finSuccEquiv s).symm Qs) (((m + 1) * k : ℕ) : ℝ) (by omega)
    (lt_of_le_of_lt (Nat.le_add_right _ _) hp) hPolynomialIdentity_5 hPullEqBy_2 (by push_cast; linarith)
  set h := rename (finSuccEquiv s) h' with isLocalInProof
  have listHeightLog : h ≠ 0 := fun h0 =>
    hAlgebraMapDistinct_2 ((rename_injective _ heImpl).eq_iff.1 (h0.trans (map_zero _).symm))
  have hhom : h.IsHomogeneous δ := hTwistIdentity.rename_isHomogeneous
  have valuationSubringInProof_116 : grpOver p (fun _ : Option (Fin s) => m + 1) K h ∈
      idealDep p (((2 * ((s + 1) * m) + 1 + (s + 1) : ℕ) : ℝ)) Qs := by
    have h1 := pullMemIdealDep (p := p) (K := K) (n := m + 1) heImpl hElim_4
    rw [hback, WittVectorCharPTheory.pullEqGrpOver] at h1
    convert h1 using 2
    push_cast
    ring
  have hspanImpl := rMemSubmodule hClear (grpOverMemSubmoduleDep (fun _ => hn) hhom) valuationSubringInProof_116
  obtain ⟨subgroupInProof_8, hG⟩ : ∃ subgroupInProof_8 : Set (SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (Fin s)), subgroupInProof_8 = {x | ∃ J : ProjectiveVarietiesCondition
      fun _ : Fin s => m + 1,
      asIdealEqP p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        x = A * D p K J Q} :=
    ⟨_, rfl⟩
  set c := 2 * ((s + 1) * m) + 1 + (s + 1) with hc
  have hc0 : c ≤ 2 * (s + 1) * (m + 1) := by rw [hc]; nlinarith
  have key : ∀ I : ProjectiveVarietiesCondition fun _ : Option (Fin s) => m + 1, asIdealEqP p 1 I ≤ ((c : ℕ) : ℝ) →
      ∀ A ∈ submoduleDep p (fun _ : Option (Fin s) => m + 1) K 1 (δ : ℝ),
      ev K _ (WittVectorMonotoneTheory.commonInProof p K s (m + 1)) (D p K I Qs * A) ∈ Submodule.span K
          subgroupInProof_8 := by
    intro I hI A hA
    have hw := WittVectorMonotoneTheory.finsuppLePow (p := p) hn hI
    obtain ⟨t, cf, hexpImpl, hcf⟩ := WittVectorMonotoneTheory.finsuppBound_4 (k := k) hclImpl I
    rw [map_mul, hexpImpl, Finset.sum_mul]
    refine Submodule.sum_mem _ fun J _ => ?_
    by_cases hcJ : cf J = 0
    · rw [hcJ, zero_mul, zero_mul]
      exact zero_mem _
    obtain ⟨hJI, hcF⟩ := hcf J hcJ
    have hA' : A ∈ submoduleDep p _ K 1 (κ : ℝ) :=
      depIffSupport.2 fun a ha => (depIffSupport.1 hA a ha).trans (by exact_mod_cast hMulBound_30)
    have h1 : cf J ∈ submoduleDep p _ K 1 ((c : ℕ) : ℝ) := WittVectorMonotoneTheory.fMemSubmoduleDep hn hcF
        (hJI.trans hw)
    have h2 := mulMemDep h1 (WittVectorMonotoneTheory.submoduleDepMembership_15 hn hA')
    refine Submodule.subset_span ?_
    rw [hG]
    refine ⟨J, (WittVectorMonotoneTheory.cBound_3 hn (hJI.trans hw)).trans
        (by exact_mod_cast hc0),
      cf J * ev K _ (WittVectorMonotoneTheory.commonInProof p K s (m + 1)) A,
      depIffSupport.2 fun a ha => (depIffSupport.1 h2 a ha).trans ?_, by ring⟩
    have : c + κ ≤ κ + 2 * (s + 1) * (m + 1) := by omega
    exact_mod_cast this
  have hσ : ev K _ (WittVectorMonotoneTheory.commonInProof p K s (m + 1)) (grpOver p
      (fun _ : Option (Fin s) => m + 1) K h) ∈
      Submodule.span K subgroupInProof_8 := by
    refine (Submodule.span_le
      (p := (Submodule.span K subgroupInProof_8).comap (ev K _ (WittVectorMonotoneTheory.commonInProof p K s (m +
          1))).toLinearMap)).2 ?_ hspanImpl
    rintro _ ⟨I, hI, A, hA, rfl⟩
    exact key I hI A hA
  rw [WittVectorMonotoneTheory.grpOverIdentity_30 hn] at hσ
  subst hG
  obtain ⟨r, f, g, hfg⟩ := Submodule.mem_span_set'.1 hσ
  have hg : ∀ i, ∃ J : ProjectiveVarietiesCondition fun _ : Fin s => m + 1, asIdealEqP p 1 J ≤ ((2 * (s + 1) * (m + 1) : ℕ) : ℝ) ∧
      ∃ A ∈ submoduleDep p (fun _ : Fin s => m + 1) K 1 ((κ + 2 * (s + 1) * (m + 1) : ℕ) : ℝ),
        (g i : SharpInequalityReduction.ExplicitBoundsCarrier_2 K (m + 1) (Fin s)) = A * D p K J Q := fun i => (g i).2
  choose J hJImpl A hA hgA using hg
  refine ⟨r, J,
      fun i => f i • A i, WittVectorMonotoneTheory.mvPolynomialPolynomial_5 K s h,
          WittVectorMonotoneTheory.valueNeZero_247 hhom listHeightLog,
    (WittVectorMonotoneTheory.totalDegreeBound_23 hhom).trans (hMulBound_30.trans (Nat.le_add_right _ _)),
        ?_,
    fun i => ⟨hJImpl i, Submodule.smul_mem _ _ (hA i)⟩⟩
  rw [← hfg]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hgA i]
  exact (smul_mul_assoc _ _ _).symm

end ExplicitBounds.NumberFieldAbc.GrowthSteps
